#!/usr/bin/env python3
"""Idea A (pre-analysis plan PAP_idea_A_certifiability_classifier.md, Sections 1-8):
classify Tick Size Pilot G3 vs G2 stocks from public daily price/volume features (P) and from
FINRA/CHX Appendix B.I order-level features (O). Settings are those fixed in Section 8 of the plan.
Outputs: results/idea_a_classifier.json, results/IDEA_A_SUMMARY.txt."""
import json, math, sys, time
from pathlib import Path
import numpy as np, pandas as pd
from scipy import stats
from sklearn.linear_model import LogisticRegression
from sklearn.ensemble import GradientBoostingClassifier
from sklearn.model_selection import GridSearchCV, StratifiedKFold, train_test_split
from sklearn.metrics import roc_auc_score
from sklearn.preprocessing import StandardScaler
from sklearn.pipeline import make_pipeline

import os
ROOT = Path(os.environ.get("POSTHOC_ROOT", Path(__file__).resolve().parents[3]))  # replication package root (read only)  # POST HOC copy
sys.path.insert(0, str(Path(__file__).resolve().parent))
import tsp_did as T
SEED = 20261218
CACHE = ROOT / "data" / "tick_size_pilot" / "yahoo_daily"; CACHE.mkdir(parents=True, exist_ok=True)
WINDOWS = {"primary": ("2016-11-01", "2017-04-30"), "placebo": ("2016-04-01", "2016-09-30"), "reversal": ("2018-10-01", "2019-03-31")}

def assignments():
    on = T.load([f"2016{m:02d}" for m in range(4, 13)] + [f"2017{m:02d}" for m in range(1, 5)])
    pil = on[(on.Date >= "2016-10-01") & (on.Date <= "2016-12-31")].copy(); pil["lab1"] = pil.label.str.split("|").str[-1]
    last_oct = pil[pil.Date == pil[pil.Date <= "2016-10-31"].Date.max()].set_index("Symbol").lab1
    a16 = pil.sort_values("Date").groupby("Symbol").lab1.last(); a16.update(last_oct)
    off = T.load([f"2018{m:02d}" for m in range(4, 13)] + [f"2019{m:02d}" for m in range(1, 4)])
    pre18 = off[off.Date <= "2018-09-28"].copy(); pre18["lab1"] = pre18.label.str.split("|").str[-1]
    a18 = pre18.groupby("Symbol").lab1.agg(lambda s: s.value_counts().idxmax())
    return on, off, a16, a18

def yahoo(symbols, start, end, tag):
    import yfinance as yf
    out = {}
    todo = []
    for s in symbols:
        cp = CACHE / f"{s}_{tag}.csv"
        if cp.exists():
            d = pd.read_csv(cp, parse_dates=["Date"]); out[s] = d
        else:
            todo.append(s)
    for i in range(0, len(todo), 80):
        batch = todo[i:i + 80]; ysym = {b: b.replace(".", "-") for b in batch}
        raw = yf.download(list(ysym.values()), start=start, end=end, auto_adjust=False, progress=False, threads=True, group_by="ticker")
        for b, y in ysym.items():
            try:
                d = raw[y].dropna(how="all").reset_index() if isinstance(raw.columns, pd.MultiIndex) else raw.reset_index()
            except KeyError:
                d = pd.DataFrame()
            if not d.empty:
                d = d.rename(columns={d.columns[0]: "Date"})[["Date", "Open", "High", "Low", "Close", "Volume"]].dropna()
                d["Date"] = pd.to_datetime(d["Date"]).dt.tz_localize(None)
            d.to_csv(CACHE / f"{b}_{tag}.csv", index=False)
            out[b] = d
    return out

def cs_spread(h, l):
    h = h.to_numpy(float); l = l.to_numpy(float); k = 3 - 2 * math.sqrt(2); out = []
    for t in range(1, len(h)):
        if min(h[t], l[t], h[t-1], l[t-1]) <= 0 or h[t] < l[t] or h[t-1] < l[t-1]: continue
        b = math.log(h[t] / l[t]) ** 2 + math.log(h[t-1] / l[t-1]) ** 2
        g = math.log(max(h[t], h[t-1]) / min(l[t], l[t-1])) ** 2
        a = (math.sqrt(2 * b) - math.sqrt(b)) / k - math.sqrt(g / k)
        out.append(max(0.0, 2 * (math.exp(a) - 1) / (1 + math.exp(a))) if a > 0 else 0.0)
    return float(np.mean(out)) if out else np.nan

def public_features(d):
    d = d.sort_values("Date"); d = d[(d.Close > 0) & (d.Open > 0) & (d.High >= d.Low)]
    r = np.log(d.Close).diff().dropna()
    hl = np.log(d.High / d.Low); oc = np.log(d.Close / d.Open)
    gk = np.sqrt(np.maximum(0.5 * hl ** 2 - (2 * math.log(2) - 1) * oc ** 2, 0))
    dv = d.Close * d.Volume
    amihud = (r.abs().values / dv.iloc[1:].replace(0, np.nan).values)
    return {"P_ret_sd": r.std(), "P_gk_mean": gk.mean(), "P_parkinson_mean": float(np.sqrt((hl ** 2).mean() / (4 * math.log(2)))),
            "P_cs_spread": cs_spread(d.High, d.Low), "P_log_dvol_mean": np.log(dv.replace(0, np.nan)).mean(),
            "P_log_dvol_sd": np.log(dv.replace(0, np.nan)).std(), "P_amihud": float(np.nanmean(amihud)) * 1e6,
            "P_ret_ac1": r.autocorr(1), "P_nickel_close_share": float(((np.round(d.Close * 100) % 5) == 0).mean())}

def order_features(o):
    f = {}
    o = o.assign(log_quoted=np.log(o.quoted_spread.where(o.quoted_spread > 0)), log_eff=np.log(o.eff_spread.where(o.eff_spread > 0)))
    for c in ["quoted_spread", "eff_spread", "realized_sprd", "log_quoted", "log_eff", "log_depth", "log_ex_shares", "log_orders"]:
        f[f"O_{c}_mean"] = o[c].mean(); f[f"O_{c}_sd"] = o[c].std()
    return f

def build(window, panel, assign):
    s, e = WINDOWS[window]
    lab = assign[assign.isin(["G2", "G3"])]
    o = panel[(panel.Date >= s) & (panel.Date <= e) & panel.Symbol.isin(lab.index)]
    tag = "2016_17" if window != "reversal" else "2018_19"
    ystart, yend = ("2016-03-25", "2017-05-05") if tag == "2016_17" else ("2018-09-25", "2019-04-05")
    ys = yahoo(sorted(lab.index), ystart, yend, tag)
    rows, attr = [], {"assigned": lab.value_counts().to_dict(), "no_yahoo": [], "too_few_days": [], "failed_ticker_validity": []}
    for sym, g in lab.items():
        d = ys.get(sym, pd.DataFrame())
        if d is None or d.empty:
            attr["no_yahoo"].append(sym); continue
        d = d[(d.Date >= s) & (d.Date <= e)]
        os_ = o[o.Symbol == sym]
        if len(d) < 60 or len(os_) < 60:
            attr["too_few_days"].append(sym); continue
        m = pd.merge(d[["Date", "Volume"]], os_[["Date", "ex_shares"]], on="Date")
        rho = stats.spearmanr(m.Volume, m.ex_shares).correlation if len(m) >= 60 else np.nan
        if not (rho >= 0.20):
            attr["failed_ticker_validity"].append(sym); continue
        rows.append({"Symbol": sym, "y": int(g == "G3"), "vol_corr": rho, **public_features(d), **order_features(os_)})
    df = pd.DataFrame(rows)
    attr["kept"] = {"G2": int((df.y == 0).sum()), "G3": int((df.y == 1).sum())}
    n2, n3 = int((lab == "G2").sum()), int((lab == "G3").sum())
    k2, k3 = attr["kept"]["G2"], attr["kept"]["G3"]
    attr["balance_survival"] = {"survival_rate": {"G2": k2 / n2, "G3": k3 / n3},
                                "fisher_two_sided_p": float(stats.fisher_exact([[k2, n2 - k2], [k3, n3 - k3]])[1])}
    for k in ["no_yahoo", "too_few_days", "failed_ticker_validity"]:
        attr[k + "_count"] = {"G2": int(sum(lab[x] == "G2" for x in attr[k])), "G3": int(sum(lab[x] == "G3" for x in attr[k]))}
        attr[k] = sorted(attr[k])
        c2, c3 = attr[k + "_count"]["G2"], attr[k + "_count"]["G3"]
        attr["balance_survival"][k + "_fisher_p"] = float(stats.fisher_exact([[c2, n2 - c2], [c3, n3 - c3]])[1])
    return df, attr

def models():
    lr = make_pipeline(StandardScaler(), LogisticRegression(C=1.0, max_iter=5000))
    gb = GridSearchCV(GradientBoostingClassifier(n_estimators=200, random_state=SEED),
                      {"max_depth": [2, 3], "learning_rate": [0.05, 0.1]}, scoring="roc_auc",
                      cv=StratifiedKFold(5, shuffle=True, random_state=SEED))
    return {"logistic": lr, "boosting": gb}

def fit_set(df, cols):
    idx = np.arange(len(df)); y = df.y.to_numpy()
    tr, rest = train_test_split(idx, train_size=0.6, stratify=y, random_state=SEED)
    va, te = train_test_split(rest, train_size=0.5, stratify=y[rest], random_state=SEED)
    X = df[cols].to_numpy(float)
    med = np.nanmedian(X[tr], axis=0); med = np.where(np.isnan(med), 0, med)
    X = np.where(np.isnan(X), med, X)
    res = {}
    for name, m in models().items():
        m.fit(X[tr], y[tr]); res[name] = {"val_auc": roc_auc_score(y[va], m.predict_proba(X[va])[:, 1]), "model": m}
    best = max(res, key=lambda k: res[k]["val_auc"])
    p_te = res[best]["model"].predict_proba(X[te])[:, 1]
    return {"selected": best, "val_auc": {k: v["val_auc"] for k, v in res.items()}, "test_auc": roc_auc_score(y[te], p_te),
            "n_train": int(len(tr)), "n_val": int(len(va)), "n_test": int(len(te)), "best_params": res["boosting"]["model"].best_params_,
            "_te": te, "_p": p_te, "_X": X, "_tr": tr, "_y": y}

def perm_test(fit, n=1000):
    rng = np.random.default_rng(SEED); X, y, tr, te = fit["_X"], fit["_y"], fit["_tr"], fit["_te"]
    base = models()[fit["selected"]]
    if fit["selected"] == "boosting":  # fix the CV-chosen hyperparameters for the permutation refits
        bp = None
    null = []
    for b in range(n):
        yp = y.copy(); yp[tr] = rng.permutation(y[tr])
        m = make_pipeline(StandardScaler(), LogisticRegression(C=1.0, max_iter=5000)) if fit["selected"] == "logistic" else \
            GradientBoostingClassifier(n_estimators=200, random_state=SEED, **fit["best_params"])
        m.fit(X[tr], yp[tr]); null.append(roc_auc_score(y[te], m.predict_proba(X[te])[:, 1]))
    null = np.array(null)
    return {"p_one_sided": float((1 + np.sum(null >= fit["test_auc"])) / (n + 1)), "null_q025": float(np.quantile(null, 0.025)),
            "null_q975": float(np.quantile(null, 0.975)), "null_mean": float(null.mean())}

def main():
    raise RuntimeError("POST HOC copy: main() disabled so nothing is written into the repository")
    t0 = time.time()
    on, off, a16, a18 = assignments()
    R = {"seed": SEED, "plan": "PAP_idea_A_certifiability_classifier.md"}
    for w in ["primary", "placebo", "reversal"]:
        panel, assign = (on, a16) if w != "reversal" else (off, a18)
        df, attr = build(w, panel, assign)
        P = [c for c in df.columns if c.startswith("P_")]; O = [c for c in df.columns if c.startswith("O_")]
        out = {"attrition": attr, "n_stocks": int(len(df))}
        fits = {}
        NB = ['O_quoted_spread_mean', 'O_quoted_spread_sd', 'O_log_quoted_mean', 'O_log_quoted_sd', 'O_log_depth_mean', 'O_log_depth_sd']
        OX = [c for c in O if c not in NB]
        for name, cols in [("P", P), ("P_NBBO", P + NB), ("O", O), ("O_exec", OX), ("P_and_O", P + O)]:
            fits[name] = fit_set(df, cols)
        # stock-level bootstrap on the common test set (same split for all feature sets)
        te, y = fits["O"]["_te"], fits["O"]["_y"]
        for n in fits: assert np.array_equal(te, fits[n]["_te"])
        rng = np.random.default_rng(SEED); D = {"O_minus_P": [], "PNBBO_minus_P": [], "O_minus_PNBBO": []}
        for _ in range(2000):
            b = rng.integers(0, len(te), len(te)); yb = y[te][b]
            if yb.min() == yb.max(): continue
            a = {n: roc_auc_score(yb, fits[n]["_p"][b]) for n in ["P", "P_NBBO", "O"]}
            D["O_minus_P"].append(a["O"] - a["P"]); D["PNBBO_minus_P"].append(a["P_NBBO"] - a["P"]); D["O_minus_PNBBO"].append(a["O"] - a["P_NBBO"])
        pairs = {"O_minus_P": ("O", "P"), "PNBBO_minus_P": ("P_NBBO", "P"), "O_minus_PNBBO": ("O", "P_NBBO")}
        out["auc_differences"] = {}
        for k, (a1, a2) in pairs.items():
            d = np.array(D[k])
            out["auc_differences"][k] = {"estimate": fits[a1]["test_auc"] - fits[a2]["test_auc"], "ci95": [float(np.quantile(d, .025)), float(np.quantile(d, .975))],
                                         "p_one_sided_le0": float(np.mean(d <= 0)), "n_boot": int(len(d))}
        for name, f in fits.items():
            out[name] = {k: v for k, v in f.items() if not k.startswith("_")}
            out[name]["permutation"] = perm_test(f, n=1000)
            print(w, name, out[name]["selected"], round(out[name]["test_auc"], 4), out[name]["permutation"], flush=True)
        R[w] = out
    R["runtime_seconds"] = round(time.time() - t0, 1)
    (ROOT / "results" / "idea_a_classifier.json").write_text(json.dumps(R, indent=2, default=lambda o: o.tolist() if hasattr(o, "tolist") else str(o)))
    L = []
    for w in ["primary", "placebo", "reversal"]:
        o = R[w]; a = o["attrition"]
        L.append(f"== {w} {WINDOWS[w]}: stocks kept G2={a['kept']['G2']} G3={a['kept']['G3']} (assigned {a['assigned']}); "
                 f"no Yahoo {a['no_yahoo_count']}, too few days {a['too_few_days_count']}, failed ticker check {a['failed_ticker_validity_count']}")
        bs = a["balance_survival"]; L.append(f"  survival G2={bs['survival_rate']['G2']:.3f} G3={bs['survival_rate']['G3']:.3f}, Fisher p={bs['fisher_two_sided_p']:.3f}; by reason: " + ", ".join(f"{k}={v:.3f}" for k, v in bs.items() if k.endswith('_fisher_p')))
        for n in ["P", "P_NBBO", "O", "O_exec", "P_and_O"]:
            x = o[n]; pm = x["permutation"]
            L.append(f"  {n:8s} model={x['selected']:8s} test AUROC={x['test_auc']:.4f} (val {x['val_auc']}); permutation p={pm['p_one_sided']:.4f}, null 95% band [{pm['null_q025']:.3f}, {pm['null_q975']:.3f}]; n test={x['n_test']}")
        for k, d in o["auc_differences"].items():
            L.append(f"  {k}: {d['estimate']:+.4f}, bootstrap 95% CI [{d['ci95'][0]:+.4f}, {d['ci95'][1]:+.4f}], one-sided p = {d['p_one_sided_le0']:.4f}")
    L.append(f"runtime {R['runtime_seconds']} s")
    (ROOT / "results" / "IDEA_A_SUMMARY.txt").write_text("\n".join(L) + "\n"); print("\n".join(L))

if __name__ == "__main__":
    main()
