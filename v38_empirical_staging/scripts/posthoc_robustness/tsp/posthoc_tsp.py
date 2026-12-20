#!/usr/bin/env python3
"""POST HOC robustness checks of the Tick Size Pilot classifier (Main Section 6, Supp. S20).

Run 19 Dec 2026, AFTER all original Idea A and MIDAS results were known. Not registered; no plan file
is amended. Reuses, unchanged, the copied idea_a_classifier.py (assignments, build, fit_set, perm_test,
same seed 20261218, same 60/20/20 split, same models, same 1,000-draw permutation and 2,000-draw
stock-level bootstrap). The only change to the copy: ROOT points at the repository data (read only) and
main() is disabled. A stub replaces yfinance so any download attempt stops the run.

(a) ablation: order-level set O without the mechanically affected executed-shares / orders features;
(b) covariate balance of G1/G2/G3 vs control on pre-pilot (Apr-Sep 2016) FINRA features and MIDAS
    rank deciles; G3 vs G2 balance in the matched classifier sample;
(c) the 71 primary-window test stocks vs the full FINRA sample;
(d) where public-price AUROC 0.400 sits relative to chance (lower-tail permutation p, bootstrap CI).
Output: results/posthoc_robustness/posthoc_tsp.json
"""
import json, os, sys, time, types
from pathlib import Path
import numpy as np, pandas as pd
from scipy import stats
from sklearn.metrics import roc_auc_score

_stub = types.ModuleType("yfinance")
def _no_network(*a, **k):
    raise RuntimeError("network access attempted; cached files only")
_stub.download = _no_network
sys.modules["yfinance"] = _stub

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import idea_a_classifier as A  # noqa: E402  (copy; ROOT -> repository data, main disabled)

OUT = Path(os.environ.get("POSTHOC_OUT", A.ROOT / "results" / "posthoc_robustness")); OUT.mkdir(parents=True, exist_ok=True)
STORED = json.loads((A.ROOT / "results" / "idea_a_classifier.json").read_text())
MIDAS = A.ROOT / "data" / "midas" / "unzipped"
JD = lambda o: o.tolist() if hasattr(o, "tolist") else (float(o) if isinstance(o, (np.floating,)) else str(o))
FEATS = ["quoted_spread", "eff_spread", "realized_sprd", "log_depth", "log_ex_shares", "log_orders"]


def pub(f):
    return {k: v for k, v in f.items() if not k.startswith("_")}


def boot(fits, pairs, n=2000):
    ref = fits["P"]; te, y = ref["_te"], ref["_y"]
    for k in fits: assert np.array_equal(te, fits[k]["_te"])
    rng = np.random.default_rng(A.SEED); D = {k: [] for k in pairs}; single = {k: [] for k in fits}
    for _ in range(n):
        b = rng.integers(0, len(te), len(te)); yb = y[te][b]
        if yb.min() == yb.max(): continue
        a = {k: roc_auc_score(yb, fits[k]["_p"][b]) for k in fits}
        for k, (a1, a2) in pairs.items(): D[k].append(a[a1] - a[a2])
        for k in fits: single[k].append(a[k])
    out = {}
    for k, (a1, a2) in pairs.items():
        d = np.array(D[k])
        out[k] = {"estimate": fits[a1]["test_auc"] - fits[a2]["test_auc"], "ci95": [float(np.quantile(d, .025)), float(np.quantile(d, .975))],
                  "p_one_sided_le0": float(np.mean(d <= 0)), "n_boot": int(len(d))}
    sing = {k: {"auc": fits[k]["test_auc"], "ci95": [float(np.quantile(v, .025)), float(np.quantile(v, .975))],
                "share_draws_below_0.5": float(np.mean(np.array(v) < 0.5))} for k, v in single.items()}
    return out, sing


def perm_full(fit, n=1000):
    """Same as A.perm_test, but also returns the lower-tail p (AUROC at or below the observed value)."""
    rng = np.random.default_rng(A.SEED); X, y, tr, te = fit["_X"], fit["_y"], fit["_tr"], fit["_te"]
    from sklearn.pipeline import make_pipeline
    from sklearn.preprocessing import StandardScaler
    from sklearn.linear_model import LogisticRegression
    from sklearn.ensemble import GradientBoostingClassifier
    null = []
    for _ in range(n):
        yp = y.copy(); yp[tr] = rng.permutation(y[tr])
        m = make_pipeline(StandardScaler(), LogisticRegression(C=1.0, max_iter=5000)) if fit["selected"] == "logistic" else \
            GradientBoostingClassifier(n_estimators=200, random_state=A.SEED, **fit["best_params"])
        m.fit(X[tr], yp[tr]); null.append(roc_auc_score(y[te], m.predict_proba(X[te])[:, 1]))
    null = np.array(null); obs = fit["test_auc"]
    return {"p_one_sided": float((1 + np.sum(null >= obs)) / (n + 1)), "p_lower_tail": float((1 + np.sum(null <= obs)) / (n + 1)),
            "p_two_sided_doubled_min": float(min(1.0, 2 * min((1 + np.sum(null >= obs)) / (n + 1), (1 + np.sum(null <= obs)) / (n + 1)))),
            "null_q025": float(np.quantile(null, .025)), "null_q975": float(np.quantile(null, .975)), "null_mean": float(null.mean()),
            "null_median": float(np.median(null))}


def smd(a, b):
    a = np.asarray(a, float); b = np.asarray(b, float); a = a[~np.isnan(a)]; b = b[~np.isnan(b)]
    s = np.sqrt((a.var(ddof=1) + b.var(ddof=1)) / 2)
    return {"mean_a": float(a.mean()), "mean_b": float(b.mean()), "median_a": float(np.median(a)), "median_b": float(np.median(b)),
            "n_a": int(len(a)), "n_b": int(len(b)), "smd": float((a.mean() - b.mean()) / s) if s > 0 else None,
            "welch_p": float(stats.ttest_ind(a, b, equal_var=False).pvalue), "ks_p": float(stats.ks_2samp(a, b).pvalue)}


def midas_ranks(quarters, s, e):
    fr = []
    for q in quarters:
        f = sorted((MIDAS / q).glob("*.csv"))[0]
        d = pd.read_csv(f, dtype=str, keep_default_na=False, usecols=["Date", "Security", "Ticker", "McapRank", "TurnRank", "VolatilityRank", "PriceRank"])
        d["date"] = d.Date.str.strip().str[:8]
        d = d[(d.Security.str.strip() == "Stock") & (d.date >= s.replace("-", "")) & (d.date <= e.replace("-", ""))]
        for c in ["McapRank", "TurnRank", "VolatilityRank", "PriceRank"]:
            d[c] = pd.to_numeric(d[c], errors="coerce")
        d["tick"] = d.Ticker.str.strip().str.upper().str.replace(r"[/\- ]+", ".", regex=True)
        fr.append(d)
    d = pd.concat(fr)
    return d.groupby("tick")[["McapRank", "TurnRank", "VolatilityRank", "PriceRank"]].mean()


def main():
    t0 = time.time()
    R = {"note": "POST HOC (run 19 Dec 2026 after all original results were known); not registered; same code, seed, split, tests.",
         "seed": A.SEED}
    on, off, a16, a18 = A.assignments()
    pre = on[(on.Date >= "2016-04-01") & (on.Date <= "2016-09-30")]
    pre_stock = pre.groupby("Symbol")[FEATS].mean()
    mid = midas_ranks(["2016_q2", "2016_q3"], "2016-04-01", "2016-09-30")
    R["midas_rank_note"] = "MIDAS McapRank/TurnRank/VolatilityRank/PriceRank are market-wide deciles (1-10); stock mean over Apr-Sep 2016 trading days."

    # ---------------- (b) covariate balance, all assigned stocks, pre-pilot features -----------
    bal = {}
    allpre = pre_stock.join(a16.rename("grp"), how="right").join(mid, how="left")
    R["n_assigned"] = a16.value_counts().to_dict()
    R["n_assigned_with_preperiod_finra"] = allpre.dropna(subset=["log_orders"]).grp.value_counts().to_dict()
    R["n_assigned_with_midas_ranks"] = allpre.dropna(subset=["McapRank"]).grp.value_counts().to_dict()
    for g in ["G1", "G2", "G3"]:
        bal[f"{g}_vs_C"] = {c: smd(allpre.loc[allpre.grp == g, c], allpre.loc[allpre.grp == "C", c])
                            for c in FEATS + ["McapRank", "TurnRank", "VolatilityRank", "PriceRank"]}
    bal["G3_vs_G2"] = {c: smd(allpre.loc[allpre.grp == "G3", c], allpre.loc[allpre.grp == "G2", c])
                       for c in FEATS + ["McapRank", "TurnRank", "VolatilityRank", "PriceRank"]}
    # joint test: multinomial-free check, regress group indicator on all pre features (F-test via logistic LR test)
    import statsmodels.api as sm
    joint = {}
    for g in ["G1", "G2", "G3"]:
        sub = allpre[allpre.grp.isin([g, "C"])].dropna(subset=FEATS + ["McapRank", "TurnRank", "VolatilityRank", "PriceRank"])
        Xj = sm.add_constant((sub[FEATS + ["McapRank", "TurnRank", "VolatilityRank", "PriceRank"]] - sub[FEATS + ["McapRank", "TurnRank", "VolatilityRank", "PriceRank"]].mean()) /
                             sub[FEATS + ["McapRank", "TurnRank", "VolatilityRank", "PriceRank"]].std())
        mres = sm.Logit((sub.grp == g).astype(int), Xj).fit(disp=0)
        joint[f"{g}_vs_C"] = {"n": int(len(sub)), "LR_chi2": float(mres.llr), "df": int(mres.df_model), "p": float(mres.llr_pvalue)}
    sub = allpre[allpre.grp.isin(["G3", "G2"])].dropna(subset=FEATS + ["McapRank", "TurnRank", "VolatilityRank", "PriceRank"])
    cols = FEATS + ["McapRank", "TurnRank", "VolatilityRank", "PriceRank"]
    mres = sm.Logit((sub.grp == "G3").astype(int), sm.add_constant((sub[cols] - sub[cols].mean()) / sub[cols].std())).fit(disp=0)
    joint["G3_vs_G2"] = {"n": int(len(sub)), "LR_chi2": float(mres.llr), "df": int(mres.df_model), "p": float(mres.llr_pvalue)}
    R["balance_all_assigned_preperiod"] = bal
    R["balance_joint_logit_LR"] = joint
    print("balance done", round(time.time() - t0), flush=True)

    # ---------------- classifier windows: reproduce, ablate, test ------------------------------
    for w in ["primary", "placebo", "reversal"]:
        panel, assign = (on, a16) if w != "reversal" else (off, a18)
        df, attr = A.build(w, panel, assign)
        P = [c for c in df.columns if c.startswith("P_")]; O = [c for c in df.columns if c.startswith("O_")]
        EXEC = [c for c in O if ("log_ex_shares" in c or "log_orders" in c)]
        NB = ['O_quoted_spread_mean', 'O_quoted_spread_sd', 'O_log_quoted_mean', 'O_log_quoted_sd', 'O_log_depth_mean', 'O_log_depth_sd']
        sets = [("P", P), ("O", O), ("O_noexec", [c for c in O if c not in EXEC]),
                ("O_eff_realized_only", [c for c in O if c not in EXEC and c not in NB]),
                ("O_NBBO_only", NB), ("O_exec_only", EXEC), ("P_and_O_noexec", P + [c for c in O if c not in EXEC])]
        fits = {n: A.fit_set(df, c) for n, c in sets}
        out = {"n_stocks": int(len(df)), "feature_sets": {n: c for n, c in sets}, "attrition_kept": attr["kept"],
               "reproduction": {"P": [fits["P"]["test_auc"], STORED[w]["P"]["test_auc"]], "O": [fits["O"]["test_auc"], STORED[w]["O"]["test_auc"]]}}
        assert abs(fits["P"]["test_auc"] - STORED[w]["P"]["test_auc"]) < 1e-12 and abs(fits["O"]["test_auc"] - STORED[w]["O"]["test_auc"]) < 1e-12, "not reproduced"
        pairs = {"O_noexec_minus_P": ("O_noexec", "P"), "O_minus_O_noexec": ("O", "O_noexec"), "O_eff_realized_only_minus_P": ("O_eff_realized_only", "P"),
                 "O_NBBO_only_minus_P": ("O_NBBO_only", "P"), "O_exec_only_minus_P": ("O_exec_only", "P"), "O_minus_P": ("O", "P")}
        out["auc_differences"], out["single_auc_bootstrap"] = boot(fits, pairs)
        for n, f in fits.items():
            out[n] = pub(f)
            out[n]["permutation"] = perm_full(f) if n not in ("O",) else STORED[w]["O"]["permutation"]
            print(w, n, f["selected"], round(f["test_auc"], 4), out[n]["permutation"].get("p_one_sided"), out[n]["permutation"].get("p_lower_tail"), flush=True)
        # (b') G3 vs G2 balance in the matched classifier sample on pre-pilot features (placebo-window features ARE pre-pilot)
        te = fits["P"]["_te"]; tr = fits["P"]["_tr"]
        out["test_symbols"] = df.Symbol.iloc[te].tolist(); out["test_groups"] = {"G2": int((df.y.iloc[te] == 0).sum()), "G3": int((df.y.iloc[te] == 1).sum())}
        if w == "placebo":
            out["matched_balance_G3_vs_G2_preperiod_features"] = {c: smd(df.loc[df.y == 1, c], df.loc[df.y == 0, c]) for c in P + O}
        if w == "primary":
            # (c) 71 test stocks vs full sample on pre-pilot FINRA features and MIDAS ranks
            ts = df.Symbol.iloc[te].tolist(); ms = df.Symbol.tolist()
            base = allpre
            comp = {}
            for lab, ref in [("all_assigned_2397", base), ("all_G2_G3_assigned", base[base.grp.isin(["G2", "G3"])]),
                             ("G2_G3_without_matched_data", base[base.grp.isin(["G2", "G3"]) & ~base.index.isin(ms)])]:
                comp[f"test71_vs_{lab}"] = {c: smd(base.loc[ts, c], ref[c]) for c in FEATS + ["McapRank", "TurnRank", "VolatilityRank", "PriceRank"]}
            comp["matched_vs_unmatched_G2G3"] = {c: smd(base.loc[ms, c], base[base.grp.isin(["G2", "G3"]) & ~base.index.isin(ms)][c])
                                                  for c in FEATS + ["McapRank", "TurnRank", "VolatilityRank", "PriceRank"]}
            comp["n"] = {"test": len(ts), "matched": len(ms), "all_assigned": int(len(base)), "G2G3_assigned": int(base.grp.isin(["G2", "G3"]).sum())}
            comp["test_split_check_G3_share"] = float(np.mean(df.y.iloc[te]))
            out["test71_representativeness"] = comp
            # balance of G3 vs G2 inside the 71 test stocks, pre-pilot
            out["test71_G3_vs_G2_preperiod"] = {c: smd(base.loc[[s for s, y in zip(ts, df.y.iloc[te]) if y == 1], c],
                                                       base.loc[[s for s, y in zip(ts, df.y.iloc[te]) if y == 0], c]) for c in FEATS + ["McapRank", "PriceRank"]}
        R[w] = out
        print(w, "done", round(time.time() - t0), flush=True)
    R["runtime_seconds"] = round(time.time() - t0, 1)
    (OUT / "posthoc_tsp.json").write_text(json.dumps(R, indent=1, default=JD) + "\n")
    print("runtime", R["runtime_seconds"])


if __name__ == "__main__":
    main()
