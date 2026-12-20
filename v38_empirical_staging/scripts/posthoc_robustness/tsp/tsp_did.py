#!/usr/bin/env python3
"""Tick Size Pilot difference-in-differences on the FINRA/CHX Appendix B.I stock-day panel.

Designs (each test group G1, G2, G3 separately against the Control group C):
 (a) turn-on: pre = 1 Apr-30 Sep 2016, post = 1 Nov 2016-30 Apr 2017 (the Oct 2016 phase-in month is
     dropped, so every treated stock is fully phased in throughout the post window);
 (b) turn-off: pre = 1 Apr-28 Sep 2018 (last pilot day), post = 1 Oct 2018-31 Mar 2019;
 (c) placebo: pre-pilot only (1 Apr-30 Sep 2016), fake post from 1 Jul 2016;
 (d) weekly event study around each stock's own phase-in date (first non-C day), weeks -12..+12,
     reference week -1, pre-period and phase-in month included.
Assignment: turn-on/placebo/event study use the label on the last October 2016 trading day (else the
stock's last label in Oct-Dec 2016); turn-off uses each stock's modal label in Apr-Sep 2018.
Estimator: stock FE + trading-day FE (alternating projections), Cameron-Gelbach-Miller two-way
clustered SEs (stock, day), t reference distribution with min(G)-1 df. Outcomes winsorized at
0.5/99.5% within each estimation sample. Outputs: results/tsp_did.json, results/TSP_SUMMARY.txt.
"""
import json, math, time
from pathlib import Path
import numpy as np, pandas as pd
from scipy import stats

import os
ROOT = Path(os.environ.get("POSTHOC_ROOT", Path(__file__).resolve().parents[3]))  # replication package root (read only)  # POST HOC copy
P = ROOT / "data" / "tick_size_pilot" / "panel"
RES = ROOT / "results"
OUTCOMES = ["quoted_spread", "eff_spread", "realized_sprd", "log_depth", "log_ex_shares", "log_orders"]

def load(months):
    fr = [pd.read_csv(P / f"stock_day_{m}.csv.gz", dtype={"Date": str, "Symbol": str, "label": str}) for m in months if (P / f"stock_day_{m}.csv.gz").exists()]
    df = pd.concat(fr, ignore_index=True)
    df["Date"] = pd.to_datetime(df["Date"], format="%Y%m%d")
    df["log_depth"] = np.log(df["depth"].where(df["depth"] > 0))
    df["log_ex_shares"] = np.log(df["ex_shares"].where(df["ex_shares"] > 0))
    df["log_orders"] = np.log(df["n_orders"].where(df["n_orders"] > 0))
    return df

def demean(X, fi, di, nf, nd, tol=1e-9, it=500):
    X = X.astype(float).copy()
    if X.ndim == 1: X = X[:, None]
    fc = np.bincount(fi, minlength=nf).astype(float); dc = np.bincount(di, minlength=nd).astype(float)
    for _ in range(it):
        prev = X.copy()
        for j in range(X.shape[1]):
            X[:, j] -= (np.bincount(fi, X[:, j], nf) / fc)[fi]
            X[:, j] -= (np.bincount(di, X[:, j], nd) / dc)[di]
        if np.max(np.abs(X - prev)) < tol: break
    return X

def twfe(df, y, xcols):
    sub = df[["Symbol", "Date", y] + xcols].dropna()
    lo, hi = sub[y].quantile([0.005, 0.995]); sub[y] = sub[y].clip(lo, hi)
    f, fi = np.unique(sub.Symbol.to_numpy(), return_inverse=True); d, di = np.unique(sub.Date.to_numpy(), return_inverse=True)
    Z = demean(sub[[y] + xcols].to_numpy(float), fi, di, len(f), len(d))
    yt, X = Z[:, 0], Z[:, 1:]
    A = X.T @ X
    if np.linalg.matrix_rank(A) < X.shape[1]:
        return None
    Ainv = np.linalg.inv(A); b = Ainv @ X.T @ yt; e = yt - X @ b; s = X * e[:, None]
    def meat(idx, G):
        S = np.zeros((G, X.shape[1]))
        for j in range(X.shape[1]): S[:, j] = np.bincount(idx, s[:, j], G)
        return (G / max(G - 1, 1)) * S.T @ S
    Mf, Md, Mh = meat(fi, len(f)), meat(di, len(d)), s.T @ s
    V = Ainv @ (Mf + Md - Mh) @ Ainv
    Vh = Ainv @ Mh @ Ainv
    var = np.where(np.diag(V) > 0, np.diag(V), np.diag(Vh))
    se = np.sqrt(var); t = b / se; dof = max(min(len(f), len(d)) - 1, 1)
    p = 2 * stats.t.sf(np.abs(t), dof)
    return [{"beta": float(b[k]), "se": float(se[k]), "t": float(t[k]), "p": float(p[k]), "n_obs": int(len(sub)),
             "n_stocks": int(len(f)), "n_days": int(len(d)), "mean_y_pre_control": None} for k in range(len(xcols))]

def did(df, group, post_from, label_col="grp"):
    s = df[df[label_col].isin(["C", group])].copy()
    s["D"] = ((s[label_col] == group) & (s.Date >= post_from)).astype(float)
    out = {}
    for y in OUTCOMES:
        r = twfe(s, y, ["D"])
        if r:
            r = r[0]; pre = s[(s[label_col] == "C") & (s.Date < post_from)][y]
            r["mean_y_pre_control"] = float(pre.mean()); out[y] = r
    return out

def main():
    t0 = time.time(); R = {"notes": __doc__}
    on_m = [f"2016{m:02d}" for m in range(4, 13)] + [f"2017{m:02d}" for m in range(1, 5)]
    off_m = [f"2018{m:02d}" for m in range(4, 13)] + [f"2019{m:02d}" for m in range(1, 4)]
    on = load(on_m)
    # assignment from end of phase-in
    pil = on[(on.Date >= "2016-10-01") & (on.Date <= "2016-12-31")].copy()
    pil["lab1"] = pil.label.str.split("|").str[-1]
    last_oct = pil[pil.Date == pil[pil.Date <= "2016-10-31"].Date.max()].set_index("Symbol").lab1
    later = pil.sort_values("Date").groupby("Symbol").lab1.last()
    assign = later.copy(); assign.update(last_oct)
    multi = int((on[on.Date >= "2016-11-01"].label.str.contains(r"\|")).sum())
    phase_in = pil[pil.lab1 != "C"].groupby("Symbol").Date.min()
    on["grp"] = on.Symbol.map(assign)
    on = on[on.grp.notna()].copy()
    # sample audit
    pre_mask = on.Date <= "2016-09-30"; post_mask = on.Date >= "2016-11-01"
    audit = {}
    for g in ["C", "G1", "G2", "G3"]:
        sy = set(assign[assign == g].index)
        last_day = on[on.grp == g].groupby("Symbol").Date.max()
        audit[g] = {"assigned_stocks": len(sy), "stocks_with_pre_data": int(on[pre_mask & (on.grp == g)].Symbol.nunique()),
                    "stocks_with_post_data": int(on[post_mask & (on.grp == g)].Symbol.nunique()),
                    "stocks_last_seen_before_2017-04-01": int((last_day < "2017-04-01").sum()),
                    "stock_days_turn_on_sample": int(on[(pre_mask | post_mask) & (on.grp == g)].shape[0])}
    R["turn_on_audit"] = audit; R["stock_days_with_two_labels_after_phase_in"] = multi
    R["phase_in_dates"] = {str(k.date()): int(v) for k, v in phase_in.value_counts().sort_index().items()}
    win = on[pre_mask | (post_mask & (on.Date <= "2017-04-30"))]
    R["turn_on"] = {g: did(win, g, pd.Timestamp("2016-11-01")) for g in ["G1", "G2", "G3"]}
    plc = on[on.Date <= "2016-09-30"]
    R["placebo_jul2016"] = {g: did(plc, g, pd.Timestamp("2016-07-01")) for g in ["G1", "G2", "G3"]}
    # event study around own phase-in date, weeks -12..+12 (control rows have no event dummies)
    ev = {}
    es = on[(on.Date >= "2016-07-01") & (on.Date <= "2017-01-31")].copy()
    es["pin"] = es.Symbol.map(phase_in)
    for g in ["G1", "G2", "G3"]:
        s = es[es.grp.isin(["C", g])].copy()
        s = s[(s.grp == "C") | s.pin.notna()]
        rel = ((s.Date - s.pin).dt.days // 7).where(s.grp == g)
        s = s[(s.grp == "C") | rel.between(-12, 12)]
        rel = rel.loc[s.index]
        cols = []
        for w in range(-12, 13):
            if w == -1: continue
            c = f"w{w}"; s[c] = (rel == w).astype(float); cols.append(c)
        ev[g] = {}
        for y in ["quoted_spread", "eff_spread", "log_ex_shares"]:
            r = twfe(s, y, cols)
            ev[g][y] = [{"week": int(c[1:]), **r[k]} for k, c in enumerate(cols)] if r else None
    R["event_study"] = ev
    del on, win, plc, es
    off = load(off_m)
    pre18 = off[off.Date <= "2018-09-28"].copy(); pre18["lab1"] = pre18.label.str.split("|").str[-1]
    assign18 = pre18.groupby("Symbol").lab1.agg(lambda s: s.value_counts().idxmax())
    off["grp"] = off.Symbol.map(assign18); off = off[off.grp.notna()]
    post18 = off[off.Date >= "2018-10-01"]
    R["turn_off_audit"] = {g: {"assigned_stocks": int((assign18 == g).sum()),
                               "stocks_with_post_data": int(post18[post18.grp == g].Symbol.nunique()),
                               "stock_days": int((off.grp == g).sum())} for g in ["C", "G1", "G2", "G3"]}
    R["turn_off_post_labels"] = post18.label.value_counts().to_dict()
    R["turn_off"] = {g: did(off, g, pd.Timestamp("2018-10-01")) for g in ["G1", "G2", "G3"]}
    R["runtime_seconds"] = round(time.time() - t0, 1)
    (RES / "tsp_did.json").write_text(json.dumps(R, indent=2, default=str))
    L = []
    for k in ["turn_on", "turn_off", "placebo_jul2016"]:
        L.append(f"== {k}")
        for g, res in R[k].items():
            for y, r in res.items():
                L.append(f"  {g} {y:14s} beta={r['beta']:+.5f} se={r['se']:.5f} t={r['t']:+.2f} p={r['p']:.4f} n={r['n_obs']} stocks={r['n_stocks']} days={r['n_days']} pre-ctrl-mean={r['mean_y_pre_control']:.5g}")
    for g, d in R["event_study"].items():
        for y, rows in d.items():
            if rows is None: continue
            pre = [r for r in rows if r["week"] < -1]; post = [r for r in rows if r["week"] >= 0]
            L.append(f"  event {g} {y}: pre-weeks p<0.05 {sum(r['p'] < 0.05 for r in pre)}/{len(pre)}; post-weeks p<0.05 {sum(r['p'] < 0.05 for r in post)}/{len(post)}")
    (RES / "TSP_SUMMARY.txt").write_text("\n".join(L) + "\n")
    print("\n".join(L)); print("runtime", R["runtime_seconds"])

if __name__ == "__main__":
    main()
