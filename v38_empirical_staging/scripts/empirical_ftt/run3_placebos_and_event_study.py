#!/usr/bin/env python3
"""Run 3: French FTT identification diagnostics (revised).

Changes from the staged version (verification findings EMP-1, EMP-2, EMP-4):
  * Pooled weekly event study: ONE two-way FE regression with all lead/lag dummies (weeks -12..+12
    around Aug 1, 2012; reference week -1; firm-days outside the window dropped rather than binned),
    CGM two-way clustered covariance, and a joint Wald test of the 11 pre-period leads.
  * Calendar-matched seasonality check: the same pooled event study around Aug 1, 2011 (no tax).
  * Fake-date placebo strictly before the Jan 29, 2012 announcement: Aug 1, 2011-Jan 27, 2012 window,
    fake post from Nov 1, 2011.
  * Anticipation test (formerly labelled a fake-date placebo): pre-tax window Aug 1, 2011-Jul 31, 2012,
    post from Feb 1, 2012 (after the announcement, before implementation).
  * Clean pre-announcement baseline: pre = Aug 1, 2011-Jan 27, 2012, post = Aug 1, 2012-Jan 31, 2013,
    announcement period Feb-Jul 2012 dropped; and a three-period model with separate announcement
    (Feb-Jul 2012) and implementation (Aug 2012-Jan 2013) dummies against the pre-announcement base.
  * Control-split placebo (formerly 'fake cutoff'): DE/NL controls split into alphabetical halves.
  * Data quality: share of firm-days with a stale open (Open equal to the previous close) by group.
Outputs: results/run3_placebos.json, tables/tab_run3_placebos.tex, figures/fig_ftt_event_study.pdf,
figures/fig_ftt_placebo_battery.pdf.
"""
from __future__ import annotations

import json
from typing import Dict, List

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

from common_did import (DATA_DIR, FIGURES_DIR, RESULTS_DIR, TABLES_DIR, build_panel, download_ticker_ohlcv,
                        ensure_dirs, fmt_coef, fmt_se, run_twoway_fe_did, run_twoway_fe_multi, wald_joint_zero)

W = 12


def pooled_event_study(df: pd.DataFrame, event: pd.Timestamp, y: str) -> Dict:
    work = df.copy()
    rel = (work["Date"] - event).dt.days // 7
    work = work[rel.between(-W, W)].copy()
    rel = rel.loc[work.index]
    cols = []
    for w in range(-W, W + 1):
        if w == -1:
            continue
        c = f"ev_{w}"
        work[c] = ((work["group"] == "treated") & (rel == w)).astype(float)
        cols.append(c)
    res = run_twoway_fe_multi(work, y, cols)
    weeks = [int(c.split("_")[1]) for c in cols]
    lead_idx = [k for k, w in enumerate(weeks) if w < -1]
    rows = [{"week": w, "beta": float(res["beta"][k]), "se": float(res["se"][k]), "p_val": float(res["p"][k])} for k, w in enumerate(weeks)]
    rows.append({"week": -1, "beta": 0.0, "se": 0.0, "p_val": 1.0})
    rows.sort(key=lambda r: r["week"])
    return {"rows": rows, "pretrend_wald": wald_joint_zero(res, lead_idx), "n_obs": res["n_obs"], "n_firms": res["n_firms"], "n_dates": res["n_dates"]}


def did_window(df, start, end, post_from, drop=None):
    s = df[(df["Date"] >= start) & (df["Date"] <= end)].copy()
    if drop:
        s = s[~((s["Date"] >= drop[0]) & (s["Date"] <= drop[1]))]
    s["treated_post"] = ((s["group"] == "treated") & (s["Date"] >= post_from)).astype(int)
    return {y: run_twoway_fe_did(s, y) for y in ["log_turnover", "vol_oc_bps"]}


def three_period(df, y):
    s = df[(df["Date"] >= "2011-08-01") & (df["Date"] <= "2013-01-31")].copy()
    tr = (s["group"] == "treated")
    s["ann"] = (tr & (s["Date"] >= "2012-02-01") & (s["Date"] < "2012-08-01")).astype(float)
    s["impl"] = (tr & (s["Date"] >= "2012-08-01")).astype(float)
    r = run_twoway_fe_multi(s, y, ["ann", "impl"])
    d = np.array([-1.0, 1.0])
    diff = float(d @ r["beta"]); se_d = float(np.sqrt(max(d @ r["V"] @ d, 0)))
    from scipy import stats
    p_d = float(2 * stats.t.sf(abs(diff / se_d), r["dof"])) if se_d > 0 else float("nan")
    return {"announcement": {"beta": float(r["beta"][0]), "se": float(r["se"][0]), "p_val": float(r["p"][0])},
            "implementation": {"beta": float(r["beta"][1]), "se": float(r["se"][1]), "p_val": float(r["p"][1])},
            "impl_minus_ann": {"beta": diff, "se": se_d, "p_val": p_d}, "n_obs": r["n_obs"], "n_firms": r["n_firms"]}


def stale_open_share(univ: pd.DataFrame, start: str, end: str) -> Dict[str, float]:
    out = {}
    for g, sub in univ.groupby("group"):
        shares = []
        for t in sub["ticker"]:
            d = download_ticker_ohlcv(t, start, end)
            if d.empty:
                continue
            d = d.sort_values("Date")
            prev = d["Close"].shift(1)
            ok = prev.notna()
            shares.append(float((np.isclose(d.loc[ok, "Open"], prev[ok], rtol=0, atol=1e-9)).mean()))
        out[g] = {"median": float(np.median(shares)), "mean": float(np.mean(shares)), "n_tickers": len(shares),
                  "n_above_0.15": int(sum(x > 0.15 for x in shares))}
    return out


def main() -> None:
    ensure_dirs()
    univ = pd.read_csv(DATA_DIR / "ftt_universe.csv")
    fr_univ = univ[univ["experiment"].isin(["FR_FTT_2012", "FR_IT_BOTH"])].copy()
    panel, audit = build_panel(fr_univ, start="2011-08-01", end="2013-02-01")
    fr_for = panel[panel["group"].isin(["treated", "control_foreign"])].copy()
    fr_dom = panel[panel["group"].isin(["treated", "control_domestic"])].copy()

    es = {y: pooled_event_study(fr_for[(fr_for["Date"] >= "2012-04-01") & (fr_for["Date"] <= "2012-12-31")], pd.Timestamp("2012-08-01"), y)
          for y in ["log_turnover", "vol_oc_bps"]}
    # calendar-matched year-earlier window (no tax): needs Feb-Dec 2011 data
    p11, audit11 = build_panel(fr_univ, start="2011-02-01", end="2012-01-28")
    f11 = p11[p11["group"].isin(["treated", "control_foreign"])].copy()
    es11 = {y: pooled_event_study(f11[(f11["Date"] >= "2011-04-01") & (f11["Date"] <= "2011-12-31")], pd.Timestamp("2011-08-01"), y)
            for y in ["log_turnover", "vol_oc_bps"]}

    out = {
        "audit": audit, "audit_2011": audit11,
        "event_study_pooled": es, "event_study_pooled_2011_calendar_placebo": es11,
        "placebo_fake_date_nov2011": did_window(fr_for, "2011-08-01", "2012-01-27", pd.Timestamp("2011-11-01")),
        "anticipation_feb2012": did_window(fr_for, "2011-08-01", "2012-07-31", pd.Timestamp("2012-02-01")),
        "announcement_window": did_window(fr_for, "2011-11-01", "2012-04-30", pd.Timestamp("2012-01-30")),
        "clean_baseline_foreign": did_window(fr_for, "2011-08-01", "2013-01-31", pd.Timestamp("2012-08-01"), drop=("2012-01-28", "2012-07-31")),
        "clean_baseline_domestic": did_window(fr_dom, "2011-08-01", "2013-01-31", pd.Timestamp("2012-08-01"), drop=("2012-01-28", "2012-07-31")),
        "three_period_foreign": {y: three_period(fr_for, y) for y in ["log_turnover", "vol_oc_bps"]},
        "three_period_domestic": {y: three_period(fr_dom, y) for y in ["log_turnover", "vol_oc_bps"]},
    }
    ctrl = panel[(panel["group"] == "control_foreign") & (panel["Date"] >= "2012-02-01")].copy()
    tick = sorted(ctrl["ticker"].unique()); half = set(tick[: len(tick) // 2])
    ctrl["treated_post"] = (ctrl["ticker"].isin(half) & (ctrl["Date"] >= "2012-08-01")).astype(int)
    out["placebo_control_split"] = {y: run_twoway_fe_did(ctrl, y) for y in ["log_turnover", "vol_oc_bps"]}
    out["placebo_control_split_first_half"] = sorted(half)
    out["stale_open_share_2011_2013"] = stale_open_share(univ, "2011-08-01", "2013-02-01")
    (RESULTS_DIR / "run3_placebos.json").write_text(json.dumps(out, indent=2))

    # Figure 1: pooled event study (2012) with the calendar-matched 2011 window
    fig, axes = plt.subplots(1, 2, figsize=(10.5, 3.8), constrained_layout=True)
    for ax, y, title, ylab in [(axes[0], "log_turnover", "A. Log daily turnover (total volume)", r"$\hat{\beta}_\tau$ (log turnover)"),
                               (axes[1], "vol_oc_bps", "B. Open-to-close volatility (bps)", r"$\hat{\beta}_\tau$ (bps)")]:
        for res, lab, col, off in [(es[y], "2012 (FTT, Aug 1)", "#1f4e79", 0.0), (es11[y], "2011 (no tax, Aug 1)", "#9a9a9a", 0.25)]:
            r = res["rows"]
            ax.errorbar([x["week"] + off for x in r], [x["beta"] for x in r], yerr=[1.96 * x["se"] for x in r],
                        fmt="o-", color=col, ecolor=col, elinewidth=0.9, capsize=2, ms=3.5, label=lab)
        ax.axhline(0, color="#666666", lw=0.9, ls="--"); ax.axvline(-0.5, color="#111111", lw=1.0, ls=":")
        ax.set_title(title, fontsize=10, fontweight="bold"); ax.set_xlabel("Event week relative to August 1"); ax.set_ylabel(ylab)
        ax.grid(alpha=0.25); ax.legend(fontsize=8, loc="lower left")
    fig.savefig(FIGURES_DIR / "fig_ftt_event_study.pdf"); plt.close(fig)

    fig, axes = plt.subplots(1, 2, figsize=(9.5, 3.4), constrained_layout=True)
    labels = ["Fake date\n(Nov 2011)", "Anticipation\n(Feb 2012)", "Announcement\n(Jan 2012)", "Control split\n(DE/NL halves)", "Clean baseline\n(FR vs DE/NL)"]
    keys = ["placebo_fake_date_nov2011", "anticipation_feb2012", "announcement_window", "placebo_control_split", "clean_baseline_foreign"]
    for ax, y, title, col in [(axes[0], "log_turnover", "Log turnover", "#1f4e79"), (axes[1], "vol_oc_bps", "Open-to-close vol (bps)", "#a8322d")]:
        recs = [out[k][y] for k in keys]
        x = np.arange(len(labels))
        ax.axhline(0, color="#555555", lw=0.9, ls="--")
        ax.errorbar(x, [r["beta"] for r in recs], yerr=[1.96 * r["se"] for r in recs], fmt="s", color=col, capsize=4, ms=5, lw=1.3)
        ax.set_xticks(x); ax.set_xticklabels(labels, fontsize=7.5); ax.set_title(title, fontsize=10, fontweight="bold"); ax.grid(alpha=0.25, axis="y")
    fig.savefig(FIGURES_DIR / "fig_ftt_placebo_battery.pdf"); plt.close(fig)

    def row(name, k):
        a, b = out[k]["log_turnover"], out[k]["vol_oc_bps"]
        return [f"{name} & {fmt_coef(a, 3)} & {fmt_coef(b, 2)} \\\\", f" & {fmt_se(a, 3)} & {fmt_se(b, 2)} \\\\[2pt]"]
    def row3(name, key, part):
        a, b = out[key]["log_turnover"][part], out[key]["vol_oc_bps"][part]
        aa = {"beta": a["beta"], "se": a["se"], "p_val": a["p_val"]}; bb = {"beta": b["beta"], "se": b["se"], "p_val": b["p_val"]}
        return [f"{name} & {fmt_coef(aa, 3)} & {fmt_coef(bb, 2)} \\\\", f" & {fmt_se(aa, 3)} & {fmt_se(bb, 2)} \\\\[2pt]"]
    pt = es["log_turnover"]["pretrend_wald"]; pv = es["vol_oc_bps"]["pretrend_wald"]
    lines = [r"\begin{table}[htbp]", r"\centering",
             r"\caption{Run~3: identification diagnostics for the French FTT (treated French firms vs.\ DE/NL peers unless noted).}",
             r"\label{tab:run3_placebos}", r"\footnotesize", r"\resizebox{\linewidth}{!}{%", r"\begin{tabular}{@{}lcc@{}}", r"\toprule",
             r"Specification & Log daily turnover & Open-to-close vol (bps) \\", r"\midrule"]
    lines += row(r"Fake-date placebo (Nov~1, 2011; pre-announcement only)", "placebo_fake_date_nov2011")
    lines += row(r"Anticipation (Feb~1, 2012; pre-implementation only)", "anticipation_feb2012")
    lines += row(r"Announcement window (Jan~29, 2012)", "announcement_window")
    lines += row(r"Control-split placebo (alphabetical DE/NL halves)", "placebo_control_split")
    lines += row(r"Clean baseline vs.\ DE/NL (Aug 2011--Jan 2012 base)", "clean_baseline_foreign")
    lines += row(r"Clean baseline vs.\ domestic FR", "clean_baseline_domestic")
    lines += row3(r"Three-period vs.\ DE/NL: announcement (Feb--Jul 2012)", "three_period_foreign", "announcement")
    lines += row3(r"Three-period vs.\ DE/NL: implementation (Aug 2012--Jan 2013)", "three_period_foreign", "implementation")
    lines += [r"\midrule",
              f"Pooled event study, joint test of 11 leads & $F={pt['F']:.2f}$, $p={pt['p_F']:.3f}$ & $F={pv['F']:.2f}$, $p={pv['p_F']:.3f}$ \\\\",
              f"Universe coverage (loaded / curated universe) & \\multicolumn{{2}}{{c}}{{{audit['loaded_tickers']} / {audit['requested_tickers']} tickers}} \\\\",
              r"\bottomrule", r"\end{tabular}}",
              r"\par\vspace{3pt}\noindent\parbox{\linewidth}{\scriptsize\emph{Notes:} Two-way fixed-effects estimates with Cameron--Gelbach--Miller two-way clustered standard errors in parentheses; $^{***}p<0.01$, $^{**}p<0.05$, $^{*}p<0.10$. Clean baseline: Aug~1, 2011--Jan~27, 2012 versus Aug~1, 2012--Jan~31, 2013, dropping the Feb--Jul 2012 announcement period. Three-period: separate announcement and implementation dummies against the pre-announcement base. The joint lead test uses the pooled event study of Main Figure~\ref{M-fig:ftt_empirical_runs}.}",
              r"\end{table}"]
    (TABLES_DIR / "tab_run3_placebos.tex").write_text("\n".join(lines) + "\n")
    print("Run 3 (revised diagnostics) completed:", RESULTS_DIR / "run3_placebos.json")


if __name__ == "__main__":
    main()
