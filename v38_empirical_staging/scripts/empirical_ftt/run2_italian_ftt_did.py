#!/usr/bin/env python3
"""Run 2: Italian Financial Transaction Tax (March 1, 2013, EUR 500M cutoff) & Pooled FR+IT Stacked DiD.

Outputs:
  - results/run2_italian_ftt.json
  - tables/tab_run2_italian_ftt.tex
"""
from __future__ import annotations

import json
import pandas as pd

from common_did import (
    DATA_DIR,
    RESULTS_DIR,
    TABLES_DIR,
    build_panel,
    ensure_dirs,
    fmt_coef,
    fmt_se,
    run_twoway_fe_did,
)

OUTCOMES = [
    ("log_turnover", "Log daily turnover", 3),
    ("vol_oc_bps", "Open-to-close vol (bps)", 2),
    ("vol_gk_bps", "Garman--Klass vol (bps)", 2),
    ("spread_cs_bps", "Corwin--Schultz spread (bps)", 2),
    ("intraday_share", "Intraday variance share", 3),
]


def main() -> None:
    ensure_dirs()
    univ = pd.read_csv(DATA_DIR / "ftt_universe.csv")

    # Italian FTT window: +/- 6 months around March 1, 2013
    it_univ = univ[univ["experiment"].isin(["IT_FTT_2013", "FR_IT_BOTH"])].copy()
    it_panel, it_audit = build_panel(it_univ, start="2012-09-01", end="2013-09-01")
    it_panel["post"] = (it_panel["Date"] >= pd.Timestamp("2013-03-01")).astype(int)

    dom = it_panel[it_panel["group"].isin(["treated", "control_domestic"])].copy()
    dom["treated_post"] = ((dom["group"] == "treated") & (dom["post"] == 1)).astype(int)

    for_df = it_panel[it_panel["group"].isin(["treated", "control_foreign"])].copy()
    for_df["treated_post"] = ((for_df["group"] == "treated") & (for_df["post"] == 1)).astype(int)

    # Stacked pooled FR + IT (vs. foreign DE/NL peers in each event cohort)
    fr_univ = univ[univ["experiment"].isin(["FR_FTT_2012", "FR_IT_BOTH"])].copy()
    fr_panel, _ = build_panel(fr_univ, start="2012-02-01", end="2013-02-01")
    fr_panel = fr_panel[fr_panel["group"].isin(["treated", "control_foreign"])].copy()
    fr_panel["post"] = (fr_panel["Date"] >= pd.Timestamp("2012-08-01")).astype(int)
    fr_panel["treated_post"] = ((fr_panel["group"] == "treated") & (fr_panel["post"] == 1)).astype(int)
    fr_panel["ticker"] = "FR_" + fr_panel["ticker"]
    fr_panel["Date"] = "FR_" + fr_panel["Date"].dt.strftime("%Y-%m-%d")

    it_stack = for_df.copy()
    it_stack["ticker"] = "IT_" + it_stack["ticker"]
    it_stack["Date"] = "IT_" + it_stack["Date"].dt.strftime("%Y-%m-%d")
    stacked = pd.concat([fr_panel, it_stack], ignore_index=True)

    out = {
        "experiment": "Italian FTT (Mar 1, 2013, EUR 500M cutoff) + Stacked FR/IT",
        "audit": it_audit,
        "domestic_control": {},
        "foreign_control": {},
        "stacked_fr_it": {},
    }
    for col, _, _ in OUTCOMES:
        out["domestic_control"][col] = run_twoway_fe_did(dom, col)
        out["foreign_control"][col] = run_twoway_fe_did(for_df, col)
        out["stacked_fr_it"][col] = run_twoway_fe_did(stacked, col)

    (RESULTS_DIR / "run2_italian_ftt.json").write_text(json.dumps(out, indent=2))

    lines = [
        r"\begin{table}[htbp]",
        r"\centering",
        r"\caption{Run~2: Italian FTT (March~1, 2013; EUR~500M cutoff) and stacked FR+IT difference-in-differences.}",
        r"\label{tab:run2_italian_ftt}",
        r"\footnotesize\setlength{\tabcolsep}{4pt}",
        r"\resizebox{\linewidth}{!}{%",
        r"\begin{tabular}{@{}lccc@{}}",
        r"\toprule",
        r"Outcome variable & IT vs.\ Domestic ($<$EUR~500M) & IT vs.\ Foreign (DE/NL) & Pooled FR+IT Stacked \\",
        r"\midrule",
    ]
    for col, label, dig in OUTCOMES:
        r1 = out["domestic_control"][col]
        r2 = out["foreign_control"][col]
        r3 = out["stacked_fr_it"][col]
        lines.append(f"{label} & {fmt_coef(r1, dig)} & {fmt_coef(r2, dig)} & {fmt_coef(r3, dig)} \\\\")
        lines.append(f" & {fmt_se(r1, dig)} & {fmt_se(r2, dig)} & {fmt_se(r3, dig)} \\\\[2pt]")
    n1, f1 = out["domestic_control"]["vol_oc_bps"]["n_obs"], out["domestic_control"]["vol_oc_bps"]["n_firms"]
    n2, f2 = out["foreign_control"]["vol_oc_bps"]["n_obs"], out["foreign_control"]["vol_oc_bps"]["n_firms"]
    n3, f3 = out["stacked_fr_it"]["vol_oc_bps"]["n_obs"], out["stacked_fr_it"]["vol_oc_bps"]["n_firms"]
    lines.extend([
        r"\midrule",
        r"Cohort-firm \& cohort-day FE & Yes & Yes & Yes \\",
        f"Firm-days (cohort-firms) & {n1:,} ({f1}) & {n2:,} ({f2}) & {n3:,} ({f3}) \\\\",
        r"\bottomrule",
        r"\end{tabular}}",
        r"\par\vspace{3pt}\noindent\parbox{\linewidth}{\scriptsize\emph{Notes:} Two-way fixed-effects DiD around the March~1, 2013 Italian FTT (0.12\% regulated-market end-of-day net acquisitions; intraday round-trips exempt) and cohort-stacked FR+IT specification against matched DE/NL peers. Two-way clustered SEs in parentheses. $^{***}p<0.01$, $^{**}p<0.05$, $^{*}p<0.10$.}",
        r"\end{table}",
    ])
    (TABLES_DIR / "tab_run2_italian_ftt.tex").write_text("\n".join(lines) + "\n")
    print("Run 2 (Italian FTT + Stacked DiD) completed:", RESULTS_DIR / "run2_italian_ftt.json")


if __name__ == "__main__":
    main()
