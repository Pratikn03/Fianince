#!/usr/bin/env python3
"""Run 1: French Financial Transaction Tax (August 1, 2012, EUR 1B cutoff) Difference-in-Differences.

Compares treated French equities (>= EUR 1B) against:
  (A) Untreated domestic French equities (< EUR 1B)
  (B) Matched German/Dutch European peers (DAX/AEX, no FTT)
Outputs:
  - results/run1_french_ftt.json
  - tables/tab_run1_french_ftt.tex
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
    sub_univ = univ[univ["experiment"].isin(["FR_FTT_2012", "FR_IT_BOTH"])].copy()

    # Window: +/- 6 months around August 1, 2012
    panel, audit = build_panel(sub_univ, start="2012-02-01", end="2013-02-01")
    panel["post"] = (panel["Date"] >= pd.Timestamp("2012-08-01")).astype(int)

    # Spec A: Treated FR vs Untreated Domestic FR
    dom = panel[panel["group"].isin(["treated", "control_domestic"])].copy()
    dom["treated_post"] = ((dom["group"] == "treated") & (dom["post"] == 1)).astype(int)

    # Spec B: Treated FR vs Foreign DE/NL peers
    for_df = panel[panel["group"].isin(["treated", "control_foreign"])].copy()
    for_df["treated_post"] = ((for_df["group"] == "treated") & (for_df["post"] == 1)).astype(int)

    out = {"experiment": "French FTT (Aug 1, 2012, EUR 1B cutoff)", "audit": audit, "domestic_control": {}, "foreign_control": {}}
    for col, _, _ in OUTCOMES:
        out["domestic_control"][col] = run_twoway_fe_did(dom, col)
        out["foreign_control"][col] = run_twoway_fe_did(for_df, col)

    (RESULTS_DIR / "run1_french_ftt.json").write_text(json.dumps(out, indent=2))

    # Build publication-ready LaTeX table fragment
    lines = [
        r"\begin{table}[htbp]",
        r"\centering",
        r"\caption{Run~1: French FTT (August~1, 2012; EUR~1B cutoff) difference-in-differences.}",
        r"\label{tab:run1_french_ftt}",
        r"\footnotesize",
        r"\resizebox{\linewidth}{!}{%",
        r"\begin{tabular}{@{}lcc@{}}",
        r"\toprule",
        r"Outcome variable & Treated FR vs.\ Domestic FR ($<$EUR~1B) & Treated FR vs.\ Foreign Peers (DE/NL) \\",
        r"\midrule",
    ]
    for col, label, dig in OUTCOMES:
        r_dom = out["domestic_control"][col]
        r_for = out["foreign_control"][col]
        lines.append(f"{label} & {fmt_coef(r_dom, dig)} & {fmt_coef(r_for, dig)} \\\\")
        lines.append(f" & {fmt_se(r_dom, dig)} & {fmt_se(r_for, dig)} \\\\[2pt]")
    n_dom = out["domestic_control"]["vol_oc_bps"]["n_obs"]
    f_dom = out["domestic_control"]["vol_oc_bps"]["n_firms"]
    n_for = out["foreign_control"]["vol_oc_bps"]["n_obs"]
    f_for = out["foreign_control"]["vol_oc_bps"]["n_firms"]
    lines.extend([
        r"\midrule",
        r"Firm \& trading-day FE & Yes & Yes \\",
        f"Firm-days (firms) & {n_dom:,} ({f_dom}) & {n_for:,} ({f_for}) \\\\",
        r"\bottomrule",
        r"\end{tabular}}",
        r"\par\vspace{3pt}\noindent\parbox{\linewidth}{\scriptsize\emph{Notes:} Two-way fixed-effects DiD estimates over February~1, 2012--January~31, 2013 around the August~1, 2012 French FTT implementation (0.20\% on end-of-day net acquisitions; intraday round-trips exempt). Cameron--Gelbach--Miller two-way clustered standard errors (firm and trading day) in parentheses. $^{***}p<0.01$, $^{**}p<0.05$, $^{*}p<0.10$.}",
        r"\end{table}",
    ])
    (TABLES_DIR / "tab_run1_french_ftt.tex").write_text("\n".join(lines) + "\n")
    print("Run 1 (French FTT DiD) completed:", RESULTS_DIR / "run1_french_ftt.json")


if __name__ == "__main__":
    main()
