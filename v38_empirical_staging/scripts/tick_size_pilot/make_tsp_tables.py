#!/usr/bin/env python3
"""LaTeX tables for the Tick Size Pilot DiD and the Idea A classifier, generated from
results/tsp_did.json, results/tsp_did_heterogeneity.json and results/idea_a_classifier.json."""
import json
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
R = json.loads((ROOT / "results" / "tsp_did.json").read_text())
H = json.loads((ROOT / "results" / "tsp_did_heterogeneity.json").read_text())
A = json.loads((ROOT / "results" / "idea_a_classifier.json").read_text())
T = ROOT / "tables"

def star(p):
    return "^{***}" if p < 0.01 else ("^{**}" if p < 0.05 else ("^{*}" if p < 0.10 else ""))
def cell(r, d=3):
    return f"${r['beta']:+.{d}f}{star(r['p'])}$"
def se(r, d=3):
    return f"$({r['se']:.{d}f})$"
G = ["G1", "G2", "G3"]

# ---- compact main-text table ----
rows = [("Log quoted spread$^\\dagger$", H["turn_on_all"], H["turn_off_all"], "log_quoted_spread"),
        ("Log effective spread$^\\dagger$", H["turn_on_all"], H["turn_off_all"], "log_eff_spread"),
        ("Log depth at NBBO", R["turn_on"], R["turn_off"], "log_depth"),
        ("Log executed shares", R["turn_on"], R["turn_off"], "log_ex_shares")]
L = [r"\begin{table}[!hbp]", r"\centering", r"\caption{SEC Tick Size Pilot: randomized evidence (FINRA/CHX Appendix~B.I order-level records).}", r"\label{tab:tsp_main}",
     r"\footnotesize\setlength{\tabcolsep}{4pt}", r"\resizebox{\linewidth}{!}{%", r"\begin{tabular}{@{}lcccccc@{}}", r"\toprule",
     r"\multicolumn{7}{@{}l}{\emph{Panel A. Difference-in-differences, test group vs.\ control}} \\[2pt]",
     r" & \multicolumn{3}{c}{Phase-in (Apr--Sep 2016 vs.\ Nov 2016--Apr 2017)} & \multicolumn{3}{c}{End of pilot (Apr--Sep 2018 vs.\ Oct 2018--Mar 2019)} \\",
     r"\cmidrule(lr){2-4}\cmidrule(lr){5-7}", r"Outcome & G1 & G2 & G3 & G1 & G2 & G3 \\", r"\midrule"]
for lab, on, off, y in rows:
    L.append(f"{lab} & " + " & ".join(cell(on[g][y]) for g in G) + " & " + " & ".join(cell(off[g][y]) for g in G) + r" \\")
    L.append(" & " + " & ".join(se(on[g][y]) for g in G) + " & " + " & ".join(se(off[g][y]) for g in G) + r" \\[1pt]")
L += [r"\midrule", r"\multicolumn{7}{@{}l}{\emph{Panel B. Classifying G3 vs.\ G2 stocks (held-out test AUROC; 0.5 = chance)}} \\[2pt]",
      r"Feature set & \multicolumn{2}{c}{Nov 2016--Apr 2017} & \multicolumn{2}{c}{Placebo: Apr--Sep 2016} & \multicolumn{2}{c}{After pilot: Oct 2018--Mar 2019} \\", r"\midrule"]
for lab, k in [("Public daily prices and volume (P)", "P"), ("P plus NBBO spread and depth", "P_NBBO"), ("Order-level records (O)", "O")]:
    L.append(f"{lab} & " + " & ".join(rf"\multicolumn{{2}}{{c}}{{${A[w][k]['test_auc']:.3f}$ ($p={A[w][k]['permutation']['p_one_sided']:.3f}$)}}" for w in ["primary", "placebo", "reversal"]) + r" \\")
d = A["primary"]["auc_differences"]["O_minus_P"]
L += ["AUROC(O) $-$ AUROC(P) & " + " & ".join(rf"\multicolumn{{2}}{{c}}{{${A[w]['auc_differences']['O_minus_P']['estimate']:+.3f}$ $[{A[w]['auc_differences']['O_minus_P']['ci95'][0]:+.3f}, {A[w]['auc_differences']['O_minus_P']['ci95'][1]:+.3f}]$}}" for w in ["primary", "placebo", "reversal"]) + r" \\",
      r"\bottomrule", r"\end{tabular}}",
      rf"\par\vspace{{3pt}}\noindent\parbox{{\linewidth}}{{\scriptsize\emph{{Notes:}} Panel~A: stock and trading-day fixed effects, Cameron--Gelbach--Miller two-way clustered standard errors in parentheses; ${str(R['turn_on_audit']['C']['assigned_stocks']//1000)+'{,}'+str(R['turn_on_audit']['C']['assigned_stocks']%1000).zfill(3)}$ control and ${R['turn_on_audit']['G1']['assigned_stocks']}$/${R['turn_on_audit']['G2']['assigned_stocks']}$/${R['turn_on_audit']['G3']['assigned_stocks']}$ test stocks assigned (FINRA labels), kept until they stop trading; the October~2016 phase-in month is dropped. Outcomes are measured at FINRA-reported venues and the Chicago Stock Exchange only. $^\dagger$Log spread specifications were added after the dollar-level results (Online Supplement Table~\ref{{tab:tsp_full}}). Panel~B: classifiers fixed in a written pre-analysis plan before training; one-sided permutation $p$ in parentheses (unadjusted for multiplicity across windows and feature sets); bracket: two-sided stock-level bootstrap 95\% interval; ${A['primary']['O']['n_test']}$ test stocks (${A['placebo']['O']['n_test']}$ in the placebo window); matched sample of stocks with public daily data. $^{{***}}p<0.01$, $^{{**}}p<0.05$, $^{{*}}p<0.10$.}}".replace("{tab:tsp_full}", "{S-tab:tsp_full}"),
      r"\end{table}"]
(T / "tab_tsp_main.tex").write_text("\n".join(L) + "\n")

# ---- full supplement table: all outcomes, all designs ----
Y = [("quoted_spread", "Quoted spread (\\$)", 4), ("eff_spread", "Effective spread (\\$)", 4), ("realized_sprd", "Realized spread (\\$)$^\\ddagger$", 4),
     ("log_depth", "Log depth at NBBO", 3), ("log_ex_shares", "Log executed shares", 3), ("log_orders", "Log orders received", 3)]
L = [r"\begin{table}[!tbp]", r"\centering", r"\caption{Tick Size Pilot difference-in-differences: all outcomes, designs and groups (dollar levels as first specified; logs in Main Table~\ref{M-tab:tsp_main}).}", r"\label{tab:tsp_full}",
     r"\scriptsize\setlength{\tabcolsep}{3pt}", r"\resizebox{\linewidth}{!}{%", r"\begin{tabular}{@{}lccccccccc@{}}", r"\toprule",
     r" & \multicolumn{3}{c}{Phase-in} & \multicolumn{3}{c}{End of pilot} & \multicolumn{3}{c}{Placebo (Jul~1, 2016)} \\",
     r"\cmidrule(lr){2-4}\cmidrule(lr){5-7}\cmidrule(lr){8-10}", r"Outcome & G1 & G2 & G3 & G1 & G2 & G3 & G1 & G2 & G3 \\", r"\midrule"]
for y, lab, dd in Y:
    L.append(f"{lab} & " + " & ".join(cell(R[k][g][y], dd) for k in ["turn_on", "turn_off", "placebo_jul2016"] for g in G) + r" \\")
    L.append(" & " + " & ".join(se(R[k][g][y], dd) for k in ["turn_on", "turn_off", "placebo_jul2016"] for g in G) + r" \\[1pt]")
L += [r"\midrule", r"\multicolumn{10}{@{}l}{\emph{Phase-in, split by pre-pilot median quoted spread (added after the level results)}} \\[2pt]"]
for b, bl in [("narrow_lt_5c", "Below \\$0.05 (tick binds)"), ("wide_ge_5c", "\\$0.05 or wider")]:
    for y, lab in [("log_quoted_spread", "log quoted spread"), ("log_eff_spread", "log effective spread"), ("log_depth", "log depth")]:
        hb = H["turn_on_by_bin"][b]
        L.append(f"{bl}: {lab} & " + " & ".join(cell(hb[g][y]) for g in G) + r" & \multicolumn{6}{c}{} \\")
L += [r"\bottomrule", r"\end{tabular}}",
      rf"\par\vspace{{3pt}}\noindent\parbox{{\linewidth}}{{\scriptsize\emph{{Notes:}} Stock and trading-day fixed effects; Cameron--Gelbach--Miller two-way clustered standard errors in parentheses; outcomes winsorized at 0.5/99.5\%. Phase-in: Apr--Sep 2016 vs.\ Nov 2016--Apr 2017; end of pilot: Apr--28 Sep 2018 vs.\ Oct 2018--Mar 2019; placebo: Apr--Sep 2016 with a fake post period from July~1, 2016. Stocks per bin (C/G1/G2/G3): below \$0.05, {'/'.join(str(H['bin_counts_turn_on']['narrow_lt_5c'][g]) for g in ['C','G1','G2','G3'])}; \$0.05 or wider, {'/'.join(str(H['bin_counts_turn_on']['wide_ge_5c'][g]) for g in ['C','G1','G2','G3'])}. $^\ddagger$Read from the field name \texttt{{WARS\_Ex\_TC}}. $^{{***}}p<0.01$, $^{{**}}p<0.05$, $^{{*}}p<0.10$.}}",
      r"\end{table}"]
(T / "tab_tsp_full.tex").write_text("\n".join(L) + "\n")

# ---- Idea A full table ----
L = [r"\begin{table}[!tbp]", r"\centering", r"\caption{Classifying Tick Size Pilot G3 vs.\ G2 stocks: all feature sets, windows and balance tests.}", r"\label{tab:idea_a_full}",
     r"\scriptsize\setlength{\tabcolsep}{4pt}", r"\resizebox{\linewidth}{!}{%", r"\begin{tabular}{@{}lccc@{}}", r"\toprule",
     r" & Nov 2016--Apr 2017 & Placebo: Apr--Sep 2016 & After pilot: Oct 2018--Mar 2019 \\", r"\midrule"]
names = [("P", "Public daily prices and volume (P)"), ("P_NBBO", "P plus NBBO spread and depth"), ("O", "Order-level records (O)"), ("O_exec", "O without NBBO features"), ("P_and_O", "P and O together")]
for k, lab in names:
    L.append(f"{lab} & " + " & ".join(f"${A[w][k]['test_auc']:.3f}$ ($p={A[w][k]['permutation']['p_one_sided']:.3f}$)" for w in ["primary", "placebo", "reversal"]) + r" \\")
L.append(r"\midrule")
for k, lab in [("O_minus_P", "AUROC(O) $-$ AUROC(P)"), ("PNBBO_minus_P", "AUROC(P+NBBO) $-$ AUROC(P)"), ("O_minus_PNBBO", "AUROC(O) $-$ AUROC(P+NBBO)")]:
    L.append(f"{lab} & " + " & ".join(f"${A[w]['auc_differences'][k]['estimate']:+.3f}$ $[{A[w]['auc_differences'][k]['ci95'][0]:+.3f}, {A[w]['auc_differences'][k]['ci95'][1]:+.3f}]$" for w in ["primary", "placebo", "reversal"]) + r" \\")
L.append(r"\midrule")
L.append("Stocks kept, G2 / G3 & " + " & ".join(f"${A[w]['attrition']['kept']['G2']}$ / ${A[w]['attrition']['kept']['G3']}$" for w in ["primary", "placebo", "reversal"]) + r" \\")
L.append("Assigned, G2 / G3 & " + " & ".join(f"${A[w]['attrition']['assigned']['G2']}$ / ${A[w]['attrition']['assigned']['G3']}$" for w in ["primary", "placebo", "reversal"]) + r" \\")
L.append("Survival balance, Fisher $p$ & " + " & ".join(f"${A[w]['attrition']['balance_survival']['fisher_two_sided_p']:.3f}$" for w in ["primary", "placebo", "reversal"]) + r" \\")
L += [r"\bottomrule", r"\end{tabular}}",
      r"\par\vspace{3pt}\noindent\parbox{\linewidth}{\scriptsize\emph{Notes:} Held-out test AUROC with one-sided permutation $p$ (1{,}000 label shuffles within the training set) in parentheses; differences with stock-level bootstrap 95\% intervals (2{,}000 draws). Split by stock (60/20/20, stratified, seed 20261218); logistic regression or gradient boosting selected on the validation set; settings fixed in a written pre-analysis plan before training. NBBO spread and depth are measured at order receipt at FINRA-reported venues and CHX, not from a continuous consolidated quote. Public daily data are from Yahoo Finance, which lacks many delisted stocks; every feature set uses the same matched sample.}",
      r"\end{table}"]
(T / "tab_idea_a_full.tex").write_text("\n".join(L) + "\n")
print("tables written")
