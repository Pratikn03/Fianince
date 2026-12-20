#!/usr/bin/env python3
"""Write tables/tab_midas.tex from results/midas_classifier.json (post hoc MIDAS check)."""
import json
from pathlib import Path

V = Path(__file__).resolve().parents[3]
d = json.loads((V / "results" / "midas_classifier.json").read_text())
WIN = [("primary", "Primary"), ("placebo", "Placebo"), ("reversal", "After pilot")]
TIERS = [("P", "Public prices and volume (P)"), ("M", "MIDAS public aggregates (M)"), ("P_and_M", r"P $\cup$ M"), ("O", "Order-level records (O)")]
DIFF = [("M_minus_P", r"M $-$ P"), ("O_minus_M", r"O $-$ M"), ("PM_minus_P", r"(P $\cup$ M) $-$ P")]


def lvl(t):
    return rf"${t['test_auc']:.3f}$ & $({t['permutation']['p_one_sided']:.3f})$"


def dif(x):
    return rf"\multicolumn{{2}}{{c}}{{${x['estimate']:+.3f}$ $[{x['ci95'][0]:+.3f}, {x['ci95'][1]:+.3f}]$}}"


L = [r"\begin{table}[!htbp]\centering\footnotesize",
     r"\caption{Post hoc check: telling G3 from G2 with SEC MIDAS public market-structure aggregates. Windows: primary November 2016--April 2017, placebo April--September 2016, after pilot October 2018--March 2019. Test-set AUROC with one-sided permutation $p$ in parentheses; differences with stock-level bootstrap 95\% intervals.}\label{tab:midas}",
     r"\setlength{\tabcolsep}{4pt}\resizebox{\linewidth}{!}{\begin{tabular}{@{}l" + "rr" * 3 + r"@{}}\toprule",
     " & " + " & ".join(rf"\multicolumn{{2}}{{c}}{{{n}}}" for _, n in WIN) + r" \\\midrule"]
for k, n in TIERS:
    L.append(n + " & " + " & ".join(lvl(d[w][k]) for w, _ in WIN) + r" \\")
L.append(r"\midrule")
for k, n in DIFF:
    L.append(n + " & " + " & ".join(dif(d[w]["auc_differences"][k]) for w, _ in WIN) + r" \\")
L.append(r"\midrule")
s = {w: d[w]["sensitivity_all_six_present"] for w, _ in WIN}
L.append(r"\multicolumn{7}{@{}l}{\emph{Sensitivity: stocks with all six MIDAS features, new split from the same seed}} \\")
for k, n in [("P", "P"), ("M", "M"), ("O", "O")]:
    L.append(n + " & " + " & ".join(lvl(s[w][k]) for w, _ in WIN) + r" \\")
L.append(r"M $-$ P & " + " & ".join(dif(s[w]["auc_differences"]["M_minus_P"]) for w, _ in WIN) + r" \\")
m = {w: d[w]["match"]["all"] for w, _ in WIN}
L += [r"\bottomrule\end{tabular}}",
      r"\par\vspace{3pt}\noindent\parbox{\linewidth}{\scriptsize\emph{Notes:} Not pre-registered; plan written before any MIDAS data were read, amended before data, and corrected once after a first run for a date-parsing error (the first-run values are in the result file). Sample, split, seed, models, "
      + rf"${d['n_perm']}$ permutations and ${d['n_boot']}$ bootstrap draws as in Table~\ref{{tab:idea_a_full}}; the P and O rows reproduce that table exactly. "
      + "Matched to MIDAS: " + ", ".join(rf"${m[w]['n_midas_matched']}$ of ${m[w]['n_stocks']}$ stocks ({n.lower()})" for w, n in WIN)
      + r"; unmatched stocks use the training-median imputation of the original plan in the main rows. Twelve level tests, unadjusted for multiplicity. MIDAS covers exchange venues only.}",
      r"\end{table}"]
(V / "tables" / "tab_midas.tex").write_text("\n".join(L) + "\n")
print("wrote tables/tab_midas.tex")
