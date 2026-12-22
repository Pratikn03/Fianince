"""Builds COMPARISON.md (here) and, with a folder argument, the LaTeX tables. Reads results.json only; printed values are typed from the paper."""
import json, sys
from pathlib import Path
H = Path(__file__).resolve().parent; D = json.loads((H / "results.json").read_text()); M = D["main_t4"]
f4 = lambda v: f"{v:.4f}"; W = lambda o, h="0.05": o["wakes"][h]
cpi = lambda o: f"[{100*o['wake_cp95'][0]:.1f},{100*o['wake_cp95'][1]:.1f}]"
ci = lambda o: f"[{o['abs_dvar_ci'][0]:.4f},{o['abs_dvar_ci'][1]:.4f}]"
# printed: VarA, IQR, SD, |dVar|, CI, |dIQR|, wakes, drop
T1 = {"none": ("No fee", "0.4970 0.7691 1.0441 0.0000 [0.0000,0.0000] 0.0000 0 0.0"),
 "smooth_1.50": ("Smooth quad ($c=1.50$)", "0.8373 1.2000 0.7074 0.0776 [0.0732,0.0802] 0.0898 200 40.1"),
 "smooth_8.00": ("Strong smooth ($c=8.00$)", "1.1519 1.3970 0.6830 0.0712 [0.0671,0.0752] 0.0622 200 80.8"),
 "gross_0.10": ("Gross $L_1$ ($0.10$)", "0.5053 0.7954 0.9785 0.0000 [0.0000,0.0000] 0.0000 0 16.0"),
 "gross_0.25": ("Gross $L_1$ ($0.25$)", "0.5346 0.8537 0.9072 0.0000 [0.0000,0.0000] 0.0000 0 33.6"),
 "gross_0.50": ("Gross $L_1$ ($0.50$)", "0.6072 0.9588 0.8314 0.0000 [0.0000,0.0000] 0.0000 0 53.9"),
 "gross_0.75": ("Gross $L_1$ ($0.75$)", "0.6800 1.0441 0.7824 0.0000 [0.0000,0.0000] 0.0000 0 68.4"),
 "smooth_2.75": ("Smooth quad ($c=2.75$)", "1.0529 1.3653 0.6899 0.0973 [0.0940,0.1011] 0.0939 200 55.1"),
 "net_0.50": ("Firm-netted $L_1$ ($0.50$, $p=0$)", "0.8373 1.2000 0.7074 0.1795 [0.1727,0.1831] 0.2084 200 40.1"),
 "otr_1.50": ("Order-to-trade surcharge ($c=1.50$)", "0.7629 1.1339 0.7171 0.1392 [0.1347,0.1423] 0.1657 200 35.9"),
 "maker_taker": ("Maker--taker ($0.30/0.15$)", "0.5380 0.8325 1.0042 0.0000 [0.0000,0.0000] 0.0000 0 16.9"),
 "batch_5": ("Batch auction ($B=5$)", "0.5343 0.7675 1.2022 0.0000 [0.0000,0.0000] 0.0000 0 2.5")}
# printed: per learner wakes, |dVar|, |dIQR|; eps also Fisher p
T2 = {"none": ((0, .0000, .0000), (0, .0001, .0009), (15, .0002, .0014), "---"),
 "smooth_1.50": ((200, .0776, .0898), (200, .0739, .0868), (200, .0926, .1074), "<1e-4"),
 "net_0.50": ((200, .1795, .2084), (200, .1867, .2153), (200, .1735, .2005), "<1e-4"),
 "gross_0.25": ((0, 0, 0), (0, .0004, .0034), (14, .0005, .0025), "1.000"),
 "gross_0.50": ((0, 0, 0), (0, .0006, .0033), (2, .0016, .0037), "0.0019"),
 "gross_0.75": ((0, 0, 0), (0, .0011, .0036), (0, .0033, .0055), "<1e-4")}
PA = {"0.00": (200, .000, 200, .898), "0.25": (200, .249, 200, .770), "0.50": (200, .500, 200, .507), "0.75": (176, .750, 200, .142), "1.00": (0, 1.000, 0, 0.)}
CC = {"smooth_1.5_N1": (1.0620, 0), "smooth_1.5_N2": (1.1578, 0), "smooth_1.5_N5": (1.3869, 4), "smooth_1.5_N10": (1.5844, 181), "smooth_1.5_N20": (1.7475, 200), "smooth_1.5_N50": (1.8813, 200),
 "smooth_10.0_N1": (1.0022, 0), "smooth_10.0_N2": (1.0072, 0), "smooth_10.0_N5": (1.0367, 0), "smooth_10.0_N10": (1.1086, 0), "smooth_10.0_N20": (1.2469, 0), "smooth_10.0_N50": (1.5043, 106), **{f"kink_1.0_N{n}": (.9999, 0) for n in (1, 2, 5, 10, 20, 50)}}
CF = {"smooth_1.5_N9": 200, "smooth_2.0_N9": 173, "smooth_2.0_N15": 200, "smooth_10.0_N25": 0, "smooth_10.0_N50": 195}
T5 = {"none": (1.000, 0.0, .0000, 0, 0, 0), "smooth_1.50": (.320, 68.0, .0087, 200, 200, 200), "smooth_2.75": (.205, 79.5, .0074, 200, 200, 200), "smooth_8.00": (.080, 92.0, .0040, 200, 19, 140),
 "net_0.50": (.595, 40.7, .0046, 200, 200, 196), "gross_0.25": (.735, 26.3, .0001, 0, 0, 0), "gross_0.50": (.475, 52.6, .0004, 0, 0, 0), "gross_0.75": (.210, 78.9, .0006, 0, 0, 0)}
LN = ("gradient", "mwu", "eps")

def row1(r):
    m, g = M[r], M[r]["gradient"]
    return [f4(m["var_A"]), f4(m["iqr_A"]), f4(m["sd_dx_A"]), f4(g["abs_dvar"]), ci(g), f4(g["abs_diqr"]), str(W(g)), f"{100*m['fast_drop']:.1f}"]
fp = lambda p: "<1e-4" if p < 1e-4 else f"{p:.4f}"

def md():
    o = ["# Printed versus rebuilt, cell by cell", "", f"Rebuilt values: `results.json`, internal SHA-256 `{D['sha256']}`. Format: printed -> rebuilt. "
         "Wakes are out of 200 at the paper's threshold 0.05 unless stated.", "", "## 1. Table tab:mf_frontier_bench (gradient learner, t4)", "",
         "| Rule | Var_A | IQR_A | SD(dx)_A | med abs dVar | its 95% CI | med abs dIQR | wakes | fast drop % |", "|" + "---|" * 9]
    for r, (n, p) in T1.items():
        o.append(f"| {r} | " + " | ".join(f"{a} -> {b}" for a, b in zip(p.split(), row1(r))) + " |")
    o += ["", "Additional columns not in the paper:", "", "| Rule | wakes at 0.01 / 0.05 / 0.10 | median w2 | max w2 before t=1450 | slow sleeve's median profit per unit without it | seeds with that profit > 0 |", "|" + "---|" * 6]
    for r in T1:
        g, u = M[r]["gradient"], M[r]["slow_unit_profit_A"]
        o.append(f"| {r} | {W(g,'0.01')} / {W(g)} / {W(g,'0.1')} | {g['med_w']:.3f} | {g['pre_max_w']:.3f} | " + ("n/a (orders clear every 5 periods) | n/a |" if r == "batch_5" else f"{u['median']:+.3f} | {u['n_positive']}/200 |"))
    o += ["", "Printed maximum pre-intervention exposure 0.0000 in every regime -> rebuilt 0.057 for the gradient learner (0 by construction for the other two).", "",
          "## 2. Table tab:learner_boundary (t4)", "", "| Rule | learner | wakes [95% CI] | med abs dVar | med abs dIQR | Fisher p |", "|" + "---|" * 6]
    for r, p in T2.items():
        for i, l in enumerate(LN):
            g = M[r][l]
            o.append(f"| {r} | {l} | {p[i][0]} -> {W(g)} {cpi(g)}% | {p[i][1]:.4f} -> {f4(g['abs_dvar'])} | {p[i][2]:.4f} -> {f4(g['abs_diqr'])} | " + (f"{p[3]} -> {'---' if r=='none' else fp(g['fisher_p_vs_none'])}" if l == "eps" else "") + " |")
    o += ["", "Rules the text also claims for all learners (200/200 each, lesson 1), and threshold sensitivity (rebuilt, wakes at 0.01/0.05/0.10):", "", "| Rule | gradient | mwu | eps |", "|---|---|---|---|"]
    for r in T1:
        o.append(f"| {r} | " + " | ".join(f"{W(M[r][l],'0.01')}/{W(M[r][l])}/{W(M[r][l],'0.1')}" for l in LN) + " |")
    o += ["", "## 3. p_atom sweep (netted 0.50, gradient)", "", "| p | spread wakes | spread deadband share | spread median w2 | conditioning wakes | conditioning share | rebuilt wakes at 0.01, spread / conditioning | t5 rebuilt: share, spread / cond. wakes |", "|" + "---|" * 8]
    for p, v in PA.items():
        s, c = D["p_atom_sweep_t4"][p]["spread"], D["p_atom_sweep_t4"][p]["conditioning"]; a, b = D["p_atom_sweep_t5"][p]["spread"], D["p_atom_sweep_t5"][p]["conditioning"]
        o.append(f"| {p} | {v[0]} -> {W(s)} | {v[1]:.3f} -> {s['deadband_share']:.3f} | {v[3]:.3f} -> {s['med_w']:.3f} | {v[2]} -> {W(c)} | 0.000 -> {c['deadband_share']:.3f} | {W(s,'0.01')} / {W(c,'0.01')} | {a['deadband_share']:.3f}, {W(a)} / {W(b)} |")
    o += ["", "Printed t5 shares: 0.000, 0.251, 0.501, 0.750, 1.000; printed t5 conditioning wakes 200/200 for p <= 0.75.", "", "## 4. Copycat-N", "", "Primary: copycats learn from the expected return (the theorem's assumption). Alternative: from the realised return.", "",
          "| Cell | theory Var | median Var: printed -> rebuilt | breaches: printed -> rebuilt | realised-return variant: median Var, breaches |", "|" + "---|" * 5]
    for k, (v, b) in CC.items():
        e, n = D["copycat"]["variance_cap_expected_return"][k], D["copycat"]["variance_cap_realised_return"][k]
        o.append(f"| {k} | {e['theory_var']:.4f} | {v:.4f} -> {e['median_var']:.4f} | {b} -> {e['breaches']} | {n['median_var']:.4f}, {n['breaches']} |")
    o += ["", "Second parameter set (flow cap 0.2):", "", "| Cell | theory flow | breaches: printed -> rebuilt | realised-return variant |", "|---|---|---|---|"]
    for k, b in CF.items():
        e, n = D["copycat"]["flow_cap_expected_return"][k], D["copycat"]["flow_cap_realised_return"][k]
        o.append(f"| {k} | {e['theory_flow']:.4f} | {b} -> {e['breaches']} | {n['breaches']} |")
    o += ["", "## 5. Table tab:t5_endogenous_bench (t5, fast desk responds)", "", "| Rule | median alpha* | fast drop % | med abs dVar | gradient | mwu | eps | slow sleeve's median profit per unit |", "|" + "---|" * 8]
    for r, p in T5.items():
        m = D["endogenous_t5"][r]
        o.append(f"| {r} | {p[0]:.3f} -> {m['alpha_median']:.3f} | {p[1]:.1f} -> {100*m['fast_drop']:.1f} | {p[2]:.4f} -> {f4(m['gradient']['abs_dvar'])} | " + " | ".join(f"{p[3+i]} -> {W(m[l])}" for i, l in enumerate(LN)) + f" | {m['slow_unit_profit_A']['median']:+.3f} |")
    o += ["", "t4 companion check, 50 seeds (printed: smooth 1.50 and netted 50/50, gross 0.50 and 0.75 0/50), rebuilt gradient wakes: " + ", ".join(f"{r} {W(D['endogenous_t4_50seeds'][r]['gradient'])}/50" for r in ("smooth_1.50", "net_0.50", "gross_0.50", "gross_0.75")) + ".",
          "", "## 6. Second economy (20 Dec code unchanged, this paper's fee levels, 200 seeds)", "", "| Rule | median Var_A | gradient wakes | mwu wakes | eps wakes | max gradient w2 before t=1450 |", "|" + "---|" * 6]
    for r, v in D["companion_economy_20dec"].items():
        o.append(f"| {r} | {v['var_A']:.3f} | " + " | ".join(str(v[l]["wakes"]) for l in LN) + f" | {v['gradient']['pre_max_w']:.3f} |")
    return "\n".join(o) + "\n\n" + (H / "claims.md").read_text() if (H / "claims.md").exists() else "\n".join(o) + "\n"

def tex(out):
    out = Path(out); L = []
    L += [r"% Generated by scripts/frozen_benchmark_v2/make_outputs.py from results.json", r"\begin{table}[!htbp]\centering",
          r"\caption{Fee rules in the rebuilt benchmark (gradient learner, seeds $0$--$199$, Student-$t_4$). $\mathcal P_A$ has no slow sleeve; $\mathcal P_B$ adds it under the same shocks. Fast-desk responses are prescribed, not chosen: $u/(1+1.10c)$ under smooth fees, $\mathcal S_{1.55\tau}$ under gross $L_1$; Firm-netted $L_1$ is given the response of Smooth $c=1.50$, so its first three columns match by construction. Fast drop is the fall in mean absolute fast-desk flow relative to no fee. Unit profit is the slow sleeve's realised profit per unit of $|s_2|$ when it is absent, which is what a kink must exceed to lock it. Wakes count seeds with mean $w_2$ above $0.01$ and above $0.05$ on $[3{,}250,5{,}800)$. Brackets: paired bootstrap $95\%$ intervals ($10{,}000$ draws). The order-to-trade, maker--taker and batch rows use the simplest formulas (Online Supplement Section~\ref{S-app:posthoc_robust}).}",
          r"\label{tab:mf_frontier_bench}\footnotesize\setlength{\tabcolsep}{3pt}", r"\resizebox{\linewidth}{!}{\begin{tabular}{@{}lcccccccc@{}}\toprule",
          r"Rule & Med.\ $\Var(\mathcal P_A)$ & Med.\ IQR & Med.\ $\mathrm{SD}(\Delta x)$ & Med.\ $|\Delta\Var|$ [95\% CI] & Med.\ $|\Delta\mathrm{IQR}|$ & Unit profit & Wakes $>0.01$ / $>0.05$ & Fast drop\\ \midrule"]
    for r, (n, _) in T1.items():
        c = row1(r); g = M[r]["gradient"]; u = "---" if r == "batch_5" else f"${M[r]['slow_unit_profit_A']['median']:+.3f}$"
        L.append(f"{n} & ${c[0]}$ & ${c[1]}$ & ${c[2]}$ & ${c[3]}$ ${c[4]}$ & ${c[5]}$ & {u} & ${W(g,'0.01')}$ / ${W(g)}$ & ${c[7]}\\%$\\\\")
    L += [r"\bottomrule\end{tabular}}\end{table}", "", r"\begin{table}[!htbp]\centering",
          r"\caption{Three learners in the rebuilt benchmark (seeds $0$--$199$, Student-$t_4$, prescribed fast-desk response). Wakes out of $200$ at mean $w_2>0.05$ with two-sided $95\%$ Clopper--Pearson intervals; Fisher $p$ against no fee. The multiplicative-weights and $\varepsilon$-greedy sleeves are held at zero before the intervention by construction.}",
          r"\label{tab:learner_boundary}\footnotesize\setlength{\tabcolsep}{3pt}", r"\resizebox{\linewidth}{!}{\begin{tabular}{@{}lccccccc@{}}\toprule",
          r"& \multicolumn{2}{c}{Gradient} & \multicolumn{2}{c}{Multiplicative weights} & \multicolumn{3}{c}{$\varepsilon$-greedy ($0.05$)}\\ \cmidrule(lr){2-3}\cmidrule(lr){4-5}\cmidrule(lr){6-8}",
          r"Rule & Wakes [95\% CI] & $|\Delta\Var|$ ($|\Delta\mathrm{IQR}|$) & Wakes [95\% CI] & $|\Delta\Var|$ ($|\Delta\mathrm{IQR}|$) & Wakes [95\% CI] & Fisher $p$ & $|\Delta\Var|$ ($|\Delta\mathrm{IQR}|$)\\ \midrule"]
    for r in ("none", "smooth_1.50", "smooth_2.75", "smooth_8.00", "net_0.50", "gross_0.10", "gross_0.25", "gross_0.50", "gross_0.75"):
        c = []
        for l in LN:
            g = M[r][l]; c.append(f"${W(g)}$ ${cpi(g)[:-1]}\\%]$")
            if l == "eps": p = g["fisher_p_vs_none"]; c.append("---" if r == "none" else "$<10^{-4}$" if p < 1e-4 else f"${p:.4f}$")
            c.append(f"${f4(g['abs_dvar'])}$ (${f4(g['abs_diqr'])}$)")
        L.append(T1[r][0] + " & " + " & ".join(c) + r"\\")
    L += [r"\bottomrule\end{tabular}}\end{table}", "", "% Online Supplement, tab:t5_endogenous_bench", r"\begin{table}[!htbp]\centering",
          r"\caption{Student-$t_5$ variant with a responding fast desk (seeds $0$--$199$). The fast desk's scale $\alpha^\ast$ is the price-taking equilibrium on a $201$-point grid, per seed. Unit profit as in Main Table~\ref{M-tab:mf_frontier_bench}. Wakes at mean $w_2>0.05$.}\label{tab:t5_endogenous_bench}\footnotesize",
          r"\resizebox{\linewidth}{!}{\begin{tabular}{@{}lccccccc@{}}\toprule", r"Rule & Med.\ $\alpha^\ast$ & Fast drop & Unit profit & Med.\ $|\Delta\Var|$ (gradient) & Gradient [95\% CI] & Mult.\ weights & $\varepsilon$-greedy\\ \midrule"]
    for r in T5:
        m = D["endogenous_t5"][r]; g = m["gradient"]
        L.append(f"{T1[r][0]} & ${m['alpha_median']:.3f}$ & ${100*m['fast_drop']:.1f}\\%$ & ${m['slow_unit_profit_A']['median']:+.3f}$ & ${f4(g['abs_dvar'])}$ & ${W(g)}/200$ ${cpi(g)[:-1]}\\%]$ & ${W(m['mwu'])}/200$ & ${W(m['eps'])}/200$\\\\")
    L += [r"\bottomrule\end{tabular}}\end{table}", ""]
    (out / "tables_draft.tex").write_text("\n".join(L))

if __name__ == "__main__":
    (H / "COMPARISON.md").write_text(md())
    if len(sys.argv) > 1: tex(sys.argv[1])
