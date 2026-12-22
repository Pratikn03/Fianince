"""Figure for the Elastic-Net fee comparison (Online Supplement, fig:opt_mechanism_main).

Every plotted value is read from
  elevated_adaptive_ai/scripts/theory_probes/results_sec67_robust_r2_welfare.json,
which theory_probes/sec67_robust_r2_welfare.py writes. Panel B plots the threshold tau*(r2)
(field tau_lin_sup) and the fast-desk contraction at that same threshold (dW1_enet_sup_pct).

Usage: python -I make_fig_frontier2.py [OUTPUT.pdf]
"""
import json, sys
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "elevated_adaptive_ai/scripts/theory_probes/results_sec67_robust_r2_welfare.json"
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / "elevated_adaptive_ai/tex/fig_frontier2_optimal_mechanism_v2.pdf"
d = json.loads(SRC.read_text())
cal, smooth = d["calibration"], d["smooth_tax_benchmarks"]
enet = next(r for r in d["panel_c_welfare_comparison"] if r["mechanism"].startswith("Point Elastic-Net"))
var = [cal["pre_tax_var_dp"], smooth["P_A_no_slow"]["var_dp"], smooth["P_B_J2_1200"]["var_dp"], enet["var_dp"]]
lam = [cal["pre_tax_Lambda_ret"], smooth["P_A_no_slow"]["Lambda_ret"], smooth["P_B_J2_1200"]["Lambda_ret"], enet["Lambda_ret"]]
rows = [r for r in d["panel_a_r2_frontier"] if r["r2"] >= 0.5]
r2 = [r["r2"] for r in rows]; tau = [r["tau_lin_sup"] for r in rows]; cut = [-r["dW1_enet_sup_pct"] for r in rows]

plt.rcParams.update({"font.family": "serif", "font.size": 10, "axes.linewidth": 1.0, "lines.linewidth": 2.0,
                     "xtick.major.width": 1.0, "ytick.major.width": 1.0, "hatch.linewidth": 1.0, "pdf.fonttype": 42})
fig, (a, b) = plt.subplots(1, 2, figsize=(11.8, 4.2))
x = range(4); w = 0.36; blue, green, red = "#2b6c99", "#8fd3a5", "#b91c1c"
a2 = a.twinx()
h1 = a.bar([i - w / 2 for i in x], var, w, color=blue, edgecolor="black", linewidth=1.0, label=r"Var$(\Delta p_t)$ (left)")
h2 = a2.bar([i + w / 2 for i in x], lam, w, color=green, edgecolor="black", linewidth=1.0, hatch="//", label=r"Fold margin $\Lambda_{\rm ret}$ (right)")
for i in x:
    a.text(i - w / 2, var[i] + 0.04, f"{var[i]:.2f}", ha="center"); a2.text(i + w / 2, lam[i] + 0.0025, f"{lam[i]:.3f}", ha="center")
a.set_ylim(0, 3.1); a2.set_ylim(0, 0.2)
a.set_xticks(list(x), ["No tax", "Smooth tax\n(no slow)", "Smooth tax\n(slow wake)", "Elastic-net fee\n(slow locked)"], fontsize=8)
a.set_ylabel(r"Return variance Var$(\Delta p_t)$"); a2.set_ylabel(r"Liquidity-fold margin $\Lambda_{\rm ret}$")
a.set_title("(a) Smooth tax and elastic-net fee"); a.legend(handles=[h1, h2], loc="upper left", fontsize=9, ncol=2)
b2 = b.twinx()
l1, = b.plot(r2, tau, "o-", color=blue, label=r"Threshold $\tau^*_{\rm lin}(r_2)$ (left)")
l2, = b2.plot(r2, cut, "s--", color=red, label="Fast-desk contraction at that threshold (right)")
b.axvline(cal["r2_baseline"], color="gray", ls=":", lw=1.2)
b.set_ylim(0.0, 0.36); b2.set_ylim(40, 103); b.set_xlabel(r"Memory of the dormant slow desks $r_2$")
b.set_ylabel(r"Required kink $\tau^*_{\rm lin}(r_2)$"); b2.set_ylabel(r"Fast-desk contraction $-\Delta W_1$ (%)")
b.set_title("(b) Threshold and its cost to the fast desk"); b.legend(handles=[l1, l2], loc="lower left", fontsize=9)
fig.tight_layout(); fig.savefig(OUT)
print("variance", [round(v, 4) for v in var]); print("margin", [round(v, 4) for v in lam])
for q in zip(r2, tau, cut): print("r2 %.2f  tau %.4f  contraction %.1f%%" % q)
print("wrote", OUT)
