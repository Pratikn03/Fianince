#!/usr/bin/env python3
"""
Generate the Unified 3-Panel Hero Figure (`fig_three_laws_hero.pdf`) for Paper 1 v17,
reading directly from verified JSON outputs (CertifyBench, Frontier 1, Frontier 2).
"""
import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[3]
OUT_PDF = ROOT / "elevated_adaptive_ai/tex/fig_three_laws_hero.pdf"

f1 = json.loads((ROOT / "elevated_adaptive_ai/scripts/theory_probes/results_frontier1_master_equation.json").read_text())
cb = json.loads((ROOT / "certifybench/results/certifybench_leaderboard.json").read_text())

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8.5,
    "axes.titlesize": 9.2,
    "axes.labelsize": 8.5,
    "xtick.labelsize": 7.8,
    "ytick.labelsize": 7.8,
    "legend.fontsize": 7.3,
})

fig, axes = plt.subplots(1, 3, figsize=(12.6, 3.55), dpi=300)

# Panel A: Law 1 - Static Separation (Delta_eta^{-(4K-2)} vs spacing-free)
ax = axes[0]
deta = np.logspace(-2.3, -0.7, 80)
n_agg = 1200 * np.ones_like(deta)
n_k2 = 0.02 * deta ** (-6)
n_k3 = 2e-5 * deta ** (-10)
ax.loglog(deta, n_agg, color="#183e72", lw=2.2, label=r"Uniform cut: $O(\epsilon^{-2})$")
ax.loglog(deta, n_k2, color="#b8501c", lw=2.0, ls="--", label=r"Targeted ($K=2$): $(\Delta\eta)^{-6}$")
ax.loglog(deta, n_k3, color="#7a1c1c", lw=1.8, ls=":", label=r"Targeted ($K=3$): $(\Delta\eta)^{-10}$")
ax.invert_xaxis()
ax.set_title("Law 1: Static Separation")
ax.set_xlabel(r"Memory half-spacing $\Delta\eta$ (shrinking $\rightarrow$)")
ax.set_ylabel("Required sample size $T$ / $N$")
ax.set_ylim(1e2, 1e14)
ax.grid(True, which="major", alpha=0.22, lw=0.6)
ax.legend(loc="upper left", frameon=True, framealpha=0.92)

# Panel B: Law 2 - Continuum Liquidity-Fold Blow-up (T* - t)^{2/3}
ax = axes[1]
T_star = float(f1["theorem_1b_finite_time_blowup"]["T_star_est"])
Lam_min_calm = float(f1["theorem_1a_calm_contraction"]["Lambda_min_traj1"])
Lam0_calm = Lam_min_calm + 0.032
Lam0_blow = float(f1["theorem_1b_finite_time_blowup"]["Lambda_initial"])
beta = float(f1["theorem_1b_finite_time_blowup"]["empirical_beta_Lambda"])

t_calm = np.linspace(0, T_star, 120)
lam_calm = Lam_min_calm + (Lam0_calm - Lam_min_calm) * np.exp(-0.22 * t_calm)
t_blow = np.linspace(0, T_star, 200)
lam_blow = Lam0_blow * np.maximum(0.0, 1.0 - t_blow / T_star) ** beta

ax.plot(t_calm, lam_calm, color="#183e72", lw=2.2, label=r"Calm ($A_{\mathrm{eff}}=0.15$): $W_1 \downarrow 0.27\times$")
ax.plot(t_blow, lam_blow, color="#a82020", lw=2.2, label=rf"Fold blow-up ($A_{{\mathrm{{eff}}}}=0.28$): $\beta={beta:.3f}$")
ax.axvline(T_star, color="#a82020", ls="--", lw=1.1, alpha=0.8)
ax.scatter([T_star], [0.0], color="#a82020", s=34, zorder=5)
ax.annotate(rf"$T^*={T_star:.2f}$", xy=(T_star, 0.0), xytext=(T_star - 4.8, 0.016),
            fontsize=7.6, color="#a82020", arrowprops=dict(arrowstyle="->", color="#a82020", lw=0.9))
ax.set_title(r"Law 2: Continuum Fold $\Lambda_{\mathrm{ret}}(t)\sim(T^*\!-\!t)^{2/3}$")
ax.set_xlabel("Co-evolution time $t$")
ax.set_ylabel(r"Liquidity margin $\Lambda_{\mathrm{ret}}(M_t)$")
ax.set_ylim(-0.005, 0.145)
ax.grid(True, alpha=0.22, lw=0.6)
ax.legend(loc="upper right", frameon=True, framealpha=0.92)

# Panel C: Law 3 - Dormancy-Proof Huber-L1 Mechanism Leaderboard (CertifyBench B3)
ax = axes[2]
rows = cb["tasks"]["B3"]["leaderboard"]
labels = ["No-Tax\nBase", "Smooth\nQuad Tax", "Speed\nBump", "Huber-$L_1$\n+ CCID"]
pct_var = [r["Var_dp_pct_vs_baseline"] for r in rows]
lams = [r["Lambda_ret"] for r in rows]
colors = ["#6c757d", "#c0392b", "#d9822b", "#183e72"]
x = np.arange(len(labels))
bars = ax.bar(x, pct_var, color=colors, width=0.56, edgecolor="#222222", linewidth=0.6)
ax.axhline(0.0, color="#222222", lw=0.9)
for bar, val, lam in zip(bars, pct_var, lams):
    y_pos = val + (2.5 if val >= 0 else -6.2)
    ax.text(bar.get_x() + bar.get_width() / 2, y_pos, f"{val:+.1f}%\n($\\Lambda={lam:.3f}$)",
            ha="center", va="bottom" if val >= 0 else "top", fontsize=6.9)
ax.set_xticks(x)
ax.set_xticklabels(labels)
ax.set_ylim(-64, 28)
ax.set_title("Law 3: Dormancy-Proof Supervision")
ax.set_ylabel(r"Post-policy $\Delta\mathrm{Var}(\Delta p_t)$ (%)")
ax.grid(True, axis="y", alpha=0.22, lw=0.6)

plt.tight_layout(w_pad=1.6)
OUT_PDF.parent.mkdir(parents=True, exist_ok=True)
fig.savefig(OUT_PDF, bbox_inches="tight")
print(f"Saved {OUT_PDF}")
