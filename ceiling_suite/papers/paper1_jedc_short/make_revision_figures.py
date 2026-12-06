"""Generate publication-grade figures for Paper 1 JEDC Main (Fig 3) and Online Supplement (Figs S2-S3)."""
import json
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[3]
OUT_DIR = Path(__file__).resolve().parent

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 8,
    "axes.titlesize": 8.5,
    "axes.labelsize": 8,
    "xtick.labelsize": 8,
    "ytick.labelsize": 8,
    "legend.fontsize": 8,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


def make_twse_sensitivity_figure():
    data = json.loads((ROOT / "ceiling_suite/p1_empirics/p1_round3_sensitivity_results.json").read_text())
    regd = json.loads((ROOT / "ceiling_suite/p1_empirics/results/p1t_holdout_registered_A4.json").read_text())
    hold = data["p1t_updated_holdout"]   # post hoc: limit and post-halt days masked
    reg = data["p1t_regime_split_20200323"]   # post hoc: split at the 23 March 2020 switch

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.5, 3.1), constrained_layout=True,
                                   gridspec_kw={"width_ratios": [1.45, 1]})

    # Panel A: registered holdout first, then the post hoc reruns, each labelled.
    labels = [
        "Registered: pooled 2019\u201323",
        "Registered: 2019",
        "Registered: 2020",
        "Registered: 2021",
        "Registered: 2022",
        "Registered: 2023",
        "Registered: reverse causality",
        "Post hoc: limit days masked",
        "Post hoc: masked, reverse causality",
        "Post hoc: pre-Mar 2020 (5s call)",
        "Post hoc: post-Mar 2020 (cont.)",
    ]
    entries = [
        regd["primary_block20"],
        regd["stability"]["2019"],
        regd["stability"]["2020"],
        regd["stability"]["2021"],
        regd["stability"]["2022"],
        regd["stability"]["2023"],
        regd["reverse_causality"],
        hold["primary_block20"],
        hold["diagnostics"]["reverse_causality"],
        reg["pre_20200323_call_auction_5s"]["Foreign_block20"],
        reg["post_20200323_continuous_matching"]["Foreign_block20"],
    ]
    y_pos = np.arange(len(labels))[::-1]
    ests = [e["D"] for e in entries]
    los = [e["D"] - e["ci95"][0] for e in entries]
    his = [e["ci95"][1] - e["D"] for e in entries]
    colors = [
        "#1f4e78", "#6fa8dc", "#6fa8dc", "#6fa8dc", "#6fa8dc", "#6fa8dc", "#7f8c8d",
        "#e69138", "#e69138", "#e69138", "#e69138",
    ]
    # 5 December 2026 (blind panel R4-008, R5-013): the list had ten colours for eleven rows, so zip() dropped the
    # last row (post-March 2020) from the plot while its label stayed. One colour per row, checked:
    assert len(colors) == len(labels) == len(entries)

    ax1.axvline(0.0, color="#444444", linestyle="--", linewidth=0.9)
    for y, est, lo, hi, col in zip(y_pos, ests, los, his, colors):
        ax1.errorbar(
            est, y, xerr=[[lo], [hi]], fmt="o", color=col,
            ecolor=col, elinewidth=1.35, capsize=2.8, markersize=4.3,
        )
    ax1.set_yticks(y_pos)
    ax1.set_yticklabels(labels)
    ax1.set_xticks([-0.04, 0.00, 0.04, 0.08, 0.12, 0.16])
    ax1.set_xlim(-0.062, 0.162)
    ax1.set_xlabel(r"Foreign $\bar{R}^2_{\mathrm{OOS}}$ with 95% interval")
    ax1.set_title("A. Holdout and post hoc reruns", loc="left")
    ax1.grid(axis="x", linestyle=":", alpha=0.5)

    # Panel B: P1M Specification Sensitivity (Memory Rates r_c with 95% CIs on all 3 specs)
    p1m_base = data["p1m_updated_panel"]
    p1m_lim = data["p1m_exclude_limits"]
    p1m_dx = data["p1m_price_diff"]

    classes = ["Foreign", "Trust", "Dealers"]
    x = np.arange(len(classes))
    w = 0.25

    r_base = p1m_base["theta"]["r"]
    r_base_ci = [p1m_base["bootstrap"]["ci"][f"r_{c}"]["ci95"] for c in classes]
    r_lim = p1m_lim["theta"]["r"]
    r_lim_ci = [p1m_lim["ci"][f"r_{c}"]["ci95"] for c in classes]
    r_dx = [p1m_dx["flow_on_dx_rules"][c][0] for c in classes]
    r_dx_ci = [p1m_dx["bootstrap_ci"][f"r_{c}_dx"]["ci95"] for c in classes]

    ax2.bar(
        x - w, r_base, width=w, color="#1f4e78", label="Baseline",
        yerr=[[r_base[i] - r_base_ci[i][0] for i in range(3)], [r_base_ci[i][1] - r_base[i] for i in range(3)]],
        capsize=2.8, error_kw={"elinewidth": 1.1},
    )
    ax2.bar(
        x, r_lim, width=w, color="#5b9bd5", label="Limit days excluded",
        yerr=[[r_lim[i] - r_lim_ci[i][0] for i in range(3)], [r_lim_ci[i][1] - r_lim[i] for i in range(3)]],
        capsize=2.8, error_kw={"elinewidth": 1.1},
    )
    ax2.bar(
        x + w, r_dx, width=w, color="#ed7d31", label=r"First differences $\Delta x$",
        yerr=[[r_dx[i] - r_dx_ci[i][0] for i in range(3)], [r_dx_ci[i][1] - r_dx[i] for i in range(3)]],
        capsize=2.8, error_kw={"elinewidth": 1.1},
    )
    ax2.set_xticks(x)
    ax2.set_xticklabels(classes)
    ax2.set_ylim(0, 0.5)
    ax2.set_ylabel(r"Persistence $\hat{r}_c$")
    ax2.set_title("B. Class persistence", loc="left")
    ax2.legend(frameon=False, loc="upper center", bbox_to_anchor=(0.5, -0.12), fontsize=8)
    ax2.grid(axis="y", linestyle=":", alpha=0.5)

    out_path = OUT_DIR / "fig_twse_sensitivity.pdf"
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out_path}")


def make_fragility_figure():
    # Exact fragility theorem (`thm:fragility`) equilibrium fixed point: D = 1 - lambda * kappa_-(D) * S_M(D)
    A, sF, sXi, abar, r, w = 0.5, 0.25, 0.35, 0.30, 0.50, 1.0
    D_min = abar + 2 * A * sF * sXi
    D_lo = max(D_min, r) + 1e-4
    D_grid = np.linspace(D_lo, 1.0, 2500)
    disc = (D_grid - abar) ** 2 - 4 * (A ** 2) * (sF ** 2) * (sXi ** 2)
    kappa_minus = D_grid * ((D_grid - abar) - np.sqrt(disc)) / (2 * A * (sXi ** 2))
    S_M = w / (D_grid - r)
    lam_grid = (1.0 - D_grid) / (kappa_minus * S_M)

    idx_crit = int(np.argmax(lam_grid))
    lam_crit = lam_grid[idx_crit]
    D_crit = D_grid[idx_crit]
    assert 10 < idx_crit < len(D_grid) - 10, f"Interior fold check failed: idx_crit={idx_crit}"

    # Principal branch (largest root, dF/dD > 0): D in [D_crit, 1.0], lambda from lam_crit down to 0
    D_stab = D_grid[idx_crit:]
    lam_stab = lam_grid[idx_crit:]
    km_stab = kappa_minus[idx_crit:]
    depth_stab = D_stab / km_stab
    V_stab = (sF ** 2) + (km_stab / D_stab) ** 2 * (sXi ** 2)

    # Lower branch (dF/dD < 0): D in (max(D_min, r), D_crit]; no dynamic stability claim is made for it
    D_unst = D_grid[:idx_crit + 1]
    lam_unst = lam_grid[:idx_crit + 1]
    km_unst = kappa_minus[:idx_crit + 1]
    depth_unst = D_unst / km_unst
    V_unst = (sF ** 2) + (km_unst / D_unst) ** 2 * (sXi ** 2)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.1, 2.8), constrained_layout=True)

    ax1.plot(lam_stab, depth_stab, color="#1f4e78", linewidth=1.9, label=r"Principal branch $D(\lambda)/\kappa(\lambda)$")
    ax1.plot(lam_unst, depth_unst, color="#c0392b", linestyle="--", linewidth=1.4, label=r"Lower branch ($\partial_D F<0$)")
    ax1.axvline(lam_crit, color="#444444", linestyle=":", linewidth=1.1)
    ax1.scatter([lam_crit], [D_crit / kappa_minus[idx_crit]], color="#c0392b", zorder=5, s=30,
                label=rf"Saddle-node fold $\lambda_{{\mathrm{{crit}}}}={lam_crit:.3f}$")
    ax1.set_xlim(0, lam_crit * 1.08)
    ax1.set_xlabel(r"Feedback intensity scale $\lambda$")
    ax1.set_ylabel(r"Effective market depth $D / \kappa$")
    ax1.set_title("A. Square-root liquidity collapse near the threshold")
    ax1.legend(frameon=False, fontsize=8, loc="upper center", bbox_to_anchor=(0.5, -0.22))
    ax1.grid(True, linestyle=":", alpha=0.4)

    ax2.plot(lam_stab, V_stab, color="#1f4e78", linewidth=1.9, label=r"Principal branch $V(\lambda)$")
    ax2.plot(lam_unst, V_unst, color="#c0392b", linestyle="--", linewidth=1.3, alpha=0.75, label=r"Lower branch ($\partial_D F<0$)")
    # blind panel round 3 (R5-024): the axis is zoomed to the curves; the ceiling 2 sigma_F^2 is stated, not drawn
    vmin = min(min(V_stab), min(V_unst)); vmax = max(max(V_stab), max(V_unst))
    pad = 0.15 * (vmax - vmin)
    ax2.set_ylim(vmin - pad, vmax + pad)
    ax2.plot([], [], " ", label=rf"ceiling $2\sigma_F^2 = {2*sF**2:.3f}$ lies above this range")  # in the legend
    ax2.axvline(lam_crit, color="#444444", linestyle=":", linewidth=1.1)
    ax2.scatter([lam_crit], [V_stab[0]], color="#c0392b", zorder=5, s=30)
    ax2.set_xlim(0, lam_crit * 1.08)
    ax2.set_xlabel(r"Feedback intensity scale $\lambda$")
    ax2.set_ylabel(r"Conditional variance $V(\lambda)$")
    ax2.set_title(r"B. $V(\lambda_{\mathrm{crit}}) < 2\sigma_F^2$", loc="left")  # R7-039: shorter, not clipped
    ax2.legend(frameon=False, fontsize=8, loc="upper center", bbox_to_anchor=(0.5, -0.22))
    ax2.grid(True, linestyle=":", alpha=0.4)

    out_path = OUT_DIR / "fig_supp_fragility_equilibrium.pdf"
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out_path} (lam_crit={lam_crit:.4f}, D_crit={D_crit:.4f}, idx={idx_crit})")


def make_surveillance_and_adaptive_figure():
    diag_path = ROOT / "research_extension/paper1_publication_revision/passive_tax_followup/passive_diagnostics.json"
    diag = json.loads(diag_path.read_text())

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.1, 2.8), constrained_layout=True)

    # Panel A: Surveillance Crowding Rates (n=4 benchmark)
    N = np.logspace(2, 6, 200)
    delta_1side = 0.25 * (N / 100.0) ** (-0.5)
    delta_glrt = 0.25 * (N / 100.0) ** (-1.0 / 3.0)
    J_1side = (N / 100.0) ** (-1.0)

    ax1.loglog(N, delta_1side, color="#1f4e78", linewidth=1.8, label=r"One-sided test: $\delta_N^* \asymp N^{-1/2}$")
    ax1.loglog(N, delta_glrt, color="#ed7d31", linewidth=1.6, linestyle="--", label=r"Two-sided (GLRT) test: $\delta_N^* \asymp N^{-1/3}$")
    ax1.loglog(N, J_1side, color="#c0392b", linewidth=1.5, linestyle=":", label=r"KL divergence $J_N^* \asymp N^{-1} \to 0$")
    ax1.set_xlabel(r"Sample size $N$")
    ax1.set_ylabel("Equilibrium spacing / divergence")
    ax1.set_title("A. Crowding rates under surveillance")
    ax1.legend(frameon=False, fontsize=8, loc="upper center", bbox_to_anchor=(0.5, -0.2))
    ax1.grid(True, which="both", linestyle=":", alpha=0.4)

    # Panel B: Section S23 Adaptive Passive Incidence RMSE (from passive_diagnostics.json)
    rows = diag["rows"]
    ns = [r["prices"] for r in rows]
    rmses = [r["rmse"] for r in rows]
    base_rows = diag["fixed_2logn_oracle_baseline_rows"]
    b_ns = [r["prices"] for r in base_rows]
    b_rmses = [r["rmse"] for r in base_rows]
    ref_line = [rmses[0] * (ns[0] / n) ** 0.5 for n in ns]

    ax2.loglog(ns, rmses, "o-", color="#1f4e78", linewidth=1.8, markersize=5, label="Adaptive truncation RMSE")
    ax2.loglog(b_ns, b_rmses, "s--", color="#c0392b", linewidth=1.4, markersize=4.5, label=r"Unadapted $2\log n$ baseline")
    ax2.loglog(ns, ref_line, ":", color="#7f8c8d", linewidth=1.2, label=r"$O(n^{-1/2})$ reference slope")
    ax2.set_xlabel(r"Passive sample size $n$")
    ax2.set_ylabel("Quadratic-cost incidence RMSE")
    ax2.set_title("B. Adaptive passive truncation")
    from matplotlib.ticker import LogLocator, FuncFormatter
    ax2.yaxis.set_minor_locator(LogLocator(base=10, subs=(2.0, 5.0)))
    ax2.yaxis.set_minor_formatter(FuncFormatter(lambda v, _: f"{v:g}"))
    ax2.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:g}"))  # round 12 (R6-019): one tick format
    ax2.tick_params(axis="y", which="minor", labelsize=7)
    ax2.legend(frameon=False, fontsize=8, loc="upper center", bbox_to_anchor=(0.5, -0.2))
    ax2.grid(True, which="both", linestyle=":", alpha=0.4)

    out_path = OUT_DIR / "fig_supp_surveillance_mpv.pdf"
    fig.savefig(out_path, bbox_inches="tight")
    plt.close(fig)
    print(f"Wrote {out_path}")


if __name__ == "__main__":
    make_twse_sensitivity_figure()
    make_fragility_figure()
    make_surveillance_and_adaptive_figure()
