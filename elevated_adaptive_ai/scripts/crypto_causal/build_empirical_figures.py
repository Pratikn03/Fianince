#!/usr/bin/env python3
"""Generate 4 publication-grade vector PDF empirical figures for the paper."""

import json
import math
import os
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch
from matplotlib.lines import Line2D

# Match paper's exact serif/palette style (cf. round2_polish_verify_and_plot.py)
plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.facecolor": "white",
    "axes.facecolor": "white",
    "savefig.facecolor": "white",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

# Muted navy / teal / crimson / slate palette
NAVY = "#1e3a8a"
BLUE = "#1d4ed8"
TEAL = "#0f766e"
CRIMSON = "#b91c1c"
SLATE = "#475569"
LIGHT_SLATE = "#94a3b8"
GRID_COLOR = "#cbd5e1"

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
FIG_DIR = os.path.join(BASE_DIR, "figures")
os.makedirs(FIG_DIR, exist_ok=True)


def load_json(filename: str) -> dict:
    with open(os.path.join(BASE_DIR, filename), "r") as f:
        return json.load(f)


def build_fig1_gmx_event_study(gmx: dict) -> str:
    """Figure 1: GMX v2 Event Study & Relabeling (Tests 5 & 7)."""
    test5 = gmx["test5_full"]
    did = test5["did_family"]
    placebo = test5["placebo_did"]
    decay = gmx["test7_relabeling_and_decay"]["ema_tag_decay"]

    fig, (ax_a, ax_b) = plt.subplots(
        1, 2, figsize=(11.2, 4.3), dpi=300, gridspec_kw={"width_ratios": [1.22, 1.0]}
    )

    # --- Panel A: Placebo vs Post-Shock DiD Estimates ---
    # Row 3 (top): abs_x_bps on top x-axis (bps)
    # Rows 2, 1, 0: active_slow_wallets, slow_flow_share, new_wallet_flow_share on bottom x-axis
    # Align x=0 at 1/3 of axis width on both top and bottom axes:
    # Bottom: [-0.11, +0.22] -> 0 is at 1/3
    # Top:    [-3.00, +6.00] -> 0 is at 1/3
    ax_a.set_xlim(-0.11, 0.27)
    ax_a_top = ax_a.twiny()
    ax_a_top.spines["right"].set_visible(False)
    ax_a_top.set_xlim(-3.0 * (0.38 / 0.33), 6.0 * (0.38 / 0.33))
    # Keep x=0 aligned at 0.11/0.38 = 0.2895 of axis width:
    ax_a_top.set_xlim(-3.0, 7.363636)
    ax_a_top.set_xlabel(r"DiD Estimate for $|x_{i,t}|$ (bps, top axis)", color=SLATE, labelpad=6)
    ax_a_top.tick_params(axis="x", colors=SLATE)

    ax_a.axvline(0.0, color=SLATE, ls="--", lw=1.0, alpha=0.75, zorder=1)
    ax_a.axhline(2.5, color=GRID_COLOR, ls="-", lw=0.9, zorder=1)

    rows = [
        ("New-Wallet Flow Share", "TestC_new_wallet_flow_share", False),
        ("Slow-EMA Flow Share", "TestC_slow_flow_share", False),
        ("Active Slow Wallets", "TestC_active_slow_wallets", False),
        (r"$|x_{i,t}|$ (bps, top axis)", "TestA_abs_x_bps", True),
    ]

    z95 = 1.959963984540054
    for y_idx, (label, key, use_top) in enumerate(rows):
        target_ax = ax_a_top if use_top else ax_a

        # Pre-shock placebo
        p_entry = placebo[key]
        p_coef = p_entry["coef"]
        p_ci = z95 * p_entry["se"]
        target_ax.errorbar(
            p_coef,
            y_idx + 0.16,
            xerr=p_ci,
            fmt="s",
            color=SLATE,
            ecolor=LIGHT_SLATE,
            elinewidth=1.6,
            capsize=3,
            ms=5.0,
            zorder=4,
        )

        # Post-shock DiD
        d_entry = did[key]
        d_coef = d_entry["coef"]
        d_ci = z95 * d_entry["se"]
        p_rw = d_entry["rw_fwer_p_value"]
        is_sig = p_rw < 0.05
        col = CRIMSON if is_sig else BLUE
        target_ax.errorbar(
            d_coef,
            y_idx - 0.16,
            xerr=d_ci,
            fmt="o",
            color=col,
            ecolor=col,
            elinewidth=1.8,
            capsize=3.2,
            ms=5.5,
            zorder=5,
        )

        # Right-aligned clean annotation
        if key == "TestC_new_wallet_flow_share":
            ann = rf"$\hat{{\beta}}={d_coef:+.4f},\ p_{{\mathrm{{RW}}}}={p_rw:.4f}$"
            x_ann = d_coef + d_ci + 0.008
            target_ax.text(
                x_ann,
                y_idx - 0.16,
                ann,
                va="center",
                ha="left",
                fontsize=7.6,
                color=CRIMSON,
                fontweight="bold",
                bbox=dict(boxstyle="round,pad=0.2", facecolor="#fef2f2", edgecolor="#fecaca", lw=0.7),
            )
        elif use_top:
            ann = rf"$\hat{{\beta}}={d_coef:+.2f},\ p_{{\mathrm{{RW}}}}={p_rw:.3f}$"
            target_ax.text(
                0.35,
                y_idx - 0.36,
                ann,
                va="center",
                ha="left",
                fontsize=7.5,
                color=NAVY,
            )
        else:
            ann = rf"$\hat{{\beta}}={d_coef:+.3f},\ p_{{\mathrm{{RW}}}}={p_rw:.3f}$"
            x_ann = max(d_coef + d_ci + 0.008, 0.095)
            target_ax.text(
                x_ann,
                y_idx - 0.16,
                ann,
                va="center",
                ha="left",
                fontsize=7.5,
                color=NAVY,
            )

    ax_a.set_yticks([0, 1, 2, 3])
    ax_a.set_yticklabels([r[0] for r in rows])
    ax_a.set_ylim(-0.6, 4.45)
    ax_a.set_xlabel("DiD Estimate (share / wallet count, bottom axis)")
    ax_a.set_title("(a) Pre-Shock Placebo vs. Post-Shock DiD (2024-06-07)", pad=10)
    ax_a.grid(axis="x", color=GRID_COLOR, ls=":", alpha=0.35)

    legend_a = [
        Line2D([0], [0], marker="s", color=SLATE, lw=1.4, ms=5, label="Pre-shock placebo (95% CI)"),
        Line2D([0], [0], marker="o", color=BLUE, lw=1.6, ms=5.5, label=r"Post-shock DiD ($p_{\mathrm{RW}} \geq 0.05$)"),
        Line2D([0], [0], marker="o", color=CRIMSON, lw=1.6, ms=5.5, label=r"Post-shock cross-section ($p_{\mathrm{RW}} < 0.05$)"),
    ]
    ax_a.legend(handles=legend_a, loc="upper center", ncol=1, frameon=True, facecolor="white", framealpha=0.95)

    # --- Panel B: Pre-Shock EMA Tag Persistence Across Weeks 1-3 ---
    weeks = ["week_1", "week_2", "week_3"]
    x_pos = np.arange(len(weeks))
    n_act = [decay[w]["n_active_wallets"] for w in weeks]
    x_labels = [f"Week {i+1}\n(n={n})" for i, n in enumerate(n_act)]

    r_ema_p = [decay[w]["pearson_r_ema_fast"] for w in weeks]
    r_ema_s = [decay[w]["spearman_r_ema_fast"] for w in weeks]
    r_rho_p = [decay[w]["pearson_r_rho_order"] for w in weeks]

    w_bar = 0.24
    b1 = ax_b.bar(x_pos - w_bar, r_ema_p, width=w_bar, color=NAVY, alpha=0.9, label=r"$\hat{r}_{\mathrm{EMA}}$ (Pearson $r$)")
    b2 = ax_b.bar(x_pos, r_ema_s, width=w_bar, color=TEAL, alpha=0.88, label=r"$\hat{r}_{\mathrm{EMA}}$ (Spearman $\rho$)")
    b3 = ax_b.bar(x_pos + w_bar, r_rho_p, width=w_bar, color=CRIMSON, alpha=0.88, label=r"$\hat{\rho}_{\mathrm{order}}$ (Pearson $r$)")

    for bars in (b1, b2, b3):
        for bar in bars:
            h = bar.get_height()
            ax_b.text(
                bar.get_x() + bar.get_width() / 2.0,
                h + 0.012,
                f"{h:.2f}",
                ha="center",
                va="bottom",
                fontsize=7.3,
                color="#1e293b",
            )

    ax_b.set_xticks(x_pos)
    ax_b.set_xticklabels(x_labels)
    ax_b.set_ylim(0, 0.72)
    ax_b.set_ylabel("Pre- vs. Post-Shock Correlation")
    ax_b.set_title(r"(b) Pre-Shock EMA Tag Persistence ($N_{\mathrm{pre}}=1,227$)", pad=10)
    ax_b.grid(axis="y", color=GRID_COLOR, ls=":", alpha=0.4)
    ax_b.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92)
    ax_b.text(
        0.03,
        0.92,
        r"All $p < 10^{-6}$ across Weeks 1–3",
        transform=ax_b.transAxes,
        fontsize=7.8,
        color=SLATE,
        bbox=dict(boxstyle="round,pad=0.25", facecolor="#f8fafc", edgecolor=GRID_COLOR, lw=0.7),
    )

    plt.tight_layout()
    out_path = os.path.join(FIG_DIR, "fig_gmx_v2_event_study.pdf")
    plt.savefig(out_path, bbox_inches="tight")
    plt.close()
    return out_path


def build_fig2_test6_fisher(fisher: dict) -> str:
    """Figure 2: Test 6 Empirical Fisher-Loss Decomposition."""
    pro = fisher["proshares_daily_nav"]
    intra = fisher["intraday_5m_basis"]

    entries = [
        ("SSO\n(Daily)", pro["SSO"]["unlevered_sigma_F"]),
        ("SDS\n(Daily)", pro["SDS"]["unlevered_sigma_F"]),
        ("TQQQ\n(Daily)", pro["TQQQ"]["unlevered_sigma_F"]),
        ("SQQQ\n(Daily)", pro["SQQQ"]["unlevered_sigma_F"]),
        ("POOLED\n(Daily)", pro["POOLED_FE"]["unlevered_sigma_F"]),
        ("SPY vs ES\n(5-min)", intra["SPY_vs_ES"]["decomposition_results"]),
        ("QQQ vs NQ\n(5-min)", intra["QQQ_vs_NQ"]["decomposition_results"]),
    ]

    labels = [e[0] for e in entries]
    masking = [e[1]["decomposition"]["variance_masking_ratio_sq"] for e in entries]
    atten = [e[1]["decomposition"]["first_diff_attenuation_1minus_a_over_2"] for e in entries]
    f_ratio = [e[1]["fisher_ratio_whittle"] for e in entries]

    fig, ax = plt.subplots(figsize=(10.2, 4.4), dpi=300)
    x = np.arange(len(entries))
    w = 0.25

    ax.set_yscale("log")
    ax.set_ylim(1e-4, 8e7)
    ax.axhline(1.0, color=SLATE, ls="--", lw=1.0, zorder=2)

    # Bars anchored at 1.0 so amplification (>1) extends up and attenuation (<1) extends down
    b_mask = ax.bar(
        x - w,
        [v - 1.0 for v in masking],
        bottom=1.0,
        width=w,
        color=TEAL,
        alpha=0.9,
        label=r"Variance masking $(\sigma_F / \sigma_e)^2$",
        zorder=3,
    )
    b_att = ax.bar(
        x,
        [1.0 - v for v in atten],
        bottom=atten,
        width=w,
        color=NAVY,
        alpha=0.9,
        label=r"First-diff. attenuation $(1 - \hat{a})/2$",
        zorder=3,
    )
    b_fish = ax.bar(
        x + w,
        [v - 1.0 for v in f_ratio],
        bottom=1.0,
        width=w,
        color=CRIMSON,
        alpha=0.9,
        label=r"Whittle Fisher ratio $\mathcal{I}_x / \mathcal{I}_{\Delta p}$",
        zorder=3,
    )

    # Annotate Fisher ratios and attenuation cleanly
    for i, (m_val, a_val, f_val) in enumerate(zip(masking, atten, f_ratio)):
        if f_val >= 1e6:
            f_txt = f"{f_val/1e6:.2f}e6×"
        elif f_val >= 1e4:
            f_txt = f"{f_val/1e3:.1f}k×"
        else:
            f_txt = f"{f_val:,.0f}×"
        ax.text(
            x[i] + w,
            f_val * 1.28,
            f_txt,
            ha="center",
            va="bottom",
            fontsize=7.4,
            color=CRIMSON,
            fontweight="bold",
        )
        # Attenuation label below bottom of bar
        a_txt = f"{a_val:.4f}" if a_val < 0.01 else f"{a_val:.2f}"
        ax.text(
            x[i],
            a_val * 0.68,
            a_txt,
            ha="center",
            va="top",
            fontsize=7.0,
            color=NAVY,
        )

    ax.axvline(4.5, color=SLATE, ls=":", lw=1.1, alpha=0.8)
    ax.text(2.0, 2.2e6, "Daily ProShares NAV (N = 4,230 / 16,920)", ha="center", fontsize=8.3, color=SLATE)
    ax.text(5.5, 2.2e7, "Intraday 5-min Basis (N = 3,783 / 3,785)", ha="center", fontsize=8.3, color=SLATE)

    ax.set_xticks(x)
    ax.set_xticklabels(labels)
    ax.set_ylabel("Ratio / Attenuation Factor (log scale, baseline = 1.0)")
    ax.set_title(r"Empirical Fisher-Loss Decomposition: Pricing Error $x_t$ vs. First-Differenced Returns $\Delta p_t$", pad=28)
    ax.grid(axis="y", which="major", color=GRID_COLOR, ls=":", alpha=0.45)
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, 1.11), ncol=3, frameon=True, facecolor="white", framealpha=0.95)

    plt.tight_layout()
    out_path = os.path.join(FIG_DIR, "fig_test6_fisher_decomposition.pdf")
    plt.savefig(out_path, bbox_inches="tight")
    plt.close()
    return out_path


def build_fig3_test12_oos_deferral(oos: dict) -> str:
    """Figure 3: Test 12 Real-Data OOS Deferral Backtest (2010-2019 -> 2020-2026)."""
    splits = oos["train_calibrated_ceilings"]["splits"]
    split_keys = ["oos_2020_2026", "covid_2020_shock", "vol_2022_regime"]
    split_labels = [
        f"OOS 2020–2026\n(N={splits['oos_2020_2026']['n_episodes']:,})",
        f"COVID-19 Shock\n(N={splits['covid_2020_shock']['n_episodes']})",
        f"2022 Vol Regime\n(N={splits['vol_2022_regime']['n_episodes']})",
    ]

    rules = [
        ("ceiling_calibrated", "Ceiling-only calibrated", NAVY),
        ("known_a_calibrated", r"Known-$a$ calibrated", TEAL),
        ("fitted_a_calibrated", r"Fitted-$a$ calibrated", CRIMSON),
    ]

    fig, ax = plt.subplots(figsize=(8.8, 4.4), dpi=300)
    x = np.arange(len(split_keys))
    w = 0.24

    for idx, (r_key, r_label, r_col) in enumerate(rules):
        means = [splits[sk]["rules"][r_key]["mean_loss"] for sk in split_keys]
        ses = [splits[sk]["rules"][r_key]["se_loss"] for sk in split_keys]
        offset = (idx - 1) * w
        bars = ax.bar(
            x + offset,
            means,
            yerr=ses,
            width=w,
            color=r_col,
            alpha=0.9,
            capsize=3.2,
            error_kw={"elinewidth": 1.3, "ecolor": "#1e293b"},
            label=r_label,
            zorder=3,
        )
        for j, bar in enumerate(bars):
            h = bar.get_height()
            ax.text(
                bar.get_x() + bar.get_width() / 2.0,
                h + ses[j] + 0.0025,
                f"{h:.4f}",
                ha="center",
                va="bottom",
                fontsize=7.1,
                color="#1e293b",
            )

    # Annotate exact paired loss penalty (fitted_a - ceiling_only)
    for i, sk in enumerate(split_keys):
        diff = splits[sk]["paired_fitted_cal_minus_ceil_cal"]["mean_diff"]
        top_y = max(
            splits[sk]["rules"]["fitted_a_calibrated"]["mean_loss"] + splits[sk]["rules"]["fitted_a_calibrated"]["se_loss"],
            splits[sk]["rules"]["known_a_calibrated"]["mean_loss"] + splits[sk]["rules"]["known_a_calibrated"]["se_loss"],
        )
        ax.text(
            x[i],
            top_y + 0.013,
            rf"$\Delta_{{\mathrm{{fit}}-\mathrm{{ceil}}}} = {diff:+.4f}$" + "\n(p < 0.001)",
            ha="center",
            va="bottom",
            fontsize=7.6,
            color=CRIMSON,
            bbox=dict(boxstyle="round,pad=0.22", facecolor="#fef2f2", edgecolor="#fecaca", lw=0.7),
        )

    ax.set_xticks(x)
    ax.set_xticklabels(split_labels)
    ax.set_ylim(0, 0.195)
    ax.set_ylabel("Out-of-Sample Decision Loss (± 1 SE)")
    ax.set_title("OOS Deferral Backtest (2010–2019 Train → 2020–2026 Test, Low-Persistence Daily NAV)")
    ax.grid(axis="y", color=GRID_COLOR, ls=":", alpha=0.45)
    ax.legend(loc="upper center", ncol=3, frameon=True, facecolor="white", framealpha=0.95)

    plt.tight_layout()
    out_path = os.path.join(FIG_DIR, "fig_test12_oos_deferral.pdf")
    plt.savefig(out_path, bbox_inches="tight")
    plt.close()
    return out_path


def build_fig4_test9_crowding_cliff(gmx: dict) -> str:
    """Figure 4: Test 9 Multi-Horizon Crowding Cliff Across 17 GMX v2 Markets."""
    t9 = gmx["test9_crowding_cliff"]
    table = t9["market_regime_table"]
    cliff = t9["crowding_cliff_pooled_var_x"]

    j_all = np.array([row["J_hat_pos_ema"] for row in table], dtype=float)
    v_all = np.array([row["var_x_bps"] for row in table], dtype=float)
    regimes = [row["regime"] for row in table]
    markets = [row["market"] for row in table]

    # Exact OLS refit matching run_gmx_tests_5_7_9.py
    X_lin = np.column_stack([np.ones(len(j_all)), j_all])
    b_lin = np.linalg.lstsq(X_lin, v_all, rcond=None)[0]

    j_star = cliff["step_jump"]["j_star"]
    step_ind = (j_all >= j_star).astype(float)
    X_step = np.column_stack([np.ones(len(j_all)), j_all, step_ind])
    b_step = np.linalg.lstsq(X_step, v_all, rcond=None)[0]

    fig, ax = plt.subplots(figsize=(8.6, 4.5), dpi=300)

    # Shaded post-cliff region
    j_max = float(np.max(j_all)) * 1.05
    ax.axvspan(j_star, j_max, color="#fee2e2", alpha=0.35, zorder=0, label=rf"Post-cliff zone ($\hat{{J}}_m \geq J^*={j_star:.1f}$)")
    ax.axvline(j_star, color=CRIMSON, ls=":", lw=1.3, alpha=0.85, zorder=2)

    # Scatter pre vs post
    pre_mask = np.array([r == "pre" for r in regimes])
    post_mask = ~pre_mask
    ax.scatter(
        j_all[pre_mask],
        v_all[pre_mask],
        c=NAVY,
        marker="o",
        s=48,
        alpha=0.88,
        edgecolor="white",
        lw=0.7,
        zorder=4,
        label="Pre-shock (17 markets)",
    )
    ax.scatter(
        j_all[post_mask],
        v_all[post_mask],
        c=TEAL,
        marker="^",
        s=52,
        alpha=0.88,
        edgecolor="white",
        lw=0.7,
        zorder=4,
        label="Post-shock (17 markets)",
    )

    # Linear fit
    j_grid = np.linspace(0, j_max, 300)
    ax.plot(
        j_grid,
        b_lin[0] + b_lin[1] * j_grid,
        color=SLATE,
        ls="--",
        lw=1.7,
        zorder=3,
        label=rf"Linear OLS ($R^2={cliff['linear']['r2']:.3f}$)",
    )

    # Step-jump fit (two segments around j_star)
    j_left = np.linspace(0, j_star - 0.1, 100)
    j_right = np.linspace(j_star, j_max, 200)
    ax.plot(
        j_left,
        b_step[0] + b_step[1] * j_left,
        color=CRIMSON,
        lw=2.2,
        zorder=5,
        label=rf"Step-jump cliff ($J^*={j_star:.1f},\ R^2={cliff['step_jump']['r2']:.3f},\ F={cliff['step_jump']['f_vs_linear']:.2f},\ p={cliff['step_jump']['f_pvalue']:.4f}$)",
    )
    ax.plot(
        j_right,
        b_step[0] + b_step[1] * j_right + b_step[2],
        color=CRIMSON,
        lw=2.2,
        zorder=5,
    )
    ax.plot(
        [j_star, j_star],
        [b_step[0] + b_step[1] * j_star, b_step[0] + b_step[1] * j_star + b_step[2]],
        color=CRIMSON,
        ls="-",
        lw=1.5,
        alpha=0.75,
        zorder=5,
    )

    # Clean non-overlapping market annotations for key points
    offsets = {
        ("DOGE", "post"): (12, -4),
        ("UNI", "pre"): (12, 4),
        ("DOGE", "pre"): (12, 4),
        ("SOL", "pre"): (12, 4),
        ("XRP", "post"): (-10, 14),
        ("ARB", "post"): (10, 8),
        ("BTC", "pre"): (0, 12),
        ("ETH", "pre"): (-14, 12),
    }
    for row in table:
        key = (row["market"], row["regime"])
        if key in offsets:
            dx, dy = offsets[key]
            ax.annotate(
                f"{row['market']} ({row['regime']})",
                xy=(row["J_hat_pos_ema"], row["var_x_bps"]),
                xytext=(dx, dy),
                textcoords="offset points",
                fontsize=7.3,
                color="#1e293b",
                arrowprops=dict(arrowstyle="-", color=LIGHT_SLATE, lw=0.6),
            )

    ax.set_xlim(0, j_max)
    ax.set_ylim(-20, 860)
    ax.set_xlabel(r"Estimated Active Momentum-Wallet Count $\hat{J}_m$")
    ax.set_ylabel(r"Realized Basis Variance $\mathrm{Var}(x_{m,t})$ ($\mathrm{bps}^2$)")
    ax.set_title("Multi-Horizon Crowding Cliff Across 17 GMX v2 Markets (Pooled Pre/Post, N = 34)")
    ax.grid(True, color=GRID_COLOR, ls=":", alpha=0.4)
    ax.legend(loc="upper right", frameon=True, facecolor="white", framealpha=0.92)

    plt.tight_layout()
    out_path = os.path.join(FIG_DIR, "fig_test9_crowding_cliff.pdf")
    plt.savefig(out_path, bbox_inches="tight")
    plt.close()
    return out_path


def main():
    gmx = load_json("results_gmx_tests_5_7_9.json")
    fisher = load_json("results_test6_fisher.json")
    oos = load_json("results_test12_oos_deferral.json")

    paths = [
        build_fig1_gmx_event_study(gmx),
        build_fig2_test6_fisher(fisher),
        build_fig3_test12_oos_deferral(oos),
        build_fig4_test9_crowding_cliff(gmx),
    ]
    for p in paths:
        size = os.path.getsize(p)
        print(f"Generated: {p} ({size:,} bytes)")


if __name__ == "__main__":
    main()
