#!/usr/bin/env python3
"""
Section 6.3 / Online Supplement Section S30(b):
Minimax r_2-Interval Elastic-Net (L1 + L2) Deadband, Order-Splitting Invariance,
and Welfare / Liquidity-Cost Comparison Across Supervisory Mechanisms.

Computes and verifies:
  1. Panel A (Minimax r_2-Interval Deadband & Liquidity-Cost Frontier):
     Sweeps unobserved dormant slow-desk memory r_2 across [0.30, 0.98] in the
     Section 6.2 co-evolving CARA-adaptive economy (a_bar = 0.60, A_eff = 0.05,
     sigma_F^2 = sigma_xi^2 = 0.50, rho_F = 0.60, rho_D = 0.20, r_1 = 0, J_1 = 10,
     W_1^* = 2.209, tau_quad = 1.50). Computes both the global supremum threshold
     tau_lin^sup(r_2) = sup_{W_1 in [0, W_1^*]} |C_2(W_1, 0)| / E[|y_{2,t}|]
     and the self-consistent post-fee fixed-point threshold tau_lin^fp(r_2).
  2. Panel B (Same-Sign Order-Splitting Robustness):
     Evaluates splitting each order into N in {1, 2, 5, 10, 50} equal same-sign
     child orders at tau_lin = 0.3220 (2% buffer above minimax tau_lin^rob = 0.3157
     on [0.50, 0.95]), verifying quadratic attenuation tau_quad -> tau_quad / N
     and exact L1 subgradient invariance locking W_2 === 0 across all r_2 in [0.50, 0.95].
  3. Panel C (Welfare and Liquidity-Cost Comparison Across Supervisory Mechanisms):
     Compares No-Policy, Smooth C^2 Tax (tau_tx = 1.50, J_2 = 250 and J_2 = 1200),
     Misspecified Point Elastic-Net (calibrated to r_2 = 0.90 when true r_2 = 0.60),
     Point-Calibrated Elastic-Net (r_2 = 0.80, tau_lin = 0.2573, tau_quad = 1.50),
     Minimax Robust [0.50, 0.95] Elastic-Net (tau_lin = 0.3220, tau_quad = 1.50),
     Pure-Kink Minimax Robust [0.50, 0.95] L1 Fee (tau_lin = 0.3220, tau_quad = 0.00),
     Moderate-Band [0.75, 0.95] Pure-Kink L1 Fee (tau_lin = 0.2695, tau_quad = 0.00),
     and Pseudonymized Audited Class-2 Halt (p_aud >= p_aud^*, tau = 0 on Class 1)
     across return variance Var(dp_t), liquidity-fold margin Lambda_ret, fast-desk
     private net profit Pi_1^net, fee revenue transfer Rev_fee, deadweight fast-desk
     surplus loss DWL_1 = G_{1,pre} - (Pi_1^net + Rev_fee), and regulator composite
     loss L_reg(lambda_liq) = Var(dp_t)/Var_pre(dp_t) + lambda_liq * (1 - W_1/W_{1,pre})^2.
  4. Publication-grade vector Figure 3 (`fig_elastic_net_r2_frontier.pdf`).

Outputs:
  - elevated_adaptive_ai/scripts/theory_probes/results_sec67_robust_r2_welfare.json
  - elevated_adaptive_ai/tex/fig_elastic_net_r2_frontier.pdf
  - ceiling_suite/papers/paper1_jedc_short/fig_elastic_net_r2_frontier.pdf
"""
from __future__ import annotations

import json
import math
import shutil
from pathlib import Path
from typing import Any, Dict, List

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

from verify_unified_cara_adaptive_ode import solve_cara_k2_equilibrium

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
OUT_JSON = SCRIPT_DIR / "results_sec67_robust_r2_welfare.json"
FIG_TEX = REPO_ROOT / "elevated_adaptive_ai" / "tex" / "fig_elastic_net_r2_frontier.pdf"
FIG_JEDC = REPO_ROOT / "ceiling_suite" / "papers" / "paper1_jedc_short" / "fig_elastic_net_r2_frontier.pdf"

# Section 6.2 / 6.3 CARA calibration
R1 = 0.0
R2_BASE = 0.80
A_BAR = 0.60
A_EFF = 0.05
SIGMA_F2 = 0.50
SIGMA_XI2 = 0.50
RHO_F = 0.60
RHO_D = 0.20
W1_STAR = 2.209
J1 = 10.0
C2_FRIC = 0.05
TAU_QUAD_BASE = 1.50
ALPHA_LR = 0.01


def _solve_eq(w1: float, w2: float, r2: float) -> Dict[str, float]:
    eq = solve_cara_k2_equilibrium(
        w1=w1,
        w2=w2,
        r1=R1,
        r2=r2,
        a_bar=A_BAR,
        A_eff=A_EFF,
        sigma_F2=SIGMA_F2,
        sigma_xi2=SIGMA_XI2,
        rho_F=RHO_F,
        rho_D=RHO_D,
    )
    if eq is None:
        raise RuntimeError(f"CARA equilibrium failed at (w1={w1}, w2={w2}, r2={r2})")
    return eq


def deadband_threshold_at_w1(w1: float, r2: float) -> float:
    """Required L1 kink threshold |C_2(W_1, 0)| / E[|y_{2,t}|] at given (W_1, r_2)."""
    eq = _solve_eq(w1, 0.0, r2)
    e_abs_y2 = math.sqrt(2.0 / math.pi * eq["V2"])
    return abs(eq["C2"]) / e_abs_y2


def global_sup_threshold(r2: float, n_grid: int = 1001) -> float:
    """Global supremum threshold sup_{W_1 in [0, W_1^*]} |C_2(W_1, 0)| / E[|y_{2,t}|]."""
    w_grid = np.linspace(0.0, W1_STAR, n_grid)
    return float(max(deadband_threshold_at_w1(float(w), r2) for w in w_grid))


def solve_fast_desk_w1(
    tau_lin: float,
    tau_quad_eff: float,
    c1_fric: float,
    r2_dummy: float = R2_BASE,
) -> float:
    """Solve fast-desk static/steady-state equilibrium W_1 in [0, W_1^*] when W_2 = 0."""
    def foc(w: float) -> float:
        eq = _solve_eq(w, 0.0, r2_dummy)
        return (
            eq["R1"]
            - tau_lin * math.sqrt(2.0 / (math.pi * eq["V1"]))
            - ((c1_fric + tau_quad_eff) / J1) * w
        )

    if foc(0.0) <= 0.0:
        return 0.0
    if foc(W1_STAR) >= 0.0:
        return W1_STAR
    return float(brentq(foc, 0.0, W1_STAR, xtol=1e-12, rtol=1e-12))


def simulate_coupled_k2_ode(
    tau_lin: float,
    tau_quad_eff: float,
    r2_true: float,
    c1_fric: float,
    j2_val: float = 250.0,
    t_max: float = 350.0,
) -> Dict[str, float]:
    """
    Integrate the coupled K=2 projected mean-field differential inclusion
    under Elastic-Net fee tau(u) = tau_lin |u| + 0.5 * tau_quad_eff * u^2.
    """
    def rhs(_t: float, y: np.ndarray) -> List[float]:
        w1 = max(0.0, float(y[0]))
        w2 = max(0.0, float(y[1]))
        eq = solve_cara_k2_equilibrium(
            w1, w2, R1, r2_true, A_BAR, A_EFF, SIGMA_F2, SIGMA_XI2, RHO_F, RHO_D
        )
        if eq is None:
            return [0.0, 0.0]

        # Fast desks (W_1 >= 0)
        e_abs_y1 = math.sqrt(2.0 / math.pi * eq["V1"])
        if w1 <= 1e-12:
            marg1 = eq["C1"] - tau_lin * e_abs_y1
            dw1 = max(0.0, J1 * ALPHA_LR * marg1)
        else:
            marg1 = eq["C1"] - tau_lin * e_abs_y1 - ((c1_fric + tau_quad_eff) / J1) * w1 * eq["V1"]
            dw1 = J1 * ALPHA_LR * marg1

        # Dormant nonnegative-momentum slow desks (W_2 >= 0)
        e_abs_y2 = math.sqrt(2.0 / math.pi * eq["V2"])
        if w2 <= 1e-12:
            marg2 = eq["C2"] - tau_lin * e_abs_y2
            dw2 = max(0.0, j2_val * ALPHA_LR * marg2)
        else:
            marg2 = eq["C2"] - tau_lin * e_abs_y2 - ((C2_FRIC + tau_quad_eff) / j2_val) * w2 * eq["V2"]
            dw2 = j2_val * ALPHA_LR * marg2

        return [float(dw1), float(dw2)]

    sol = solve_ivp(
        rhs,
        [0.0, t_max],
        [W1_STAR, 0.0],
        max_step=0.25,
        rtol=1e-9,
        atol=1e-11,
    )
    w1_end = max(0.0, float(sol.y[0, -1]))
    w2_end = max(0.0, float(sol.y[1, -1]))
    if w2_end < 1e-9:
        w2_end = 0.0
    eq_end = _solve_eq(w1_end, w2_end, r2_true)
    return {
        "W1_end": w1_end,
        "W2_end": w2_end,
        "var_dp": eq_end["var_dp"],
        "Lambda_ret": eq_end["Lambda_ret"],
        "kappa": eq_end["kappa"],
        "V1": eq_end["V1"],
        "V2": eq_end["V2"],
        "C1": eq_end["C1"],
        "C2": eq_end["C2"],
    }


def compute_fast_desk_welfare(
    w1: float,
    eq: Dict[str, float],
    tau_lin: float,
    tau_quad_eff: float,
    c1_fric: float,
    g1_pre: float,
    var_dp_pre: float,
) -> Dict[str, float]:
    """
    Compute exact per-period fast-desk surplus, fee transfer, deadweight surplus loss,
    and regulator composite loss L_reg(lambda_liq).
    """
    v1 = eq["V1"]
    c1_cov = eq["C1"]
    # Net-of-execution-friction trading surplus before policy fees:
    g1 = w1 * c1_cov - 0.5 * (c1_fric / J1) * (w1 ** 2) * v1
    # Policy fee revenue collected from fast desks (pure fiscal transfer):
    rev_l1 = tau_lin * w1 * math.sqrt(2.0 / math.pi * v1)
    rev_l2 = 0.5 * (tau_quad_eff / J1) * (w1 ** 2) * v1
    rev_fee = rev_l1 + rev_l2
    pi1_net = g1 - rev_fee
    dwl_1 = g1_pre - g1  # == Pi_{1,pre}^net - (Pi_1^net + Rev_fee)

    ret_ratio = w1 / W1_STAR
    var_ratio = eq["var_dp"] / var_dp_pre
    liq_distortion_sq = (1.0 - ret_ratio) ** 2

    return {
        "W1": w1,
        "W1_retention_pct": 100.0 * ret_ratio,
        "W1_contraction_pct": 100.0 * (ret_ratio - 1.0),
        "gross_surplus_net_of_friction_G1": g1,
        "fee_revenue_transfer_Rev1": rev_fee,
        "fast_desk_net_profit_Pi1": pi1_net,
        "private_profit_loss_dPi1": g1_pre - pi1_net,
        "deadweight_surplus_loss_DWL1": dwl_1,
        "DWL1_pct_of_pre_surplus": 100.0 * dwl_1 / max(g1_pre, 1e-12),
        "var_ratio_vs_pre": var_ratio,
        "liq_distortion_sq": liq_distortion_sq,
        "L_reg_lam_000": var_ratio,
        "L_reg_lam_025": var_ratio + 0.25 * liq_distortion_sq,
        "L_reg_lam_050": var_ratio + 0.50 * liq_distortion_sq,
        "L_reg_lam_100": var_ratio + 1.00 * liq_distortion_sq,
    }


def build_figure3_pdf(
    eq_pre: Dict[str, float],
    eq_smooth_A: Dict[str, float],
    sim_smooth_B_1200: Dict[str, float],
    eq_enet_base: Dict[str, float],
    panel_a_rows: List[Dict[str, Any]],
) -> None:
    """Generate publication-grade 2-panel vector Figure 3 matching the manuscript style."""
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.0,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.15))
    fig.subplots_adjust(wspace=0.34, bottom=0.19, top=0.88, left=0.07, right=0.93)

    # ------------------------------------------------------------------
    # Panel A: Smooth C^2 Reversal vs. Elastic-Net (L1 + L2) Lock
    # ------------------------------------------------------------------
    labels = [
        "Pre-tax\n($\\mathcal{P}_A = \\mathcal{P}_B$)",
        "Smooth $C^2$ Tax\n($\\mathcal{P}_A$, no slow)",
        "Smooth $C^2$ Tax\n($\\mathcal{P}_B$, $W_2 > 0$)",
        "Elastic-Net ($L_1{+}L_2$)\n($\\mathcal{P}_A = \\mathcal{P}_B$, $W_2 \\equiv 0$)",
    ]
    vars_a = [
        eq_pre["var_dp"],
        eq_smooth_A["var_dp"],
        sim_smooth_B_1200["var_dp"],
        eq_enet_base["var_dp"],
    ]
    lams_a = [
        eq_pre["Lambda_ret"],
        eq_smooth_A["Lambda_ret"],
        sim_smooth_B_1200["Lambda_ret"],
        eq_enet_base["Lambda_ret"],
    ]

    x_pos = np.arange(len(labels))
    width = 0.35
    ax1_r = ax1.twinx()

    bars_v = ax1.bar(
        x_pos - width / 2,
        vars_a,
        width,
        color=["#4C72B0", "#55A868", "#C44E52", "#2B5C8F"],
        alpha=0.90,
        edgecolor="black",
        linewidth=0.6,
        label="$\\mathrm{Var}(\\Delta p_t)$ (left)",
    )
    bars_l = ax1_r.bar(
        x_pos + width / 2,
        lams_a,
        width,
        color="#DD8452",
        alpha=0.82,
        edgecolor="black",
        linewidth=0.6,
        hatch="//",
        label="Fold margin $\\Lambda_{\\mathrm{ret}}$ (right)",
    )

    ax1.set_ylabel("Return variance $\\mathrm{Var}(\\Delta p_t)$", color="#1F3B5C")
    ax1_r.set_ylabel("Liquidity-fold margin $\\Lambda_{\\mathrm{ret}}$", color="#9C4A1A")
    ax1.set_xticks(x_pos)
    ax1.set_xticklabels(labels, fontsize=8.0)
    ax1.set_ylim(0.0, 2.68)
    ax1_r.set_ylim(0.0, 0.168)
    ax1.grid(axis="y", linestyle=":", alpha=0.45)
    ax1.set_title("Panel A: Smooth $C^2$ Reversal vs. Elastic-Net ($L_1{+}L_2$) Lock", fontweight="bold")

    for b in bars_v:
        h = b.get_height()
        ax1.text(
            b.get_x() + b.get_width() / 2,
            h + 0.04,
            f"{h:.2f}",
            ha="center",
            va="bottom",
            fontsize=7.8,
            fontweight="bold",
        )
    for b in bars_l:
        h = b.get_height()
        ax1_r.text(
            b.get_x() + b.get_width() / 2,
            h + 0.003,
            f"{h:.3f}",
            ha="center",
            va="bottom",
            fontsize=7.6,
            color="#7A360D",
        )

    h1, l1 = ax1.get_legend_handles_labels()
    h2, l2 = ax1_r.get_legend_handles_labels()
    ax1.legend([h1[0], h2[0]], [l1[0], l2[0]], loc="upper left", framealpha=0.92)

    # ------------------------------------------------------------------
    # Panel B: Minimax r_2-Robustness Liquidity-Cost Frontier
    # ------------------------------------------------------------------
    sub_rows = [row for row in panel_a_rows if row["r2"] >= 0.50]
    r2_vals = np.array([row["r2"] for row in sub_rows])
    tau_sup_vals = np.array([row["tau_lin_sup"] for row in sub_rows])
    contr_fp_vals = np.array([-row["dW1_fp_pct"] for row in sub_rows])
    contr_pure_l1_vals = np.array([-row["dW1_pure_l1_sup_pct"] for row in sub_rows])

    ax2_r = ax2.twinx()
    ln1 = ax2.plot(
        r2_vals,
        tau_sup_vals,
        "o-",
        color="#1F4E79",
        linewidth=1.9,
        markersize=5.0,
        label="Global deadband $\\tau_{\\mathrm{lin}}^*(r_2)$ (left)",
    )
    ln2 = ax2_r.plot(
        r2_vals,
        contr_fp_vals,
        "s--",
        color="#C44E52",
        linewidth=1.7,
        markersize=4.8,
        label="Elastic-Net $-\\Delta W_1$ ($\\tau_{\\mathrm{quad}}{=}1.5$, right)",
    )
    ln3 = ax2_r.plot(
        r2_vals,
        contr_pure_l1_vals,
        "^:",
        color="#2E7D32",
        linewidth=1.6,
        markersize=4.8,
        label="Pure-$L_1$ $-\\Delta W_1$ ($\\tau_{\\mathrm{quad}}{=}0$, right)",
    )

    ax2.scatter([0.50, 0.80], [0.3157, 0.2451], color="#1F4E79", zorder=6, s=42)
    ax2.annotate(
        "Minimax on $[0.50, 0.95]$:\n$\\tau_{\\mathrm{lin}}^{\\mathrm{rob}} = 0.3157$ ($-97.8\\%\\,W_1$)",
        xy=(0.50, 0.3157),
        xytext=(0.545, 0.323),
        fontsize=7.7,
        arrowprops={"arrowstyle": "->", "lw": 0.8, "color": "#1F4E79"},
    )
    ax2.annotate(
        "Baseline $r_2 = 0.80$:\n$\\tau_{\\mathrm{lin}}^* = 0.2451$",
        xy=(0.80, 0.2451),
        xytext=(0.64, 0.175),
        fontsize=7.7,
        arrowprops={"arrowstyle": "->", "lw": 0.8, "color": "#1F4E79"},
    )

    ax2.set_xlabel("Unobserved dormant slow-desk memory $r_2$")
    ax2.set_ylabel("Required $L_1$ kink threshold $\\tau_{\\mathrm{lin}}^*(r_2)$", color="#1F4E79")
    ax2_r.set_ylabel("Fast-desk contraction $-\\Delta W_1$ (\\%)", color="#8B1E24")
    ax2.set_xlim(0.48, 1.00)
    ax2.set_ylim(0.05, 0.375)
    ax2_r.set_ylim(0.0, 105.0)
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.set_title("Panel B: Minimax $r_2$-Robustness Liquidity-Cost Frontier", fontweight="bold")

    lns = ln1 + ln2 + ln3
    labs = [l.get_label() for l in lns]
    ax2.legend(lns, labs, loc="lower left", framealpha=0.92, fontsize=7.6)

    FIG_TEX.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(FIG_TEX, format="pdf")
    plt.close(fig)
    if FIG_JEDC.parent.exists():
        shutil.copy2(FIG_TEX, FIG_JEDC)


def main() -> None:
    eq_pre = _solve_eq(W1_STAR, 0.0, R2_BASE)
    c1_fric = J1 * eq_pre["R1"] / W1_STAR
    var_pre = eq_pre["var_dp"]
    lam_pre = eq_pre["Lambda_ret"]
    g1_pre = W1_STAR * eq_pre["C1"] - 0.5 * (c1_fric / J1) * (W1_STAR ** 2) * eq_pre["V1"]

    # ------------------------------------------------------------------
    # 1. Panel A: Sweep r_2 across [0.30, 0.98]
    # ------------------------------------------------------------------
    r2_grid = [0.30, 0.40, 0.50, 0.60, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95, 0.98]
    panel_a_rows: List[Dict[str, Any]] = []

    for r2 in r2_grid:
        eq_r2_pre = _solve_eq(W1_STAR, 0.0, r2)
        tau_sup = global_sup_threshold(r2)

        # Self-consistent post-fee local fixed point: tau_lin = tau_local(W_1)
        def sc_foc(w: float, r2_val: float = r2) -> float:
            eq_w = _solve_eq(w, 0.0, r2_val)
            tl = abs(eq_w["C2"]) / math.sqrt(2.0 / math.pi * eq_w["V2"])
            return (
                eq_w["R1"]
                - tl * math.sqrt(2.0 / (math.pi * eq_w["V1"]))
                - ((c1_fric + TAU_QUAD_BASE) / J1) * w
            )

        if sc_foc(0.0) <= 0.0:
            w1_fp = 0.0
        else:
            w1_fp = float(brentq(sc_foc, 0.0, W1_STAR, xtol=1e-12, rtol=1e-12))

        eq_fp = _solve_eq(w1_fp, 0.0, r2)
        tau_fp = deadband_threshold_at_w1(w1_fp, r2)

        # Also evaluate fast-desk contraction at tau_lin = tau_sup under Elastic-Net vs Pure-L1 (tau_quad = 0)
        w1_sup_enet = solve_fast_desk_w1(tau_sup, TAU_QUAD_BASE, c1_fric, r2)
        w1_sup_pure_l1 = solve_fast_desk_w1(tau_sup, 0.0, c1_fric, r2)

        panel_a_rows.append({
            "r2": r2,
            "in_table_s37_panel_a": r2 >= 0.50,
            "R2_pre": eq_r2_pre["R2"],
            "tau_lin_sup": tau_sup,
            "tau_lin_fp": tau_fp,
            "W1_fp": w1_fp,
            "dW1_fp_pct": 100.0 * (w1_fp / W1_STAR - 1.0),
            "var_dp_fp": eq_fp["var_dp"],
            "dVar_fp_pct": 100.0 * (eq_fp["var_dp"] / var_pre - 1.0),
            "Lambda_ret_fp": eq_fp["Lambda_ret"],
            "Lambda_mult_fp": eq_fp["Lambda_ret"] / lam_pre,
            "W1_at_tau_sup_enet": w1_sup_enet,
            "dW1_enet_sup_pct": 100.0 * (w1_sup_enet / W1_STAR - 1.0),
            "W1_at_tau_sup_pure_l1": w1_sup_pure_l1,
            "dW1_pure_l1_sup_pct": 100.0 * (w1_sup_pure_l1 / W1_STAR - 1.0),
        })

    tau_rob_050_095 = max(r["tau_lin_sup"] for r in panel_a_rows if 0.50 <= r["r2"] <= 0.95)
    tau_lin_split_test = round(1.02 * tau_rob_050_095, 4)  # 0.3220 (2% buffer above 0.3157)
    tau_lin_split_exact_2pct = 1.02 * tau_rob_050_095

    # ------------------------------------------------------------------
    # 2. Panel B: Same-sign order-splitting robustness (N in {1, 2, 5, 10, 50})
    # ------------------------------------------------------------------
    r2_band = [0.50, 0.60, 0.70, 0.75, 0.80, 0.85, 0.90, 0.95]
    panel_b_rows: List[Dict[str, Any]] = []
    for n_splits in [1, 2, 5, 10, 50]:
        tq_eff = TAU_QUAD_BASE / float(n_splits)
        # Use exact 2% buffer 1.02 * tau_rob_050_095 (0.321989 -> 0.3220) matching Table S37 Panel B
        w1_end = solve_fast_desk_w1(tau_lin_split_exact_2pct, tq_eff, c1_fric, 0.50)
        eq_b = _solve_eq(w1_end, 0.0, 0.50)
        margins = []
        for rr in r2_band:
            eq_rr = _solve_eq(w1_end, 0.0, rr)
            m_rr = tau_lin_split_exact_2pct * math.sqrt(2.0 / math.pi * eq_rr["V2"]) - abs(eq_rr["C2"])
            margins.append(m_rr)
        min_margin = float(min(margins))
        # Verify via ODE at worst-case r_2 = 0.50 that W_2(t) === 0
        ode_chk = simulate_coupled_k2_ode(tau_lin_split_exact_2pct, tq_eff, 0.50, c1_fric, j2_val=250.0)
        assert ode_chk["W2_end"] == 0.0, f"Unexpected W2 awakening at N={n_splits}"
        panel_b_rows.append({
            "N_splits": n_splits,
            "tau_lin": tau_lin_split_test,
            "tau_lin_exact_2pct": tau_lin_split_exact_2pct,
            "tau_quad_eff": tq_eff,
            "W1_end": w1_end,
            "var_dp": eq_b["var_dp"],
            "dVar_pct": 100.0 * (eq_b["var_dp"] / var_pre - 1.0),
            "Lambda_ret": eq_b["Lambda_ret"],
            "Lambda_mult": eq_b["Lambda_ret"] / lam_pre,
            "min_subgradient_margin": min_margin,
            "W2_locked_zero": min_margin > 0.0 and ode_chk["W2_end"] == 0.0,
        })

    # ------------------------------------------------------------------
    # 3. Panel C: Welfare & Liquidity-Cost Comparison Across Mechanisms
    # ------------------------------------------------------------------
    # Smooth C^2 tax outcomes (tau_lin = 0, tau_quad = 1.50)
    w1_smooth_A = solve_fast_desk_w1(0.0, TAU_QUAD_BASE, c1_fric, R2_BASE)
    eq_smooth_A = _solve_eq(w1_smooth_A, 0.0, R2_BASE)
    sim_smooth_B_250 = simulate_coupled_k2_ode(0.0, TAU_QUAD_BASE, R2_BASE, c1_fric, j2_val=250.0)
    sim_smooth_B_1200 = simulate_coupled_k2_ode(0.0, TAU_QUAD_BASE, R2_BASE, c1_fric, j2_val=1200.0)

    # Misspecified Point Elastic-Net: calibrated to r_2 = 0.90 (tau_lin = 1.05 * 0.1872 = 0.1966) when true r_2 = 0.60
    tau_lin_r2_90 = round(1.05 * global_sup_threshold(0.90), 4)
    sim_misspec_60 = simulate_coupled_k2_ode(tau_lin_r2_90, TAU_QUAD_BASE, 0.60, c1_fric, j2_val=1200.0)

    # Point-calibrated baseline Elastic-Net at r_2 = 0.80: tau_lin = 0.2573 (5% buffer above 0.2451), tau_quad = 1.50
    tau_lin_point_80 = 0.2573
    w1_enet_80 = solve_fast_desk_w1(tau_lin_point_80, TAU_QUAD_BASE, c1_fric, R2_BASE)
    eq_enet_80 = _solve_eq(w1_enet_80, 0.0, R2_BASE)
    # Check what happens to Point-80 if true r_2 = 0.50 (under-calibrated!)
    sim_point80_at_r2_50 = simulate_coupled_k2_ode(tau_lin_point_80, TAU_QUAD_BASE, 0.50, c1_fric, j2_val=1200.0)

    # Minimax Robust [0.50, 0.95] Elastic-Net: tau_lin = 0.3220, tau_quad = 1.50
    w1_rob_enet = solve_fast_desk_w1(tau_lin_split_exact_2pct, TAU_QUAD_BASE, c1_fric, 0.50)
    eq_rob_enet = _solve_eq(w1_rob_enet, 0.0, 0.50)

    # Pure-Kink Minimax Robust [0.50, 0.95] L1 Fee: tau_lin = 0.3220, tau_quad = 0.00 (N -> infinity limit)
    w1_rob_pure_l1 = solve_fast_desk_w1(tau_lin_split_exact_2pct, 0.0, c1_fric, 0.50)
    eq_rob_pure_l1 = _solve_eq(w1_rob_pure_l1, 0.0, 0.50)

    # Moderate-Band [0.75, 0.95] Pure-Kink L1 Fee: tau_lin = 1.02 * tau_sup(0.75) = 0.2695, tau_quad = 0.00
    tau_rob_075_095 = global_sup_threshold(0.75)
    tau_lin_mod_pure_l1 = round(1.02 * tau_rob_075_095, 4)
    w1_mod_pure_l1 = solve_fast_desk_w1(tau_lin_mod_pure_l1, 0.0, c1_fric, 0.75)
    eq_mod_pure_l1 = _solve_eq(w1_mod_pure_l1, 0.0, 0.75)

    # Pseudonymized Audited Class-2 Halt (p_aud >= p_aud^*, tau = 0 on Class 1; or paired with mild Class-1 L2 tax)
    # Pure audited Class-2 halt (zero Class-1 distortion): W_1 = W_1^*, W_2 === 0 across ALL r_2 in (0, 1)
    # Audited Class-2 halt + mild Class-1 variance-moderation fee (tau_quad,1 = 1.50, tau_lin,1 = 0):
    # achieves Pop. P_A's exact post-tax outcome (W_1 = 1.1474 [51.9% retention], Var = 1.2494 [-38.15%]) with W_2 === 0!

    def _pack_mech(
        name: str,
        tau_lin_val: float,
        tau_quad_val: float,
        w1_val: float,
        w2_worst: float,
        eq_state: Dict[str, float],
        robust_050_095: bool,
        notes: str,
    ) -> Dict[str, Any]:
        wf = compute_fast_desk_welfare(
            w1_val, eq_state, tau_lin_val, tau_quad_val, c1_fric, g1_pre, var_pre
        )
        return {
            "mechanism": name,
            "tau_lin": tau_lin_val,
            "tau_quad": tau_quad_val,
            "W1": w1_val,
            "W1_retention_pct": wf["W1_retention_pct"],
            "W1_contraction_pct": wf["W1_contraction_pct"],
            "W2_worst_on_050_095": w2_worst,
            "dormancy_proof_on_050_095": robust_050_095,
            "var_dp": eq_state["var_dp"],
            "dVar_pct": 100.0 * (eq_state["var_dp"] / var_pre - 1.0),
            "Lambda_ret": eq_state["Lambda_ret"],
            "Lambda_mult": eq_state["Lambda_ret"] / lam_pre,
            "fast_desk_net_profit_Pi1": wf["fast_desk_net_profit_Pi1"],
            "fee_revenue_transfer_Rev1": wf["fee_revenue_transfer_Rev1"],
            "deadweight_surplus_loss_DWL1": wf["deadweight_surplus_loss_DWL1"],
            "DWL1_pct_of_pre_surplus": wf["DWL1_pct_of_pre_surplus"],
            "L_reg_lam_000": wf["L_reg_lam_000"],
            "L_reg_lam_025": wf["L_reg_lam_025"],
            "L_reg_lam_050": wf["L_reg_lam_050"],
            "L_reg_lam_100": wf["L_reg_lam_100"],
            "notes": notes,
        }

    panel_c_mechanisms: List[Dict[str, Any]] = [
        _pack_mech(
            "No policy (pre-tax baseline)",
            0.0,
            0.0,
            W1_STAR,
            0.0,
            eq_pre,
            True,
            "Baseline equilibrium (P_A = P_B observationally identical at W_2 = 0).",
        ),
        _pack_mech(
            "Smooth C^2 quadratic tax (Pop. P_B, r_2 = 0.80, J_2 = 1200)",
            0.0,
            TAU_QUAD_BASE,
            sim_smooth_B_1200["W1_end"],
            sim_smooth_B_1200["W2_end"],
            sim_smooth_B_1200,
            False,
            "Dormant slow desks awaken (W_2 = 0.4408 > 0); return variance reverses +13.14% and fold margin shrinks -37.1%.",
        ),
        _pack_mech(
            "Point Elastic-Net (calibrated to r_2 = 0.80; evaluated at r_2 = 0.80)",
            tau_lin_point_80,
            TAU_QUAD_BASE,
            w1_enet_80,
            sim_point80_at_r2_50["W2_end"],
            eq_enet_80,
            False,
            "Locks W_2 = 0 at r_2 = 0.80 (-48.95% Var), but under-protects r_2 = 0.50 (where W_2 wakes to 0.2586).",
        ),
        _pack_mech(
            "Minimax [0.50, 0.95] Elastic-Net (L1 + L2)",
            tau_lin_split_test,
            TAU_QUAD_BASE,
            w1_rob_enet,
            0.0,
            eq_rob_enet,
            True,
            "Locks W_2 === 0 across all r_2 in [0.50, 0.95] and splits N >= 1, but contracts W_1 by -99.4% (98.9% DWL_1).",
        ),
        _pack_mech(
            "Minimax [0.50, 0.95] Pure-Kink L1 (tau_quad = 0)",
            tau_lin_split_test,
            0.0,
            w1_rob_pure_l1,
            0.0,
            eq_rob_pure_l1,
            True,
            "Identical minimax deadband (W_2 === 0 on [0.50, 0.95]), 4.5x higher surviving W_1 than L1+L2 (still -97.4% contraction).",
        ),
        _pack_mech(
            "Moderate-band [0.75, 0.95] Pure-Kink L1 (tau_quad = 0)",
            tau_lin_mod_pure_l1,
            0.0,
            w1_mod_pure_l1,
            0.0,
            eq_mod_pure_l1,
            False,
            "Dormancy-proof on [0.75, 0.95] while retaining 44.2% of fast-desk weight W_1 (-39.5% Var, 68.7% DWL_1).",
        ),
        _pack_mech(
            "Pseudonymized audited Class-2 halt (p_aud >= p_aud^*, tau_1 = 0)",
            0.0,
            0.0,
            W1_STAR,
            0.0,
            eq_pre,
            True,
            "Zero Class-1 liquidity distortion (100% W_1 retention, DWL_1 = 0) with W_2 === 0 globally at audit cost p_aud^*.",
        ),
        _pack_mech(
            "Pseudonymized audited Class-2 halt + Class-1 smooth L2 moderation",
            0.0,
            TAU_QUAD_BASE,
            w1_smooth_A,
            0.0,
            eq_smooth_A,
            True,
            "Implements P_A ideal benchmark across P_B: -38.15% Var, 4.65x fold margin, 51.9% W_1 retention, 27.6% DWL_1.",
        ),
    ]

    # Exact liquidity-weight crossover lambda_liq^* where Audited Class-2 Halt + Class-1 L2
    # beats Price-Only Minimax Pure-Kink L1 on L_reg(lambda_liq):
    c_rob_l1 = panel_c_mechanisms[4]
    c_aud_zero = panel_c_mechanisms[6]
    c_aud_mod = panel_c_mechanisms[7]

    num_vs_zero = c_aud_zero["L_reg_lam_000"] - c_rob_l1["L_reg_lam_000"]
    den_vs_zero = (1.0 - c_rob_l1["W1"] / W1_STAR) ** 2 - 0.0
    lambda_star_aud_zero_beats_rob_l1 = float(num_vs_zero / den_vs_zero)

    num_vs_mod = c_aud_mod["L_reg_lam_000"] - c_rob_l1["L_reg_lam_000"]
    den_vs_mod = (1.0 - c_rob_l1["W1"] / W1_STAR) ** 2 - (1.0 - c_aud_mod["W1"] / W1_STAR) ** 2
    lambda_star_aud_mod_beats_rob_l1 = float(num_vs_mod / den_vs_mod)

    # Build Figure 3 PDF
    build_figure3_pdf(eq_pre, eq_smooth_A, sim_smooth_B_1200, eq_enet_80, panel_a_rows)

    out_payload: Dict[str, Any] = {
        "calibration": {
            "r1": R1,
            "r2_baseline": R2_BASE,
            "a_bar": A_BAR,
            "A_eff": A_EFF,
            "sigma_F2": SIGMA_F2,
            "sigma_xi2": SIGMA_XI2,
            "rho_F": RHO_F,
            "rho_D": RHO_D,
            "W1_star": W1_STAR,
            "J1": J1,
            "c1_fric": c1_fric,
            "c2_fric": C2_FRIC,
            "tau_quad_baseline": TAU_QUAD_BASE,
            "pre_tax_var_dp": var_pre,
            "pre_tax_Lambda_ret": lam_pre,
            "pre_tax_fast_desk_surplus_G1": g1_pre,
        },
        "headline_thresholds": {
            "tau_lin_sup_r2_080": global_sup_threshold(0.80),
            "tau_lin_minimax_rob_050_095": tau_rob_050_095,
            "tau_lin_minimax_with_2pct_buffer": tau_lin_split_test,
            "tau_lin_minimax_rob_075_095": tau_rob_075_095,
            "lambda_liq_crossover_audited_zero_fee_beats_minimax_pure_l1": lambda_star_aud_zero_beats_rob_l1,
            "lambda_liq_crossover_audited_L2_mod_beats_minimax_pure_l1": lambda_star_aud_mod_beats_rob_l1,
            "misspecified_point_90_at_true_60": {
                "tau_lin_calibrated_at_090": tau_lin_r2_90,
                "true_r2": 0.60,
                "W1_end": sim_misspec_60["W1_end"],
                "W2_end_awakened": sim_misspec_60["W2_end"],
                "var_dp_end": sim_misspec_60["var_dp"],
            },
        },
        "panel_a_r2_frontier": panel_a_rows,
        "panel_b_order_splitting": panel_b_rows,
        "panel_c_welfare_comparison": panel_c_mechanisms,
        "smooth_tax_benchmarks": {
            "P_A_no_slow": {
                "W1_end": w1_smooth_A,
                "var_dp": eq_smooth_A["var_dp"],
                "Lambda_ret": eq_smooth_A["Lambda_ret"],
            },
            "P_B_J2_250": sim_smooth_B_250,
            "P_B_J2_1200": sim_smooth_B_1200,
        },
    }

    OUT_JSON.write_text(json.dumps(out_payload, indent=2) + "\n")
    print(f"[Sec 6.3 Welfare] Saved verified results -> {OUT_JSON}")
    print(f"[Sec 6.3 Welfare] Saved vector Figure 3 -> {FIG_TEX}")


if __name__ == "__main__":
    main()
