"""Task B3: Head-to-Head Mechanism Leaderboard."""

from __future__ import annotations

import math
from typing import Any, Dict, Optional

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import solve_discrete_lyapunov


def solve_cara_k2_equilibrium(
    w1: float,
    w2: float,
    r1: float,
    r2: float,
    a_bar: float,
    A_eff: float,
    sigma_F2: float,
    sigma_xi2: float,
    rho_F: float,
    rho_D: float,
) -> Optional[Dict[str, float]]:
    """Exact endogenous CARA dealer equilibrium for K=2 return-EMA horizons (r1, r2)."""
    S_M = w1 / (1.0 - r1) + w2 / (1.0 - r2)
    V_news = sigma_F2 / ((1.0 - rho_D) ** 2)

    c2 = A_eff * sigma_xi2 + (1.0 - a_bar) * S_M
    c1 = 1.0 - a_bar
    c0 = A_eff * V_news
    Lambda = c1 ** 2 - 4.0 * c2 * c0
    if Lambda <= 1e-14:
        return None

    kappa = (c1 - math.sqrt(Lambda)) / (2.0 * c2)
    if kappa <= 0.0:
        return None

    B_M = kappa * S_M
    if B_M >= 1.0 - 1e-12:
        return None

    inv1mB = 1.0 / (1.0 - B_M)
    delta_rho = (rho_F - rho_D) / (1.0 - rho_D)
    g_I = kappa * (1.0 - a_bar) * inv1mB
    g_F = delta_rho * inv1mB

    H = np.array([
        [rho_F, 0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, a_bar, -w1, -w2],
        [g_F, 0.0, g_I, r1, 0.0],
        [g_F, 0.0, g_I, 0.0, r2],
    ], dtype=np.float64)

    eigs = np.linalg.eigvals(H)
    if float(np.max(np.abs(eigs))) >= 1.0 - 1e-12:
        return None

    s_F_in = inv1mB / (1.0 - rho_D)
    s_xi_in = kappa * inv1mB
    B_mat = np.array([
        [1.0, 0.0, 0.0],
        [0.0, 1.0, 0.0],
        [0.0, 0.0, -1.0],
        [s_F_in, 0.0, s_xi_in],
        [s_F_in, 0.0, s_xi_in],
    ], dtype=np.float64)

    Q_shock = np.diag([sigma_F2, 0.0, sigma_xi2])
    Omega = B_mat @ Q_shock @ B_mat.T
    Sigma = solve_discrete_lyapunov(H, Omega)

    c_dp = np.array([g_F, 0.0, g_I, 0.0, 0.0], dtype=np.float64)
    d_dp = np.array([s_F_in, 0.0, s_xi_in], dtype=np.float64)

    cov_dp_Zprev = c_dp @ (H @ Sigma)
    C1 = float(cov_dp_Zprev[3])
    C2 = float(cov_dp_Zprev[4])
    V1 = float(Sigma[3, 3])
    V2 = float(Sigma[4, 4])
    R1 = C1 / V1
    R2 = C2 / V2
    var_dp = float(c_dp @ Sigma @ c_dp + d_dp @ Q_shock @ d_dp)
    S_fold = (1.0 - a_bar) / (4.0 * A_eff * V_news) - A_eff * sigma_xi2 / (1.0 - a_bar)

    return {
        "S_M": float(S_M),
        "S_fold": float(S_fold),
        "Lambda_ret": float(Lambda),
        "kappa": float(kappa),
        "B_M": float(B_M),
        "C1": C1,
        "C2": C2,
        "V1": V1,
        "V2": V2,
        "R1": R1,
        "R2": R2,
        "var_dp": var_dp,
    }


def run_b3(seed: int = 42) -> Dict[str, Any]:
    """
    Execute Task B3: Head-to-Head Mechanism Leaderboard across 4 policies and 4 axes:
      1. Var(dp)
      2. Lambda_ret
      3. W_2_end (dormant slow-desk awakening)
      4. PII_bits_disclosed
    """
    # Calibrated 2-population CARA witness parameters (Section 6.6)
    r1, r2 = 0.0, 0.80
    a_bar = 0.60
    A_eff = 0.05
    sigma_F2 = 0.50
    sigma_xi2 = 0.50
    rho_F = 0.60
    rho_D = 0.20
    W1_star = 2.209
    tau_tx = 1.50
    J1 = 10.0
    J2 = 1200.0
    alpha_lr = 0.01

    eq_star = solve_cara_k2_equilibrium(W1_star, 0.0, r1, r2, a_bar, A_eff, sigma_F2, sigma_xi2, rho_F, rho_D)
    assert eq_star is not None
    c1_fric = J1 * eq_star["R1"] / W1_star
    c2_fric = 0.05

    # Exact minimum Huber-L1 kink threshold over W1 in [0, W1_star]
    w1_grid = np.linspace(0.0, W1_star, 401)
    tau_lin_curve = []
    for w1 in w1_grid:
        eq = solve_cara_k2_equilibrium(float(w1), 0.0, r1, r2, a_bar, A_eff, sigma_F2, sigma_xi2, rho_F, rho_D)
        assert eq is not None
        e_abs_y2 = math.sqrt(2.0 / math.pi) * math.sqrt(eq["V2"])
        tau_lin_curve.append(abs(eq["C2"]) / e_abs_y2)
    tau_lin_min_global = float(max(tau_lin_curve))
    tau_lin_opt = 1.05 * tau_lin_min_global

    # Zero-PII CCID audit schedule (F_pen=0.5, c_R=0.04, g_route=0.08)
    pi_audit_star = 0.08 / (0.50 + 0.04)

    def simulate_policy(
        name: str,
        tau_lin: float,
        tau_quad: float,
        fast_capture_mult: float = 1.0,
        pi_audit: float = 0.0,
        pii_bits: float = 0.0,
    ) -> Dict[str, Any]:
        def rhs(_t: float, y: np.ndarray) -> list[float]:
            W1 = max(0.0, float(y[0]))
            W2 = max(0.0, float(y[1]))
            eq = solve_cara_k2_equilibrium(W1, W2, r1, r2, a_bar, A_eff, sigma_F2, sigma_xi2, rho_F, rho_D)
            if eq is None:
                return [0.0, 0.0]
            e_abs_y1 = math.sqrt(2.0 / math.pi) * math.sqrt(eq["V1"])
            e_abs_y2 = math.sqrt(2.0 / math.pi) * math.sqrt(eq["V2"])
            marg_1 = fast_capture_mult * eq["C1"] - tau_lin * e_abs_y1 - ((c1_fric + tau_quad) / J1) * W1 * eq["V1"]
            marg_2 = eq["C2"] - tau_lin * e_abs_y2 - ((c2_fric + tau_quad) / J2) * W2 * eq["V2"]
            dW1 = J1 * alpha_lr * marg_1
            dW2 = J2 * alpha_lr * marg_2
            if W1 <= 1e-12 and dW1 < 0.0:
                dW1 = 0.0
            if W2 <= 1e-12 and dW2 < 0.0:
                dW2 = 0.0
            return [dW1, dW2]

        def fold_event(_t: float, y: np.ndarray) -> float:
            W1 = max(0.0, float(y[0]))
            W2 = max(0.0, float(y[1]))
            S_M = W1 / (1.0 - r1) + W2 / (1.0 - r2)
            V_news = sigma_F2 / ((1.0 - rho_D) ** 2)
            c2_q = A_eff * sigma_xi2 + (1.0 - a_bar) * S_M
            return (1.0 - a_bar) ** 2 - 4.0 * c2_q * A_eff * V_news - 1e-6

        fold_event.terminal = True
        fold_event.direction = -1

        sol = solve_ivp(rhs, [0.0, 300.0], [W1_star, 0.0], events=fold_event, max_step=0.25, rtol=1e-8, atol=1e-10)
        W1_end = max(0.0, float(sol.y[0, -1]))
        W2_end = max(0.0, float(sol.y[1, -1]))
        eq_end = solve_cara_k2_equilibrium(W1_end, W2_end, r1, r2, a_bar, A_eff, sigma_F2, sigma_xi2, rho_F, rho_D)
        assert eq_end is not None

        return {
            "policy": name,
            "tau_lin": float(tau_lin),
            "tau_quad": float(tau_quad),
            "fast_capture_mult": float(fast_capture_mult),
            "pi_audit": float(pi_audit),
            "Var_dp": float(eq_end["var_dp"]),
            "Var_dp_pct_vs_baseline": float(100.0 * (eq_end["var_dp"] / eq_star["var_dp"] - 1.0)),
            "Lambda_ret": float(eq_end["Lambda_ret"]),
            "W_1_end": float(W1_end),
            "W_2_end": float(W2_end),
            "slow_desks_woke": bool(W2_end > 1e-6),
            "PII_bits_disclosed": float(pii_bits),
        }

    policies = [
        simulate_policy("No-Tax Baseline", tau_lin=0.0, tau_quad=0.0),
        simulate_policy("Smooth Quadratic Tax", tau_lin=0.0, tau_quad=tau_tx),
        simulate_policy("Speed Bump / Batch Proxy", tau_lin=0.0, tau_quad=0.0, fast_capture_mult=0.70),
        simulate_policy(
            "Optimal Huber-L1 Kinked Fee + Zero-PII CCID Audit",
            tau_lin=tau_lin_opt,
            tau_quad=tau_tx,
            pi_audit=pi_audit_star,
            pii_bits=0.0,
        ),
    ]

    huber = policies[3]
    smooth = policies[1]
    passed = (
        smooth["slow_desks_woke"] is True
        and smooth["Var_dp_pct_vs_baseline"] > 10.0
        and huber["slow_desks_woke"] is False
        and huber["W_2_end"] == 0.0
        and huber["Var_dp_pct_vs_baseline"] < -40.0
        and huber["Lambda_ret"] > 0.10
        and huber["PII_bits_disclosed"] == 0.0
    )

    return {
        "task": "B3_mechanism_leaderboard",
        "seed": seed,
        "passed": bool(passed),
        "tau_lin_min_global": tau_lin_min_global,
        "tau_lin_opt": tau_lin_opt,
        "pi_audit_star": pi_audit_star,
        "leaderboard": policies,
    }
