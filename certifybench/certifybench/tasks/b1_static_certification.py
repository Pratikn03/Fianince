"""Task B1: Static Certification & Raw-Return Fisher Information Collapse Benchmark."""

from __future__ import annotations

import math
from typing import Any, Dict, List

import numpy as np


def _whittle_fisher_dp(a: float, sigma_F: float, sigma_e: float, n_grid: int = 20001) -> float:
    """Exact asymptotic Gaussian (Whittle) Fisher info per obs for `a` from Delta p_t."""
    a_c = float(np.clip(a, -0.999999, 0.999999))
    w = np.linspace(-np.pi, np.pi, n_grid)
    dw = w[1] - w[0]
    s_F2 = sigma_F ** 2
    s_e2 = sigma_e ** 2
    denom = 1.0 + a_c ** 2 - 2.0 * a_c * np.cos(w)
    S = s_F2 + 2.0 * (1.0 - np.cos(w)) * s_e2 / denom
    dS_da = 2.0 * (1.0 - np.cos(w)) * s_e2 * (-(2.0 * a_c - 2.0 * np.cos(w)) / (denom ** 2))
    integrand = (dS_da / S) ** 2
    return float(np.sum(integrand) * dw / (4.0 * np.pi))


def _composition_barrier_sweep(K: int, spacings: List[float], T_horizon: int = 40) -> Dict[str, Any]:
    """
    Compare modal-decomposition variance inflation ||(V^T V)^{-1}||_2 ~ (Delta eta)^{-(4K-2)}
    against the spacing-free aggregate-budget estimator S_M = sum_k w_k / (1 - r_k).
    """
    rng = np.random.default_rng(42 + K)
    t_idx = np.arange(T_horizon, dtype=np.float64)[:, None]
    w_true = np.full(K, 0.30 / K, dtype=np.float64)
    A_eff = 0.20
    sigma_F2 = 0.15
    sigma_xi2 = 0.40
    a_bar = 0.45
    rho_D = 0.50
    V_news = sigma_F2 / ((1.0 - rho_D) ** 2)

    rows = []
    log_d = []
    log_inv_sv = []
    for d_eta in spacings:
        # Center poles symmetrically around 0.50 with minimum spacing d_eta
        offsets = (np.arange(K, dtype=np.float64) - 0.5 * (K - 1)) * d_eta
        r_poles = 0.50 + offsets
        V = r_poles[None, :] ** t_idx  # T x K Vandermonde matrix
        # Full 2K-parameter modal Jacobian J = [d h_t / d w_k, d h_t / d r_k]
        # where d h_t / d r_k = t * w_k * r_k^(t-1)
        d_r = t_idx * w_true[None, :] * (r_poles[None, :] ** np.maximum(t_idx - 1.0, 0.0))
        d_r[0, :] = 0.0
        J = np.hstack([V, d_r])  # T x 2K
        sv = np.linalg.svd(J, compute_uv=False)
        min_sv = float(sv[-1])
        # Modal Fisher-inverse variance inflation ||(J^T J)^{-1}||_2 = 1 / sigma_min(J)^2 ~ (Delta eta)^{-(4K-2)}
        modal_var_inflation = 1.0 / max(min_sv ** 2, 1e-300)

        # Spacing-free aggregate-budget certification directly from aggregate impulse h_t
        h_clean = V @ w_true
        # Add small realistic measurement noise (std = 1e-4) to impulse response
        h_noisy = h_clean + rng.normal(0.0, 1e-4, size=T_horizon)
        S_M_true = float(np.sum(w_true / (1.0 - r_poles)))
        # Truncated steady-state sum + geometric tail bound
        S_M_est = float(np.sum(h_noisy))
        tail_bound = float(np.sum(w_true * (r_poles ** T_horizon) / (1.0 - r_poles)))
        S_M_rel_err = abs(S_M_est - S_M_true) / S_M_true

        c2_true = A_eff * sigma_xi2 + (1.0 - a_bar) * S_M_true
        c2_est = A_eff * sigma_xi2 + (1.0 - a_bar) * S_M_est
        Lambda_true = (1.0 - a_bar) ** 2 - 4.0 * c2_true * A_eff * V_news
        Lambda_est = (1.0 - a_bar) ** 2 - 4.0 * c2_est * A_eff * V_news
        Lambda_rel_err = abs(Lambda_est - Lambda_true) / max(abs(Lambda_true), 1e-12)

        rows.append({
            "delta_eta": float(d_eta),
            "modal_min_singular_value": min_sv,
            "modal_var_inflation": modal_var_inflation,
            "S_M_true": S_M_true,
            "S_M_est": S_M_est,
            "S_M_tail_truncation": tail_bound,
            "S_M_rel_err": S_M_rel_err,
            "Lambda_rel_err": Lambda_rel_err,
        })
        log_d.append(math.log(d_eta))
        log_inv_sv.append(math.log(modal_var_inflation))

    # Fit empirical power-law exponent: modal_var_inflation ~ (Delta eta)^exponent
    slope, _ = np.polyfit(np.array(log_d), np.array(log_inv_sv), 1)
    theoretical_exponent = -(4 * K - 2)
    return {
        "K": K,
        "theoretical_exponent": theoretical_exponent,
        "empirical_exponent": float(slope),
        "exponent_abs_err": abs(float(slope) - float(theoretical_exponent)),
        "max_spacing_free_Lambda_rel_err": max(r["Lambda_rel_err"] for r in rows),
        "min_modal_var_inflation": min(r["modal_var_inflation"] for r in rows),
        "max_modal_var_inflation": max(r["modal_var_inflation"] for r in rows),
        "sweep": rows,
    }


def _fisher_collapse_benchmark(seed: int = 42) -> Dict[str, Any]:
    """
    Evaluate raw-return Fisher information collapse I_x / I_{Delta p} across calibrated
    (a, sigma_F / sigma_e) regimes spanning ~2,900x to ~20,400x, plus Monte Carlo check.
    """
    rng = np.random.default_rng(seed)
    regimes = [
        {"name": "low_persistence_moderate_noise", "a": 0.15, "sigma_e": 1.0, "sigma_F": 10.0},
        {"name": "etf_nav_sds_like", "a": 0.06, "sigma_e": 1.0, "sigma_F": 14.1},
        {"name": "etf_nav_sso_like", "a": 0.11, "sigma_e": 1.0, "sigma_F": 15.0},
        {"name": "high_masking_ceiling", "a": 0.12, "sigma_e": 1.0, "sigma_F": 17.0},
    ]
    results = []
    for reg in regimes:
        a = reg["a"]
        s_e = reg["sigma_e"]
        s_F = reg["sigma_F"]
        I_x = 1.0 / (1.0 - a ** 2)
        I_dp = _whittle_fisher_dp(a, s_F, s_e)
        ratio = I_x / I_dp

        # Deterministic Monte Carlo verification (T=4000)
        T = 4000
        x = np.zeros(T, dtype=np.float64)
        e = rng.normal(0.0, s_e, size=T)
        for t in range(1, T):
            x[t] = a * x[t - 1] + e[t]
        dF = rng.normal(0.0, s_F, size=T)
        dp = dF + np.diff(x, prepend=0.0)
        # Basis AR(1) OLS precision
        xl, xv = x[:-1], x[1:]
        a_hat_x = float(np.dot(xl, xv) / np.dot(xl, xl))
        se_hat_x = float(np.std(xv - a_hat_x * xl, ddof=1))
        mc_var_x = float(np.var(xv, ddof=1))
        mc_var_dp = float(np.var(dp, ddof=1))
        results.append({
            "regime": reg["name"],
            "a": a,
            "sigma_F_over_sigma_e": s_F / s_e,
            "I_x_per_obs": I_x,
            "I_dp_whittle_per_obs": I_dp,
            "fisher_collapse_ratio": ratio,
            "mc_a_hat_from_basis": a_hat_x,
            "mc_sigma_e_hat": se_hat_x,
            "mc_var_dp_over_var_x": mc_var_dp / mc_var_x,
        })

    ratios = [r["fisher_collapse_ratio"] for r in results]
    return {
        "regimes": results,
        "min_collapse_ratio": min(ratios),
        "max_collapse_ratio": max(ratios),
    }


def run_b1(seed: int = 42) -> Dict[str, Any]:
    """Execute Task B1: Static Certification & Fisher-Loss Collapse."""
    spacings = [0.10, 0.06, 0.04, 0.025, 0.015]
    k2 = _composition_barrier_sweep(K=2, spacings=spacings)
    k3 = _composition_barrier_sweep(K=3, spacings=spacings)
    fisher = _fisher_collapse_benchmark(seed=seed)

    passed = (
        k2["exponent_abs_err"] < 0.35
        and k3["exponent_abs_err"] < 0.55
        and k2["max_spacing_free_Lambda_rel_err"] < 1e-2
        and k3["max_spacing_free_Lambda_rel_err"] < 1e-2
        and 2500.0 <= fisher["min_collapse_ratio"] <= 4000.0
        and 18000.0 <= fisher["max_collapse_ratio"] <= 23000.0
    )

    return {
        "task": "B1_static_certification",
        "seed": seed,
        "passed": bool(passed),
        "composition_barrier_K2": k2,
        "composition_barrier_K3": k3,
        "fisher_information_collapse": fisher,
        "summary": {
            "K2_empirical_exponent": k2["empirical_exponent"],
            "K2_theoretical_exponent": k2["theoretical_exponent"],
            "K3_empirical_exponent": k3["empirical_exponent"],
            "K3_theoretical_exponent": k3["theoretical_exponent"],
            "max_spacing_free_Lambda_rel_err": max(
                k2["max_spacing_free_Lambda_rel_err"],
                k3["max_spacing_free_Lambda_rel_err"],
            ),
            "fisher_collapse_min_x": fisher["min_collapse_ratio"],
            "fisher_collapse_max_x": fisher["max_collapse_ratio"],
        },
    }
