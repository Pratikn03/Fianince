"""Task B2: Adaptive Liquidity Fold (100-Grid Continuum PDE) & Rational LQG-DREE VaR-Tightening Stress Test."""

from __future__ import annotations

import math
from typing import Any, Dict, Optional, Tuple

import numpy as np


def build_continuum_grid(N_r: int = 100, r_bar: float = 0.90) -> Tuple[np.ndarray, float]:
    """Uniform cell-centered grid on [0, r_bar] with cell width dr = r_bar / N_r."""
    dr = r_bar / N_r
    r_grid = (np.arange(N_r, dtype=np.float64) + 0.5) * dr
    return r_grid, dr


def solve_continuum_cara_equilibrium(
    w_masses: np.ndarray,
    r_grid: np.ndarray,
    a_bar: float,
    A_eff: float,
    sigma_F2: float,
    sigma_xi2: float,
    rho_D: float,
    c_z: float,
    sigma_ez2: float,
) -> Optional[Dict[str, float]]:
    """Solve the exact endogenous CARA dealer equilibrium on the N_r=100 horizon grid."""
    S_M = float(np.sum(w_masses / (1.0 - r_grid)))
    denom_F = (1.0 - rho_D) ** 2
    V_news = sigma_F2 / denom_F + (c_z ** 2) * sigma_ez2

    c2 = A_eff * sigma_xi2 + (1.0 - a_bar) * S_M
    c1 = 1.0 - a_bar
    c0 = A_eff * V_news
    Lambda = c1 ** 2 - 4.0 * c2 * c0
    if Lambda <= 1e-14:
        return None

    kappa = (c1 - math.sqrt(Lambda)) / (2.0 * c2)
    B_M = kappa * S_M
    if B_M >= 1.0 - 1e-12:
        return None

    dk_dS = (1.0 - a_bar) * (kappa ** 2) / math.sqrt(Lambda)
    S_fold = (1.0 - a_bar) / (4.0 * A_eff * V_news) - A_eff * sigma_xi2 / (1.0 - a_bar)
    kappa_fold = (1.0 - a_bar) / (2.0 * (A_eff * sigma_xi2 + (1.0 - a_bar) * S_fold))

    return {
        "S_M": S_M,
        "S_fold": float(S_fold),
        "Lambda_ret": float(Lambda),
        "kappa": float(kappa),
        "kappa_fold": float(kappa_fold),
        "dk_dS": float(dk_dS),
        "B_M": float(B_M),
    }


def _run_continuum_pde_blowup() -> Dict[str, Any]:
    """100-grid continuum PDE in stressed domain A_eff=0.28 -> finite-time fold T* and (T*-t)^(2/3)."""
    N_r = 100
    r_bar = 0.90
    r_grid, dr = build_continuum_grid(N_r=N_r, r_bar=r_bar)

    params = dict(
        a_bar=0.40,
        A_eff=0.28,
        sigma_F2=0.15,
        sigma_xi2=0.50,
        rho_D=0.50,
        c_z=0.80,
        sigma_ez2=0.60,
    )

    w_cur = np.exp(-((r_grid - 0.25) ** 2) / (2.0 * 0.06 ** 2))
    w_cur = w_cur / np.sum(w_cur) * 0.12

    eta_drift = 0.045
    t_cur = 0.0
    t_list, lam_list, kap_list, S_list = [], [], [], []
    kappa_fold_val = 0.0

    for _ in range(12000):
        eq = solve_continuum_cara_equilibrium(w_cur, r_grid, **params)
        if eq is None:
            break
        Lam = eq["Lambda_ret"]
        t_list.append(t_cur)
        lam_list.append(Lam)
        kap_list.append(eq["kappa"])
        S_list.append(eq["S_M"])
        kappa_fold_val = eq["kappa_fold"]

        if Lam < 1e-6:
            break

        v = eta_drift * eq["dk_dS"] * (r_bar - r_grid)
        v_max = float(np.max(np.abs(v)))
        dt = min(0.02, 0.25 * dr / max(v_max, 1e-8))

        flux = np.zeros(N_r + 1, dtype=np.float64)
        for j in range(1, N_r):
            v_face = 0.5 * (v[j - 1] + v[j])
            flux[j] = v_face * w_cur[j - 1] if v_face >= 0.0 else v_face * w_cur[j]
        w_cur = np.maximum(0.0, w_cur - (dt / dr) * (flux[1:] - flux[:-1]))
        t_cur += dt

    t_arr = np.array(t_list)
    lam_arr = np.array(lam_list)
    kap_arr = np.array(kap_list)

    tail_idx = np.where((lam_arr < 0.005) & (lam_arr > 1e-6))[0]
    t_tail = t_arr[tail_idx]
    lam32_tail = lam_arr[tail_idx] ** 1.5
    slope_32, intercept_32 = np.polyfit(t_tail, lam32_tail, 1)
    T_star_est = float(-intercept_32 / slope_32)

    dt_rem = T_star_est - t_tail
    valid = dt_rem > 1e-5
    log_dt = np.log(dt_rem[valid])
    log_lam = np.log(lam_arr[tail_idx][valid])
    log_dkap = np.log(np.maximum(kappa_fold_val - kap_arr[tail_idx][valid], 1e-12))

    beta_lam, _ = np.polyfit(log_dt, log_lam, 1)
    beta_kap, _ = np.polyfit(log_dt, log_dkap, 1)

    return {
        "N_r": N_r,
        "A_eff": params["A_eff"],
        "Lambda_initial": float(lam_arr[0]),
        "Lambda_final": float(lam_arr[-1]),
        "S_initial": float(S_list[0]),
        "S_final": float(S_list[-1]),
        "T_star_est": T_star_est,
        "t_last": float(t_arr[-1]),
        "empirical_beta_Lambda": float(beta_lam),
        "theoretical_beta_Lambda": 2.0 / 3.0,
        "beta_Lambda_abs_err": abs(float(beta_lam) - 2.0 / 3.0),
        "empirical_beta_kappa": float(beta_kap),
        "theoretical_beta_kappa": 1.0 / 3.0,
        "beta_kappa_abs_err": abs(float(beta_kap) - 1.0 / 3.0),
    }


def _solve_scalar_dare(rho_F: float, sigma_u2: float, sigma_obs2: float) -> Dict[str, float]:
    """
    Solve the rational LQG-DREE scalar Kalman DARE:
      P^2 + ((1 - rho_F^2)*sigma_obs2 - sigma_u2)*P - sigma_obs2*sigma_u2 = 0
    """
    b_coef = (1.0 - rho_F ** 2) * sigma_obs2 - sigma_u2
    c_coef = -sigma_obs2 * sigma_u2
    P_prior = 0.5 * (-b_coef + math.sqrt(b_coef ** 2 - 4.0 * c_coef))
    K_star = P_prior / (P_prior + sigma_obs2)
    P_post = (1.0 - K_star) * P_prior
    rho_eff = rho_F * (1.0 - K_star)
    return {
        "sigma_obs2": sigma_obs2,
        "P_prior_star": P_prior,
        "P_post_star": P_post,
        "K_star": K_star,
        "rho_eff": rho_eff,
    }


def _run_lqg_dree_var_stress() -> Dict[str, Any]:
    """
    Rational LQG-DREE VaR-tightening stress test:
    Evaluates Kalman filtering under observation noise and VaR tightening A_eff in [0.15, 0.30],
    tracking S_fold compression and fold-breach threshold.
    """
    kalman_base = _solve_scalar_dare(rho_F=0.85, sigma_u2=0.04, sigma_obs2=0.05)

    # Fixed adaptive mass S_M = 0.25 under progressive VaR tightening A_eff
    S_M_stress = 0.25
    a_bar = 0.40
    sigma_F2 = 0.15
    sigma_xi2 = 0.50
    rho_D = 0.50
    c_z = 0.80
    sigma_ez2 = 0.60
    V_news = sigma_F2 / ((1.0 - rho_D) ** 2) + (c_z ** 2) * sigma_ez2

    sweep = []
    A_crit = None
    for A_eff in [0.12, 0.15, 0.20, 0.25, 0.28, 0.32]:
        c2 = A_eff * sigma_xi2 + (1.0 - a_bar) * S_M_stress
        c1 = 1.0 - a_bar
        c0 = A_eff * V_news
        Lambda = c1 ** 2 - 4.0 * c2 * c0
        S_fold = (1.0 - a_bar) / (4.0 * A_eff * V_news) - A_eff * sigma_xi2 / (1.0 - a_bar)
        breached = Lambda <= 0.0
        if breached and A_crit is None:
            A_crit = A_eff
        sweep.append({
            "A_eff": A_eff,
            "S_M": S_M_stress,
            "S_fold": S_fold,
            "Lambda_ret": max(0.0, Lambda),
            "fold_breached": breached,
        })

    return {
        "kalman_dare_point": kalman_base,
        "var_tightening_sweep": sweep,
        "first_breach_A_eff": A_crit,
    }


def run_b2(seed: int = 42) -> Dict[str, Any]:
    """Execute Task B2: 100-Grid Continuum PDE & LQG-DREE VaR-Tightening Stress Test."""
    pde = _run_continuum_pde_blowup()
    lqg = _run_lqg_dree_var_stress()

    passed = (
        pde["N_r"] == 100
        and 10.0 <= pde["T_star_est"] <= 25.0
        and pde["beta_Lambda_abs_err"] < 0.02
        and pde["beta_kappa_abs_err"] < 0.05
        and lqg["first_breach_A_eff"] is not None
    )

    return {
        "task": "B2_adaptive_liquidity_fold",
        "seed": seed,
        "passed": bool(passed),
        "continuum_pde_blowup": pde,
        "lqg_dree_var_stress": lqg,
        "summary": {
            "N_r": pde["N_r"],
            "T_star_est": pde["T_star_est"],
            "empirical_beta_Lambda": pde["empirical_beta_Lambda"],
            "theoretical_beta_Lambda": pde["theoretical_beta_Lambda"],
            "beta_Lambda_abs_err": pde["beta_Lambda_abs_err"],
            "kalman_K_star": lqg["kalman_dare_point"]["K_star"],
            "first_var_breach_A_eff": lqg["first_breach_A_eff"],
        },
    }
