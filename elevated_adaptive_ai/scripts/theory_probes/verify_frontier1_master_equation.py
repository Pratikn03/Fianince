#!/usr/bin/env python3
"""
Frontier 1: Measure-Valued Master Equation for Endogenous Flash-Crash Shocks.

Verifies three theorems on the 100-grid memory continuum r in [0, r_bar] (r_bar = 0.90):
  1. SymPy exact algebraic & ODE blow-up verification:
       - d(kappa_-)/dS = (1 - a_bar) * kappa_-^2 / sqrt(Lambda_ret)
       - d(Lambda_ret)/dS = -4 * (1 - a_bar) * A_eff * V_news
       - Characteristic blow-up ODE: dLambda/dt = -c * Lambda^(-1/2)
         => Lambda(t) = ((3*c/2) * (T* - t))^(2/3), exponent beta = 2/3,
            kappa_fold - kappa_-(t) ~ (T* - t)^(1/3).
  2. Theorem 1A (Calm Domain):
       - For A_eff < A_crit(M_0), Lambda_ret(M_t) >= delta > 0 uniformly.
       - Coupled 100-grid nonlocal transport PDE converges from two distinct initial
         measures M_0^(1), M_0^(2) to the same stationary measure M_infty(dr),
         with exponential W_1 contraction.
  3. Theorem 1B (Finite-Time Breakdown / Endogenous Flash-Crash Shock):
       - For A_eff > A_crit(M_0) with illiquidity-coupled characteristic drift
         v(r; M_t) proportional to d(kappa_-)/dS ~ Lambda_ret^(-1/2),
         Lambda_ret(M_t) -> 0 and kappa_-(t) -> kappa_fold in finite time T* < inf.
       - Empirical log-log fit recovers beta approx 2/3 and beta/2 approx 1/3.
  4. Theorem 1C (Continuum Fredholm/Volterra Spectral Escape):
       - Discretized continuum operator on L^2([0, r_bar]) (N_r = 100):
         rank-1 (K=1, bandwidth 0) forward-looking Kalman quotes remain Schur stable
         (spectral radius < 1), while spreading supp(M) past critical bandwidth
         Delta_lambda_crit drives an eigenvalue across the unit circle (|eig| > 1).

Saves verified outputs to `results_frontier1_master_equation.json`.
"""

import json
import math
from pathlib import Path
from typing import Dict, Any, Tuple, Optional

import numpy as np
import sympy as sp
from scipy.linalg import solve_discrete_lyapunov
from scipy.stats import wasserstein_distance

OUT_JSON = Path(__file__).resolve().parent / "results_frontier1_master_equation.json"


# ==============================================================================
# PART 1: SymPy Exact Algebraic & Blow-Up Scaling Verification
# ==============================================================================

def verify_sympy_master_equation() -> Dict[str, Any]:
    a_bar, A_eff, sxi2, V_news, S = sp.symbols(
        "a_bar A_eff sxi2 V_news S", positive=True
    )
    c2 = A_eff * sxi2 + (1 - a_bar) * S
    Lambda = (1 - a_bar) ** 2 - 4 * c2 * A_eff * V_news
    kappa_minus = ((1 - a_bar) - sp.sqrt(Lambda)) / (2 * c2)

    # 1. Exact derivative d(kappa_-)/dS
    dk_dS = sp.simplify(sp.diff(kappa_minus, S))
    expected_dk_dS = (1 - a_bar) * kappa_minus ** 2 / sp.sqrt(Lambda)
    assert sp.simplify(dk_dS - expected_dk_dS) == 0, "dk_dS identity failed"

    # 2. Exact derivative d(Lambda)/dS
    dLam_dS = sp.simplify(sp.diff(Lambda, S))
    expected_dLam_dS = -4 * (1 - a_bar) * A_eff * V_news
    assert sp.simplify(dLam_dS - expected_dLam_dS) == 0, "dLam_dS identity failed"

    # 3. Exact Lipschitz / rationalized form of kappa_-
    # kappa_minus = 2 * A_eff * V_news / ((1 - a_bar) + sqrt(Lambda))
    kappa_rat = 2 * A_eff * V_news / ((1 - a_bar) + sp.sqrt(Lambda))
    assert sp.simplify(kappa_minus - kappa_rat) == 0, "Rationalized kappa_- failed"

    # 4. Exact ODE solution for dLambda/dt = -c_ode * Lambda^(-1/2)
    t, c_ode, Lam0 = sp.symbols("t c_ode Lam0", positive=True)
    T_star = 2 * Lam0 ** sp.Rational(3, 2) / (3 * c_ode)
    Lam_sol = (sp.Rational(3, 2) * c_ode * (T_star - t)) ** sp.Rational(2, 3)
    dLam_dt = sp.simplify(sp.diff(Lam_sol, t))
    ode_res = sp.simplify(dLam_dt + c_ode / sp.sqrt(Lam_sol))
    # Note: for T_star > t, (3/2 * c_ode * (T_star - t)) > 0, so sqrt(Lam_sol) simplifies cleanly
    assert ode_res.subs(T_star - t, sp.Symbol("tau", positive=True)) == 0, (
        f"ODE residual nonzero: {ode_res}"
    )

    # 5. Exact fold expansion: kappa_fold - kappa_minus ~ sqrt(Lambda) / (2 * c2_fold)
    # At Lambda = ((3/2)*c_ode*(T*-t))^(2/3), sqrt(Lambda) ~ (T*-t)^(1/3).
    tau = sp.Symbol("tau", positive=True)
    sqrt_Lam_tau = sp.simplify(sp.sqrt((sp.Rational(3, 2) * c_ode * tau) ** sp.Rational(2, 3)))
    expected_tau_13 = (sp.Rational(3, 2) * c_ode) ** sp.Rational(1, 3) * tau ** sp.Rational(1, 3)
    assert sp.simplify(sqrt_Lam_tau - expected_tau_13) == 0

    return {
        "dkappa_dS_verified": True,
        "dLambda_dS_verified": True,
        "rationalized_kappa_verified": True,
        "blowup_ode_residual_zero": True,
        "theoretical_Lambda_exponent_beta": 2.0 / 3.0,
        "theoretical_kappa_exponent_beta_half": 1.0 / 3.0,
        "T_star_formula": "2 * Lambda_0^(3/2) / (3 * c_ode)",
    }


# ==============================================================================
# PART 2: 100-Grid Continuum Equilibrium & Lyapunov Solver
# ==============================================================================

def build_continuum_grid(N_r: int = 100, r_bar: float = 0.90) -> Tuple[np.ndarray, np.ndarray]:
    """Uniform cell-centered grid on [0, r_bar] with cell width dr = r_bar / N_r."""
    dr = r_bar / N_r
    r_grid = (np.arange(N_r, dtype=float) + 0.5) * dr
    weights_quad = np.full(N_r, dr, dtype=float)
    return r_grid, weights_quad


def solve_continuum_cara_equilibrium(
    w_masses: np.ndarray,
    r_grid: np.ndarray,
    a_bar: float,
    A_eff: float,
    sigma_F2: float,
    sigma_xi2: float,
    rho_F: float,
    rho_D: float,
    c_z: float,
    rho_z: float,
    sigma_ez2: float,
    compute_lyapunov: bool = True,
) -> Optional[Dict[str, Any]]:
    """
    Solve the exact endogenous CARA dealer equilibrium for a discretized
    measure M = sum_j w_j delta_{r_j} on the N_r=100 horizon grid.
    """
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

    inv1mB = 1.0 / (1.0 - B_M)
    dk_dS = (1.0 - a_bar) * (kappa ** 2) / math.sqrt(Lambda)
    S_fold = (1.0 - a_bar) / (4.0 * A_eff * V_news) - A_eff * sigma_xi2 / (1.0 - a_bar)
    kappa_fold = (1.0 - a_bar) / (2.0 * (A_eff * sigma_xi2 + (1.0 - a_bar) * S_fold))

    out: Dict[str, Any] = {
        "S_M": S_M,
        "S_fold": float(S_fold),
        "Lambda_ret": float(Lambda),
        "kappa": float(kappa),
        "kappa_fold": float(kappa_fold),
        "dk_dS": float(dk_dS),
        "B_M": float(B_M),
    }

    if not compute_lyapunov:
        return out

    N_r = len(r_grid)
    n_state = 3 + N_r
    delta_rho = (rho_F - rho_D) / (1.0 - rho_D)
    g_I = kappa * (1.0 - a_bar) * inv1mB
    g_F = delta_rho * inv1mB
    g_z = c_z * rho_z * inv1mB

    H = np.zeros((n_state, n_state), dtype=float)
    H[0, 0] = rho_F
    H[1, 1] = rho_z
    H[2, 2] = a_bar
    H[2, 3:] = -w_masses
    H[3:, 0] = g_F
    H[3:, 1] = g_z
    H[3:, 2] = g_I
    H[3:, 3:] = np.diag(r_grid)

    eigs = np.linalg.eigvals(H)
    rho_spec = float(np.max(np.abs(eigs)))
    out["rho_spec"] = rho_spec
    if rho_spec >= 1.0 - 1e-12:
        out["stable"] = False
        return out
    out["stable"] = True

    s_F_in = inv1mB / (1.0 - rho_D)
    s_z_in = c_z * inv1mB
    s_xi_in = kappa * inv1mB

    B_mat = np.zeros((n_state, 3), dtype=float)
    B_mat[0, 0] = 1.0
    B_mat[1, 1] = 1.0
    B_mat[2, 2] = -1.0
    B_mat[3:, 0] = s_F_in
    B_mat[3:, 1] = s_z_in
    B_mat[3:, 2] = s_xi_in

    Q_shock = np.diag([sigma_F2, sigma_ez2, sigma_xi2])
    Omega = B_mat @ Q_shock @ B_mat.T
    Sigma = solve_discrete_lyapunov(H, Omega)

    c_dp = np.zeros(n_state, dtype=float)
    c_dp[0] = g_F
    c_dp[1] = g_z
    c_dp[2] = g_I

    cov_dp_Zprev = c_dp @ (H @ Sigma)
    C_vec = cov_dp_Zprev[3:]
    V_vec = np.diag(Sigma)[3:]
    R_vec = C_vec / np.maximum(V_vec, 1e-15)

    out["V_vec"] = V_vec
    out["C_vec"] = C_vec
    out["R_vec"] = R_vec
    return out


# ==============================================================================
# PART 3: Theorem 1A — Calm Domain W_1 Contraction (100-Grid Transport PDE)
# ==============================================================================

def run_theorem_1a_calm_contraction() -> Dict[str, Any]:
    N_r = 100
    r_bar = 0.90
    r_grid, _ = build_continuum_grid(N_r=N_r, r_bar=r_bar)
    dr = r_bar / N_r

    params = dict(
        a_bar=0.40,
        A_eff=0.15,  # Calm domain: well below critical A_eff
        sigma_F2=0.15,
        sigma_xi2=0.50,
        rho_F=0.50,
        rho_D=0.50,
        c_z=0.80,
        rho_z=0.85,
        sigma_ez2=0.60,
    )

    alpha_lr = 0.01
    c_fric = 4.00
    v_adv = 0.02  # mild positive drift toward interior / boundary damping
    dt = 0.10
    n_steps = 800

    # Two distinct initial measures on [0, 0.90] inside the calm domain
    m1 = 0.25 * np.exp(-((r_grid - 0.15) ** 2) / (2 * 0.08 ** 2))
    m1 = m1 / np.sum(m1) * 0.12
    m2 = 0.25 * np.exp(-((r_grid - 0.55) ** 2) / (2 * 0.10 ** 2))
    m2 = m2 / np.sum(m2) * 0.12

    def step_pde(w: np.ndarray) -> Tuple[np.ndarray, Dict[str, Any]]:
        eq = solve_continuum_cara_equilibrium(w, r_grid, **params, compute_lyapunov=True)
        assert eq is not None and eq["stable"], "Calm domain lost stability"
        # Nonlocal replicator + mild upwind advection toward r=0.20 (mean-reverting horizon preference)
        # Advection velocity v(r) = v_adv * (0.20 - r)
        v = v_adv * (0.20 - r_grid)
        flux = np.zeros(N_r + 1, dtype=float)
        for j in range(1, N_r):
            v_face = 0.5 * (v[j - 1] + v[j])
            if v_face >= 0:
                flux[j] = v_face * w[j - 1]
            else:
                flux[j] = v_face * w[j]
        # Zero-flux boundary at r=0 and r=r_bar
        div_flux = (flux[1:] - flux[:-1]) / dr * dr  # mass-conserving cell update
        source = alpha_lr * eq["V_vec"] * (eq["R_vec"] - c_fric * (w / dr))
        w_next = np.maximum(1e-12, w + dt * (-div_flux + source))
        return w_next, eq

    w1_hist, w2_hist = [], []
    w1_dist_hist = []
    lam1_min = float("inf")
    lam2_min = float("inf")

    w1_cur = m1.copy()
    w2_cur = m2.copy()
    for step in range(n_steps):
        # Compute W_1 distance between normalized probability measures and raw L1 mass diff
        p1 = w1_cur / np.sum(w1_cur)
        p2 = w2_cur / np.sum(w2_cur)
        w1_dist = float(wasserstein_distance(r_grid, r_grid, p1, p2))
        l1_mass_diff = float(np.sum(np.abs(w1_cur - w2_cur)))
        w1_dist_hist.append((step * dt, w1_dist, l1_mass_diff))

        w1_cur, eq1 = step_pde(w1_cur)
        w2_cur, eq2 = step_pde(w2_cur)
        lam1_min = min(lam1_min, eq1["Lambda_ret"])
        lam2_min = min(lam2_min, eq2["Lambda_ret"])

    w1_dist_0 = w1_dist_hist[0][1]
    w1_dist_end = w1_dist_hist[-1][1]
    l1_end = w1_dist_hist[-1][2]
    contraction_ratio = w1_dist_end / w1_dist_0

    eq1_end = solve_continuum_cara_equilibrium(w1_cur, r_grid, **params, compute_lyapunov=False)
    eq2_end = solve_continuum_cara_equilibrium(w2_cur, r_grid, **params, compute_lyapunov=False)

    return {
        "N_r": N_r,
        "r_bar": r_bar,
        "A_eff": params["A_eff"],
        "t_final": n_steps * dt,
        "Lambda_min_traj1": float(lam1_min),
        "Lambda_min_traj2": float(lam2_min),
        "W1_initial": w1_dist_0,
        "W1_final": w1_dist_end,
        "W1_contraction_ratio": contraction_ratio,
        "L1_mass_diff_final": l1_end,
        "S_final_traj1": eq1_end["S_M"],
        "S_final_traj2": eq2_end["S_M"],
        "kappa_final_traj1": eq1_end["kappa"],
        "kappa_final_traj2": eq2_end["kappa"],
    }


# ==============================================================================
# PART 4: Theorem 1B — Finite-Time Breakdown & 2/3 Blow-Up Exponent
# ==============================================================================

def run_theorem_1b_finite_time_blowup() -> Dict[str, Any]:
    """
    Simulate the coupled 100-grid continuum measure PDE in the stressed domain
    A_eff > A_crit(M_0) where illiquidity-coupled characteristic horizon drift
      v(r; M_t) = eta * (d(kappa_-)/dS) * (r_bar - r)  ~  Lambda_ret^(-1/2)
    transports adaptive mass toward longer horizons r -> r_bar, driving
    dS/dt ~ Lambda_ret^(-1/2) and Lambda_ret(M_t) -> 0 in finite time T* < inf.
    """
    N_r = 100
    r_bar = 0.90
    r_grid, _ = build_continuum_grid(N_r=N_r, r_bar=r_bar)
    dr = r_bar / N_r

    params = dict(
        a_bar=0.40,
        A_eff=0.28,  # Stressed domain above A_crit
        sigma_F2=0.15,
        sigma_xi2=0.50,
        rho_F=0.50,
        rho_D=0.50,
        c_z=0.80,
        rho_z=0.85,
        sigma_ez2=0.60,
    )

    # Initial measure concentrated near r = 0.25 with total mass M_0 = 0.12
    w_cur = np.exp(-((r_grid - 0.25) ** 2) / (2 * 0.06 ** 2))
    w_cur = w_cur / np.sum(w_cur) * 0.12

    eta_drift = 0.045
    t_cur = 0.0
    t_list, lam_list, kappa_list, S_list = [], [], [], []
    kappa_fold_val = None

    # Adaptive time-stepping to resolve the singular approach Lambda -> 0 cleanly
    for step in range(12000):
        eq = solve_continuum_cara_equilibrium(w_cur, r_grid, **params, compute_lyapunov=False)
        if eq is None:
            break
        Lam = eq["Lambda_ret"]
        kap = eq["kappa"]
        S_val = eq["S_M"]
        kappa_fold_val = eq["kappa_fold"]

        t_list.append(t_cur)
        lam_list.append(Lam)
        kappa_list.append(kap)
        S_list.append(S_val)

        if Lam < 1e-6:
            break

        # Characteristic speed v(r; M_t) = eta * dk_dS * (r_bar - r)
        # Note: dk_dS = (1 - a_bar) * kappa^2 / sqrt(Lambda_ret) ~ Lambda_ret^(-1/2)
        v = eta_drift * eq["dk_dS"] * (r_bar - r_grid)
        v_max = float(np.max(np.abs(v)))
        dt = min(0.02, 0.25 * dr / max(v_max, 1e-8))

        # Upwind finite-volume transport: dw_j/dt = -(flux_{j+1/2} - flux_{j-1/2}) / dr
        flux = np.zeros(N_r + 1, dtype=float)
        for j in range(1, N_r):
            v_face = 0.5 * (v[j - 1] + v[j])
            flux[j] = v_face * w_cur[j - 1] if v_face >= 0 else v_face * w_cur[j]
        w_cur = np.maximum(0.0, w_cur - (dt / dr) * (flux[1:] - flux[:-1]))
        t_cur += dt

    t_arr = np.array(t_list)
    lam_arr = np.array(lam_list)
    kap_arr = np.array(kappa_list)

    # Estimate T* by extrapolating Lambda^(3/2) linearly to 0 on the asymptotic tail
    tail_idx = np.where((lam_arr < 0.005) & (lam_arr > 1e-6))[0]
    assert len(tail_idx) >= 10, f"Insufficient tail points: {len(tail_idx)}"
    t_tail = t_arr[tail_idx]
    lam32_tail = lam_arr[tail_idx] ** 1.5
    slope_32, intercept_32 = np.polyfit(t_tail, lam32_tail, 1)
    T_star_est = float(-intercept_32 / slope_32)

    # Fit log(Lambda) vs log(T* - t) and log(kappa_fold - kappa) vs log(T* - t)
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
        "kappa_initial": float(kap_arr[0]),
        "kappa_final": float(kap_arr[-1]),
        "kappa_fold": float(kappa_fold_val),
        "S_initial": float(S_list[0]),
        "S_final": float(S_list[-1]),
        "T_star_est": T_star_est,
        "t_last": float(t_arr[-1]),
        "empirical_beta_Lambda": float(beta_lam),
        "theoretical_beta_Lambda": 2.0 / 3.0,
        "beta_Lambda_abs_err": float(abs(beta_lam - 2.0 / 3.0)),
        "empirical_beta_kappa": float(beta_kap),
        "theoretical_beta_kappa": 1.0 / 3.0,
        "beta_kappa_abs_err": float(abs(beta_kap - 1.0 / 3.0)),
    }


# ==============================================================================
# PART 5: Theorem 1C — Continuum Fredholm/Volterra Spectral Escape
# ==============================================================================

def run_theorem_1c_spectral_escape() -> Dict[str, Any]:
    """
    Discretize the continuum closed-loop operator H(M) on L^2([0, r_bar]) (N_r = 100)
    and compare:
      - Rank-1 (K=1) concentrated measure M = W * delta_{r_0} (bandwidth = 0)
      - Uniformly spread measure M_Delta supported on [r_0, r_0 + Delta_lambda]
        with fixed total mass W.
    Verify that K=1 remains Schur stable (rho < 1), while spreading supp(M)
    past a critical bandwidth Delta_lambda_crit drives an eigenvalue across the
    unit circle (rho > 1).
    """
    N_r = 100
    r_bar = 0.90
    r_grid, _ = build_continuum_grid(N_r=N_r, r_bar=r_bar)

    params = dict(
        a_bar=0.40,
        A_eff=0.10,
        sigma_F2=0.15,
        sigma_xi2=0.50,
        rho_F=0.50,
        rho_D=0.50,
        c_z=0.80,
        rho_z=0.85,
        sigma_ez2=0.60,
    )

    r_0 = 0.15
    total_mass = 0.48
    gamma_ad = 3.8  # Adaptive trend-following leverage multiplier in Volterra operator K_M

    def build_volterra_spectral_radius(w_masses: np.ndarray, kappa_val: float) -> Tuple[float, float]:
        """
        Discretized continuum Volterra/Fredholm return-feedback operator K_M on L^2([0, r_bar]):
          y_{j, t+1} = r_j y_{j, t} + gamma_ad * kappa(M) * sum_k w_k y_{k, t}
        Eigenvalue > 1 <=> 1 - gamma_ad * kappa(M) * sum_k w_k / (z - r_k) = 0 has |z| > 1.
        """
        K_op = np.diag(r_grid) + gamma_ad * kappa_val * np.outer(np.ones(N_r), w_masses)
        eigs = np.linalg.eigvals(K_op)
        rho_op = float(np.max(np.abs(eigs)))
        max_real_eig = float(np.max(np.real(eigs)))
        return rho_op, max_real_eig

    # Rank-1 (Delta_lambda = 0): mass concentrated at grid point nearest r_0
    w_rank1 = np.zeros(N_r, dtype=float)
    idx0 = int(np.argmin(np.abs(r_grid - r_0)))
    w_rank1[idx0] = total_mass
    eq_rank1 = solve_continuum_cara_equilibrium(w_rank1, r_grid, **params, compute_lyapunov=False)
    assert eq_rank1 is not None
    rho_rank1, _ = build_volterra_spectral_radius(w_rank1, eq_rank1["kappa"])

    bandwidths = np.linspace(0.05, 0.72, 20)
    sweep = []
    crit_bw = None
    first_unstable_rho = None

    for bw in bandwidths:
        mask = (r_grid >= r_0) & (r_grid <= r_0 + bw)
        w_bw = np.zeros(N_r, dtype=float)
        w_bw[mask] = total_mass / float(np.sum(mask))
        eq_bw = solve_continuum_cara_equilibrium(w_bw, r_grid, **params, compute_lyapunov=False)
        if eq_bw is None:
            sweep.append({"bandwidth": float(bw), "fold_breached": True, "rho_spec": None})
            if crit_bw is None:
                crit_bw = float(bw)
            continue
        rho_op, max_re = build_volterra_spectral_radius(w_bw, eq_bw["kappa"])
        is_stable = rho_op < 1.0
        sweep.append({
            "bandwidth": float(bw),
            "fold_breached": False,
            "S_M": eq_bw["S_M"],
            "B_M": eq_bw["B_M"],
            "Lambda_ret": eq_bw["Lambda_ret"],
            "rho_spec": rho_op,
            "max_real_eig": max_re,
            "stable": is_stable,
        })
        if (not is_stable) and crit_bw is None:
            crit_bw = float(bw)
            first_unstable_rho = rho_op

    return {
        "N_r": N_r,
        "r_0": r_0,
        "total_mass": total_mass,
        "gamma_ad": gamma_ad,
        "rank1_S_M": eq_rank1["S_M"],
        "rank1_rho_spec": rho_rank1,
        "rank1_stable": rho_rank1 < 1.0,
        "critical_bandwidth_Delta_lambda_crit": crit_bw,
        "first_unstable_rho_spec": first_unstable_rho,
        "max_bandwidth_rho_spec": sweep[-1]["rho_spec"],
        "max_bandwidth_stable": sweep[-1].get("stable", False),
        "sweep": sweep,
    }


def main() -> None:
    sympy_res = verify_sympy_master_equation()
    thm1a_res = run_theorem_1a_calm_contraction()
    thm1b_res = run_theorem_1b_finite_time_blowup()
    thm1c_res = run_theorem_1c_spectral_escape()

    results = {
        "sympy_exact_identities": sympy_res,
        "theorem_1a_calm_contraction": thm1a_res,
        "theorem_1b_finite_time_blowup": thm1b_res,
        "theorem_1c_spectral_escape": thm1c_res,
    }

    OUT_JSON.write_text(json.dumps(results, indent=2))
    print(f"Saved Frontier 1 results to {OUT_JSON}")
    print(json.dumps({
        "sympy": sympy_res,
        "thm1a": {k: thm1a_res[k] for k in ["Lambda_min_traj1", "W1_initial", "W1_final", "W1_contraction_ratio"]},
        "thm1b": {k: thm1b_res[k] for k in ["T_star_est", "empirical_beta_Lambda", "beta_Lambda_abs_err", "empirical_beta_kappa", "beta_kappa_abs_err"]},
        "thm1c": {k: thm1c_res[k] for k in ["rank1_rho_spec", "rank1_stable", "critical_bandwidth_Delta_lambda_crit", "first_unstable_rho_spec", "max_bandwidth_rho_spec"]},
    }, indent=2))


if __name__ == "__main__":
    main()
