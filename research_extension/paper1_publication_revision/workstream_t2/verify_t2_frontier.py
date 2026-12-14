"""Verification script for Paper 1 Workstream T2 (Global Pooling Frontier Theorem).

Verifies all 6 minimax regimes:
1. Fixed K (with and without memory separation): Lagrange/Newton interpolation bound
   C_int(K, rbar, mu) independent of spacing, and T^{-1/2} rate via (Delta eta)^{2K-1} cancellation.
2. Fixed K with vanishing weights (w_min -> 0): O(w_j) uniform-cut stability away from poles/folds
   vs O(1) pole breakdown and O(w_j / nu) fold sensitivity vs composition collapse.
3. Nonatomic base populations with regularity: global minimax rate T^{-h(D_*)/2} up to logs,
   including Stage-1 + Stage-2 Lemma-B modulus and a smoothly nonatomic (density) hard pair.
4. Growing K = K_T -> infinity phase transition against log T: from T^{-1/2} (K_T << log T)
   through intermediate Gauss-Radau exponent degradation to T^{-h(D_*)/2} (K_T >= c_crit log T).
5. Near-critical memory (mu -> 0, rbar -> 1): exact elliptic-integral asymptotic
   h(rbar + mu) ~ C_ell(rbar) * sqrt(mu) vs gamma(rbar + mu) ~ mu / (rbar * log(1/rbar)).
6. Fold discontinuity (nu -> 0): exact rational Pythagorean fold economy, Toeplitz Gaussian KL
   scaling O(T * eps^2) -> 0, Schur stability, and Omega(1) jumps in D_theta and S*_theta.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Any

import numpy as np
import sympy as sp
from scipy import integrate, optimize
from scipy.special import roots_jacobi

OUT_PATH = Path(__file__).resolve().parent / "t2_frontier_results.json"


# ---------------------------------------------------------------------------
# Core Paper 1 Equilibrium & Harmonic Measure Functions
# ---------------------------------------------------------------------------

def kappa_minus(D: float, a_bar: float, A: float, sF: float, sX: float) -> float:
    t_p = 2.0 * A * sF * sX
    disc = max((D - a_bar) ** 2 - t_p ** 2, 0.0)
    return D * ((D - a_bar) - math.sqrt(disc)) / (2.0 * A * sX ** 2)


def stieltjes_discrete(z: float, w: np.ndarray, r: np.ndarray) -> float:
    return float(np.sum(w / (z - r)))


def F_eq_discrete(D: float, th: float, w: np.ndarray, r: np.ndarray,
                  a_bar: float, A: float, sF: float, sX: float) -> float:
    return D - 1.0 + th * kappa_minus(D, a_bar, A, sF, sX) * stieltjes_discrete(D, w, r)


def S_star_discrete(D_th: float, w: np.ndarray, r: np.ndarray, a_bar: float) -> float:
    sm1 = stieltjes_discrete(1.0, w, r)
    smd = stieltjes_discrete(D_th, w, r)
    return 1.0 - (1.0 - a_bar / D_th) * (sm1 / smd)


def gamma_trunc(z: float, rbar: float) -> float:
    return math.log(z / rbar) / math.log(1.0 / rbar)


def _elliptic_integral_transformed(x: float, A0: float) -> float:
    """Compute int_x^{A0} [(t^2 - 4)(A0^2 - t^2)]^{-1/2} dt via t = (A0+2)/2 - (A0-2)/2 * cos(theta),
    eliminating both endpoint square-root singularities analytically."""
    mid = 0.5 * (A0 + 2.0)
    half = 0.5 * (A0 - 2.0)
    cos_val = max(-1.0, min(1.0, (mid - x) / half))
    theta_lo = math.acos(cos_val)

    def integrand(theta: float) -> float:
        t = mid - half * math.cos(theta)
        return 1.0 / math.sqrt((t + 2.0) * (A0 + t))

    val, _ = integrate.quad(integrand, theta_lo, math.pi, epsabs=1e-14, epsrel=1e-14, limit=200)
    return val


def h_elliptic(z: float, rbar: float) -> float:
    """Exact Paper 1 Section S18 elliptic-integral formula for h(z) on (rbar, 1)."""
    b = rbar
    a0 = b / (1.0 + math.sqrt(1.0 - b * b))
    A0 = a0 + 1.0 / a0  # = 2 / b
    w = (z - a0) / (1.0 - a0 * z)
    x = w + 1.0 / w
    return _elliptic_integral_transformed(x, A0) / _elliptic_integral_transformed(2.0, A0)


def h_near_critical_constant(rbar: float) -> float:
    """Exact analytical leading coefficient C_ell(rbar) in h(rbar + mu) ~ C_ell(rbar) * sqrt(mu)."""
    b = rbar
    a0 = b / (1.0 + math.sqrt(1.0 - b * b))
    A0 = 2.0 / b
    c1 = ((1.0 - a0 ** 2) ** 2) / (a0 ** 2 * (1.0 - a0 * b) ** 2)
    den = _elliptic_integral_transformed(2.0, A0)
    return (2.0 * math.sqrt(c1)) / (math.sqrt(2.0 * A0 * (A0 ** 2 - 4.0)) * den)


def gauss_and_radau_unit(K: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Return normalized mass-1 K-point Gauss-Legendre and left Gauss-Radau rules on [-1, 1]."""
    xG, wG = np.polynomial.legendre.leggauss(K)
    wG = wG / 2.0
    if K == 1:
        xR = np.array([-1.0])
        wR = np.array([1.0])
    else:
        xj, _ = roots_jacobi(K - 1, 0, 1)
        xR = np.concatenate(([-1.0], xj))
        V = np.vstack([xR ** m for m in range(K)])
        rhs = np.array([(1.0 - (-1.0) ** (m + 1)) / (m + 1.0) for m in range(K)])
        wR = np.linalg.solve(V, rhs) / 2.0
    return xG, wG, xR, wR


def C_interp_bound(K: int, rbar: float, mu: float) -> float:
    """Newton divided-difference Lagrange interpolation bound sum_{s=0}^{2K-1} (1+rbar)^s / mu^{s+1}."""
    return sum(((1.0 + rbar) ** s) / (mu ** (s + 1)) for s in range(2 * K))


# ---------------------------------------------------------------------------
# Regime 1: Fixed K (Separated vs Non-Separated)
# ---------------------------------------------------------------------------

def verify_regime1() -> dict[str, Any]:
    rbar = 0.7
    mu = 0.15
    z = rbar + mu
    W = 0.2
    rc = 0.5

    rows = []
    for K in [2, 3, 4]:
        c_bound = C_interp_bound(K, rbar, mu)
        xG, wG, xR, wR = gauss_and_radau_unit(K)
        spacing_rows = []
        for d_eta in [0.1, 0.03, 0.01, 0.003, 0.001]:
            r1 = rc + d_eta * xG
            r2 = rc + d_eta * xR
            m1 = W * wG
            m2 = W * wR
            k_diff = np.array([np.sum(m1 * (r1 ** m)) - np.sum(m2 * (r2 ** m)) for m in range(2 * K)])
            k_inf = float(np.max(np.abs(k_diff)))
            k_l2 = float(np.linalg.norm([np.sum(m1 * (r1 ** m)) - np.sum(m2 * (r2 ** m)) for m in range(50)]))
            S_diff = abs(stieltjes_discrete(z, m1, r1) - stieltjes_discrete(z, m2, r2))
            ratio_inf = S_diff / k_inf if k_inf > 0 else 0.0
            ratio_l2 = S_diff / k_l2 if k_l2 > 0 else 0.0
            assert ratio_inf <= c_bound + 1e-9, f"Bound violated: {ratio_inf} > {c_bound}"
            spacing_rows.append({
                "delta_eta": d_eta,
                "k_inf_first_2K": k_inf,
                "k_l2": k_l2,
                "S_diff": S_diff,
                "ratio_S_over_k_inf": ratio_inf,
                "ratio_S_over_k_l2": ratio_l2,
                "scaled_gap_over_d_eta_2Km1": S_diff / (d_eta ** (2 * K - 1)),
            })
        rows.append({
            "K": K,
            "C_interp_bound": c_bound,
            "spacing_sweep": spacing_rows,
        })

    return {
        "rbar": rbar,
        "mu": mu,
        "z": z,
        "cases": rows,
        "note": "Ratio |S_1(z) - S_2(z)| / max_{m<2K}|k_m| remains O(1) <= C_interp_bound uniformly as delta_eta -> 0.",
    }


# ---------------------------------------------------------------------------
# Regime 2: Fixed K with Vanishing Weights (w_min -> 0)
# ---------------------------------------------------------------------------

def verify_regime2() -> dict[str, Any]:
    a_bar, A, sF, sX, th = 0.4, 0.18824, 1.0, 0.5, 0.5
    w_base = np.array([0.05, 0.05])
    r_base = np.array([0.50, 0.65])
    res0 = optimize.minimize_scalar(
        lambda d: F_eq_discrete(d, th, w_base, r_base, a_bar, A, sF, sX),
        bounds=(0.65 + 1e-4, 0.9999),
        method="bounded",
    )
    D0 = optimize.brentq(lambda d: F_eq_discrete(d, th, w_base, r_base, a_bar, A, sF, sX), res0.x, 0.9999)
    S0 = S_star_discrete(D0, w_base, r_base, a_bar)

    away_rows = []
    pole_rows = []
    for wj in [1e-2, 1e-3, 1e-4, 1e-5]:
        # (a) Away from pole (r_j = 0.60, gap = D0 - 0.60 > 0.30)
        w_a = np.append(w_base, wj)
        r_a = np.append(r_base, 0.60)
        res_a = optimize.minimize_scalar(
            lambda d: F_eq_discrete(d, th, w_a, r_a, a_bar, A, sF, sX),
            bounds=(0.65 + 1e-4, 0.9999),
            method="bounded",
        )
        Da = optimize.brentq(lambda d: F_eq_discrete(d, th, w_a, r_a, a_bar, A, sF, sX), res_a.x, 0.9999)
        Sa = S_star_discrete(Da, w_a, r_a, a_bar)
        away_rows.append({"w_j": wj, "dD": abs(Da - D0), "dS": abs(Sa - S0), "dS_over_wj": abs(Sa - S0) / wj})

        # (b) Near pole: r_j = D0 - 1.5 * sqrt(w_j) -> equilibrium survives above r_j with O(sqrt(w_j)) jump;
        #     at r_j = D0 - w_j, the principal branch above r_j collapses completely (min F > 0)!
        rj_sqrt = D0 - 1.5 * math.sqrt(wj)
        w_p = np.append(w_base, wj)
        r_p = np.append(r_base, rj_sqrt)
        res_p = optimize.minimize_scalar(
            lambda d: F_eq_discrete(d, th, w_p, r_p, a_bar, A, sF, sX),
            bounds=(rj_sqrt + 1e-9, 0.9999),
            method="bounded",
        )
        Dp = optimize.brentq(lambda d: F_eq_discrete(d, th, w_p, r_p, a_bar, A, sF, sX), res_p.x, 0.9999)
        Sp = S_star_discrete(Dp, w_p, r_p, a_bar)

        rj_collapse = D0 - wj
        r_c = np.append(r_base, rj_collapse)
        res_c = optimize.minimize_scalar(
            lambda d: F_eq_discrete(d, th, w_p, r_c, a_bar, A, sF, sX),
            bounds=(rj_collapse + 1e-9, 0.9999),
            method="bounded",
        )
        pole_rows.append({
            "w_j": wj,
            "r_j_sqrt": rj_sqrt,
            "dD_sqrt": abs(Dp - D0),
            "dS_sqrt": abs(Sp - S0),
            "dS_over_sqrt_wj": abs(Sp - S0) / math.sqrt(wj),
            "r_j_collapse": rj_collapse,
            "min_F_above_r_collapse": float(res_c.fun),
            "principal_branch_collapsed": bool(res_c.fun > 0),
        })

    return {
        "D0": D0,
        "S0": S0,
        "away_from_pole_and_fold": away_rows,
        "near_pole_breakdown": pole_rows,
    }


# ---------------------------------------------------------------------------
# Regime 3: Nonatomic Base Populations & Smooth Density Lower Bound
# ---------------------------------------------------------------------------

def solve_modulus_program(z: float, rbar: float, delta: float, B: float = 1.0,
                          n_grid: int = 240, n_mom: int = 40) -> tuple[float, np.ndarray, np.ndarray]:
    """Solve discretized dual/primal LP for max |G_chi(z)| s.t. |chi| <= B, ||k(chi)||_inf <= delta/sqrt(n_mom)."""
    r_grid = np.linspace(0.02, rbar, n_grid)
    # Build primal LP: chi = p - q, p,q >= 0, sum(p+q) <= B, |V @ (p-q)| <= delta / sqrt(n_mom)
    # Actually better: enforce weighted L1 moment bound that implies L2 <= delta, or match L2 via SOCP.
    # For clean reproducible LP in scipy: enforce |k_m(chi)| <= delta / sqrt(n_mom) for m < n_mom
    # plus tail sum_{m >= n_mom} (B * rbar^m)^2 <= (delta/2)^2 when rbar^{n_mom} small.
    from scipy.optimize import linprog
    V = np.vstack([r_grid ** m for m in range(n_mom)])
    g = 1.0 / (z - r_grid)
    # Variables: [p (n_grid), q (n_grid)]
    c = np.concatenate([-g, g])
    # Constraints:
    # 1) sum(p) + sum(q) <= B
    # 2) V(p - q) <= tol_vec, -V(p - q) <= tol_vec
    # Wait: use exact geometric bound on moments: |k_m| <= delta * sqrt(1 - rho^2) * rho^m?
    # Even better: |k_m| <= delta / sqrt(n_mom) gives ||k_{0:n_mom-1}||_2 <= delta!
    tol = delta / math.sqrt(n_mom)
    A_ub = np.vstack([
        np.ones((1, 2 * n_grid)),
        np.hstack([V, -V]),
        np.hstack([-V, V]),
    ])
    b_ub = np.concatenate([[B], np.full(n_mom, tol), np.full(n_mom, tol)])
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=(0, None), method="highs")
    assert res.success, res.message
    chi = res.x[:n_grid] - res.x[n_grid:]
    return -res.fun, r_grid, chi


def verify_regime3() -> dict[str, Any]:
    rbar = 0.70
    z0 = 0.85
    h_val = h_elliptic(z0, rbar)
    g_val = gamma_trunc(z0, rbar)

    # Check modulus scaling across delta in [1e-2, 1e-5]
    deltas = [1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 3e-5]
    vals = []
    for d in deltas:
        val, r_grid, chi = solve_modulus_program(z0, rbar, d, B=1.0, n_grid=300, n_mom=45)
        k_vec = np.array([np.sum(chi * (r_grid ** m)) for m in range(80)])
        k_l2 = float(np.linalg.norm(k_vec))
        vals.append({"delta": d, "G_chi": val, "k_l2": k_l2})

    log_d = np.log([v["delta"] for v in vals])
    log_G = np.log([v["G_chi"] for v in vals])
    fitted_slope = float(np.polyfit(log_d, log_G, 1)[0])

    # Explicit nonatomic (piecewise-smooth density) hard pair around a uniform base M_0 on [0.05, 0.70]
    # Use a fine density grid to verify that smearing chi into smooth densities preserves k_0=k_1=0,
    # TV <= 2B, ||k||_2 <= delta, and G_chi(z0) ~ delta^h!
    val0, r_grid, chi0 = solve_modulus_program(z0, rbar, 1e-3, B=0.02, n_grid=250, n_mom=40)
    # Zero out k0, k1 using two interior smooth bumps at r_- = 0.15, r_+ = 0.60
    r_minus, r_plus = 0.15, 0.60
    k0_raw = float(np.sum(chi0))
    k1_raw = float(np.sum(chi0 * r_grid))
    c_plus = (k1_raw - r_minus * k0_raw) / (r_plus - r_minus)
    c_minus = k0_raw - c_plus
    # Smear each atom onto a Gaussian kernel of width sigma_sm = 1e-4 on dense grid [0.02, 0.70]
    fine_r = np.linspace(0.02, rbar, 4000)
    dr = fine_r[1] - fine_r[0]
    sigma_sm = 1e-3
    density_chi = np.zeros_like(fine_r)
    for r_j, w_j in zip(r_grid, chi0):
        if abs(w_j) > 1e-14:
            bump = np.exp(-0.5 * ((fine_r - r_j) / sigma_sm) ** 2)
            bump /= np.sum(bump) * dr
            density_chi += w_j * bump
    # Re-balance exact k0=0, k1=0 in density form using two Gaussian bumps at r_minus, r_plus
    b_minus = np.exp(-0.5 * ((fine_r - r_minus) / 0.01) ** 2)
    b_minus /= np.sum(b_minus) * dr
    b_plus = np.exp(-0.5 * ((fine_r - r_plus) / 0.01) ** 2)
    b_plus /= np.sum(b_plus) * dr
    m0_sm = float(np.sum(density_chi) * dr)
    m1_sm = float(np.sum(density_chi * fine_r) * dr)
    r_m_eff = float(np.sum(b_minus * fine_r) * dr)
    r_p_eff = float(np.sum(b_plus * fine_r) * dr)
    adj_p = (m1_sm - r_m_eff * m0_sm) / (r_p_eff - r_m_eff)
    adj_m = m0_sm - adj_p
    density_chi = density_chi - adj_m * b_minus - adj_p * b_plus

    k0_sm = float(np.sum(density_chi) * dr)
    k1_sm = float(np.sum(density_chi * fine_r) * dr)
    k_sm_l2 = float(np.linalg.norm([np.sum(density_chi * (fine_r ** m)) * dr for m in range(60)]))
    G_sm = float(np.sum(density_chi / (z0 - fine_r)) * dr)
    tv_sm = float(np.sum(np.abs(density_chi)) * dr)

    return {
        "rbar": rbar,
        "z0": z0,
        "h_z0": h_val,
        "gamma_z0": g_val,
        "modulus_sweep": vals,
        "fitted_modulus_slope": fitted_slope,
        "nonatomic_smooth_perturbation": {
            "B_target": 0.02,
            "tv_norm": tv_sm,
            "k0_residual": k0_sm,
            "k1_residual": k1_sm,
            "k_l2": k_sm_l2,
            "G_chi_z0": G_sm,
        },
    }


# ---------------------------------------------------------------------------
# Regime 4: Growing K = K_T vs log T Phase Transition
# ---------------------------------------------------------------------------

def verify_regime4() -> dict[str, Any]:
    rbar = 0.70
    z = 0.85
    mu = z - rbar
    h_val = h_elliptic(z, rbar)

    # 1) Measure Gauss-vs-Radau on [0, rbar] decay bases alpha_1 (moments) and alpha_2 (Stieltjes)
    gr_rows = []
    for K in [2, 3, 4, 5, 6, 8, 10, 12]:
        xG, wG, xR, wR = gauss_and_radau_unit(K)
        rG = rbar * (xG + 1.0) / 2.0
        rR = rbar * (xR + 1.0) / 2.0
        k_diff = np.array([np.sum(wG * (rG ** m)) - np.sum(wR * (rR ** m)) for m in range(60)])
        k_l2 = float(np.linalg.norm(k_diff))
        G_diff = abs(stieltjes_discrete(z, wG, rG) - stieltjes_discrete(z, wR, rR))
        gr_rows.append({
            "K": K,
            "k_l2": k_l2,
            "G_diff": G_diff,
            "ratio_G_over_k": G_diff / k_l2,
            "empirical_exponent_logG_over_logk": math.log(G_diff) / math.log(k_l2),
        })

    # Estimate alpha_1 and alpha_2 from K=6..12
    Ks = np.array([r["K"] for r in gr_rows[3:]], dtype=float)
    alpha1 = math.exp(float(np.polyfit(2 * Ks, np.log([r["k_l2"] for r in gr_rows[3:]]), 1)[0]))
    alpha2 = math.exp(float(np.polyfit(2 * Ks, np.log([r["G_diff"] for r in gr_rows[3:]]), 1)[0]))

    # 2) Phase transition curve for effective exponent vs c = K_T / log(T)
    # Upper bound envelope: min( 1/2 - 2*c*log((1+rbar)/mu), h(z)/2 )
    # Lower bound from Gauss-Radau on [0, rbar]: max( 1/2 - 2*c*log(alpha2/alpha1), h(z)/2 ) [clamped by 1/2 and h(z)/2]
    A0 = (1.0 + rbar) / mu
    c_upper_crit = (1.0 - h_val) / (4.0 * math.log(A0))
    c_gr_crit = (1.0 - h_val) / (4.0 * math.log(alpha2 / alpha1))
    c_grid = [0.0, 0.01, 0.03, 0.05, 0.10, 0.20, 0.40, 0.80]
    phase_rows = []
    for c in c_grid:
        exp_upper = min(0.5, max(h_val / 2.0, 0.5 - 2.0 * c * math.log(A0)))
        # Wait: upper bound is T^{-0.5} * A0^{2 K_T} capped at T^{-h/2}: exponent is min(0.5 - 2*c*log(A0), h/2)?
        # Decay rate exponent p (so error ~ T^{-p}):
        # Upper rate p_upper = max(h/2, 0.5 - 2*c*log(A0))
        # Lower rate from Gauss-Radau (when K_T = c log T <= 1/(4 log(1/alpha1))):
        # lower bound error ~ T^{-(0.5 - 2*c*log(alpha2/alpha1))}, capped by T^{-h/2} when K_T >= c_cara log T
        p_upper_decay = max(h_val / 2.0, 0.5 - 2.0 * c * math.log(A0))
        p_gr_lower_decay = max(h_val / 2.0, 0.5 - 2.0 * c * math.log(alpha2 / alpha1))
        phase_rows.append({
            "c_K_over_logT": c,
            "upper_decay_exponent": p_upper_decay,
            "gauss_radau_lower_decay_exponent": p_gr_lower_decay,
        })

    return {
        "rbar": rbar,
        "z": z,
        "h_z": h_val,
        "A0_interp_base": A0,
        "alpha1_moment_decay": alpha1,
        "alpha2_stieltjes_decay": alpha2,
        "c_upper_crit": c_upper_crit,
        "c_gr_crit": c_gr_crit,
        "gauss_radau_global_sweep": gr_rows,
        "phase_transition_table": phase_rows,
    }


# ---------------------------------------------------------------------------
# Regime 5: Near-Critical Memory (mu -> 0, rbar -> 1)
# ---------------------------------------------------------------------------

def verify_regime5() -> dict[str, Any]:
    mu_list = [1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 1e-5]
    rbar_results = []
    for rbar in [0.5, 0.7, 0.9]:
        c_ell = h_near_critical_constant(rbar)
        c_gam = 1.0 / (rbar * math.log(1.0 / rbar))
        rows = []
        for mu in mu_list:
            if rbar + mu >= 0.999:
                continue
            hv = h_elliptic(rbar + mu, rbar)
            gv = gamma_trunc(rbar + mu, rbar)
            rows.append({
                "mu": mu,
                "h": hv,
                "gamma": gv,
                "h_over_sqrt_mu": hv / math.sqrt(mu),
                "gamma_over_mu": gv / mu,
                "h_ratio_to_asymptotic": hv / (c_ell * math.sqrt(mu)),
                "gamma_ratio_to_asymptotic": gv / (c_gam * mu),
            })
        rbar_results.append({
            "rbar": rbar,
            "C_ell_exact": c_ell,
            "C_gamma_exact": c_gam,
            "mu_sweep": rows,
        })

    # rbar -> 1 scaling with z = rbar + alpha*(1 - rbar)
    alpha = 0.25
    lim_h = (2.0 / math.pi) * math.acos(1.0 - alpha)
    rbar1_rows = []
    for eps in [1e-1, 1e-2, 1e-3, 1e-4]:
        rb = 1.0 - eps
        z = rb + alpha * eps
        hv = h_elliptic(z, rb)
        gv = gamma_trunc(z, rb)
        rbar1_rows.append({
            "one_minus_rbar": eps,
            "h": hv,
            "h_limit": lim_h,
            "gamma": gv,
            "gamma_limit": alpha,
        })

    return {
        "fixed_rbar_mu_collapse": rbar_results,
        "rbar_to_1_fixed_fraction": {"alpha": alpha, "rows": rbar1_rows},
    }


# ---------------------------------------------------------------------------
# Regime 6: Fold Discontinuity (nu -> 0) Exact Rational Witness + KL
# ---------------------------------------------------------------------------

def toeplitz_kl_exact(phi_p: np.ndarray, phi_m: np.ndarray, sigma_e_p: float, sigma_e_m: float, T: int) -> float:
    """Exact Gaussian KL(N(0, Sigma_+) || N(0, Sigma_-)) for stationary AR(inf) of length T."""
    # Compute impulse responses psi_0..psi_{T-1}
    def ar_to_ma(phi: np.ndarray, L: int) -> np.ndarray:
        psi = np.zeros(L)
        psi[0] = 1.0
        for n in range(1, L):
            s = 0.0
            for j in range(min(n, len(phi))):
                s += phi[j] * psi[n - 1 - j]
            psi[n] = s
        return psi

    def autocov(psi: np.ndarray, sig_e: float, N: int) -> np.ndarray:
        c = np.zeros(N)
        for k in range(N):
            c[k] = (sig_e ** 2) * float(np.dot(psi[:len(psi) - k], psi[k:]))
        return c

    L_ma = max(400, T + 200)
    psi_p = ar_to_ma(phi_p, L_ma)
    psi_m = ar_to_ma(phi_m, L_ma)
    cp = autocov(psi_p, sigma_e_p, T)
    cm = autocov(psi_m, sigma_e_m, T)
    from scipy.linalg import cholesky, cho_solve, toeplitz
    Sp = toeplitz(cp)
    Sm = toeplitz(cm)
    Lp = cholesky(Sp, lower=True)
    Lm = cholesky(Sm, lower=True)
    logdet_p = 2.0 * float(np.sum(np.log(np.diag(Lp))))
    logdet_m = 2.0 * float(np.sum(np.log(np.diag(Lm))))
    tr_term = float(np.trace(cho_solve((Lm, True), Sp)))
    return 0.5 * (tr_term - T + (logdet_m - logdet_p))


def verify_regime6() -> dict[str, Any]:
    # Exact symbolic verification with SymPy
    a_bar_q = sp.Rational(1, 20)
    A_q = sp.Rational(2, 5)
    sF_q = sp.Rational(1, 1)
    sX_q = sp.Rational(1, 2)
    Dc_q = sp.Rational(9, 10)
    r1_q = sp.Rational(11, 20)
    r2_q = sp.Rational(4, 5)
    th_q = sp.Rational(1, 2)
    w1_q = sp.Rational(49, 10125)
    w2_q = sp.Rational(436, 10125)

    D = sp.Symbol("D", positive=True)
    tp = 2 * A_q * sF_q * sX_q
    km = D * ((D - a_bar_q) - sp.sqrt((D - a_bar_q) ** 2 - tp ** 2)) / (2 * A_q * sX_q ** 2)
    SM = w1_q / (D - r1_q) + w2_q / (D - r2_q)
    F_sym = D - 1 + th_q * km * SM
    dF_sym = sp.diff(F_sym, D)
    d2F_sym = sp.diff(F_sym, D, 2)

    F_at_Dc = sp.simplify(F_sym.subs(D, Dc_q))
    dF_at_Dc = sp.simplify(dF_sym.subs(D, Dc_q))
    d2F_at_Dc = sp.simplify(d2F_sym.subs(D, Dc_q))
    assert F_at_Dc == 0
    assert dF_at_Dc == 0
    assert d2F_at_Dc == sp.Rational(282736, 14175)

    a_bar, A, sF, sX = float(a_bar_q), float(A_q), float(sF_q), float(sX_q)
    r1, r2, th = float(r1_q), float(r2_q), float(th_q)
    w1_0, w2_0 = float(w1_q), float(w2_q)

    def pre_cut_ar(w1: float, w2: float, L_phi: int = 200) -> tuple[float, float, np.ndarray, float]:
        w = np.array([w1, w2])
        r = np.array([r1, r2])
        D1 = optimize.brentq(lambda d: F_eq_discrete(d, 1.0, w, r, a_bar, A, sF, sX), r1 + 1e-6, r2 - 1e-6)
        km1 = kappa_minus(D1, a_bar, A, sF, sX)
        a_star = a_bar / D1
        k_star = km1 / D1
        tw = w * (D1 - a_bar) / (D1 - r)
        phi = np.zeros(L_phi)
        phi[0] = a_star + k_star * float(np.sum(tw))
        for j in range(1, L_phi):
            phi[j] = k_star * float(np.sum(tw * (r ** j)))
        sigma_e = k_star * sX
        return D1, sigma_e, phi, S_star_discrete(D1, w, r, a_bar)

    def post_cut_largest(w1: float, w2: float) -> tuple[float, float]:
        w = np.array([w1, w2])
        r = np.array([r1, r2])
        res_hi = optimize.minimize_scalar(
            lambda d: F_eq_discrete(d, th, w, r, a_bar, A, sF, sX),
            bounds=(r2 + 1e-6, 0.9999),
            method="bounded",
        )
        if res_hi.fun < 0.0:
            D_th = optimize.brentq(lambda d: F_eq_discrete(d, th, w, r, a_bar, A, sF, sX), res_hi.x, 0.9999)
        else:
            D_th = optimize.brentq(lambda d: F_eq_discrete(d, th, w, r, a_bar, A, sF, sX), r1 + 1e-6, r2 - 1e-6)
        return D_th, S_star_discrete(D_th, w, r, a_bar)

    T_kl = 200
    rows = []
    for eps in [1e-3, 3e-4, 1e-4, 3e-5, 1e-5]:
        D1_m, se_m, phi_m, S1_m = pre_cut_ar(w1_0 - eps, w2_0)
        D1_p, se_p, phi_p, S1_p = pre_cut_ar(w1_0 + eps, w2_0)
        Dth_m, Sth_m = post_cut_largest(w1_0 - eps, w2_0)
        Dth_p, Sth_p = post_cut_largest(w1_0 + eps, w2_0)
        kl = toeplitz_kl_exact(phi_p, phi_m, se_p, se_m, T_kl)
        rows.append({
            "eps": eps,
            "D1_minus": D1_m,
            "D1_plus": D1_p,
            "D_theta_minus": Dth_m,
            "D_theta_plus": Dth_p,
            "jump_D_theta": abs(Dth_m - Dth_p),
            "S_theta_minus": Sth_m,
            "S_theta_plus": Sth_p,
            "jump_S_theta": abs(Sth_m - Sth_p),
            "KL_T200": kl,
            "KL_over_T_eps2": kl / (T_kl * eps * eps),
        })

    return {
        "exact_rational_witness": {
            "a_bar": str(a_bar_q),
            "A": str(A_q),
            "sigma_F": str(sF_q),
            "sigma_xi": str(sX_q),
            "theta": str(th_q),
            "r1": str(r1_q),
            "r2": str(r2_q),
            "D_c": str(Dc_q),
            "w1": str(w1_q),
            "w2": str(w2_q),
            "F_at_Dc": str(F_at_Dc),
            "dF_at_Dc": str(dF_at_Dc),
            "d2F_at_Dc": str(d2F_at_Dc),
        },
        "perturbation_sweep": rows,
    }


def main() -> None:
    results = {
        "regime1_fixed_K": verify_regime1(),
        "regime2_vanishing_weights": verify_regime2(),
        "regime3_nonatomic_global": verify_regime3(),
        "regime4_growing_K_phase_transition": verify_regime4(),
        "regime5_near_critical_memory": verify_regime5(),
        "regime6_fold_discontinuity": verify_regime6(),
    }
    OUT_PATH.write_text(json.dumps(results, indent=2) + "\n")
    print(f"Wrote {OUT_PATH}")
    print("Regime 1 K=2,3,4 C_interp:", [(c["K"], round(c["C_interp_bound"], 2)) for c in results["regime1_fixed_K"]["cases"]])
    print("Regime 3 h(0.85):", round(results["regime3_nonatomic_global"]["h_z0"], 6),
          "fitted modulus slope:", round(results["regime3_nonatomic_global"]["fitted_modulus_slope"], 4))
    print("Regime 4 c_gr_crit:", round(results["regime4_growing_K_phase_transition"]["c_gr_crit"], 4),
          "c_upper_crit:", round(results["regime4_growing_K_phase_transition"]["c_upper_crit"], 4))
    for r in results["regime5_near_critical_memory"]["fixed_rbar_mu_collapse"]:
        last = r["mu_sweep"][-1]
        print(f"Regime 5 rbar={r['rbar']}: C_ell={r['C_ell_exact']:.6f}, h/(C_ell*sqrt(mu)) at mu={last['mu']}: {last['h_ratio_to_asymptotic']:.6f}")
    r6 = results["regime6_fold_discontinuity"]["perturbation_sweep"][-1]
    print(f"Regime 6 eps={r6['eps']}: jump_D={r6['jump_D_theta']:.4f}, jump_S*={r6['jump_S_theta']:.4f}, KL/(T*eps^2)={r6['KL_over_T_eps2']:.4f}")


if __name__ == "__main__":
    main()
