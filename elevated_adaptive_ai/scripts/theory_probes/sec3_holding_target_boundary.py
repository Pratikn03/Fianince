#!/usr/bin/env python3
"""
Agent C — Mixed Flow-vs-Holding Boundary (Section 3.1 Probe)

Addresses Section 3.1's linear-flow-feedback caveat by mixing fraction
gamma in {0, 0.1, 0.25, 0.5, 0.75} of inventory-mean-reverting position
targeters (whose net impact sums to a zero-sum / telescoping kernel in levels)
with fraction (1 - gamma) of standard positive-weight flow chasers.

Computes:
1. Naive static aggregate budget S_naive = a + kappa * Q_tot (treating all
   groups via Section 3.1's positive-weight budget formula) and true DC
   cumulative-kernel budget S_DC = a + kappa * sum_m k_m = a + (1-gamma)*(S_naive - a).
2. True spectral radius rho(A_gamma), exact Jury/Schur-Cohn stability
   decomposition (DC z=+1, Nyquist z=-1, complex interior |z|=1), exact
   stationary Var(x_t) via discrete Lyapunov equation, and Monte Carlo
   realized Var(x_t) verification.
3. Exact stability boundary S_crit(gamma), conservatism gap / false-alarm
   region (S_naive > 1 but rho(A_gamma) < 1), and oscillatory blind-spot
   region (S_DC < 1 but rho(A_gamma) > 1).

Outputs:
    elevated_adaptive_ai/scripts/theory_probes/results_sec3_holding_boundary.json
"""

from __future__ import annotations

import json
import os
from typing import Dict, List, Tuple

import numpy as np
from scipy.linalg import solve_discrete_lyapunov
from scipy.optimize import brentq


GAMMAS = [0.0, 0.10, 0.25, 0.50, 0.75]
A_PARAM = 0.20
KAPPA_PARAM = 0.50
SIGMA_EPS = 1.0

# Multi-group flow chasers (Section 3.1): 3 memory rates
R_FLOW = [0.30, 0.60, 0.85]
ALPHA_FLOW = [1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0]

# Multi-group position targeters: 2 inventory mean-reversion speeds
LAM_HOLD = [0.50, 0.80]
R_HOLD_EMA = [0.40, 0.80]
BETA_HOLD = [0.50, 0.50]


def build_state_space(
    a: float,
    kappa: float,
    r_flow: List[float],
    q_flow: List[float],
    lam_hold: List[float],
    q_hold: List[float],
    mode: str = "direct_contrarian",
    r_hold_ema: List[float] | None = None,
) -> Tuple[np.ndarray, np.ndarray]:
    """
    Construct discrete-time state-space z_t = A z_{t-1} + b eps_t.

    Modes:
      - 'direct_contrarian': Position targeter j has target holding
        H*_{j,t} = -q_{h,j} x_{t-1} (responds to -(p_{t-1} - F_{t-1})),
        and trades u_{h,j,t} = lam_j * (H*_{j,t} - I_{j,t-1}).
        Kernel sums to 0 (telescoping in levels).
      - 'ema_trend': Position targeter j has target holding
        H*_{j,t} = +q_{h,j} y_{h,j,t-1} (filtered mispricing EMA),
        and trades u_{h,j,t} = lam_j * (H*_{j,t} - I_{j,t-1}).
        Kernel sums to 0 (telescoping in levels).
    """
    kf = len(r_flow)
    kh = len(q_hold)

    if mode == "direct_contrarian":
        # State: [x_{t-1}, y_f1..y_fk, I_h1..I_hk]
        n = 1 + kf + kh
        A = np.zeros((n, n), dtype=float)
        b = np.zeros(n, dtype=float)

        # x_t = (a - kappa * sum(lam_j * q_h,j)) x_{t-1}
        #       + kappa * sum(q_f,i * y_f,i,t-1) - kappa * sum(lam_j * I_j,t-1) + eps_t
        A[0, 0] = a - kappa * sum(lam_hold[j] * q_hold[j] for j in range(kh))
        for i in range(kf):
            A[0, 1 + i] = kappa * q_flow[i]
        for j in range(kh):
            A[0, 1 + kf + j] = -kappa * lam_hold[j]
        b[0] = 1.0

        for i in range(kf):
            eta_i = 1.0 - r_flow[i]
            A[1 + i, :] = eta_i * A[0, :]
            A[1 + i, 1 + i] += r_flow[i]
            b[1 + i] = eta_i

        for j in range(kh):
            A[1 + kf + j, 0] = -lam_hold[j] * q_hold[j]
            A[1 + kf + j, 1 + kf + j] = 1.0 - lam_hold[j]
            b[1 + kf + j] = 0.0

        return A, b

    elif mode == "ema_trend":
        assert r_hold_ema is not None and len(r_hold_ema) == kh
        # State: [x_{t-1}, y_f1..y_fk, y_h1..y_hk, I_h1..I_hk]
        n = 1 + kf + 2 * kh
        A = np.zeros((n, n), dtype=float)
        b = np.zeros(n, dtype=float)

        A[0, 0] = a
        for i in range(kf):
            A[0, 1 + i] = kappa * q_flow[i]
        for j in range(kh):
            A[0, 1 + kf + j] = kappa * lam_hold[j] * q_hold[j]
            A[0, 1 + kf + kh + j] = -kappa * lam_hold[j]
        b[0] = 1.0

        for i in range(kf):
            eta_i = 1.0 - r_flow[i]
            A[1 + i, :] = eta_i * A[0, :]
            A[1 + i, 1 + i] += r_flow[i]
            b[1 + i] = eta_i

        for j in range(kh):
            eta_j = 1.0 - r_hold_ema[j]
            A[1 + kf + j, :] = eta_j * A[0, :]
            A[1 + kf + j, 1 + kf + j] += r_hold_ema[j]
            b[1 + kf + j] = eta_j

        for j in range(kh):
            A[1 + kf + kh + j, 1 + kf + j] = lam_hold[j] * q_hold[j]
            A[1 + kf + kh + j, 1 + kf + kh + j] = 1.0 - lam_hold[j]
            b[1 + kf + kh + j] = 0.0

        return A, b

    else:
        raise ValueError(f"Unknown mode: {mode}")


def jury_schur_cohn_check(A: np.ndarray) -> Dict[str, object]:
    """
    Exact Jury / Schur-Cohn stability test on the characteristic polynomial
    P(z) = det(zI - A) = z^n + c_1 z^{n-1} + ... + c_n.
    """
    coeffs = np.poly(A)
    n = len(coeffs) - 1
    p_at_1 = float(np.polyval(coeffs, 1.0))
    p_at_m1_signed = float(((-1) ** n) * np.polyval(coeffs, -1.0))

    p = coeffs.astype(float).copy()
    schur_stable = True
    min_margin = float("inf")
    for _ in range(n, 0, -1):
        margin = float(abs(p[0]) - abs(p[-1]))
        if margin < min_margin:
            min_margin = margin
        if margin <= 0.0:
            schur_stable = False
        p = (p[0] * p - p[-1] * p[::-1])[:-1]

    return {
        "p_at_1": p_at_1,
        "p_at_minus1_signed": p_at_m1_signed,
        "schur_stable": bool(schur_stable and p_at_1 > 0.0 and p_at_m1_signed > 0.0),
        "min_schur_margin": min_margin,
    }


def evaluate_point(
    gamma: float,
    S_naive: float,
    mode: str,
    a: float = A_PARAM,
    kappa: float = KAPPA_PARAM,
    sigma_eps: float = SIGMA_EPS,
) -> Dict[str, object]:
    """Evaluate stability, budgets, and exact Var(x_t) at (gamma, S_naive)."""
    Q_tot = (S_naive - a) / kappa
    q_flow = [(1.0 - gamma) * Q_tot * alpha for alpha in ALPHA_FLOW]
    q_hold = [gamma * Q_tot * beta for beta in BETA_HOLD]

    A, b = build_state_space(
        a=a,
        kappa=kappa,
        r_flow=R_FLOW,
        q_flow=q_flow,
        lam_hold=LAM_HOLD,
        q_hold=q_hold,
        mode=mode,
        r_hold_ema=R_HOLD_EMA,
    )
    eigs = np.linalg.eigvals(A)
    abs_eigs = np.abs(eigs)
    idx_dom = int(np.argmax(abs_eigs))
    rho = float(abs_eigs[idx_dom])
    dom_eig = eigs[idx_dom]

    jury = jury_schur_cohn_check(A)
    S_dc = a + (1.0 - gamma) * (S_naive - a)

    if rho < 1.0 - 1e-12:
        Q_cov = (sigma_eps ** 2) * np.outer(b, b)
        Sigma = solve_discrete_lyapunov(A, Q_cov)
        var_x = float(Sigma[0, 0])
    else:
        var_x = float("inf")

    return {
        "gamma": gamma,
        "S_naive": float(S_naive),
        "S_dc": float(S_dc),
        "rho": rho,
        "dom_eig_real": float(np.real(dom_eig)),
        "dom_eig_imag": float(np.imag(dom_eig)),
        "stable": bool(rho < 1.0),
        "jury_stable": jury["schur_stable"],
        "p_at_1": jury["p_at_1"],
        "p_at_minus1_signed": jury["p_at_minus1_signed"],
        "var_x_lyapunov": var_x,
    }


def simulate_mc_var(
    gamma: float,
    S_naive: float,
    mode: str,
    T: int = 12000,
    burn_in: int = 2000,
    n_paths: int = 40,
    seed: int = 42,
) -> float:
    """Monte Carlo verification of realized Var(x_t)."""
    rng = np.random.default_rng(seed)
    Q_tot = (S_naive - A_PARAM) / KAPPA_PARAM
    q_flow = [(1.0 - gamma) * Q_tot * alpha for alpha in ALPHA_FLOW]
    q_hold = [gamma * Q_tot * beta for beta in BETA_HOLD]
    A, b = build_state_space(
        a=A_PARAM,
        kappa=KAPPA_PARAM,
        r_flow=R_FLOW,
        q_flow=q_flow,
        lam_hold=LAM_HOLD,
        q_hold=q_hold,
        mode=mode,
        r_hold_ema=R_HOLD_EMA,
    )
    n = A.shape[0]
    vars_list = []
    for _ in range(n_paths):
        z = np.zeros(n, dtype=float)
        xs = np.empty(T - burn_in, dtype=float)
        eps = rng.normal(0.0, SIGMA_EPS, size=T)
        for t in range(T):
            z = A @ z + b * eps[t]
            if not np.isfinite(z[0]) or abs(z[0]) > 1e12:
                return float("inf")
            if t >= burn_in:
                xs[t - burn_in] = z[0]
        vars_list.append(float(np.var(xs)))
    return float(np.mean(vars_list))


def find_critical_S(gamma: float, mode: str, s_lo: float = 0.5, s_hi: float = 12.0) -> Dict[str, object]:
    """Find exact S_naive where rho(A_gamma) = 1 via grid bracket + brentq."""
    grid = np.linspace(s_lo, s_hi, 1151)
    rhos = np.array([evaluate_point(gamma, s, mode)["rho"] for s in grid])
    idx = np.where(rhos >= 1.0)[0]
    if len(idx) == 0:
        return {"S_crit": float("inf"), "S_dc_crit": float("inf"), "instability_type": "none"}

    i_cross = int(idx[0])
    if i_cross == 0:
        s_crit = float(grid[0])
    else:
        s_crit = float(
            brentq(
                lambda s: evaluate_point(gamma, s, mode)["rho"] - 1.0,
                float(grid[i_cross - 1]),
                float(grid[i_cross]),
                xtol=1e-9,
            )
        )

    # Inspect slightly above s_crit to classify root crossing
    probe = evaluate_point(gamma, s_crit + 1e-4, mode)
    re, im = probe["dom_eig_real"], probe["dom_eig_imag"]
    if abs(im) > 1e-4:
        inst_type = "complex_oscillatory"
    elif re > 0:
        inst_type = "dc_z_plus1"
    else:
        inst_type = "nyquist_z_minus1"

    s_dc_crit = A_PARAM + (1.0 - gamma) * (s_crit - A_PARAM)
    s_dc1_naive = A_PARAM + (1.0 - A_PARAM) / (1.0 - gamma) if gamma < 1.0 else float("inf")

    return {
        "S_crit": s_crit,
        "S_dc_crit": float(s_dc_crit),
        "S_naive_where_S_dc_eq_1": float(s_dc1_naive),
        "dom_eig_at_crit": [float(re), float(im)],
        "instability_type": inst_type,
        "conservatism_gap_width": float(max(0.0, s_crit - 1.0)),
        "blind_spot_width_S_naive": float(max(0.0, s_dc1_naive - s_crit)),
        "blind_spot_width_S_dc": float(max(0.0, 1.0 - s_dc_crit)),
    }


def main() -> None:
    S_grid = np.round(np.linspace(0.40, 4.00, 361), 4)
    S_rep = [0.80, 1.00, 1.25, 1.50, 2.00, 2.50, 3.00, 3.50]
    modes = ["direct_contrarian", "ema_trend"]

    results: Dict[str, object] = {
        "config": {
            "a": A_PARAM,
            "kappa": KAPPA_PARAM,
            "sigma_eps": SIGMA_EPS,
            "gammas": GAMMAS,
            "r_flow": R_FLOW,
            "alpha_flow": ALPHA_FLOW,
            "lam_hold": LAM_HOLD,
            "r_hold_ema": R_HOLD_EMA,
            "beta_hold": BETA_HOLD,
            "S_grid_range": [float(S_grid[0]), float(S_grid[-1]), len(S_grid)],
        },
        "modes": {},
    }

    for mode in modes:
        boundaries = {}
        mismatch_rates = {}
        rep_table = []

        for gamma in GAMMAS:
            crit = find_critical_S(gamma, mode)
            boundaries[f"{gamma:.2f}"] = crit

            pts = [evaluate_point(gamma, float(s), mode) for s in S_grid]
            n_total = len(pts)
            # False alarm: naive S > 1 but true system is stable (rho < 1)
            n_false_alarm = sum(1 for p in pts if p["S_naive"] > 1.0 and p["stable"])
            # False safety (for DC budget): S_dc < 1 but true system is unstable (rho >= 1)
            n_false_safety_dc = sum(1 for p in pts if p["S_dc"] < 1.0 and not p["stable"])
            # Conditional false-alarm rate among S_naive > 1
            n_naive_gt1 = sum(1 for p in pts if p["S_naive"] > 1.0)
            # Conditional false-safety rate among S_dc < 1
            n_dc_lt1 = sum(1 for p in pts if p["S_dc"] < 1.0)

            mismatch_rates[f"{gamma:.2f}"] = {
                "false_alarm_uncond": n_false_alarm / n_total,
                "false_alarm_cond_S_naive_gt_1": (n_false_alarm / n_naive_gt1) if n_naive_gt1 else 0.0,
                "false_safety_dc_uncond": n_false_safety_dc / n_total,
                "false_safety_dc_cond_S_dc_lt_1": (n_false_safety_dc / n_dc_lt1) if n_dc_lt1 else 0.0,
            }

            for s in S_rep:
                ev = evaluate_point(gamma, s, mode)
                mc_var = simulate_mc_var(gamma, s, mode)
                ev["var_x_mc"] = mc_var
                rep_table.append(ev)

        results["modes"][mode] = {
            "boundaries": boundaries,
            "mismatch_rates_on_S_grid": mismatch_rates,
            "representative_grid": rep_table,
        }

    out_path = os.path.join(os.path.dirname(__file__), "results_sec3_holding_boundary.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)

    print(f"Saved results to {out_path}\n")
    for mode in modes:
        print(f"=== MODE: {mode} ===")
        print(
            f"{'gamma':>6} | {'S_crit':>7} | {'S_DC_crit':>9} | {'S_DC=1':>7} | "
            f"{'Gap(FA)':>8} | {'Blind(FS)':>9} | {'FA_rate(S>1)':>12} | {'Root_type':<20}"
        )
        print("-" * 98)
        for gamma in GAMMAS:
            b = results["modes"][mode]["boundaries"][f"{gamma:.2f}"]
            m = results["modes"][mode]["mismatch_rates_on_S_grid"][f"{gamma:.2f}"]
            print(
                f"{gamma:6.2f} | {b['S_crit']:7.4f} | {b['S_dc_crit']:9.4f} | "
                f"{b['S_naive_where_S_dc_eq_1']:7.4f} | {b['conservatism_gap_width']:8.4f} | "
                f"{b['blind_spot_width_S_naive']:9.4f} | {m['false_alarm_cond_S_naive_gt_1']:12.4f} | "
                f"{b['instability_type']:<20}"
            )
        print()


if __name__ == "__main__":
    main()
