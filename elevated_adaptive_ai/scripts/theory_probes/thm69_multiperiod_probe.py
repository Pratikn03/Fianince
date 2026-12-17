#!/usr/bin/env python3
"""
Theorem 6.9 Multi-Period Dealer & Funding/VaR Margin Probe.

Tests whether Theorem 6.9(iii)'s universal elimination of Schur-boundary escape
(Lambda_CARA < 0) survives:
  1. 2-period CARA inventory carry (maximizing E_t[-exp(-A * W_{t+2})]) with
     intertemporal hedging under persistent fundamental news rho_F > 0.
  2. Endogenous Funding / VaR margin constraint:
     A_t = A_0 * (1 + lambda_VaR * Var_t(Delta p_{t+1})).

Distinguishes the 2x2 feedback-inventory spectral radius rho_2x2 from the
exogenous fundamental persistence rho_F, and probes both:
  - Small-sF2 regime where the calm branch reaches the true Schur boundary (rho_2x2 -> 1^-)
  - Standard sF2 > 0 regime where the calm branch hits the liquidity fold.

Saves full diagnostic results to results_thm69_multiperiod.json.
"""
import json
import math
import warnings
from pathlib import Path
import numpy as np
from scipy.linalg import solve_discrete_lyapunov
from scipy.optimize import root

warnings.filterwarnings("ignore", category=RuntimeWarning)
try:
    from scipy.linalg import LinAlgWarning
    warnings.filterwarnings("ignore", category=LinAlgWarning)
except ImportError:
    pass


def eval_state_space(k_I, k_y, k_F, a_bar, r, rho_D, rho_F, w, sF2, sxi2):
    """
    Given pricing coefficients x_t = -k_I * I_t + k_y * y_{t+1} + k_F * dF_t,
    compute perceived (rho_D) and true (rho_F) state-space matrices:
      z_t = [dF_t, I_t, y_{t+1}]^T
      dp_{t+1} = mu^T z_t + sigma^T eps_{t+1}
      z_{t+1} = H z_t + E eps_{t+1}
    """
    denom = 1.0 - k_y
    if abs(denom) < 1e-12:
        return None

    mu_D = np.array([
        ((1.0 + k_F) * rho_D - k_F) / denom,
        k_I * (1.0 - a_bar) / denom,
        (k_I * w + k_y * (r - 1.0)) / denom,
    ])
    sig = np.array([(1.0 + k_F) / denom, k_I / denom])
    H_D = np.array([
        [rho_D, 0.0, 0.0],
        [0.0, a_bar, -w],
        [mu_D[0], mu_D[1], r + mu_D[2]],
    ])
    E_D = np.array([
        [1.0, 0.0],
        [0.0, -1.0],
        [sig[0], sig[1]],
    ])

    mu_T = np.array([
        ((1.0 + k_F) * rho_F - k_F) / denom,
        k_I * (1.0 - a_bar) / denom,
        (k_I * w + k_y * (r - 1.0)) / denom,
    ])
    H_T = np.array([
        [rho_F, 0.0, 0.0],
        [0.0, a_bar, -w],
        [mu_T[0], mu_T[1], r + mu_T[2]],
    ])
    E_T = E_D

    Om_eps = np.diag([sF2, sxi2])
    V_D = float(sig @ Om_eps @ sig)
    return {
        "mu_D": mu_D,
        "sig": sig,
        "H_D": H_D,
        "E_D": E_D,
        "mu_T": mu_T,
        "H_T": H_T,
        "E_T": E_T,
        "Om_eps": Om_eps,
        "V_D": V_D,
    }


def dealer_residual(params, a_bar, r, rho_D, rho_F, w, A0, sF2, sxi2,
                    two_period=True, lam_var=0.0):
    """Exact rational-expectations market-clearing residual for (k_I, k_y, k_F)."""
    k_I, k_y, k_F = params
    if k_y >= 0.999999 or k_y <= -10.0 or k_I <= 0.0:
        return np.array([1e6, 1e6, 1e6])

    ss = eval_state_space(k_I, k_y, k_F, a_bar, r, rho_D, rho_F, w, sF2, sxi2)
    if ss is None:
        return np.array([1e6, 1e6, 1e6])

    mu_D = ss["mu_D"]
    sig = ss["sig"]
    H_D = ss["H_D"]
    E_D = ss["E_D"]
    Om_eps = ss["Om_eps"]
    V_D = ss["V_D"]

    A_eff = A0 * (1.0 + lam_var * V_D)

    if not two_period:
        return mu_D - np.array([0.0, A_eff * V_D, 0.0])

    s = E_D.T @ mu_D
    Om_s = Om_eps @ s
    denom_sm = V_D + float(s @ Om_s)
    if denom_sm <= 1e-18:
        return np.array([1e6, 1e6, 1e6])
    Om_tilde = Om_eps - np.outer(Om_s, Om_s) / denom_sm
    V_tilde = float(sig @ Om_tilde @ sig)
    gamma_H = float(sig @ Om_tilde @ s) / V_D

    return mu_D - gamma_H * (H_D.T @ mu_D) - np.array([0.0, A_eff * V_tilde, 0.0])


def solve_equilibrium(a_bar, r, rho_D, rho_F, w, A0, sF2, sxi2,
                      two_period=True, lam_var=0.0, guess=None):
    """Solve for stationary linear equilibrium (k_I, k_y, k_F)."""
    guesses = []
    if guess is not None:
        guesses.append(np.array(guess, dtype=float))

    kF_1p = rho_D / (1.0 - rho_D)
    disc0 = (1.0 - a_bar) ** 2 - 4.0 * (A0 ** 2) * (sF2 / (1.0 - rho_D) ** 2) * sxi2
    if disc0 > 0:
        kI_1p = ((1.0 - a_bar) - math.sqrt(disc0)) / (2.0 * A0 * sxi2)
    else:
        kI_1p = 0.5 * (1.0 - a_bar) / max(A0 * sxi2, 1e-3)
    ky_1p = min(0.95, max(0.0, kI_1p * w / (1.0 - r)))
    guesses.append(np.array([max(kI_1p, 1e-6), ky_1p, kF_1p]))
    if guess is None:
        guesses.append(np.array([0.05, min(0.5, 0.05 * w / (1.0 - r)), kF_1p]))

    best_sol = None
    for g in guesses:
        sol = root(
            dealer_residual,
            g,
            args=(a_bar, r, rho_D, rho_F, w, A0, sF2, sxi2, two_period, lam_var),
            method="hybr",
            tol=1e-11,
        )
        if sol.success and np.linalg.norm(sol.fun, ord=np.inf) < 1e-8:
            k_I, k_y, k_F = sol.x
            if k_I > 0 and k_y < 1.0:
                best_sol = sol.x
                break

    if best_sol is None:
        return None

    k_I, k_y, k_F = best_sol
    ss = eval_state_space(k_I, k_y, k_F, a_bar, r, rho_D, rho_F, w, sF2, sxi2)
    H_T = ss["H_T"]
    E_T = ss["E_T"]
    mu_T = ss["mu_T"]
    Om_eps = ss["Om_eps"]

    # Separate 2x2 feedback-inventory spectral radius from exogenous rho_F
    rho_2x2 = float(np.max(np.abs(np.linalg.eigvals(H_T[1:, 1:]))))
    rho_H_T = max(rho_F, rho_2x2)

    R_r = None
    if rho_H_T < 1.0 - 1e-9:
        Om_z = E_T @ Om_eps @ E_T.T
        S = solve_discrete_lyapunov(H_T, Om_z)
        if S[2, 2] > 1e-18:
            R_r = float(mu_T @ (H_T @ S)[:, 2]) / float(S[2, 2])

    s = ss["E_D"].T @ ss["mu_D"]
    Om_s = Om_eps @ s
    V_D = ss["V_D"]
    Om_tilde = Om_eps - np.outer(Om_s, Om_s) / (V_D + float(s @ Om_s))
    V_tilde = float(ss["sig"] @ Om_tilde @ ss["sig"])
    gamma_H = float(ss["sig"] @ Om_tilde @ s) / V_D

    return {
        "k_I": float(k_I),
        "k_y": float(k_y),
        "k_F": float(k_F),
        "V_D": float(V_D),
        "V_tilde": float(V_tilde),
        "gamma_H": float(gamma_H),
        "A_eff": float(A0 * (1.0 + lam_var * V_D)),
        "rho_2x2": rho_2x2,
        "rho_H_T": rho_H_T,
        "R_r": R_r,
    }


def sweep_feedback_branch(a_bar, r, rho_D, rho_F, A0, sF2, sxi2,
                          two_period=True, lam_var=0.0, n_steps=35):
    """
    Continuation sweep in w from 0 upward until either:
      - liquidity_fold (calm & fragile branches collide), or
      - schur_boundary (rho_2x2 -> 1^-).
    """
    eq0 = solve_equilibrium(a_bar, r, rho_D, rho_F, 0.0, A0, sF2, sxi2,
                            two_period=two_period, lam_var=lam_var)
    if eq0 is None or eq0["rho_2x2"] >= 1.0:
        return {"status": "no_w0_eq", "trajectory": []}

    B_max_1p = (1.0 - a_bar * r) / (2.0 - a_bar - r)
    w_est_max = B_max_1p * (1.0 - r) / max(eq0["k_I"], 1e-6)
    dw = w_est_max / n_steps

    traj = [{"w": 0.0, **eq0}]
    w_curr = 0.0
    guess = [eq0["k_I"], eq0["k_y"], eq0["k_F"]]
    end_reason = "max_steps"

    for _ in range(n_steps * 4):
        if dw < 1e-7 * max(1.0, w_curr):
            end_reason = "fold_or_boundary_resolved"
            break
        w_next = w_curr + dw
        eq = solve_equilibrium(a_bar, r, rho_D, rho_F, w_next, A0, sF2, sxi2,
                               two_period=two_period, lam_var=lam_var, guess=guess)
        if eq is None or eq["rho_2x2"] >= 1.0 - 1e-6:
            dw *= 0.5
            continue
        w_curr = w_next
        guess = [eq["k_I"], eq["k_y"], eq["k_F"]]
        traj.append({"w": float(w_curr), **eq})
        if eq["rho_2x2"] > 1.0 - 1e-4:
            end_reason = "schur_boundary"
            break

    last = traj[-1]
    if last["rho_2x2"] > 0.99:
        end_reason = "schur_boundary"
    elif end_reason == "fold_or_boundary_resolved":
        end_reason = "liquidity_fold"

    return {
        "status": end_reason,
        "w_max": last["w"],
        "rho_2x2_max": last["rho_2x2"],
        "R_r_at_0": traj[0]["R_r"],
        "R_r_at_end": last["R_r"],
        "trajectory": traj,
    }


def solve_given_ky(a_bar, r, rho_D, rho_F, k_y, A0, sF2, sxi2,
                   two_period=True, lam_var=0.0, guess=None):
    """
    Parameterize the equilibrium by k_y in [0, 1) and solve for (k_I, w, k_F).
    This traces past the w-fold (B_M = 1/2) all the way to the Schur boundary rho_2x2 -> 1^-.
    """
    def res_ky(p):
        k_I, w_val, k_F = p
        if k_I <= 0.0 or w_val < -1e-9:
            return np.array([1e6, 1e6, 1e6])
        return dealer_residual((k_I, k_y, k_F), a_bar, r, rho_D, rho_F, w_val, A0, sF2, sxi2,
                               two_period=two_period, lam_var=lam_var)

    guesses = []
    if guess is not None:
        guesses.append(np.array(guess, dtype=float))
    kF_1p = rho_D / (1.0 - rho_D)
    # 1-period root at fixed k_y = B_M
    disc = (1.0 - a_bar) ** 2 * (1.0 - k_y) ** 2 - 4.0 * (A0 ** 2) * (sF2 / (1.0 - rho_D) ** 2) * sxi2
    if disc > 0:
        kI_1p = ((1.0 - a_bar) * (1.0 - k_y) - math.sqrt(disc)) / (2.0 * A0 * sxi2)
        if kI_1p <= 1e-8:
            kI_1p = ((1.0 - a_bar) * (1.0 - k_y) + math.sqrt(disc)) / (2.0 * A0 * sxi2)
    else:
        kI_1p = 0.05
    w_1p = k_y * (1.0 - r) / max(kI_1p, 1e-6)
    guesses.append(np.array([max(kI_1p, 1e-6), max(w_1p, 0.0), kF_1p]))

    best_sol = None
    for g in guesses:
        sol = root(res_ky, g, method="hybr", tol=1e-11)
        if sol.success and np.linalg.norm(sol.fun, ord=np.inf) < 1e-8:
            if sol.x[0] > 0 and sol.x[1] >= 0:
                best_sol = sol.x
                break
    if best_sol is None:
        return None

    k_I, w_val, k_F = best_sol
    ss = eval_state_space(k_I, k_y, k_F, a_bar, r, rho_D, rho_F, w_val, sF2, sxi2)
    H_T = ss["H_T"]
    E_T = ss["E_T"]
    mu_T = ss["mu_T"]
    Om_eps = ss["Om_eps"]
    rho_2x2 = float(np.max(np.abs(np.linalg.eigvals(H_T[1:, 1:]))))
    rho_H_T = max(rho_F, rho_2x2)

    R_r = None
    if rho_H_T < 1.0 - 1e-9:
        Om_z = E_T @ Om_eps @ E_T.T
        S = solve_discrete_lyapunov(H_T, Om_z)
        if S[2, 2] > 1e-18:
            R_r = float(mu_T @ (H_T @ S)[:, 2]) / float(S[2, 2])

    s = ss["E_D"].T @ ss["mu_D"]
    Om_s = Om_eps @ s
    V_D = ss["V_D"]
    Om_tilde = Om_eps - np.outer(Om_s, Om_s) / (V_D + float(s @ Om_s))
    gamma_H = float(ss["sig"] @ Om_tilde @ s) / V_D

    return {
        "k_I": float(k_I),
        "k_y": float(k_y),
        "w": float(w_val),
        "k_F": float(k_F),
        "V_D": float(V_D),
        "gamma_H": float(gamma_H),
        "rho_2x2": rho_2x2,
        "R_r": R_r,
    }


def trace_to_schur_via_ky(a_bar, r, rho_D, rho_F, A0, sF2, sxi2, two_period=True, lam_var=0.0):
    """Walk k_y upward until rho_2x2 -> 1^- (Schur boundary)."""
    B_max_1p = (1.0 - a_bar * r) / (2.0 - a_bar - r)
    ky_grid = np.linspace(0.05, min(0.995, B_max_1p + 0.05), 40)
    last_good = None
    guess = None
    for ky in ky_grid:
        eq = solve_given_ky(a_bar, r, rho_D, rho_F, float(ky), A0, sF2, sxi2,
                            two_period=two_period, lam_var=lam_var, guess=guess)
        if eq is None or eq["rho_2x2"] >= 1.0 - 1e-7:
            break
        last_good = eq
        guess = [eq["k_I"], eq["w"], eq["k_F"]]

    if last_good is None:
        return None

    # Refine right up to rho_2x2 -> 1^- by bisection on k_y
    lo = last_good["k_y"]
    hi = min(0.9999, lo + 0.05)
    for _ in range(25):
        mid = 0.5 * (lo + hi)
        eq = solve_given_ky(a_bar, r, rho_D, rho_F, mid, A0, sF2, sxi2,
                            two_period=two_period, lam_var=lam_var, guess=guess)
        if eq is None or eq["rho_2x2"] >= 1.0 - 1e-6:
            hi = mid
        else:
            lo = mid
            last_good = eq
            guess = [eq["k_I"], eq["w"], eq["k_F"]]
    return last_good


def main():
    print("=== Theorem 6.9 Multi-Period & VaR-Margin Probe ===")

    # 1. Sanity check: 1-period limit via k_y continuation reaches rho_2x2 -> 1^-
    a_bar, r, rho_F, rho_D = 0.35, 0.4, 0.7, 0.3
    A0, sF2, sxi2 = 0.05, 0.05, 1.0
    res_1p_ky = trace_to_schur_via_ky(a_bar, r, rho_D, rho_F, A0, sF2, sxi2, two_period=False)
    lam_1p_exact = (a_bar ** 2 + a_bar * r - 2.0) / 2.0
    print(f"[Sanity 1-period k_y-trace] rho_2x2_max={res_1p_ky['rho_2x2']:.6f}, "
          f"R_r_end={res_1p_ky['R_r']:.6f}, exact_Lambda_CARA={lam_1p_exact:.6f}")

    # 2. True Schur-Boundary Probe for 2-period CARA via k_y continuation
    schur_probe = []
    positive_schur_escapes = []
    for ab in [0.1, 0.35, 0.6, 0.85, 0.94]:
        for rv in [0.0, 0.4, 0.8, 0.92]:
            lam_1p = (ab ** 2 + ab * rv - 2.0) / 2.0
            for rF in [0.3, 0.7, 0.9]:
                for rD in [0.0, 0.5 * rF, rF]:
                    for Av in [0.02, 0.1]:
                        for sf2 in [0.0, 0.05]:
                            eq_end = trace_to_schur_via_ky(
                                ab, rv, rD, rF, Av, sf2, 1.0,
                                two_period=True, lam_var=0.0
                            )
                            if eq_end is None:
                                continue
                            rec = {
                                "a_bar": ab,
                                "r": rv,
                                "rho_F": rF,
                                "rho_D": rD,
                                "A": Av,
                                "sF2": sf2,
                                "k_y_end": eq_end["k_y"],
                                "w_end": eq_end["w"],
                                "rho_2x2_max": eq_end["rho_2x2"],
                                "R_r_at_end": eq_end["R_r"],
                                "Lambda_1p_exact": lam_1p,
                                "shift": (eq_end["R_r"] - lam_1p) if eq_end["R_r"] is not None else None,
                                "gamma_H_end": eq_end["gamma_H"],
                            }
                            schur_probe.append(rec)
                            if eq_end["rho_2x2"] > 0.99 and eq_end["R_r"] is not None and eq_end["R_r"] > 0.0:
                                positive_schur_escapes.append(rec)

    reached = [c for c in schur_probe if c["rho_2x2_max"] > 0.99 and c["R_r_at_end"] is not None]
    print(f"[2-Period Schur Probe (k_y-trace)] total={len(schur_probe)}, "
          f"reached_schur(rho_2x2>0.99)={len(reached)}, "
          f"positive_escapes={len(positive_schur_escapes)}")
    if reached:
        shifts = [c["shift"] for c in reached]
        max_R = max(c["R_r_at_end"] for c in reached)
        min_R = min(c["R_r_at_end"] for c in reached)
        print(f"  R_r at 2x2 Schur boundary: [{min_R:.6f}, {max_R:.6f}]")
        print(f"  Shift vs 1p Lambda_CARA: [{min(shifts):.6f}, {max(shifts):.6f}]")

    # 3. Standard sF2 > 0 Grid (Calm Principal Branch w-sweep: Liquidity-Fold vs Schur)
    std_probe = []
    for ab in [0.1, 0.35, 0.6, 0.85]:
        for rv in [0.0, 0.4, 0.8]:
            for rF in [0.3, 0.7]:
                for rD in [0.0, rF]:
                    for Av in [0.01, 0.05, 0.2]:
                        for sf2 in [0.25, 1.0]:
                            res = sweep_feedback_branch(
                                ab, rv, rD, rF, Av, sf2, 1.0,
                                two_period=True, lam_var=0.0, n_steps=25
                            )
                            if res["status"] == "no_w0_eq":
                                continue
                            std_probe.append({
                                "a_bar": ab, "r": rv, "rho_F": rF, "rho_D": rD,
                                "A": Av, "sF2": sf2, "status": res["status"],
                                "w_max": res["w_max"], "rho_2x2_max": res["rho_2x2_max"],
                                "R_r_at_0": res["R_r_at_0"], "R_r_at_end": res["R_r_at_end"],
                            })

    std_schur = [c for c in std_probe if c["rho_2x2_max"] > 0.99]
    print(f"[2-Period Calm Branch (sF2>=0.25)] total={len(std_probe)}, "
          f"reached_schur={len(std_schur)}, hit_liquidity_fold={len(std_probe)-len(std_schur)}")

    # 4. Funding / VaR Margin Constraint Probe: A_t = A_0 * (1 + lam_var * V_t)
    var_results = []
    lam_vars = [0.0, 0.1, 0.5, 1.0, 2.5, 5.0]
    var_configs = [
        {"a_bar": 0.35, "r": 0.4, "rho_F": 0.7, "rho_D": 0.0, "A0": 0.05, "sF2": 1.0, "sxi2": 1.0},
        {"a_bar": 0.60, "r": 0.8, "rho_F": 0.85, "rho_D": 0.3, "A0": 0.03, "sF2": 1.0, "sxi2": 1.0},
        {"a_bar": 0.35, "r": 0.4, "rho_F": 0.7, "rho_D": 0.3, "A0": 0.05, "sF2": 1e-5, "sxi2": 1.0},
    ]
    for cfg in var_configs:
        lam_1p = (cfg["a_bar"] ** 2 + cfg["a_bar"] * cfg["r"] - 2.0) / 2.0
        for two_p in [False, True]:
            for lv in lam_vars:
                res = sweep_feedback_branch(
                    cfg["a_bar"], cfg["r"], cfg["rho_D"], cfg["rho_F"],
                    cfg["A0"], cfg["sF2"], cfg["sxi2"],
                    two_period=two_p, lam_var=lv, n_steps=50
                )
                if res["status"] == "no_w0_eq":
                    var_results.append({**cfg, "two_period": two_p, "lam_var": lv, "status": "no_w0_eq"})
                else:
                    last = res["trajectory"][-1]
                    var_results.append({
                        **cfg,
                        "two_period": two_p,
                        "lam_var": lv,
                        "status": res["status"],
                        "w_fold_or_max": res["w_max"],
                        "k_y_end": last["k_y"],
                        "k_I_end": last["k_I"],
                        "V_D_end": last["V_D"],
                        "A_eff_end": last["A_eff"],
                        "rho_2x2_max": res["rho_2x2_max"],
                        "R_r_at_0": res["R_r_at_0"],
                        "R_r_at_end": res["R_r_at_end"],
                        "Lambda_1p_exact": lam_1p,
                    })

    print("\n[VaR Margin Probe (Config 1: sF2=1.0, rho_D=0.0)]")
    for row in var_results:
        if row["sF2"] == 1.0 and row["a_bar"] == 0.35 and row["status"] != "no_w0_eq":
            print(f"  2p={str(row['two_period']):5s} lam_VaR={row['lam_var']:4.1f} -> "
                  f"status={row['status']:14s} w_max={row['w_fold_or_max']:7.4f} "
                  f"rho_2x2={row['rho_2x2_max']:.4f} R_r_end={row['R_r_at_end']:+.4f} "
                  f"A_eff={row['A_eff_end']:.4f}")

    print("\n[VaR Margin Probe (Config 3: sF2=1e-5, rho_D=0.3)]")
    for row in var_results:
        if row["sF2"] == 1e-5 and row["status"] != "no_w0_eq":
            print(f"  2p={str(row['two_period']):5s} lam_VaR={row['lam_var']:4.1f} -> "
                  f"status={row['status']:14s} w_max={row['w_fold_or_max']:7.4f} "
                  f"rho_2x2={row['rho_2x2_max']:.4f} R_r_end={row['R_r_at_end']:+.4f} "
                  f"A_eff={row['A_eff_end']:.4f}")

    out_path = Path(__file__).resolve().parent / "results_thm69_multiperiod.json"
    output = {
        "sanity_1p": {
            "rho_2x2_max": res_1p_ky["rho_2x2"],
            "R_r_at_end": res_1p_ky["R_r"],
            "Lambda_1p_exact": lam_1p_exact,
        },
        "two_period_schur_probe_summary": {
            "total": len(schur_probe),
            "reached_schur_count": len(reached),
            "positive_escapes_count": len(positive_schur_escapes),
            "max_R_r_at_schur": max((c["R_r_at_end"] for c in reached), default=None),
            "min_R_r_at_schur": min((c["R_r_at_end"] for c in reached), default=None),
            "max_shift_vs_1p": max((c["shift"] for c in reached), default=None),
            "min_shift_vs_1p": min((c["shift"] for c in reached), default=None),
        },
        "two_period_standard_sF2_summary": {
            "total": len(std_probe),
            "reached_schur_count": len(std_schur),
            "hit_liquidity_fold_count": len(std_probe) - len(std_schur),
        },
        "positive_schur_escapes": positive_schur_escapes,
        "schur_probe_sample": reached[:20],
        "var_margin_results": var_results,
    }
    with open(out_path, "w") as f:
        json.dump(output, f, indent=2)
    print(f"\nSaved results to {out_path}")


if __name__ == "__main__":
    main()
