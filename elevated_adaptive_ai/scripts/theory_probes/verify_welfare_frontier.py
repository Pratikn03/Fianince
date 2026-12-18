#!/usr/bin/env python3
"""Verify Proposition `prop:welfare_frontier` (Explicit Social-Welfare Frontier
& Three-Regime Triple Point) symbolically in SymPy and numerically in NumPy/Fraction."""

from fractions import Fraction
import numpy as np
import sympy as sp

TOL = 1e-12


def verify_symbolic() -> None:
    omega_v, sig_eps2, c_d, u, u_star = sp.symbols(
        "omega_v sig_eps2 c_d u u_star", positive=True
    )
    L_sm_A, L_EN, L_aud_0, Delta_L_wake, p_aud_star = sp.symbols(
        "L_sm_A L_EN L_aud_0 Delta_L_wake p_aud_star", real=True
    )
    q_B, c_aud = sp.symbols("q_B c_aud", real=True)

    # Part (i): Optimal cut excess-loss identity
    L_u = omega_v * sig_eps2 / u**2 + c_d * u
    L_us = omega_v * sig_eps2 / u_star**2 + c_d * u_star
    # FOC: c_d * u_star^3 = 2 * omega_v * sig_eps2  =>  sig_eps2 = c_d * u_star^3 / (2 * omega_v)
    lhs_i = sp.simplify(2 * u**2 * u_star**2 * (L_u - L_us))
    rhs_i = c_d * u_star**2 * (u - u_star) ** 2 * (2 * u + u_star)
    diff_i = sp.simplify((lhs_i - rhs_i).subs(omega_v * sig_eps2, c_d * u_star**3 / 2))
    assert diff_i == 0, f"Part (i) identity failed: {diff_i}"

    # Direct form without u_star^2 factor
    lhs_i_direct = sp.simplify(2 * u**2 * (L_u - L_us))
    rhs_i_direct = c_d * (u - u_star) ** 2 * (2 * u + u_star)
    diff_i_direct = sp.simplify(
        (lhs_i_direct - rhs_i_direct).subs(omega_v * sig_eps2, c_d * u_star**3 / 2)
    )
    assert diff_i_direct == 0, f"Part (i) direct identity failed: {diff_i_direct}"

    # Part (ii): W_sm - W_EN = (q_B - q_B_star) * Delta_L_wake
    q_B_star = (L_EN - L_sm_A) / Delta_L_wake
    W_sm = L_sm_A + q_B * Delta_L_wake
    diff_ii = sp.simplify((W_sm - L_EN) - (q_B - q_B_star) * Delta_L_wake)
    assert diff_ii == 0, f"Part (ii) identity failed: {diff_ii}"

    # Part (iii): W_EN - W_aud = (c_aud_EN - c_aud) * p_aud_star
    c_aud_EN = (L_EN - L_aud_0) / p_aud_star
    W_aud = L_aud_0 + c_aud * p_aud_star
    diff_iii = sp.simplify((L_EN - W_aud) - (c_aud_EN - c_aud) * p_aud_star)
    assert diff_iii == 0, f"Part (iii) identity failed: {diff_iii}"

    # Part (iv): Three-regime triple point c_aud_sm(q_B_star) = c_aud_EN
    c_aud_sm = (W_sm - L_aud_0) / p_aud_star
    diff_iv = sp.simplify(c_aud_sm.subs(q_B, q_B_star) - c_aud_EN)
    assert diff_iv == 0, f"Part (iv) triple-point identity failed: {diff_iv}"

    print("[PASS] SymPy symbolic verification: all 4 parts identically zero.")


def verify_numerical() -> None:
    # Part (i) numerical check across a grid of parameters
    omega_v_val = 1.0
    sig_eps2_val = 0.25
    c_d_val = 0.8
    u_star_val = (2.0 * omega_v_val * sig_eps2_val / c_d_val) ** (1.0 / 3.0)
    u_grid = np.array([0.25, 0.5, u_star_val, 1.0, 1.75, 3.0])
    L_u = omega_v_val * sig_eps2_val / u_grid**2 + c_d_val * u_grid
    L_us = omega_v_val * sig_eps2_val / u_star_val**2 + c_d_val * u_star_val
    lhs = 2.0 * (u_grid**2) * (L_u - L_us)
    rhs = c_d_val * ((u_grid - u_star_val) ** 2) * (2.0 * u_grid + u_star_val)
    max_err_i = float(np.max(np.abs(lhs - rhs)))
    assert max_err_i < TOL, f"Part (i) numerical error too large: {max_err_i}"
    assert np.all(L_u >= L_us - TOL), "Part (i) optimality failed"
    print(f"[PASS] Part (i) excess-loss numerical check: u_star = {u_star_val:.12f}, max_err = {max_err_i:.3e}")

    # Section 6.3 calibration witnesses (exact Fraction + float cross-check)
    V_sm_A = Fraction(12507, 10000)
    V_sm_B = Fraction(22855, 10000)
    V_EN = Fraction(10313, 10000)
    D_sm_A = Fraction(18135, 10000)
    D_EN = Fraction(19310, 10000)

    r_crit = (V_sm_A - V_EN) / (D_EN - D_sm_A)
    expected_r_crit = Fraction(2194, 1175)
    assert r_crit == expected_r_crit, f"r_crit mismatch: {r_crit} != {expected_r_crit}"
    print(f"[PASS] Critical weight ratio: (V_sm_A - V_EN)/(D_EN - D_sm_A) = {r_crit} = {float(r_crit):.12f}")

    # Triple-point wakefulness probability q_B* for omega_d / omega_v in {2, 5, 10}
    expected_q = {
        2: Fraction(3, 199),
        5: Fraction(3681, 10348),
        10: Fraction(2389, 2587),
    }
    for r_int in [2, 5, 10]:
        r = Fraction(r_int, 1)
        q_exact = ((V_EN - V_sm_A) + r * (D_EN - D_sm_A)) / (V_sm_B - V_sm_A)
        assert q_exact == expected_q[r_int], f"q_B* mismatch at r={r_int}: {q_exact}"
        assert Fraction(0) < q_exact < Fraction(1), f"q_B* not interior at r={r_int}"

        # Float cross-check of W_sm(q_B*) == W_EN and c_aud_sm(q_B*) == c_aud_EN
        L_sm_A_f = float(V_sm_A) + r_int * float(D_sm_A)
        L_sm_B_f = float(V_sm_B) + r_int * float(D_sm_A)
        L_EN_f = float(V_EN) + r_int * float(D_EN)
        L_aud_0_f = 0.5
        p_aud_star_f = 0.4
        q_f = float(q_exact)
        W_sm_star = L_sm_A_f + q_f * (L_sm_B_f - L_sm_A_f)
        c_aud_sm_star = (W_sm_star - L_aud_0_f) / p_aud_star_f
        c_aud_EN_f = (L_EN_f - L_aud_0_f) / p_aud_star_f
        err_w = abs(W_sm_star - L_EN_f)
        err_c = abs(c_aud_sm_star - c_aud_EN_f)
        assert err_w < TOL and err_c < TOL
        print(
            f"[PASS] omega_d/omega_v = {r_int:>2d}: q_B* = {q_exact} = {q_f:.12f}, "
            f"|W_sm - W_EN| = {err_w:.3e}, |c_aud_sm - c_aud_EN| = {err_c:.3e}"
        )


if __name__ == "__main__":
    verify_symbolic()
    verify_numerical()
    print("[PASS] All Proposition prop:welfare_frontier checks passed (< 1e-12).")
