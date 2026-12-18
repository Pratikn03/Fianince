#!/usr/bin/env python3
"""
Symbolic (SymPy) and numerical (NumPy) verification of Proposition
`prop:cross_venue_migration` (Cross-Venue Fragmentation Threshold and
Coordinated Fee Floor) for Paper 1 v33.
"""
import numpy as np
import sympy as sp


def verify_symbolic():
    wA, wB, gamma, C1, C2, c1, c2, V1, V2, mu2, w1_pre, c_mig, tau_lin, tau_quad, tau_linB = (
        sp.symbols(
            "wA wB gamma C1 C2 c1 c2 V1 V2 mu2 w1_pre c_mig tau_lin tau_quad tau_linB",
            real=True,
        )
    )

    # 1. Variance-consistent impact identity
    lhs_imp = (wA + gamma * wB) ** 2 + (1 - gamma**2) * wB**2
    rhs_imp = wA**2 + 2 * gamma * wA * wB + wB**2
    assert sp.simplify(lhs_imp - rhs_imp) == 0, "variance_consistent_impact_identity failed"
    assert sp.simplify(lhs_imp.subs(wA, 0) - wB**2) == 0, "wA=0 impact identity failed"

    # 2. Two-venue profit and leakage closed-form identity (wA = 0, tau_linB = 0)
    profit_wA0 = (
        gamma * wB * C2
        - sp.Rational(1, 2) * c2 * V2 * ((gamma * wB) ** 2 + (1 - gamma**2) * wB**2)
        - c_mig * mu2 * wB
    )
    wB_star = (gamma * C2 - c_mig * mu2) / (c2 * V2)
    profit_star = sp.simplify(profit_wA0.subs(wB, wB_star))
    cleared = sp.simplify(2 * c2 * V2 * profit_star - (gamma * C2 - c_mig * mu2) ** 2)
    assert cleared == 0, "leakage_closed_form_profit failed"

    # Confirm FOC w.r.t. wB vanishes identically at wB_star
    foc_wB = sp.diff(profit_wA0, wB).subs(wB, wB_star)
    assert sp.simplify(foc_wB) == 0, "FOC w.r.t. wB nonzero at wB_star"

    # 3. Upper-boundary derivative cancellation
    d_upper = (C1 - c1 * (wA + gamma * wB) * V1).subs(
        {C1: c1 * w1_pre * V1, wA: w1_pre - gamma * wB}
    )
    assert sp.simplify(d_upper) == 0, "upper_boundary_cancellation failed"

    # 4. Deadband algebraic decomposition (non-negative residual form for wA >= 0, wB >= 0)
    profit_pp = (
        (wA + gamma * wB) * C2
        - sp.Rational(1, 2) * c2 * V2 * ((wA + gamma * wB) ** 2 + (1 - gamma**2) * wB**2)
        - tau_lin * mu2 * wA
        - (c_mig + tau_linB) * mu2 * wB
        - sp.Rational(1, 2) * tau_quad * V2 * wA**2
    )
    decomp_pp = (
        -wA * (tau_lin * mu2 - C2)
        - wB * ((c_mig + tau_linB) * mu2 - gamma * C2)
        - sp.Rational(1, 2) * c2 * V2 * ((wA + gamma * wB) ** 2 + (1 - gamma**2) * wB**2)
        - sp.Rational(1, 2) * tau_quad * V2 * wA**2
    )
    assert sp.simplify(profit_pp - decomp_pp) == 0, "deadband decomposition failed"

    print("[PASS] All 4 SymPy symbolic identities verified identically.")


def verify_numerical():
    tol = 1e-12
    tau_star = 0.2451

    # Witness 1: Survival (gamma = 0.8, c_mig = 0.22)
    gamma_s = 0.8
    c_mig_s = 0.22
    gap_s = c_mig_s - gamma_s * tau_star
    assert gap_s > 0 and abs(gap_s - 0.02392) < tol, f"survival witness failed: {gap_s}"
    print(f"[PASS] Survival witness: c_mig={c_mig_s:.4f} > gamma*tau_star={gamma_s * tau_star:.5f} (margin={gap_s:.5f})")

    # Witness 2: Unilateral breach (gamma = 0.5, c_mig = 0.05)
    gamma_b = 0.5
    c_mig_b = 0.05
    breach = gamma_b * tau_star - c_mig_b
    assert breach > 0 and abs(breach - 0.07255) < tol, f"breach witness failed: {breach}"
    print(f"[PASS] Unilateral breach witness: c_mig={c_mig_b:.4f} < gamma*tau_star={gamma_b * tau_star:.5f} (gap={breach:.5f})")

    # Witness 3: Coordinated floor restoration (tau_linB = 0.08)
    tau_linB = 0.08
    floor_margin = tau_linB - breach
    assert floor_margin > 0 and abs(floor_margin - 0.00745) < tol, f"floor witness failed: {floor_margin}"
    print(f"[PASS] Coordinated floor witness: tau_linB={tau_linB:.4f} > gamma*tau_star-c_mig={breach:.5f} (margin={floor_margin:.5f})")

    # Numerical check of variance-consistent impact & closed-form leakage profit
    rng = np.random.default_rng(42)
    for _ in range(5):
        wA_v = rng.uniform(-2.0, 2.0)
        wB_v = rng.uniform(-2.0, 2.0)
        gam_v = rng.uniform(-1.0, 1.0)
        lhs = (wA_v + gam_v * wB_v) ** 2 + (1.0 - gam_v**2) * wB_v**2
        rhs = wA_v**2 + 2.0 * gam_v * wA_v * wB_v + wB_v**2
        assert abs(lhs - rhs) < tol

    # Closed-form leakage profit check at breach parameters
    C2_v, c2_v, V2_v, mu2_v = tau_star, 1.25, 0.40, 1.0
    wB_opt = (gamma_b * C2_v - c_mig_b * mu2_v) / (c2_v * V2_v)
    profit_num = (
        gamma_b * wB_opt * C2_v
        - 0.5 * c2_v * V2_v * ((gamma_b * wB_opt) ** 2 + (1.0 - gamma_b**2) * wB_opt**2)
        - c_mig_b * mu2_v * wB_opt
    )
    cleared_err = abs(2.0 * c2_v * V2_v * profit_num - (gamma_b * C2_v - c_mig_b * mu2_v) ** 2)
    assert cleared_err < tol, f"closed-form profit error too large: {cleared_err}"
    print(f"[PASS] Leakage closed-form numerical check: err={cleared_err:.2e} (< 1e-12)")

    # Deadband check across random grid under survival parameters
    tau_lin_s = tau_star
    tau_quad_s = 0.05
    w_grid = np.linspace(-2.0, 2.0, 21)
    max_profit = -np.inf
    for wA_v in w_grid:
        for wB_v in w_grid:
            p = (
                (wA_v + gamma_s * wB_v) * C2_v
                - 0.5 * c2_v * V2_v * ((wA_v + gamma_s * wB_v) ** 2 + (1.0 - gamma_s**2) * wB_v**2)
                - tau_lin_s * mu2_v * abs(wA_v)
                - c_mig_s * mu2_v * abs(wB_v)
                - 0.5 * tau_quad_s * V2_v * wA_v**2
            )
            if p > max_profit:
                max_profit = p
    assert max_profit <= tol, f"deadband violated: max_profit={max_profit}"
    print(f"[PASS] Deadband survival grid check: max_profit={max_profit:.2e} (<= 0)")

    # Deadband check under coordinated floor restoration
    max_profit_floor = -np.inf
    for wA_v in w_grid:
        for wB_v in w_grid:
            p = (
                (wA_v + gamma_b * wB_v) * C2_v
                - 0.5 * c2_v * V2_v * ((wA_v + gamma_b * wB_v) ** 2 + (1.0 - gamma_b**2) * wB_v**2)
                - tau_lin_s * mu2_v * abs(wA_v)
                - (c_mig_b + tau_linB) * mu2_v * abs(wB_v)
                - 0.5 * tau_quad_s * V2_v * wA_v**2
            )
            if p > max_profit_floor:
                max_profit_floor = p
    assert max_profit_floor <= tol, f"coordinated floor deadband violated: {max_profit_floor}"
    print(f"[PASS] Coordinated floor grid check: max_profit={max_profit_floor:.2e} (<= 0)")


if __name__ == "__main__":
    verify_symbolic()
    verify_numerical()
    print("[PASS] Cross-venue migration verification complete.")
