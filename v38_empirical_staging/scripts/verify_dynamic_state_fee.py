#!/usr/bin/env python3
"""
Symbolic SymPy verification for the state-contingent fee proposition (prop:mf_dynamic_state):
Dynamic state-contingent fee separation witness with bounded i.i.d. Rademacher
public signals z_{t-1} in {-1, +1} and binary public regime Z_{t-1} in {0, 1}.
"""

import sympy as sp


def main() -> None:
    beta0, beta1 = sp.symbols("beta0 beta1", positive=True)
    g1 = sp.Rational(1, 2) * beta1

    # Baseline (tau = 0): zero marginal profit -> W1(z) = -beta(z)
    W1_calm_base = -beta0
    W1_stress_base = -beta1
    W_base = W1_stress_base**2
    W_bar = sp.Rational(1, 2) * beta1**2

    # Dynamic state-triggered gross fee: tau(u; Z) = g1 * 1_{Z=1} * |u|
    # Calm state (Z=0): zero kink -> zero distortion
    W1_calm_dyn = -beta0
    calm_distortion_dyn = W1_calm_dyn - W1_calm_base

    # Stressed state (Z=1): FOC -(beta1 + W1_stress_dyn) + g1 = 0
    W1_stress_dyn = sp.solve(-(beta1 + sp.Symbol("W")) + g1, sp.Symbol("W"))[0]
    alpha1_dyn = beta1 + W1_stress_dyn
    rho1_mag = alpha1_dyn  # since |z_{t-1}| = 1 a.s. for Rademacher z
    W_dyn = W1_stress_dyn**2

    # Assertions (exact zero residuals)
    assert sp.simplify(calm_distortion_dyn) == 0
    assert sp.simplify(W1_stress_dyn + sp.Rational(1, 2) * beta1) == 0
    assert sp.simplify(rho1_mag - g1) == 0
    assert sp.simplify(W_dyn - sp.Rational(1, 4) * beta1**2) == 0
    assert sp.simplify(W_base - W_bar - sp.Rational(1, 2) * beta1**2) == 0
    assert sp.simplify(W_bar - W_dyn - sp.Rational(1, 4) * beta1**2) == 0

    print("State-contingent fee proposition (prop:mf_dynamic_state), symbolic verification: ALL 6 IDENTITIES PASSED (0 residual)")
    print(f"  W_base = {W_base}, W_bar = {W_bar}, W_dyn = {W_dyn}, |rho_1| = {rho1_mag} == g1")


if __name__ == "__main__":
    main()
