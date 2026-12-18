#!/usr/bin/env python3
"""
Symbolic (SymPy), exact rational (fractions.Fraction), and numerical (NumPy/SciPy)
verification of Proposition `prop:endog_kkt_var` (Endogenous Complementary-Slackness
KKT VaR Equilibrium & Pure-Dealer VaR-Spiral Impossibility) for Paper 1 v32.
"""
from fractions import Fraction
import sympy as sp
import numpy as np
from scipy.optimize import brentq


def verify_symbolic():
    a_bar, S1, k, V_news, sig_xi2, m, eta, V, A_eff, dA, kappa = sp.symbols(
        "a_bar S1 k V_news sig_xi2 m eta V A_eff dA kappa", positive=True
    )

    # 1. pure_dealer_dV_dk_num: exact polynomial numerator identity for dV/dk
    V_k = (V_news + k**2 * sig_xi2) / (1 - k * S1) ** 2
    dV_dk = sp.diff(V_k, k)
    dV_dk_expected = 2 * (k * sig_xi2 + S1 * V_news) / (1 - k * S1) ** 3
    assert sp.simplify(dV_dk - dV_dk_expected) == 0, "dV/dk identity failed"
    num_lhs = 2 * k * sig_xi2 * (1 - k * S1) + 2 * S1 * (V_news + k * k * sig_xi2)
    num_rhs = 2 * (k * sig_xi2 + S1 * V_news)
    assert sp.expand(num_lhs - num_rhs) == 0, "pure_dealer_dV_dk_num failed"

    # 2. pure_dealer_quad_dA_num: exact partial derivative wrt A_eff of calm-branch quadratic
    q = (A_eff * sig_xi2 + (1 - a_bar) * S1) * k**2 - (1 - a_bar) * k + A_eff * V_news
    dq_dA = sp.diff(q, A_eff)
    assert sp.simplify(dq_dA - (V_news + k**2 * sig_xi2)) == 0, "dq/dA identity failed"
    q_shifted = q.subs(A_eff, A_eff + dA)
    assert sp.expand(q_shifted - q - dA * (V_news + k * k * sig_xi2)) == 0, (
        "pure_dealer_quad_dA_num finite-difference identity failed"
    )

    # 3. elastic_clearing_identity: kappa(m) = m / (1 - a_bar + m*S1)
    kap_m = m / (1 - a_bar + m * S1)
    one_minus_B = sp.simplify(1 - kap_m * S1)
    assert sp.simplify(one_minus_B - (1 - a_bar) / (1 - a_bar + m * S1)) == 0
    assert sp.simplify(kap_m * (1 - a_bar) - m * (1 - kap_m * S1)) == 0
    # Cleared-denominator polynomial check
    denom = 1 - a_bar + m * S1
    assert sp.expand((1 - kappa * S1) * denom - (1 - a_bar) + S1 * (kappa * denom - m)) == 0
    assert sp.expand(
        (kappa * (1 - a_bar) - m * (1 - kappa * S1)) - (kappa * denom - m)
    ) == 0, "elastic_clearing_identity cleared-denominator check failed"

    # 4. elastic_calm_schur_denom_ineq: positive sum decomposition of (1 - a_bar + m*S1) - 2*m*S1
    schur_gap = (1 - a_bar + m * S1) - 2 * m * S1
    schur_decomp = (1 - m * eta) * (1 - a_bar) + m * (eta * (1 - a_bar) - S1)
    assert sp.expand(schur_gap - schur_decomp) == 0, "elastic_calm_schur_denom_ineq decomposition failed"

    # 5. kkt_multiplier_clearing_identity: A_eff*(V*(1 - eta*m)) = m
    A_star = m / (V * (1 - eta * m))
    m_clear = sp.simplify(A_star * V / (1 + eta * A_star * V))
    th_clear = sp.simplify(1 / (1 + eta * A_star * V))
    assert sp.simplify(m_clear - m) == 0, "KKT m-clearing identity failed"
    assert sp.simplify(th_clear - (1 - eta * m)) == 0, "KKT theta_D identity failed"
    # Cleared-denominator polynomial identities
    h_kkt = A_eff * (V * (1 - eta * m)) - m
    assert sp.expand((A_eff * V - m * (1 + eta * A_eff * V)) - h_kkt) == 0
    assert sp.expand((1 - (1 - eta * m) * (1 + eta * A_eff * V)) + eta * h_kkt) == 0

    print("[PASS] All 5 SymPy symbolic & cleared-denominator polynomial identities verified identically.")


def verify_exact_rational_witness():
    a_bar = Fraction(1, 2)
    V_news = Fraction(1, 4)
    sig_xi2 = Fraction(1, 4)
    S1 = Fraction(2, 5)
    A0 = Fraction(3, 20)
    eta = Fraction(1, 1)

    def kap(m):
        return m / (1 - a_bar + m * S1)

    def omb(m):
        return (1 - a_bar) / (1 - a_bar + m * S1)

    def bm(m):
        return kap(m) * S1

    def var(m):
        return (V_news + kap(m) * kap(m) * sig_xi2) / (omb(m) * omb(m))

    def thd(m):
        return 1 - eta * m

    def util(m):
        return var(m) * thd(m) * thd(m)

    def aeff(m):
        return m / (var(m) * thd(m))

    def lam(m):
        return (aeff(m) - A0) / 2

    B_M_inf = S1 / (eta * (1 - a_bar) + S1)
    assert B_M_inf == Fraction(4, 9) and B_M_inf < Fraction(1, 2)
    assert S1 < eta * (1 - a_bar)

    c1, c2 = Fraction(24, 100), Fraction(10, 100)
    m1_lo, m1_hi = Fraction(216, 1000), Fraction(217, 1000)
    m2_lo, m2_hi = Fraction(697, 1000), Fraction(698, 1000)

    assert util(m1_lo) > c1 > util(m1_hi)
    assert util(m2_lo) > c2 > util(m2_hi)
    assert lam(m1_hi) > 0
    assert lam(m1_hi) < lam(m2_hi)
    assert kap(m1_hi) < kap(m2_hi)
    assert var(m1_hi) < var(m2_hi)
    assert thd(m2_hi) < thd(m1_hi)
    assert bm(m1_hi) < Fraction(1, 2) and bm(m2_hi) < Fraction(1, 2)

    print(
        f"[PASS] Exact rational witness verified: B_M_inf = {B_M_inf} < 1/2, "
        f"S1 = {S1} < eta*(1-a_bar) = {eta*(1-a_bar)}, "
        f"brackets m1 in ({m1_lo}, {m1_hi}), m2 in ({m2_lo}, {m2_hi}) with strict monotonicity."
    )


def solve_kkt_table():
    a_bar, V_news, sig_xi2, S1, A0, eta = 0.50, 0.25, 0.25, 0.40, 0.15, 1.0

    def V_of_m(m):
        kap = m / (1.0 - a_bar + m * S1)
        one_m_B = (1.0 - a_bar) / (1.0 - a_bar + m * S1)
        return (V_news + kap**2 * sig_xi2) / (one_m_B**2)

    def U_of_m(m):
        return V_of_m(m) * (1.0 - eta * m) ** 2

    # Unconstrained (lambda_VaR = 0) equilibrium at A0
    def resid_uncon(m):
        Vm = V_of_m(m)
        return m * (1.0 + eta * A0 * Vm) - A0 * Vm

    m_uncon = brentq(resid_uncon, 1e-9, (1.0 / eta) - 1e-9, xtol=1e-15, rtol=1e-15)
    U_uncon = U_of_m(m_uncon)
    max_resid = abs(resid_uncon(m_uncon))
    assert max_resid < 1e-12

    # Binding KKT equilibria for c_cap in [0.24, 0.20, 0.15, 0.10]
    rows = []
    for c_cap in [0.24, 0.20, 0.15, 0.10]:
        assert c_cap < U_uncon
        m_star = brentq(lambda m: U_of_m(m) - c_cap, m_uncon, (1.0 / eta) - 1e-9, xtol=1e-15, rtol=1e-15)
        kap = m_star / (1.0 - a_bar + m_star * S1)
        B_M = kap * S1
        Vm = V_of_m(m_star)
        thD = 1.0 - eta * m_star
        A_eff = m_star / (Vm * thD)
        lam = 0.5 * (A_eff - A0)

        # Verify complementary slackness, KKT clearing, and Schur bound (< 1e-12 residual)
        r_cs = abs(Vm * thD**2 - c_cap)
        r_cl = abs(A_eff * Vm / (1.0 + eta * A_eff * Vm) - m_star)
        r_th = abs(1.0 / (1.0 + eta * A_eff * Vm) - thD)
        max_resid = max(max_resid, r_cs, r_cl, r_th)
        assert lam > 0
        assert r_cs < 1e-12
        assert r_cl < 1e-12
        assert r_th < 1e-12
        assert B_M < 0.5
        rows.append(
            dict(
                c_cap=c_cap,
                lam_VaR=round(lam, 5),
                A_eff=round(A_eff, 5),
                kappa=round(kap, 5),
                V=round(Vm, 5),
                B_M=round(B_M, 5),
                theta_D=round(thD, 5),
            )
        )

    # Verify strict monotonicity as c_cap falls
    for i in range(len(rows) - 1):
        assert rows[i + 1]["lam_VaR"] > rows[i]["lam_VaR"]
        assert rows[i + 1]["kappa"] > rows[i]["kappa"]
        assert rows[i + 1]["V"] > rows[i]["V"]
        assert rows[i + 1]["theta_D"] < rows[i]["theta_D"]

    # Also verify pure-dealer calm-branch VaR-spiral impossibility over a grid of A_eff
    # Pure dealer (eta = 0): q(k, A_eff) = (A_eff*sig_xi2 + (1-a_bar)*S1)*k^2 - (1-a_bar)*k + A_eff*V_news = 0
    # Calm branch exists iff discriminant D(A_eff) = (1-a_bar)^2 - 4*A_eff*V_news*(A_eff*sig_xi2 + (1-a_bar)*S1) >= 0
    A_grid = np.linspace(0.05, 0.50, 10)
    V_prev = 0.0
    for A_val in A_grid:
        disc = (1.0 - a_bar) ** 2 - 4.0 * A_val * V_news * (A_val * sig_xi2 + (1.0 - a_bar) * S1)
        if disc > 0:
            k_calm = ((1.0 - a_bar) - np.sqrt(disc)) / (2.0 * (A_val * sig_xi2 + (1.0 - a_bar) * S1))
            V_calm = (V_news + k_calm**2 * sig_xi2) / ((1.0 - k_calm * S1) ** 2)
            assert V_calm > V_prev, "Pure-dealer calm-branch V(A_eff) must be strictly increasing"
            assert abs(A_val * V_calm / (1.0 - a_bar + A_val * V_calm * S1) - k_calm) < 1e-12
            V_prev = V_calm

    print(
        f"[PASS] Numerical KKT equilibria verified (max residual = {max_resid:.2e} < 1e-12): "
        f"Unconstrained U(A={A0}) = {U_uncon:.5f}, B_M_inf = {S1/(eta*(1-a_bar)+S1):.4f} < 0.5"
    )
    for r in rows:
        print(" ", r)
    return dict(U_uncon=round(U_uncon, 5), max_resid=max_resid, rows=rows)


if __name__ == "__main__":
    verify_symbolic()
    verify_exact_rational_witness()
    solve_kkt_table()
    print("[PASS] Endogenous KKT VaR verification complete.")
