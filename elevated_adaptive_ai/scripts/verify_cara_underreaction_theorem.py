#!/usr/bin/env python3
"""
Exact SymPy + NumPy verification of Theorem (CARA dealer inventory-clearing equilibrium
with under-reacting dealers: exact ignition threshold, universal elimination of
Schur-boundary escape, and liquidity-fold boundary).
"""
import numpy as np
from scipy.linalg import solve_discrete_lyapunov
import sympy as sp


def main():
    a_bar, r, rho_F, rho_D, B, kappa, sF2, sk2, lam = sp.symbols(
        "a_bar r rho_F rho_D B kappa sF2 sk2 lam", positive=True
    )
    I_t, y_next, dF_t, zeta_next, xi_next, dp_next = sp.symbols(
        "I_t y_next dF_t zeta_next xi_next dp_next", real=True
    )

    # 1. Exact true next-period return E_t[Delta p_{t+1}] under perceived persistence rho_D
    w = B * (1 - r) / kappa
    beta_s = kappa * w / (1 - r)  # = B
    gD_s = rho_D / (1 - rho_D)
    AV_s = kappa * (1 - a_bar) / (1 - B)
    dF_next = rho_F * dF_t + zeta_next
    I_next = a_bar * I_t - w * y_next - xi_next
    x_t = -kappa * I_t + beta_s * y_next + gD_s * dF_t
    x_next = -kappa * I_next + beta_s * (r * y_next + dp_next) + gD_s * dF_next
    dp_sol = sp.solve(dp_next - (dF_next + x_next - x_t), dp_next)[0]
    E_dp_next = sp.simplify(dp_sol.subs({zeta_next: 0, xi_next: 0}))
    target_E = AV_s * I_t + (rho_F - rho_D) / ((1 - rho_D) * (1 - B)) * dF_t
    assert sp.simplify(E_dp_next - target_E) == 0
    print("[OK] 1. Exact return decomposition E_t[Delta p_{t+1}] verified to zero remainder.")

    # 2. Exact M=0 (B=0) ignition covariance C_r(0)
    dr = (rho_F - rho_D) / (1 - rho_D)
    cf = 1 / (1 - rho_D)
    H0 = sp.Matrix([[rho_F, 0, 0], [0, a_bar, 0], [dr, 1 - a_bar, r]])
    e1 = sp.Matrix([1, 0, cf])
    e2 = sp.Matrix([0, -1, 1])
    Om0 = sF2 * (e1 * e1.T) + sk2 * (e2 * e2.T)
    c0 = sp.Matrix([dr, 1 - a_bar, 0])
    s11, s12, s13, s22, s23, s33 = sp.symbols("s11 s12 s13 s22 s23 s33")
    S = sp.Matrix([[s11, s12, s13], [s12, s22, s23], [s13, s23, s33]])
    diff0 = S - (H0 * S * H0.T + Om0)
    sol0 = sp.solve([diff0[i, j] for i in range(3) for j in range(i, 3)], [s11, s12, s13, s22, s23, s33])
    C0_lyap = (c0.T * H0 * S.subs(sol0))[0, 2]
    term_F = (
        (rho_F - rho_D)
        * (1 - rho_D * rho_F)
        * rho_F
        * sF2
        / ((1 - rho_D) ** 2 * (1 - rho_F ** 2) * (1 - r * rho_F))
    )
    term_I = -a_bar * (1 - a_bar) * sk2 / ((1 + a_bar) * (1 - a_bar * r))
    assert sp.simplify(C0_lyap - (term_F + term_I)) == 0
    # Check reduction to Lemma 6.2 at rho_D = 0
    assert sp.simplify(term_F.subs(rho_D, 0) - rho_F ** 2 * sF2 / ((1 - rho_F ** 2) * (1 - r * rho_F))) == 0
    print("[OK] 2. Exact M=0 ignition threshold & reduction to Lemma 6.2 verified to zero remainder.")

    # 3. Universal boundary limit Lambda_CARA(a_bar, r) = (a_bar^2 + a_bar*r - 2)/2 < 0
    cphi = (a_bar + r) / 2
    lam_cara = sp.simplify((2 * cphi ** 2 - 1) - r * cphi)
    assert sp.simplify(lam_cara - (a_bar ** 2 + a_bar * r - 2) / 2) == 0
    print("[OK] 3. Symbolic Lambda_CARA(a_bar, r) = (a_bar^2 + a_bar*r - 2)/2 verified.")

    # 4. Numerical verification of universality across (a_bar, r, rho_F, rho_D, sF, kappa*sxi)
    max_err = 0.0
    for av in [0.1, 0.35, 0.6, 0.85]:
        for rv in [0.0, 0.4, 0.8]:
            Bmax = (1.0 - av * rv) / (2.0 - av - rv)
            target = (av ** 2 + av * rv - 2.0) / 2.0
            for (rF, rD, sf, sk) in [(0.7, 0.0, 1.0, 1.0), (0.85, 0.3, 4.0, 0.5), (0.5, 0.5, 0.3, 2.0)]:
                dr_n = (rF - rD) / (1.0 - rD)
                cf_n = 1.0 / (1.0 - rD)
                Bv = Bmax - 1e-7
                Hn = np.array([
                    [rF, 0.0, 0.0],
                    [0.0, av, -Bv * (1.0 - rv)],
                    [dr_n / (1.0 - Bv), (1.0 - av) / (1.0 - Bv), rv],
                ])
                cn = np.array([dr_n / (1.0 - Bv), (1.0 - av) / (1.0 - Bv), 0.0])
                e1n = np.array([1.0, 0.0, cf_n / (1.0 - Bv)])
                e2n = np.array([0.0, -1.0, 1.0 / (1.0 - Bv)])
                Omn = (sf ** 2) * np.outer(e1n, e1n) + (sk ** 2) * np.outer(e2n, e2n)
                Sn = solve_discrete_lyapunov(Hn, Omn)
                R_lim = float(cn @ (Hn @ Sn)[:, 2]) / float(Sn[2, 2])
                max_err = max(max_err, abs(R_lim - target))
    print(f"[OK] 4. Numerical boundary check across 36 parameter combos: max |R_lim - Lambda_CARA| = {max_err:.2e}")
    assert max_err < 1e-5
    print("ALL CARA UNDER-REACTION THEOREM IDENTITIES VERIFIED.")


if __name__ == "__main__":
    main()
