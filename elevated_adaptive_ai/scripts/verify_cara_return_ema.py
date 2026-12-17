#!/usr/bin/env python3
"""
Exact symbolic verification (SymPy) of Proposition (CARA dealer equilibrium
under return-EMA feedback and full-information ignition suppression).
"""
import sympy as sp

def main():
    kappa, a_bar, A, sF2, sxi2, rho, SM1 = sp.symbols(
        'kappa a_bar A sF2 sxi2 rho SM1', positive=True
    )
    w1, w2, r1, r2, b1, b2, g, AV = sp.symbols('w1 w2 r1 r2 b1 b2 g AV')
    I_t, y1_next, y2_next, dF_t = sp.symbols('I_t y1_next y2_next dF_t')

    # 1. Exact market-clearing equilibrium for K=2 return-EMA groups + persistent news
    x_t = -kappa * I_t + b1 * y1_next + b2 * y2_next + g * dF_t
    Ex_next_mc = x_t + AV * I_t - rho * dF_t
    Ex_next_ansatz = (
        -kappa * (a_bar * I_t - w1 * y1_next - w2 * y2_next)
        + b1 * (r1 * y1_next + AV * I_t)
        + b2 * (r2 * y2_next + AV * I_t)
        + g * (rho * dF_t)
    )
    res = sp.expand(Ex_next_mc - Ex_next_ansatz)
    sol = sp.solve(
        [res.coeff(I_t), res.coeff(y1_next), res.coeff(y2_next), res.coeff(dF_t)],
        [b1, b2, g, AV],
    )
    assert len(sol) == 1
    b1_s, b2_s, g_s, AV_s = sol[0]
    assert sp.simplify(b1_s - kappa * w1 / (1 - r1)) == 0
    assert sp.simplify(b2_s - kappa * w2 / (1 - r2)) == 0
    assert sp.simplify(g_s - rho / (1 - rho)) == 0
    BM_2 = kappa * (w1 / (1 - r1) + w2 / (1 - r2))
    assert sp.simplify(AV_s - kappa * (1 - a_bar) / (1 - BM_2)) == 0
    print("[OK] Part (i) market-clearing coefficients verified to zero remainder.")

    # 2. Exact one-step variance and quadratic in kappa
    BM = kappa * SM1
    V = (sF2 / (1 - rho) ** 2 + kappa ** 2 * sxi2) / (1 - BM) ** 2
    quad_expr = sp.expand(sp.simplify((A * V * (1 - BM) - kappa * (1 - a_bar)) * (1 - BM)))
    target_quad = (A * sxi2 + (1 - a_bar) * SM1) * kappa ** 2 - (1 - a_bar) * kappa + A * sF2 / (1 - rho) ** 2
    assert sp.simplify(quad_expr - target_quad) == 0
    poly = sp.Poly(target_quad, kappa)
    c2, c1, c0 = poly.all_coeffs()
    disc = sp.simplify(c1 ** 2 - 4 * c2 * c0)
    Lambda_ret = (1 - a_bar) ** 2 - 4 * A * sF2 / (1 - rho) ** 2 * (A * sxi2 + (1 - a_bar) * SM1)
    assert sp.simplify(disc - Lambda_ret) == 0
    print("[OK] Part (ii) quadratic in kappa and discriminant Lambda_ret verified to zero remainder.")

    # 3. Exact Jury Schur stability for K=1 positive return-EMA feedback (B in [0, 1))
    r, B, lam = sp.symbols('r B lam', real=True)
    q = lam ** 2 - (a_bar + r) * lam + a_bar * r + B * (1 - r) * (1 - a_bar) / (1 - B)
    assert sp.simplify(q.subs(lam, 1) - (1 - a_bar) * (1 - r) / (1 - B)) == 0
    assert sp.simplify(q.subs(lam, -1) - ((1 + a_bar) * (1 + r) + B * (1 - a_bar) * (1 - r) / (1 - B))) == 0
    B_max = (1 - a_bar * r) / (2 - a_bar - r)
    assert sp.simplify(q.subs({lam: 0, B: B_max}) - 1) == 0
    assert sp.simplify(1 - B_max - (1 - a_bar) * (1 - r) / (2 - a_bar - r)) == 0
    print("[OK] Part (ii) K=1 Jury Schur stability threshold B_max verified to zero remainder.")

    # 4. Exact zero-feedback covariance Cov(y_t, Delta p_{t+1})|_{M=0}
    A0 = sp.Matrix([[a_bar, 0], [kappa * (1 - a_bar), r]])
    Om0 = sp.Matrix([
        [sxi2, -kappa * sxi2],
        [-kappa * sxi2, sF2 / (1 - rho) ** 2 + kappa ** 2 * sxi2],
    ])
    p11, p12, p22 = sp.symbols('p11 p12 p22')
    P = sp.Matrix([[p11, p12], [p12, p22]])
    diff0 = P - (A0 * P * A0.T + Om0)
    sol0 = sp.solve([diff0[0, 0], diff0[0, 1], diff0[1, 1]], [p11, p12, p22])
    cov_exact = sp.simplify(kappa * (1 - a_bar) * a_bar * sol0[p12])
    target_cov = -a_bar * (1 - a_bar) * kappa ** 2 * sxi2 / ((1 + a_bar) * (1 - a_bar * r))
    assert sp.simplify(cov_exact - target_cov) == 0
    print("[OK] Part (iii) full-info ignition suppression Cov(y_t, Delta p_{t+1})|_{M=0} verified to zero remainder.")
    print("ALL PROPOSITION IDENTITIES VERIFIED.")

if __name__ == "__main__":
    main()
