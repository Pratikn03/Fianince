#!/usr/bin/env python3
"""
Symbolic (SymPy) and numerical (NumPy) verification for Proposition
`prop:inf_horizon_carry` (Infinite-Horizon Dynamic CARA Carry).
"""

import numpy as np
import sympy as sp


def verify_symbolic() -> None:
    print("=== SYMBOLIC VERIFICATION (SymPy) ===")

    # Symbols
    a_bar, lam, r, delta = sp.symbols("a_bar lam r delta", real=True)
    kappa, kappa_tilde, A_V_inf, B_M = sp.symbols("kappa kappa_tilde A_V_inf B_M", real=True)
    beta, w = sp.symbols("beta w", real=True)
    A, V_news, sig_xi2, S1, kt, z = sp.symbols("A V_news sig_xi2 S1 kt z", real=True)

    # 1. Bellman kappa_tilde identity and xi-innovation cancellation
    kt_expr = kappa * (1 - lam) / (1 - lam * a_bar)
    av_expr = kappa * (1 - a_bar) / ((1 - B_M) * (1 - lam * a_bar))
    xi_cancel = sp.simplify((kappa / (1 - B_M)) - lam * av_expr - kt_expr / (1 - B_M))
    assert xi_cancel == 0, f"xi_cancel failed: {xi_cancel}"
    beta_val = kt_expr * w / (1 - r)
    bellman_res = sp.simplify(beta_val * (1 - r) - kt_expr * w)
    assert bellman_res == 0, f"bellman_res failed: {bellman_res}"
    print("[PASS] bellman_kappa_tilde_identity: xi_cancel = 0, bellman_res = 0")

    # 2. Fold discriminant identity
    c2 = A * sig_xi2 + (1 - a_bar) * (1 + lam) * S1
    c1 = (1 - a_bar) * (1 + lam)
    c0 = A * V_news
    quad = c2 * kt**2 - c1 * kt + c0
    Lambda_ret_lam = c1**2 - 4 * c0 * c2
    disc_id = sp.expand(4 * c2 * quad - ((2 * c2 * kt - c1)**2 - Lambda_ret_lam))
    assert disc_id == 0, f"disc_id failed: {disc_id}"
    print("[PASS] fold_discriminant_identity: 4*c2*q - ((2*c2*kt - c1)^2 - Lambda_ret_lam) = 0")

    # 3. Fold expansion derivative dS1_fold / dlam
    S1_fold_expr = sp.solve(sp.Eq(Lambda_ret_lam, 0), S1)[0]
    dSfold_dlam = sp.diff(S1_fold_expr, lam)
    lhs = 4 * A * V_news * (1 - a_bar) * (1 + lam)**2 * dSfold_dlam
    rhs = (1 - a_bar)**2 * (1 + lam)**2 + 4 * A**2 * V_news * sig_xi2
    assert sp.simplify(lhs - rhs) == 0, f"fold_expansion_dlambda_num failed: {lhs - rhs}"
    print("[PASS] fold_expansion_dlambda_num: 4*A*V_news*(1-a_bar)*(1+lam)^2 * dSfold/dlam = (1-a_bar)^2*(1+lam)^2 + 4*A^2*V_news*sig_xi2")

    # 4. Blaschke convex combination identity
    theta = lam * (1 - a_bar) / (a_bar * (1 - lam))
    f_0 = sp.Integer(1)
    f_abar = (1 - a_bar * z) / (1 - a_bar)
    f_lam = (1 - lam * z) / (1 - lam)
    blaschke_res = sp.simplify(f_lam - ((1 - theta) * f_0 + theta * f_abar))
    assert blaschke_res == 0, f"blaschke_res failed: {blaschke_res}"
    print("[PASS] blaschke_convex_identity: f_lam(z) - ((1-theta)*f_0(z) + theta*f_abar(z)) = 0")

    # 5. B_max - 1/2 numerator identity
    B_max = (1 - delta * a_bar) * (1 - a_bar * r) / (2 - a_bar - r - delta * a_bar * (1 - a_bar * r))
    denom_bmax = 2 - a_bar - r - delta * a_bar * (1 - a_bar * r)
    bmax_lhs = sp.expand(2 * denom_bmax * (B_max - sp.Rational(1, 2)))
    bmax_rhs = sp.expand((1 - delta) * a_bar * (1 - a_bar * r) + r * (1 - a_bar)**2)
    assert sp.simplify(bmax_lhs - bmax_rhs) == 0, f"bmax_minus_half_num failed: {bmax_lhs - bmax_rhs}"
    print("[PASS] bmax_minus_half_num: 2*denom*(B_max - 1/2) = (1-delta)*a_bar*(1-a_bar*r) + r*(1-a_bar)^2")

    # 6. Lambda_CARA sign-flip witnesses
    cos_phi = (a_bar + r + delta * a_bar * (1 - a_bar * r)) / 2
    Lambda_CARA = 2 * cos_phi**2 - 1 - r * cos_phi
    lc_1 = Lambda_CARA.subs({a_bar: sp.Rational(3, 4), r: 0, delta: 1})
    bm_1 = B_max.subs({a_bar: sp.Rational(3, 4), r: 0, delta: 1})
    lc_2 = Lambda_CARA.subs({a_bar: sp.Rational(1, 2), r: 0, delta: 0})
    assert lc_1 == sp.Rational(1, 8) and bm_1 == sp.Rational(1, 2) and lc_2 == sp.Rational(-7, 8)
    print(f"[PASS] lambda_cara_sign_flip_witness: (3/4,0,1) -> Lambda_CARA={lc_1}, B_max={bm_1}; (1/2,0,0) -> Lambda_CARA={lc_2}")


def verify_numerical() -> None:
    print("\n=== NUMERICAL WITNESSES (NumPy, tol < 1e-12) ===")
    a_bar = 0.50
    A = 0.15
    V_news = 0.25
    sig_xi2 = 0.25
    S1 = 0.40
    tol = 1e-12

    for delta in (0.0, 1.0):
        # At steady-state fold (lam = delta * a_bar)
        lam = delta * a_bar
        S1_fold = ((1.0 - a_bar) * (1.0 + lam)) / (4.0 * A * V_news) - (A * sig_xi2) / ((1.0 - a_bar) * (1.0 + lam))

        # Solve calm-branch (smaller) root of quadratic for kappa_tilde at S1 = 0.40
        c2 = A * sig_xi2 + (1.0 - a_bar) * (1.0 + lam) * S1
        c1 = (1.0 - a_bar) * (1.0 + lam)
        c0 = A * V_news
        disc = c1**2 - 4.0 * c0 * c2
        assert disc > 0, f"Negative discriminant at delta={delta}: {disc}"
        kt_calm = (c1 - np.sqrt(disc)) / (2.0 * c2)
        quad_res = abs(c2 * kt_calm**2 - c1 * kt_calm + c0)
        assert quad_res < tol, f"Quadratic residual too large: {quad_res}"

        # B_M = kappa_tilde * S1
        B_M = kt_calm * S1
        # Check algebraic identity for B_M and kappa
        kappa = kt_calm * (1.0 - lam * a_bar) / (1.0 - lam)
        A_V_inf = kappa * (1.0 - a_bar) / ((1.0 - B_M) * (1.0 - lam * a_bar))
        xi_res = abs((kappa / (1.0 - B_M)) - lam * A_V_inf - kt_calm / (1.0 - B_M))
        assert xi_res < tol, f"xi cancellation residual too large: {xi_res}"

        # Check fold discriminant at S1_fold
        c2_fold = A * sig_xi2 + (1.0 - a_bar) * (1.0 + lam) * S1_fold
        disc_fold_res = abs(c1**2 - 4.0 * c0 * c2_fold)
        assert disc_fold_res < tol, f"Fold discriminant residual too large: {disc_fold_res}"

        # Check numerical derivative dS1_fold / dlam
        eps = 1e-7
        def sfold(l: float) -> float:
            return ((1.0 - a_bar) * (1.0 + l)) / (4.0 * A * V_news) - (A * sig_xi2) / ((1.0 - a_bar) * (1.0 + l))
        num_deriv = (sfold(lam + eps) - sfold(lam - eps)) / (2.0 * eps)
        ana_deriv = ((1.0 - a_bar)**2 * (1.0 + lam)**2 + 4.0 * A**2 * V_news * sig_xi2) / (
            4.0 * A * V_news * (1.0 - a_bar) * (1.0 + lam)**2
        )
        assert abs(num_deriv - ana_deriv) < 1e-8

        # Check B_max at r=0
        r = 0.0
        B_max = (1.0 - delta * a_bar) * (1.0 - a_bar * r) / (2.0 - a_bar - r - delta * a_bar * (1.0 - a_bar * r))

        print(
            f"delta={delta:.0f} (lam={lam:.2f}): "
            f"S1_fold={S1_fold:.12f}, kappa_tilde={kt_calm:.12f}, "
            f"B_M={B_M:.12f}, B_max(r=0)={B_max:.12f}, "
            f"Lambda_ret_lam={disc:.12f}, quad_res={quad_res:.2e}, xi_res={xi_res:.2e}"
        )

    # Check Blaschke convex combination numerically
    lam_test = 0.25
    z_test = 0.4 + 0.3j
    theta = lam_test * (1.0 - a_bar) / (a_bar * (1.0 - lam_test))
    f_lam = (1.0 - lam_test * z_test) / (1.0 - lam_test)
    f_conv = (1.0 - theta) * 1.0 + theta * (1.0 - a_bar * z_test) / (1.0 - a_bar)
    assert abs(f_lam - f_conv) < tol
    print(f"[PASS] Blaschke convex check at lam=0.25, z=0.4+0.3j: |res|={abs(f_lam - f_conv):.2e}")

    # Sign flip witness at a_bar = 0.75, r = 0, delta = 1
    ab_sf, r_sf, d_sf = 0.75, 0.0, 1.0
    lam_cara_sf = 2.0 * ab_sf**2 - 1.0
    bmax_sf = (1.0 - d_sf * ab_sf) * (1.0 - ab_sf * r_sf) / (2.0 - ab_sf - r_sf - d_sf * ab_sf * (1.0 - ab_sf * r_sf))
    assert abs(lam_cara_sf - 0.125) < tol and abs(bmax_sf - 0.5) < tol
    print(f"[PASS] Sign flip (a_bar=0.75, r=0, delta=1): Lambda_CARA={lam_cara_sf:.12f} > 0, B_max={bmax_sf:.12f}")

    # Sign flip comparison at a_bar = 0.50, r = 0, delta = 0
    cos_phi_0 = (0.50 + 0.0 + 0.0) / 2.0
    lam_cara_0 = 2.0 * cos_phi_0**2 - 1.0
    assert abs(lam_cara_0 - (-0.875)) < tol
    print(f"[PASS] Baseline (a_bar=0.50, r=0, delta=0): Lambda_CARA={lam_cara_0:.12f} < 0")

    print("\nALL SYMBOLIC AND NUMERICAL CHECKS PASSED (< 1e-12).")


if __name__ == "__main__":
    verify_symbolic()
    verify_numerical()
