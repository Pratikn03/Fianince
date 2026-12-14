#!/usr/bin/env python3
"""
Certified Symbolic (SymPy) and 60-Digit Interval-Arithmetic (mpmath.iv)
Verification for Paper 1 Workstream T1:
  - T1.1: Explicit Analytic Non-Vacuity Witness for Theorem 7.3(iii)
  - T1.2: Explicit Analytic Before/After Pilot Witness for Theorem 7.5(iv)

Outputs: t1_witness_certificates.json in the same directory.
Every numerical inequality, root enclosure, root isolation, derivative lower
bound on [D_theta - delta_1, 1], moment identity, Schur stability check, and
nonzero composition/correction effect is certified without floating-point heuristics.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import sympy as sp
from sympy import Rational as R, simplify, diff, sqrt as sp_sqrt
import mpmath as mp
from mpmath import iv

mp.mp.dps = 65
iv.dps = 65


def rat_to_iv(q: sp.Rational) -> iv.mpf:
    return iv.mpf(int(q.p)) / iv.mpf(int(q.q))


def iv_to_dict(x: iv.mpf, digits: int = 25) -> dict:
    lo = mp.nstr(mp.mpf(x.a), digits)
    hi = mp.nstr(mp.mpf(x.b), digits)
    mid = mp.nstr(mp.mpf(x.mid), digits)
    rad = mp.nstr(mp.mpf(x.delta), 6)
    return {"lo": lo, "hi": hi, "mid": mid, "width": rad}


def iv_kappa_minus(abar: iv.mpf, A: iv.mpf, sF: iv.mpf, sX: iv.mpf, z: iv.mpf) -> iv.mpf:
    t = iv.mpf(2) * A * sF * sX
    disc = (z - abar) ** 2 - t ** 2
    assert disc.a > 0, f"Discriminant not strictly positive on {z}: {disc}"
    s = iv.sqrt(disc)
    # Rationalized form avoids catastrophic cancellation and equals exact kappa_-(z)
    # kappa_-(z) = z * (2 A sF^2) / ((z - abar) + s)
    return z * (iv.mpf(2) * A * sF ** 2) / ((z - abar) + s)


def iv_dkappa_minus(abar: iv.mpf, A: iv.mpf, sF: iv.mpf, sX: iv.mpf, z: iv.mpf) -> iv.mpf:
    t = iv.mpf(2) * A * sF * sX
    disc = (z - abar) ** 2 - t ** 2
    assert disc.a > 0
    s = iv.sqrt(disc)
    kap = z * (iv.mpf(2) * A * sF ** 2) / ((z - abar) + s)
    # Exact identity: kappa_-'(z) = -kappa_-(z) * (z - s) / (z * s)
    return -kap * (z - s) / (z * s)


def iv_SM(w_list: list[iv.mpf], r_list: list[iv.mpf], z: iv.mpf) -> iv.mpf:
    total = iv.mpf(0)
    for w, r in zip(w_list, r_list):
        d = z - r
        assert d.a > 0, f"Pole not separated on {z} vs {r}"
        total += w / d
    return total


def iv_dSM(w_list: list[iv.mpf], r_list: list[iv.mpf], z: iv.mpf) -> iv.mpf:
    total = iv.mpf(0)
    for w, r in zip(w_list, r_list):
        d = z - r
        assert d.a > 0
        total -= w / (d ** 2)
    return total


def iv_Fcut(abar, A, sF, sX, th, w_list, r_list, z):
    return z - iv.mpf(1) + th * iv_kappa_minus(abar, A, sF, sX, z) * iv_SM(w_list, r_list, z)


def iv_dFcut(abar, A, sF, sX, th, w_list, r_list, z):
    k = iv_kappa_minus(abar, A, sF, sX, z)
    dk = iv_dkappa_minus(abar, A, sF, sX, z)
    S = iv_SM(w_list, r_list, z)
    dS = iv_dSM(w_list, r_list, z)
    return iv.mpf(1) + th * (dk * S + k * dS)


def iv_post_budget(abar, w_list, r_list, D):
    S1 = iv_SM(w_list, r_list, iv.mpf(1))
    SD = iv_SM(w_list, r_list, D)
    return iv.mpf(1) - (iv.mpf(1) - abar / D) * S1 / SD


def certify_deriv_lower_bound(abar, A, sF, sX, th, w_list, r_list, lo: sp.Rational, hi: sp.Rational, nu: sp.Rational, n_sub: int = 200) -> dict:
    """Certify d/dD F(D; theta) >= nu on ALL of [lo, hi] via interval subdivision."""
    min_lo = None
    nu_iv = rat_to_iv(nu)
    for k in range(n_sub):
        a = lo + (hi - lo) * R(k, n_sub)
        b = lo + (hi - lo) * R(k + 1, n_sub)
        I = iv.mpf([rat_to_iv(a).a, rat_to_iv(b).b])
        dval = iv_dFcut(abar, A, sF, sX, th, w_list, r_list, I)
        assert dval.a > nu_iv.b, f"Derivative bound failed on [{a}, {b}]: {dval} vs {nu}"
        if min_lo is None or dval.a < min_lo:
            min_lo = dval.a
    return {
        "interval": [str(lo), str(hi)],
        "subdivisions": n_sub,
        "certified_min_deriv_lower_bound": mp.nstr(mp.mpf(min_lo), 20),
        "required_nu": str(nu),
        "strictly_exceeds_nu": bool(min_lo > nu_iv.b),
    }


def certify_root_bisection(abar, A, sF, sX, th, w_list, r_list, lo: mp.mpf, hi: mp.mpf, steps: int = 190) -> iv.mpf:
    """Certified interval bisection: F(lo) < 0 < F(hi) and F' > 0 on [lo, hi] => unique root in returned interval."""
    f_lo = iv_Fcut(abar, A, sF, sX, th, w_list, r_list, iv.mpf(lo))
    f_hi = iv_Fcut(abar, A, sF, sX, th, w_list, r_list, iv.mpf(hi))
    assert f_lo.b < 0 and f_hi.a > 0, f"Invalid initial bracket: F(lo)={f_lo}, F(hi)={f_hi}"
    a, b = lo, hi
    for _ in range(steps):
        mid = (a + b) / 2
        f_mid = iv_Fcut(abar, A, sF, sX, th, w_list, r_list, iv.mpf(mid))
        if f_mid.b < 0:
            a = mid
        elif f_mid.a > 0:
            b = mid
        else:
            break
    # Verify certified sign change on final bracket [a, b]
    fa = iv_Fcut(abar, A, sF, sX, th, w_list, r_list, iv.mpf(a))
    fb = iv_Fcut(abar, A, sF, sX, th, w_list, r_list, iv.mpf(b))
    assert fa.b < 0 and fb.a > 0
    return iv.mpf([a, b])


def certify_schur_stability(abar_q, A_q, sF_q, sX_q, th_q, w_q_list, r_q_list, D_iv: iv.mpf) -> dict:
    """
    Certify Schur stability of the inventory equilibrium (Theorem 5.1(i)):
      1. Exact sufficient criterion kappa * sum_i (theta * w_i / (D - r_i)) / (1 - r_i) < 1
         (CurrentMM.p1_eq_stability_K, which implies every eigenvalue |zeta| < 1).
      2. Direct matrix eigenvalues of the (K+1)x(K+1) state transition matrix M_trans
         for (H_t, u_{1,t+1}, ..., u_{K,t+1}) evaluated at D.mid in 65-digit mpmath.
    """
    abar_iv, A_iv, sF_iv, sX_iv, th_iv = map(rat_to_iv, [abar_q, A_q, sF_q, sX_q, th_q])
    w_iv = [rat_to_iv(w) for w in w_q_list]
    r_iv = [rat_to_iv(r) for r in r_q_list]
    kap = iv_kappa_minus(abar_iv, A_iv, sF_iv, sX_iv, D_iv)
    crit = kap * sum(th_iv * w / ((D_iv - r) * (iv.mpf(1) - r)) for w, r in zip(w_iv, r_iv))
    assert crit.b < 1, f"Schur stability criterion failed: {crit}"

    # Direct transition matrix at D.mid
    K = len(w_q_list)
    D_m = mp.mpf(D_iv.mid)
    ab_m = mp.mpf(int(abar_q.p)) / int(abar_q.q)
    A_m = mp.mpf(int(A_q.p)) / int(A_q.q)
    sF_m = mp.mpf(int(sF_q.p)) / int(sF_q.q)
    sX_m = mp.mpf(int(sX_q.p)) / int(sX_q.q)
    th_m = mp.mpf(int(th_q.p)) / int(th_q.q)
    t_m = 2 * A_m * sF_m * sX_m
    k_m = D_m * (2 * A_m * sF_m ** 2) / ((D_m - ab_m) + mp.sqrt((D_m - ab_m) ** 2 - t_m ** 2))
    w_eff = [th_m * mp.mpf(int(w.p)) / int(w.q) for w in w_q_list]
    r_m = [mp.mpf(int(r.p)) / int(r.q) for r in r_q_list]

    # State: z_0 = H_t, z_{i+1} = u_{i, t+1}
    # H_{t+1} = ab * H_t - sum_j u_{j, t+1}
    # x_{t+1} = (-k * H_{t+1} + k * sum_j r_j u_{j, t+1} / (D - r_j)) / D
    # u_{i, t+2} = r_i * u_{i, t+1} + w_eff_i * x_{t+1}
    M = mp.zeros(K + 1, K + 1)
    M[0, 0] = ab_m
    for j in range(K):
        M[0, j + 1] = -1
    for i in range(K):
        # coeff of H_t in x_{t+1} is -k * ab / D
        M[i + 1, 0] = w_eff[i] * (-k_m * ab_m / D_m)
        for j in range(K):
            # coeff of u_{j, t+1} in x_{t+1} is (k + k * r_j / (D - r_j)) / D = k / (D - r_j)
            x_coeff_j = k_m / (D_m - r_m[j])
            M[i + 1, j + 1] = (r_m[i] if i == j else 0) + w_eff[i] * x_coeff_j
    eigs = mp.eig(M, left=False, right=False)
    eig_abs = [abs(ev) for ev in eigs]
    rho = max(eig_abs)
    assert rho < 1, f"Spectral radius >= 1: {rho}"
    return {
        "sufficient_criterion_kappa_sum_lt_1": iv_to_dict(crit, 20),
        "sufficient_criterion_certified_lt_1": bool(crit.b < 1),
        "spectral_radius": mp.nstr(rho, 20),
        "eigenvalue_moduli": [mp.nstr(v, 15) for v in sorted(eig_abs, reverse=True)],
        "schur_stable": True,
    }


def verify_t1_1() -> dict:
    """Workstream T1.1: Explicit Analytic Non-Vacuity Witness for Theorem 7.3(iii)."""
    # Shared dealer primitives
    abar = R(1, 4)
    A = R(1, 5)
    sF = R(1, 2)
    sX = R(1, 1)
    t = 2 * A * sF * sX                  # 1/5
    Dmin = abar + t                      # 9/20
    Lambda0 = (1 - abar) ** 2 - t ** 2   # 209/400
    assert Lambda0 > 0 and Dmin < 1

    # Population parameters (K = 2, 2K - 2 = 2)
    K = 2
    rbar = R(2, 5)
    rc = R(1, 5)
    Delta = R(1, 50)
    lo, hi = rc - Delta, rc + Delta      # [9/50, 11/50]
    assert 0 <= lo < hi <= rbar < 1

    # Analytic strictly positive weight density g(r) = 1 + r/2
    g = lambda r: 1 + r / 2
    g_min_I = g(lo)                      # 109/100
    g_max_I = g(hi)                      # 111/100
    assert g_min_I > 0

    # Atomic measures Q_A, Q_B with total mass W = 1 in [Wmin, Wbar] = [1, 1]
    Wmin = R(1, 1)
    Wbar = R(1, 1)
    xA = [rc - Delta / 2, rc + Delta / 2]  # [19/100, 21/100]
    aA = [R(1, 2), R(1, 2)]
    xB = [rc - Delta, rc + Delta / 4]      # [9/50, 41/200]
    aB = [R(1, 5), R(4, 5)]

    assert sum(aA) == Wmin and sum(aB) == Wbar
    assert all(lo <= x <= hi for x in xA + xB)
    assert all(q > 0 for q in aA + aB)

    # Exact moment matching through 2K - 2 = 2 and strict inequality at 2K - 1 = 3
    moments = {}
    for m in range(4):
        mA = sum(aA[i] * xA[i] ** m for i in range(K))
        mB = sum(aB[i] * xB[i] ** m for i in range(K))
        moments[f"m={m}"] = {"QA": str(mA), "QB": str(mB), "diff": str(mA - mB)}
        if m <= 2 * K - 2:
            assert mA == mB
        else:
            assert mA != mB

    # Merged primitive weights w_i = g(r_i) q_i
    wA = [aA[i] * g(xA[i]) for i in range(K)]  # [219/400, 221/400]
    wB = [aB[i] * g(xB[i]) for i in range(K)]  # [109/500, 441/500]
    Wg = sum(wA)                               # 11/10
    assert all(w > 0 for w in wA + wB)

    SA_rat = lambda u: sum(wA[i] / (u - xA[i]) for i in range(K))
    SB_rat = lambda u: sum(wB[i] / (u - xB[i]) for i in range(K))

    # Post-cut root of M_A: exact rational DthA = 27/28 (Pythagorean triple: (5/7)^2 - (1/5)^2 = (24/35)^2)
    DthA = R(27, 28)
    sq_DthA = sp_sqrt((DthA - abar) ** 2 - t ** 2)
    assert sq_DthA == R(24, 35)
    k_DthA = simplify(DthA * ((DthA - abar) - sq_DthA) / (2 * A * sX ** 2))
    assert k_DthA == R(27, 392)
    theta = simplify((1 - DthA) / (k_DthA * SA_rat(DthA)))
    assert theta == R(381568, 1059363)
    assert 0 < theta < 1
    assert simplify(DthA - 1 + theta * k_DthA * SA_rat(DthA)) == 0

    # Margins for Theorem 7.3(iii) & CurrentMM.p1_eqcut_iii
    mu = R(1, 4)
    d0 = max(Dmin, rbar) + mu            # 9/20 + 1/4 = 7/10
    assert d0 == R(7, 10) and rbar + mu < 1
    delta1 = DthA - d0                   # 27/28 - 7/10 = 37/140
    assert delta1 == R(37, 140) and delta1 > 0
    nu = R(3, 4)

    # Exact 3rd derivative bound C for f_z(u) = g(u)/(z - u) = (1 + z/2)/(z - u) - 1/2
    # f_z^(3)(u) = 6 * (1 + z/2) / (z - u)^4 <= 6 * (3/2) / (d0 - hi)^4 = 390625/2304
    z_sym, u_sym = sp.symbols("z u", real=True)
    f_zu = (1 + u_sym / 2) / (z_sym - u_sym)
    f_zu_3 = simplify(diff(f_zu, u_sym, 3))
    assert simplify(f_zu_3 - 6 * (1 + z_sym / 2) / (z_sym - u_sym) ** 4) == 0
    C_deriv = simplify(6 * R(3, 2) / (d0 - hi) ** 4)
    assert C_deriv == R(390625, 2304)

    # Interval check of 3rd derivative bound over [d0, 1] x [lo, hi] via z-subdivision
    # (single coarse box attains exact C_deriv at (z=1, u=hi) -> (d0-hi) and rounds outward by 2 ULPs ~ 1e-63;
    # subdividing [d0, 1] into 10 subintervals certifies sup <= 154.29 < 169.5421 = C_deriv).
    u_iv_all = iv.mpf([rat_to_iv(lo).a, rat_to_iv(hi).b])
    C_deriv_lo = rat_to_iv(C_deriv).a
    for k in range(10):
        za = d0 + (1 - d0) * R(k, 10)
        zb = d0 + (1 - d0) * R(k + 1, 10)
        z_iv_sub = iv.mpf([rat_to_iv(za).a, rat_to_iv(zb).b])
        deriv3_iv = iv.mpf(6) * (iv.mpf(1) + z_iv_sub / 2) / (z_iv_sub - u_iv_all) ** 4
        assert deriv3_iv.b <= C_deriv_lo, f"3rd deriv bound failed on [{za}, {zb}]: {deriv3_iv.b} > {C_deriv_lo}"

    # Table S16 / CurrentMM.p1_eqcut_iii extra hypotheses
    s0 = Wmin * g_min_I                  # 109/100
    SA1 = SA_rat(R(1, 1))
    assert SA1 >= s0

    # Lean eta uses (2K-2)! = 2!; paper uses (2K-1)! = 3! = 6
    eta_lean = simplify(2 * Wbar * (C_deriv * (hi - lo) ** 3 / math.factorial(2)))
    eta_paper = simplify(2 * Wbar * (C_deriv * (hi - lo) ** 3 / math.factorial(3)))
    assert eta_lean == R(25, 2304)
    assert eta_lean <= s0 / 2
    e_lean = simplify(eta_lean / (2 * A * sX ** 2))
    small2_lean = simplify(2 * e_lean / nu)
    assert small2_lean == R(125, 1728)
    assert small2_lean <= delta1

    # Explicit Theorem 7.3(iii) bound from CurrentMM.p1_eqcut_iii
    bound_lean = simplify((abar / d0 ** 2 + Wg / (mu ** 2 * s0)) * small2_lean + 4 * eta_lean / s0)
    C_thm_lean = simplify(bound_lean / Delta ** 3)
    e_paper = simplify(eta_paper / (2 * A * sX ** 2))
    bound_paper = simplify((abar / d0 ** 2 + Wg / (mu ** 2 * s0)) * (2 * e_paper / nu) + 4 * eta_paper / s0)
    C_thm_paper = simplify(bound_paper / Delta ** 3)

    # Convert primitives & weights to iv
    abar_iv, A_iv, sF_iv, sX_iv, th_iv = map(rat_to_iv, [abar, A, sF, sX, theta])
    wA_iv = [rat_to_iv(w) for w in wA]
    xA_iv = [rat_to_iv(x) for x in xA]
    wB_iv = [rat_to_iv(w) for w in wB]
    xB_iv = [rat_to_iv(x) for x in xB]

    # Certify derivative lower bounds on ALL of [d0, 1] = [7/10, 1]
    deriv_post_A = certify_deriv_lower_bound(abar_iv, A_iv, sF_iv, sX_iv, th_iv, wA_iv, xA_iv, d0, R(1, 1), nu, 200)
    deriv_post_B = certify_deriv_lower_bound(abar_iv, A_iv, sF_iv, sX_iv, th_iv, wB_iv, xB_iv, d0, R(1, 1), nu, 200)
    deriv_pre_A = certify_deriv_lower_bound(abar_iv, A_iv, sF_iv, sX_iv, iv.mpf(1), wA_iv, xA_iv, d0, R(1, 1), R(2, 5), 200)
    deriv_pre_B = certify_deriv_lower_bound(abar_iv, A_iv, sF_iv, sX_iv, iv.mpf(1), wB_iv, xB_iv, d0, R(1, 1), R(2, 5), 200)

    # Certify ALL four principal roots via interval bisection on [d0, 1]
    # Because F' > 0 on [d0, 1], any root in [d0, 1] has F(z) > 0 for all z in (D, 1],
    # hence is certified to be the LARGEST (principal) root on ALL of (Dmin, 1]!
    D_pre_A_iv = certify_root_bisection(abar_iv, A_iv, sF_iv, sX_iv, iv.mpf(1), wA_iv, xA_iv, mp.mpf(13) / 15, mp.mpf(9) / 10)
    D_pre_B_iv = certify_root_bisection(abar_iv, A_iv, sF_iv, sX_iv, iv.mpf(1), wB_iv, xB_iv, mp.mpf(13) / 15, mp.mpf(9) / 10)
    D_post_A_iv = rat_to_iv(DthA)
    D_post_B_iv = certify_root_bisection(abar_iv, A_iv, sF_iv, sX_iv, th_iv, wB_iv, xB_iv, mp.mpf(27) / 28, mp.mpf(99) / 100)

    # Also certify strict negativity of post-cut F_A and F_B on [Dmin, d0] => post-cut roots are UNIQUE on ALL of (Dmin, 1]!
    post_A_neg_below = True
    post_B_neg_below = True
    for k in range(100):
        a = Dmin + (d0 - Dmin) * R(k, 100)
        b = Dmin + (d0 - Dmin) * R(k + 1, 100)
        # avoid exact endpoint Dmin where disc=0 by starting slightly inside? Check exact Dmin separately!
        if k == 0:
            # F(Dmin; th) = Dmin - 1 + th * kappa_-(Dmin) * S(Dmin)
            # kappa_-(Dmin) = Dmin * (Dmin - abar) / (2 A sX^2) = (9/20)*(1/5)/(2/5) = 9/40
            # On [Dmin, b], kappa_-(z) <= kappa_-(Dmin) = 9/40 and S(z) <= S(Dmin)
            k_max_edge = iv.mpf(9) / 40
            FA_ub = rat_to_iv(b) - 1 + th_iv * k_max_edge * iv_SM(wA_iv, xA_iv, rat_to_iv(Dmin))
            FB_ub = rat_to_iv(b) - 1 + th_iv * k_max_edge * iv_SM(wB_iv, xB_iv, rat_to_iv(Dmin))
            assert FA_ub.b < 0 and FB_ub.b < 0
        else:
            I = iv.mpf([rat_to_iv(a).a, rat_to_iv(b).b])
            assert iv_Fcut(abar_iv, A_iv, sF_iv, sX_iv, th_iv, wA_iv, xA_iv, I).b < 0
            assert iv_Fcut(abar_iv, A_iv, sF_iv, sX_iv, th_iv, wB_iv, xB_iv, I).b < 0

    # Certify exact rational separation of post-cut budgets:
    # S_B(DthA) < S_A(DthA) => F_B(DthA; th) < 0 => D_post_B > DthA
    # AND S_B(1)/S_B(DthA) > S_A(1)/S_A(DthA) => Budget_B(DthA) < Budget_A(DthA)
    # By Theorem 7.3(ii), Budget_B(D_post_B) < Budget_B(DthA) < Budget_A(DthA)!
    assert SB_rat(DthA) < SA_rat(DthA)
    assert SA_rat(1) / SA_rat(DthA) < SB_rat(1) / SB_rat(DthA)
    bud_post_A_exact = simplify(1 - (1 - abar / DthA) * SA_rat(1) / SA_rat(DthA))
    bud_post_B_at_DthA_exact = simplify(1 - (1 - abar / DthA) * SB_rat(1) / SB_rat(DthA))
    assert bud_post_B_at_DthA_exact < bud_post_A_exact

    bud_post_A_iv = iv_post_budget(abar_iv, wA_iv, xA_iv, D_post_A_iv)
    bud_post_B_iv = iv_post_budget(abar_iv, wB_iv, xB_iv, D_post_B_iv)
    bud_gap_iv = bud_post_A_iv - bud_post_B_iv
    assert bud_gap_iv.a > 0, f"Budget gap not certified strictly positive: {bud_gap_iv}"
    assert bud_gap_iv.b <= rat_to_iv(bound_paper).a <= rat_to_iv(bound_lean).a

    bud_pre_A_iv = iv_post_budget(abar_iv, wA_iv, xA_iv, D_pre_A_iv)
    bud_pre_B_iv = iv_post_budget(abar_iv, wB_iv, xB_iv, D_pre_B_iv)
    assert bud_pre_A_iv.b < 1 and bud_pre_B_iv.b < 1

    # Schur stability at all 4 equilibria
    schur_pre_A = certify_schur_stability(abar, A, sF, sX, R(1, 1), wA, xA, D_pre_A_iv)
    schur_pre_B = certify_schur_stability(abar, A, sF, sX, R(1, 1), wB, xB, D_pre_B_iv)
    schur_post_A = certify_schur_stability(abar, A, sF, sX, theta, wA, xA, D_post_A_iv)
    schur_post_B = certify_schur_stability(abar, A, sF, sX, theta, wB, xB, D_post_B_iv)

    return {
        "dealer_primitives": {
            "abar": str(abar), "A": str(A), "sF": str(sF), "sF2": str(sF ** 2),
            "sX": str(sX), "sX2": str(sX ** 2), "t": str(t),
            "Dmin": str(Dmin), "Lambda0": str(Lambda0), "Lambda0_gt_0": True,
        },
        "window_and_density": {
            "K": K, "matched_degree_2K_minus_2": 2 * K - 2,
            "rbar": str(rbar), "rc": str(rc), "Delta_eta": str(Delta),
            "window": [str(lo), str(hi)],
            "g_formula": "1 + r/2", "g_min_on_I": str(g_min_I), "g_max_on_I": str(g_max_I),
        },
        "populations": {
            "Wmin": str(Wmin), "Wbar": str(Wbar), "Wg": str(Wg),
            "QA_weights": [str(q) for q in aA], "QA_nodes": [str(x) for x in xA],
            "QB_weights": [str(q) for q in aB], "QB_nodes": [str(x) for x in xB],
            "MA_weights": [str(w) for w in wA], "MB_weights": [str(w) for w in wB],
            "moments": moments,
        },
        "cut_and_margins": {
            "theta": str(theta), "theta_float": float(theta),
            "mu": str(mu), "d0": str(d0), "delta1": str(delta1), "nu": str(nu),
            "s0": str(s0), "SA_at_1": str(SA1), "SA_at_1_ge_s0": bool(SA1 >= s0),
            "C_deriv_bound": str(C_deriv),
            "eta_lean": str(eta_lean), "eta_lean_le_s0_half": bool(eta_lean <= s0 / 2),
            "s0_half_over_eta_lean": float((s0 / 2) / eta_lean),
            "two_e_over_nu_lean": str(small2_lean),
            "two_e_over_nu_le_delta1": bool(small2_lean <= delta1),
            "delta1_over_two_e_over_nu": float(delta1 / small2_lean),
        },
        "roots_and_isolation": {
            "D_pre_A": iv_to_dict(D_pre_A_iv),
            "D_pre_B": iv_to_dict(D_pre_B_iv),
            "D_post_A_exact": str(DthA),
            "D_post_A": iv_to_dict(D_post_A_iv),
            "D_post_B": iv_to_dict(D_post_B_iv),
            "D_post_B_minus_D_post_A": iv_to_dict(D_post_B_iv - D_post_A_iv),
            "post_roots_unique_on_Dmin_to_1": post_A_neg_below and post_B_neg_below,
            "deriv_post_A": deriv_post_A,
            "deriv_post_B": deriv_post_B,
            "deriv_pre_A": deriv_pre_A,
            "deriv_pre_B": deriv_pre_B,
        },
        "budgets_and_theorem_7_3_iii_bound": {
            "S_star_pre_A": iv_to_dict(bud_pre_A_iv),
            "S_star_pre_B": iv_to_dict(bud_pre_B_iv),
            "S_star_post_A_exact": str(bud_post_A_exact),
            "S_star_post_A": iv_to_dict(bud_post_A_iv),
            "S_star_post_B_at_DthA_exact": str(bud_post_B_at_DthA_exact),
            "S_star_post_B": iv_to_dict(bud_post_B_iv),
            "actual_gap_MA_minus_MB": iv_to_dict(bud_gap_iv),
            "strictly_nonzero_composition_effect": bool(bud_gap_iv.a > 0),
            "theorem_7_3_iii_bound_paper": str(bound_paper),
            "theorem_7_3_iii_bound_paper_float": float(bound_paper),
            "theorem_7_3_iii_C_paper": float(C_thm_paper),
            "theorem_7_3_iii_bound_lean": str(bound_lean),
            "theorem_7_3_iii_bound_lean_float": float(bound_lean),
            "theorem_7_3_iii_C_lean": float(C_thm_lean),
            "actual_gap_le_paper_bound": bool(bud_gap_iv.b <= rat_to_iv(bound_paper).a),
            "actual_gap_le_lean_bound": bool(bud_gap_iv.b <= rat_to_iv(bound_lean).a),
        },
        "schur_stability": {
            "pre_A": schur_pre_A, "pre_B": schur_pre_B,
            "post_A": schur_post_A, "post_B": schur_post_B,
        },
    }


def verify_t1_2() -> dict:
    """Workstream T1.2: Explicit Analytic Before/After Pilot Witness for Theorem 7.5(iv)."""
    # Shared dealer primitives
    abar = R(1, 4)
    A = R(1, 5)
    sF = R(1, 2)
    sX = R(1, 1)
    t = 2 * A * sF * sX                  # 1/5
    c_deal = 2 * A * sF ** 2             # 1/10
    Dmin = abar + t                      # 9/20
    Lambda0 = (1 - abar) ** 2 - t ** 2   # 209/400
    assert Lambda0 > 0 and Dmin < 1

    # Retained group 0 and Removed group 1
    r0, r1 = R(1, 10), R(2, 5)
    w0, w1 = R(121, 270), R(4753, 8073)
    assert w0 > 0 and w1 > 0 and r0 != abar

    rbar = R(2, 5)
    mu = R(3, 10)
    d0 = max(Dmin, rbar) + mu            # 9/20 + 3/10 = 3/4
    assert d0 == R(3, 4) and rbar + mu == R(7, 10) < 1
    delta1 = R(1, 10)
    nu = R(1, 3)
    Wmin = R(2, 5)
    Wbar = R(11, 10)
    m_stab = R(1, 2)

    W_ret = w0
    W_full = w0 + w1
    assert Wmin <= W_ret <= Wbar
    assert Wmin <= W_full <= Wbar

    # Exact rational roots D (pre-pilot) and D' (post-pilot)
    D = R(13, 15)
    D_prime = R(27, 28)
    assert D_prime > D and D - delta1 >= d0 and D_prime - delta1 >= d0

    sq_D = sp_sqrt((D - abar) ** 2 - t ** 2)
    sq_Dp = sp_sqrt((D_prime - abar) ** 2 - t ** 2)
    assert sq_D == R(7, 12) and sq_Dp == R(24, 35)
    k_D = simplify(D * ((D - abar) - sq_D) / (2 * A * sX ** 2))
    k_Dp = simplify(D_prime * ((D_prime - abar) - sq_Dp) / (2 * A * sX ** 2))
    assert k_D == R(13, 180) and k_Dp == R(27, 392)

    S_full = lambda u: w0 / (u - r0) + w1 / (u - r1)
    S_ret = lambda u: w0 / (u - r0)
    assert simplify(D - 1 + k_D * S_full(D)) == 0
    assert simplify(D_prime - 1 + k_Dp * S_ret(D_prime)) == 0

    # Effective budgets at both roots
    bud_pre = simplify(1 - (1 - abar / D) * S_full(1) / S_full(D))
    bud_post = simplify(1 - (1 - abar / D_prime) * S_ret(1) / S_ret(D_prime))
    # Also verify reduced-form formula directly
    bud_pre_red = simplify(abar / D + (k_D / D) * (w0 * (D - abar) / ((D - r0) * (1 - r0)) + w1 * (D - abar) / ((D - r1) * (1 - r1))))
    bud_post_red = simplify(abar / D_prime + (k_Dp / D_prime) * (w0 * (D_prime - abar) / ((D_prime - r0) * (1 - r0))))
    assert bud_pre == bud_pre_red == R(1499267, 3487536)
    assert bud_post == bud_post_red == R(491, 1701)
    assert bud_pre <= 1 - m_stab and bud_post <= 1 - m_stab

    # First AR coefficients phi_0 = 1 + abar - D
    phi0_pre = simplify(abar / D + (k_D / D) * (w0 * (D - abar) / (D - r0) + w1 * (D - abar) / (D - r1)))
    phi0_post = simplify(abar / D_prime + (k_Dp / D_prime) * (w0 * (D_prime - abar) / (D_prime - r0)))
    assert phi0_pre == 1 + abar - D == R(23, 60)
    assert phi0_post == 1 + abar - D_prime == R(2, 7)

    # Interval certification of derivatives on ALL of [d0, 1] = [3/4, 1]
    abar_iv, A_iv, sF_iv, sX_iv = map(rat_to_iv, [abar, A, sF, sX])
    w_full_iv = [rat_to_iv(w0), rat_to_iv(w1)]
    r_full_iv = [rat_to_iv(r0), rat_to_iv(r1)]
    w_ret_iv = [rat_to_iv(w0)]
    r_ret_iv = [rat_to_iv(r0)]

    deriv_pre = certify_deriv_lower_bound(abar_iv, A_iv, sF_iv, sX_iv, iv.mpf(1), w_full_iv, r_full_iv, d0, R(1, 1), nu, 200)
    deriv_post = certify_deriv_lower_bound(abar_iv, A_iv, sF_iv, sX_iv, iv.mpf(1), w_ret_iv, r_ret_iv, d0, R(1, 1), nu, 200)

    # Schur stability at both roots
    schur_pre = certify_schur_stability(abar, A, sF, sX, R(1, 1), [w0, w1], [r0, r1], rat_to_iv(D))
    schur_post = certify_schur_stability(abar, A, sF, sX, R(1, 1), [w0], [r0], rat_to_iv(D_prime))

    # Symbolic proof for general m >= 0 AND certified ball-arithmetic verification for m = 0..8
    m_sym = sp.Symbol("m", integer=True, nonnegative=True)
    kt_pre_sym = w0 * r0 ** m_sym * (D - abar) / (D - r0) + w1 * r1 ** m_sym * (D - abar) / (D - r1)
    kt_post_sym = w0 * r0 ** m_sym * (D_prime - abar) / (D_prime - r0)
    # Exact geometric sum: sum_{n >= 0} kt'_{m+n} / D^{n+1} = w0 r0^m ((D'-a)/(D'-r0)) / (D - r0)
    series_sym = simplify(w0 * r0 ** m_sym * ((D_prime - abar) / (D_prime - r0)) / (D - r0))
    corr_term_sym = simplify((D_prime - D) * series_sym)
    rhs_sym = simplify(kt_pre_sym - ((D - abar) / (D_prime - abar)) * (kt_post_sym + corr_term_sym))
    true_removed_sym = simplify(w1 * r1 ** m_sym * (D - abar) / (D - r1))
    naive_bias_sym = simplify((kt_pre_sym - kt_post_sym) - true_removed_sym)

    assert simplify(rhs_sym - true_removed_sym) == 0
    assert simplify(series_sym - R(100, 207) * R(1, 10) ** m_sym) == 0
    assert simplify(corr_term_sym - R(205, 4347) * R(1, 10) ** m_sym) == 0
    assert simplify(naive_bias_sym - (-R(41, 4140) * R(1, 10) ** m_sym)) == 0

    moment_checks = []
    D_iv = rat_to_iv(D)
    Dp_iv = rat_to_iv(D_prime)
    r0_iv, r1_iv = rat_to_iv(r0), rat_to_iv(r1)
    w0_iv, w1_iv = rat_to_iv(w0), rat_to_iv(w1)
    ratio_r0_D = r0_iv / D_iv  # 3/26 < 1

    for m in range(9):
        kt_pre_m = simplify(kt_pre_sym.subs(m_sym, m))
        kt_post_m = simplify(kt_post_sym.subs(m_sym, m))
        true_m = simplify(true_removed_sym.subs(m_sym, m))
        naive_m = simplify(kt_pre_m - kt_post_m)
        corr_m = simplify(corr_term_sym.subs(m_sym, m))
        rhs_m = simplify(rhs_sym.subs(m_sym, m))
        assert rhs_m == true_m and corr_m > 0 and naive_m != true_m

        # Independent interval verification via N = 60 partial sum + exact geometric tail enclosure
        N_terms = 60
        psum = iv.mpf(0)
        for n in range(N_terms):
            ktp_mn = w0_iv * (r0_iv ** (m + n)) * ((Dp_iv - abar_iv) / (Dp_iv - r0_iv))
            psum += ktp_mn / (D_iv ** (n + 1))
        tail_exact_encl = (w0_iv * (r0_iv ** (m + N_terms)) * ((Dp_iv - abar_iv) / (Dp_iv - r0_iv)) / (D_iv ** (N_terms + 1))) / (iv.mpf(1) - ratio_r0_D)
        series_iv = psum + tail_exact_encl
        rhs_iv = (w0_iv * r0_iv ** m * (D_iv - abar_iv) / (D_iv - r0_iv) + w1_iv * r1_iv ** m * (D_iv - abar_iv) / (D_iv - r1_iv)) - ((D_iv - abar_iv) / (Dp_iv - abar_iv)) * (w0_iv * r0_iv ** m * (Dp_iv - abar_iv) / (Dp_iv - r0_iv) + (Dp_iv - D_iv) * series_iv)
        true_iv = w1_iv * (r1_iv ** m) * (D_iv - abar_iv) / (D_iv - r1_iv)
        err_iv = rhs_iv - true_iv
        assert err_iv.a <= 0 <= err_iv.b and abs(err_iv.a) < mp.mpf("1e-55") and abs(err_iv.b) < mp.mpf("1e-55")

        moment_checks.append({
            "m": m,
            "tilde_k_m_pre": str(kt_pre_m),
            "tilde_k_m_post": str(kt_post_m),
            "true_removed_eff_moment": str(true_m),
            "naive_diff": str(naive_m),
            "naive_minus_true": str(naive_m - true_m),
            "correction_term": str(corr_m),
            "exact_identity_holds": True,
            "iv_residual_enclosure": iv_to_dict(err_iv, 10),
        })

    return {
        "dealer_primitives": {
            "abar": str(abar), "A": str(A), "sF": str(sF), "sF2": str(sF ** 2),
            "sX": str(sX), "sX2": str(sX ** 2), "t": str(t), "c": str(c_deal),
            "Dmin": str(Dmin), "Lambda0": str(Lambda0), "Lambda0_gt_0": True,
        },
        "populations": {
            "retained_group": {"r0": str(r0), "w0": str(w0), "w0_float": float(w0)},
            "removed_group": {"r1": str(r1), "w1": str(w1), "w1_float": float(w1)},
            "W_ret": str(W_ret), "W_full": str(W_full),
            "Wmin": str(Wmin), "Wbar": str(Wbar),
            "r0_ne_abar": bool(r0 != abar),
        },
        "margins_and_roots": {
            "rbar": str(rbar), "mu": str(mu), "d0_f": str(d0), "rbar_plus_mu_lt_1": bool(rbar + mu < 1),
            "delta1": str(delta1), "nu": str(nu), "m_stability": str(m_stab),
            "D_pre": str(D), "D_pre_float": float(D), "kappa_pre": str(k_D),
            "D_post": str(D_prime), "D_post_float": float(D_prime), "kappa_post": str(k_Dp),
            "D_post_minus_D_pre": str(D_prime - D), "D_post_gt_D_pre": True,
            "phi0_pre": str(phi0_pre), "phi0_post": str(phi0_post),
            "budget_pre": str(bud_pre), "budget_pre_float": float(bud_pre),
            "budget_post": str(bud_post), "budget_post_float": float(bud_post),
            "both_budgets_le_1_minus_m": bool(bud_pre <= 1 - m_stab and bud_post <= 1 - m_stab),
            "deriv_pre": deriv_pre,
            "deriv_post": deriv_post,
        },
        "schur_stability": {
            "pre_pilot": schur_pre,
            "post_pilot": schur_post,
        },
        "moment_correction_identity": {
            "symbolic_series_closed_form": "(100/207) * (1/10)^m",
            "symbolic_correction_term": "(205/4347) * (1/10)^m > 0 for all m >= 0",
            "symbolic_naive_bias": "-(41/4140) * (1/10)^m < 0 for all m >= 0",
            "symbolic_identity_verified_all_m": True,
            "m_0_to_8_certified": moment_checks,
        },
    }


def main() -> None:
    out_dir = Path(__file__).resolve().parent
    cert = {
        "precision_digits": 65,
        "T1_1_Theorem_7_3_iii": verify_t1_1(),
        "T1_2_Theorem_7_5_iv": verify_t1_2(),
    }
    out_path = out_dir / "t1_witness_certificates.json"
    out_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"ALL CERTIFICATES PASSED! Saved to: {out_path}")

    t1 = cert["T1_1_Theorem_7_3_iii"]
    t2 = cert["T1_2_Theorem_7_5_iv"]
    print("\n--- T1.1 Summary (Theorem 7.3(iii)) ---")
    print("  D_pre_A  =", t1["roots_and_isolation"]["D_pre_A"]["mid"])
    print("  D_pre_B  =", t1["roots_and_isolation"]["D_pre_B"]["mid"])
    print("  D_post_A =", t1["roots_and_isolation"]["D_post_A_exact"], "=", t1["roots_and_isolation"]["D_post_A"]["mid"])
    print("  D_post_B =", t1["roots_and_isolation"]["D_post_B"]["mid"])
    print("  min dF_A(post) >=", t1["roots_and_isolation"]["deriv_post_A"]["certified_min_deriv_lower_bound"], "> nu =", t1["cut_and_margins"]["nu"])
    print("  S*_theta(MA) =", t1["budgets_and_theorem_7_3_iii_bound"]["S_star_post_A"]["mid"])
    print("  S*_theta(MB) =", t1["budgets_and_theorem_7_3_iii_bound"]["S_star_post_B"]["mid"])
    print("  Gap MA - MB  =", t1["budgets_and_theorem_7_3_iii_bound"]["actual_gap_MA_minus_MB"]["mid"],
          "(width:", t1["budgets_and_theorem_7_3_iii_bound"]["actual_gap_MA_minus_MB"]["width"], ")")
    print("  Paper bound  =", t1["budgets_and_theorem_7_3_iii_bound"]["theorem_7_3_iii_bound_paper_float"])
    print("  Lean bound   =", t1["budgets_and_theorem_7_3_iii_bound"]["theorem_7_3_iii_bound_lean_float"])

    print("\n--- T1.2 Summary (Theorem 7.5(iv)) ---")
    print("  D_pre  =", t2["margins_and_roots"]["D_pre"], "bud_pre =", t2["margins_and_roots"]["budget_pre_float"])
    print("  D_post =", t2["margins_and_roots"]["D_post"], "bud_post =", t2["margins_and_roots"]["budget_post_float"])
    print("  min dF_pre >=", t2["margins_and_roots"]["deriv_pre"]["certified_min_deriv_lower_bound"], "> nu =", t2["margins_and_roots"]["nu"])
    print("  min dF_post >=", t2["margins_and_roots"]["deriv_post"]["certified_min_deriv_lower_bound"], "> nu =", t2["margins_and_roots"]["nu"])
    print("  Schur rho pre =", t2["schur_stability"]["pre_pilot"]["spectral_radius"],
          "post =", t2["schur_stability"]["post_pilot"]["spectral_radius"])
    print("  m=0: true =", t2["moment_correction_identity"]["m_0_to_8_certified"][0]["true_removed_eff_moment"],
          "naive =", t2["moment_correction_identity"]["m_0_to_8_certified"][0]["naive_diff"],
          "corr =", t2["moment_correction_identity"]["m_0_to_8_certified"][0]["correction_term"])


if __name__ == "__main__":
    main()
