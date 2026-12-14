#!/usr/bin/env python3
"""
Workstream T3 (Paper 1: "When Can Prices Guide Trading Restrictions?")
Symbolic (SymPy) and high-precision numerical (mpmath/NumPy/SciPy) verification
of all five priority-ordered relaxations:
  1. Heterogeneous impact (aggregation-failure & weighted-survival boundary)
  2. Misspecified / estimated dealer knowledge of S_M
  3. Bounded endogenous retained-rule responses
  4. Multiple-root regions & branch switching (with exact Pythagorean witness)
  5. Zero / vanishing weights (uniform-cut stability vs near-pole spike & K->K-1 degeneracy)
"""

from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Dict, List, Tuple

import mpmath as mp
import numpy as np
import scipy.integrate as spi
import sympy as sp

mp.mp.dps = 50


# ---------------------------------------------------------------------------
# Dealer equilibrium primitives (exact mpmath)
# ---------------------------------------------------------------------------

def d_min_mp(a_bar: mp.mpf, A: mp.mpf, sigma_F: mp.mpf, sigma_xi: mp.mpf) -> mp.mpf:
    return a_bar + 2 * A * sigma_F * sigma_xi


def kappa_minus_mp(D: mp.mpf, a_bar: mp.mpf, A: mp.mpf, sigma_F: mp.mpf, sigma_xi: mp.mpf) -> mp.mpf:
    y = D - a_bar
    t = 2 * A * sigma_F * sigma_xi
    s = mp.sqrt(y * y - t * t)
    return D * (y - s) / (2 * A * sigma_xi * sigma_xi)


def kappa_minus_deriv_mp(D: mp.mpf, a_bar: mp.mpf, A: mp.mpf, sigma_F: mp.mpf, sigma_xi: mp.mpf) -> mp.mpf:
    y = D - a_bar
    t = 2 * A * sigma_F * sigma_xi
    s = mp.sqrt(y * y - t * t)
    return (y - s) * (1 - D / s) / (2 * A * sigma_xi * sigma_xi)


def kappa_minus_deriv2_mp(D: mp.mpf, a_bar: mp.mpf, A: mp.mpf, sigma_F: mp.mpf, sigma_xi: mp.mpf) -> mp.mpf:
    y = D - a_bar
    t = 2 * A * sigma_F * sigma_xi
    s = mp.sqrt(y * y - t * t)
    return (t * t / s) * (D / (s * s) - 2 / (y + s)) / (2 * A * sigma_xi * sigma_xi)


def S_M_mp(D: mp.mpf, weights: List[mp.mpf], rates: List[mp.mpf]) -> mp.mpf:
    return sum(w / (D - r) for w, r in zip(weights, rates))


def S_M_deriv_mp(D: mp.mpf, weights: List[mp.mpf], rates: List[mp.mpf]) -> mp.mpf:
    return -sum(w / ((D - r) ** 2) for w, r in zip(weights, rates))


def S_M_deriv2_mp(D: mp.mpf, weights: List[mp.mpf], rates: List[mp.mpf]) -> mp.mpf:
    return 2 * sum(w / ((D - r) ** 3) for w, r in zip(weights, rates))


def F_eq_mp(
    D: mp.mpf,
    theta: mp.mpf,
    weights: List[mp.mpf],
    rates: List[mp.mpf],
    a_bar: mp.mpf,
    A: mp.mpf,
    sigma_F: mp.mpf,
    sigma_xi: mp.mpf,
) -> mp.mpf:
    return D - 1 + theta * kappa_minus_mp(D, a_bar, A, sigma_F, sigma_xi) * S_M_mp(D, weights, rates)


def F_eq_deriv_mp(
    D: mp.mpf,
    theta: mp.mpf,
    weights: List[mp.mpf],
    rates: List[mp.mpf],
    a_bar: mp.mpf,
    A: mp.mpf,
    sigma_F: mp.mpf,
    sigma_xi: mp.mpf,
) -> mp.mpf:
    km = kappa_minus_mp(D, a_bar, A, sigma_F, sigma_xi)
    kmp = kappa_minus_deriv_mp(D, a_bar, A, sigma_F, sigma_xi)
    sm = S_M_mp(D, weights, rates)
    smp = S_M_deriv_mp(D, weights, rates)
    return 1 + theta * (kmp * sm + km * smp)


def F_eq_deriv2_mp(
    D: mp.mpf,
    theta: mp.mpf,
    weights: List[mp.mpf],
    rates: List[mp.mpf],
    a_bar: mp.mpf,
    A: mp.mpf,
    sigma_F: mp.mpf,
    sigma_xi: mp.mpf,
) -> mp.mpf:
    km = kappa_minus_mp(D, a_bar, A, sigma_F, sigma_xi)
    kmp = kappa_minus_deriv_mp(D, a_bar, A, sigma_F, sigma_xi)
    kmpp = kappa_minus_deriv2_mp(D, a_bar, A, sigma_F, sigma_xi)
    sm = S_M_mp(D, weights, rates)
    smp = S_M_deriv_mp(D, weights, rates)
    smpp = S_M_deriv2_mp(D, weights, rates)
    return theta * (kmpp * sm + 2 * kmp * smp + km * smpp)


def S_star_mp(D: mp.mpf, a_bar: mp.mpf, weights: List[mp.mpf], rates: List[mp.mpf]) -> mp.mpf:
    return 1 - (1 - a_bar / D) * S_M_mp(mp.mpf(1), weights, rates) / S_M_mp(D, weights, rates)


def bisect_root(func, lo: mp.mpf, hi: mp.mpf, iters: int = 200) -> mp.mpf:
    flo = func(lo)
    fhi = func(hi)
    if flo == 0:
        return lo
    if fhi == 0:
        return hi
    assert flo * fhi < 0, f"No sign change: f({lo})={flo}, f({hi})={fhi}"
    for _ in range(iters):
        mid = (lo + hi) / 2
        fmid = func(mid)
        if fmid == 0:
            return mid
        if flo * fmid < 0:
            hi = mid
            fhi = fmid
        else:
            lo = mid
            flo = fmid
    return (lo + hi) / 2


def find_convex_minimizer(deriv_func, lo: mp.mpf, hi: mp.mpf) -> mp.mpf:
    """Find unique minimizer of strictly convex F on (lo, hi] where F' increases."""
    d_hi = deriv_func(hi)
    if d_hi <= 0:
        return hi
    # Push lo slightly right until finite negative derivative
    eps = mp.mpf("1e-12")
    a = lo + eps
    while deriv_func(a) >= 0 and eps > mp.mpf("1e-35"):
        eps /= 10
        a = lo + eps
    if deriv_func(a) >= 0:
        return a
    return bisect_root(deriv_func, a, hi)


def find_all_roots_strict_convex(
    F_func,
    Fp_func,
    D_star: mp.mpf,
) -> Tuple[mp.mpf, mp.mpf, List[mp.mpf]]:
    """Return (D_v, m_val, roots) for strictly convex F on (D_star, 1] with F(1) > 0."""
    D_v = find_convex_minimizer(Fp_func, D_star, mp.mpf(1))
    m_val = F_func(D_v)
    roots: List[mp.mpf] = []
    if m_val > mp.mpf("1e-40"):
        return D_v, m_val, []
    if abs(m_val) <= mp.mpf("1e-40"):
        return D_v, m_val, [D_v]
    # Right root in (D_v, 1)
    r_plus = bisect_root(F_func, D_v, mp.mpf(1))
    # Left root in (D_star, D_v) iff F approaches > 0 near D_star
    eps = mp.mpf("1e-12")
    left_pt = D_star + eps
    while left_pt >= D_v:
        eps /= 10
        left_pt = D_star + eps
    if F_func(left_pt) > 0:
        r_minus = bisect_root(F_func, left_pt, D_v)
        roots = [r_minus, r_plus]
    else:
        roots = [r_plus]
    return D_v, m_val, roots


# ---------------------------------------------------------------------------
# Priority 1: Heterogeneous Impact
# ---------------------------------------------------------------------------

def verify_priority_1() -> Dict:
    out: Dict = {}

    # 1A. Symbolic verification of additive repricing error identity and swapped-impact counterexample
    theta, delta, kmin, kmax, kbar, q1c, q2c = sp.symbols(
        "theta delta kmin kmax kbar q1c q2c", positive=True
    )
    a, a_p = sp.symbols("a a_p", real=True)
    # Economy 1: kappa = (kmin, kmax), q_i = q_ic / kappa_i
    S1_post = a_p + theta * ((kmin + delta) * (q1c / kmin) + (kmax + delta) * (q2c / kmax))
    # Economy 2: kappa = (kmax, kmin)
    S2_post = a_p + theta * ((kmax + delta) * (q1c / kmax) + (kmin + delta) * (q2c / kmin))
    gap_1A = sp.simplify(S1_post - S2_post)
    expected_1A = theta * delta * (q1c - q2c) * (kmax - kmin) / (kmin * kmax)
    assert sp.simplify(gap_1A - expected_1A) == 0, f"1A mismatch: {gap_1A} vs {expected_1A}"

    # Homogeneous prediction error identity
    S_hom = a_p + theta * (1 + delta / kbar) * (q1c + q2c)
    err_1 = sp.simplify(S1_post - S_hom)
    expected_err = theta * delta * (q1c * (kbar - kmin) / (kbar * kmin) + q2c * (kbar - kmax) / (kbar * kmax))
    assert sp.simplify(err_1 - expected_err) == 0

    # 1B. Symbolic verification of uniform cap counterexample
    qc = sp.symbols("qc", positive=True)
    # E1: homogeneous (kmax, kmax), q = (qc/kmax, qc/kmax), cap = qc/kmax -> untouched
    S1_cap = a + kmax * (qc / kmax) + kmax * (qc / kmax)
    # E2: heterogeneous (kmin, kmax), q = (qc/kmin, qc/kmax), cap = qc/kmax -> class 1 capped
    S2_cap = a + kmin * (qc / kmax) + kmax * (qc / kmax)
    gap_1B = sp.simplify(S1_cap - S2_cap)
    expected_1B = qc * (kmax - kmin) / kmax
    assert sp.simplify(gap_1B - expected_1B) == 0

    # Numerical check of Counterexamples 1A & 1B over lags m = 0..50
    r1, r2 = mp.mpf("0.3"), mp.mpf("0.7")
    q1c_v, q2c_v = mp.mpf("0.30"), mp.mpf("0.10")
    kmin_v, kmax_v = mp.mpf("0.5"), mp.mpf("1.5")
    kbar_v = (kmin_v + kmax_v) / 2
    delta_v = mp.mpf("-0.2")
    theta_v = mp.mpf("0.5")
    w1c_v, w2c_v = q1c_v * (1 - r1), q2c_v * (1 - r2)

    # Check identical kernels for m=0..50
    max_kernel_diff_1A = mp.mpf(0)
    for m in range(51):
        km1 = kmin_v * (w1c_v / kmin_v) * (r1 ** m) + kmax_v * (w2c_v / kmax_v) * (r2 ** m)
        km2 = kmax_v * (w1c_v / kmax_v) * (r1 ** m) + kmin_v * (w2c_v / kmin_v) * (r2 ** m)
        max_kernel_diff_1A = max(max_kernel_diff_1A, abs(km1 - km2))

    # Post-cut budgets under additive repricing delta_v
    a_v = mp.mpf("0.3")
    S1_1A = a_v + theta_v * ((kmin_v + delta_v) * (q1c_v / kmin_v) + (kmax_v + delta_v) * (q2c_v / kmax_v))
    S2_1A = a_v + theta_v * ((kmax_v + delta_v) * (q1c_v / kmax_v) + (kmin_v + delta_v) * (q2c_v / kmin_v))
    S_hom_1A = a_v + theta_v * (1 + delta_v / kbar_v) * (q1c_v + q2c_v)
    upper_bound_1A = theta_v * abs(delta_v) * (q1c_v + q2c_v) * (kmax_v - kmin_v) / (kbar_v * kmin_v)
    assert abs(S1_1A - S_hom_1A) <= upper_bound_1A
    assert abs(S2_1A - S_hom_1A) <= upper_bound_1A

    # 1C. Endogenous dealer equilibrium with non-proportional class impact:
    # kappa_i(D) = alpha_i * kappa_-(D) + c_i
    # Compare proportional (c_i = 0) vs non-proportional (alpha_i = 1, c_i heterogeneous)
    a_bar, A, sigma_F, sigma_xi = mp.mpf("0.3"), mp.mpf("0.3"), mp.mpf("1.0"), mp.mpf("0.5")
    D0 = mp.mpf("0.8")
    km0 = kappa_minus_mp(D0, a_bar, A, sigma_F, sigma_xi)  # 8/15
    # Pre-cut impact-weighted target S_{M_check}(D0) = (1 - D0) = 0.2
    # Choose two distinct rates r1=0.2, r2=0.5 with unequal check-weights w1c, w2c:
    # w1c/(0.8-0.2) + w2c/(0.8-0.5) = 0.2 -> take w1c = 0.09 (contrib 0.15), w2c = 0.015 (contrib 0.05) -> sum = 0.20!
    r_eq = [mp.mpf("0.2"), mp.mpf("0.5")]
    wc_eq = [mp.mpf("0.09"), mp.mpf("0.015")]
    assert abs(S_M_mp(D0, wc_eq, r_eq) - (1 - D0)) < mp.mpf("1e-45")

    # (i) Proportional check: kappa_i(D) = e_i * kappa_-(D), two distinct e vectors give identical D_theta
    e_A = [mp.mpf("0.5"), mp.mpf("1.5")]
    e_B = [mp.mpf("1.5"), mp.mpf("0.5")]
    w_prop_A = [wc / (e * km0) for wc, e in zip(wc_eq, e_A)]
    w_prop_B = [wc / (e * km0) for wc, e in zip(wc_eq, e_B)]
    theta_cut = mp.mpf("0.5")

    def F_prop(D, e_vec, w_vec):
        km = kappa_minus_mp(D, a_bar, A, sigma_F, sigma_xi)
        return D - 1 + theta_cut * sum(e * km * w / (D - r) for e, w, r in zip(e_vec, w_vec, r_eq))

    D_prop_A = bisect_root(lambda D: F_prop(D, e_A, w_prop_A), D0, mp.mpf(1))
    D_prop_B = bisect_root(lambda D: F_prop(D, e_B, w_prop_B), D0, mp.mpf(1))
    prop_diff = abs(D_prop_A - D_prop_B)
    assert prop_diff < mp.mpf("1e-45")

    # (ii) Non-proportional check: kappa_i(D) = kappa_-(D) + c_i with swapped (c1, c2) = (0, dc) vs (dc, 0)
    # Pre-cut impact is km0 + c_i, primitive weights w_i = wc_i / (km0 + c_i), so pre-cut M_check is IDENTICAL!
    sweep_1C = []
    for dc_str in ["0.05", "0.10", "0.20", "0.40", "0.80"]:
        dc = mp.mpf(dc_str)
        c_E1 = [mp.mpf(0), dc]
        c_E2 = [dc, mp.mpf(0)]
        w_E1 = [wc / (km0 + c) for wc, c in zip(wc_eq, c_E1)]
        w_E2 = [wc / (km0 + c) for wc, c in zip(wc_eq, c_E2)]
        kmin_c = km0
        kmax_c = km0 + dc
        kbar_c = (kmin_c + kmax_c) / 2

        def F_nonprop(D, c_vec, w_vec, th):
            km = kappa_minus_mp(D, a_bar, A, sigma_F, sigma_xi)
            return D - 1 + th * sum((km + c) * w / (D - r) for c, w, r in zip(c_vec, w_vec, r_eq))

        # Verify D0 is exact pre-cut root for both
        assert abs(F_nonprop(D0, c_E1, w_E1, mp.mpf(1))) < mp.mpf("1e-45")
        assert abs(F_nonprop(D0, c_E2, w_E2, mp.mpf(1))) < mp.mpf("1e-45")

        # Post-cut roots at theta = 0.5
        D_E1 = bisect_root(lambda D: F_nonprop(D, c_E1, w_E1, theta_cut), D0, mp.mpf(1))
        D_E2 = bisect_root(lambda D: F_nonprop(D, c_E2, w_E2, theta_cut), D0, mp.mpf(1))

        # Post-cut effective budgets: S*_theta = a_bar/D + theta * (D-a_bar)/D * sum (km(D)+c_i)*w_i/((D-r_i)(1-r_i))
        def S_het_budget(D, c_vec, w_vec, th):
            km = kappa_minus_mp(D, a_bar, A, sigma_F, sigma_xi)
            return a_bar / D + th * (D - a_bar) / D * sum(
                (km + c) * w / ((D - r) * (1 - r)) for c, w, r in zip(c_vec, w_vec, r_eq)
            )

        B_E1 = S_het_budget(D_E1, c_E1, w_E1, theta_cut)
        B_E2 = S_het_budget(D_E2, c_E2, w_E2, theta_cut)

        # Also check homogeneous reference (c_i = dc/2 for both)
        c_hom = [dc / 2, dc / 2]
        w_hom = [wc / kbar_c for wc in wc_eq]
        D_hom = bisect_root(lambda D: F_nonprop(D, c_hom, w_hom, theta_cut), D0, mp.mpf(1))
        B_hom = S_het_budget(D_hom, c_hom, w_hom, theta_cut)

        sweep_1C.append({
            "delta_kappa": float(dc),
            "delta_kappa_over_kbar": float(dc / kbar_c),
            "D_theta_E1": float(D_E1),
            "D_theta_E2": float(D_E2),
            "root_gap": float(abs(D_E1 - D_E2)),
            "budget_E1": float(B_E1),
            "budget_E2": float(B_E2),
            "budget_gap": float(abs(B_E1 - B_E2)),
            "gap_over_dk_over_kbar": float(abs(B_E1 - B_E2) / (dc / kbar_c)),
            "err_E1_vs_hom": float(abs(B_E1 - B_hom)),
            "err_E2_vs_hom": float(abs(B_E2 - B_hom)),
        })

    out["symbolic_checks_passed"] = True
    out["counterexample_1A"] = {
        "max_kernel_diff_lags_0_to_50": float(max_kernel_diff_1A),
        "S1_post": float(S1_1A),
        "S2_post": float(S2_1A),
        "exact_gap": float(abs(S1_1A - S2_1A)),
        "formula_gap": float(theta_v * abs(delta_v) * abs(q1c_v - q2c_v) * (kmax_v - kmin_v) / (kmin_v * kmax_v)),
        "hom_prediction": float(S_hom_1A),
        "bias_upper_bound": float(upper_bound_1A),
    }
    out["counterexample_1B_cap"] = {
        "exact_gap_formula": str(gap_1B),
        "numeric_example_gap_at_qc02_kmin05_kmax15": float(mp.mpf("0.2") * (mp.mpf("1.5") - mp.mpf("0.5")) / mp.mpf("1.5")),
    }
    out["proportional_routing_root_diff"] = float(prop_diff)
    out["counterexample_1C_endogenous_dealer_sweep"] = sweep_1C
    return out


# ---------------------------------------------------------------------------
# Priority 2: Misspecified / Estimated Dealer Knowledge of S_M
# ---------------------------------------------------------------------------

def verify_priority_2() -> Dict:
    out: Dict = {}

    # 2A. Exact symbolic verification of misspecified reduced-form recursion and S*_{theta,real}
    a_bar_s, Dhat_s, khat_s, theta_s, delta_s = sp.symbols("a_bar Dhat khat theta delta", real=True)
    w1_s, w2_s, r1_s, r2_s = sp.symbols("w1 w2 r1 r2", real=True)
    SM_Dhat = w1_s / (Dhat_s - r1_s) + w2_s / (Dhat_s - r2_s)
    SM_1 = w1_s / (1 - r1_s) + w2_s / (1 - r2_s)
    Shat_Dhat = SM_Dhat + delta_s
    # Dealer equilibrium condition: 1 - Dhat = theta * khat * Shat_Dhat
    # So theta * khat = (1 - Dhat) / Shat_Dhat
    D_real = 1 - theta_s * khat_s * SM_Dhat
    # Check D_real = Dhat + theta * khat * delta when 1 - Dhat = theta * khat * (SM_Dhat + delta)
    D_real_sub = sp.simplify(D_real.subs(theta_s * khat_s, (1 - Dhat_s) / Shat_Dhat))
    D_real_alt = sp.simplify(Dhat_s + ((1 - Dhat_s) / Shat_Dhat) * delta_s)
    assert sp.simplify(D_real_sub - D_real_alt) == 0

    # Direct sum of effective budget from closed-loop recursion:
    S_real_direct = a_bar_s / D_real + (theta_s * khat_s * (Dhat_s - a_bar_s) / D_real) * (
        w1_s / ((Dhat_s - r1_s) * (1 - r1_s)) + w2_s / ((Dhat_s - r2_s) * (1 - r2_s))
    )
    S_real_stieltjes = a_bar_s / D_real + (theta_s * khat_s * (Dhat_s - a_bar_s) / D_real) * (
        (SM_Dhat - SM_1) / (1 - Dhat_s)
    )
    assert sp.simplify(S_real_direct - S_real_stieltjes) == 0

    # Substitute dealer condition theta * khat = (1 - Dhat) / Shat_Dhat
    S_real_form1 = sp.simplify(S_real_stieltjes.subs(theta_s * khat_s, (1 - Dhat_s) / Shat_Dhat))
    S_real_form2 = sp.simplify(
        1 - (1 / D_real_alt) * ((Dhat_s - a_bar_s) * (SM_1 + delta_s) / Shat_Dhat + ((1 - Dhat_s) / Shat_Dhat) * delta_s)
    )
    assert sp.simplify(S_real_form1 - S_real_form2) == 0

    # Verify at delta = 0 it collapses to Main Theorem n:eqcut(i):
    S_real_exact0 = sp.simplify(S_real_form2.subs(delta_s, 0))
    S_eqcut = 1 - (1 - a_bar_s / Dhat_s) * SM_1 / SM_Dhat
    assert sp.simplify(S_real_exact0 - S_eqcut) == 0

    # 2B. Numerical check on benchmark dealer economy (Paper 1 Sec. eqcut style)
    a_bar = mp.mpf("0.4")
    A = mp.mpf("0.18824")
    sigma_F = mp.mpf("1.0")
    sigma_xi = mp.mpf("0.5")
    r_c = mp.mpf("0.6")
    d_eta = mp.mpf("0.05")
    rates = [r_c - d_eta / mp.sqrt(3), r_c + d_eta / mp.sqrt(3)]
    weights = [mp.mpf("0.0572"), mp.mpf("0.0428")]
    theta = mp.mpf("0.5")
    D_star = max(d_min_mp(a_bar, A, sigma_F, sigma_xi), max(rates))

    # True post-cut principal root
    _, _, roots_true = find_all_roots_strict_convex(
        lambda D: F_eq_mp(D, theta, weights, rates, a_bar, A, sigma_F, sigma_xi),
        lambda D: F_eq_deriv_mp(D, theta, weights, rates, a_bar, A, sigma_F, sigma_xi),
        D_star,
    )
    D_theta = roots_true[-1]
    S_theta_true = S_star_mp(D_theta, a_bar, weights, rates)

    # Fold margin nu on [D_theta - delta_1, 1]
    delta_1 = mp.mpf("0.08")
    D_lo = D_theta - delta_1
    assert D_lo > D_star
    # Since F'' > 0, minimum slope on [D_lo, 1] is at D_lo
    nu = F_eq_deriv_mp(D_lo, theta, weights, rates, a_bar, A, sigma_F, sigma_xi)
    assert nu > 0
    kappa_max = kappa_minus_mp(D_lo, a_bar, A, sigma_F, sigma_xi)

    # Compute exact first-order analytical sensitivity d S*_{theta,real} / d eps_S at eps_S = 0
    km_t = kappa_minus_mp(D_theta, a_bar, A, sigma_F, sigma_xi)
    Fp_t = F_eq_deriv_mp(D_theta, theta, weights, rates, a_bar, A, sigma_F, sigma_xi)
    SM_t = S_M_mp(D_theta, weights, rates)
    SMp_t = S_M_deriv_mp(D_theta, weights, rates)
    SM_1_v = S_M_mp(mp.mpf(1), weights, rates)

    def S_real_of_eps(eps_val: mp.mpf) -> Tuple[mp.mpf, mp.mpf, mp.mpf]:
        # Dealer solves D - 1 + theta * kappa_-(D) * (S_M(D) + eps_val) = 0
        F_hat = lambda D: F_eq_mp(D, theta, weights, rates, a_bar, A, sigma_F, sigma_xi) + theta * kappa_minus_mp(D, a_bar, A, sigma_F, sigma_xi) * eps_val
        D_hat = bisect_root(F_hat, D_lo, mp.mpf(1))
        k_hat = kappa_minus_mp(D_hat, a_bar, A, sigma_F, sigma_xi)
        D_real_v = 1 - theta * k_hat * S_M_mp(D_hat, weights, rates)
        Shat_v = S_M_mp(D_hat, weights, rates) + eps_val
        S_real_v = 1 - (1 / D_real_v) * ((D_hat - a_bar) * (SM_1_v + eps_val) / Shat_v + theta * k_hat * eps_val)
        # Cross-check by direct closed-loop AR(inf) sum via companion matrix!
        S_direct_v = a_bar / D_real_v + (theta * k_hat * (D_hat - a_bar) / D_real_v) * sum(
            w / ((D_hat - r) * (1 - r)) for w, r in zip(weights, rates)
        )
        assert abs(S_real_v - S_direct_v) < mp.mpf("1e-45")
        return D_hat, D_real_v, S_real_v

    # Compute exact first-order derivative by differentiating closed form:
    # Let g(eps) = ((Dhat - a_bar)*(SM_1 + eps)/(SM(Dhat) + eps) + theta * kappa_-(Dhat) * eps) / (Dhat + theta * kappa_-(Dhat) * eps)
    # At eps = 0:
    dDhat_deps = -theta * km_t / Fp_t
    dDreal_deps = dDhat_deps + theta * km_t
    # Numerator N(eps) = (Dhat - a_bar)*(SM_1 + eps)/(SM(Dhat) + eps) + theta * khat * eps
    N0 = (D_theta - a_bar) * SM_1_v / SM_t
    dN_deps = (
        dDhat_deps * SM_1_v / SM_t
        + (D_theta - a_bar) * (SM_t - SM_1_v * (SMp_t * dDhat_deps + 1)) / (SM_t * SM_t)
        + theta * km_t
    )
    # S_real = 1 - N / D_real -> dS_real/deps = -(dN * D_theta - N0 * dDreal) / D_theta^2
    dSreal_deps_exact = -(dN_deps * D_theta - N0 * dDreal_deps) / (D_theta * D_theta)

    # Also verify exact direct state-space simulation / AR(inf) recursion for eps = 0.01
    eps_test = mp.mpf("0.01")
    D_hat_test, D_real_test, S_real_test = S_real_of_eps(eps_test)
    k_hat_test = kappa_minus_mp(D_hat_test, a_bar, A, sigma_F, sigma_xi)
    # Simulate exact deterministic impulse response from dealer pricing law + inventory + true traders:
    # x_t = -k_hat * H_t + k_hat * sum u_{i,t+1}/(D_hat - r_i), H_t = a_bar H_{t-1} - sum u_{i,t} - xi_t,
    # u_{i,t+1} = r_i u_{i,t} + theta * w_i * x_t.
    # At t=0: xi_0 = 1, H_{-1} = 0, u_{i,0} = 0 -> H_0 = -1, u_{i,1} = theta*w_i*x_0 -> D_real * x_0 = k_hat -> x_0 = k_hat/D_real
    H_t = mp.mpf(0)
    u_t = [mp.mpf(0) for _ in weights]
    irf_sum = mp.mpf(0)
    for t in range(400):
        xi_t = mp.mpf(1) if t == 0 else mp.mpf(0)
        H_t = a_bar * H_t - sum(u_t) - xi_t
        # x_t = (-k_hat * H_t + k_hat * sum r_i u_{i,t}/(D_hat - r_i)) / D_real
        rhs = -k_hat_test * H_t + k_hat_test * sum(r * u / (D_hat_test - r) for r, u in zip(rates, u_t))
        x_t = rhs / D_real_test
        irf_sum += x_t
        u_t = [r * u + theta * w * x_t for r, u, w in zip(rates, u_t, weights)]
    # In exact linear recursion x_t = a*_real x_{t-1} + kappa*_real sum tilde_u_{i,t} + kappa*_real xi_t,
    # sum_{t>=0} x_t = (kappa*_real) / (1 - S*_real) !
    irf_sum_theoretical = (k_hat_test / D_real_test) / (1 - S_real_test)
    irf_mismatch = abs(irf_sum - irf_sum_theoretical)
    assert irf_mismatch < mp.mpf("1e-25"), f"IRF mismatch: {irf_mismatch}"

    # Sweep eps_S and check perturbation bounds
    sweep_2 = []
    for eps_str in ["-0.02", "-0.01", "-0.001", "-0.0001", "0.0001", "0.001", "0.01", "0.02"]:
        ev = mp.mpf(eps_str)
        Dh, Dr, Sr = S_real_of_eps(ev)
        root_err = abs(Dh - D_theta)
        root_bound = (theta * kappa_max / nu) * abs(ev)
        assert root_err <= root_bound, f"Root bound violated at eps={eps_str}"
        budget_err = abs(Sr - S_theta_true)
        sweep_2.append({
            "eps_S": float(ev),
            "D_hat": float(Dh),
            "D_real": float(Dr),
            "S_real": float(Sr),
            "root_err": float(root_err),
            "root_bound": float(root_bound),
            "budget_err": float(budget_err),
            "budget_err_over_eps": float(budget_err / abs(ev)),
        })

    out["symbolic_checks_passed"] = True
    out["benchmark_true_D_theta"] = float(D_theta)
    out["benchmark_true_S_theta"] = float(S_theta_true)
    out["fold_margin_nu"] = float(nu)
    out["kappa_max_on_interval"] = float(kappa_max)
    out["exact_first_order_bias_slope_dSreal_deps"] = float(dSreal_deps_exact)
    out["state_space_irf_sum_mismatch_at_eps_0p01"] = float(irf_mismatch)
    out["perturbation_sweep"] = sweep_2
    return out


# ---------------------------------------------------------------------------
# Priority 3: Bounded Endogenous Retained-Rule Responses
# ---------------------------------------------------------------------------

def verify_priority_3() -> Dict:
    out: Dict = {}

    a_bar = mp.mpf("0.4")
    A = mp.mpf("0.18824")
    sigma_F = mp.mpf("1.0")
    sigma_xi = mp.mpf("0.5")
    r_c = mp.mpf("0.6")
    d_eta = mp.mpf("0.05")
    rates = [r_c - d_eta / mp.sqrt(3), r_c + d_eta / mp.sqrt(3)]
    weights = [mp.mpf("0.0572"), mp.mpf("0.0428")]
    theta = mp.mpf("0.5")
    D_star = max(d_min_mp(a_bar, A, sigma_F, sigma_xi), max(rates))

    _, _, roots_true = find_all_roots_strict_convex(
        lambda D: F_eq_mp(D, theta, weights, rates, a_bar, A, sigma_F, sigma_xi),
        lambda D: F_eq_deriv_mp(D, theta, weights, rates, a_bar, A, sigma_F, sigma_xi),
        D_star,
    )
    D_theta = roots_true[-1]
    S_theta_fixed = S_star_mp(D_theta, a_bar, weights, rates)
    delta_1 = mp.mpf("0.08")
    D_lo = D_theta - delta_1
    nu = F_eq_deriv_mp(D_lo, theta, weights, rates, a_bar, A, sigma_F, sigma_xi)
    kappa_max = kappa_minus_mp(D_lo, a_bar, A, sigma_F, sigma_xi)

    # Perturb retained population M_ret = theta*M by +eps_tv * delta_{r_0} vs -eps_tv * delta_{r_0}
    # at r_0 = r_c (so both E+ and E- share IDENTICAL pre-cut population M -> KL = 0!)
    r0 = r_c
    # Fixed-impact check: a = 0.3, kappa = 1.0, ceiling slack m_ceil = 0.05
    a_fix, kap_fix = mp.mpf("0.3"), mp.mpf("1.0")
    S0_fix = a_fix + kap_fix * S_M_mp(mp.mpf(1), weights, rates)
    S_theta_fix = a_fix + theta * (S0_fix - a_fix)
    # Exact survival radius for fixed-impact uniform cut under ||Delta M||_TV <= eps_TV on [0, r_bar]:
    # C_end_fix = kap_fix / (1 - r_bar)
    r_bar = mp.mpf("0.7")
    C_end_fix = kap_fix / (1 - r_bar)

    # Equilibrium endogenous shift sweep: Delta M = +/- eps_tv * delta_{r_c}
    # Then Stieltjes perturbation on [D_lo, 1] is <= eps_S = eps_tv / (D_lo - r_c)
    sweep_3 = []
    for eps_tv_str in ["0.0005", "0.001", "0.002", "0.005", "0.01", "0.02"]:
        eps_tv = mp.mpf(eps_tv_str)
        eps_S = eps_tv / (D_lo - r0)

        def solve_end(sign: int):
            w_post = [theta * w for w in weights] + [sign * eps_tv]
            r_post = list(rates) + [r0]
            F_end = lambda D: D - 1 + kappa_minus_mp(D, a_bar, A, sigma_F, sigma_xi) * S_M_mp(D, w_post, r_post)
            D_end = bisect_root(F_end, D_lo, mp.mpf(1))
            S_end = S_star_mp(D_end, a_bar, w_post, r_post)
            return D_end, S_end

        D_plus, S_plus = solve_end(+1)
        D_minus, S_minus = solve_end(-1)
        root_bound = (kappa_max / nu) * eps_S
        assert abs(D_plus - D_theta) <= root_bound
        assert abs(D_minus - D_theta) <= root_bound
        # Two-point Le Cam lower bound on minimax risk (KL = 0 pre-cut!)
        le_cam_lb = abs(S_plus - S_minus) / 2
        sweep_3.append({
            "eps_TV": float(eps_tv),
            "eps_Stieltjes_max": float(eps_S),
            "D_end_plus": float(D_plus),
            "D_end_minus": float(D_minus),
            "max_root_shift": float(max(abs(D_plus - D_theta), abs(D_minus - D_theta))),
            "root_bound": float(root_bound),
            "S_end_plus": float(S_plus),
            "S_end_minus": float(S_minus),
            "le_cam_minimax_floor": float(le_cam_lb),
            "floor_over_eps_TV": float(le_cam_lb / eps_tv),
        })

    # Verify sharp survival vs breakdown across ceiling s_bar = S_theta_fixed + 0.01
    s_bar_eq = S_theta_fixed + mp.mpf("0.01")
    # At eps_tv = 0.001: both S_plus and S_minus are strictly below s_bar_eq (survival!)
    # At eps_tv = 0.02: S_minus < s_bar_eq < S_plus (breakdown even at T = inf!)
    assert sweep_3[1]["S_end_plus"] < float(s_bar_eq)
    assert sweep_3[-1]["S_end_minus"] < float(s_bar_eq) < sweep_3[-1]["S_end_plus"]

    out["fixed_impact_S0"] = float(S0_fix)
    out["fixed_impact_S_theta"] = float(S_theta_fix)
    out["fixed_impact_C_end"] = float(C_end_fix)
    out["eq_D_theta_fixed"] = float(D_theta)
    out["eq_S_theta_fixed"] = float(S_theta_fixed)
    out["test_ceiling_s_bar"] = float(s_bar_eq)
    out["survival_at_eps_0p001"] = True
    out["breakdown_at_eps_0p02"] = True
    out["endogenous_sweep"] = sweep_3
    return out


# ---------------------------------------------------------------------------
# Priority 4: Multiple-Root Regions & Branch Switching
# ---------------------------------------------------------------------------

def verify_priority_4() -> Dict:
    out: Dict = {}

    # 4A. Exact symbolic verification of Pythagorean-triple same-root opposite-branch witness
    a_bar_r = sp.Rational(3, 10)
    A_r = sp.Rational(3, 10)
    sF_r = sp.Rational(1, 1)
    sxi_r = sp.Rational(1, 2)
    D0_r = sp.Rational(4, 5)
    Dmin_r = a_bar_r + 2 * A_r * sF_r * sxi_r
    assert Dmin_r == sp.Rational(3, 5)
    y0_r = D0_r - a_bar_r
    t_r = 2 * A_r * sF_r * sxi_r
    s0_r = sp.sqrt(y0_r ** 2 - t_r ** 2)
    assert s0_r == sp.Rational(2, 5)
    km0_r = D0_r * (y0_r - s0_r) / (2 * A_r * sxi_r ** 2)
    kmp0_r = (y0_r - s0_r) * (1 - D0_r / s0_r) / (2 * A_r * sxi_r ** 2)
    assert km0_r == sp.Rational(8, 15)
    assert kmp0_r == sp.Rational(-2, 3)

    # Economy 1: r1 = 1/5, w1 = 9/40
    r1_r, w1_r = sp.Rational(1, 5), sp.Rational(9, 40)
    SM1_r = w1_r / (D0_r - r1_r)
    SM1p_r = -w1_r / (D0_r - r1_r) ** 2
    F1_0 = D0_r - 1 + km0_r * SM1_r
    F1p_0 = 1 + kmp0_r * SM1_r + km0_r * SM1p_r
    assert F1_0 == 0
    assert F1p_0 == sp.Rational(5, 12)

    # Economy 2: r2 = 7/10, w2 = 3/80
    r2_r, w2_r = sp.Rational(7, 10), sp.Rational(3, 80)
    SM2_r = w2_r / (D0_r - r2_r)
    SM2p_r = -w2_r / (D0_r - r2_r) ** 2
    F2_0 = D0_r - 1 + km0_r * SM2_r
    F2p_0 = 1 + kmp0_r * SM2_r + km0_r * SM2p_r
    assert F2_0 == 0
    assert F2p_0 == sp.Rational(-5, 4)

    # Numerical check of comparative statics and principal root of Economy 2
    a_bar, A, sF, sxi = mp.mpf("0.3"), mp.mpf("0.3"), mp.mpf("1"), mp.mpf("0.5")
    D0 = mp.mpf("0.8")
    Dmin = d_min_mp(a_bar, A, sF, sxi)  # 0.6

    # Economy 1 (Dmin = 0.6 > r1 = 0.2 -> discriminant-boundary regime, 0 < theta_bdry < theta_crit!)
    w1, r1 = [mp.mpf("0.225")], [mp.mpf("0.2")]
    # Economy 2 (r2 = 0.7 > Dmin = 0.6 -> memory-pole regime, theta_bdry = 0!)
    w2, r2 = [mp.mpf("0.0375")], [mp.mpf("0.7")]

    # Compute exact theta_crit and D_fold for BOTH economies
    def compute_fold(w_list, r_list):
        D_st = max(Dmin, max(r_list))
        # Maximize rho(D) = (1 - D) / (kappa_-(D) * S_M(D)) on (D_st, 1)
        # Equivalent to rho'(D) = 0 <-> -(km*SM) - (1-D)*(km*SM)' = 0
        def rho_num_deriv(D):
            km = kappa_minus_mp(D, a_bar, A, sF, sxi)
            kmp = kappa_minus_deriv_mp(D, a_bar, A, sF, sxi)
            sm = S_M_mp(D, w_list, r_list)
            smp = S_M_deriv_mp(D, w_list, r_list)
            return -(km * sm) - (1 - D) * (kmp * sm + km * smp)

        # rho_num_deriv > 0 near D_st (since kmp -> -inf or smp -> -inf), < 0 at D=1
        D_fold = bisect_root(rho_num_deriv, D_st + mp.mpf("1e-9"), mp.mpf(1) - mp.mpf("1e-9"))
        theta_crit = (1 - D_fold) / (kappa_minus_mp(D_fold, a_bar, A, sF, sxi) * S_M_mp(D_fold, w_list, r_list))
        theta_bdry = (
            mp.mpf(0)
            if max(r_list) >= Dmin
            else (1 - Dmin) / (kappa_minus_mp(Dmin, a_bar, A, sF, sxi) * S_M_mp(Dmin, w_list, r_list))
        )
        return D_fold, theta_crit, theta_bdry

    D_fold_1, th_crit_1, th_bdry_1 = compute_fold(w1, r1)
    D_fold_2, th_crit_2, th_bdry_2 = compute_fold(w2, r2)
    assert th_bdry_1 > 0 and th_bdry_1 < th_crit_1
    assert th_bdry_2 == 0 and th_crit_2 > 1  # since at theta=1, F2(0.8)=0 and F2'(0.8)<0, so m(1)<0 -> theta_crit > 1!

    # Find all roots of Economy 1 and Economy 2 at theta = 1 and theta = 0.9
    _, m1_1, roots1_1 = find_all_roots_strict_convex(
        lambda D: F_eq_mp(D, mp.mpf(1), w1, r1, a_bar, A, sF, sxi),
        lambda D: F_eq_deriv_mp(D, mp.mpf(1), w1, r1, a_bar, A, sF, sxi),
        max(Dmin, r1[0]),
    )
    _, m2_1, roots2_1 = find_all_roots_strict_convex(
        lambda D: F_eq_mp(D, mp.mpf(1), w2, r2, a_bar, A, sF, sxi),
        lambda D: F_eq_deriv_mp(D, mp.mpf(1), w2, r2, a_bar, A, sF, sxi),
        max(Dmin, r2[0]),
    )
    assert len(roots2_1) == 2
    assert abs(roots2_1[0] - D0) < mp.mpf("1e-40")  # D0 = 0.8 is the LOWER root!
    assert roots2_1[1] > D0  # Principal root is strictly larger!

    # Compare uniform cut theta = 0.9 on BOTH economies near D0 = 0.8
    _, _, roots1_09 = find_all_roots_strict_convex(
        lambda D: F_eq_mp(D, mp.mpf("0.9"), w1, r1, a_bar, A, sF, sxi),
        lambda D: F_eq_deriv_mp(D, mp.mpf("0.9"), w1, r1, a_bar, A, sF, sxi),
        max(Dmin, r1[0]),
    )
    _, _, roots2_09 = find_all_roots_strict_convex(
        lambda D: F_eq_mp(D, mp.mpf("0.9"), w2, r2, a_bar, A, sF, sxi),
        lambda D: F_eq_deriv_mp(D, mp.mpf("0.9"), w2, r2, a_bar, A, sF, sxi),
        max(Dmin, r2[0]),
    )
    # Economy 1: cut moves root UP (0.8 -> roots1_09[-1] > 0.8) and LOWERS S*
    S1_pre = S_star_mp(D0, a_bar, w1, r1)
    S1_post = S_star_mp(roots1_09[-1], a_bar, w1, r1)
    assert roots1_09[-1] > D0 and S1_post < S1_pre

    # Economy 2: cut moves LOWER root DOWN (0.8 -> roots2_09[0] < 0.8) and RAISES S*!
    S2_pre_lower = S_star_mp(D0, a_bar, w2, r2)
    S2_post_lower = S_star_mp(roots2_09[0], a_bar, w2, r2)
    assert roots2_09[0] < D0 and S2_post_lower > S2_pre_lower

    # Verify trichotomy & jump-size bounds across regimes for Economy 2 (memory-pole) and Economy 1 (discriminant-boundary)
    trichotomy_E2 = []
    for label, th_val in [
        ("two_roots_far", mp.mpf("0.5") * th_crit_2),
        ("two_roots_unit", mp.mpf("1.0")),
        ("two_roots_near_fold", mp.mpf("0.99") * th_crit_2),
        ("fold", th_crit_2),
        ("zero_roots", mp.mpf("1.05") * th_crit_2),
    ]:
        Dv, mv, rts = find_all_roots_strict_convex(
            lambda D: F_eq_mp(D, th_val, w2, r2, a_bar, A, sF, sxi),
            lambda D: F_eq_deriv_mp(D, th_val, w2, r2, a_bar, A, sF, sxi),
            max(Dmin, r2[0]),
        )
        rec = {
            "regime": label,
            "theta": float(th_val),
            "D_vertex": float(Dv),
            "m_theta": float(mv),
            "num_roots": len(rts),
            "roots": [float(x) for x in rts],
        }
        if len(rts) == 2:
            Dm, Dp = rts
            Fpm = F_eq_deriv_mp(Dm, th_val, w2, r2, a_bar, A, sF, sxi)
            Fpp = F_eq_deriv_mp(Dp, th_val, w2, r2, a_bar, A, sF, sxi)
            assert Fpm < 0 < Fpp
            jump = Dp - Dm
            conv_lb = abs(mv) * (1 / abs(Fpm) + 1 / Fpp)
            # Curvature bounds on [Dm, Dp] (F'' is strictly decreasing on (D_*, 1] here; check grid)
            grid_f2 = [F_eq_deriv2_mp(Dm + (Dp - Dm) * k / 200, th_val, w2, r2, a_bar, A, sF, sxi) for k in range(201)]
            c_min, c_max = min(grid_f2), max(grid_f2)
            assert c_min > 0
            curv_lb = 2 * mp.sqrt(2 * abs(mv) / c_max)
            curv_ub = 2 * mp.sqrt(2 * abs(mv) / c_min)
            assert conv_lb <= jump
            assert curv_lb <= jump <= curv_ub
            rec.update({
                "slope_minus": float(Fpm),
                "slope_plus": float(Fpp),
                "jump_size": float(jump),
                "convexity_lb": float(conv_lb),
                "curvature_lb": float(curv_lb),
                "curvature_ub": float(curv_ub),
            })
        trichotomy_E2.append(rec)

    # Also verify single-root low-load regime for Economy 1 (0 < theta < th_bdry_1)
    th_low_1 = mp.mpf("0.5") * th_bdry_1
    _, _, rts_1_low = find_all_roots_strict_convex(
        lambda D: F_eq_mp(D, th_low_1, w1, r1, a_bar, A, sF, sxi),
        lambda D: F_eq_deriv_mp(D, th_low_1, w1, r1, a_bar, A, sF, sxi),
        max(Dmin, r1[0]),
    )
    th_mid_1 = (th_bdry_1 + th_crit_1) / 2
    _, _, rts_1_mid = find_all_roots_strict_convex(
        lambda D: F_eq_mp(D, th_mid_1, w1, r1, a_bar, A, sF, sxi),
        lambda D: F_eq_deriv_mp(D, th_mid_1, w1, r1, a_bar, A, sF, sxi),
        max(Dmin, r1[0]),
    )
    assert len(rts_1_low) == 1 and len(rts_1_mid) == 2

    out["symbolic_pythagorean_witness_passed"] = True
    out["witness"] = {
        "primitives": {"a_bar": 0.3, "A": 0.3, "sigma_F": 1.0, "sigma_xi": 0.5, "D_min": 0.6},
        "shared_root_D0": 0.8,
        "shared_kappa_minus_D0": float(km0_r),
        "shared_phi0": 0.5,
        "E1_principal": {
            "r1": 0.2, "w1": 0.225, "slope_at_D0": float(F1p_0),
            "D_fold": float(D_fold_1), "theta_bdry": float(th_bdry_1), "theta_crit": float(th_crit_1),
            "S_pre": float(S1_pre), "D_post_0p9": float(roots1_09[-1]), "S_post_0p9": float(S1_post),
            "num_roots_below_bdry": len(rts_1_low), "num_roots_between_bdry_and_crit": len(rts_1_mid),
        },
        "E2_lower_branch": {
            "r2": 0.7, "w2": 0.0375, "slope_at_D0": float(F2p_0),
            "pre_cut_roots": [float(x) for x in roots2_1],
            "D_fold": float(D_fold_2), "theta_bdry": float(th_bdry_2), "theta_crit": float(th_crit_2),
            "S_pre_lower": float(S2_pre_lower), "D_post_0p9_lower": float(roots2_09[0]), "S_post_0p9_lower": float(S2_post_lower),
        },
    }
    out["trichotomy_E2"] = trichotomy_E2
    return out


# ---------------------------------------------------------------------------
# Priority 5: Zero / Vanishing Weights
# ---------------------------------------------------------------------------

def exact_gaussian_kl_rate(
    aA: float,
    kapA: float,
    wA: List[float],
    rA: List[float],
    aB: float,
    kapB: float,
    wB: List[float],
    rB: List[float],
    sigA_sq: float = 1.0,
    sigB_sq: float = 1.0,
) -> float:
    """Exact asymptotic Gaussian KL divergence rate per observation between two stationary AR(inf)
    price laws: (1/(2*pi)) int_0^pi (f_A/f_B - 1 - log(f_A/f_B)) dw (using even symmetry),
    where f_X(w) = sigX_sq / |1 - e^{-iw}(aX + kapX * sum w_i/(1 - r_i e^{-iw}))|^2."""

    def integrand(omega: float) -> float:
        z = complex(math.cos(omega), -math.sin(omega))
        gA = aA + sum(kapA * w / (1.0 - r * z) for w, r in zip(wA, rA))
        gB = aB + sum(kapB * w / (1.0 - r * z) for w, r in zip(wB, rB))
        dA = abs(1.0 - z * gA) ** 2
        dB = abs(1.0 - z * gB) ** 2
        ratio = (sigA_sq / sigB_sq) * (dB / dA)
        return ratio - 1.0 - math.log(ratio)

    pts = [1e-7, 1e-6, 1e-5, 1e-4, 1e-3, 1e-2, 1e-1]
    val, _ = spi.quad(integrand, 0.0, math.pi, points=pts, epsabs=1e-14, epsrel=1e-12, limit=200)
    return float(val / (2.0 * math.pi))


def verify_priority_5() -> Dict:
    out: Dict = {}

    # 5A. Uniform-cut stability away from fold and away from r_j -> D_theta
    a_bar, A, sF, sxi = mp.mpf("0.4"), mp.mpf("0.18824"), mp.mpf("1.0"), mp.mpf("0.5")
    w0 = [mp.mpf("0.0572"), mp.mpf("0.0428")]
    r0 = [mp.mpf("0.57"), mp.mpf("0.63")]
    theta = mp.mpf("0.5")
    D_star0 = max(d_min_mp(a_bar, A, sF, sxi), max(r0))
    _, _, rts0 = find_all_roots_strict_convex(
        lambda D: F_eq_mp(D, theta, w0, r0, a_bar, A, sF, sxi),
        lambda D: F_eq_deriv_mp(D, theta, w0, r0, a_bar, A, sF, sxi),
        D_star0,
    )
    D_th0 = rts0[-1]
    S_th0 = S_star_mp(D_th0, a_bar, w0, r0)
    delta_1 = mp.mpf("0.08")
    D_lo = D_th0 - delta_1
    nu0 = F_eq_deriv_mp(D_lo, theta, w0, r0, a_bar, A, sF, sxi)
    kmax0 = kappa_minus_mp(D_lo, a_bar, A, sF, sxi)

    r_van = mp.mpf("0.5")
    sweep_5A = []
    for wj_str in ["0.01", "0.001", "0.0001", "0.00001"]:
        wj = mp.mpf(wj_str)
        _, _, rts_j = find_all_roots_strict_convex(
            lambda D: F_eq_mp(D, theta, w0 + [wj], r0 + [r_van], a_bar, A, sF, sxi),
            lambda D: F_eq_deriv_mp(D, theta, w0 + [wj], r0 + [r_van], a_bar, A, sF, sxi),
            D_star0,
        )
        D_thj = rts_j[-1]
        S_thj = S_star_mp(D_thj, a_bar, w0 + [wj], r0 + [r_van])
        root_shift = abs(D_thj - D_th0)
        root_bound = (theta * kmax0 / nu0) * (wj / (D_lo - r_van))
        assert root_shift <= root_bound
        sweep_5A.append({
            "w_j": float(wj),
            "root_shift": float(root_shift),
            "root_bound": float(root_bound),
            "budget_shift": float(abs(S_thj - S_th0)),
            "budget_shift_over_wj_sep": float(abs(S_thj - S_th0) / (wj / (D_th0 - r_van))),
        })

    # 5B1. Near-pole Stieltjes spike:
    # (i) Fixed impact at z = 1: r_j = 1 - eps, w_j = c * eps
    c_spike = mp.mpf("0.15")
    spike_fixed = []
    for eps_str in ["0.1", "0.01", "0.001", "0.0001", "0.00001"]:
        eps = mp.mpf(eps_str)
        rj = 1 - eps
        wj = c_spike * eps
        q_j = wj / (1 - rj)
        tap0 = wj
        l2_tap_norm = wj / mp.sqrt(1 - rj * rj)
        kl_rate = exact_gaussian_kl_rate(0.3, 1.0, [0.1], [0.5], 0.3, 1.0, [0.1, float(wj)], [0.5, float(rj)])
        spike_fixed.append({
            "eps": float(eps),
            "w_j": float(wj),
            "r_j": float(rj),
            "budget_contrib_q_j": float(q_j),
            "max_tap_k0": float(tap0),
            "l2_tap_norm": float(l2_tap_norm),
            "stationary_kl_rate": kl_rate,
            "kl_over_eps": kl_rate / float(eps),
        })

    # (ii) Dealer equilibrium relaxation (theta_exp = 1.5 > 1, so D_exp < D_1):
    # Use a well-away-from-fold base economy so theta_exp = 1.5 has a clean regular principal root D_exp0 < D_1.
    # Place vanishing-weight group at r_j = D_exp0 - eps < D_exp0 < D_1 with w_j = c_eq * eps!
    w0_exp = [mp.mpf("0.03"), mp.mpf("0.02")]
    r0_exp = [mp.mpf("0.57"), mp.mpf("0.63")]
    D_star_exp = max(d_min_mp(a_bar, A, sF, sxi), max(r0_exp))
    _, _, rts_pre0 = find_all_roots_strict_convex(
        lambda D: F_eq_mp(D, mp.mpf(1), w0_exp, r0_exp, a_bar, A, sF, sxi),
        lambda D: F_eq_deriv_mp(D, mp.mpf(1), w0_exp, r0_exp, a_bar, A, sF, sxi),
        D_star_exp,
    )
    D1_base = rts_pre0[-1]
    theta_exp = mp.mpf("1.5")
    _, _, rts_exp0 = find_all_roots_strict_convex(
        lambda D: F_eq_mp(D, theta_exp, w0_exp, r0_exp, a_bar, A, sF, sxi),
        lambda D: F_eq_deriv_mp(D, theta_exp, w0_exp, r0_exp, a_bar, A, sF, sxi),
        D_star_exp,
    )
    D_exp0 = rts_exp0[-1]
    S_exp0 = S_star_mp(D_exp0, a_bar, w0_exp, r0_exp)
    assert D_star_exp < D_exp0 < D1_base

    c_eq = mp.mpf("0.04")
    spike_eq = []
    for eps_str in ["0.01", "0.001", "0.0001", "0.00001"]:
        eps = mp.mpf(eps_str)
        rj = D_exp0 - eps
        wj = c_eq * eps
        # Pre-cut root and effective weight
        _, _, rts_pre_j = find_all_roots_strict_convex(
            lambda D: F_eq_mp(D, mp.mpf(1), w0_exp + [wj], r0_exp + [rj], a_bar, A, sF, sxi),
            lambda D: F_eq_deriv_mp(D, mp.mpf(1), w0_exp + [wj], r0_exp + [rj], a_bar, A, sF, sxi),
            max(D_star_exp, rj),
        )
        D1_j = rts_pre_j[-1]
        tilde_wj_pre = wj * (D1_j - a_bar) / (D1_j - rj)
        stieltjes_at_Dexp = wj / (D_exp0 - rj)
        assert abs(stieltjes_at_Dexp - c_eq) < mp.mpf("1e-45")

        # Post-expansion equilibrium with the spike group present:
        Dv_j, mv_j, rts_exp_j = find_all_roots_strict_convex(
            lambda D: F_eq_mp(D, theta_exp, w0_exp + [wj], r0_exp + [rj], a_bar, A, sF, sxi),
            lambda D: F_eq_deriv_mp(D, theta_exp, w0_exp + [wj], r0_exp + [rj], a_bar, A, sF, sxi),
            max(D_star_exp, rj),
        )
        # Compute EXACT pre-cut stationary KL divergence rate between base M_0 and M_0 + w_j delta_{r_j}
        a_star_0 = float(a_bar / D1_base)
        k_star_0 = float(kappa_minus_mp(D1_base, a_bar, A, sF, sxi) / D1_base)
        a_star_j = float(a_bar / D1_j)
        k_star_j = float(kappa_minus_mp(D1_j, a_bar, A, sF, sxi) / D1_j)
        tw0 = [float(w * (D1_base - a_bar) / (D1_base - r)) for w, r in zip(w0_exp, r0_exp)]
        twj = [float(w * (D1_j - a_bar) / (D1_j - r)) for w, r in zip(w0_exp + [wj], r0_exp + [rj])]
        kl_pre = exact_gaussian_kl_rate(
            a_star_0, k_star_0, tw0, [float(r) for r in r0_exp],
            a_star_j, k_star_j, twj, [float(r) for r in r0_exp + [rj]],
            sigA_sq=(k_star_0 ** 2) * float(sxi ** 2),
            sigB_sq=(k_star_j ** 2) * float(sxi ** 2),
        )
        spike_eq.append({
            "eps": float(eps),
            "w_j": float(wj),
            "r_j": float(rj),
            "pre_cut_root_shift": float(abs(D1_j - D1_base)),
            "pre_cut_effective_weight_tilde_wj": float(tilde_wj_pre),
            "pre_cut_exact_kl_rate": kl_pre,
            "pre_cut_kl_over_eps_sq": kl_pre / float(eps ** 2),
            "stieltjes_spike_at_D_exp0": float(stieltjes_at_Dexp),
            "F_M_at_D_exp0": float(F_eq_mp(D_exp0, theta_exp, w0_exp + [wj], r0_exp + [rj], a_bar, A, sF, sxi)),
            "post_exp_min_F": float(mv_j),
            "post_exp_num_roots": len(rts_exp_j),
            "post_exp_D_plus": float(rts_exp_j[-1]) if rts_exp_j else None,
            "post_exp_S_plus": float(S_star_mp(rts_exp_j[-1], a_bar, w0_exp + [wj], r0_exp + [rj])) if rts_exp_j else None,
        })

    # 5B2. Fixed-K composition degeneracy (K=2 -> K=1 as w_2 -> 0, wide memory gap r2=0.3 vs r2'=0.7)
    degen_5B2 = []
    for w2_str in ["0.05", "0.01", "0.002", "0.0005", "0.0001"]:
        w2 = float(w2_str)
        kl = exact_gaussian_kl_rate(0.3, 1.0, [0.1, w2], [0.5, 0.3], 0.3, 1.0, [0.1, w2], [0.5, 0.7])
        # Minimum T for both errors <= 1/4: Pinsker gives T * KL >= 1/2 -> T >= 1 / (2 * KL)
        T_min = 0.5 / kl
        # Stieltjes distance at D = 0.9
        st_diff = abs(w2 / (0.9 - 0.3) - w2 / (0.9 - 0.7))
        degen_5B2.append({
            "w2": w2,
            "kl_rate": kl,
            "kl_over_w2_sq": kl / (w2 * w2),
            "min_T_pinsker": T_min,
            "T_times_w2_sq": T_min * (w2 * w2),
            "stieltjes_diff_at_0p9": st_diff,
        })

    out["uniform_cut_stability_5A"] = sweep_5A
    out["near_pole_spike_fixed_impact_5B1"] = spike_fixed
    out["near_pole_spike_eq_expansion_5B1"] = {
        "D1_base": float(D1_base),
        "theta_exp": float(theta_exp),
        "D_exp0": float(D_exp0),
        "S_exp0": float(S_exp0),
        "c_eq": float(c_eq),
        "sweep": spike_eq,
    }
    out["fixed_K_degeneracy_5B2"] = degen_5B2
    return out


def main() -> None:
    results = {
        "priority_1_heterogeneous_impact": verify_priority_1(),
        "priority_2_misspecified_dealer": verify_priority_2(),
        "priority_3_bounded_endogenous": verify_priority_3(),
        "priority_4_multiple_roots": verify_priority_4(),
        "priority_5_vanishing_weights": verify_priority_5(),
    }
    out_path = Path(__file__).resolve().parent / "t3_relaxations_results.json"
    out_path.write_text(json.dumps(results, indent=2) + "\n")
    print(f"ALL VERIFICATIONS PASSED. Results written to {out_path}")
    print("\n--- Key Verified Summary ---")
    print("P1 1A exact gap:", results["priority_1_heterogeneous_impact"]["counterexample_1A"]["exact_gap"])
    print("P1 proportional root diff:", results["priority_1_heterogeneous_impact"]["proportional_routing_root_diff"])
    print("P1 1C endogenous budget gap at dk=0.4:", results["priority_1_heterogeneous_impact"]["counterexample_1C_endogenous_dealer_sweep"][3]["budget_gap"])
    print("P2 exact dS_real/deps_S:", results["priority_2_misspecified_dealer"]["exact_first_order_bias_slope_dSreal_deps"])
    print("P2 state-space IRF mismatch:", results["priority_2_misspecified_dealer"]["state_space_irf_sum_mismatch_at_eps_0p01"])
    print("P3 Le Cam floor/eps_TV at eps=0.01:", results["priority_3_bounded_endogenous"]["endogenous_sweep"][4]["floor_over_eps_TV"])
    print("P4 witness slopes at D0=0.8:", results["priority_4_multiple_roots"]["witness"]["E1_principal"]["slope_at_D0"],
          "vs", results["priority_4_multiple_roots"]["witness"]["E2_lower_branch"]["slope_at_D0"])
    print("P5 5B2 KL/w2^2 stability:", [round(r["kl_over_w2_sq"], 4) for r in results["priority_5_vanishing_weights"]["fixed_K_degeneracy_5B2"]])


if __name__ == "__main__":
    main()
