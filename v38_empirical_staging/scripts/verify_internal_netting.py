#!/usr/bin/env python3
"""
Symbolic (SymPy) and numerical (NumPy/SciPy) verification of Proposition
`prop:internal_netting` (Internal Multi-Strategy Netting Impossibility and
Gross-Flow Restoration) for Paper 1 v34.
"""
import math
import numpy as np
import sympy as sp
from scipy import integrate, optimize


def verify_symbolic():
    s0, sy, rho, w2 = sp.symbols("s0 sy rho w2", real=True)
    C2, c2, tau_lin, tau_quad = sp.symbols("C2 c2 tau_lin tau_quad", real=True)
    g_net, c_R, p_aud, fbar = sp.symbols("g_net c_R p_aud fbar", real=True)

    # Positive assumptions for sqrt simplifications
    s0_p, sy_p = sp.symbols("s0_p sy_p", positive=True)
    rho_r = sp.symbols("rho_r", real=True)
    w2_r = sp.symbols("w2_r", real=True)

    # 1. Net-flow variance polynomial and global positivity decompositions
    V = s0_p**2 + 2 * rho_r * s0_p * sy_p * w2_r + sy_p**2 * w2_r**2
    decomp_1 = (s0_p + rho_r * sy_p * w2_r) ** 2 + (1 - rho_r**2) * sy_p**2 * w2_r**2
    decomp_2 = (sy_p * w2_r + rho_r * s0_p) ** 2 + (1 - rho_r**2) * s0_p**2
    assert sp.simplify(V - decomp_1) == 0, "variance decomp_1 failed"
    assert sp.simplify(V - decomp_2) == 0, "variance decomp_2 failed"

    # 2. Exact closed-form expected linear fee f(w2) = sqrt(2/pi) * sqrt(V(w2))
    c_fn = sp.sqrt(2 / sp.pi)
    mu0 = c_fn * s0_p
    mu2 = c_fn * sy_p
    f = c_fn * sp.sqrt(V)

    f_d1 = sp.diff(f, w2_r)
    f_d2 = sp.diff(f_d1, w2_r)

    # Exact derivatives at w2 = 0
    f_d1_0 = sp.simplify(f_d1.subs(w2_r, 0))
    f_d2_0 = sp.simplify(f_d2.subs(w2_r, 0))
    assert sp.simplify(f_d1_0 - rho_r * mu2) == 0, f"f'(0) mismatch: {f_d1_0}"
    assert (
        sp.simplify(f_d2_0 - (1 - rho_r**2) * mu2 * sy_p / s0_p) == 0
    ), f"f''(0) mismatch: {f_d2_0}"

    # Global second derivative identity and cleared-denominator curvature numerator
    f_d2_expected = c_fn * (1 - rho_r**2) * s0_p**2 * sy_p**2 / V ** sp.Rational(3, 2)
    assert sp.simplify(f_d2 - f_d2_expected) == 0, "global f''(w2) identity failed"

    V_d1 = sp.diff(V, w2_r)
    V_d2 = sp.diff(V_d1, w2_r)
    curv_num = sp.simplify(2 * V_d2 * V - V_d1**2)
    assert (
        sp.simplify(curv_num - 4 * (1 - rho_r**2) * s0_p**2 * sy_p**2) == 0
    ), f"curvature numerator failed: {curv_num}"

    # 3. Incremental expected net-flow profit (sleeve-specific quadratic friction c2)
    pi_net = (
        w2_r * C2
        - sp.Rational(1, 2) * c2 * sy_p**2 * w2_r**2
        - tau_lin * (f - mu0)
        - sp.Rational(1, 2) * tau_quad * (V - s0_p**2)
    )
    dpi_net_0 = sp.simplify(sp.diff(pi_net, w2_r).subs(w2_r, 0))
    expected_dpi_0 = C2 - tau_lin * rho_r * mu2 - tau_quad * rho_r * s0_p * sy_p
    assert sp.simplify(dpi_net_0 - expected_dpi_0) == 0, f"dpi_net(0) mismatch: {dpi_net_0}"

    # Net-flow trading friction variant shifts profit derivative by -c2 * rho * s0 * sy
    pi_net_fric = (
        w2_r * C2
        - sp.Rational(1, 2) * c2 * (V - s0_p**2)
        - tau_lin * (f - mu0)
        - sp.Rational(1, 2) * tau_quad * (V - s0_p**2)
    )
    dpi_net_fric_0 = sp.simplify(sp.diff(pi_net_fric, w2_r).subs(w2_r, 0))
    assert (
        sp.simplify((dpi_net_fric_0 - dpi_net_0) + c2 * rho_r * s0_p * sy_p) == 0
    ), "net-flow friction shift mismatch"

    # 4. Orthogonal impossibility (rho = 0): derivative = C2, independent of (tau_lin, tau_quad)
    dpi_orth_0 = sp.simplify(dpi_net_0.subs(rho_r, 0))
    assert sp.simplify(dpi_orth_0 - C2) == 0, f"orthogonal derivative failed: {dpi_orth_0}"
    assert sp.diff(dpi_orth_0, tau_lin) == 0 and sp.diff(dpi_orth_0, tau_quad) == 0

    # Exact global quadratic upper bound on f(w2) - f(0) at rho = 0
    # sqrt(s0^2 + sy^2 w2^2) - s0 = sy^2 w2^2 / (sqrt(s0^2 + sy^2 w2^2) + s0) <= sy^2 w2^2 / (2 s0)
    V_orth = V.subs(rho_r, 0)
    rationalized = sp.simplify((sp.sqrt(V_orth) - s0_p) * (sp.sqrt(V_orth) + s0_p) - sy_p**2 * w2_r**2)
    assert rationalized == 0, "rationalized orthogonal bound identity failed"

    # Local quadratic lower bound on profit at rho = 0
    K_net = tau_lin * mu2 * sy_p / s0_p + (c2 + tau_quad) * sy_p**2
    w2_tilde = C2 / K_net
    quad_lb = w2_r * C2 - sp.Rational(1, 2) * K_net * w2_r**2
    quad_lb_star = sp.simplify(quad_lb.subs(w2_r, w2_tilde))
    assert (
        sp.simplify(quad_lb_star - C2**2 / (2 * K_net)) == 0
    ), f"quadratic lower bound failed: {quad_lb_star}"

    # 5. Netting-subsidy reversal (rho * C2 < 0)
    # Derivative w.r.t. tau_lin of C2 * dpi_net(0) is -rho * C2 * mu2 > 0 when rho * C2 < 0
    subsidy_deriv = sp.diff(C2 * dpi_net_0, tau_lin)
    assert sp.simplify(subsidy_deriv + rho_r * C2 * mu2) == 0, "subsidy derivative failed"

    # 6. Gross-flow triangle inequality & deadband restoration
    # For w2 >= 0: (s0 + sy * w2)^2 - V(w2) = 2 * s0 * sy * w2 * (1 - rho) >= 0
    tri_diff_pos = sp.simplify((s0_p + sy_p * w2_r) ** 2 - V)
    assert sp.simplify(tri_diff_pos - 2 * s0_p * sy_p * w2_r * (1 - rho_r)) == 0
    # For w2 <= 0 (substitute w2 = -v): (s0 + sy * v)^2 - V(-v) = 2 * s0 * sy * v * (1 + rho) >= 0
    tri_diff_neg = sp.simplify((s0_p + sy_p * w2_r) ** 2 - V.subs(w2_r, -w2_r))
    assert sp.simplify(tri_diff_neg - 2 * s0_p * sy_p * w2_r * (1 + rho_r)) == 0

    # Gross-flow incremental profit decomposition (independent of s0, rho)
    pi_gross_pos = w2_r * C2 - tau_lin * mu2 * w2_r - sp.Rational(1, 2) * (c2 + tau_quad) * sy_p**2 * w2_r**2
    decomp_gross = -w2_r * (tau_lin * mu2 - C2) - sp.Rational(1, 2) * (c2 + tau_quad) * sy_p**2 * w2_r**2
    assert sp.simplify(pi_gross_pos - decomp_gross) == 0
    assert sp.diff(pi_gross_pos, s0_p) == 0 and sp.diff(pi_gross_pos, rho_r) == 0

    # 7. Audit IC gain decomposition
    g_net_expr = tau_lin * (mu0 + mu2 * sp.Abs(w2_r) - f) - tau_quad * rho_r * s0_p * sy_p * w2_r
    E_tau_gross = tau_lin * (mu0 + mu2 * sp.Abs(w2_r)) + sp.Rational(1, 2) * tau_quad * (s0_p**2 + sy_p**2 * w2_r**2)
    E_tau_net = tau_lin * f + sp.Rational(1, 2) * tau_quad * V
    assert sp.simplify((E_tau_gross - E_tau_net) - g_net_expr) == 0, "g_net identity failed"

    print("[PASS] All 7 SymPy symbolic identity groups verified identically.")


def expected_abs_net_bivariate_polar(s0, sy, rho, w2):
    """Non-circular 2D bivariate normal integral of E[|u0 + w2*y2|] in polar coordinates."""
    # u0 = s0 * r * cos(theta), y2 = sy * r * (rho * cos(theta) + sqrt(1 - rho^2) * sin(theta))
    # E[|u0 + w2*y2|] = (1/(2*pi)) * (\int_0^\infty r^2 e^{-r^2/2} dr) * \int_0^{2*pi} |a cos(t) + b sin(t)| dt
    a = s0 + rho * sy * w2
    b = math.sqrt(1.0 - rho**2) * sy * w2
    radial, _ = integrate.quad(lambda r: r * r * math.exp(-0.5 * r * r), 0.0, np.inf, epsabs=1e-14, epsrel=1e-13)
    # Locate the two zeros of a*cos(t) + b*sin(t) on [0, 2*pi] for exact splitting
    t0 = math.atan2(-a, b) % math.pi
    pts = sorted([t0, t0 + math.pi])
    angular, _ = integrate.quad(
        lambda t: abs(a * math.cos(t) + b * math.sin(t)),
        0.0,
        2.0 * math.pi,
        points=pts,
        epsabs=1e-14,
        epsrel=1e-13,
    )
    return radial * angular / (2.0 * math.pi)


def verify_numerical():
    tol = 1e-12
    c_fn = math.sqrt(2.0 / math.pi)

    # Section 6.3 benchmark parameters (Paper 1 Main, Section 6.3)
    tau_star = 0.2451
    tau_lin = 0.2573   # > tau_star (Section 6.3 global supremum fee)
    tau_quad = 1.50
    c2 = 0.05
    s0 = 1.0
    sy = 1.0
    mu0 = c_fn * s0
    mu2 = c_fn * sy
    C2 = tau_star * mu2  # supremum slow-desk entry gradient at Section 6.3 benchmark

    def f_exact(w2, rho):
        V = s0**2 + 2.0 * rho * s0 * sy * w2 + sy**2 * w2**2
        return c_fn * math.sqrt(V)

    def pi_net(w2, rho):
        V = s0**2 + 2.0 * rho * s0 * sy * w2 + sy**2 * w2**2
        return (
            w2 * C2
            - 0.5 * c2 * (sy**2) * (w2**2)
            - tau_lin * (c_fn * math.sqrt(V) - mu0)
            - 0.5 * tau_quad * (V - s0**2)
        )

    def dpi_net(w2, rho):
        V = s0**2 + 2.0 * rho * s0 * sy * w2 + sy**2 * w2**2
        return (
            C2
            - c2 * (sy**2) * w2
            - tau_lin * c_fn * (rho * s0 * sy + (sy**2) * w2) / math.sqrt(V)
            - tau_quad * (rho * s0 * sy + (sy**2) * w2)
        )

    def pi_gross(w2):
        return w2 * C2 - tau_lin * mu2 * abs(w2) - 0.5 * (c2 + tau_quad) * (sy**2) * (w2**2)

    # 1. Verify exact folded-normal identity E[|u0 + w2*y2|] = sqrt(2/pi)*sqrt(V) via 2D polar quadrature
    max_quad_err = 0.0
    for rho_test in [-0.5, 0.0, 0.5]:
        for w2_test in [0.0, 0.15, -0.25]:
            val_2d = expected_abs_net_bivariate_polar(s0, sy, rho_test, w2_test)
            err = abs(val_2d - f_exact(w2_test, rho_test))
            max_quad_err = max(max_quad_err, err)
            assert err < tol, f"2D polar quadrature mismatch at rho={rho_test}, w2={w2_test}: err={err}"

    # 2. Spectral Cauchy-contour derivative check of f'(0) and f''(0) (machine precision)
    # f^{(k)}(0) = (k! / N) * sum_{m=0}^{N-1} f(R * exp(i*theta_m)) / (R * exp(i*theta_m))^k
    R_c = 0.1
    N_c = 64
    thetas = 2.0 * np.pi * np.arange(N_c) / N_c
    z_c = R_c * np.exp(1j * thetas)
    max_fp_err = 0.0
    max_fpp_err = 0.0
    for rho_test in [-0.5, 0.0, 0.5]:
        V_c = s0**2 + 2.0 * rho_test * s0 * sy * z_c + sy**2 * z_c**2
        f_c = c_fn * np.sqrt(V_c)
        fp_cauchy = float(np.mean(f_c / z_c).real)
        fpp_cauchy = float((2.0 * np.mean(f_c / (z_c**2))).real)
        err_fp = abs(fp_cauchy - rho_test * mu2)
        err_fpp = abs(fpp_cauchy - (1.0 - rho_test**2) * mu2 * sy / s0)
        max_fp_err = max(max_fp_err, err_fp)
        max_fpp_err = max(max_fpp_err, err_fpp)
        assert err_fp < tol, f"f'(0) Cauchy err={err_fp}"
        assert err_fpp < tol, f"f''(0) Cauchy err={err_fpp}"
    print(
        f"[PASS] Closed-form E[|u0+w2*y2|], f'(0), f''(0) verified numerically: "
        f"quad_err={max_quad_err:.2e}, fp_err={max_fp_err:.2e}, fpp_err={max_fpp_err:.2e} (all < 1e-12)."
    )

    # 3. Witness 1: Orthogonal impossibility (rho = 0) at Section 6.3 benchmark
    w2_star_orth = float(optimize.brentq(lambda w: dpi_net(w, 0.0), -2.0, 2.0, xtol=1e-15, rtol=1e-15))
    pi_star_orth = pi_net(w2_star_orth, 0.0)
    foc_err_orth = abs(dpi_net(w2_star_orth, 0.0))
    assert foc_err_orth < tol, f"orthogonal FOC err={foc_err_orth}"

    K_net = tau_lin * mu2 * sy / s0 + (c2 + tau_quad) * (sy**2)
    w2_tilde = C2 / K_net
    pi_tilde = pi_net(w2_tilde, 0.0)
    pi_quad_lb = C2**2 / (2.0 * K_net)
    assert w2_star_orth > w2_tilde > 0.0
    assert pi_star_orth > pi_tilde > pi_quad_lb > 0.0
    print(
        f"[PASS] Witness 1 (Orthogonal rho=0, tau_lin={tau_lin:.4f} > {tau_star:.4f}): "
        f"C2={C2:.6f}, K_net={K_net:.6f}, w2_tilde={w2_tilde:.6f}, w2*={w2_star_orth:.6f}, "
        f"pi_lb={pi_quad_lb:.6f}, pi(w2*)={pi_star_orth:.6f}, FOC_err={foc_err_orth:.2e}"
    )

    # 4. Witness 2: Netting-subsidy reversal (rho = -0.5, C2 > 0)
    rho_sub = -0.5
    dpi0_sub = dpi_net(0.0, rho_sub)
    subsidy_boost = -rho_sub * (tau_lin * mu2 + tau_quad * s0 * sy)
    assert abs((dpi0_sub - C2) - subsidy_boost) < tol and dpi0_sub > C2
    w2_star_sub = float(optimize.brentq(lambda w: dpi_net(w, rho_sub), -2.0, 2.0, xtol=1e-15, rtol=1e-15))
    pi_star_sub = pi_net(w2_star_sub, rho_sub)
    foc_err_sub = abs(dpi_net(w2_star_sub, rho_sub))
    assert foc_err_sub < tol, f"subsidy FOC err={foc_err_sub}"
    assert w2_star_sub > w2_star_orth > 0.0 and pi_star_sub > pi_star_orth > 0.0
    print(
        f"[PASS] Witness 2 (Subsidy rho=-0.5): dpi(0)={dpi0_sub:.6f} > C2={C2:.6f} "
        f"(+{subsidy_boost:.6f} subsidy), w2*={w2_star_sub:.6f}, pi(w2*)={pi_star_sub:.6f}, FOC_err={foc_err_sub:.2e}"
    )

    # 5. Witness 3: Gross-flow deadband restoration & audit IC
    w_grid = np.linspace(-2.0, 2.0, 401)
    max_gross = max(pi_gross(w) for w in w_grid)
    assert max_gross <= tol, f"gross-flow deadband violated: {max_gross}"

    # Netting fee-saving gain g_net at both optima
    g_net_orth = tau_lin * (mu0 + mu2 * abs(w2_star_orth) - f_exact(w2_star_orth, 0.0))
    g_net_sub = (
        tau_lin * (mu0 + mu2 * abs(w2_star_sub) - f_exact(w2_star_sub, rho_sub))
        - tau_quad * rho_sub * s0 * sy * w2_star_sub
    )
    assert g_net_orth > 0.0 and g_net_sub > g_net_orth

    # Concrete audit IC calibration
    c_R_orth, fbar_orth = 0.005, 0.25
    p_aud_orth = max(0.0, (g_net_orth - c_R_orth) / fbar_orth)
    assert abs(g_net_orth - c_R_orth - p_aud_orth * fbar_orth) < tol

    c_R_sub, fbar_sub = 0.01, 1.0
    p_aud_sub = max(0.0, (g_net_sub - c_R_sub) / fbar_sub)
    assert abs(g_net_sub - c_R_sub - p_aud_sub * fbar_sub) < tol
    print(
        f"[PASS] Witness 3 (Gross-flow restoration & audit IC): max_gross={max_gross:.2e} (<=0); "
        f"rho=0: g_net={g_net_orth:.6f}, p_aud_net={p_aud_orth:.6f} (c_R={c_R_orth}, fbar={fbar_orth}); "
        f"rho=-0.5: g_net={g_net_sub:.6f}, p_aud_net={p_aud_sub:.6f} (c_R={c_R_sub}, fbar={fbar_sub})"
    )


if __name__ == "__main__":
    verify_symbolic()
    verify_numerical()
    print("[PASS] Internal multi-strategy netting verification complete.")
