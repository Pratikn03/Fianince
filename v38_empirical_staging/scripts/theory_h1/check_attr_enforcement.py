"""Checks for the audit-and-fine thresholds against merging (supplement Proposition prop:attr_auditmerge).

Setting: pure kink tau(u) = gbar*|u| (and, in check 4, tau(u) = gbar*|u| + q*u^2/2) on billing units.
A twin with flow w*s may be billed in the unit of independent background flow u0 ~ N(m, sig0^2).
If merged, an audit (probability p_a) reveals it and a fine f per unit of merged twin flow |w s| is paid;
pi = p_a * f.  The twin's marginal cost at w = 0 is computed by finite differences with quadrature and
compared with the closed forms of the proposition:

  fixed merge   : C'_+(0) = c*E[s] + pi*E|s|,  c = E[tau'(u0)]           -> lock iff pi >= gbar + |c|
  ex post merge : (pure kink) for s >= 0, C'_+(0) = gbar*mu - (2gbar - pi)_+ * mu * P(u0 < 0)
                  for s <= 0, C'_+(0) = gbar*mu - (2gbar - pi)_+ * mu * P(u0 > 0)  -> lock iff pi >= 2 gbar

Run: python -I check_attr_enforcement.py
"""
import numpy as np
from scipy import integrate
from scipy.stats import norm

GBAR = 1.0
TOL = 2e-4


def folded_mean(mu, sig):
    """E|X| for X ~ N(mu, sig^2)."""
    return sig * np.sqrt(2 / np.pi) * np.exp(-mu**2 / (2 * sig**2)) + mu * (1 - 2 * norm.cdf(-mu / sig))


def halfnormal_pdf(x):
    return 2 * norm.pdf(x) if x >= 0 else 0.0


MU = np.sqrt(2 / np.pi)  # E|s| for a half-normal s


def fixed_merge_cost(w, m, sig0, pi, sign, q=0.0):
    """E[tau(u0 + w s) - tau(u0)] / w + pi*E|s|, s = sign * |Z|, Z standard normal."""
    def integrand(a):  # a = |s|
        y = sign * w * a
        lin = GBAR * (folded_mean(m + y, sig0) - folded_mean(m, sig0))
        quad = 0.5 * q * ((m + y) ** 2 + sig0**2 - m**2 - sig0**2)
        return (lin + quad) * halfnormal_pdf(a)
    val, _ = integrate.quad(integrand, 0, 12, limit=200, epsabs=1e-13)
    return val / w + pi * MU


def expost_cost(w, m, sig0, pi, sign):
    """E[min(own bill, merged bill + fine)] / w for the pure kink, chosen after (u0, s) are seen."""
    def inner(a):
        y = sign * w * a
        own = GBAR * abs(y)
        f = lambda u: min(own, GBAR * (abs(u + y) - abs(u)) + pi * abs(y)) * norm.pdf(u, m, sig0)
        # split at the kinks u = 0 and u = -y for accuracy
        pts = sorted({-abs(y), 0.0, abs(y)})
        lo, hi = m - 12 * sig0, m + 12 * sig0
        edges = [lo] + [p for p in pts if lo < p < hi] + [hi]
        tot = sum(integrate.quad(f, edges[i], edges[i + 1], limit=200, epsabs=1e-14)[0]
                  for i in range(len(edges) - 1))
        return tot * halfnormal_pdf(a)
    val, _ = integrate.quad(inner, 0, 10, limit=100, epsabs=1e-12)
    return val / w


def main():
    w = 1e-5
    ok = True
    print("Check 1: fixed merge, pure kink, c = gbar*(2*Phi(m/sig0) - 1)")
    for m, sig0 in [(0.0, 1.0), (0.5, 1.0), (-1.0, 0.7)]:
        c = GBAR * (2 * norm.cdf(m / sig0) - 1)
        thr = GBAR + abs(c)
        for pi in [0.0, 0.5 * thr, thr, thr + 0.25]:
            for sign in (+1, -1):
                num = fixed_merge_cost(w, m, sig0, pi, sign)
                closed = c * sign * MU + pi * MU
                margin = GBAR * MU - num  # D+Pi at w=0 for twin with g = gbar*E|s|
                ok &= abs(num - closed) < TOL
                print(f"  m={m:+.1f} sig0={sig0:.1f} pi={pi:.3f} sign={sign:+d}: cost={num:.5f} closed={closed:.5f} "
                      f"margin={margin:+.5f}")
            locked = all(GBAR * MU - (c * sg * MU + pi * MU) <= 1e-12 for sg in (+1, -1))
            ok &= (locked == (pi >= thr - 1e-12))
            print(f"    threshold gbar+|c| = {thr:.5f}; both locked: {locked}")

    print("Check 2: ex post merge, pure kink, threshold 2*gbar")
    for m, sig0 in [(0.0, 1.0), (0.5, 1.0)]:
        pneg, ppos = norm.cdf(-m / sig0), 1 - norm.cdf(-m / sig0)
        for pi in [1.0, 1.5, 1.99, 2.0, 2.5]:
            for sign, popp in ((+1, pneg), (-1, ppos)):
                num = expost_cost(w, m, sig0, pi, sign)
                closed = GBAR * MU - max(2 * GBAR - pi, 0) * MU * popp
                ok &= abs(num - closed) < 5 * TOL
                print(f"  m={m:+.1f} pi={pi:.2f} sign={sign:+d}: cost={num:.5f} closed={closed:.5f} "
                      f"awakens={GBAR * MU - num > 1e-6}")

    print("Check 3: pointwise inequality |u0+y| - |u0| + (pi/gbar)|y| >= |y| when pi >= 2 gbar")
    rng = np.random.default_rng(20261219)
    u0 = rng.standard_t(3, 10**6) * 3
    y = rng.standard_cauchy(10**6)
    lhs = GBAR * (np.abs(u0 + y) - np.abs(u0)) + 2 * GBAR * np.abs(y)
    viol = np.sum(lhs < GBAR * np.abs(y) - 1e-9)
    ok &= viol == 0
    print(f"  violations at pi = 2 gbar over 1e6 draws: {viol}")
    lhs2 = GBAR * (np.abs(u0 + y) - np.abs(u0)) + 1.9 * GBAR * np.abs(y)
    print(f"  violations at pi = 1.9 gbar (expected > 0): {np.sum(lhs2 < GBAR * np.abs(y) - 1e-9)}")

    print("Check 4: fixed merge, elastic net tau = gbar|u| + q u^2/2: c = gbar(2Phi(m/sig0)-1) + q m")
    for m, sig0, q in [(0.5, 1.0, 1.5), (-0.3, 1.0, 0.8)]:
        c = GBAR * (2 * norm.cdf(m / sig0) - 1) + q * m
        for sign in (+1, -1):
            num = fixed_merge_cost(w, m, sig0, 0.0, sign, q=q)
            ok &= abs(num - c * sign * MU) < TOL
            print(f"  m={m:+.1f} q={q}: cost={num:.5f} closed={c * sign * MU:.5f}; threshold gbar+|c|={GBAR + abs(c):.5f}")

    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
