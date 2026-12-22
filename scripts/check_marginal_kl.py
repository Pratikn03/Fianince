"""Numerical check of Technical Appendix Theorem thm:marginal_kl_exact (marginal versus conditional KL under a
deadband).

Units: sigma = 1, s = kappa*sigma_1/sigma, z = theta/sigma_1, r = sigma_2/sigma_1.
Exact densities (Lemma 5) are integrated with mpmath; nothing is simulated.
"""

import sys
from functools import partial
from itertools import pairwise

import mpmath
from mpmath import erfc, exp, gamma, log, log1p, mp, mpf, pi, quad, sin, sqrt

mp.dps = 40
FAIL = []


def phi(x):
    return exp(-x * x / 2) / sqrt(2 * pi)


def sf(x):
    return erfc(x / sqrt(2)) / 2


def ok(name, cond, info=""):
    if not cond:
        FAIL.append(name)
        print("FAIL", name, info)


def like(y, s, z, odd=True):
    """h(y) = p(y)/phi(y) - 1 from the closed form of Lemma 5."""
    w = sqrt(1 + s * s)
    base = y * y / 2

    def branch(t):
        return exp(base - ((t + s * z) / w) ** 2 / 2) / w * sf((z - s * t) / w)

    if odd:
        return -2 * sf(z) + branch(y) + branch(-y)
    return -sf(z) + branch(y)


def convolution_term(u, s, z, y):
    m = s * (u - z)
    return phi(u) * (exp(-m * m / 2) * mpmath.cosh(y * m) - 1)


def f_kl(x):
    if abs(x) < mpf("1e-8"):
        return x * x / 2 - x**3 / 6 + x**4 / 12
    return (1 + x) * log1p(x) - x


def f_rev(x):
    if abs(x) < mpf("1e-8"):
        return x * x / 2 - x**3 / 3 + x**4 / 4
    return x - log1p(x)


def f_hel(x):
    return (x / (sqrt(1 + x) + 1)) ** 2


def divergences(s, r, z, odd=True, funcs=(f_kl, f_rev, f_hel)):
    """KL(P1||P2), KL(P2||P1), Hellinger^2 by Gauss-Legendre panels."""
    w = sqrt(1 + s * s)
    ys = z * sqrt((w + 1) / (w - 1))
    top = ys + 24 * w / min(ys, 6)
    pts = sorted({mpf(i) for i in range(0, 13, 2)} | {z / s}
                 | {ys + d / z for d in (-24, -12, -6, -3, 0, 3, 6, 12, 24)} | {top})
    pts = [p for p in pts if 0 <= p <= top]
    nodes = GL
    out = [mpf(0)] * len(funcs)
    for a, b in pairwise(pts):
        n = max(1, min(8, int((b - a) / 3) + 1))
        for i in range(n):
            lo, half = a + (b - a) * i / n, (b - a) / n / 2
            for x, wt in nodes:
                y = lo + half * (1 + x)
                for sign in ((1,) if odd else (1, -1)):
                    h2 = like(sign * y, r * s, z / r, odd)
                    rho = (like(sign * y, s, z, odd) - h2) / (1 + h2)
                    c = wt * half * phi(y) * (1 + h2) * (2 if odd else 1)
                    for j, f in enumerate(funcs):
                        out[j] += c * f(rho)
    return out


def legendre(n):
    res = []
    for i in range(1, n + 1):
        x = mp.cos(pi * (i - mpf(1) / 4) / (n + mpf(1) / 2))
        for _ in range(8):
            p0, p1 = mpf(1), x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            d = n * (x * p1 - p0) / (x * x - 1)
            x -= p1 / d
        res.append((x, 2 / ((1 - x * x) * d * d)))
    return res


GL = legendre(24)


def big_m(s, z):
    return 4 * s * s * phi(z) / z**3


def second_moment(s, z):
    return 2 * s * s * ((1 + z * z) * sf(z) - z * phi(z))


def cond_kl(s, r, z):
    """KL of (Z, Y): half the mean squared gap of the two means given Z (closed form)."""
    z2 = z / r
    beyond = (1 + z * z) * sf(z2) + (z2 - 2 * z) * phi(z2)
    top = (1 - r) ** 2 * (z2 * phi(z2) + sf(z2))
    return second_moment(s, z) / 2 + s * s * (top - beyond)


def predict(s, z):
    """Leading terms of Theorem 2: (KL, reverse KL, H^2) and the exponent c."""
    w = sqrt(1 + s * s)
    if w < 3 - mpf("1e-20"):
        m2 = big_m(s, z) ** 2
        return [m2 / 4, m2 / 4, m2 / 8], mpf(1), 6
    p = w / (w - 1)
    ys = z * sqrt((w + 1) / (w - 1))
    base = 2 * w ** (-p) * phi(ys) / ys
    trig = pi / sin(pi / (w - 1))
    hel = p * gamma(-p) * gamma(p - mpf(1) / 2) / sqrt(pi)
    return [base * (w - 1) * trig, base * trig, base * hel], (w + 1) / (2 * (w - 1)), 1


def tail_term(s, z):
    w = sqrt(1 + s * s)
    a = z * sqrt((w + 1) / (w - 1))
    return 2 * (w - 1) * w ** (-w / (w - 1)) * pi / sin(pi / (w - 1)) * phi(a) / a


def upper(s, r, z):
    """Explicit upper bound of Theorem 1(b)."""
    w = sqrt(1 + s * s)
    a = z * sqrt((w + 1) / (w - 1))
    p = 1 - 2 * sf(z / r)
    lam = log(1 / p)
    mid = max(exp(-z * z * (1 + 1 / (2 * s * s))), exp(-a * a / 2))
    tail = phi(a) * ((1 + mpf(3) / 2 * s * s) * (a + 1 / a) + 5 * (1 + lam) / a)
    return (mpf("52.25") * big_m(s, z) ** 2 + 4 * exp(-z * z * (1 + 1 / (8 * s * s)))
            + mpf(25) / 2 / sqrt(2 * pi) * (a - z / s) * mid) / p + tail


def lowers(s, r, z):
    """Theorem 1(c), then Theorem 1(d) for (KL, reverse KL, H^2), or None if its condition fails."""
    w, w2 = sqrt(1 + s * s), sqrt(1 + (r * s) ** 2)
    a = z * sqrt((w + 1) / (w - 1))
    bulk = (1 - r * r) ** 2 / 16 * big_m(s, z) ** 2 * exp(-(12 + 6 * s * s) / z**2)
    if a * a * (w * w / w2**2 - 1) < 6:
        return bulk, None
    b = sf(a + 2 / ((w - 1) * a))
    return bulk, [mpf(c) * b for c in ("1.74", "1", "0.64")]


def main():
    r = mpf(1) / 2
    # Lemma 5 against direct convolution
    for s, z, y in ((1, 2, 1), (4, 3, 5), (mpf("0.5"), 1, 2)):
        s, z, y = mpf(s), mpf(z), mpf(y)
        direct = 2 * quad(partial(convolution_term, s=s, z=z, y=y), [z, z + 1, z + 3, z + 8, z + 20])
        ok("lemma1", abs(direct - like(y, s, z)) < mpf("1e-20"), (s, z, y))
    # number printed in the current Technical Appendix (kappa=.1, sigma=1, sigma_1=2, sigma_2=1, z_1=3)
    d = divergences(mpf("0.2"), r, mpf(3))[0]
    c = cond_kl(mpf("0.2"), r, mpf(3))
    print(f"paper check: marginal {mp.nstr(d, 5)} (6.622e-11), conditional {mp.nstr(c, 4)} (8.14e-6)")
    ok("paper", abs(d / mpf("6.622e-11") - 1) < mpf("1e-3") and abs(c / mpf("8.14e-6") - 1) < mpf("2e-3"))

    grid = [mpf(x) for x in (4, 8, 16, 32)]
    print("\nratio exact/leading term; 'fit c' = slope of -log(z^k D) in z^2 over the last two z")
    print("s, w | KL at z=4,8,16,32; then reverse KL, H^2 at z=32 | fit c, theory c")
    for s in (mpf("0.5"), mpf(1), mpf(2), mpf("2.5"), 2 * sqrt(2), mpf(4), mpf(8)):
        rows = [divergences(s, r, z) for z in grid]
        pred, cc, k = zip(*[predict(s, z) for z in grid])
        rat = [rows[i][0] / pred[i][0] for i in range(4)]
        fit = -(log(rows[3][0] * grid[3] ** k[0]) - log(rows[2][0] * grid[2] ** k[0])) / (grid[3] ** 2 - grid[2] ** 2)
        extra = [rows[3][j] / pred[3][j] for j in (1, 2)]
        shown = " ".join(mp.nstr(x, 5) for x in rat + extra)
        print(f"{mp.nstr(s, 4)}, {mp.nstr(sqrt(1 + s * s), 4)} | {shown} | {mp.nstr(fit, 6)}, {mp.nstr(cc[0], 6)}")
        ok("exponent", abs(fit - cc[0]) < mpf("2e-3"), (s, fit, cc[0]))
        ok("ratio", all(abs(x - 1) < mpf("0.12") for x in [rat[3], *extra]), (s, rat[3], extra))
        for z, row in zip(grid, rows):
            bulk, tail = lowers(s, r, z)
            ok("upper", row[0] <= upper(s, r, z), (s, z))
            ok("bulk", bulk <= min(row[0], row[1]) and bulk / 2 <= row[2], (s, z))
            ok("tail", tail is None or all(t <= d for t, d in zip(tail, row)), (s, z))
    # more bound checks, small z and other ratios
    for s in (mpf("0.3"), mpf(1), mpf(3), mpf(10)):
        for rr in (mpf("0.2"), mpf("0.9")):
            for z in (mpf("0.5"), mpf(1), mpf(2), mpf(6)):
                row = divergences(s, rr, z)
                lo = lowers(s, rr, z)
                ok("upper2", row[0] <= upper(s, rr, z), (s, rr, z))
                ok("bulk2", lo[0] <= min(row[0], row[1]), (s, rr, z))
                ok("tail2", lo[1] is None or all(t <= d for t, d in zip(lo[1], row)), (s, rr, z))
                ok("hel", row[2] <= min(row[0], row[1]), (s, rr, z))
                k = cond_kl(s, rr, z)
                m = big_m(s, z)
                ok("cond", (1 - rr) ** 2 * m / 2 * exp(-6 / z**2) <= k <= m / 2, (s, rr, z))
                ok("dpi", row[0] <= k, (s, rr, z))

    print("\nraw slope of -log KL in z^2, polynomial factor NOT removed, on z in [2,3], [3,4], [4,6]")
    for s in (mpf(1), mpf(2), mpf(4), mpf(8)):
        v = [(z, divergences(s, r, z, funcs=(f_kl,))[0], cond_kl(s, r, z)) for z in map(mpf, (2, 3, 4, 6))]
        mar, con = ([mp.nstr(-log(q[i] / p[i]) / (q[0] ** 2 - p[0] ** 2), 4) for p, q in pairwise(v)]
                    for i in (1, 2))
        print(mp.nstr(s, 3), "marginal", *mar, "(limit", mp.nstr(predict(s, mpf(4))[1], 4) + ")",
              "| conditional", *con, "(limit 0.5)")
    # Gauss-Legendre panels against an independent tanh-sinh integration of P1 log(P1/P2)
    for s, z in ((mpf(1), mpf(3)), (mpf(4), mpf(4))):
        def integrand(y, s=s, z=z):
            a, b = 1 + like(y, s, z), 1 + like(y, r * s, z / r)
            return 2 * phi(y) * a * log(a / b)
        alt = quad(integrand, [0, 1, 2, 4, 6, 8, 12, 20, 40, 80])
        ok("quadrature", abs(alt / divergences(s, r, z, funcs=(f_kl,))[0] - 1) < mpf("1e-8"), (s, z, alt))

    print("\nmarginal / conditional^2 (tends to 1 iff s < 2 sqrt 2)")
    for s in (mpf(1), mpf(2), mpf(4)):
        print(mp.nstr(s, 3), " ".join(mp.nstr(divergences(s, r, z, funcs=(f_kl,))[0] / cond_kl(s, r, z) ** 2, 5)
                                      for z in grid))
    print("\nnear the transition, s=2.8 (theory c=1): ratio to leading term is NOT near 1 at moderate z")
    print(" ".join(mp.nstr(divergences(mpf("2.8"), r, z, funcs=(f_kl,))[0] / predict(mpf("2.8"), z)[0][0], 4)
                   for z in (mpf(8), mpf(16), mpf(32), mpf(64))))

    print("same, divided by bulk + tail leading terms (not proved uniformly in s)")
    print(" ".join(mp.nstr(divergences(mpf("2.8"), r, z, funcs=(f_kl,))[0]
                           / (big_m(mpf("2.8"), z) ** 2 / 4 + tail_term(mpf("2.8"), z)), 4)
                   for z in (mpf(8), mpf(16), mpf(32), mpf(64))))

    print("\none-sided (not odd) map: exact KL / leading term of Proposition 4")
    for s in (mpf(1), mpf(2), mpf(4)):
        vals = []
        for z in grid:
            lead = s * s * phi(z) ** 2 / (2 * z**4) if s < 2 * sqrt(2) else predict(s, z)[0][0] / 2
            vals.append(divergences(s, r, z, odd=False, funcs=(f_kl,))[0] / lead)
        print(mp.nstr(s, 3), " ".join(mp.nstr(v, 5) for v in vals))
        ok("onesided", abs(vals[-1] - 1) < mpf("0.12"), (s, vals[-1]))
    print("\n" + ("ALL CHECKS PASSED" if not FAIL else f"FAILED: {sorted(set(FAIL))}"))
    return bool(FAIL)


if __name__ == "__main__":
    sys.exit(main())
