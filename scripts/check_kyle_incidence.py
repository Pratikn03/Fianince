"""Checks for the subsection on who bears a fee on informed orders (labels kin_).

Part R (rigorous): integer interval arithmetic with outward rounding (step 2^-220, no floating point and no external
library): the constants of the one-trader theorem, the shares s(N) for 2 <= N <= 1151, the table of least numbers of
traders, the fees of the reversal corollary. Part F (floating point, a check and not a proof): the two identities on
random profiles, solutions of the first-order condition with a fee, the many-trader share sigma. Both parts have
negative controls. Running time about 15 seconds. Exit code 0 if everything passes.
"""

import itertools
import sys
import time
from fractions import Fraction
from math import isqrt

import numpy as np
from scipy.integrate import solve_bvp
from scipy.optimize import root
from scipy.stats import norm

_trapezoid = getattr(np, "trapezoid", None) or np.trapz  # numpy 2 renamed trapz

B = 220
ONE = 1 << B
fails = 0


class Iv:
    """Interval [a, b] * 2^-B with integers a <= b; every operation rounds outward."""

    def __init__(self, a, b=None):
        if b is None:
            f = Fraction(a)
            a = f.numerator * ONE // f.denominator
            b = -(-f.numerator * ONE // f.denominator)
        self.a, self.b = a, b

    def __add__(self, o):
        return Iv(self.a + o.a, self.b + o.b)

    def __neg__(self):
        return Iv(-self.b, -self.a)

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        p = (self.a * o.a, self.a * o.b, self.b * o.a, self.b * o.b)
        return Iv(min(p) >> B, -(-max(p) >> B))

    def inv(self):
        if self.a <= 0:
            raise ValueError("division by an interval that is not positive")
        return Iv(ONE * ONE // self.b, -(-ONE * ONE // self.a))

    def __truediv__(self, o):
        return self * o.inv()

    def sqrt(self):
        if self.a < 0:
            raise ValueError("square root of a negative number")
        return Iv(isqrt(self.a * ONE), isqrt(self.b * ONE) + 1)

    def mag(self):
        return max(abs(self.a), abs(self.b))

    def lt(self, o):
        return self.b < o.a

    def __float__(self):
        return (self.a + self.b) / 2 / ONE


def check(name, ok, info=""):
    global fails
    fails += not ok
    print(("PASS " if ok else "FAIL ") + name, info, flush=True)


def atan_inv(n):
    """arctan(1/n), alternating series with the first omitted term as error."""
    s, k = Fraction(0), 0
    while (t := Fraction(1, (2 * k + 1) * n ** (2 * k + 1))) > Fraction(1, ONE):
        s, k = s + (-1) ** k * t, k + 1
    return Iv(s - t) + Iv(0, Iv(2 * t).b)


def exp_one():
    s, t, k = Fraction(0), Fraction(1), 0
    while t > Fraction(1, ONE):
        s, k = s + t, k + 1
        t /= k
    return Iv(Iv(s).a, Iv(s + 2 * t).b)


PI = Iv(16) * atan_inv(5) - Iv(4) * atan_inv(239)
CP = (Iv(2) / PI).sqrt()
CM = (PI / (Iv(2) * exp_one())).sqrt()
ROOT2 = Iv(2).sqrt()


def kappa(z):
    """2 Phi(z) - 1 = c_+ sum (-1)^k z^(2k+1) / (2^k k! (2k+1)); terms decrease for k >= z^2/2."""
    z = Fraction(z)
    t, s, k = z, Fraction(0), 0
    while k < 10 or t > Fraction(1, 10**40):
        s += (-1) ** k * t / (2 * k + 1)
        k += 1
        t = t * z * z / (2 * k)
    if 2 * k < z * z:
        raise ValueError("too few terms")
    return CP * Iv(Iv(s - t).a, Iv(s + t).b)


def share(n, flip=1):
    """s(N) = (N-1)/(2(N+1)) sum T_k; the sum of |T_i| over i >= k is at most 2(k+1)|T_k|."""
    r = Iv(Fraction(n, n + 1))
    r2 = r * r
    rm, t, s, m, k = r * r2, Iv(1), Iv(1), 3, 0
    while True:
        t = -(t * Iv(flip * (m - 2) * (n - m)) * rm / (Iv(n * (n + 1)) - Iv(n * n - m * m) * rm))
        k += 1
        e = 2 * (k + 1) * t.mag()
        if e < ONE >> 60:
            return Iv(s.a - e, s.b + e) * Iv(Fraction(n - 1, 2 * (n + 1)))
        s, rm, m = s + t, rm * r2, m + 2


def test_m(n, z):
    """beta_N and m_N(z)."""
    beta = (Iv(3).sqrt() / Iv(n)).sqrt()
    z = Iv(Fraction(z))
    s = (beta + (beta * beta + Iv(4) * CP * z).sqrt()) * Iv(Fraction(1, 2))
    return beta, z * (CM / s - CP)


def rigorous():
    print("--- Part R: rigorous")
    c = Fraction("11.6")
    check("one trader: 4(5/2 + pi/8) < 11.6", (Iv(10) + PI * Iv(Fraction(1, 2))).lt(Iv(c)))
    k1 = kappa(1)
    tail = (Iv(1) - k1) * Iv(Fraction(1, 2))
    check("one trader: (1-Phi(1))/11.6 > 1/75", Iv(Fraction(1, 75)).lt(tail / Iv(c)))
    check(
        "one trader: 1/2 - sqrt(kappa(1)(1-kappa(1))) > 1/75",
        Iv(Fraction(1, 75)).lt(Iv(Fraction(1, 2)) - (k1 * (Iv(1) - k1)).sqrt()),
    )
    check("kappa(0.6745) > 1/2", Iv(Fraction(1, 2)).lt(kappa("0.6745")))
    check("control: kappa(0.6744) < 1/2", kappa("0.6744").lt(Iv(Fraction(1, 2))))
    check("control: 1/70 in place of 1/75 fails", not Iv(Fraction(1, 70)).lt(tail / Iv(c)))

    lim = ROOT2 - Iv(1)
    vals = {n: share(n) for n in range(2, 1152)}
    check("s(N) < s(N+1) for 2 <= N <= 1150", all(x.lt(y) for x, y in itertools.pairwise(vals.values())))
    check("0 < s(N) < sqrt2 - 1 for 2 <= N <= 1151", all(x.a > 0 and x.lt(lim) for x in vals.values()))
    check("s(3) encloses 1/4", vals[3].a <= ONE // 4 <= vals[3].b)
    for n, lo, hi in (
        (2, "0.17433", "0.17434"),
        (5, "0.31473", "0.31474"),
        (10, "0.36432", "0.36433"),
        (100, "0.40921", "0.40922"),
    ):
        check(f"s({n}) in ({lo}, {hi})", Iv(Fraction(lo)).lt(vals[n]) and vals[n].lt(Iv(Fraction(hi))))
    check("control: a wrong sign in the recursion gives s(100) > sqrt2 - 1", lim.lt(share(100, -1)))

    table = (
        ("0.02", 316),
        ("0.05", 154),
        ("0.1", 98),
        ("0.2", 73),
        ("0.284", 70),
        ("0.4", 76),
        ("0.6", 113),
        ("0.8", 246),
        ("1", 1329),
    )
    for z, n in table:
        b, m = test_m(n, z)
        b1, m1 = test_m(n - 1, z)
        ok = b.lt(m) and m1.lt(b1) and n * min(Fraction(z), 1) >= Fraction("5.6")
        check(f"z = {z}: m_N > beta_N at N = {n}, fails at N - 1, N min(z,1) >= 5.6", ok)
    for n, low in ((10**3, "0.799"), (10**4, "0.940"), (10**5, "0.981"), (10**6, "0.994")):
        b, m = test_m(n, "0.284")
        check(f"share at z = 0.284, N = {n} is above {low}", Iv(Fraction(low)).lt(Iv(1) - b / m))
    top = CM * CM / (CP * CP * CP)
    check("critical fee in (1.137, 1.138)", Iv(Fraction("1.137")).lt(top) and top.lt(Iv(Fraction("1.138"))))
    for n, z in ((2, "0.968"), (3, "1.151"), (5, "1.383"), (10, "1.691")):
        check(
            f"kappa({z}) > {n}/{n + 1}, and not at {z} - 0.001",
            Iv(Fraction(n, n + 1)).lt(kappa(z)) and kappa(Fraction(z) - Fraction(1, 1000)).lt(Iv(Fraction(n, n + 1))),
        )


def identity_error(n, rng, coef):
    """Difference of the two sides of the identities for a random order X(V, Theta), Theta in {0, 1}."""
    x, wt = np.polynomial.legendre.leggauss(300)
    v, m = 8 * x, 8 * wt * norm.pdf(8 * x)
    a, b, c = rng.normal(size=3)
    orders = ((0.3, a * v + np.sin(3 * v)), (0.7, b * v + c * np.tanh(v) + 0.5))
    y = np.arange(-60, 60, 0.02)
    lik = [(pr, norm.pdf(y - q[:, None]), y - q[:, None]) for pr, q in orders]
    f = sum(pr * (m @ k) for pr, k, _ in lik)
    p = sum(pr * ((m * v) @ k) for pr, k, _ in lik) / np.maximum(f, 1e-300)

    def mean(fun):
        return sum(pr * np.sum(m[:, None] * k * fun(u)) * 0.02 for pr, k, u in lik)

    lam, vv = np.sqrt(n) / (n + 1), v[:, None]
    w, loss = 1 - mean(lambda u: 0 * u + p * p), mean(lambda u: u * p)
    one = w * (1 - w) - loss**2 - mean(lambda u: (p - (1 - w) * vv - loss * u) ** 2)
    two = (
        loss
        - lam
        - coef * (w - 1 / (n + 1))
        + (n + 1) / (2 * np.sqrt(n)) * mean(lambda u: (p - lam * (np.sqrt(n) * vv + u)) ** 2)
    )
    return abs(one), abs(two)


GU, WU = np.polynomial.hermite_e.hermegauss(60)
WU = WU / np.sqrt(2 * np.pi)


def solve(n, z, nodes=90, top=6.0):
    """Odd solution of the first-order condition; returns residual, loss, pricing error, revenue."""
    x, wt = np.polynomial.legendre.leggauss(nodes)
    v = z + (top - z) * (x + 1) / 2
    m, atom = wt * (top - z) / 2 * norm.pdf(v), 2 * norm.cdf(z) - 1

    def price(y, q):
        a, b = np.exp(-0.5 * (y[..., None] - q) ** 2), np.exp(-0.5 * (y[..., None] + q) ** 2)
        return ((a - b) @ (m * v)) / (atom * np.exp(-0.5 * y * y) + (a + b) @ m)

    def foc(q):
        p = price(q[:, None] + GU, q)
        return p @ WU + q * (p @ (WU * GU)) / n - (v - z)

    q = root(foc, 0.95 * np.sqrt(n) * (v - z), options={"xtol": 1e-13, "maxfev": 10**5}).x
    p, p0 = price(q[:, None] + GU, q), price(GU, q)
    loss = 2 * m @ (p @ (WU * GU)) + atom * (p0 @ (WU * GU))
    return np.abs(foc(q)).max(), loss, 1 - 2 * m @ ((p * p) @ WU) - atom * ((p0 * p0) @ WU), 2 * z * m @ q


def sigma(zeta, top=5.5):
    """Many-trader share from the boundary value problem for gamma = (sqrt g - 1)/zeta and S = (v - s)/zeta."""

    def rhs(v, y):
        rho = 1 + zeta * y[0]
        return np.vstack([0.5 * (v * y[0] + y[1] - 1 / rho), y[0] / rho])

    def ends(ya, yb):
        return np.array([ya[1], top * yb[0] + yb[1] - 1 / (1 + zeta * yb[0])])

    x = np.linspace(0, top, 400)
    sol = solve_bvp(rhs, ends, x, np.vstack([1 / (1 + x), 0.5 * np.log1p(x)]), tol=1e-9, max_nodes=10**5)
    v = np.linspace(0, top, 100001)
    y, ph = sol.sol(v), 2 * norm.pdf(v)
    return _trapezoid(y[0] * ph, v) / _trapezoid((v - zeta * y[1]) * ph, v)


def floating():
    print("--- Part F: floating point (checks, not proofs)")
    rng = np.random.default_rng(1)
    err = [identity_error(n, rng, (n - 1) / (2 * np.sqrt(n))) for n in (1, 2, 5, 20) for _ in range(3)]
    check("both identities on 12 random orders with a signal", np.max(err) < 1e-9, f"{np.max(err):.1e}")
    bad = min(identity_error(n, rng, n / (2 * np.sqrt(n)))[1] for n in (1, 2, 5))
    check("control: coefficient N in place of N - 1 fails", bad > 1e-3, f"{bad:.1e}")
    for z in (0.01, 0.1, 0.5, 1.0, 1.7):
        res, loss, w, _ = solve(1, z)
        gap = (0.5 - loss) / max(z * z * norm.sf(z) / 11.6, min(z, 1) ** 2 / 75)
        check(
            f"one trader, z = {z}: loss below 1/2 by at least the bound",
            res < 1e-9 and gap > 1,
            f"factor {gap:.1f}, w = {w:.4f}",
        )
    for n in (2, 3, 10):
        l0, out = np.sqrt(n) / (n + 1), []
        for z in (0.0025, 0.005, 0.01):
            _, loss, _, rev = solve(n, z)
            out.append((loss - l0) / rev)
        ext = (8 * out[0] - 6 * out[1] + out[2]) / 3
        check(
            f"N = {n}: share extrapolated to z = 0",
            abs(ext - float(share(n))) < 2e-3,
            f"{ext:.5f} against {float(share(n)):.5f}",
        )
    check("sigma near 0 against sqrt2 - 1", abs(sigma(1e-4) - np.sqrt(2) + 1) < 1e-4, f"{sigma(1e-4):.6f}")
    grid = [sigma(t) for t in (0.02, 0.1, 0.5, 1.0, 2.0, 4.0)]
    check(
        "sigma increases on a grid and is below 1",
        all(x < y < 1 for x, y in itertools.pairwise(grid)),
        " ".join(f"{x:.3f}" for x in grid),
    )
    _, loss, _, rev = solve(400, 1 / 400)
    check("N = 400, N z = 1: share near sigma(1)", abs((loss - 20 / 401) / rev - sigma(1.0)) < 5e-3)


if __name__ == "__main__":
    start = time.time()
    rigorous()
    floating()
    print(f"failed checks: {fails}; {time.time() - start:.1f} s")
    sys.exit(bool(fails))
