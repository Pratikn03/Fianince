"""Checks for the results on monotone aggregate orders with jumps (one-period Kyle game, N informed traders).

None of these checks is part of a proof; every proof in the text is by hand.
1. exact rationals: the two best-response inequalities at a jump, and the profit inequality;
2. the integration-by-parts identity with a gap, and the change of Q^N (v - pbar(Q)) across a gap, on a synthetic price;
3. the flatness inequality for random monotone orders;
4. the two-atom identity;
5. grid objects of an absolute-residual solver: the relative residual, computed without cancellation.
Usage: python check_kyle_jumps.py
"""

import random
from fractions import Fraction as Fr

import numpy as np


def exact(trials=100000):
    rng = random.Random(20)
    worst = Fr(0)
    for _ in range(trials):
        n = rng.choice([2, 3, 4, 7, 18, 19, 350, 351, 5000, 10**6])
        q = Fr(rng.randint(1, 60), rng.randint(1, 60))
        d = Fr(rng.randint(1, 400), rng.randint(1, 400)) / rng.choice([1, n, n * n])
        q2, om, e = q * (1 + d), Fr(rng.randint(1, 50), rng.randint(1, 50)), Fr(1, n)
        hi = e * q * om / (q2 - (1 - e) * q)  # trader facing (1-e)q and moving the total to q2
        lo = max(Fr(0), (q - (1 - e) * q2) * om / (e * q2))  # trader facing (1-e)q2 and moving it to q
        assert hi == om / (1 + n * d) and lo == om * max(Fr(0), 1 - n * d / (1 + d)) and lo < hi
        assert (1 + d) ** n * lo < om if n <= 351 else True  # the interval of the last proposition is not empty
        o2 = lo + (hi - lo) * Fr(rng.randint(0, 40), 40)
        left = Fr(n, 2) * (q**2 * om**2 - q2**2 * o2**2)
        integral = (1 / q**2 - 1 / q2**2) / 2
        right = Fr(3, 64) * (om - o2) ** 2 / integral
        assert left >= right and q2 * o2 < q * om
        worst = max(worst, right / left)
    print(f"1. exact: {trials} rational jumps, all inequalities hold; largest right/left in the profit inequality {float(worst):.4f}")


def gap_identities():
    x, w = np.polynomial.legendre.leggauss(60)

    def quad(f, a, b, k=40):
        e = np.linspace(a, b, k + 1)
        c, h = (e[1:] + e[:-1]) / 2, (e[1:] - e[:-1]) / 2
        return float((f(c[:, None] + h[:, None] * x) * w * h[:, None]).sum())

    def solve(f, a, b):
        s = np.sign(f(a))
        for _ in range(200):
            c = (a + b) / 2
            a, b = (c, b) if np.sign(f(c)) == s else (a, c)
        return (a + b) / 2

    big = 0.0
    for n in (2, 5, 19):
        e = 1 / n
        c, k = 0.9, 2.0 * np.sqrt(n)
        pi, d1 = lambda t, c=c, k=k: t + c * np.sin(k * t) / k, lambda t, c=c, k=k: 1 + c * np.cos(k * t)
        d2 = lambda t, c=c, k=k: -c * k * np.sin(k * t)
        hh = lambda t, e=e: pi(t) + e * t * d1(t)  # noqa: B023
        h1 = lambda t, e=e: (1 + e) * d1(t) + e * t * d2(t)  # noqa: B023
        grid = np.linspace(1, 9, 400001)
        s = np.sign(h1(grid))
        down = grid[:-1][(s[:-1] > 0) & (s[1:] < 0)]
        up = grid[:-1][(s[:-1] < 0) & (s[1:] > 0)]
        m = down[0]
        u = up[up > m][0]
        level = (max(hh(u), hh(1.0)) + hh(m)) / 2
        q, r = solve(lambda t: hh(t) - level, 1.0, m), solve(lambda t: hh(t) - level, u, u + 3 / k)  # noqa: B023
        t1, t2 = 1.0, r + 0.01
        g = lambda t: d1(t) * h1(t) * t**3  # noqa: B023
        left = quad(g, t1, q) + quad(g, r, t2)
        sq = lambda t: d1(t) ** 2 * t**3  # noqa: B023
        oq, om = level - pi(q), level - pi(r)
        right = (1 - e) * (quad(sq, t1, q) + quad(sq, r, t2)) + e / 2 * (t2**4 * d1(t2) ** 2 - t1**4 * d1(t1) ** 2)
        right += n / 2 * (q**2 * oq**2 - r**2 * om**2)
        v2 = hh(t2)
        a = quad(lambda t: (v2 - hh(t)) * n * t ** (n - 1), q, r)  # noqa: B023
        b = (v2 - level) * (r**n - q**n) + r**n * om - q**n * oq
        big = max(big, abs(left / right - 1), abs(a / b - 1))
    print(f"2. gap identities on synthetic prices, N = 2, 5, 19: largest relative error {big:.1e}")
    assert big < 1e-8


def posterior(v, lw, q, y):
    z = -((y[..., None] - q) ** 2) / 2 + lw
    z -= z.max(-1, keepdims=True)
    r = np.exp(z)
    return r / r.sum(-1, keepdims=True)


def flatness():
    rng = np.random.default_rng(4)
    u = np.linspace(-14, 14, 1121)
    g = np.exp(-(u**2) / 2) / np.sqrt(2 * np.pi) * (u[1] - u[0])
    v = np.linspace(-5, 5, 201)
    worst = 0.0
    for _ in range(300):
        q = np.cumsum(rng.exponential(1, len(v)) * (rng.uniform(size=len(v)) < 0.1)) * rng.uniform(0.1, 3)
        q -= q.mean()
        t = rng.uniform(q[0] - 3, q[-1] + 3)

        def dp(y, q=q):
            r = posterior(v, -(v**2) / 2, q, y)
            return (r * v) @ q - (r @ v) * (r @ q)

        a = dp(t + u)
        d1, d2 = a @ g, a @ (g * u)
        worst = max(worst, d1 * np.exp((d2 / d1) ** 2 / 4) / (np.sqrt(2) * (dp(t + np.sqrt(2) * u) @ g)))
    print(f"3. flatness inequality: 300 random monotone orders, largest left/right {worst:.4f}")
    assert worst <= 1 + 1e-9


def two_atoms():
    u = np.linspace(-14, 14, 2801)
    g = np.exp(-(u**2) / 2)
    g /= g.sum()
    big = 0.0
    for n in (1, 2, 10, 19):
        for q in (0.5, 1.0, 2.0, np.sqrt(n), 5.0):
            up = 2 / (1 + np.exp(2 * q * (q + u)))  # 1 - tanh, without cancellation
            sech2 = up * (2 - up)
            foc = up @ g - q / n * (q * sech2 @ g)
            big = max(big, abs(foc - (1 - q * q / n) * (sech2 @ g)) / (sech2 @ g))
    print(f"4. two atoms: 1-F(q) = (1-q^2/N) E sech^2, largest relative error {big:.1e}")
    assert big < 1e-9


def grid_objects():
    """Levenberg-Marquardt with an ABSOLUTE residual test, then the relative residual at each grid value."""
    u = np.linspace(-8, 8, 129)
    g = np.exp(-(u**2) / 2)
    g /= g.sum()
    wide = np.linspace(-24, 24, 961)
    gw = np.exp(-(wide**2) / 2)
    gw /= gw.sum()
    print("5. grid objects (numerical): both sides of v - pbar(Q) = (Q/N) pbar'(Q) at the top values")
    for n, k in ((19, 81), (25, 81)):
        v = np.linspace(-4.5, 4.5, k)
        lw = -(v**2) / 2

        def system(q, v=v, lw=lw, n=n):
            y = q[:, None] + u
            r = posterior(v, lw, q, y)
            p = r @ v
            dp = (r * v) @ q - p * (r @ q)
            d1, d2 = dp @ g, dp @ (g * u)
            wt = g + q[:, None] / n * (g * u)
            a = np.einsum("km,kmj->kj", wt, r * (y[..., None] - q) * (v - p[..., None]))
            return v - p @ g - q * d1 / n, -a - np.diag(d1 * (1 + 1 / n) + q * d2 / n)

        q = np.sqrt(n) * v
        q[-3:] += 10.0 * np.arange(1, 4)
        q[:3] = -q[::-1][:3]
        lam = 1e-3
        f, j = system(q)
        for _ in range(200):
            a, b = j.T @ j, j.T @ f
            for _ in range(10):
                st = np.linalg.solve(a + lam * np.diag(np.diag(a) + 1e-14), -b)
                st *= min(1, 3 / np.abs(st).max())
                f2, j2 = system(q + st)
                if f2 @ f2 < f @ f:
                    q, f, j, lam = q + st, f2, j2, max(lam / 8, 1e-14)
                    break
                lam *= 8
            else:
                break
            if np.abs(f).max() < 1e-12:
                break
        r = posterior(v, lw, q, q[:, None] + wide)
        left = np.einsum("m,kmj,kj->k", gw, r, v[:, None] - v[None])
        # p' = sum_{i<j} r_i r_j (v_i - v_j)(q_i - q_j): only nonnegative terms
        pair = (v[:, None] - v[None]) * (q[:, None] - q[None]) / 2
        right = q / n * np.einsum("m,kmi,ij,kmj->k", gw, r, pair, r, optimize=True)
        print(f"   N={n}, {k} values: absolute residual {np.abs(f).max():.0e}, monotone {bool(np.diff(q).min() > 0)}, last steps/sqrt(N) {np.round(np.diff(q)[-4:] / np.sqrt(n), 2).tolist()}")
        for i in range(k - 1, k - 6, -1):
            print(f"     v={v[i]:.4f}: v-pbar={left[i]:.3e}, (Q/N)pbar'={right[i]:.3e}, ratio {right[i] / left[i]:.4g}")


if __name__ == "__main__":
    exact()
    gap_identities()
    flatness()
    two_atoms()
    grid_objects()
