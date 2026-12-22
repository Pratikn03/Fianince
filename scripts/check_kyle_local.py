"""Numerical checks for Technical Appendix Section sec:kyle_local (Kyle--Nash game with a fee kink).

Floating-point quadrature: these checks illustrate the statements and can catch errors
in the formulas.  They are not a proof and are not interval-certified.
"""

import itertools
import sys
import time

import numpy as np

SQ2PI = np.sqrt(2 * np.pi)
FAILED = []


def phi(x):
    return np.exp(-0.5 * x * x) / SQ2PI


def report(name, ok, detail):
    print(f"[{'ok' if ok else 'FAIL'}] {name}: {detail}")
    if not ok:
        FAILED.append(name)


def gauss_legendre(edges, m):
    x, w = np.polynomial.legendre.leggauss(m)
    nodes, weights = [], []
    for lo, hi in itertools.pairwise(edges):
        nodes.append(0.5 * (hi - lo) * x + 0.5 * (hi + lo))
        weights.append(0.5 * (hi - lo) * w)
    return np.concatenate(nodes), np.concatenate(weights)


U, WU = gauss_legendre(np.linspace(-9, 9, 19), 12)
WU = WU * phi(U)


class Game:
    """Price functionals of an odd strategy given on a positive quadrature grid."""

    def __init__(self, n, z, rmax=9.0, pieces=18, m=10):
        self.n, self.z = n, z
        edges = np.linspace(z, rmax, pieces + 1)
        if z > 0:
            edges = np.concatenate([[0.0], edges])
        self.v, self.w = gauss_legendre(edges, m)
        self.vs = np.concatenate([-self.v[::-1], self.v])
        self.ws = np.concatenate([self.w[::-1], self.w])

    def odd(self, f):
        return np.concatenate([-f[::-1], f])

    def price(self, qpos, y):
        """p, p' at the points y."""
        q = self.odd(qpos)
        shape = y.shape
        yy = y.reshape(-1, 1)
        e = -0.5 * self.vs**2 - 0.5 * (yy - q) ** 2
        g = np.exp(e - e.max(axis=1, keepdims=True)) * self.ws
        g /= g.sum(axis=1, keepdims=True)
        p = g @ self.vs
        dp = g @ (self.vs * q) - p * (g @ q)
        return p.reshape(shape), dp.reshape(shape)

    def pbar(self, qpos, x):
        p, dp = self.price(qpos, x[:, None] + U)
        return p @ WU, dp @ WU

    def foc(self, qpos):
        """F_Q(Q(v)) - (v - z)_+ on the positive grid."""
        pb, dpb = self.pbar(qpos, qpos)
        return pb + qpos * dpb / self.n - np.maximum(self.v - self.z, 0)

    def lin(self):
        """Matrix of L on odd functions (positive grid), by quadrature in the noise."""
        n, s = self.n, self.v
        lam, sig = np.sqrt(n) / (n + 1), 1 / np.sqrt(n + 1)
        out = np.zeros((len(s), len(self.vs)))
        for u, wu in zip(U, WU, strict=True):
            y = np.sqrt(n) * s + u
            d = self.vs - lam * y[:, None]
            dens = phi(d / sig) / sig * self.ws
            fac = np.sqrt(n) * d * (y[:, None] - np.sqrt(n) * self.vs)
            out += wu * (1 + s * u / np.sqrt(n))[:, None] * fac * dens
        k = len(s)
        return out[:, k:] - out[:, :k][:, ::-1]


def check_spectrum():
    """L He_k = (d_k - 1) He_k + b_k He_{k-2} on odd k."""
    worst = 0.0
    for n in (1, 2, 3, 5):
        g = Game(n, 0.0, rmax=12.0, pieces=24)
        mat, r = g.lin(), n / (n + 1)
        he = {1: g.v, 3: g.v**3 - 3 * g.v, 5: g.v**5 - 10 * g.v**3 + 15 * g.v}
        inner = g.v < 4
        for k in (1, 3, 5):
            rhs = (k * k - n * n) / (n * (n + 1)) * r**k * he[k]
            if k >= 3:
                rhs = rhs + k * (k - 1) * (k - n) / (n * (n + 1)) * r**k * he[k - 2]
            worst = max(worst, np.abs(mat @ he[k] - rhs)[inner].max())
    report("Hermite form of L", worst < 1e-8, f"max error {worst:.1e}")


def check_remainder():
    """N(h) = G_Q(Q) - L h is o(||h||): the ratio falls linearly with the size of h."""
    alpha = 0.05
    for n in (2, 3):
        g = Game(n, 0.0, rmax=13.0, pieces=26)
        mat, wt = g.lin(), np.exp(-alpha * g.v**2)
        core = g.v < 6
        worst = []
        for eps in (0.1, 0.01, 0.001):
            top, rng = 0.0, np.random.default_rng(0)
            for _ in range(6):
                a, om = rng.normal(size=4), rng.uniform(0.3, 6, size=4)
                h = sum(c * np.sin(o * g.v) for c, o in zip(a, om, strict=True))
                h = eps * h * (1 + g.v) / np.abs(h).max()
                rem = g.foc(np.sqrt(n) * (g.v + h)) - h - mat @ h
                top = max(top, (np.abs(rem) * wt)[core].max() / (np.abs(h) * wt).max())
            worst.append(top)
        ok = worst[1] < worst[0] / 5 and worst[2] < worst[1] / 5
        text = ", ".join(f"{x:.2e}" for x in worst)
        report(f"remainder/||h|| for |h|<=eps(1+|v|), N={n}", ok, f"eps=.1,.01,.001: {text}")


def check_tail_effect():
    """Changing Q arbitrarily beyond R moves p by exp(-c R^2) for |y| <= r^{-1/3} sqrt(N) R."""
    for n in (2, 3):
        r, sizes = n / (n + 1), []
        for rr in (3.0, 5.0, 7.0):
            g = Game(n, 0.0, rmax=15.0, pieces=30)
            y = np.linspace(0, r ** (-1 / 3) * np.sqrt(n) * rr, 60)
            base = np.sqrt(n) * g.v
            top = 0.0
            for tail in (np.sqrt(n) * rr, 3 * np.sqrt(n) * rr, 1e3):
                q = np.where(g.v <= rr, base, tail)
                top = max(top, np.abs(g.price(q, y)[0] - np.sqrt(n) / (n + 1) * y).max())
            sizes.append(top / ((1 + rr) * np.exp(-(1 - r ** (1 / 3)) * rr**2 / 2)))
        report(f"tail effect, N={n}", max(sizes) < 5, f"ratio to bound: {np.round(sizes, 3)}")


def solve(n, z, **kw):
    g = Game(n, z, **kw)
    a = np.eye(len(g.v)) + g.lin()
    inv = np.linalg.inv(a)
    q = np.sqrt(n) * np.maximum(g.v - z, 0)
    for _ in range(60):
        res = g.foc(q)
        q = q - np.sqrt(n) * (inv @ res)
        q[g.v <= z] = 0.0
        if np.abs(g.foc(q)[g.v > z]).max() < 1e-11:
            break
    return g, q, inv, np.abs(g.foc(q)[g.v > z]).max()


def check_expansion():
    """h_z = z h* + O(z^2) off the band and E[p_z'] = lambda_0 + z s_N + O(z^2)."""
    for n in (2, 3):
        rows = []
        for z in (0.02, 0.01, 0.005):
            g, q, _, res = solve(n, z, rmax=7.0, pieces=14)
            h = q / np.sqrt(n) - g.v
            hstar = np.linalg.solve(np.eye(len(g.v)) + g.lin(), -np.ones(len(g.v)))
            sel = (g.v > z) & (g.v < 4)
            err = np.abs(h - z * hstar)[sel].max() / z**2
            _, dpb = g.pbar(q, q)
            mean = 2 * np.sum(g.w * phi(g.v) * dpb)
            mass = 2 * np.sum(g.w * phi(g.v))
            rows.append((z, res, err, (mean / mass - np.sqrt(n) / (n + 1)) / z))
        z1, z2 = rows[-2], rows[-1]
        slope = 2 * z2[3] - z1[3]
        ok = max(x[1] for x in rows) < 1e-9 and max(x[2] for x in rows) < 20 and slope > 0
        if n == 3:
            ok = ok and abs(slope - np.sqrt(3 / (8 * np.pi))) < 2e-3
        errs = ", ".join(f"{x[2]:.3f}" for x in rows)
        report(f"expansion, N={n}", ok, f"|h-zh*|/z^2 = {errs}; extrapolated slope {slope:.5f}")


def random_step(rng, g):
    k = rng.integers(3, 25)
    cuts = np.sort(rng.uniform(0, 4, size=k))
    jumps = rng.exponential(size=k) * 10 ** rng.uniform(-2, 1)
    return (jumps[:, None] * (g.v >= cuts[:, None])).sum(axis=0)


def check_energy():
    """E[clip(Q)(V - p(Y))] <= E[p'(Y)] <= 1 for monotone Q, no equilibrium condition."""
    rng = np.random.default_rng(1)
    g = Game(2, 0.0, pieces=30)
    worst, top = -np.inf, 0.0
    dens = 2 * g.w * phi(g.v)
    for _ in range(40):
        q = random_step(rng, g)
        pb, dpb = g.pbar(q, q)
        slope = np.sum(dens * dpb)
        top = max(top, slope)
        for c in (0.5, 2.0, 10.0, np.inf):
            worst = max(worst, np.sum(dens * np.minimum(q, c) * (g.v - pb)) - slope)
    ok = worst < 1e-8 and top < 1
    report("energy bound", ok, f"max excess {worst:.1e}, max E[p'] {top:.3f}")


def check_cells():
    """p' >= mu(V>=t)psi and p' >= -psi', and the window bound for psi, on random staircases."""
    rng = np.random.default_rng(2)
    g = Game(2, 0.0, pieces=30)
    worst_a = worst_b = np.inf
    top = 0.0
    big_t = 5.0
    u = np.linspace(-big_t - 1, big_t + 1, 1201)
    for _ in range(40):
        q = random_step(rng, g)
        full = g.odd(q)
        j = int(rng.integers(2, 6))
        if q.max() <= j:
            continue
        v1, v0 = g.v[np.argmax(q >= j)], g.v[np.argmax(q >= j - 1)]
        y = j + rng.uniform() + u
        e = -0.5 * g.vs**2 - 0.5 * (y[:, None] - full) ** 2
        mu = np.exp(e - e.max(axis=1, keepdims=True)) * g.ws
        mu /= mu.sum(axis=1, keepdims=True)
        psi = mu @ np.maximum(v0 - g.vs, 0)
        up = mu @ (g.vs >= v1)
        dp = mu @ (g.vs * full) - (mu @ g.vs) * (mu @ full)
        dpsi = mu @ (np.maximum(v0 - g.vs, 0) * full) - psi * (mu @ full)
        worst_a = min(worst_a, (dp - up * psi).min())
        worst_b = min(worst_b, (dp + dpsi).min())
        theta = up[np.searchsorted(u, -1.0)]
        i_t = np.trapezoid(dp * phi(u), u)
        lhs = np.trapezoid(np.where(np.abs(u) <= big_t, psi, 0) * phi(u), u)
        top = max(top, lhs * theta / i_t)
    ok = min(worst_a, worst_b) > -1e-9 and top < 10
    detail = f"min slacks {worst_a:.1e}, {worst_b:.1e}; max theta*E[psi]/I_T {top:.3f}"
    report("cell inequalities", ok, detail)


def check_wedge():
    """R - E[V | Y=y, V<=R] ~ 1/(sqrt(N) y) for Q = sqrt(N) v below R; Phi deficit at the kink."""
    for n in (2, 3):
        rr = 5.0
        v, w = gauss_legendre(np.concatenate([np.linspace(-rr, rr - 1, 30), rr - np.geomspace(1, 1e-7, 40)]), 12)
        v, w = np.append(v, rr), np.append(w, 0.0)
        ratios = []
        for y in (20 * rr, 100 * rr, 1000 * rr):
            e = -0.5 * v**2 - 0.5 * (y - np.sqrt(n) * v) ** 2
            m = np.exp(e - e.max()) * w
            ratios.append(np.sum(m * (rr - v)) / m.sum() * np.sqrt(n) * y)
        ok = abs(ratios[-1] - 1) < 0.01 and max(ratios) < 1.2
        q2 = (n + 1) / np.sqrt(n) * rr
        q = np.linspace(q2, 50 * q2, 2000)
        ell_int = q2 * rr / 2 + rr * (q - q2)
        gain = q * rr - q * rr / n - (n - 1) / n * ell_int - np.sqrt(n) * rr**2 / 2
        ok = ok and np.abs(gain + rr**2 / (2 * n * np.sqrt(n))).max() < 1e-8
        report(f"wedge and deficit, N={n}", ok, f"sqrt(N) y (R-m(y)) = {np.round(ratios, 4)}")


def check_no_blowup():
    """Monotone Q with pbar(Q(v)) <= v: the energy on [1, 2] is at least of order M = Q(1)."""
    shapes = {
        "v": lambda v: v,
        "v^2": lambda v: v**2,
        "sinh": lambda v: np.sinh(2 * v) / np.sinh(2),
        "v+sin": lambda v: v + 0.15 * np.sin(6 * v) * v,
    }
    pts = np.arange(0.0125, 2, 0.025)
    rows, skipped = [], 0
    for m in (5.0, 10.0, 20.0, 40.0):
        low, used = np.inf, 0
        for f in shapes.values():
            for step in (0.0, 0.05, 0.5, 2.0):
                g = Game(2, 0.0, rmax=3.0, pieces=120, m=6)
                q, at = m * f(g.v), m * f(pts)
                if step:
                    q, at = step * np.floor(q / step), step * np.floor(at / step)
                pb, dpb = g.pbar(q, at)
                if (pb - pts).max() > 1e-3:
                    skipped += 1
                    continue
                used += 1
                cost = (phi(pts) * at**2 * dpb)[pts >= 1]
                low = min(low, cost.mean() / m)
        rows.append((m, used, round(float(low), 3)))
    ok = min(x[2] for x in rows) > 0.05 and min(x[1] for x in rows) >= 3
    detail = f"(M, cases, min energy/M) = {rows}; {skipped} cases violate pbar(Q)<=v"
    report("no cheap blow-up among feasible shapes", ok, detail)


def main():
    start = time.time()
    check_spectrum()
    check_remainder()
    check_tail_effect()
    check_expansion()
    check_energy()
    check_cells()
    check_wedge()
    check_no_blowup()
    print(f"{len(FAILED)} failed; {time.time() - start:.1f} s")
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
