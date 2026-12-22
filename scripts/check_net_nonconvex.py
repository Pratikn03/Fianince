"""Numerical checks for Supplement Proposition prop:net_nonconvex (charges on net flow without convexity)."""

import itertools

import numpy as np
from scipy.optimize import linprog

RNG = np.random.default_rng(7)


def swap_bound():
    """Joint search over (x, y) on a lattice against arbitrary charges on x + y."""
    h = 0.05
    g = np.arange(-120, 121)
    x, y = np.meshgrid(g * h, g * h, indexing="ij")
    idx = np.add.outer(g, g) + 240
    worst = np.inf
    for _ in range(300):
        b, c, big = RNG.uniform(0.5, 2, 3)
        f = RNG.uniform(-2, 2)
        t = RNG.uniform(0, 5, 481) * RNG.choice([0, 0.2, 1, 5])
        t[RNG.random(481) < RNG.choice([0, 0.5, 0.95])] = np.inf
        t[240 + int(RNG.integers(-30, 30))] = 0.0
        base = -b * (x - f) ** 2 / 2 - t[idx]
        v0 = base[:, 120].max()
        gain = max((base + s * big * y - c * y**2 / 2).max() - v0 for s in (1, -1))
        slack = gain - (big**2 / (2 * (b + c)) - (b + c) * h**2 / 8)
        worst = min(worst, slack)
    assert worst > -1e-9
    print(f"swap gain bound: 300 random charges, least slack {worst:.4f}")


def ban():
    x = np.linspace(-6, 6, 12001)
    pay = -((x - 3) ** 2) / 2 + 2 * x - x**2 / 2  # y = -x, twin sells at 2
    i = pay.argmax()
    print(f"ban: incumbent buys {x[i]:.3f}, value rise {pay[i] + 4.5:.4f}")
    assert abs(pay[i] + 4.5 - 6.25) < 1e-6 and abs(x[i] - 2.5) < 1e-3


def unequal_gains():
    """Lock on a lattice is a linear feasibility problem in the charge t(n)."""
    b, c, h, m = 1.0, 0.7, 0.25, 12
    nets = np.arange(-m, m + 1)
    for gb, gs in [(1, -1), (1, -2), (-0.5, 0.25), (1, -0.4), (1, 1), (0.6, -0.1)]:
        feas = False
        for x0 in nets:  # incumbent's trade when the twin is out
            rows, rhs = [], []
            v0 = -b * (x0 * h) ** 2 / 2
            for xx, yy in itertools.product(nets, nets):
                n = xx + yy
                if abs(n) > m:
                    continue
                q = gb * max(yy, 0) * h + gs * max(-yy, 0) * h - c * (yy * h) ** 2 / 2
                r = np.zeros(2 * m + 1)
                r[x0 + m] += 1
                r[n + m] -= 1
                rows.append(r)
                rhs.append(v0 + b * (xx * h) ** 2 / 2 - q)
            res = linprog(np.zeros(2 * m + 1), rows, rhs, bounds=[(None, None)] * (2 * m + 1))
            feas |= res.status == 0
        # lattice slack: swaps of size h gain only if coefficient > (b+c)h/2
        print(f"  g_b={gb}, g_s={gs}: lockable={feas}, g_b+g_s={gb + gs:.2f}")
        if gb + gs <= 0:
            assert feas
        if gb + gs > (b + c) * h:
            assert not feas


def audit():
    h = 0.02
    y = np.arange(-300, 301) * h
    for mu, pi in itertools.product((0, 0.5, -1.0), (1.0, 1.9, 2.0, 2.45, 2.6, 3.05)):
        # incumbent with marginal profit mu, swap of size y, b=c=1, gbar=2
        best = max((s * 2 * y - y**2 / 2 - pi * abs(y) + mu * -y - y**2 / 2).max() for s in (1, -1))
        assert (best > 1e-9) == (pi < 2 + abs(mu) - h)
        if pi < 2:
            assert best >= (2 - pi) ** 2 / 4 - h**2
    print("audit: least fine gbar + |m| confirmed; gain >= (gbar - pi)^2/(2(b+c))")


def spacing():
    """LP: is there a charge under which both nets 0 and d are chosen and locked?"""
    big, c, b, h = 1.0, 0.8, 1.3, 0.125
    pts = np.arange(-60, 101)
    first = None
    for d in range(1, 41):
        ok = False
        for f0, f1 in itertools.product(np.arange(-1, 1.01, 0.25), repeat=2):
            a, r = [], []
            for n0, f in ((0, f0), (d, d * h + f1)):
                loss = b * (pts * h - f) ** 2 / 2
                k0 = n0 + 60
                y = (pts - n0) * h
                need = np.maximum(big * abs(y) - c * y**2 / 2, loss[k0] - loss)
                m = np.zeros((pts.size, pts.size))
                m[np.arange(pts.size), np.arange(pts.size)] -= 1
                m[:, k0] += 1
                a.append(m)
                r.append(-need)
            res = linprog(np.zeros(pts.size), np.vstack(a), np.concatenate(r),
                          bounds=[(None, None)] * pts.size)
            if res.status == 0:
                ok = True
                break
        if ok:
            first = d * h
            break
    print(f"spacing: least feasible gap {first}, theory {2 * big / c}")
    assert abs(first - 2 * big / c) < 1e-9


def losses():
    b, c, big = 1.7, 0.6, 0.9
    mesh = 2 * big / c
    f = (np.arange(2_000_000) + 0.5) / 2_000_000 * mesh
    loss = b * np.minimum(f, mesh - f) ** 2 / 2
    print(f"losses: max {loss.max():.5f} vs {b * big**2 / (2 * c**2):.5f}; "
          f"mean {loss.mean():.5f} vs {b * big**2 / (6 * c**2):.5f}")
    assert abs(loss.mean() - b * big**2 / (6 * c**2)) < 1e-5


def saw(n, big, eps):
    return big * np.abs(n - eps * np.round(n / eps))


def grid_cases():
    big, eps, b, c = 2.0, 0.25, 1.0, 1.0
    s = np.abs(RNG.normal(size=400_000))
    mu = s.mean()
    f = RNG.normal(0.3, 1.0, s.size)

    def margin(u, sig, w=1e-5):
        return float((saw(u + w * sig, big, eps) - saw(u, big, eps)).mean() / w)

    # (b) pointwise optimal incumbent facing the grid: brute-force check, then margins
    cand = np.arange(-4000, 4001) * 0.00125
    for ff in RNG.uniform(-3, 3, 200):
        best = cand[(-b * (cand - ff) ** 2 / 2 - saw(cand, big, eps)).argmax()]
        assert abs(best / eps - round(best / eps)) < 1e-9 and abs(best - ff) <= eps / 2 + 0.00126
    u_opt = eps * np.round(f / eps)
    rows = {"(a) smooth density, fixed": f, "(b) optimal under the grid": u_opt}
    for sd in (0.001, 0.02, 0.1):
        rows[f"(c) optimal + noise sd {sd}"] = u_opt + RNG.normal(0, sd, s.size)
    print(f"marginal fee / E|s| for twins s>=0, s<=0, -sgn(u)|s|  (lock needs {big})")
    for name, u in rows.items():
        w = 1e-5
        z = [margin(u, s, w) / mu, margin(u, -s, w) / mu]
        t = -np.sign(u) * s
        z.append(margin(u, t, w) / np.abs(t).mean())
        print(f"  {name:32s} {z[0]:+.3f} {z[1]:+.3f} {z[2]:+.3f}")
    # finite jumps from a grid point
    y = np.arange(-800, 801) * 0.01
    prof = big * y - c * y**2 / 2 - saw(y, big, eps)
    print(f"  one step eps gains {big * eps - c * eps**2 / 2:.4f}; best trade {y[prof.argmax()]:.2f}"
          f" gains {prof.max():.4f} (no-fee optimum {big**2 / (2 * c):.4f})")
    # a scaled random-size signal also escapes
    ws = np.linspace(0, 4, 81)
    smp = s[:20000]
    pr = [big * w * smp.mean() - c * w**2 * (smp**2).mean() / 2 - saw(w * smp, big, eps).mean()
          for w in ws]
    print(f"  random-size signal: best w {ws[int(np.argmax(pr))]:.2f}, profit {max(pr):.4f}")
    # noise: size of the twin's nearest profitable local trade, g = 0.8 gbar
    eta = RNG.normal(size=200_000)
    for sd in (0.001, 0.01):
        y = np.linspace(0, 4 * sd, 401)
        v = [1.6 * a - c * a * a / 2 - (saw(sd * eta + a, big, eps) - saw(sd * eta, big, eps)).mean()
             for a in y]
        k = int(np.argmax(v))
        print(f"  noise sd {sd}: local entry {y[k] / sd:.2f} sd, gain {v[k]:.6f}")
    # coordinated firm: swap keeps the net; slope gbar - b*eps/2 > 0 at worst
    x, yy = np.meshgrid(np.arange(-6, 6.001, 0.025), np.arange(-3, 3.001, 0.025), indexing="ij")
    base = -b * (x - 1.1) ** 2 / 2 - saw(x + yy, big, eps)
    v0 = base[:, 120].max()
    gain = max((base + g * yy - c * yy**2 / 2).max() - v0 for g in (big, -big))
    print(f"  coordinated firm under the grid: gain {gain:.4f} >= {big**2 / (2 * (b + c)):.4f}")
    assert gain >= big**2 / (2 * (b + c)) - 1e-3
    # two incumbents, each optimal given the other: net stays on the grid
    fs = RNG.uniform(-2, 2, (200, 2))
    for f1, f2 in fs:
        x1, x2 = f1, f2
        for _ in range(50):
            x1 = eps * np.round((f1 + x2) / eps) - x2
            x2 = eps * np.round((f2 + x1) / eps) - x1
        n = x1 + x2
        assert abs(n / eps - round(n / eps)) < 1e-6
        for fi, xi in ((f1, x1), (f2, x2)):
            d = cand
            alt = -b * (xi + d - fi) ** 2 / 2 - saw(n + d, big, eps)
            assert alt.max() <= -b * (xi - fi) ** 2 / 2 + 1e-9
    print("  two incumbents, strategy by strategy: equilibrium net on the grid in 200 cases")


def two_dormant():
    """Two opposite dormant strategies alone together in one unit, fee gbar|net|."""
    v = np.arange(-300, 301) * 0.01
    a, d = np.meshgrid(v, v, indexing="ij")
    pay = 2 * a - a**2 / 2 - 2 * d - d**2 / 2 - 2 * np.abs(a + d)
    print(f"two dormant in one unit: joint gain {pay.max():.3f} (gbar^2/c = 4); each alone "
          f"{pay[:, 300].max():.3f}, {pay[300].max():.3f}")


if __name__ == "__main__":
    swap_bound()
    ban()
    unequal_gains()
    audit()
    spacing()
    losses()
    grid_cases()
    two_dormant()
