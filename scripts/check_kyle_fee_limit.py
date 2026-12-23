"""Check of the subsection on a small fee and many traders. Not part of any proof.

Exact (rational arithmetic): the algebra behind the descent bound and the derivative identities of the order-variable equation 2p' = v p^2 - t p - zeta.
Floating point: (1) the limit system, by shooting in the order t (classification p < 1 or p' > 0);
(2) comparison in zeta, the bounds M <= g/zeta and 1 <= g <= g(0); (3) the Bayes identities, the
energy bound and the entropy inequality for random orders that are no equilibrium; (4) solutions of
the first-order condition at finite N and Richardson extrapolation in 1/N; (5) negative controls.
Run time: about one minute. Exit status 0 iff every check passes.
"""

import itertools
import random
import sys
from fractions import Fraction as Fr

import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import erfcx

FAILED = []


def check(name, ok, info=""):
    print("PASS" if ok else "FAIL", name, info)
    if not ok:
        FAILED.append(name)


def phi(x):
    return np.exp(-x * x / 2) / np.sqrt(2 * np.pi)


def mills(v):
    return np.sqrt(np.pi / 2) * erfcx(v / np.sqrt(2))


def exact_part():
    rng = random.Random(7)

    def q():
        return Fr(rng.randint(1, 60), rng.randint(1, 30))

    ok = ok2 = ok3 = True
    for _ in range(3000):
        a, b, ell = q(), q(), q()  # r1 = a^2, r2 = b^2
        x = ell * a / (a + b)
        low = (a + b) ** 2 / ell
        y = ell * Fr(rng.randint(1, 99), 100)
        ok &= a * a / x + b * b / (ell - x) == low and a * a / y + b * b / (ell - y) >= low
        # q = 2p' = v p^2 - t p - zeta, v' = p: chain rule against the form used in the text
        v, p, t, z = q(), q(), q(), q()
        qq = v * p * p - t * p - z
        dp = qq / 2
        ok2 &= p**3 + 2 * v * p * dp - p - t * dp == p * (p * p - 1) + (v * p - t / 2) * qq
        # equation for w = v2 - v1
        v1, p1, v2, p2, z2 = q(), q(), q(), q(), q()
        lhs = (v2 * p2**2 - t * p2 - z2) - (v1 * p1**2 - t * p1 - z)
        ok3 &= lhs == (v2 * (p1 + p2) - t) * (p2 - p1) + p1**2 * (v2 - v1) - (z2 - z)
    check("exact: minimum (sqrt r1 + sqrt r2)^2 / l", ok)
    check("exact: derivative of q", ok2)
    check("exact: equation for w", ok3)
    # descents: random rational price on a grid, traders optimal among grid deviations
    seen = 0
    ok = True
    for n, z in itertools.product((2, 3, 5), (Fr(0), Fr(1, 7), Fr(1, 2))):
        for _ in range(12):
            tot = range(-40, 41)
            price = {k: Fr(rng.randint(-50, 50) + k, 10) for k in range(-40 * n, 40 * n + 1)}
            hits = []
            for vn in range(-60, 61, 3):
                v = Fr(vn, 10)
                for x in tot:
                    rest = (n - 1) * x
                    best = max(y * (v - price[y + rest]) - z * abs(y) for y in tot if abs(y + rest) <= 40 * n)
                    if x * (v - price[n * x]) - z * abs(x) == best:
                        hits.append((v, x, best))
            for (v1, x1, r1), (v2, x2, r2) in itertools.product(hits, hits):
                if v1 > v2 and x1 < x2:
                    for t in range((n - 1) * x1 + 1, (n - 1) * x2):
                        a, b = t - (n - 1) * x1, (n - 1) * x2 - t
                        if a <= 40 and b <= 40:
                            seen += 1
                            ok &= v1 - v2 <= 2 * z + r1 / a + r2 / b
    check("exact: descent bound before minimisation", ok and seen > 100, f"{seen} triples")


def shoot(zeta):
    """Bisection on gamma = p(0) in the order variable; returns t, v, p on a grid."""

    def rhs(t, y):
        return [y[1], (y[0] * y[1] ** 2 - t * y[1] - zeta) / 2]

    def low(t, y):
        return y[1] - 1

    def up(t, y):
        return y[0] * y[1] ** 2 - t * y[1] - zeta

    low.terminal = up.terminal = True
    low.direction, up.direction = -1, 1

    def run(g, dense=False):
        return solve_ivp(
            rhs, (0, 14), [0, g], events=[low, up], rtol=1e-12, atol=1e-14, dense_output=dense, method="DOP853"
        )

    a, b = 1.0, 3.0 + 2 * zeta
    if not (len(run(1 + 1e-6).t_events[0]) and len(run(b).t_events[1])):
        raise RuntimeError("bracket")
    while b - a > 4e-16 * b:
        m = (a + b) / 2
        if m in (a, b):
            break
        if len(run(m).t_events[1]):
            b = m
        else:
            a = m
    r = run(b, True)
    t = np.linspace(0, r.t[-1], 40001)
    v, p = r.sol(t)
    f = phi(v) * p
    out = {"t": t, "v": v, "p": p, "g0": p[0] ** 2, "end": v[-1]}
    out |= {k: 2 * np.trapezoid(f * h, t) for k, h in (("W", p * p), ("B", p), ("I", t), ("net", t * t * p))}
    return out


def bayes_part():
    """Random orders with a common signal (no optimality): exact relations by quadrature."""
    rng = np.random.default_rng(3)
    v = np.linspace(-7, 7, 561)
    wv = phi(v) * (v[1] - v[0])
    u, wu = np.polynomial.hermite_e.hermegauss(60)
    wu = wu / wu.sum()
    worst = [0.0] * 4
    slack = np.inf
    for d in (1.0, 0.2, 0.05):
        for _ in range(3):
            c = rng.normal(size=6)
            two = [
                v + 0.5 * c[0] * np.sin(3 * c[1] * v) + 0.3 * c[2],
                np.sign(v - 0.3 * c[3]) * np.abs(v) ** 0.5 + 0.4 * c[4],
            ]
            th = 1 / (1 + np.exp(c[5] * v))  # P(signal = 0 | V): depends on V
            s, w, vv = np.concatenate(two), np.concatenate([wv * th, wv * (1 - th)]), np.concatenate([v, v])
            sd = d**0.5

            def post(t, s=s, w=w, vv=vv, d=d):
                k = np.exp(-((t[..., None] - s) ** 2) / (2 * d)) * w
                r0 = k.sum(-1)
                m = (k * vv).sum(-1) / r0
                return m, r0 / np.sqrt(2 * np.pi * d), ((k * vv * vv).sum(-1) / r0 - m * m) / d

            t = s[:, None] + sd * u
            pi = np.empty_like(t)
            for i in range(0, len(s), 100):
                pi[i : i + 100] = post(t[i : i + 100])[0]
            gr = np.exp(-((t - 0.4) ** 2))
            big, gh = pi @ wu, gr @ wu
            aa, bb = (vv - big) / d, (pi * u) @ wu / sd
            cov = ((pi - big[:, None]) * gr) @ wu
            err = (vv[:, None] - pi) ** 2 @ wu
            ww = (w * err).sum() / d
            worst[0] = max(worst[0], abs((w * aa * gh).sum() - (w * cov).sum() / d))
            lhs = (w * (((vv[:, None] - pi) ** 2 * gr) @ wu)).sum() / d
            worst[1] = max(worst[1], abs(lhs - (w * vv * aa * gh).sum() + (w * vv * cov).sum() / d))
            worst[2] = max(worst[2], abs(ww - (w * vv * aa).sum()), abs((w * s * aa).sum() - (w * bb).sum()))
            worst[3] = max(worst[3], (w * bb * bb).sum() / ww)
            # entropy inequality with a smooth weight psi (t-quadrature on the left)
            grid = np.linspace(-9, 9, 6001)
            dens, var = np.empty_like(grid), np.empty_like(grid)
            for i in range(0, 6001, 500):
                _, dens[i : i + 500], var[i : i + 500] = post(grid[i : i + 500])
            psi = np.exp(-((grid - 0.4) ** 2))
            left = np.trapezoid(psi * dens * np.log(var), grid)
            right = 2 * np.trapezoid(psi * dens * np.log(dens), grid) - 2 * (w * gh * np.log(phi(vv))).sum()
            right += (w * ((gr * (u * u - 1)) @ wu)).sum()
            slack = min(slack, left - right)
    check("Bayes identities (random orders)", max(worst[:3]) < 1e-7, " ".join(f"{x:.1e}" for x in worst[:3]))
    check("E[B^2] <= W (random orders)", worst[3] <= 1, f"largest ratio {worst[3]:.4f}")
    check("entropy inequality (random orders)", slack > -1e-7, f"smallest slack {slack:.4f}")


def finite(nn, zeta, m=121, vm=7.0):
    """First-order condition in the scaled order S on V-panels, z < v < vm (Newton, numerical Jacobian)."""
    d, z = 1 / nn, zeta / nn
    x, w = np.polynomial.legendre.leggauss(m)
    v = z + (vm - z) * (x + 1) / 2
    w = w * (vm - z) / 2 * phi(v)
    atom = 2 * phi(0) * (z - z**3 / 6)
    u, wu = np.polynomial.hermite_e.hermegauss(40)
    wu = wu / wu.sum()
    # signal-to-noise: use order units q = S sqrt(N)

    def model(q):
        y = (q[:, None] + u)[..., None]
        c = -(y * y) / 2
        e1, e2 = np.exp(c + y * q - q * q / 2) * w, np.exp(c - y * q - q * q / 2) * w
        den = (e1 + e2).sum(-1) + atom * np.exp(c[..., 0])
        p = ((e1 - e2) @ v) / den
        return p, p @ wu, p @ (wu * u)

    def res(q):
        _, a, b = model(q)
        return v - a - z - q * b * d

    q = v * nn**0.5 * 0.8
    for _ in range(60):
        r = res(q)
        if np.abs(r).max() < 1e-11:
            break
        h = 1e-6
        jac = np.array([(res(q + h * e) - r) / h for e in np.eye(m)]).T
        dq = np.linalg.solve(jac, -r)
        q = q + min(1.0, 2 / np.abs(dq).max()) * dq
    _, a, _ = model(q)
    gross = 2 * (w * q * (v - a)).sum() * nn**0.5
    mse = 2 * (w * v * (v - a)).sum() + 2 * phi(0) * z**3 / 3  # E[V u]
    return np.array([nn * mse, gross, 2 * (w * q).sum() / nn**0.5]), np.abs(res(q)).max()


def main():
    exact_part()
    zs = [0.25, 0.5, 1.0, 2.0, 4.0, 16.0, 100.0]
    sol = {z: shoot(z) for z in zs}
    for z, s in sol.items():
        print(
            f"  zeta={z:6.2f} W={s['W']:.6f} B={s['B']:.6f} I={s['I']:.6f} g(0)={s['g0']:.6f} reached v={s['end']:.2f}"
        )
        check(f"  B - zeta I = int s^2 sqrt g, zeta={z}", abs(s["B"] - z * s["I"] - s["net"]) < 2e-5 * s["B"])
        k = s["v"] < 4.5
        check("  1 < g <= g(0), g >= zeta M", (s["p"][k] ** 2 > np.maximum(1, z * mills(s["v"][k]) * (1 - 1e-9))).all())
    for z1, z2 in itertools.pairwise(zs):
        a, b = sol[z1], sol[z2]
        x = np.linspace(0, 4.5, 400)[1:]
        ok = (np.interp(x, b["v"], b["p"]) > np.interp(x, a["v"], a["p"])).all()
        ok &= (np.interp(x, b["v"], b["t"]) < np.interp(x, a["v"], a["t"])).all()
        check(f"g increases and s decreases, {z1} -> {z2}", ok)
    y = np.linspace(0, 12, 200001)
    binf = 2 * np.trapezoid(phi(y) * np.sqrt(mills(y)), y)
    s = sol[100.0]
    check(
        "zeta=100 near the limit at infinity",
        abs(s["W"] / 100 / np.sqrt(2 / np.pi) - 1) < 0.02 and abs(s["B"] / 10 / binf - 1) < 0.02,
    )
    bayes_part()
    for z in (0.5, 2.0):
        r = []
        for nn in (60, 120):
            val, err = finite(nn, z)
            check(f"first-order condition solved, N={nn}, zeta={z}", err < 1e-9, f"{err:.1e}")
            r.append(val)
        lim = np.array([sol[z][k] for k in "WBI"])
        ext = 2 * r[1] - r[0]
        check(f"Richardson limit = (W, B, I), zeta={z}", np.abs(ext - lim).max() < 2e-3, f"{ext} {lim}")
        bad = np.array([sol[z * 2][k] for k in "WBI"])
        check("  negative control: twice the fee is rejected", np.abs(ext - bad).min() > 0.02)
    print("ALL PASS" if not FAILED else f"FAILED {FAILED}")
    return 1 if FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
