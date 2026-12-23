"""Checks for the subsection on mixed strategies as N grows (one-period Kyle game).

Part A is exact (rational arithmetic); parts B to E are floating point. None of
this is a proof: every proof in the subsection is by hand. Profiles are test
objects, not equilibria, except where a price rule is fixed and optimality at
that rule is imposed (part C).
"""

import itertools
import math
import random
import sys
from fractions import Fraction as Fr

import numpy as np


def phi(x):
    return np.exp(-np.square(x) / 2) / math.sqrt(2 * math.pi)


# ---------------------------------------------------------------- A. energy
def energy_gap(n, rng, correlated=False):
    """Var f - (sum of the projections of the energy lemma), exact.

    U = +1 or -1 with equal odds (the lemma uses only mean 0 and variance 1).
    """
    pts = 3
    laws = []
    for _ in range(n):
        w = [Fr(rng.randint(1, 9)) for _ in range(pts)]
        laws.append([a / sum(w) for a in w])
    states = {}
    for c in itertools.product(range(pts), repeat=n):
        if correlated and len(set(c)) > 1:
            continue
        w = laws[0][c[0]] if correlated else math.prod((laws[i][c[i]] for i in range(n)), start=Fr(1))
        for u in (-1, 1):
            f = Fr(sum(c)) if correlated else Fr(rng.randint(-20, 20), rng.randint(1, 7))
            states[c, u] = (w / 2, f)
    mean = sum(w * f for w, f in states.values())
    var = sum(w * (f - mean) ** 2 for w, f in states.values())
    beta = sum(w * f * k[1] for k, (w, f) in states.items())
    total = beta**2
    for i in range(n):
        for k in range(pts):
            pk = sum(w for (c, _), (w, _) in states.items() if c[i] == k)
            g = sum(w * f for (c, _), (w, f) in states.items() if c[i] == k) / pk
            b = sum(w * f * u for (c, u), (w, f) in states.items() if c[i] == k) / pk
            total += pk * ((g - mean) ** 2 + (b - beta) ** 2)
    return var - total


def part_a():
    rng = random.Random(7)
    gaps = [energy_gap(n, rng) for n in (1, 2, 2, 3, 3)]
    bad = energy_gap(3, rng, correlated=True)
    ok = all(g >= 0 for g in gaps) and bad < 0
    print(f"A exact energy inequality: least gap {float(min(gaps)):.3g}; dependent orders (control) {float(bad):.3g}")
    a, b, ell = Fr(3, 7), Fr(5, 2), Fr(4, 9)
    best = ell * a / (a + b)
    ok &= a**2 / best + b**2 / (ell - best) == (a + b) ** 2 / ell
    return ok


# ---------------------------------------------- B. random orders given V = v
def part_b():
    ok = True
    v = np.linspace(-7, 7, 561)
    pv = phi(v) * (v[1] - v[0])
    t = np.linspace(-14, 14, 14001)
    dt = t[1] - t[0]
    for n in (1, 4, 25):
        s = np.stack([1.3 * v + np.sin(2 * v), 0.4 * v - np.cos(3 * v), 2 * np.tanh(v)])
        w = np.stack([0.3 + 0.2 * np.sin(v), 0.3 - 0.1 * np.sin(v), 0.4 - 0.1 * np.sin(v)])
        h = sum(w[k][:, None] * phi((t - s[k][:, None]) * math.sqrt(n)) * math.sqrt(n) for k in range(3))
        rho = pv @ h
        pi = (pv * v) @ h / rho
        q = pv[:, None] * h * dt
        d = v[:, None] - pi
        # the identity N E[(V-pi) k(V)] = N E[(V-pi)(k(V)-k(pi))]
        k = np.arctan
        gap = np.sum(q * d * k(pi))
        off = np.sum(q * (v[:, None] - 1.05 * pi) * k(pi))
        ok &= abs(gap) < 1e-10 and abs(off) > 1e-3
        least = np.inf
        for lo, hi in ((-1, 1), (0.2, 0.9), (-3, -1), (1, 1.4)):
            m = (t >= lo) & (t < hi)
            lhs = n * np.sum(q[:, m] * d[:, m] ** 2)
            rhs = 2 * math.pi / math.e * np.sum(rho[m] * dt) ** 3 / (hi - lo) ** 2
            least = min(least, lhs / rhs)
        ok &= least >= 1
        print(f"B N={n}: Bayes identity {gap:.1e} (control {off:.1e}); entropy inequality, least ratio {least:.3f}")
    return ok


# --------------------------------------------- C. size of a descent at a price
def part_c():
    ok, seen = True, 0
    for n in (2, 3, 5):
        eps = 1 / n
        worst, worst_bad = 0.0, 0.0
        for amp, freq in ((0.6, 3.0), (0.9, 2.0), (0.5, 5.0)):
            t = np.linspace(-12, 12, 24001)
            price = 0.7 * t + amp * np.sin(freq * t) / freq * 1.3
            slope = 0.7 + 1.3 * amp * np.cos(freq * t)
            foc = price + eps * t * slope
            good, stationary = [], []
            for i in range(3000, 21001, 20):
                s, v = t[i], foc[i]
                if abs(s) < 0.05:
                    continue
                r = eps * s * (v - price[i])  # = eps^2 r
                if r <= 0:
                    continue
                gain = np.max((t - (1 - eps) * s) * (v - price)) - r
                stationary.append((v, s, r))
                if gain <= 1e-9:
                    good.append((v, s, r))
            for pts, flag in ((good, True), (stationary, False)):
                a = np.array(pts)
                dv = a[:, None, 0] - a[None, :, 0]
                ds = a[None, :, 1] - a[:, None, 1]
                bound = (np.sqrt(a[:, None, 2]) + np.sqrt(a[None, :, 2])) ** 2 / (1 - eps)
                m = (dv > 0) & (ds > 0)
                ratio = np.max((dv * ds / bound)[m], initial=0.0)
                if flag:
                    worst, seen = max(worst, ratio), seen + int(m.sum())
                else:
                    worst_bad = max(worst_bad, ratio)
        ok &= worst <= 1 + 1e-6 and worst_bad > 1
        print(
            f"C N={n}: descent/bound at optimal totals {worst:.4f}, at merely stationary totals (control) {worst_bad:.2f}"
        )
    print(f"C descents compared: {seen}")
    return ok and seen > 0


# ------------------------------------------------------- D. concentration lemma
def part_d():
    rng = np.random.default_rng(5)
    ok, least = True, np.inf
    for _ in range(200):
        n = 9
        a = rng.uniform(-1.5, 1.5, n) / math.sqrt(n)
        z = rng.uniform(0.02, 1.0, n)
        up = rng.uniform(1.0, 1.6, n)
        q = np.where(up > z, (up - 1) / (up - z), 0.0)  # P(zeta = z), so that E zeta = 1
        sg = rng.choice([-1, 1], n)
        beta = rng.uniform(0.3, 1.0)
        cfg = np.array(list(itertools.product((0, 1), repeat=n)))
        zeta = np.where(cfg == 1, z, up)
        x = a * np.where(cfg == 1, sg, 1) / np.sqrt(zeta)
        w = np.prod(np.where(cfg == 1, q, 1 - q), axis=1)
        y = x * zeta
        ey = w @ y
        sig, big_s = ey.sum() / math.sqrt(n), x.sum(1) / math.sqrt(n)
        v_y, v_z = w @ (y - ey) ** 2, w @ (zeta - 1) ** 2
        energy = beta**2 * (1 + v_y.sum() + v_z.sum())
        m = max(1.0, beta * np.sum(a**2), energy)
        ell = np.max(np.abs(x)) / math.sqrt(n)
        b1 = 3 * m / (math.sqrt(n) * beta**1.5) + 16 * m * ell / (9 * beta**2)
        b2 = 4 * m / (beta * n) + 16 * m * ell**2 / (9 * beta**2)
        l1 = w @ np.abs(big_s - sig)
        l2 = w @ big_s**2 - (w @ big_s) ** 2
        least = min(least, b1 / l1, b2 / l2)
    ok &= least >= 1
    print(f"D concentration lemma: least bound/value {least:.2f}")
    return ok


# ---------------------------------------------------------- E. the limit system
def part_e():
    """beta = sqrt(e/phi) and e' = -phi s beta give sqrt(e) = 1/2 int_v^inf s sqrt(phi).

    Only s(v) = v may satisfy both e s'^2 >= phi and int s^2 beta phi <= int beta phi.
    """
    v = np.linspace(-14, 14, 280001)
    dv = v[1] - v[0]
    g = np.sqrt(phi(v))
    ok = True
    trials = {
        "v": (v, np.ones_like(v)),
        "0.9 v": (0.9 * v, 0.9 * np.ones_like(v)),
        "1.1 v": (1.1 * v, 1.1 * np.ones_like(v)),
        "v+.2sin(2v)": (v + 0.2 * np.sin(2 * v), 1 + 0.4 * np.cos(2 * v)),
        "v+.05v^3": (v + 0.05 * v**3, 1 + 0.15 * v**2),
        "2 tanh v": (2 * np.tanh(v), 2 / np.cosh(v) ** 2),
    }
    for name, (s, ds) in trials.items():
        f = s * g
        tail = np.concatenate([np.cumsum((f[:0:-1] + f[-2::-1]) / 2)[::-1] * dv, [0.0]])
        root = tail / 2
        inner = np.abs(v) < 6
        c3 = np.min((root * ds / g)[inner])
        beta = root / g
        c4 = np.sum((beta * phi(v))[inner]) / np.sum((s**2 * beta * phi(v))[inner])
        good = min(c3, c4) > 1 - 1e-4
        ok &= good == (name == "v")
        print(f"E s={name:12s} min sqrt(e/phi) s' = {c3:.4f}, E[beta]/E[s^2 beta] = {c4:.4f}, admissible: {good}")
    return ok


def main():
    ok = all([part_a(), part_b(), part_c(), part_d(), part_e()])
    print("CHECK", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
