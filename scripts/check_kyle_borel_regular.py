"""Checks for the subsection "All pure strategies: increasing and analytic on compact sets for large N".

The proofs are by hand; nothing here is part of a proof.
Part A (exact rationals): constants and algebra used in the text.
Part B (floating point): the identities and inequalities behind the proof, on orders that are NOT equilibria,
        and the descent bound on artificial prices. Two negative controls must fail.
Run: python check_kyle_borel_regular.py   (a few seconds, needs numpy)
"""

import math
import random
import sys
from fractions import Fraction as Fr

import numpy as np

RESULTS = []


def report(name, ok, info=""):
    RESULTS.append(bool(ok))
    print(f"{'PASS' if ok else 'FAIL'}  {name}  {info}")


def exact_constants():
    theta = Fr(1, 16**4)
    report("induction 16 theta + 1/2 <= 1", 16 * theta + Fr(1, 2) <= 1)
    report("geometric sums <= 2", all(1 / (1 - theta * 16**p) <= 2 for p in (-1, 1, 3)))
    report("window 16 L <= L*/500 for L <= L*/10^4", Fr(16, 10**4) <= Fr(1, 500))
    report("shells 4 L' <= L*/100 for L' <= L*/500", Fr(4, 500) <= Fr(1, 100))
    # (L*/8 - L')(2y - L' - L*/8) >= L* y / 16 for L' <= L*/500, y >= L*/2 (L* = 1): linear in y, decreasing in L'
    lp = Fr(1, 500)
    f0, slope = (Fr(1, 8) - lp) * (1 - lp - Fr(1, 8)) - Fr(1, 32), 2 * (Fr(1, 8) - lp) - Fr(1, 16)
    report("far tail exponent gain", f0 >= 0 and slope >= 0)
    # Gaussian convolution: exp(-x^2/2) * exp(-x^2/8) = const exp(-x^2/10)
    report("variances 1 + 4 = 5", 1 / (2 * (Fr(1) + Fr(4))) == Fr(1, 10))
    report("|U| >= |q|/5 off the window", all(1 - Fr(b, b + 1) >= Fr(1, 5) for b in (2, 4)))


def exact_algebra(rng):
    def rnd():
        return Fr(rng.randint(-60, 60), rng.randint(1, 30))

    ok_log = ok_sum = ok_cvx = ok_exp = True
    for _ in range(400):
        # log g0(T+c) - log g0(a) = -s v (w) - s^2 w^2/2, w = U - d, v = t0 + s a (s = sqrt eps)
        s, t0, a, c, q, un = (rnd() for _ in range(6))
        d, tt = a - c - q, q + un

        def lg(x, s=s, t0=t0):
            return -s * t0 * x - s * s * x * x / 2

        w = un - d
        ok_log &= lg(tt + c) - lg(a) == -s * (t0 + s * a) * w - s * s * w * w / 2
        # (u - BU - R)^2 expansion and 2 D - (ii) - (iii): (B-1)^2 = B^2 + 1 - 2B
        b, u, r = rnd(), rnd(), rnd()
        full = (u - b * un - r) ** 2
        ok_exp &= full == u * u + b * b * un * un + r * r - 2 * u * b * un - 2 * u * r + 2 * b * un * r
        x, dd, ch1 = rnd(), rnd(), rnd()  # x = chihat, D = B x - d B ch1, n = -d ch1
        lhs = 2 * (b * x - dd * b * ch1) - (2 * (-dd * ch1) + x) - b * b * x
        ok_sum &= lhs == -((b - 1) ** 2) * x - 2 * dd * (b - 1) * ch1
        # convexity step: l + z^2/2 affine through (y2, l2), (y1, l1) evaluated at y
        y2, y1 = sorted((rnd(), rnd()))
        if y1 == y2:
            continue
        y, l1, l2 = y1 + abs(rnd()), rnd(), rnd()
        f1, f2 = l1 + y1 * y1 / 2, l2 + y2 * y2 / 2
        val = f1 + (f1 - f2) * (y - y1) / (y1 - y2) - y * y / 2
        ok_cvx &= val == l1 - (y - y1) * (y - y2) / 2 + (l1 - l2) * (y - y1) / (y1 - y2)
    report("log-weight identity", ok_log)
    report("expansion of the square", ok_exp)
    report("cancellation of the first-order terms", ok_sum)
    report("convexity identity for log r", ok_cvx)


def atomic_identity(rng, step=0.01):
    """Identity (i), inequality (iii): prior with atoms, Gaussian cut-off with closed-form smoothing.

    The posterior mean is analytic in a strip of width about pi / (largest gap of q), so the trapezoidal rule with a
    small step converges geometrically; Gauss-Hermite rules converge slowly here.
    """
    x = np.arange(-12, 12 + step / 2, step)
    w = step * np.exp(-0.5 * x * x) / math.sqrt(2 * math.pi)
    worst, control, energy = 0.0, 1.0, True
    for _ in range(30):
        n = rng.integers(3, 25)
        a = np.sort(rng.uniform(-6, 6, n))
        lam = rng.uniform(0.2, 1.5, n)
        q = a + rng.normal(0, 1.5, n)
        c, s2 = rng.uniform(-1, 1), rng.uniform(4, 16)

        def post(y, q=q, lam=lam, a=a):
            e = -0.5 * (y[..., None] - q) ** 2
            e -= e.max(axis=-1, keepdims=True)
            k = lam * np.exp(e)
            return (k @ a) / k.sum(-1)

        tt = q[:, None] + x
        pt = post(tt)
        p = pt @ w
        b = (pt * x) @ w
        res = pt - p[:, None] - b[:, None] * x
        u, d = a - p, a - c - q
        chi = np.exp(-(tt**2) / (2 * s2))
        v = 1 + s2
        h0 = math.sqrt(s2 / v) * np.exp(-(q**2) / (2 * v))
        h1, h2 = -q / v * h0, (q**2 / v**2 - 1 / v) * h0
        er, eru, er2 = (res * chi) @ w, (res * x * chi) @ w, (res**2 * chi) @ w
        dd = lam @ (((a[:, None] - pt) ** 2 * chi) @ w)
        rhs = lam @ (b * h0 - d * b * h1 + d * u * h0 + b * h2 - u * h1 + eru - d * er)
        worst = max(worst, abs(dd - rhs) / dd)
        control = min(control, abs(dd - (rhs - lam @ eru + lam @ (d * er))) / dd)
        en = lam @ (er2 + b**2 * (h0 + h2) - 2 * b * u * h1 + 2 * (b * eru - u * er))
        energy &= dd >= en - 1e-9 and abs(dd - en - lam @ (u**2 * h0)) < 1e-8 * dd
    report("identity (i), 30 atomic priors", worst < 1e-9, f"step {step}, max rel. error {worst:.1e}")
    report("negative control: (i) without the R terms fails", control > 1e-7, f"min rel. error {control:.1e}")
    report("inequality (iii); the gap is u^2 chihat", energy)


def entropy_steps(rng):
    """log w(y) >= 2 log r - 2 E[log g0(a)|y] + E[U^2|y] - 1, step orders, closed-form cell moments."""
    gap, wrong = 1e9, 1e9
    for _ in range(300):
        n = rng.integers(2, 40)
        cut = np.concatenate(([-9.0], np.sort(rng.uniform(-4, 4, n)), [9.0]))
        q = np.concatenate(([-5.0], 0.5 * (cut[1:-2] + cut[2:-1]), [5.0])) + rng.normal(0, 1, n + 1) * rng.choice(
            [0, 1]
        )
        pdf = np.exp(-(cut**2) / 2) / math.sqrt(2 * math.pi)
        cdf = np.array([0.5 * math.erfc(-z / math.sqrt(2)) for z in cut])
        m0, m1 = np.diff(cdf), -np.diff(pdf)
        m2 = m0 - np.diff(cut * pdf)
        y = rng.uniform(-3, 3)
        lk = np.exp(-0.5 * (y - q) ** 2) / math.sqrt(2 * math.pi)
        r = lk @ m0
        ma, ma2 = lk @ m1 / r, lk @ m2 / r
        elog = -0.5 * math.log(2 * math.pi) - ma2 / 2
        eu2 = lk @ (m0 * (y - q) ** 2) / r
        low = 2 * math.log(r) - 2 * elog + eu2 - 1
        lw = math.log(ma2 - ma**2)
        gap, wrong = min(gap, lw - low), min(wrong, lw - low - 1)
    report("entropy inequality (ii), 300 step orders", gap > -1e-9, f"min gap {gap:.1e}")
    report("negative control: constant +1 larger fails", wrong < 0, f"min gap {wrong:.2f}")


def descents():
    """Descent bound: all totals optimal (in the sense of the deviation inequality) for artificial increasing prices."""
    pairs, bad, best = 0, 0, 0.0
    for n in (2, 3, 5, 10):
        eps = 1.0 / n
        for amp in (0.3, 0.6, 0.9, 0.99):
            for om in (2.0, 5.0, 12.0):
                for ph in (0.0, 1.5, 3.0):
                    t = np.linspace(-6, 9, 4001)
                    pr = t + amp * np.sin(om * t + ph) / om
                    s = np.linspace(0.05, 3.0, 500)
                    ps, bs = s + amp * np.sin(om * s + ph) / om, 1 + amp * np.cos(om * s + ph)
                    v = ps + eps * s * bs
                    gain = (t[None, :] - (1 - eps) * s[:, None]) * (v[:, None] - pr[None, :])
                    good = gain.max(1) <= eps**2 * s**2 * bs + 1e-9
                    s, v, bs = s[good], v[good], bs[good]
                    i, j = np.where((v[:, None] < v[None, :]) & (s[:, None] > s[None, :]))
                    pairs += len(i)
                    if len(i):
                        ratio = (s[i] - s[j]) * (v[j] - v[i]) / (eps**2 * s[j] ** 2 * bs[j])
                        best = max(best, ratio.max())
                        bad += int((ratio > 1 + 1e-6).sum())
    report(
        "descent bound on artificial prices",
        pairs > 100 and bad == 0,
        f"{pairs} descending pairs, max ratio {best:.3f}",
    )


def main():
    exact_constants()
    exact_algebra(random.Random(5))
    rng = np.random.default_rng(11)
    atomic_identity(rng)
    entropy_steps(rng)
    descents()
    print("ALL PASS" if all(RESULTS) else "FAILED")
    return 0 if all(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
