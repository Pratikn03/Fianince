"""Checks for the subsection "A fixed fee, many traders, and the fee that maximizes revenue" (Technical Appendix).

Part 1 (rigorous): the decimal constants of Lemma lem:kfd_num, in mpmath outward-rounded interval arithmetic,
with negative controls.  Part 2 (floating point, a check and not a proof): the bounds on computed solutions of
the limit problem and of the first-order condition at finite N, and the case analysis behind the explicit upper
bound for orders that need not be monotone.  About ten seconds.  Needs numpy and mpmath.
"""

import sys
from fractions import Fraction as Fr
from math import erf, sqrt

import numpy as np
from mpmath import iv

iv.prec = 100
FAILED = []


def check(name, ok, info=""):
    print(("ok    " if ok else "FAIL  ") + name, info, flush=True)
    if not ok:
        FAILED.append(name)


def q(x):
    """Exact rational (string, int or Fraction) as an interval."""
    f = Fr(x)
    return iv.mpf(f.numerator) / f.denominator


PHI0 = 1 / iv.sqrt(2 * iv.pi)
C_PLUS = 2 * PHI0
C_MINUS = iv.sqrt(iv.pi / (2 * iv.exp(1)))


def phi(x):
    return PHI0 * iv.exp(-x * x / 2)


def half(x):
    """Phi(x) - 1/2 for a thin interval x >= 0: alternating series, remainder <= first omitted term."""
    t, k, s = x, 0, iv.mpf(0)
    while True:
        term = t / (2 * k + 1)
        if k > 40 and term.b < 1e-25:
            r = term.b
            return PHI0 * (s + iv.mpf([-r, r]))
        s = s + term if k % 2 == 0 else s - term
        k += 1
        t = t * x * x / (2 * k)


def sf(x):
    return iv.mpf(1) / 2 - half(x)


def root_ps(x):
    """sqrt(phi (1-Phi)) at x."""
    return iv.sqrt(phi(x) * sf(x))


def tail_integral(z, end=6, n=1280):
    """Enclosure of int_z^infinity sqrt(phi(1-Phi)), z rational >= 0.

    Trapezoid rule; |f''| <= 1 on [0, infinity) (proof of Lemma lem:kfd_num); beyond `end` 0 <= f <= 1.12 phi and
    int phi = sf(end).
    """
    z = Fr(z)
    h = (Fr(end) - z) / n
    s = (root_ps(q(z)) + root_ps(q(end))) / 2
    for i in range(1, n):
        s += root_ps(q(z + i * h))
    err = (q(Fr(end) - z) * q(h) ** 2 / 12).b
    return s * q(h) + iv.mpf([-err, err]) + iv.mpf([0, (q("1.12") * sf(q(end))).b])


def upper_sq(z):
    """U(z)^2 = 2 z (phi(z) - z (1 - Phi(z)))."""
    x = q(z)
    return 2 * x * (phi(x) - x * sf(x))


def lower(z):
    return 2 * iv.sqrt(q(z)) * tail_integral(z)


def show(x, d=6):
    return f"[{float(x.a):.{d}f}, {float(x.b):.{d}f}]"


def level_set(name, lev, z1, z2, digits="0.0001"):
    """U is unimodal with its maximum in (0.61, 0.62): {U >= lev} is inside (z1, z2) if U(z1), U(z2) < lev."""
    e = Fr(digits)
    a, b = Fr(z1), Fr(z2)
    outer = upper_sq(a).b < (lev.a) ** 2 and upper_sq(b).b < (lev.a) ** 2
    inner = upper_sq(a + e).a > (lev.b) ** 2 and upper_sq(b - e).a > (lev.b) ** 2
    ka, kb = 2 * half(q(a)), 2 * half(q(b))
    check(name, outer and inner, f"{{U>=level}} in ({z1}, {z2}); kappa from {show(ka, 5)} to {show(kb, 5)}")
    return ka, kb


# ---- the step function of the sharpened lower bound at z = 1/2, alpha = 1/2 ----
EDGES = [
    "0.5",
    "0.51",
    "0.52",
    "0.53",
    "0.55",
    "0.57",
    "0.6",
    "0.64",
    "0.69",
    "0.75",
    "0.83",
    "0.93",
    "1.05",
    "1.2",
    "1.4",
    "1.6",
]
STEPS = [
    "3.04",
    "2.63",
    "2.3",
    "1.92",
    "1.55",
    "1.23",
    "0.93",
    "0.69",
    "0.52",
    "0.38",
    "0.29",
    "0.21",
    "0.16",
    "*",
    "0.11",
]


def sharpened(steps, verbose=True, sub=24):
    """Lower bound for the revenue at the fee 1/2; None if a condition on the multiplier fails."""
    e = [Fr(x) for x in EDGES]
    z, b, n = e[0], e[-1], len(steps)
    j0 = steps.index("*")
    d = [e[i + 1] - e[i] for i in range(n)]
    mom = [d[i] * ((e[i] + e[i + 1]) / 2 - z) for i in range(n)]
    zi, bi = q(z), q(b)
    need = phi(zi) - phi(bi) - zi * (half(bi) - half(zi))
    m = [None if s == "*" else q(s) for s in steps]
    known = sum((m[i] * q(mom[i]) for i in range(n) if i != j0), iv.mpf(0))
    m[j0] = (need - known) / q(mom[j0])
    mass = sum((m[i] * q(d[i]) for i in range(n)), iv.mpf(0))
    if not (mass.b <= half(bi).a and min(x.a for x in m) > 0):
        return None
    # one change of sign of m - phi, at a cell edge
    ph = [phi(q(x)) for x in e]
    signs = [1 if m[i].a >= ph[i].b else (-1 if m[i].b <= ph[i + 1].a else 0) for i in range(n)]
    if 0 in signs or signs != sorted(signs, reverse=True):
        return None
    if verbose:
        print("      free step", show(m[j0]), " mass slack >=", float((half(bi) - mass).a))

    def psi_b(x):  # int_x^b (s-x) phi(s) ds
        return ph_(x) - phi(bi) - x * (half(bi) - half(x))

    ph_ = phi
    total = iv.mpf(0)
    for i in range(n):
        h = d[i] / sub
        gs = []
        for k in range(sub + 1):
            x = q(e[i] + k * h)
            big_h = m[i] * (q(e[i + 1]) - x) ** 2 / 2
            for j in range(i + 1, n):
                big_h += m[j] * q(d[j]) * (q((e[j] + e[j + 1]) / 2) - x)
            gs.append(zi * sf(x) / 2 - (psi_b(x) - big_h) / 2)
        # |g''| <= z sup(v phi)/2 + (phi(0) + m)/2, sup(v phi) = phi(1) < 0.25
        corr = (q(h) ** 2 / 8 * (zi / 8 + (PHI0 + m[i]) / 2)).b
        for k in range(sub):
            g = min(gs[k].a, gs[k + 1].a) - corr
            if g <= 0:
                return None
            total += q(h) * iv.sqrt(m[i] / 2 * iv.mpf(g))
    total += iv.sqrt(zi) / 2 * tail_integral(b)
    return 4 * total


def part1():
    print("Part 1: rigorous constants")
    s1, s2 = sf(q("1")), half(q("1"))
    check("Phi(1) series", s1.a > 0.158655253 and s1.b < 0.158655254 and 2 * s2.a > 0.6826)
    # unimodality of U: the maximum is where phi = 2 z (1-Phi)
    d = [phi(q(x)) - 2 * q(x) * sf(q(x)) for x in ("0.612", "0.613")]
    check("argmax U in (0.612, 0.613)", d[0].a > 0 and d[1].b < 0)
    # U^2(z) = z * E(|V|-z)^+ , increasing times decreasing, on the bracket (x0, x1) of the argmax
    x0, x1 = q("0.6120"), q("0.6121")
    d = [phi(x) - 2 * x * sf(x) for x in (x0, x1)]
    mu = iv.sqrt(x1 * 2 * (phi(x0) - x0 * sf(x0)))
    check(
        "argmax U in (0.6120, 0.6121), max U < 0.450",
        d[0].a > 0 and d[1].b < 0 and mu.b < q("0.450").a,
        f"max U <= {float(mu.b):.6f}",
    )
    # max L: log L is concave, tangents at 0.39 and 0.40
    la, lb = tail_integral("0.39"), tail_integral("0.40")
    s_a = 1 / (2 * q("0.39")) - root_ps(q("0.39")) / la
    s_b = 1 / (2 * q("0.40")) - root_ps(q("0.40")) / lb
    big_a, big_b = 2 * iv.sqrt(q("0.39")) * la, 2 * iv.sqrt(q("0.40")) * lb
    top = min((big_a * iv.exp(s_a * q("0.01"))).b, (big_b * iv.exp(-s_b * q("0.01"))).b)
    check("argmax L in (0.39, 0.40)", s_a.a > 0 and s_b.b < 0)
    lev = iv.mpf([max(big_a.a, big_b.a), top])
    check("0.3538 < max L < 0.3540", lev.a > 0.3538 and lev.b < 0.3540, show(lev))
    level_set("closed-form design interval", lev, "0.2055", "1.2579", "0.0004")
    sh = sharpened(STEPS)
    check("sharpened bound at z=1/2 exceeds 0.412", sh is not None and sh.a > 0.412, show(sh) if sh else "")
    level_set("sharpened design interval", q("0.412"), "0.3343", "0.9792")
    bad = STEPS.copy()
    bad[0] = "4.04"
    check("negative control: a step function with too much mass is rejected", sharpened(bad, False) is None)
    bad = STEPS.copy()
    bad[12] = "0.26"
    check("negative control: wrong sign pattern is rejected", sharpened(bad, False) is None)
    check("negative control: 0.42 is not certified", not sh.a > 0.42)

    print("  every joint law of signals (m = lower bound for the revenue at the comparison fee)")
    b4 = iv.sqrt(iv.sqrt(iv.mpf(3)))

    def w0(n, zc):
        beta = b4 / iv.sqrt(iv.mpf(n)) if n else iv.mpf(0)
        x = q(zc)
        s = (beta + iv.sqrt(beta * beta + 4 * C_PLUS * x)) / 2
        m = x * (C_MINUS / s - C_PLUS)
        if m.a <= 0:
            return None
        w = (1 - iv.sqrt(1 - 4 * m * m)) / 2
        return m, w

    for n, zc, target in (
        (None, "0.2844", "0.0544"),
        (100, "0.28", "0.0292"),
        (1000, "0.284", "0.0451"),
        (10000, "0.284", "0.0513"),
        (100000, "0.284", "0.0534"),
    ):
        m, w = w0(n, zc)
        check(f"w_0 at N={n or 'infinity'}, comparison fee {zc}", w.a > q(target).b, f"m={show(m)} w_0={show(w)}")
    m, w = w0(70, "0.284")
    none = (iv.sqrt(iv.mpf(3)) / 70).b
    check("w_0(N) > sqrt3/N at N=70, hence for all N >= 70", w.a > none, f"{show(w)} against {float(none):.6f}")

    print("  explicit N, pure strategies (comparison fee 2/5)")
    zc = q("0.4")
    mbar = (1 + iv.sqrt(1 + 4 * iv.sqrt(iv.mpf(3)) * zc)) / (2 * zc)
    c1 = mbar * iv.sqrt(mbar) * iv.sqrt(zc / 2) / 2
    c2 = (q("0.5") + iv.sqrt(iv.mpf(2)) * mbar) / 2
    check("constants 1.58 and 2.86", c1.b < 1.58 and c2.b < 2.86, f"{show(mbar)} {show(c1)} {show(c2)}")
    check("3^(1/4) < 1.3161", b4.b < q("1.3161").a)
    l4 = lower("0.4")
    for n, z1, z2, kap in (
        (10**3, "0.095", "1.657", "0.0756"),
        (10**4, "0.163", "1.383", "0.1294"),
        (10**5, "0.191", "1.298", "0.1514"),
        (10**6, "0.200", "1.271", "0.1585"),
    ):
        r = iv.sqrt(iv.mpf(n))
        lev = l4 - q("1.58") / r - q("2.86") / n - q("1.3161") / r
        ok = upper_sq(z1).b < lev.a**2 and upper_sq(z2).b < lev.a**2
        check(f"pure, N={n}: fee in ({z1}, {z2}), w > {kap}", ok and 2 * half(q(z1)).a > q(kap).b, show(lev))


# ---------------------------------------------------------------- floating point
def pdf(x):
    return np.exp(-x * x / 2) / np.sqrt(2 * np.pi)


def newton(z, eps=0.0, n=120, dy=0.04):
    """Odd solution of pbar(Q) + eps Q pbar'(Q) = v - z on v > z, Q = 0 on [0, z]."""
    vmax = max(5.5, z + 4.5)
    x, wt = np.polynomial.legendre.leggauss(n)
    v = z + (vmax - z) * (x + 1) / 2
    m = wt * (vmax - z) / 2 * pdf(v)
    k0 = erf(z / sqrt(2))
    qq = 0.8828 * (v - z) / np.sqrt(z)
    for _ in range(200):
        y = np.arange(-np.abs(qq).max() - 9, np.abs(qq).max() + 9 + dy, dy)
        a_, b_ = pdf(y[None] - qq[:, None]), pdf(y[None] + qq[:, None])
        rho = k0 * pdf(y) + m @ (a_ + b_)
        p = (m * v) @ (a_ - b_) / rho
        t = y[None] - qq[:, None]
        pb, d1, d2 = a_ @ p * dy, (a_ * t) @ p * dy, (a_ * (t * t - 1)) @ p * dy
        res = pb + eps * qq * d1 - v + z
        g = ((v[:, None] - p) * t * a_ + (v[:, None] + p) * (y + qq[:, None]) * b_) / rho
        jac = ((a_ + eps * qq[:, None] * a_ * t) @ g.T) * dy * m
        jac[np.diag_indices(n)] += (1 + eps) * d1 + eps * qq * d2
        if np.abs(res * np.sqrt(pdf(v))).max() < 1e-11:
            break
        s = np.linalg.solve(jac, -res)
        qq = qq + min(1.0, 0.7 / np.abs(s).max()) * s
    d3 = (a_ * (t**3 - 3 * t)) @ p * dy
    return {
        "v": v,
        "m": m,
        "Q": qq,
        "a": d1,
        "w": 1 - np.sum(p * p * rho) * dy,
        "R": 2 * z * m @ qq,
        "k0": k0,
        "gross": 2 * m @ d1 + k0 * np.sum(pdf(y) * y * p) * dy,
        "x2": 2 * m @ qq**2,
        "conv": d3 / d1 - (d2 / d1) ** 2,
        "res": np.abs(res * np.sqrt(pdf(v))).max(),
    }


def part2():
    print("Part 2: floating-point checks (not a proof)")
    for z in ("0.1", "0.3", "0.5", "0.57", "1.0"):
        s = newton(float(z))
        lo, up = float(lower(z).a), float(iv.sqrt(upper_sq(z)).b)
        ok = s["res"] < 1e-10 and lo < s["R"] < up and abs(s["gross"] - s["R"]) < 1e-5 and abs(s["w"] - s["k0"]) < 1e-5
        check(f"limit problem z={z}", ok, f"L={lo:.4f} R={s['R']:.4f} U={up:.4f} w={s['w']:.4f}")
        core = s["v"] < 4
        check("   (log pbar')'' >= -1", s["conv"][core].min() >= -1 - 1e-6, f"min {s['conv'][core].min():.4f}")
    z = 0.4
    lo, up = float(lower("0.4").a), float(iv.sqrt(upper_sq("0.4")).b)
    mb = (1 + sqrt(1 + 4 * sqrt(3) * z)) / (2 * z)
    for n in (2, 10, 100, 1000):
        s = newton(z, 1 / n)
        r = sqrt(n)
        ok = lo - 1.58 / r - 2.86 / n <= s["R"] <= up + 1.3161 / r and s["w"] > s["k0"] and sqrt(s["x2"]) < mb
        net = s["gross"] - s["R"]
        ok = ok and net <= mb**1.5 * sqrt(z / 2) / r
        check(
            f"first-order solution z=0.4 N={n}",
            ok,
            f"R={s['R']:.4f} w={s['w']:.4f} net={net:.4f} E X^2={s['x2']:.3f} < {mb * mb:.2f}",
        )
    # E[ubar (V-ubar)] <= U^2 for any no-trade interval inside [C0-z, C0+z], the step for general orders
    g = np.linspace(-9, 9, 18001)
    dg = pdf(g) * (g[1] - g[0])
    rng = np.random.default_rng(1)
    slack = 9.0
    for _ in range(1000):
        z, c = rng.uniform(0.02, 3), rng.uniform(0, 3.5)
        v1, v2 = np.sort(rng.uniform(c - z, c + z, 2))
        ub = np.where(g < v1, -z, np.where(g > v2, z, g - c))
        slack = min(slack, z * dg @ np.maximum(np.abs(g) - z, 0) - dg @ (ub * (g - ub)))
    check("general orders: E ubar(V-ubar) <= U^2", slack > -1e-4, f"least slack {slack:.5f}")
    bad = z * dg @ np.maximum(np.abs(g) - z, 0) - dg @ (np.clip(g / 2, -z, z) * (g - np.clip(g / 2, -z, z)))
    check("negative control: ubar = V/2 near 0 breaks this inequality", bad < 0, f"{bad:.4f}")
    # negative control: a nondecreasing order that does not solve the limit problem (half the orders)
    s = newton(0.5)
    fake = 0.5 * s["R"]
    check(
        "negative control: halved orders violate the lower bound 0.412",
        fake < 0.412 < s["R"],
        f"{fake:.4f} {s['R']:.4f}",
    )


if __name__ == "__main__":
    part1()
    part2()
    print("ALL CHECKS PASSED" if not FAILED else f"FAILED: {FAILED}")
    sys.exit(bool(FAILED))
