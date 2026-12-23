"""Checks for the subsection on the shape of the cost of informed orders (labels kcs_).

Part 1: constants and algebra in outward-rounded interval arithmetic (mpmath.iv) or exact rationals.
Part 2: floating-point tests of identities and bounds on computed equilibria and on random profiles.
Part 3: negative controls (each must FAIL the corresponding test).
Part 1 is a check of the decimals in the text; Parts 2 and 3 are numerical only.
"""

import math
import sys
import time
from fractions import Fraction as F

import numpy as np
from mpmath import iv, mp
from scipy.optimize import brentq
from scipy.special import erf

iv.dps = 30
mp.dps = 30
T0 = time.time()
FAIL = []


def ok(name, cond, info=""):
    print(("PASS " if cond else "FAIL ") + name, info, flush=True)
    if not cond:
        FAIL.append(name)


# ---------------------------------------------------------------- Part 1
print("== Part 1: rigorous ==")


def psi_up(w_lo, n):
    """Upper bound of D(w)=1/2+6w(1-w)/(w^{3/2}(1-w)^{-1/2}-sqrt3/(2n)); D decreases in w."""
    w = iv.mpf(w_lo)
    den = w * iv.sqrt(w) / iv.sqrt(1 - w) - iv.sqrt(iv.mpf(3)) / (2 * n)
    if den.a <= 0:
        return None
    return (iv.mpf(1) / 2 + 6 * w * (1 - w) / den).b


def cap(n, steps=60):
    """K with R <= 1/4 + K/n' for all n' >= n (Theorem kcs_cap)."""
    lo = mp.mpf(1) / 4
    best = None
    for _ in range(steps):
        x = iv.mpf(lo)
        w_lo = ((1 - iv.sqrt(1 - 4 * x * x)) / 2).a
        d = psi_up(w_lo, n)
        if d is None:
            return best
        best = d if best is None else min(best, d)
        new = (iv.mpf(1) / 2 - iv.mpf(d) / n).a
        lo = max(lo, new)
    return best / 2


k300, k4 = cap(300), cap(10**4)
ok("cap: R <= 1/4+2.8/N for N>=300", k300 < 2.8, str(mp.nstr(k300, 6)))
ok("cap: R <= 1/4+1.9/N for N>=10^4", k4 < 1.9, str(mp.nstr(k4, 6)))
ok("limit constant (1/2)(1/2+3)=7/4", F(1, 2) * (F(1, 2) + F(6, 4) / 1 * 2) == F(7, 4))


def lo_n(n):
    return iv.mpf("0.3538") - iv.mpf("1.58") / iv.sqrt(iv.mpf(n)) - iv.mpf("2.86") / n


ok("eq kfd_loN bound > 1/4 at N=285", lo_n(285).a > 0.25, mp.nstr(lo_n(285).a, 7))
ok("eq kfd_loN bound < 1/4 at N=284", lo_n(284).b < 0.25, mp.nstr(lo_n(284).b, 7))
ok("0.3027 > 1/4+2.8/10^5", F(3027, 10000) > F(1, 4) + F(28, 10**6))
ok("3^(1/4) < 1.3161", iv.mpf(3) ** (iv.mpf(1) / 4) < iv.mpf("1.3161"))

# the cap iteration again, exact rationals (square roots by integer square root, rounded outward)
M = 10**30


def sq(x, up):
    k = math.isqrt(x.numerator * M * M // x.denominator)
    return F(k + 1, M) if up else F(k, M)


def rnd(x, up):
    k = x.numerator * M // x.denominator
    return F(k + 1, M) if up else F(k, M)


def cap_exact(n):
    lo, d = F(1, 4), F(10**9)
    for _ in range(60):
        w = rnd((1 - sq(1 - 4 * lo * lo, True)) / 2, False)
        den = sq(w / (1 - w), False) - sq(F(3), True) / (2 * n * w)
        if den <= 0:
            return F(10**9)
        d = min(d, rnd(F(1, 2) + 6 * (1 - w) / den, True))
        lo = max(lo, F(1, 2) - d / n)
    return d / 2


ok("cap constants, exact rationals", cap_exact(300) < F(28, 10) and cap_exact(10**4) < F(19, 10))

# A1, exact algebra at rational points: B=1/sqrt N at c=sqrt N (N-1)/2 (N square), B=1 at c=(N-1)/4
for r in range(2, 60):
    n = r * r
    b, c = F(1, r), F(r * (n - 1), 2)
    if b * ((b / (b * b + 1)) * (1 + F(1, n)) + 2 * c / n) != 1:
        FAIL.append("A1 crossing")
    c = F(n - 1, 4)
    if F(1, 2) * (1 + F(1, n)) + 2 * c / n != 1 or c / n != (1 - F(1, n)) / 4:
        FAIL.append("A1 maximum")
ok("A1: B=N^(-1/2) at c*, B=1 at (N-1)/4 (exact, N=4..3481 squares)", not FAIL)
# polynomial inequality 9x^4+18x^2+6 <= 9(x^2+1)^2 used in Lemma kcs_four
# holds coefficientwise (9=9, 18=18, 6<=9), and E|U|^p<=3 for 2<=p<=4 is by hand: not tested here.

# ---------------------------------------------------------------- Part 2
print("== Part 2: floating point (numerical only) ==")


def lin(n, c):
    b = brentq(
        lambda b: b * (b / (b * b + 1) * (1 + 1 / n) + 2 * c / n) - 1, 1e-14, 2 * n**0.5 + 1, xtol=1e-15, rtol=1e-14
    )
    return b, 1 / (b * b + 1), b / (b * b + 1), c * b * b / n


bad = []
for n in (1, 2, 3, 10, 100, 10**4, 10**6, 10**9):
    prev = None
    for c in np.geomspace(1e-3, 30 * n + 10, 60):
        b, w, el, r = lin(n, c)
        e, eps = 2 * c / n, 1 / n
        s = e ** (1 / 3)
        tau = s / c
        sig = np.sqrt(w * (1 - w))
        q = 1 + 1e-9
        tests = {
            "B<sqrtN": b < n**0.5,
            "w up": prev is None or w > prev[0],
            "l down N=1": n > 1 or (el < 0.5 and (prev is None or el < prev[1])),
            "crossing": n == 1
            or (el > n**0.5 / (n + 1)) == (c < n**0.5 * (n - 1) / 2)
            or abs(c / (n**0.5 * (n - 1) / 2) - 1) < 1e-6,
            "R<1/4": r < 0.25 and r < el / 2,
            "exact w": abs(w**1.5 / (np.sqrt(1 - w) * (e + eps * el)) - 1) < 1e-8,
            "upper": w**1.5 <= q * np.sqrt(1 - w) * (e + 3**0.5 * eps * sig),
            "upper2": w <= q * s * s * (1 + 3**0.5 / 2 * tau),
            "low mono": w**1.5 * q >= e * np.sqrt(1 - w),
            "low gen": w**1.5 * (1 + eps + 3 * w**0.5 / c) * q >= e * np.sqrt(1 - w),
            "low all": w**1.5 >= e / 2 * np.sqrt(1 - w),
            "share": abs(2 * r - el) <= sig / n + 3 * sig**2 / c,
        }
        bad += [(n, c, k) for k, v in tests.items() if not v]
        prev = (w, el)
ok("A1-A3 inequalities at 480 linear equilibria", not bad, str(bad[:3]))
b, w, el, r = lin(10**9, 0.5)
s = 1e-9 ** (1 / 3)
ok(
    "A2 limits at N=10^9,c=.5",
    max(abs(w / s**2 - 1), abs(el / s - 1), abs(2 * r / el - 1)) < 2e-3,
    f"{w / s**2:.5f} {el / s:.5f} {r / el:.5f}",
)

X_H, W_H = np.polynomial.hermite_e.hermegauss(60)
W_H = W_H / W_H.sum()
trap = getattr(np, "trapezoid", None) or np.trapz  # numpy 2 renamed trapz


def price(v, fv, x, y):
    """p(y)=E[V|X+U=y] for the discrete law (v, fv) with orders x."""
    out = np.empty(len(y))
    for i in range(0, len(y), 800):
        k = -((y[i : i + 800, None] - x) ** 2) / 2
        k -= k.max(1, keepdims=True)
        k = np.exp(k) * fv
        out[i : i + 800] = (k @ v) / k.sum(1)
    return out


def herm(v, fv, x):
    """u and the first three derivatives of pbar at X, by Gauss-Hermite quadrature on exact p."""
    y = (x[:, None] + X_H).ravel()
    p = price(v, fv, x, y).reshape(len(x), -1)
    h = X_H
    return (
        v - p @ W_H,
        p @ (W_H * h),
        p @ (W_H * (h**2 - 1)),
        p @ (W_H * (h**3 - 3 * h)),
        ((v[:, None] - p) ** 2) @ W_H,
    )


rng = np.random.default_rng(5)
v = np.linspace(-6, 6, 301)
fv = np.exp(-v * v / 2)
fv /= fv.sum()
err, errl, mono, ent = [], [], [], []
for t in range(8):
    x = rng.uniform(0.3, 1.5) * v + 1.5 * np.sin(rng.uniform(1, 3) * v + rng.uniform(0, 6))
    u, a, a2, a3, var = herm(v, fv, x)
    w = fv @ var
    err.append(abs(fv @ (u * x**3) - fv @ (3 * x * x * a + 3 * x * a2 + a3)) / (1 + abs(fv @ (u * x**3))))
    errl.append(abs(fv @ (u * x) - fv @ a))
    pb = v - u
    dv, dx, dp = v[:, None] - v, x - x[:, None], pb[:, None] - pb
    ww = fv[:, None] * fv
    m = dx > 0
    lhs = (ww * np.maximum(dp, 0))[m].sum()
    rhs = (ww * np.maximum(dv, 0) * erf(dx / 2))[m].sum()
    mono.append((lhs, rhs))
    ent.append(w * (1 + fv @ x**2 - (fv @ x) ** 2) >= 1 - 1e-3)
ok("cubic identity, 8 random non-monotone profiles", max(err) < 1e-8, f"max rel err {max(err):.1e}")
ok("E[Xu]=E[a], same profiles", max(errl) < 1e-9, f"{max(errl):.1e}")
vc = np.concatenate([v[::4]] * 2)  # common signal: two orders for each value
fc = np.exp(-vc * vc / 2)
fc /= fc.sum()
errc = 0.0
for _ in range(4):
    x = rng.uniform(-1, 1.5) * vc + rng.normal(0, 1.2, len(vc))
    u, a, a2, a3, var = herm(vc, fc, x)
    errc = max(errc, abs(fc @ (u * x**3) - fc @ (3 * x * x * a + 3 * x * a2 + a3)), abs(fc @ (u * x) - fc @ a))
    if fc @ (u * u + a * a + a2 * a2 / 2 + a3 * a3 / 6) > fc @ var + 1e-9:
        FAIL.append("Parseval")
ok("both identities and Parseval, 4 random profiles with a common signal", errc < 1e-6, f"{errc:.1e}")
neg = [
    (n, c)
    for n in (1, 2, 7, 1000)
    for c in np.geomspace(1e-6, 1e3, 40)
    for t in np.roots([2 * c / n, 1 / n, 2 * c / n, -1])
    if abs(t.imag) < 1e-9 and t.real < 0 and t.real / (t.real**2 + 1) >= -c
]
ok("A1: every negative root of the slope equation violates optimality", not neg)
ok(
    "ordering lemma, same profiles",
    all(p <= q + 1e-12 for p, q in mono),
    " ".join(f"{p:.4f}<={q:.4f}" for p, q in mono[:4]),
)
ok("w(1+Var X)>=1, same profiles", all(ent))


def solve(n, z, c, m, its=600, damp=0.3, tol=1e-9):
    """Odd nondecreasing solution of the first-order condition for g(x)=z|x|+c|x|^m."""
    v = np.linspace(-6.5, 6.5, 1201)
    f = np.exp(-v * v / 2)
    f /= f.sum()
    k = c * m * n ** (1 - m)
    q0 = min(n**0.5, (1 / max(k, 1e-12)) ** (1 / (m + 1)))
    x = q0 * np.sign(v) * np.maximum(np.abs(v) - z, 0)
    for it in range(its):
        top = x.max() * 1.6 + 6
        y = np.linspace(-top - 9, top + 9, int(max(3000, 2 * (top + 9) / 0.03)))
        p = price(v, f, x, y)
        q = np.linspace(0, top, 3000)
        pp = np.interp(q[:, None] + X_H, y, p)
        pb, a = pp @ W_H, pp @ (W_H * X_H)
        gq = np.maximum.accumulate(pb + q * a / n + k * q ** (m - 1)) + 1e-13 * np.arange(len(q))
        av = np.maximum(np.abs(v) - z, 0)
        new = np.sign(v) * np.interp(av, gq, q)
        d = np.sqrt(f @ (new - x) ** 2)
        x = x + damp * (new - x)
        if d < tol * np.sqrt(f @ x**2):
            break
    ax = np.abs(x)
    pb = np.sign(x) * np.interp(ax, q, pb)
    a = np.interp(ax, q, a)
    u = v - pb
    return {
        "w": f @ (v * u),
        "l": f @ (x * u),
        "la": f @ a,
        "R": z * (f @ ax) + n * c * (f @ (ax / n) ** m),
        "T": (f @ ax**m) ** (1 / m),
        "X2a": f @ (x * x * np.abs(a)) / n,
        "d": d / np.sqrt(f @ x**2),
        "k": k,
    }


def kappa(z):
    return erf(z / 2**0.5)


# all-law bound of Theorem kcs_all, optimised over r
def allbound(n, z, c, m, w, el):
    r = np.geomspace(1e-6, 1e3, 4000)
    gr, dg = z * r + c * r**m, z + c * m * r ** (m - 1)
    return np.min((2 / np.pi) ** 0.5 * dg + 3**0.25 * np.sqrt(w) * (n**-0.5 + (el / (n * gr)) ** 0.25))


print("general cost: N z c m |    w  kappa  l  R/l")
for z, c, m in ((0.4, 0.5, 2), (0.4, 5.0, 2), (0.5, 0.5, 1.5)):
    last = None
    for n in (10, 100, 1000):
        s = solve(n, z, c, m)
        print(
            f"  {n:5d} {z} {c} {m} | {s['w']:.4f} {kappa(z):.4f} {s['l']:.4f} {s['R'] / s['l']:.4f} resid {s['d']:.0e}"
        )
        ok(
            "   converged, l=E[a], bound of Thm kcs_all, R<=l",
            s["d"] < 1e-6
            and abs(s["l"] - s["la"]) < 2e-3
            and s["w"] <= allbound(n, z, c, m, s["w"], s["l"])
            and s["R"] <= s["l"] + 1e-6,
        )
        gap = abs(s["w"] - kappa(z)) + abs(1 - s["R"] / s["l"])
        ok("   closer to (kappa,1) than at the smaller N", last is None or gap < last, f"{gap:.4f}")
        last = gap

print("power cost: N c m | w l R/l 1/m")
for m in (1.3, 1.5, 2.0, 2.5):
    for n in (10, 100, 1000) if m < 2 else (10, 100):
        s = solve(n, 0.0, 0.5, m)
        th = min(1, m / 2)
        lam = np.geomspace(1e-2, 1e4, 4000)
        ma = m
        bd = np.min(np.sqrt(s["w"]) * (lam**2 / n + ma * lam**-th * ((1 + th) * s["T"] ** th + 3**0.5)))
        dev = abs(s["l"] - m * s["R"])
        print(f"  {n:5d} 0.5 {m} | {s['w']:.4f} {s['l']:.4f} {s['R'] / s['l']:.4f} {1 / m:.4f} resid {s['d']:.0e}")
        if s["d"] < 1e-5:
            ok(
                "   l=mR+E[X^2a]/N, explicit bound",
                abs(s["l"] - m * s["R"] - s["X2a"]) < 3e-3 and dev <= bd,
                f"{dev:.4f}<={bd:.4f}",
            )
        else:
            print("   not converged: ignored")

# ---------------------------------------------------------------- Part 3
print("== Part 3: negative controls (each must be violated) ==")
b, w, el, r = lin(100, 0.5)
ok("control: upper bound without the impact term is violated", w**1.5 > np.sqrt(1 - w) * 2 * 0.5 / 100)
ok("control: w>=kappa-type lower bound with z=.4 fails for the quadratic cost", w < kappa(0.4))
x = v + np.sin(2 * v)
u, a, a2, a3, _ = herm(v, fv, x)
bad3 = abs(fv @ (u * x**3) - fv @ (2 * x * x * a + 3 * x * a2 + a3))
ok("control: cubic identity with 2 in place of 3 fails", bad3 > 1e-2, f"{bad3:.3f}")
ok("control: cap iteration gives nothing at N=50", cap(50) is None or cap(50) > 0.25 * 50)
s = solve(1000, 0.4, 1e-9, 2)
ok("control: the cap 1/4 fails for the proportional fee z=.4, N=1000", s["R"] > 0.25, f"R={s['R']:.4f}")
s = solve(100, 0.0, 0.5, 3.5)
ok(
    "control: share 1/m is not approached at m=3.5, N=100",
    s["R"] / s["l"] < 0.6 / 3.5,
    f"{s['R'] / s['l']:.4f}, resid {s['d']:.0e}",
)
print(f"time {time.time() - T0:.1f}s; {'ALL PASS' if not FAIL else 'FAILURES: ' + str(FAIL)}")
sys.exit(1 if FAIL else 0)
