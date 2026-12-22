"""Numerical checks for Main Proposition prop:reacting_atom and Supplement Section app:reacting_atom.
Exact convolutions, no Monte Carlo except random test cases. B2: thm:gab_jump. B1: thm:gab_react, thm:gab_rate and
what follows from them. A1: a counterexample to global locking. A2: a capped fee."""
import sys

import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.signal import fftconvolve
from scipy.stats import norm

rng = np.random.default_rng(7)
G = 1.0  # ceiling
BAD = []


def ok(name, cond, info=""):
    print(("ok   " if cond else "FAIL ") + name, info)
    if not cond:
        BAD.append(name)


# ---------- B2: jump formula on random discrete joint laws and random piecewise linear convex fees
err = 0.0
for _ in range(300):
    kinks = np.arange(-3, 4)
    jump = rng.exponential(size=7) * (rng.random(7) < 0.6)
    lin = rng.normal()

    def fee(x, jump=jump, lin=lin, kinks=kinks):
        return lin * x + 0.5 * (jump * np.abs(np.subtract.outer(x, kinks))).sum(-1)

    u = rng.integers(-3, 4, 12) + 0.5 * (rng.random(12) < 0.3)
    s = np.round(rng.normal(size=12), 3) * (rng.random(12) < 0.8)
    pr = rng.dirichlet(np.ones(12))
    w = 1e-3
    cp = pr @ (fee(u + w * s) - fee(u)) / w
    cm = pr @ (fee(u) - fee(u - w * s)) / w
    j = np.array([jump[kinks == v].sum() for v in u])
    err = max(err, abs(cp - cm - pr @ (j * np.abs(s))))
ok("B2 width = E[J(u0)|s|]", err < 1e-9, f"max error {err:.1e}")


# ---------- B1(i): atom = P(choke rate <= tau), non-quadratic profit V'(x) = m - sinh(x) - x
def respond(m, tau):
    r = minimize_scalar(lambda x: -(m * x - np.cosh(x) - x * x / 2 - tau * abs(x)), bounds=(-9, 9), method="bounded",
                        options={"xatol": 1e-10})
    return r.x


ms = rng.normal(scale=2, size=400)
ok("B1(i) zero iff choke rate <= tau", all((abs(respond(m, 1.3)) < 1e-6) == (abs(m) <= 1.3) for m in ms))


# ---------- exact law of a sum of M trinomial steps (1/4, 1/2, 1/4): variance 1/2, span 1
def law(M, step=(0.25, 0.5, 0.25)):
    out, base = np.array([1.0]), np.array(step)
    while M:
        if M & 1:
            out = np.clip(fftconvolve(out, base), 0, None)
        base = np.clip(fftconvolve(base, base), 0, None)
        M >>= 1
    return out / out.sum()


def lock_rate(absval, prob, b):
    """least tau with tau * P(b|f| <= tau) >= G; absval sorted"""
    cdf = np.cumsum(prob)
    edge = b * absval
    cand = np.maximum(edge, G / np.maximum(cdf, 1e-300))
    nxt = np.append(edge[1:], np.inf)
    return cand[cand < nxt].min()


V, STEP = 0.5, 1.0
print("\n  M      tau_M^2/leading term   p(tau_M)   tau_exog^2/leading   A_M/lead   pooled tau  (bound)")
for M in (100, 1000, 10000, 100000, 409600):
    pmf = law(M)
    x = np.arange(-M, M + 1)
    a, pa = x[M:], np.append(pmf[M], 2 * pmf[M + 1:])
    b = 1.0
    t = lock_rate(a, pa, b)
    lead = G * b * np.sqrt(np.pi * V * M / 2)
    p = pa[b * a <= t].sum()
    ex = G / pmf[M]
    exlead = G**2 * 2 * np.pi * V * M / STEP**2
    AM = b / 2 * pa @ np.minimum(a**2.0, (t / b) ** 2)
    tp = lock_rate(a, pa, b / M)
    bound = G / (1 - b * b * V / (M * G * G))
    apool = b / (2 * M) * pa @ np.minimum(a**2.0, (M * tp / b) ** 2)
    print(f"{M:7d}  {t * t / lead:12.4f}  {p:16.4f}  {ex * ex / exlead:14.4f}  {AM / (0.5 * G * np.sqrt(np.pi * V * M / 2)):14.4f}"
          f"  {tp:12.6f}  {bound:.6f}")
    ok("  lock equation, minimality", t * p >= G - 1e-12 and (t - 1e-9) * pa[b * a <= t - 1e-9].sum() < G)
    ok("  pooled bound", G <= tp <= bound + 1e-9)
    ok("  tau_N <= exogenous rate", t <= ex + 1e-9)
    if M == 409600:
        ok("  sqrt(M) constant", abs(t * t / lead - 1) < 3 * M**-0.25)
        ok("  exogenous constant", abs(ex * ex / exlead - 1) < 1e-3)
        ok("  netted firm loss constants", abs(apool / (b * V / 2) - 1) < 1e-3)
        ok("  p at fixed rate 2.5: five lattice points", abs(pa[a <= 2.5].sum() / (5 / np.sqrt(2 * np.pi * V * M)) - 1) < 1e-3)
    # exogenous formula is right iff G/p0 <= b*a_min
    crit = ex / 1.0
    ok("  exogenous formula iff stiff", abs(lock_rate(a, pa, crit * 1.001) - ex) < 1e-6 and lock_rate(a, pa, crit * 0.999) < ex)

print("\nGaussian flow (exogenous: no rate locks)")
for M in (1e2, 1e4, 1e6, 1e8):
    lam = np.sqrt(V * M)
    t = brentq(lambda t, lam=lam: t * (2 * norm.cdf(t / lam) - 1) - G, 1e-9, 10 * lam + 10)
    print(f"  M={M:.0e}  tau^2/leading = {t * t / (np.sqrt(np.pi / 2) * G * lam):.5f}")
ok("Gaussian constant", abs(t * t / (np.sqrt(np.pi / 2) * G * lam) - 1) < 1e-3)
lam = 0.8
root = brentq(lambda t: t * (2 * norm.cdf(t / lam) - 1) - G, 1e-9, 50)
M = 102400
pmf = law(M)
ok("bounded lambda", abs(lock_rate(np.arange(M + 1), np.append(pmf[M], 2 * pmf[M + 1:]), lam / np.sqrt(V * M)) - root) < 0.02,
   f"root {root:.4f}")
for M in (1000, 100000):  # drift: steps -1,0,1 with probabilities .2,.5,.3, mean 0.1
    pmf = law(M, (0.2, 0.5, 0.3))
    pos = np.append(pmf[M], pmf[M + 1:] + pmf[:M][::-1])
    print(f"  drift: M={M}, tau_M/(b|mu|M) = {lock_rate(np.arange(M + 1), pos, 1.0) / (0.1 * M):.4f}")

# ---------- B1(iv): conditioning strategy; B1(v): joint re-optimization, on a grid of states
f = rng.normal(scale=3, size=200)
sig = rng.choice([-1.0, 1.0], size=200) * rng.exponential(size=200)
b, tau = 0.7, 2.0


def best(f, z):
    """max_x -(b/2)(x-f)^2 - tau|x+z| (closed form in n=x+z)"""
    c = f + z
    n = np.sign(c) * np.maximum(np.abs(c) - tau / b, 0)
    return -(b / 2) * (n - c) ** 2 - tau * np.abs(n)


h = 1e-6
d = (best(f, h * sig) - best(f, -h * sig)) / (2 * h)
ok("B1(v) derivative = -V'(u)s", np.max(np.abs(d + np.clip(b * f, -tau, tau) * sig)) < 1e-4)
xs = np.linspace(-15, 15, 300001)
ok("B1(v) closed form against grid", max(abs(best(f[i], sig[i]) - np.max(-(b / 2) * (xs - f[i]) ** 2 - tau * np.abs(xs + sig[i])))
                                         for i in range(20)) < 1e-3)
u = np.sign(f) * np.maximum(np.abs(f) - tau / b, 0)
c = 0.0
for sg in (-1, 1):  # s=+-1 independent of f
    y = sg * (u != 0)
    c += 0.5 * np.mean(np.abs(u + 1e-7 * y) - np.abs(u)) / 1e-7
ok("B1(iv) conditioning charge zero", abs(c) < 1e-6)

# ---------- audit comparison: sign reversal with the firm's own loss (kappa = alpha = 1, trinomial pods)
ell = 0.5 * 0.5 * min(1.0, G**2)  # (b/2) E min(Y^2,1), b=1
print("\n  M    Delta_M (sqrt M case)   Delta_M - (M ell - A_M)")
vals = []
for M in (1, 2, 4, 16, 64, 256, 1024):
    pmf = law(M)
    a, pa = np.arange(M + 1), np.append(pmf[M], 2 * pmf[M + 1:])
    t = lock_rate(a, pa, 1.0)
    AM = 0.5 * pa @ np.minimum(a**2.0, t * t)
    vals.append(0.5 * (t * t - 1) - (M * ell - AM))
    print(f"{M:5d}  {0.5 * (t * t - 1):10.3f}  {vals[-1]:14.3f}")
ok("own distortion reverses the comparison", vals[-1] < 0 and vals[-1] < vals[-2] < vals[-3])

# ---------- A1, A2
w = np.linspace(0, 5, 50001)
ok("A1 counterexample", (3 * w**2 - w**3 - w).max() > 1 - 1e-6 and (3 * 1e-4**2 - 1e-12 - 1e-4) < 0)
good = True
for _ in range(200):
    c, K = rng.uniform(0.1, 2), rng.uniform(0.05, 4)
    gain = (G * w - c / 2 * w**2 - np.minimum(G * w, K)).max()
    grid = np.linspace(0, 3 * G / c, 20001)
    gain = max(gain, (G * grid - c / 2 * grid**2 - np.minimum(G * grid, K)).max())
    if abs(K - G**2 / (2 * c)) > 1e-3:
        good &= (gain <= 1e-9) == (K >= G**2 / (2 * c))
ok("A2 capped fee", good)
print("\nFAILED: " + ", ".join(BAD) if BAD else "\nall checks passed")
sys.exit(bool(BAD))
