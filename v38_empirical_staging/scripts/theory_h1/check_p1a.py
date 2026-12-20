#!/usr/bin/env python
"""check_p1a.py -- symbolic and numeric checks for Online Supplement Section "Locking sets of arbitrary
signal classes, and intrinsic kinks" (label sec:p1a_lock).

Every formula of that subsection is checked here.  Exact rational arithmetic
(fractions.Fraction) is used wherever the objects are discrete and the fees piecewise
linear, so that difference quotients at small w equal their limits exactly; sympy is
used for the Gaussian closed forms; one heavy-tailed Monte Carlo check is reported with
its sampling error.  Run:  .venv/bin/python -I scripts/theory_h1/check_p1a.py
"""
from fractions import Fraction as Fr
import math
import random

import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy import integrate, stats

RESULTS = []


def check(name, cond, detail=""):
    RESULTS.append((name, bool(cond)))
    print(f"{'PASS' if cond else 'FAIL'}  {name}" + (f"  [{detail}]" if detail else ""))


def pos(x):
    return x if x > 0 else 0 * x


def neg(x):
    return -x if x < 0 else 0 * x


class Sig:
    """Discrete signal: atoms (prob, value), exact rationals."""

    def __init__(self, atoms):
        tot = sum(p for p, _ in atoms)
        self.atoms = [(Fr(p) / tot, Fr(v)) for p, v in atoms]

    def E(self, f):
        return sum(p * f(v) for p, v in self.atoms)

    @property
    def Ep(self):
        return self.E(pos)

    @property
    def Em(self):
        return self.E(neg)

    @property
    def Eabs(self):
        return self.E(abs)

    @property
    def mean(self):
        return self.E(lambda v: v)

    @property
    def pi(self):
        return self.Ep / self.Eabs


def rand_sig(rng, mean_zero=False, sign=0):
    n = rng.randint(2, 4)
    while True:
        vals = [Fr(rng.randint(-30, 30), 10) for _ in range(n)]
        if sign > 0:
            vals = [abs(v) for v in vals]
        if sign < 0:
            vals = [-abs(v) for v in vals]
        probs = [Fr(rng.randint(1, 9)) for _ in range(n)]
        s = Sig(list(zip(probs, vals)))
        if mean_zero:
            m = s.mean
            s = Sig([(p, v - m) for p, v in s.atoms])
        if s.Eabs > 0:
            return s


def quotient(fee, s, w):
    """w^{-1} E[fee(w s)] exactly."""
    return s.E(lambda v: fee(w * v)) / w


def kink(a, b, q=Fr(0)):
    return lambda u: a * pos(u) + b * neg(u) + q * u * u


def locked_by_definition(cls, a, b, q=Fr(1), w=Fr(1, 10**40)):
    """Each sleeve's D+Pi(0) via an exact difference quotient of fee a u+ + b u- + q u^2."""
    fee = kink(a, b, q)
    for s, g in cls:
        dplus = g - quotient(fee, s, w)
        # the quadratic part contributes q w E s^2 = O(1e-40); positive gaps on the grid are >= 1e-6
        if dplus > Fr(1, 10**30):
            return False
    return True


def locked_support(cls, a, b):
    return max(g - a * s.Ep - b * s.Em for s, g in cls) <= 0


def locked_envelope(cls, a, b):
    G = {}
    for s, g in cls:
        G[s.pi] = max(G.get(s.pi, Fr(-10**9)), g / s.Eabs)
    return all(a * p + b * (1 - p) >= gam for p, gam in G.items())


rng = random.Random(20261219)
gbar = Fr(4, 5)
grid = [Fr(k, 10) for k in range(0, 21)]  # a, b in {0, 0.1, ..., 2.0}

print("== A. Marginal fee formula lim w^{-1} E tau(ws) = E[a s+ + b s-] ==")
okA = True
for _ in range(200):
    s = rand_sig(rng)
    a, b, q, d = Fr(rng.randint(0, 20), 10), Fr(rng.randint(0, 20), 10), Fr(rng.randint(0, 5), 2), Fr(rng.randint(0, 9), 3)
    w = Fr(1, 10**6)
    lhs = quotient(kink(a, b, q), s, w)
    rhs = a * s.Ep + b * s.Em + q * w * s.E(lambda v: v * v)
    okA &= (lhs == rhs)
    tiered = lambda u: a * pos(u) + b * neg(u) + d * pos(abs(u) - 1)  # convex, extra kinks at +-1
    okA &= (quotient(tiered, s, Fr(1, 1000)) == a * s.Ep + b * s.Em)
check("A1 exact marginal fee for kink+quadratic and tiered convex fees (200 random cases)", okA)

print("== B. General locking theorem: definition <=> support form <=> envelope form ==")
agree, total, upward, convex = 0, 0, True, True
for trial in range(40):
    cls = []
    for _ in range(rng.randint(1, 6)):
        s = rand_sig(rng)
        gam = Fr(rng.randint(-8, 8), 10)  # normalized profitability in [-gbar, gbar]
        cls.append((s, gam * s.Eabs))
    K = set()
    for a in grid:
        for b in grid:
            d1 = locked_by_definition(cls, a, b)
            d2 = locked_support(cls, a, b)
            d3 = locked_envelope(cls, a, b)
            d4 = locked_by_definition(cls, a, b, q=Fr(0))  # pure kink l_tau: same decision
            total += 1
            agree += (d1 == d2 == d3 == d4)
            if d2:
                K.add((a, b))
    for (a, b) in K:
        for (a2, b2) in K:
            if (a2 >= a and b2 >= b) and (a2, b2) not in K:
                upward = False
            m = ((a + a2) / 2, (b + b2) / 2)
            if m[0] in grid and m[1] in grid and m not in K:
                convex = False
        if (a + Fr(1, 10) in grid) and (a + Fr(1, 10), b) not in K:
            upward = False
        if (b + Fr(1, 10) in grid) and (a, b + Fr(1, 10)) not in K:
            upward = False
    # K contains [gbar_P, inf)^2 with gbar_P = sup gamma
    gP = max(g / s.Eabs for s, g in cls)
    for a in grid:
        for b in grid:
            if min(a, b) >= gP and (a, b) not in K:
                upward = False
check("B1 lock-by-definition == support form == envelope form == kink-only decision",
      agree == total, f"{agree}/{total} grid points over 40 random classes")
check("B2 locking set is upward closed and contains [sup gamma, inf)^2", upward)
check("B3 locking set is midpoint-convex on the grid", convex)

print("== C. Corollaries: (R), mean-zero classes ==")
okR = True
for trial in range(30):
    cls = [(rand_sig(rng, sign=+1), None), (rand_sig(rng, sign=-1), None)]
    cls = [(s, gbar * s.Eabs) for s, _ in cls]  # the two (R) twins: sigma s >= 0, g = gbar mu
    for _ in range(rng.randint(0, 4)):
        s = rand_sig(rng)
        cls.append((s, Fr(rng.randint(-8, 8), 10) * s.Eabs))
    for a in grid:
        for b in grid:
            okR &= (locked_support(cls, a, b) == (a >= gbar and b >= gbar))
check("C1 under (R) the locking set is exactly [gbar,inf)^2 (Theorem 2.4)", okR)

okM, okMsym = True, True
for trial in range(30):
    cls = []
    for _ in range(rng.randint(1, 6)):
        s = rand_sig(rng, mean_zero=True)
        cls.append((s, Fr(rng.randint(-8, 8), 10) * s.Eabs))
    gP = max(g / s.Eabs for s, g in cls)
    for a in grid:
        for b in grid:
            L = locked_support(cls, a, b)
            okM &= (L == (a + b >= 2 * gP))
            if L:  # tau(u) + tau(-u) >= 2 gP |u| for the locking pure kink
                okMsym &= (a * 1 + b * 1 >= 2 * gP)
check("C2 mean-zero class: lock <=> J = a+b >= 2 sup gamma", okM)
check("C3 mean-zero class: every locking kink has tau(u)+tau(-u) >= 2 sup gamma |u|", okMsym)
# 2 gbar u_+ locks a mean-zero class with sup gamma = gbar but is not >= gbar|u| and fails (R)
s0 = rand_sig(rng, mean_zero=True)
clsM = [(s0, gbar * s0.Eabs)]
clsR = [(rand_sig(rng, sign=-1), None)]
clsR = [(s, gbar * s.Eabs) for s, _ in clsR]
check("C4 2gbar u_+ locks the mean-zero class, is below gbar|u| at u=-1, and wakes the (R) twin with s<=0",
      locked_support(clsM, 2 * gbar, Fr(0)) and kink(2 * gbar, Fr(0))(Fr(-1)) < gbar
      and not locked_support(clsR, 2 * gbar, Fr(0)))
# no pointwise-least locking fee in a mean-zero class with gP>0
check("C5 mean-zero class: 2gP u_+ and 2gP u_- lock, their pointwise min (0) does not",
      locked_support(clsM, 2 * gbar, 0) and locked_support(clsM, 0, 2 * gbar) and not locked_support(clsM, 0, 0))

print("== D. Asymptotic richness (R_inf) and least locking fees ==")
# D1: finite classes: every (a,b) in K has a >= gbar  <=>  there is s with pi(s)=1 and gamma(s)=gbar
okD1 = True
for trial in range(60):
    cls = []
    if rng.random() < 0.5:
        s = rand_sig(rng, sign=+1)
        cls.append((s, gbar * s.Eabs))
    if rng.random() < 0.5:
        s = rand_sig(rng, sign=+1)
        cls.append((s, Fr(rng.randint(0, 7), 10) * s.Eabs))
    for _ in range(rng.randint(1, 5)):
        s = rand_sig(rng)
        cls.append((s, Fr(rng.randint(-8, 8), 10) * s.Eabs))
    pis = [float(s.pi) for s, _ in cls]
    gams = [float(g / s.Eabs) for s, g in cls]
    # LP: minimise a s.t. a pi + b (1-pi) >= gamma, 0 <= a, 0 <= b <= 1e7
    A_ub = [[-p, -(1 - p)] for p in pis]
    res = linprog([1, 0], A_ub=A_ub, b_ub=[-g for g in gams], bounds=[(0, None), (0, 1e7)], method="highs")
    a_min = res.fun
    has_R = any(s.pi == 1 and g == gbar * s.Eabs for s, g in cls)
    okD1 &= ((a_min >= float(gbar) - 1e-6) == has_R)
check("D1 finite classes: min{a : (a,b) in K} >= gbar  <=>  (R_inf, sigma=+1) [= exact (R) twin]", okD1)

# D2: the explicit locking kink (gbar - eps0, gbar/eps0) when (R_inf,+) fails at eps0
okD2 = True
for trial in range(60):
    cls = []
    for _ in range(rng.randint(1, 6)):
        s = rand_sig(rng)
        cls.append((s, Fr(rng.randint(-8, 8), 10) * s.Eabs))
    # largest eps0 in (0, gbar] such that no s has 1-pi <= eps0 and gamma >= gbar - eps0
    cands = [Fr(k, 100) for k in range(1, 81)]
    good = [e for e in cands if not any((1 - s.pi) <= e and g / s.Eabs >= gbar - e for s, g in cls)]
    if not good:
        continue
    e0 = max(good)
    okD2 &= locked_support(cls, gbar - e0, gbar / e0)
check("D2 if (R_inf,+) fails at eps0, the kink (gbar-eps0, gbar/eps0) locks (so a<gbar is feasible)", okD2)

# D3: sequence class s_n with pi_n=1-1/n, gamma_n=gbar-1/n: no fixed b makes a<gbar lock
a_test = gbar - Fr(1, 10)
bmins = []
for N in (10, 100, 1000, 10000):
    bmin = max((gbar - Fr(1, n) - a_test * (1 - Fr(1, n))) / Fr(1, n) for n in range(2, N + 1))
    bmins.append(bmin)
check("D3 (R_inf) without (R): required b for a=gbar-0.1 grows without bound",
      all(x < y for x, y in zip(bmins, bmins[1:])) and bmins[-1] > 900, f"b_min at N=10,1e2,1e3,1e4: {[float(x) for x in bmins]}")

# D4: least element of K exists <=> componentwise infimum (a0,b0) lies in K (grid version)
okD4 = True
for trial in range(60):
    cls = []
    for _ in range(rng.randint(1, 5)):
        sgn = rng.choice([-1, 0, 1])
        s = rand_sig(rng, sign=sgn)
        cls.append((s, Fr(rng.randint(-8, 8), 10) * s.Eabs))
    K = [(a, b) for a in grid for b in grid if locked_support(cls, a, b)]
    if not K:
        continue
    a0, b0 = min(a for a, _ in K), min(b for _, b in K)
    least_exists = any(all(a >= x and b >= y for a, b in K) for x, y in K)
    okD4 &= (least_exists == ((a0, b0) in K))
    if least_exists:
        # pure kink l_{a0,b0} is pointwise below every locking pure kink
        okD4 &= all(a * pos(u) + b * neg(u) >= a0 * pos(u) + b0 * neg(u) for a, b in K for u in (Fr(1), Fr(-1)))
check("D4 a pointwise-least locking fee exists <=> (inf a, inf b) in K, and it is then a0 u+ + b0 u-", okD4)

print("== E. Class L at an efficient baseline: lock <=> J >= min{2 gbar, osc(rho_A)} ==")
okE1, okE2, okE3 = True, True, True
nprng = np.random.default_rng(7)
for trial in range(80):
    n = int(nprng.integers(3, 7))
    p = nprng.dirichlet(np.ones(n))
    rho = nprng.normal(size=n)
    rho -= p @ rho  # mean zero, element of L
    osc = rho.max() - rho.min()
    # r* = sup <s,rho>/E|s| over mean-zero s: LP in (x,y) = (s+, s-)
    c = -np.concatenate([p * rho, -p * rho])
    A_eq = [np.concatenate([p, p]), np.concatenate([p, -p])]
    res = linprog(c, A_eq=A_eq, b_eq=[1, 0], bounds=[(0, None)] * (2 * n), method="highs")
    rstar = -res.fun
    okE1 &= abs(rstar - osc / 2) < 1e-9
    for gb in (0.2 * osc, 0.5 * osc, 0.9 * osc):
        # sup of r over the class {|r| <= gb}
        A_ub = [np.concatenate([p * rho, -p * rho]), -np.concatenate([p * rho, -p * rho])]
        res2 = linprog(c, A_ub=A_ub, b_ub=[gb, gb], A_eq=A_eq, b_eq=[1, 0], bounds=[(0, None)] * (2 * n), method="highs")
        gP = -res2.fun
        okE2 &= abs(gP - min(gb, osc / 2)) < 1e-9
        for J in np.linspace(0, 3 * osc, 13):
            lock = gP <= J / 2 + 1e-12
            okE3 &= (lock == (J >= min(2 * gb, osc) - 1e-12))
check("E1 sup over mean-zero s of <s,rho>/E|s| equals osc(rho)/2 (LP, 80 discrete laws)", okE1)
check("E2 sup of normalized profitability over the class = min{gbar, osc/2}", okE2)
check("E3 lock <=> J >= min{2 gbar, osc(rho_A)}", okE3)
# Gaussian instance: rho_A = c z, osc = inf; s = sgn(z) 1{|z| in [a,a+1]} has r(s) >= c a
vals = []
for a_ in (0.0, 1.0, 2.0, 4.0):
    num = 2 * integrate.quad(lambda z: z * stats.norm.pdf(z), a_, a_ + 1)[0]
    den = 2 * (stats.norm.cdf(a_ + 1) - stats.norm.cdf(a_))
    vals.append(num / den)
check("E4 Gaussian instance: r(sgn z 1{|z| in [a,a+1]}) >= a, unbounded (osc = inf)",
      all(v >= a_ for v, a_ in zip(vals, (0, 1, 2, 4))), f"r = {[round(float(v), 4) for v in vals]}")

print("== F. Intrinsic kinks and internal crossing ==")
okF1, okF2, okF3 = True, True, True
for trial in range(200):
    s = rand_sig(rng)
    a, b = Fr(rng.randint(0, 20), 10), Fr(rng.randint(0, 20), 10)
    cp, cm = Fr(rng.randint(0, 10), 10), Fr(rng.randint(0, 10), 10)
    g = Fr(rng.randint(-20, 20), 10) * s.Eabs
    w = Fr(1, 10**9)
    total_cost = lambda u: a * pos(u) + b * neg(u) + cp * pos(u) + cm * neg(u)
    dplus = g - quotient(total_cost, s, w)
    okF1 &= dplus == g - ((a + cp) * s.Ep + (b + cm) * s.Em)
    # smooth fee q u^2 + symmetric intrinsic c|u|: awaken iff gamma > c
    c_ = Fr(rng.randint(0, 10), 10)
    q = Fr(rng.randint(1, 5))
    wq = Fr(1, 10**40)
    dq = g - quotient(lambda u: q * u * u + c_ * abs(u), s, wq)
    okF2 &= ((dq > Fr(1, 10**30)) == (g / s.Eabs > c_))
check("F1 gross execution: D+Pi(0) = g - E[(a+c+)s+ + (b+c-)s-] (kinks add)", okF1)
check("F2 smooth fee + intrinsic kink c: twin awakens <=> gamma > c", okF2)
for trial in range(20):
    cp, cm = Fr(rng.randint(0, 12), 10), Fr(rng.randint(0, 12), 10)
    cls = [(rand_sig(rng, sign=+1), None), (rand_sig(rng, sign=-1), None)]
    cls = [(s, gbar * s.Eabs) for s, _ in cls]
    for a in grid:
        for b in grid:
            L = locked_support(cls, a + cp, b + cm)
            okF3 &= (L == (a >= gbar - cp and b >= gbar - cm))
check("F3 under (R) with intrinsic kink: fee locks <=> a >= gbar-c+, b >= gbar-c-", okF3)


def dir_deriv(phi_p, phi_m, x, d):
    """Directional derivative of a convex function from its one-sided derivatives."""
    return phi_p(x) * d if d >= 0 else phi_m(x) * d


okF4 = True
for trial in range(200):
    # joint discrete law of (u0, s) with atoms at u0 = 0 and at the extra kink u0 = 1
    n = rng.randint(3, 6)
    pts = [(Fr(rng.randint(1, 9)), Fr(rng.choice([0, 1, -1, rng.randint(-30, 30)]), rng.choice([1, 2, 5])),
            Fr(rng.randint(-30, 30), 10)) for _ in range(n)]
    tot = sum(p for p, _, _ in pts)
    pts = [(p / tot, u0, s) for p, u0, s in pts]
    a, b, d, c_ = (Fr(rng.randint(0, 20), 10) for _ in range(4))
    phi = lambda u: a * pos(u) + b * neg(u) + d * pos(u - 1) + c_ * abs(u)
    # one-sided derivatives
    def phi_p(x):
        return (a if x >= 0 else -b) + (d if x >= 1 else 0) + (c_ if x >= 0 else -c_)
    def phi_m(x):
        return (a if x > 0 else -b) + (d if x > 1 else 0) + (c_ if x > 0 else -c_)
    w = Fr(1, 10**6)
    lhs = sum(p * (phi(u0 + w * s) - phi(u0)) for p, u0, s in pts) / w
    rhs = sum(p * dir_deriv(phi_p, phi_m, u0, s) for p, u0, s in pts)
    # decomposition: atom part at u0=0 equals E[(phi'+(0) s+ + (-phi'-(0)) s-) 1{u0=0}]
    atom = sum(p * (phi_p(Fr(0)) * pos(s) + (-phi_m(Fr(0))) * neg(s)) for p, u0, s in pts if u0 == 0)
    rest = sum(p * dir_deriv(phi_p, phi_m, u0, s) for p, u0, s in pts if u0 != 0)
    okF4 &= (lhs == rhs == atom + rest)
check("F4 internal crossing: right derivative of E[phi(u0+ws)-phi(u0)] = E[phi'(u0; s)] (exact, atoms at 0 and at a kink)", okF4)

# F5: Gaussian closed form for the internalised intrinsic kink c|.|, atom p at zero
w_, p_, s0_, c_ = sp.symbols("w p sigma0 c", positive=True)
Eabs_mix = p_ * w_ * sp.sqrt(2 / sp.pi) + (1 - p_) * sp.sqrt(2 / sp.pi) * sp.sqrt(s0_**2 + w_**2)
deriv = sp.limit(c_ * (Eabs_mix - (1 - p_) * sp.sqrt(2 / sp.pi) * s0_) / w_, w_, 0, "+")
check("F5 Gaussian u0 (atom p), s~N(0,1) indep.: d/dw+ E c|u0+ws| at 0 = c p E|s| = c p sqrt(2/pi)",
      sp.simplify(deriv - c_ * p_ * sp.sqrt(2 / sp.pi)) == 0, f"limit = {deriv}")

# F6: heavy-tailed Monte Carlo of the internalised intrinsic deadband
gen = np.random.default_rng(11)
N = 2_000_000
mc = []
for patom in (0.0, 0.3):
    u0 = stats.t.rvs(5, size=N, random_state=gen)
    u0[gen.random(N) < patom] = 0.0
    s = stats.t.rvs(4, size=N, random_state=gen)
    c = 0.5
    w = 1e-3
    qd = c * (np.abs(u0 + w * s) - np.abs(u0)) / w
    est, se = qd.mean(), qd.std() / math.sqrt(N)
    target = c * patom * np.mean(np.abs(s))
    mc.append((patom, est, se, target))
okF6 = all(abs(est - tgt) < 4 * se + 2e-3 for _, est, se, tgt in mc)
check("F6 MC (t5 background with atom, t4 signal, c=0.5, w=1e-3): quotient ~ c p_atom E|s|", okF6,
      "; ".join(f"p={p}: est={e:.5f} se={s_:.5f} target={t:.5f}" for p, e, s_, t in mc))

# F7: internal crossing + gross fee, sign pair independent of u0 (asymmetric u0)
okF7 = True
for trial in range(40):
    probs = [Fr(rng.randint(1, 9)) for _ in range(3)]
    u0vals = [Fr(rng.randint(1, 20), 10), Fr(rng.randint(1, 20), 10), -Fr(rng.randint(1, 20), 10)]
    tot = sum(probs)
    u0law = [(q / tot, v) for q, v in zip(probs, u0vals)]  # no atom at 0
    c_ = Fr(rng.randint(1, 10), 10)
    ckap = c_ * sum(q * (1 if v > 0 else -1) for q, v in u0law)  # E kappa'(u0) for kappa = c|.|
    sp_, sm_ = rand_sig(rng, sign=+1), rand_sig(rng, sign=-1)
    w = Fr(1, 10**6)
    for a in grid:
        for b in grid:
            locks = True
            for s in (sp_, sm_):
                g = gbar * s.Eabs
                fee = s.E(lambda v: a * pos(w * v) + b * neg(w * v)) / w
                intr = sum(q * s.E(lambda v: c_ * (abs(u + w * v) - abs(u))) for q, u in u0law) / w
                if g - fee - intr > 0:
                    locks = False
            okF7 &= (locks == (a >= gbar - ckap and b >= gbar + ckap))
check("F7 internal crossing, gross fee, independent sign pair: lock <=> a >= gbar-c_k, b >= gbar+c_k (so J >= 2gbar)", okF7)

# F8: netted fee + gross (non-internalised) execution, u0 without atom at 0
okF8 = True
for trial in range(100):
    pts = [(Fr(rng.randint(1, 9)), Fr(rng.choice([-1, 1]) * rng.randint(1, 30), 10), Fr(rng.randint(-30, 30), 10)) for _ in range(4)]
    tot = sum(p for p, _, _ in pts)
    pts = [(p / tot, u0, s) for p, u0, s in pts]
    t, cp, cm = (Fr(rng.randint(0, 20), 10) for _ in range(3))
    w = Fr(1, 10**6)
    lhs = sum(p * (t * (abs(u0 + w * s) - abs(u0)) + cp * pos(w * s) + cm * neg(w * s)) for p, u0, s in pts) / w
    rhs = sum(p * (t * (1 if u0 > 0 else -1) * s + cp * pos(s) + cm * neg(s)) for p, u0, s in pts)
    okF8 &= lhs == rhs
check("F8 netted fee, gross execution: marginal cost = E[tau'(u0)s] + E[c+ s+ + c- s-]", okF8)

print("== G. Small algebraic identities (sympy) ==")
a, b, mu, g, c1, c2, Sp, Sm, M_, m_ = sp.symbols("a b mu g c_p c_m Sp Sm M m", real=True)
check("G1 mean zero: a E s+ + b E s- = (a+b)/2 E|s| when E s+ = E s- = mu/2",
      sp.simplify(a * mu / 2 + b * mu / 2 - (a + b) / 2 * mu) == 0)
check("G2 kinks add: g - (a s+ + b s-) - (c+ s+ + c- s-) = g - ((a+c+) s+ + (b+c-) s-)",
      sp.expand(g - (a * Sp + b * Sm) - (c1 * Sp + c2 * Sm) - (g - ((a + c1) * Sp + (b + c2) * Sm))) == 0)
check("G3 osc bound: M E s+ - m E s- = (M-m) mu/2 when E s+ = E s- = mu/2",
      sp.expand(M_ * mu / 2 - m_ * mu / 2 - (M_ - m_) * mu / 2) == 0)

npass = sum(ok for _, ok in RESULTS)
print(f"\nSUMMARY: {npass}/{len(RESULTS)} PASS")
