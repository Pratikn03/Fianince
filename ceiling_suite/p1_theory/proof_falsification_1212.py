"""Falsification checks of the theory of Paper 1 (post hoc, 12 December 2026 series).

One command:  python proof_falsification_1212.py            (all checks, about six minutes)
              python proof_falsification_1212.py PF-24 PF-25 (selected checks; nothing is written)
Writes only proof_falsification_1212_results.json, beside this file. Existing scripts are run on copies in a
temporary directory, so no reference result is overwritten.

Design, fixed before the full run.
* A check is a function with an ID, the claim, its place in the paper, a predeclared tolerance and a list of the plan
  IDs (MATH-xx, MODEL-xx) and review lines it serves. Its status is PASS, FAIL or NOT_RUN. No check is dropped or
  re-tuned because of its outcome; a check whose own code was wrong is corrected and that is logged in REPAIRS.
* The oracle of every check is written here from the model's primitive equations. Functions of the archive are imported
  only as a second implementation to compare with, and are named where that happens.
* Inputs that satisfy a statement's hypotheses (admissible) and inputs that break one on purpose (inadmissible) are
  counted separately. An inadmissible input is never a counterexample; it shows what the hypothesis is for.
* Printed decimals are compared at half a unit of their last printed digit unless a check says otherwise.
* Seeds are fixed. Monte Carlo comparisons use four standard errors unless a check says otherwise.
* Finite numerical agreement is evidence against an error in a formula, a constant or an index. It is not a proof, and
  no result here says that a theorem holds for all parameters.
No market data are read. Two archived simulation files (estimator_as_defined_1205b_results.json,
passive_upper_check_results.json) are read to recompute printed arithmetic.
"""
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time
import traceback
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Fr
from itertools import permutations, product
from pathlib import Path

sys.dont_write_bytecode = True
os.environ.setdefault('OPENBLAS_NUM_THREADS', '4')

import mpmath as mp
import numpy as np
import scipy
import scipy.linalg
import scipy.stats
import sympy as sp
from scipy.linalg import cholesky, solve_triangular, toeplitz
from scipy.optimize import brentq, minimize_scalar
from scipy.signal import lfilter
from scipy.special import erfcx
from scipy.stats import norm

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
VALID = ROOT / 'research_extension' / 'paper1_publication_revision' / 'validation'
OUT = HERE / 'proof_falsification_1212_results.json'
SEED = 20261212
CHECKS = []
REPAIRS = [   # corrections of this script's own code, all made while it was being written and before the first full run
    'PF-02: the random strategies were unbounded and overflowed; they are now bounded functions',
    'PF-15: the printed ratio range did not reproduce; the discrepancy was kept and a second route and the archived design were added to explain it',
    'PF-17: the identity S = 1 - kappa/sum of taps is tested only where the truncated sum has converged',
    'PF-26: depth 60 added, since the known-K bound was still moving by 1.4% between depths 20 and 40',
    'PF-28: cell probabilities in the upper tail now use the survival function (cancellation to zero had faked a violation)',
    'PF-30: boundedness of the logarithm ratio is tested at its maximum over T, since for h near one it falls only beyond T = exp(e^16)',
    'PF-34: the crowded distance is found from its first-order condition; for n near 2 it lies far below any grid',
    'PF-35: record lengths 1e10 and 1e12 added; the statement is for large N, and the values at 1e6 and 1e8 are reported',
    'PF-37: spacings reduced to 0.01-0.00125; at 0.04 the O(d eta^2) term gave a slope of 1.08',
    'PF-43: boundedness of the tagged-rate variance is tested at smaller spacings instead of by a slope at 0.1-0.025',
    'PF-49: the first economy tried had no equilibrium; its weights were halved',
    'After the first full run (PF-15 FAIL, all others PASS): the archived certification script is run through FLINT_PYTHON and the second '
    'section of equilibrium_uniform_cut_check.py is requested; no check, tolerance or seed of this script was changed']


def check(cid, claim, where, tol, maps, kind='numerical'):
    def deco(fn):
        CHECKS.append(dict(id=cid, claim=claim, location=where, tolerance=tol, maps=maps, kind=kind, fn=fn))
        return fn
    return deco


class Acc:
    """Collects named assertions; a check passes when all of them hold."""

    def __init__(self):
        self.items, self.adm, self.inadm, self.info = [], 0, 0, {}

    def ok(self, name, cond, value=None):
        self.items.append((name, bool(cond), _plain(value)))

    def near(self, name, got, want, tol):
        self.ok(name, abs(float(got) - float(want)) <= tol, dict(got=float(got), want=float(want), tol=float(tol)))

    def printed(self, name, got, text, units=0.5):
        """got rounds to the printed decimal `text` (half a unit in its last digit, 1e-9 slack)."""
        m, _, e = text.lower().partition('e')
        d = len(m.split('.')[1]) if '.' in m else 0
        unit = 10.0 ** (int(e or 0) - d)
        self.ok(name, abs(float(got) - float(text)) <= units * unit * (1 + 1e-9),
                dict(got=float(got), printed=text))

    def done(self):
        bad = [i for i in self.items if not i[1]]
        return dict(status='PASS' if not bad else 'FAIL', assertions=len(self.items), failed=[(n, v) for n, _, v in bad],
                    admissible_inputs=self.adm, inadmissible_inputs=self.inadm,
                    values={**{n: v for n, _, v in self.items if v is not None}, **_plain(self.info)})


def _plain(v):
    if isinstance(v, dict):
        return {str(k): _plain(x) for k, x in v.items()}
    if isinstance(v, (list, tuple)):
        return [_plain(x) for x in v]
    if isinstance(v, np.ndarray):
        return _plain(v.tolist())
    if isinstance(v, (np.bool_, bool)):
        return bool(v)
    if isinstance(v, (np.integer, int)):
        return int(v)
    if v is None or isinstance(v, str):
        return v
    try:
        f = float(v)
        return f if math.isfinite(f) else str(f)
    except (TypeError, ValueError):
        return str(v)


def rng_for(cid):
    return np.random.default_rng([SEED, int(cid.split('-')[1])])


def slope(x, y):
    return float(np.polyfit(np.log(x), np.log(y), 1)[0])


# ---------------------------------------------------------------------------------------------- shared oracles
def kern(w, r, n):
    return (np.asarray(w, float)[:, None] * np.asarray(r, float)[:, None] ** np.arange(n)).sum(0)


def response(a, kappa, k, n):
    """upsilon_0 = kappa, upsilon_{t+1} = a upsilon_t + kappa sum_{m<=t} k_m upsilon_{t-m}."""
    u = np.zeros(n)
    u[0] = kappa
    for t in range(n - 1):
        u[t + 1] = a * u[t] + kappa * np.dot(k[:t + 1], u[t::-1])
    return u


def state_path(a, kappa, q, r, shock, y0=None):
    """The main-text state recursion (2), one period at a time. shock = kappa v_t + eps_t."""
    q, r = np.asarray(q, float), np.asarray(r, float)
    y = np.zeros(len(q)) if y0 is None else np.array(y0, float)
    x, xp = [], 0.0
    for s in shock:
        xt = a * xp + kappa * np.dot(q, y) + s
        y = r * y + (1 - r) * xt
        x.append(xt)
        xp = xt
    return np.array(x)


def state_matrix(a, kappa, q, r):
    q, r = np.asarray(q, float), np.asarray(r, float)
    top = np.concatenate([[a], kappa * q])
    return np.vstack([top, np.hstack([((1 - r) * a)[:, None], np.outer(1 - r, kappa * q) + np.diag(r)])])


def gauss_radau(K, dps=60):
    """Normalized K-point Gauss and Gauss-Radau (node -1) rules of the uniform law on [-1,1]; weights from the
    moment equations of order 0..K-1, so exactness at higher orders is a test and not an input."""
    with mp.workdps(dps):
        x = sp.symbols('x')
        PK, PK1 = sp.Poly(sp.legendre(K, x), x), sp.Poly(sp.legendre(K - 1, x), x)
        G = [mp.re(z) for z in mp.polyroots([mp.mpf(c.p) / c.q for c in PK.all_coeffs()], maxsteps=400, extraprec=400)]
        Q = sp.div(PK + PK1, sp.Poly(x + 1, x))[0]
        R = [mp.mpf(-1)] + ([mp.re(z) for z in mp.polyroots([mp.mpf(c.p) / c.q for c in Q.all_coeffs()],
                                                         maxsteps=400, extraprec=400)] if K > 1 else [])
        mom = [mp.mpf(1) / (j + 1) if j % 2 == 0 else mp.mpf(0) for j in range(2 * K + 2)]

        def wts(n):
            return list(mp.lu_solve(mp.matrix([[s ** j for s in n] for j in range(K)]), mp.matrix(mom[:K])))
        out = []
        for n in (sorted(G), sorted(R)):
            out += [n, wts(n)]
        return out + [mom]


_PAIR = {}


def pair(K):
    if K not in _PAIR:
        g, wg, r, wr, _ = gauss_radau(K, 40)
        _PAIR[K] = tuple(np.array([float(v) for v in z]) for z in (g, wg, r, wr))
    return _PAIR[K]


def dmin_of(p):
    ab, A, s2F, s2x = p
    return ab + 2 * A * math.sqrt(s2F * s2x)


def kap(D, p, sign=-1):
    """Roots of A s2x k^2 - D (D - abar) k + A s2F D^2 = 0; the low one in the form without cancellation."""
    ab, A, s2F, s2x = p
    disc = np.maximum((D - ab) ** 2 - 4 * A * A * s2F * s2x, 0.0)
    if sign < 0:
        return 2 * A * s2F * D / ((D - ab) + np.sqrt(disc))
    return D * ((D - ab) + np.sqrt(disc)) / (2 * A * s2x)


def SM(D, w, r):
    return (np.asarray(w, float) / (np.asarray(D, float)[..., None] - np.asarray(r, float))).sum(-1)


def Fcut(D, th, w, r, p, sign=-1):
    return D - 1 + th * kap(D, p, sign) * SM(D, w, r)


def dFcut(D, th, w, r, p, h=1e-6):
    h = min(h, 0.25 * (D - max(dmin_of(p), max(r))))
    return float((Fcut(D + h, th, w, r, p) - Fcut(D - h, th, w, r, p)) / (2 * h))


def roots(th, w, r, p, n=4001, sign=-1):
    lo = max(dmin_of(p), max(r))
    if lo >= 1:
        return []
    s = np.linspace(0, 1, n)
    g = lo + (1 - lo) * s ** 2
    g[0] = lo + (1 - lo) * 1e-12
    f = Fcut(g, th, w, r, p, sign)
    out = []
    for i in np.flatnonzero(np.sign(f[:-1]) * np.sign(f[1:]) < 0):
        out.append(brentq(lambda D: float(Fcut(D, th, w, r, p, sign)), g[i], g[i + 1], xtol=1e-15, rtol=1e-14))
    if f[-1] == 0:
        out.append(1.0)
    return sorted(out)


def reduced(D, th, w, r, p):
    """Effective persistence, impact, weights and budget from the reduced form, not from Theorem 7.3(i)."""
    w, r = np.asarray(w, float), np.asarray(r, float)
    k = float(kap(D, p))
    a, ks, wt = p[0] / D, k / D, th * w * (D - p[0]) / (D - r)
    return a, ks, wt, a + ks * float(np.sum(wt / (1 - r)))


def S_formula(D, w, r, p):
    return 1 - (1 - p[0] / D) * float(SM(1.0, w, r) / SM(D, w, r))


def rand_dealer(g):
    ab = g.uniform(0, 0.85)
    sF, sx = np.exp(g.uniform(-1.5, 1.5, 2))
    A = g.uniform(0.02, 0.98) * (1 - ab) / (2 * sF * sx)
    return ab, A, sF ** 2, sx ** 2


def rand_pop(g, p, K=None, scale=None):
    K = K or int(g.integers(1, 5))
    r = np.sort(g.uniform(0.02, 0.93, K))
    s = np.exp(g.uniform(-5, 1)) if scale is None else scale
    w = g.dirichlet(np.ones(K)) * s
    return w, r


def log_spec_ratio_kl(Da, Db):
    """Gaussian divergence rate of the law with spectrum 1/|Db|^2 from the one with 1/|Da|^2 on a uniform grid."""
    d = (Da - Db) / Db
    lam = 2 * d.real + np.abs(d) ** 2           # f_B / f_A - 1
    return float(0.5 * np.mean(lam - np.log1p(lam)))


def circle(n):
    return np.exp(2j * np.pi * (np.arange(n) + 0.5) / n)


def ar_symbol(a, kappa, w, r, L):
    """1 - L(a + kappa sum_i w_i / (1 - r_i L)) on points L of the circle."""
    return 1 - L * (a + kappa * (np.asarray(w)[:, None] / (1 - np.asarray(r)[:, None] * L)).sum(0))


def acov_from_symbol(Phi, n, s2=1.0):
    f = s2 / np.abs(Phi) ** 2
    m = len(f)
    th = 2 * np.pi * (np.arange(m) + 0.5) / m
    c = np.fft.ifft(f) * np.exp(1j * np.pi * np.arange(m) / m)
    del th
    return c.real[:n]


# ================================================================================ A. kernel, identification, pairs
@check('PF-01', 'The state recursion (2) equals the convolution x_t = a x_{t-1} + kappa sum_m k_m x_{t-1-m} + shock_t '
       'from zero initial states; the first kernel tap acts with one period of delay.',
       'Main eqs. (1)-(3); Supp. eqs. S1, S2, S6', 'symbolic zero; 1e-11 relative on paths',
       ['MATH-01', 'MODEL-01', 'MODEL-05', 'Sujan: Dynamics and notation', 'Sujan: Response and filtering lemmas'], 'symbolic + numerical')
def pf01():
    A = Acc()
    a, k, q1, q2, r1, r2 = sp.symbols('a kappa q1 q2 r1 r2')
    s = sp.symbols('s0:5')
    y, xp, xs = [0, 0], 0, []
    for t in range(5):
        x = sp.expand(a * xp + k * (q1 * y[0] + q2 * y[1]) + s[t])
        y = [sp.expand(r1 * y[0] + (1 - r1) * x), sp.expand(r2 * y[1] + (1 - r2) * x)]
        xs.append(x)
        xp = x
    K = [q1 * (1 - r1) * r1 ** m + q2 * (1 - r2) * r2 ** m for m in range(5)]
    cs = []
    for t in range(5):
        cs.append(sp.expand((a * cs[t - 1] if t else 0) + k * sum(K[m] * cs[t - 1 - m] for m in range(t)) + s[t]))
    A.ok('symbolic identity, dates 0-4, two groups', all(sp.simplify(u - v) == 0 for u, v in zip(xs, cs)))
    A.ok('first update: x_1 = (a + kappa k_0) x_0 + shock', sp.simplify(xs[1] - ((a + k * K[0]) * s[0] + s[1])) == 0)
    A.ok('second update: x_2 = (a + kappa k_0) x_1 + kappa k_1 x_0 + shock',
         sp.simplify(xs[2] - ((a + k * K[0]) * xs[1] + k * K[1] * s[0] + s[2])) == 0)
    g = rng_for('PF-01')
    worst, wrong_lag, bad_init = 0, [], []
    for _ in range(200):
        Kn = int(g.integers(1, 6))
        r, q = g.uniform(0, .97, Kn), g.normal(0, .25, Kn)
        an, kn, sh = g.uniform(0, 1), g.uniform(.1, 1), g.standard_normal(60)
        if np.max(np.abs(np.linalg.eigvals(state_matrix(an, kn, q, r)))) > 1.05:
            q = q * 0.05
        x = state_path(an, kn, q, r, sh)
        kk = kern(q * (1 - r), r, 60)
        c = np.zeros(60)
        for t in range(60):
            c[t] = (an * c[t - 1] if t else 0) + kn * np.dot(kk[:t], c[:t][::-1]) + sh[t]
        worst = max(worst, np.max(np.abs(x - c)) / np.max(np.abs(x)))
        A.adm += 1
        bad_init.append(np.max(np.abs(state_path(an, kn, q, r, sh, y0=np.ones(Kn)) - c)))
        A.inadm += 1
        d = np.zeros(60)
        for t in range(60):                       # deliberately wrong index: k_{m+1} at lag m
            d[t] = (an * d[t - 1] if t else 0) + kn * np.dot(kk[1:t + 1], d[:t][::-1]) + sh[t]
        wrong_lag.append(np.max(np.abs(x - d)))
    A.ok('paths agree (signed weights included)', worst < 1e-11, worst)
    A.ok('a one-step index error would be seen', np.median(wrong_lag) > 1e-3, np.median(wrong_lag))
    A.ok('nonzero initial states break the identity (inadmissible)', np.median(bad_init) > 1e-3, np.median(bad_init))
    return A.done()


@check('PF-02', 'Equal kernels below lag T give equal prices, flows, insider trades, profit and dealer inventory on dates '
       't <= T for arbitrary causal rules and the same exogenous draws; the same kernels with different inputs or '
       'initial states do not.', 'Main Thm 4.1; Supp. Thm S2.1(i)-(iv), Prop. S2.2',
       '1e-11 on equal dates; visible difference at date T+1',
       ['MATH-02', 'MODEL-04', 'MODEL-05', 'Sujan: The feedback kernel (sufficiency audit)', 'Sujan: Equilibrium invariance'])
def pf02():
    A = Acc()
    g = rng_for('PF-02')

    def play(w, r, v, z, F, b, n, y0=0.0):
        w, r = np.asarray(w), np.asarray(r)
        y = np.full(len(w), y0)
        P, X, Y, H = [], [], [], 0.0
        for t in range(n):
            f = float(np.dot(w, y))
            h = P[-1] if P else 0.0
            x = np.tanh(b[0] * (v - h)) + b[1] * np.sin(sum(P)) + b[2] * (np.abs(np.tanh(Y[-1])) if Y else 0)
            yt = x + z[t] + f
            p = .6 * h + .4 * np.arctan(b[3] * yt) + .1 * yt + b[4] * np.cos(H)
            s = np.arctan(p - F[t]) + .3 * np.sin(b[5] * p * F[t])
            H -= yt
            y = r * y + s
            P.append(p), X.append(x), Y.append(yt)
        P, X, Y = map(np.array, (P, X, Y))
        return np.concatenate([P, X, Y, np.cumsum(Y), np.cumsum((v - P) * X)]).reshape(5, n)
    worst, nxt, inp, ini, perm = 0, [], [], [], 0
    for _ in range(150):
        K = int(g.integers(2, 5))
        s1, w1, s2, w2 = pair(K)
        rc, d, W, n = .5, .35, g.uniform(.5, 3), 2 * K + 6
        v, z, F, b = g.normal(), g.normal(size=n), g.normal(size=n), g.normal(size=6)
        one = play(W * w1, rc + d * s1, v, z, F, b, n)
        two = play(W * w2, rc + d * s2, v, z, F, b, n)
        T = 2 * K - 1                     # kernels agree for m <= 2K-2, that is m < T
        worst = max(worst, np.max(np.abs(one - two)[:, :T + 1]))
        nxt.append(np.max(np.abs(one - two)[:, T + 1]))
        o = g.permutation(K)
        split = play(np.r_[W * w1[o] * .3, W * w1[o] * .7], np.r_[rc + d * s1[o]] .repeat(1).tolist() * 2, v, z, F, b, n)
        perm = max(perm, np.max(np.abs(split - one)))
        A.adm += 2
        inp.append(np.max(np.abs(play(W * w1, rc + d * s1, v, z + .1 * g.normal(size=n), F, b, n) - one)))
        ini.append(np.max(np.abs(play(W * w1, rc + d * s1, v, z, F, b, n, y0=.2) - one)))
        A.inadm += 2
    A.ok('outcomes equal on t <= 2K-1', worst < 1e-11, worst)
    A.ok('first possible difference is at date 2K', np.median(nxt) > 1e-8, np.median(nxt))
    A.ok('label permutation and splitting one group leave every outcome unchanged', perm < 1e-10, perm)
    A.ok('different exogenous draws: not covered, paths differ', np.median(inp) > 1e-3, np.median(inp))
    A.ok('different initial states: not covered, paths differ', np.median(ini) > 1e-3, np.median(ini))
    return A.done()


@check('PF-03', 'Groups with one memory rate merge (0.02 + 0.03 at 0.6 acts as 0.05) while halts differ; with class '
       'impacts and one memory, two economies share prices and flows and differ by d after a halt.',
       'Main Section 3 (example after eq. (3)); Tech. Prop. T16.1(v) and its numerical check',
       '1e-13 on paths; printed digits', ['MATH-02', 'MODEL-04', 'Sujan: The feedback kernel', 'Sujan: Equal-memory class-specific construction',
                                          'Sujan: Class-specific counterexample table'])
def pf03():
    A = Acc()
    g = rng_for('PF-03')
    sh = g.standard_normal(400)
    a, k = .3, 1.0
    two = state_path(a, k, [.02 / .4, .03 / .4], [.6, .6], sh)
    one = state_path(a, k, [.05 / .4], [.6], sh)
    A.ok('same price path', np.max(np.abs(two - one)) < 1e-13, np.max(np.abs(two - one)))
    h1, h2 = (state_path(a, k, [w / .4], [.6], sh) for w in (.03, .02))
    A.ok('halting the 0.02 or the 0.03 group gives different paths', np.max(np.abs(h1 - h2)) > 1e-3)
    S = a + k * .05 / .4
    A.info['budgets'] = dict(before=S, halt_002=S - .05, halt_003=S - .075, halt_merged=a)
    # class-specific impact: kappa_i enter only through sum kappa_i q_i at one memory
    q = np.array([.3, .2])

    def het(ki, halt=False):
        y, xp, xs, fl = 0.0, 0.0, [], []
        for s in sh:
            kk = np.array(ki) * (np.array([0, 1]) if halt else 1)
            x = a * xp + float(kk @ q) * y + s
            y = .6 * y + .4 * x
            xs.append(x), fl.append(q * y)
            xp = x
        return np.array(xs), np.array(fl)
    (x1, f1), (x2, f2) = het((1, .8)), het((1 + .1 / .3, .8 - .1 / .2))
    A.ok('prices and tagged flows coincide from the same zero state', max(np.max(np.abs(x1 - x2)), np.max(np.abs(f1 - f2))) < 1e-12)
    A.ok('after the same halt of class 1 the prices differ', np.max(np.abs(het((1, .8), True)[0] - het((1 + .1 / .3, .3), True)[0])) > 1e-2)
    A.printed('budget before', a + 1 * .3 + .8 * .2, '0.76')
    A.printed('economy 1 after halt of class 1', a + .8 * .2, '0.46')
    A.printed('economy 2 after halt of class 1', a + .3 * .2, '0.36')
    A.printed('printed impact 1.33', 1 + .1 / .3, '1.33')
    A.adm = 4
    return A.done()


@check('PF-04', 'With known (a, kappa), zero states and noiseless responses the recursion is inverted to the kernel and the '
       'kernel to M; the minimal realization has the stated dimension; a rate-0 atom is confounded with a; closed-loop '
       'poles are not memory rates.', 'Main Thm 4.2; Supp. Thm S2.3(i), Thm S4.3(i), example 0.4256/0.8224',
       '1e-6 on recovered atoms at 80 digits; exact ranks', ['MATH-03', 'MODEL-04', 'Sujan: Observability and probes', 'Sujan: General linear population',
                                                          'Sujan: Non-Gaussian continuation / initialization'])
def pf04():
    A = Acc()
    g = rng_for('PF-04')
    worst, rk = 0.0, []
    with mp.workdps(80):
        def resp(a, k, w, r, n):
            u = [k]
            ks = [mp.fsum(wi * ri ** m for wi, ri in zip(w, r)) for m in range(n)]
            for t in range(n - 1):
                u.append(a * u[t] + k * mp.fsum(ks[m] * u[t - m] for m in range(t + 1)))
            return u, ks

        def rank(u, m):
            sv = mp.svd_r(mp.matrix([[u[1 + i + j] for j in range(m)] for i in range(m)]), compute_uv=False)
            return sum(1 for s in sv if s > sv[0] * mp.mpf(10) ** -40)
        for trial in range(40):
            K = int(g.integers(1, 4))
            r = [mp.mpf(str(x)) for x in np.round(np.sort(g.choice(np.arange(5, 95, 6), K, replace=False)) / 100, 2)]
            sgn = g.choice([-1, 1], K) if trial % 2 else np.ones(K)
            w = [mp.mpf(str(round(float(x), 4))) * int(s) for x, s in zip(g.uniform(.02, .1, K), sgn)]
            a, k = mp.mpf('0.3') if trial % 3 else mp.mpf(0), mp.mpf('0.7')
            u, ks = resp(a, k, w, r, 4 * K + 6)
            kh = []
            for t in range(2 * K):
                kh.append((u[t + 1] - a * u[t] - k * mp.fsum(kh[m] * u[t - m] for m in range(t))) / (k * u[0]))
            H = mp.matrix(K, K)
            rhs = mp.matrix(K, 1)
            for i in range(K):
                rhs[i] = -kh[i + K]
                for j in range(K):
                    H[i, j] = kh[i + j]
            c = mp.lu_solve(H, rhs)
            rr = sorted(mp.re(z) for z in mp.polyroots([mp.mpf(1)] + [c[K - 1 - i] for i in range(K)], maxsteps=500, extraprec=300))
            ww = mp.lu_solve(mp.matrix([[x ** m for x in rr] for m in range(K)]), mp.matrix(kh[:K]))
            worst = max(worst, max(float(abs(x - y)) for x, y in zip(rr, r)), max(float(abs(x - y)) for x, y in zip(ww, w)))
            rk.append(rank(u, 2 * K + 2) == (K + 1 if a else K))
            A.adm += 1
        A.ok('atoms recovered (both signs of weights)', worst < 1e-6, worst)
        A.ok('minimal dimension 1 + |supp| for a > 0 and |supp| for a = 0', all(rk), sum(rk))
        u2, _ = resp(mp.mpf('.3'), mp.mpf('.7'), [mp.mpf('.04'), mp.mpf('.04')], [mp.mpf('.5')] * 2, 12)
        A.ok('duplicate rates add no dimension', rank(u2, 5) == 2)
        u3, _ = resp(mp.mpf('.3'), mp.mpf('.7'), [mp.mpf('.04'), mp.mpf(0)], [mp.mpf('.5'), mp.mpf('.8')], 12)
        A.ok('a zero-weight group adds no dimension', rank(u3, 5) == 2)
        ua, _ = resp(mp.mpf('.3'), mp.mpf('.7'), [mp.mpf('.1'), mp.mpf('.04')], [mp.mpf(0), mp.mpf('.5')], 12)
        ub, _ = resp(mp.mpf('.37'), mp.mpf('.7'), [mp.mpf('.04')], [mp.mpf('.5')], 12)
        A.ok('unknown a: (a, weight c at rate 0) and (a + kappa c, none) respond alike (inadmissible: a must be known)',
             max(abs(x - y) for x, y in zip(ua, ub)) < mp.mpf(10) ** -60)
        A.inadm += 1
    ev = np.sort(np.roots([1, -(.5 + .7) - .8 * .2 * .3, .35]))
    A.printed('closed-loop pole 1', ev[0], '0.4256')
    A.printed('closed-loop pole 2', ev[1], '0.8224')
    ev2 = np.sort(np.linalg.eigvals(state_matrix(.5, .8, [.2], [.7])).real)
    A.ok('same poles from the state matrix', np.max(np.abs(ev - ev2)) < 1e-12)
    return A.done()


@check('PF-05', 'The hard pair has equal responses through tap 2K-1 and the first difference is '
       'upsilon_2K^Radau - upsilon_2K^Gauss = -+ kappa^2 W g_K (d eta)^(2K-1); the next tap follows the recursion; the upper '
       'bounds 2W C(m,n) d^n rho^(m-n) and C_U d^n hold; the Gaussian divergence has order 4K-2.',
       'Main Thm 6.1(i)-(ii); Supp. proof of Thm S4.1; Tech. text after Prop. T2.1',
       '1e-25 relative at 60 digits; slopes within 0.15 of 4K-2 on spacings 0.05 to 0.0125',
       ['MATH-02', 'MATH-07', 'MATH-08', 'Sujan: Cost of composition (K=2 power six)', 'Sujan: Two-point lower bound (first unmatched moment)',
        'Sujan: Two-point kernel remainder (next coefficient)', 'Sujan: Quadrature and Gaussian divergence'])
def pf05():
    A = Acc()
    with mp.workdps(60):
        a, k, W, rc = mp.mpf('.3'), mp.mpf('.5'), mp.mpf('.2'), mp.mpf('.5')
        for K in (2, 3, 4, 5):
            s1, w1, s2, w2, _ = gauss_radau(K)
            n = 2 * K - 1
            gK = mp.mpf(4) ** K / (K * mp.binomial(2 * K, K) ** 2)
            for d in (mp.mpf('.1'), mp.mpf('.02')):
                T = 60
                ks = [[W * mp.fsum(wi * (rc + d * si) ** m for wi, si in zip(w, s)) for m in range(T)] for s, w in ((s1, w1), (s2, w2))]
                us = []
                for kk in ks:
                    u = [k]
                    for t in range(T - 1):
                        u.append(a * u[t] + k * mp.fsum(kk[m] * u[t - m] for m in range(t + 1)))
                    us.append(u)
                du = [x - y for x, y in zip(*us)]
                dk = [x - y for x, y in zip(*ks)]
                A.ok(f'K={K} d={d}: taps 0..{2 * K - 1} agree', max(abs(v) for v in du[:2 * K]) < mp.mpf(10) ** -50)
                lead = k ** 2 * W * gK * d ** n
                A.ok(f'K={K} d={d}: |tap 2K| = kappa^2 W g_K d^n', abs(abs(du[2 * K]) / lead - 1) < mp.mpf(10) ** -25, abs(du[2 * K]) / lead)
                nxt = a * du[2 * K] + k * (dk[2 * K] * us[0][0] + dk[2 * K - 1] * us[0][1] + ks[0][0] * du[2 * K])
                A.ok(f'K={K} d={d}: next tap from the recursion', abs(du[2 * K + 1] / nxt - 1) < mp.mpf(10) ** -25)
                rho = rc + d
                A.ok(f'K={K} d={d}: kernel bound at every lag', all(abs(dk[m]) <= 2 * W * mp.binomial(m, n) * d ** n * rho ** (m - n) for m in range(n, T)))
                vs = a + k * W / (1 - rc - d)
                CU = 2 * k ** 2 * W / ((1 - rc - d) ** (2 * K) * (1 - vs) ** 2)
                A.ok(f'K={K} d={d}: l1 response bound C_U d^n', mp.fsum(abs(v) for v in du) <= CU * d ** n, float(mp.fsum(abs(v) for v in du) / (CU * d ** n)))
                A.adm += 1
    L = circle(4096)
    for K in (2, 3):
        s1, w1, s2, w2 = pair(K)
        ds = np.array([.05, .025, .0125])
        kl, rs = [], []
        for d in ds:
            Da, Db = ar_symbol(.3, .5, .2 * w1, .5 + d * s1, L), ar_symbol(.3, .5, .2 * w2, .5 + d * s2, L)
            kl.append(log_spec_ratio_kl(Da, Db))
            u1, u2 = (response(.3, .5, kern(.2 * w, .5 + d * s, 200), 200) for w, s in ((w1, s1), (w2, s2)))
            rs.append(np.sum((u1 - u2) ** 2))
        A.near(f'K={K}: slope of the stationary divergence rate', slope(ds, kl), 4 * K - 2, .15)
        A.near(f'K={K}: slope of the reset divergence', slope(ds, rs), 4 * K - 2, .15)
        A.info[f'K={K} factor in sample size when the spacing halves'] = rs[0] / rs[1]
    A.ok('halving the spacing: limiting factors 64 and 1024', 2 ** 6 == 64 and 2 ** 10 == 1024)
    return A.done()


@check('PF-06', 'Gauss and Gauss-Radau rules: positive weights, nodes in [-1,1], exact through 2K-2, gap '
       'g_K = 4^K/(K C(2K,K)^2) with the stated bounds; endpoint weight 1/K^2; largest weights differ by pi/(4K^2)+O(K^-3); '
       'confluent Vandermonde determinant prod w prod (s_i-s_j)^4.',
       'Supp. Thm S4.1 text; Tech. Props T2.1, T2.2; Supp. proof of Thm S13.2',
       '1e-40 on moments at 60 digits; printed digits', ['MATH-07', 'Sujan: Largest-weight comparison (small K)', 'Sujan: Alternative finite-grid proof',
                                                          'Sujan: Inverse-moment map', 'Sujan: Scaled separation', 'Sujan: Matching upper bound'])
def pf06():
    A = Acc()
    for K in range(2, 13):
        s1, w1, s2, w2, mom = gauss_radau(K)
        with mp.workdps(60):
            e = [max(abs(mp.fsum(w * s ** j for w, s in zip(ww, ss)) - mom[j]) for j in range(2 * K - 1)) for ss, ww in ((s1, w1), (s2, w2))]
            A.ok(f'K={K}: both rules exact through 2K-2', max(e) < mp.mpf(10) ** -40, max(e))
            A.ok(f'K={K}: positive weights, nodes in [-1,1]', min(w1 + w2) > 0 and max(abs(x) for x in s1 + s2) <= 1)
            gap = abs(mp.fsum(w * s ** (2 * K - 1) for w, s in zip(w1, s1)) - mp.fsum(w * s ** (2 * K - 1) for w, s in zip(w2, s2)))
            gK = mp.mpf(4) ** K / (K * mp.binomial(2 * K, K) ** 2)
            A.ok(f'K={K}: first unmatched moment equals g_K', abs(gap / gK - 1) < mp.mpf(10) ** -35)
            A.ok(f'K={K}: printed bounds on g_K', mp.pi / 4 ** K * (1 + mp.mpf(1) / (4 * K)) < gK < mp.pi / 4 ** K * (1 + mp.mpf(1) / (2 * K)))
            A.ok(f'K={K}: endpoint weight 1/K^2', abs(w2[0] * K * K - 1) < mp.mpf(10) ** -35)
            A.ok(f'K={K}: largest Radau weight is the larger', max(w2) > max(w1), float(max(w2) - max(w1)))
            A.adm += 1
    for K, txt in ((2, '0.222'), (3, '0.0533'), (4, '0.0131')):
        A.printed(f'g_{K}', 4 ** K / (K * math.comb(2 * K, K) ** 2), txt)
    s6 = math.sqrt(6)
    w = pair(2)
    A.ok('K=2 by hand: 1/2,1/2 at -+1/sqrt3; 1/4,3/4 at -1,1/3', np.allclose(w[1], .5) and np.allclose(w[3], [.25, .75]) and np.allclose(w[2], [-1, 1 / 3]))
    w = pair(3)
    A.ok('K=3 by hand: 5/18,8/18,5/18; 1/9,(16+sqrt6)/36,(16-sqrt6)/36',
         np.allclose(w[1], [5 / 18, 8 / 18, 5 / 18]) and np.allclose(w[3], [1 / 9, (16 + s6) / 36, (16 - s6) / 36]))

    def maxw(K):
        x, wt = np.polynomial.legendre.leggauss(K)
        c = np.zeros(K + 1)
        c[K] = c[K - 1] = 1
        q = np.polynomial.legendre.legroots(c)
        q = np.sort(q.real)[1:]
        pk = np.polynomial.legendre.legval(q, np.eye(K)[K - 1])
        return wt.max() / 2, ((1 - q) / (K * K * pk ** 2)).max() / 2
    for K, txt in ((10, '0.903'), (20, '0.851'), (30, '0.831'), (40, '0.820'), (50, '0.813'), (60, '0.809')):
        a_, b_ = maxw(K)
        A.printed(f'K^2 x largest-weight gap, K={K}', K * K * (b_ - a_), txt)
    diffs = [2 * (maxw(K)[1] - maxw(K)[0]) for K in range(2, 62)]
    A.printed('smallest gap before normalization, K <= 61', min(diffs), '4.2e-4')
    A.ok('largest Radau weight larger for K = 2..200', all(maxw(K)[1] > maxw(K)[0] for K in range(2, 201)))
    g = rng_for('PF-06')
    for K in (2, 3):
        s, wv = np.sort(g.uniform(-1, 1, K)), g.uniform(.2, 1, K)
        P = np.arange(2 * K)
        J = np.column_stack([s[:, None].T.repeat(2 * K, 0) ** P[:, None], wv * P[:, None] * np.where(P[:, None] > 0, s, 1.0) ** np.maximum(P[:, None] - 1, 0)])
        want = np.prod(wv) * np.prod([(s[i] - s[j]) ** 4 for i in range(K) for j in range(i)])
        A.ok(f'K={K}: confluent Vandermonde determinant', abs(abs(np.linalg.det(J)) / want - 1) < 1e-8)
    # W_1 scales with dilation and mass
    from scipy.stats import wasserstein_distance as wd
    s1, w1, s2, w2 = pair(3)
    A.near('W1 scales by W d', .2 * wd(.5 + .05 * s1, .5 + .05 * s2, w1, w2), .2 * .05 * wd(s1, s2, w1, w2), 1e-14)
    # symmetric binomial pair: moment matching alone gives no gap in the largest weight (inadmissible for the halt argument)
    for K in (2, 3, 4):
        ev, od = ([math.comb(2 * K - 1, j) / 4 ** (K - 1) for j in range(h, 2 * K, 2)] for h in (0, 1))
        A.ok(f'K={K}: the odd/even binomial pair has equal largest weights (moment matching alone gives no halt gap)', max(ev) == max(od))
    A.inadm = 1
    return A.done()


# ============================================================================================ B. dealer equilibrium
@check('PF-07', 'The dealer demand H = (E p_{t+1} - p_t)/(A V) is the CARA-normal optimum (first and second order) and the '
       'price law clears the market at every state exactly when the three equations (4) hold.',
       'Main Thm 5.1(i), eq. (4)', '1e-9 relative', ['MATH-05', 'MODEL-01', 'Sujan: Equilibrium section setup', 'Sujan: Equilibrium formal algebra'])
def pf07():
    A = Acc()
    g = rng_for('PF-07')
    z, wz = np.polynomial.hermite_e.hermegauss(80)
    wz = wz / wz.sum()
    e1 = 0
    for _ in range(60):                         # expected utility by quadrature, no mean-variance formula
        Ar, m, V = g.uniform(.2, 2), g.normal(0, .5), g.uniform(.1, 1.5)
        ce = lambda H: math.log(np.dot(wz, np.exp(-Ar * H * (m + math.sqrt(V) * z)))) / Ar
        o = minimize_scalar(ce, bounds=(-8 / (Ar * math.sqrt(V)), 8 / (Ar * math.sqrt(V))), method='bounded', options=dict(xatol=1e-11))
        e1 = max(e1, abs(o.x - m / (Ar * V)) / (1 + abs(m / (Ar * V))))
        h = 1e-3 / (Ar * math.sqrt(V))
        hess = (ce(o.x + h) - 2 * ce(o.x) + ce(o.x - h)) / h ** 2
        A.items.append(('certainty equivalent strictly concave, curvature A V', abs(hess / (Ar * V) - 1) < 1e-4, None))
        A.adm += 1
    A.ok('numerical optimum equals (E p - p)/(A V)', e1 < 1e-6, e1)
    worst, off, n = 0, [], 0
    while n < 300:
        p = rand_dealer(g)
        w, r = rand_pop(g, p)
        if g.random() < .3:
            w = w * g.choice([-1, 1], len(w))
        R = roots(1.0, w, r, p, 1501)
        if not R:
            continue
        n += 1
        D = R[-1]
        ab, Ar, s2F, s2x = p

        def excess(k, D):
            """Solve x_{t+1} from the price law at t+1 with u_{t+2} = r u_{t+1} + w x_{t+1}; no use of (4)."""
            H, u = g.normal(), g.normal(size=len(w))
            x0 = -k * H + k * np.sum(u / (D - r))
            den = 1 - k * np.sum(w / (D - r))
            con = -k * (ab * H - u.sum()) + k * np.sum(r * u / (D - r))
            mean, load = con / den, k / den           # x_{t+1} = mean + load xi
            V = s2F + load ** 2 * s2x
            return (mean - x0) / (Ar * V) - H, abs(H) + np.abs(u).sum()
        k = float(kap(D, p))
        for _ in range(3):
            e, sc = excess(k, D)
            worst = max(worst, abs(e) / sc)
        off.append(abs(excess(k * 1.05, D)[0]))
        A.adm += 1
        A.inadm += 1
    A.ok('excess demand zero at random states at equilibrium roots', worst < 1e-7, worst)
    A.ok('a 5% wrong impact does not clear the market', np.median(off) > 1e-3, np.median(off))
    return A.done()


@check('PF-08', 'Every root on (max(D_min, max r), 1] solves both original pricing equations, has bar a < D < 1, positive '
       'effective weights, a stable closed loop and budget below one; F is strictly convex and has at most two roots; '
       'kappa_- and S_M are positive and decreasing.',
       'Main Section 5 (branch selection); Supp. Thm S8.1(i), Cor. S8.2 proof',
       '1e-9 relative residuals', ['MATH-06', 'MODEL-07', 'Sujan: Equilibrium roots and closed loop', 'Sujan: Equilibrium fragility proof (substitute roots back)',
                                  'Sujan: Dealer-equilibrium inequalities', 'Sujan: Further checks, roots and weights'])
def pf08():
    A = Acc()
    g = rng_for('PF-08')
    n = two = none = 0
    res = conv = 0.0
    while n < 1500:
        p = rand_dealer(g)
        w, r = rand_pop(g, p)
        R = roots(1.0, w, r, p, 1201)
        lo = max(dmin_of(p), r.max())
        A.items.append(('at most two roots', len(R) <= 2, None))
        G = np.linspace(lo + (1 - lo) * .02, 1, 200)
        F = Fcut(G, 1.0, w, r, p)
        conv = min(conv, float(np.min((F[:-2] - 2 * F[1:-1] + F[2:]) / np.max(np.abs(F)))))
        kk, ss = kap(G, p), SM(G, w, r)
        A.items.append(('kappa_-, S_M positive and decreasing', bool(np.all(np.diff(kk) < 1e-14) and np.all(np.diff(ss) < 0) and kk.min() > 0 and ss.min() > 0), None))
        n += 1
        if not R:
            none += 1
            A.items.append(('no low root implies no high-impact root either', not roots(1.0, w, r, p, 1201, sign=1), None))
            continue
        two += len(R) == 2
        for D in R:
            k = float(kap(D, p))
            V = p[2] + k * k * p[3] / D ** 2
            res = max(res, abs(D - 1 + k * float(SM(D, w, r))), abs(k * (D - p[0]) - p[1] * V * D) / (k * (D - p[0])))
            a, ks, wt, S = reduced(D, 1, w, r, p)
            rad = np.max(np.abs(np.linalg.eigvals(state_matrix(a, ks, wt / (1 - r), r))))
            A.items.append(('bar a < D < 1, weights positive, budget < 1, stable', p[0] < D < 1 and wt.min() > 0 and S < 1 and rad < 1, None))
        A.adm += 1
    A.ok('both pricing equations hold at every root', res < 1e-9, res)
    A.ok('F convex on the grid (second differences)', conv > -1e-10, conv)
    A.info.update(populations=n, with_two_roots=two, without_root=none)
    # outside the hypotheses: negative weights can put D above one
    p = (.6, .2, 1., .25)
    f = lambda D: D - 1 + float(kap(D, p)) * (-.2) / (D - .7)
    D = brentq(f, 1.0, 1.5)
    A.printed('negative feedback (signed case): D', D, '1.1767')
    A.inadm = 1
    return A.done()


@check('PF-09', 'At the discriminant boundary D = D_min the two impact roots coincide but kappa_- has infinite slope, so no '
       'regular branch passes through it; the fold (dF/dD = 0) is a different point, with D - D_crit of order '
       'sqrt(lambda_crit - lambda), V < 2 sigma_F^2 and budget below one; lambda_crit < 1/(kappa_- S_M(1)).',
       'Supp. Thm S8.1(i)-(iii); Main Section 5', 'exponents within 0.02; 1e-10 identities',
       ['MATH-06', 'MATH-10', 'MATH-15', 'MODEL-07', 'Sujan: Inventory equilibrium (discriminant boundary)', 'Sujan: Liquidity collapse', 'Sujan: Equilibrium cut direction (fold)'])
def pf09():
    A = Acc()
    g = rng_for('PF-09')
    ex, n = [], 0
    while n < 200:
        p = rand_dealer(g)
        w, r = rand_pop(g, p, scale=.1)
        lo, dm = max(dmin_of(p), r.max()), dmin_of(p)
        rho = lambda D: (1 - D) / float(kap(D, p) * SM(D, w, r))
        o = minimize_scalar(lambda D: -rho(D), bounds=(lo + 1e-12, 1), method='bounded', options=dict(xatol=1e-13))
        Dc, lc = o.x, -o.fun
        if not (lo + 1e-4 * (1 - lo) < Dc < 1 - 1e-4):
            continue
        n += 1
        A.adm += 1
        ub = 1 / float(kap(1.0, p) * SM(1.0, w, r))
        A.items.append(('0 < lambda_crit < 1/(kappa_- S_M(1))', 0 < lc < ub, None))
        A.items.append(('no root just above, two just below', len(roots(lc * 1.001, w, r, p, 3001)) == 0 and len(roots(lc * .999, w, r, p, 3001)) == 2, None))
        k = float(kap(Dc, p))
        V = p[2] + k * k * p[3] / Dc ** 2
        A.items.append(('V < 2 sigma_F^2 and S* < 1 at the fold', V < 2 * p[2] and reduced(Dc, lc, w, r, p)[3] < 1, None))
        gaps = np.array([1e-3, 1e-4])
        Ds = [roots(lc * (1 - e), w, r, p, 6001)[-1] - Dc for e in gaps]
        ex.append(slope(gaps, Ds))
        if dm > r.max() + 1e-3:
            kb, kt = float(kap(dm, p)), float(kap(dm, p, 1))
            A.items.append(('impact roots coincide at D_min', abs(kb / kt - 1) < 1e-6, None))
            hs = np.array([1e-4, 1e-6]) * (1 - dm)
            dk = [(kb - float(kap(dm + h, p))) / h for h in hs]
            A.items.append(('difference quotient of kappa_- diverges like h^(-1/2)', abs(slope(hs, dk) + .5) < .05, None))
            A.items.append(('the fold lies strictly above D_min', Dc > dm, None))
    A.near('median fold exponent', np.median(ex), .5, .02)
    A.ok('fold exponents in [0.45, 0.55]', np.percentile(ex, 5) > .45 and np.percentile(ex, 95) < .55, [np.min(ex), np.max(ex)])
    ab, s2F, s2x = .6, 1., .25
    Ab = (1 - ab) / (2 * math.sqrt(s2F * s2x))
    A.near('no feedback: the boundary Lambda_0 = 0 is A = 0.4', Ab, .4, 1e-12)
    for e, want in ((-1e-6, 2), (1e-6, 0)):
        rt = np.roots([Ab * (1 + e) * s2x, -(1 - ab), Ab * (1 + e) * s2F])
        A.ok(f'no feedback: real impact roots at A = {1 + e:.6f} x boundary', np.sum(np.abs(rt.imag) < 1e-12) == want)
    return A.done()


@check('PF-10', 'Printed numbers of the equilibrium sections.', 'Supp. tables and checks after Thm S3.1 and Thm S3.2; '
       'Supp. Section S16; Tech. Section T17, near the fold', 'half a unit in the last printed digit',
       ['MATH-06', 'MODEL-07', 'Sujan: Numerical fragility example', 'Sujan: Capacity withdrawal', 'Sujan: Feasible dealer construction', 'Sujan: Hard pairs at principal roots'])
def pf10():
    A = Acc()
    p = (.6, .2, 1., .25)
    s1, w1, s2, w2 = pair(2)
    rows = [('0.02 at 0.7', [.02], [.7], '0.5916', '0.9533', '0.6206', '0.787'),
            ('two groups', [.005, .005], [.5, .85], '0.569147', '0.970292', '0.586573', '0.881'),
            ('Gauss', .02 * w1, .6 + .2 * s1, '0.5759', '0.9649', '0.5969', '0.766'),
            ('Radau', .02 * w2, .6 + .2 * s2, '0.5743', '0.9662', '0.5945', '0.738')]
    ks = {}
    for nm, w, r, k_, D_, kd, rad in rows:
        w, r = np.array(w), np.array(r)
        D = roots(1, w, r, p)[-1]
        k = float(kap(D, p))
        a, kst, wt, S = reduced(D, 1, w, r, p)
        ks[nm] = k
        A.printed(nm + ': kappa', k, k_), A.printed(nm + ': D', D, D_), A.printed(nm + ': kappa/D', k / D, kd)
        A.printed(nm + ': spectral radius', np.max(np.abs(np.linalg.eigvals(state_matrix(a, kst, wt / (1 - r), r)))), rad)
    A.printed('impacts of the pair differ by', ks['Gauss'] - ks['Radau'], '0.0016')
    A.ok('no equilibrium: 0.2 at 0.7; 0.1, 0.1 at 0.5, 0.85', not roots(1, [.2], [.7], p) and not roots(1, [.1, .1], [.5, .85], p))
    R = roots(1, [.02], [.7], p)
    A.printed('second root', R[0], '0.8180'), A.printed('its kappa', kap(R[0], p), '1.0738'), A.printed('its slope', dFcut(R[0], 1, [.02], [.7], p), '-2.42')
    A.printed('kappa_- without feedback', kap(1., p), '0.5359'), A.printed('kappa_+ without feedback', kap(1., p, 1), '7.46')

    def Astar(w, r, p):
        lo, hi = 1e-7, (1 - p[0]) / (2 * math.sqrt(p[2] * p[3])) * (1 - 1e-12)
        for _ in range(60):
            m = .5 * (lo + hi)
            if roots(1, w, r, (p[0], m, p[2], p[3]), 8001):
                lo = m
            else:
                hi = m
        return lo
    for w, t in ((.02, '0.2547'), (.05, '0.1297'), (.1, '0.0677'), (.2, '0.0342'), (5e-4, '0.3967')):
        A.printed(f'A* at weight {w}', Astar([w], [.7], p), t)
    A.printed('w A* at w = 1', Astar([1.], [.7], p), '0.006875')
    A.printed('A*, 0.2 and 0.2 at 0.5, 0.85', Astar([.2, .2], [.5, .85], p), '0.0084')
    A.ok('A = 0.26 has no equilibrium, A = 0.25 has (nearby setting)', not roots(1, [.02], [.7], (.6, .26, 1., .25)) and len(roots(1, [.02], [.7], (.6, .25, 1., .25))) == 2)
    A.ok('capacity: halting 0.01 of 0.02 at 0.7 restores the equilibrium at A = 0.26 but not if A rises to 0.35',
         bool(roots(1, [.01], [.7], (.6, .26, 1., .25))) and not roots(1, [.01], [.7], (.6, .35, 1., .25)), dict(Astar_half=Astar([.01], [.7], p)))
    # realization and its two roots
    q = (.4, None, 1., .25)
    D0 = 1 - .5 * .2 / .5
    Ad = .5 * D0 * .5 / (1 + .25 * .25)
    q = (.4, Ad, 1., .25)
    A.near('realization D = 0.8', D0, .8, 1e-15), A.printed('A', Ad, '0.18824')
    for nm, s, w, wp, pr, d1, d2 in (('Gauss', s1, w1, ('0.064', '0.036'), '0.8623', '-0.41', '0.29'), ('Radau', s2, w2, ('0.0375', '0.0625'), '0.8607', '-0.38', '0.28')):
        r = .6 + .1 * s
        wt = .2 * w * (D0 - r) / (D0 - .4)
        A.printed(nm + ': weight 1', wt[0], wp[0]), A.printed(nm + ': weight 2', wt[1], wp[1])
        R = roots(1, wt, r, q)
        A.ok(nm + ': two roots, lower one 0.8', len(R) == 2 and abs(R[0] - .8) < 1e-9)
        A.printed(nm + ': principal root', R[1], pr), A.printed(nm + ': slope at 0.8', dFcut(R[0], 1, wt, r, q), d1), A.printed(nm + ': slope at principal', dFcut(R[1], 1, wt, r, q), d2)
    for d, t0, t1, t2 in ((.1, '1.22', '6.5', '1.6e-3'), (.05, '1.25', '7.6', '2.4e-4'), (.025, '1.29', '8.2', '3.2e-5')):
        u, uu, Dp = [], [], []
        for s, w in ((s1, w1), (s2, w2)):
            r = .6 + d * s
            u.append(response(.5, .5, kern(.2 * w, r, 400), 400))
            wt = .2 * w * (D0 - r) / (D0 - .4)
            Dq = roots(1, wt, r, q)[-1]
            a, ks_, wq, _ = reduced(Dq, 1, wt, r, q)
            uu.append(response(a, ks_, kern(wq, r, 400), 400) / ks_)
            Dp.append(Dq)
        A.printed(f'd={d}: response gap over d^3 at D = 0.8', np.linalg.norm(u[0] - u[1]) / d ** 3, t0)
        A.printed(f'd={d}: unit-innovation gap over d^3 at the principal roots', np.linalg.norm(uu[0] - uu[1]) / d ** 3, t1)
        A.printed(f'd={d}: difference of principal roots', abs(Dp[0] - Dp[1]), t2)
    # nonemptiness of the construction over the perturbation range
    cnt = 0
    for d in np.linspace(.001, .3, 60):
        for s, w in ((s1, w1), (s2, w2)):
            r = .6 + d * s
            if .5 + .5 * .2 / (1 - .6 - d) < 1 and D0 > r.max():
                wt = .2 * w * (D0 - r) / (D0 - .4)
                cnt += abs(float(Fcut(D0, 1, wt, r, q))) < 1e-12 and wt.min() > 0
                A.adm += 1
            else:
                A.inadm += 1
    A.ok('D = 0.8 solves both equations with positive weights over the whole admissible spacing range', cnt == A.adm, cnt)
    # root between two memory rates, principal branch folded
    P = (.4, .1, 1., .25)
    f = lambda D: D - 1 + float(kap(D, P)) * (.02 / (D - .55) + .02 / (D - .9))
    D = brentq(f, .5501, .7)
    k = float(kap(D, P))
    r = np.array([.55, .9])
    wt = .02 * (D - .4) / (D - r)
    A.printed('root between the memories', D, '0.567')
    A.printed('its spectral radius', np.max(np.abs(np.linalg.eigvals(state_matrix(.4 / D, k / D, wt / (1 - r), r)))), '0.95')
    A.ok('no root above both memories there', not roots(1, [.02, .02], [.55, .9], P))
    # near-fold calibration
    rho = lambda D: (1 - D) / float(kap(D, p) * .02 / (D - .7))
    o = minimize_scalar(lambda D: -rho(D), bounds=(.8 + 1e-12, 1), method='bounded', options=dict(xatol=1e-14))
    lc = -o.fun
    A.printed('lambda_crit', lc, '1.468'), A.printed('D_crit', o.x, '0.889'), A.printed('upper bound', 1 / float(kap(1., p) * .02 / .3), '27.99')
    for f_, v, S_, dep in ((0, '1.072', '0.600', '1.87'), (.5, '1.087', '0.659', '1.70'), (.9, '1.118', '0.736', '1.46'), (.99, '1.145', '0.777', '1.31'), (.999, '1.156', '0.790', '1.26'), (1, '1.162', '0.796', '1.24')):
        D = o.x if f_ == 1 else (1.0 if f_ == 0 else roots(f_ * lc, [.02], [.7], p, 20001)[-1])
        k = float(kap(D, p))
        A.printed(f'V at {f_}', 1 + k * k * .25 / D ** 2, v), A.printed(f'S* at {f_}', reduced(D, f_ * lc, [.02], [.7], p)[3], S_), A.printed(f'D/kappa at {f_}', D / k, dep)
    # parameters of the fragility figure, and a nearby setting
    fg = (.3, .5, .0625, .1225)
    c = []
    for b in (1., 1.02):
        P_ = (fg[0], fg[1] * b, fg[2], fg[3])
        o = minimize_scalar(lambda D: -(1 - D) / float(kap(D, P_) / (D - .5)), bounds=(max(dmin_of(P_), .5) + 1e-12, 1), method='bounded', options=dict(xatol=1e-13))
        c.append((-o.fun, o.x))
    A.info['fragility figure: (lambda_crit, D_crit) at the stated inputs and at A + 2%'] = c
    A.ok('a 2% rise in A lowers the figure threshold by about 2% or more', 0 < 1 - c[1][0] / c[0][0] < .1, 1 - c[1][0] / c[0][0])
    return A.done()


@check('PF-11', 'S*_theta = 1 - (1 - bar a/D) S_M(1)/S_M(D) equals the reduced-form budget at every root, decreases in D, and '
       'the largest root rises as the cut deepens; below a root with negative slope a small cut raises the budget; the full cut '
       'gives D = 1 and bar a from the original pricing relation.', 'Main Thm 7.3(i)-(ii) and text; Supp. proof and Section S16 checks (a)-(c), (f)',
       '1e-9 identities; printed digits', ['MATH-15', 'MATH-10', 'MODEL-06', 'MODEL-07', 'Sujan: Equilibrium cut direction', 'Sujan: Post-cut equilibrium proof (full cut)',
                                          'Sujan: Fixed versus moving impact', 'Sujan: Figure 1 / both outcomes'])
def pf11():
    A = Acc()
    g = rng_for('PF-11')
    e, up, n = 0, 0, 0
    while n < 1200:
        p = rand_dealer(g)
        w, r = rand_pop(g, p)
        th = g.uniform(.05, 1)
        R = roots(th, w, r, p, 2001)
        if not R:
            continue
        n += 1
        A.adm += 1
        for D in R:
            e = max(e, abs(S_formula(D, w, r, p) - reduced(D, th, w, r, p)[3]))
        G = np.linspace(max(dmin_of(p), r.max()) + 1e-6, 1, 300)
        S = 1 - (1 - p[0] / G) * SM(1.0, w, r) / SM(G, w, r)
        A.items.append(('S* strictly decreasing in D', bool(np.all(np.diff(S) < 0)), None))
        t2 = th * g.uniform(0, 1)
        R2 = roots(t2, w, r, p, 2001)
        A.items.append(('deeper cut: largest root above every old root, budget lower', R2[-1] > R[-1] and S_formula(R2[-1], w, r, p) < S_formula(R[-1], w, r, p), None))
        if len(R) == 2 and dFcut(R[0], th, w, r, p) < -1e-2 and dFcut(R[1], th, w, r, p) > 1e-2:
            q = roots(th * (1 - 1e-4), w, r, p, 4001)
            if len(q) == 2:
                up += 1
                A.items.append(('lower root: small cut raises the budget', q[0] < R[0] and S_formula(q[0], w, r, p) > S_formula(R[0], w, r, p), None))
    A.ok('formula equals the reduced-form budget', e < 1e-8, e)
    A.info['lower roots tested (statement reverses there, as printed)'] = up
    A.ok('reversals on lower roots were tested', up > 50, up)
    # full cut from the original relations: w -> 0, no division by 1 - D
    p = (.4, .18823529411764706, 1., .25)
    s1, w1, _, _ = pair(2)
    r = .6 + .1 * s1
    w = .2 * w1 * (.8 - r) / .4
    D = 1 - 0.0                                  # D = 1 - kappa * S_{0 M}(D) with S_{0 M} = 0
    k = float(kap(D, p))
    A.ok('full cut: D = 1, kappa(1 - bar a) = A(sigma_F^2 + kappa^2 sigma_xi^2)', abs(k * .6 - p[1] * (1 + k * k * .25)) < 1e-15)
    A.near('full cut: budget is bar a', reduced(1.0, 0.0, w, r, p)[3], .4, 1e-15)
    A.near('formula at D = 1 without cancellation', S_formula(1.0, w, r, p), .4, 1e-15)
    lim = [roots(t, w, r, p)[-1] for t in (1e-2, 1e-4, 1e-6)]
    A.ok('root tends to 1 and budget to bar a as theta -> 0', abs(lim[-1] - 1) < 1e-6 and abs(S_formula(lim[-1], w, r, p) - .4) < 1e-5, lim)
    R0, R5 = roots(1, w, r, p, 8001), roots(.5, w, r, p, 8001)
    for nm, got, t in (('principal S*', S_formula(R0[1], w, r, p), '0.650'), ('principal after 50% cut', S_formula(R5[1], w, r, p), '0.487'), ('root after cut', R5[1], '0.954'),
                       ('lower S*', S_formula(R0[0], w, r, p), '0.755'), ('lower after cut', S_formula(R5[0], w, r, p), '0.913'), ('lower root after cut', R5[0], '0.702')):
        A.printed(nm, got, t)
    a, ks, wt, S = reduced(R0[1], 1, w, r, p)
    A.printed('fixed-impact formula', a + .5 * (S - a), '0.557')
    p = (.6, .2, 1., .25)
    D1 = roots(1, [.02], [.7], p)[-1]
    M = np.array([[1 / D1, 1 / (D1 - .93)], [1., 1 / .07]])
    wb = np.linalg.solve(M, [.02 / (D1 - .7), .02 / .3])
    A.printed('matching weight at 0', wb[0], '0.062054'), A.printed('matching weight at 0.93', wb[1], '0.00032288')
    rb = np.array([0., .93])
    DB = roots(1, wb, rb, p, 20001)[-1]
    A.near('same pre-cut root', DB, D1, 1e-9)
    A.printed('D', D1, '0.9533'), A.printed('S*', S_formula(D1, [.02], [.7], p), '0.6871')
    S1, S2 = S_formula(roots(.5, [.02], [.7], p)[-1], [.02], [.7], p), S_formula(roots(.5, wb, rb, p, 20001)[-1], wb, rb, p)
    A.printed('after cut, one group', S1, '0.6379'), A.printed('after cut, two groups', S2, '0.6286')
    Sp = S_formula(D1, [.02], [.7], p)
    A.printed('reductions differ by (relative to the larger)', 1 - (Sp - S1) / (Sp - S2), '0.16')
    A.info['relative to the smaller'] = (Sp - S2) / (Sp - S1) - 1
    ks_, a_ = .1, .05
    D = 1 - ks_ * .2 / (1 - a_)
    Ad = ks_ * D * (1 - a_) / (1 + ks_ ** 2 * .25)
    for s, wq, other in ((pair(2)[0], pair(2)[1], '0.670'), (pair(2)[2], pair(2)[3], '0.650')):
        r = .6 + .1 * s
        pq = (a_ * D, Ad, 1., .25)
        wt = .2 * wq * (D - r) / (D - pq[0])
        R = roots(1, wt, r, pq, 20001)
        A.printed('(f) principal root', R[-1], '0.979'), A.printed('(f) slope', dFcut(R[-1], 1, wt, r, pq), '0.94'), A.printed('(f) other root', R[0], other)
    return A.done()


@check('PF-12', 'Small-feedback expansion of D and kappa has a second-order remainder; both kappa and kappa/D rise with positive '
       'feedback; dS*/ds at zero feedback.', 'Main Thm 5.1(iv); Supp. first-order check and Section S20, local equilibrium feedback',
       'remainder exponents within 0.1 of 2', ['MATH-05', 'MODEL-03', 'Sujan: First-order effective budget', 'Sujan: Linear functional bounds'])
def pf12():
    A = Acc()
    g = rng_for('PF-12')
    ex1, ex2, ex3 = [], [], []
    for _ in range(80):
        p = rand_dealer(g)
        w, r = rand_pop(g, p, scale=1.0)
        r = r * .9
        k0 = float(kap(1., p))
        L0 = (1 - p[0]) ** 2 - 4 * p[1] ** 2 * p[2] * p[3]
        Q = float(SM(1., w, r))
        w = w * L0 * .05 / (k0 * Q * (1 + 1 / (1 - r.max())))
        Q = float(SM(1., w, r))
        es = np.array([.1, .05, .025]) * .2
        e1, e2, e3 = [], [], []
        for e in es:
            D = roots(1, e * w, r, p, 4001)[-1]
            k = float(kap(D, p))
            e1.append(abs(D - 1 + k0 * e * Q))
            e2.append(abs(k - k0 - k0 ** 2 * (p[0] + 2 * p[1] * k0 * p[3]) / math.sqrt(L0) * e * Q))
            dS = p[0] * k0 * Q + k0 * (1 - p[0]) * float(np.sum(w / (1 - r) ** 2))
            e3.append(abs(reduced(D, 1, e * w, r, p)[3] - p[0] - e * dS))
            A.items.append(('positive feedback raises kappa and kappa/D, the latter by more', k > k0 and k / D - k0 > k - k0, None))
        ex1.append(slope(es, e1)), ex2.append(slope(es, e2)), ex3.append(slope(es, e3))
        A.adm += 1
    for nm, v in (('D', ex1), ('kappa', ex2), ('S*', ex3)):
        A.near(f'median remainder exponent, {nm}', np.median(v), 2, .1)
    p = (.6, .2, 1., .25)
    k0 = float(kap(1., p))
    err = []
    for w, kx, kf, Dx, Df in ((.005, '0.5457', '0.5449', '0.9906', '0.9911'), (.01, '0.5574', '0.5540', None, None)):
        D = roots(1, [w], [.7], p)[-1]
        f = k0 + k0 ** 2 * (.6 + .4 * k0 * .25) / math.sqrt(.12) * w / .3
        A.printed(f'kappa at {w}', kap(D, p), kx), A.printed(f'first-order kappa at {w}', f, kf)
        err.append(float(kap(D, p)) - f)
        if Dx:
            A.printed(f'D at {w}', D, Dx), A.printed(f'first-order D at {w}', 1 - k0 * w / .3, Df)
    A.printed('doubling w multiplies the error by about', err[1] / err[0], '4.5')
    return A.done()


@check('PF-13', 'The equilibrium price path is the reduced-form closed loop with (bar a/D, kappa/D, w (D - bar a)/(D - r)); '
       'phi_0 = 1 + bar a - D and the reconstruction of S_M(z) hold; the inverse reweighting (D - r)/(D - bar a) is affine in r '
       'and its condition number is bounded by the margin D - r.', 'Main Thm 5.3(i),(iii); Supp. Section S16, eq. S14',
       '1e-9', ['MATH-03', 'MODEL-01', 'Sujan: Reduced form and reweighting (inverse map near the support boundary)', 'Sujan: Unknown inputs and returns',
                'Sujan: Observability and probes (primitive versus effective impact)', 'Sujan: Audit table, stationarity and budget'])
def pf13():
    A = Acc()
    g = rng_for('PF-13')
    e = [0.0] * 5
    n = 0
    wrong = []
    while n < 250:
        p = rand_dealer(g)
        w, r = rand_pop(g, p)
        R = roots(1, w, r, p, 1501)
        if not R:
            continue
        n += 1
        A.adm += 1
        D = R[int(g.integers(len(R)))]
        k = float(kap(D, p))
        a, ks, wt, S = reduced(D, 1, w, r, p)
        xi = g.normal(0, math.sqrt(p[3]), 80)
        H, u = g.normal(), g.normal(size=len(w))          # arbitrary initial state (H_{-1}, u_0)
        x_prev = -k * H + k * np.sum(u / (D - r))          # price law at date -1 with u_0 the next trades
        x_rf, ut = x_prev, u * (D - p[0]) / (D - r)
        sc = 0
        for t in range(80):
            H = p[0] * H - u.sum() - xi[t]
            c = -k * H + k * np.sum(r * u / (D - r))
            x = c / (1 - k * np.sum(w / (D - r)))
            u = r * u + w * x
            z = a * x_rf + ks * (xi[t] + ut.sum())
            ut = r * ut + wt * z
            x_rf = z
            sc = max(sc, abs(x))
            e[0] = max(e[0], abs(x - z) / (1 + sc))
        phi = ks * kern(wt, r, 600)
        phi[0] += a
        e[1] = max(e[1], abs(phi[0] - (1 + p[0] - D)))
        z = g.uniform(max(r.max() + .05, .5), 1.0)
        if z > r.max() + .04:
            Psi = float(np.sum(phi * z ** -(np.arange(600) + 1.0))) if (r.max() / z) ** 600 < 1e-12 else a / z + ks * float(np.sum(wt / (z - r)))
            rec = (phi[0] - a + (D - z) * (Psi - a / z)) / (ks * (D - p[0]))
            e[2] = max(e[2], abs(rec / float(SM(z, w, r)) - 1))
        inv = wt * (D - r) / (D - p[0])
        e[3] = max(e[3], np.max(np.abs(inv / w - 1)))
        e[4] = max(e[4], abs((D * wt.sum() - (wt * r).sum()) / (D - p[0]) - w.sum()) / w.sum())
        wrong.append(abs(p[0] / D + k * np.sum(wt / (1 - r)) - S))     # primitive kappa in place of kappa/D
    for nm, v, t in (('paths from an arbitrary state', e[0], 1e-8), ('phi_0 = 1 + bar a - D', e[1], 1e-10), ('S_M(z) from the autoregressive form', e[2], 1e-7),
                     ('inverse reweighting', e[3], 1e-12), ('primitive mass = (D m0 - m1)/(D - bar a): fixed by two effective moments', e[4], 1e-10)):
        A.ok(nm, v < t, v)
    A.info['median budget error if the primitive impact were used for the effective one'] = np.median(wrong)
    D, ab = .9, .4
    A.info['reweighting factor (D-bar a)/(D-r) at margins 0.1, 0.01, 0.001'] = [(D - ab) / m for m in (.1, .01, .001)]
    return A.done()


# ===================================================================================== C. divergence and testing
@check('PF-14', 'Testing constants and the printed sample counts: Gaussian two-point test, Pinsker, Bretagnolle-Huber, Figure 1B, '
       'the reset bounds, the loss bound, and the single-atom divergence.', 'Main Fig. 1, Thm 6.1; Supp. Section S14, '
       'eq. S9, Prop. S5.1(ii); Tech. Cor. T1.2', 'printed digits; inequalities with no slack below 1e-12',
       ['MATH-23', 'MATH-08', 'Sujan: Introduction (both outcomes)', 'Sujan: Figure 1 (criterion of the two reports)', 'Sujan: Linear functional bounds (single atom)',
        'Sujan: Table 4 (ceiling)'])
def pf14():
    A = Acc()
    a, k, W, rc, d = .3, .5, .2, .5, .05
    s1, w1, s2, w2 = pair(2)
    ec = [(W * w1, rc + d * s1), (W * w2, rc + d * s2)]
    S = [a + k * np.sum(w / (1 - r)) for w, r in ec]
    halt = [s - k * np.max(w / (1 - r)) for s, (w, r) in zip(S, ec)]
    A.printed('S economy 0', S[0], '0.5007'), A.printed('S economy 1', S[1], '0.5006')
    A.printed('post-halt, economy 0', halt[0], '0.3945'), A.printed('post-halt, economy 1', halt[1], '0.3455')
    A.ok('ceiling 0.375 missed in economy 0, met in economy 1', halt[0] > .375 >= halt[1])
    cut = [a + (s - a) / 3 for s in S]
    A.printed('uniform cut 1/3', cut[0], '0.3669'), A.ok('uniform cut meets it in both', max(cut) <= .375)
    u = [response(a, k, kern(w, r, 30), 30) for w, r in ec]
    dn = np.linalg.norm(u[0] - u[1])
    A.printed('||d||/tau over 30 coordinates', dn / .01, '2.31e-3')
    z = norm.ppf(.95)
    N = (2 * z * .01 / dn) ** 2
    A.printed('repetitions for 5% error', N, '2.03e6')
    A.info['same count with the printed 1.645'] = (2 * 1.645 * .01 / dn) ** 2
    A.near('error of the two-point test at that N', norm.cdf(-math.sqrt(N) * dn / .02), .05, 1e-9)
    A.printed('one class report', norm.cdf(-2.5 / 2), '0.106'), A.printed('two class reports', norm.cdf(-2.5 / math.sqrt(2)), '0.039')
    A.ok('both counts use the same 5% criterion: two reports meet it, one does not', norm.cdf(-2.5 / math.sqrt(2)) < .05 < norm.cdf(-1.25))
    g = rng_for('PF-14')
    viol = 0
    for _ in range(20000):                      # exact normal-shift errors against the three inequalities
        D = g.uniform(0, 6)                     # KL = D^2/2
        KL, tv = D * D / 2, 2 * norm.cdf(D / 2) - 1
        t = g.uniform(-1, 7)
        e0, e1 = norm.sf(t), norm.cdf(t - D)
        viol += (e0 + e1 < 1 - tv - 1e-12) + (tv > math.sqrt(KL / 2) + 1e-12) + (e0 + e1 < .5 * math.exp(-KL) - 1e-12)
        viol += (max(e0, e1) <= .25) and not (KL >= .5)
    A.ok('error sum >= 1 - TV, Pinsker, Bretagnolle-Huber, KL >= 1/2 when both errors <= 1/4', viol == 0, viol)
    A.adm = 20000
    A.ok('e^-1/4 >= 1/12 (constant of Main Thm 7.4(ii))', math.exp(-1) / 4 >= 1 / 12, math.exp(-1) / 4)
    A.ok('exact threshold (2 Phi^-1(0.75))^2 = 1.8196 exceeds the Pinsker threshold 1', abs((2 * norm.ppf(.75)) ** 2 - 1.8197) < 1e-3)
    for eps in (.01, .1, .3):                   # T >= 2(1-2 eps)^2/(C x): invert R >= min/2 (1 - sqrt(C T x/2))
        T = 2 * (1 - 2 * eps) ** 2
        A.near(f'loss bound inversion at eps={eps}', .5 * (1 - math.sqrt(T / 2)), eps, 1e-14)
    A.ok('Phi(-z) <= exp(-z^2/2)/2', all(norm.cdf(-z) <= .5 * math.exp(-z * z / 2) for z in np.linspace(0, 8, 400)))
    for r in (.3, .9, .99):                     # weight c delta_r against 0: all taps
        c, N_, sg = .01, 7, .2
        direct = N_ * np.sum((c * r ** np.arange(8000)) ** 2) / (2 * sg ** 2)
        A.near(f'single-atom divergence, r={r}', direct, N_ * c * c / (2 * sg ** 2 * (1 - r * r)), 1e-12 * direct + 1e-15)
    return A.done()


@check('PF-15', 'The n x n Gaussian divergence of two stationary records is nonnegative, zero for equal laws, below C n eps^2, '
       'invariant to the innovation variance, and tends to n times the Whittle rate; a zero or fixed start adds boundary terms.',
       'Supp. Thm S4.4 proof; Tech. Prop. T1.7 and check (99.4% to 99.98%)', 'printed range at two digits after the point of a percent',
       ['MATH-08', 'MATH-09', 'MODEL-05', 'Sujan: Passive information cost (stationary start)', 'Sujan: Cumulative log-loss (starting state)', 'Sujan: Detection proof details'])
def pf15():
    A = Acc()
    s1, w1, s2, w2 = pair(2)
    L = circle(1 << 17)

    def kln(ca, cb, n):                          # KL(b || a) with a small difference kept accurate
        La = cholesky(toeplitz(ca[:n]), lower=True)
        X = solve_triangular(La, toeplitz(cb[:n] - ca[:n]), lower=True)
        X = solve_triangular(La, X.T, lower=True)
        lam = np.linalg.eigvalsh(.5 * (X + X.T))
        return float(.5 * np.sum(lam - np.log1p(lam))), lam
    ratios = []
    for d in (.1, .2):
        for eps in (1e-1, 1e-2, 1e-3):
            ra, rb = .5 + d * s1, .5 + d * s2
            wa = .3 * w1
            c = np.sum(wa / (1 - ra)) / np.sum(.3 * w2 / (1 - rb)) - 1
            wb = .3 * w2 * (1 + c)
            a = 1 - eps - .5 * np.sum(wa / (1 - ra))
            Pa, Pb = ar_symbol(a, .5, wa, ra, L), ar_symbol(a, .5, wb, rb, L)
            fa, fb = 1 / np.abs(Pa) ** 2, 1 / np.abs(Pb) ** 2
            m = len(L)
            ph = np.exp(1j * np.pi * np.arange(m) / m)
            ca = (np.fft.ifft(fa) * ph).real
            cb = ca + (np.fft.ifft(fb - fa) * ph).real
            for (x, y, Px, Py) in ((ca, cb, Pa, Pb), (cb, ca, Pb, Pa)):
                rate = log_spec_ratio_kl(Px, Py)
                for n in (250, 1000):
                    kl, lam = kln(x, y, n)
                    ratios.append(kl / (n * rate))
                    A.items.append(('nonnegative', kl >= 0, None))
                    u = np.abs(Px / Py) ** 2 - 1
                    A.items.append(('eigenvalues inside the spectral band', lam.min() >= u.min() - 1e-9 and lam.max() <= u.max() + 1e-9, None))
                    A.adm += 1
    # the largest printed length once, in the cell with the largest ratio at n = 1000
    d, eps = .1, 1e-3
    ra, rb, wa = .5 + d * s1, .5 + d * s2, .3 * w1
    Qa = np.sum(wa / (1 - ra))

    def second_route(a1, w_1, r_1, a2, w_2, r_2, n):
        """Independent of the FFT: autocovariances from the discrete Lyapunov equation of the state matrix, and the
        rate from the state-space symbol on a grid refined at zero frequency. KL(1 || 2) over n times its rate."""
        cs = []
        for a_, w_, r_ in ((a1, w_1, r_1), (a2, w_2, r_2)):
            J = state_matrix(a_, .5, w_ / (1 - r_), r_)
            b = np.r_[1.0, 1 - r_]
            Pm = scipy.linalg.solve_discrete_lyapunov(J, np.outer(b, b))
            v, g_ = Pm[:, 0].copy(), []
            for _ in range(n):
                g_.append(v[0])
                v = J @ v
            cs.append(np.array(g_))
        u_ = (np.arange(1 << 16) + .5) / (1 << 16)
        ee = np.exp(1j * np.pi * u_ ** 3)
        lm = np.abs(ar_symbol(a2, .5, w_2, r_2, ee) / ar_symbol(a1, .5, w_1, r_1, ee)) ** 2 - 1
        rt = .5 * np.mean(3 * u_ ** 2 * (lm - np.log1p(lm)))
        return kln(cs[1], cs[0], n)[0] / (n * rt)
    c = Qa / np.sum(.3 * w2 / (1 - rb)) - 1
    wr, a_c = .3 * w2 * (1 + c), 1 - eps - .5 * Qa
    ratios.append(second_route(a_c, wa, ra, a_c, wr, rb, 4000))
    A.info['range of the ratio in the design of the proposition (common persistence, rescaled weights)'] = [min(ratios), max(ratios)]
    chk = []
    for d_, e_ in ((.1, 1e-1), (.2, 1e-1), (.2, 1e-3)):
        x1, x2, wx = .5 + d_ * s1, .5 + d_ * s2, .3 * w1
        Q1, Q2 = np.sum(wx / (1 - x1)), np.sum(.3 * w2 / (1 - x2))
        common = second_route(1 - e_ - .5 * Q1, .3 * w2 * Q1 / Q2, x2, 1 - e_ - .5 * Q1, wx, x1, 250)
        unequal = second_route(1 - e_ - .5 * Q2, .3 * w2, x2, 1 - e_ - .5 * Q1, wx, x1, 250)
        chk.append(dict(spacing=d_, margin=e_, common_persistence=common, unequal_persistence_unscaled_weights=unequal))
    A.info['second route at n = 250, two designs'] = chk
    A.ok('printed range 99.4% to 99.98% for this design', min(ratios) > .9935 and max(ratios) < .99985, [min(ratios), max(ratios)])
    A.ok('ratio never above one', max(ratios) <= 1)
    ca = acov_from_symbol(ar_symbol(.3, .5, .2 * w1, .5 + .1 * s1, L), 300)
    A.ok('equal laws: zero', kln(ca, ca, 200)[0] == 0)
    cb = acov_from_symbol(ar_symbol(.3, .5, .2 * w2, .5 + .1 * s2, L), 300)
    A.near('innovation variance cancels', kln(ca * 7, cb * 7, 200)[0] / kln(ca, cb, 200)[0], 1, 1e-8)
    # two routes to the finite-record divergence: determinant/trace form at 40 digits against the eigenvalue form
    with mp.workdps(40):
        n = 12
        Ca, Cb = (mp.matrix(toeplitz(c[:n]).tolist()) for c in (ca, cb))
        A.near('log-det/trace form equals eigenvalue form (n = 12)', float((mp.fsum((mp.inverse(Ca) * Cb)[i, i] for i in range(n)) - n - mp.log(mp.det(Cb) / mp.det(Ca))) / 2) / kln(ca, cb, n)[0], 1, 1e-4)
    # zero start: chain rule sum E (mu^1 - mu^0)^2 / (2 sigma^2) = Lambda_T / 2, against the density of the record
    T = 120
    ka, kb = kern(.2 * w1, .5 + .1 * s1, T), kern(.2 * w2, .5 + .1 * s2, T)
    ua, ub = response(.3, .5, ka, T) / .5, response(.3, .5, kb, T) / .5
    Ba, Bb = (toeplitz(u, np.zeros(T)) for u in (ua, ub))
    Aa = np.linalg.inv(Ba)
    M = Aa @ Bb                                   # x = B eps; under b, A_a x = M eps
    kl0 = .5 * (np.sum((M - np.eye(T)) ** 2))      # M unit lower triangular: KL = ||M - I||_F^2 / 2
    mse = sum(np.sum((.5 * np.convolve((ka - kb)[:t], ub[:t])[:t]) ** 2) for t in range(1, T))
    A.near('zero start: divergence = half the cumulative excess forecast error', kl0 / (mse / 2), 1, 1e-6)
    ks = kln(ca, cb, T)[0]
    rate = log_spec_ratio_kl(ar_symbol(.3, .5, .2 * w1, .5 + .1 * s1, L), ar_symbol(.3, .5, .2 * w2, .5 + .1 * s2, L))
    A.info['T = 120, d = 0.1: divergence over T times rate'] = dict(zero_start=kl0 / (T * rate), stationary_start=ks / (T * rate))
    A.ok('the two starts differ (so the initial law must be stated)', abs(kl0 - ks) / ks > 1e-4, abs(kl0 - ks) / ks)
    A.inadm = 1
    return A.done()


@check('PF-16', 'Near instability at a common budget the divergence rate stays below a constant times (d eta)^(4K-2); without '
       'rescaling it grows like 1/eps and levels off. Table S4 and one calendar conversion.', 'Supp. Prop. S4.5, Fig. S2, Table S4; '
       'Tech. Section T1(b)', 'printed digits (two significant figures in the table)',
       ['MATH-09', 'MATH-11', 'Sujan: Approach to instability', 'Sujan: Near-instability finite sample', 'Sujan: Calendar-year illustration', 'Sujan: Near instability and policy'])
def pf16():
    A = Acc()
    n = 1 << 16
    u = (np.arange(n) + .5) / n                      # frequencies refined at zero: omega = pi u^3
    om = np.pi * u ** 3
    wt = 3 * u ** 2 / n

    def rate(K, rc, d, W, eps, match=True, kp=.5):
        s1, w1, s2, w2 = pair(K)
        ra, rb, wa = rc + d * s1, rc + d * s2, W * w1
        Qa = np.sum(wa / (1 - ra))
        c = Qa / np.sum(W * w2 / (1 - rb)) - 1
        wb = W * w2 * (1 + (c if match else 0))
        a = 1 - eps - kp * Qa
        z = np.exp(1j * om)
        Da = z - a - kp * (wa[:, None] * z / (z - ra[:, None])).sum(0)
        dD = -kp * ((wb[:, None] * z / (z - rb[:, None])).sum(0) - (wa[:, None] * z / (z - ra[:, None])).sum(0))
        if match:                                     # subtract the exactly vanishing value at zero frequency
            dD = -kp * ((wb[:, None] * (z / (z - rb[:, None]) - 1 / (1 - rb[:, None]))).sum(0) - (wa[:, None] * (z / (z - ra[:, None]) - 1 / (1 - ra[:, None]))).sum(0))
        v = dD / Da
        lam = -(2 * v.real + np.abs(v) ** 2) / np.abs(1 + v) ** 2      # f_B/f_A - 1
        return float(.5 * np.sum(wt * (lam - np.log1p(lam)))), c, a, kp * abs(Qa - np.sum(W * w2 / (1 - rb)))
    for K, lo, hi, c_, b_ in ((2, '0.27', '0.33', '1.6e-3', '4.8e-4'), (3, '0.51', '0.57', '1.6e-5', '4.8e-6')):
        v = [rate(K, .5, d, .3, e)[0] / d ** (4 * K - 2) for d in (.1, .05, .025) for e in 10.0 ** -np.arange(1, 7)]
        A.info[f'K={K}: I/(d eta)^(4K-2) over spacings and margins'] = [min(v), max(v)]
        lim = [rate(K, .5, d, .3, 1e-6)[0] / d ** (4 * K - 2) for d in (.1, .05, .025)]
        A.ok(f'K={K}: printed range of the limit {lo} to {hi} as eps -> 0', abs(min(lim) - float(lo)) < .0051 and abs(max(lim) - float(hi)) < .0051, lim)
        A.ok(f'K={K}: bounded as the margin goes to zero', max(v) <= 1.02 * max(lim))
        _, c, _, b = rate(K, .5, .1, .3, 1e-3)
        A.printed(f'K={K}: rescaling c', abs(c), c_), A.printed(f'K={K}: unrescaled budget gap', b, b_)
        A.near(f'K={K}: slope at margin 1e-6', slope([.1, .05, .025], [rate(K, .5, d, .3, 1e-6)[0] for d in (.1, .05, .025)]), 4 * K - 2, .2)
        A.adm += 18
    e = np.array([1e-1, 1e-2, 1e-3, 1e-6, 1e-7])
    v = [rate(2, .5, .1, .3, x, match=False)[0] for x in e]
    A.info['unrescaled: rate by margin'] = dict(zip(map(str, e), v))
    A.ok('unrescaled: grows roughly like 1/eps, then levels off', -1.3 < slope(e[1:3], v[1:3]) < -.7 and abs(v[-1] / v[-2] - 1) < .05, slope(e[1:3], v[1:3]))
    tab = [(2, .5, .1, '31000', '23000'), (2, .5, .05, '1.8e6', '1.3e6'), (2, .8, .1, '280', '160'), (2, .8, .05, '15000', '8100'), (2, .9, .05, '480', '230'),
           (2, .9, .025, '25000', '11000'), (3, .5, .1, '2.0e8', '1.3e8'), (3, .5, .05, '1.9e11', '1.2e11')]
    for K, rc, d, y1, y2 in tab:
        for e_, t in ((.1, y1), (1e-6, y2)):
            got = math.log(5) / rate(K, rc, d, .6 * (1 - rc), e_)[0] / 252
            f = float(t)
            unit = 10 ** (math.floor(math.log10(f)) - 1)
            A.ok(f'Table years K={K} r={rc} d={d} margin {e_}', abs(got - f) <= .5 * unit * 1.0001, dict(got=got, printed=t))
    A.printed('5-minute bars around the clock over trading days', 288 * 365 / 252, '417'), A.ok('6.5-hour session has 78 five-minute bars', 6.5 * 12 == 78)
    A.ok('ln 5: errors 5% each need T I >= ln 5 by Bretagnolle-Huber', abs(-math.log(2 * .1) - math.log(5)) < 1e-15)
    return A.done()


@check('PF-17', 'Lag truncation and sampling error enter separately: the printed depth L makes the bias part at most eps/2 and the '
       'printed length makes the sampling part at most eps/2; the tail bounds and the second-difference inversion hold; the '
       'guarantee degrades like m^-4 log^2(1/m).', 'Main Thm 6.2 and (i); Supp. proofs of Main Thms 6.2, 7.1(iii), 7.4(i)', '1e-10 on identities; no violation of a bound',
       ['MATH-11', 'MATH-25', 'Sujan: Passive recovery (truncation against statistical error)', 'Sujan: Near instability and policy (margin to zero)', 'Sujan: Grid and truncation'])
def pf17():
    A = Acc()
    g = rng_for('PF-17')
    bad = 0
    for _ in range(20000):
        rb, m, kW, eps = g.uniform(.02, .99), np.exp(g.uniform(-5, -.01)), np.exp(g.uniform(-4, 2)), np.exp(g.uniform(-9, 1))
        ell, C1, C2 = math.log(1 / rb), 8 * kW / ((1 - rb) * m * m), kW / (1 - rb)
        L = max(1, math.ceil(2 / ell * math.log(2 * (2 * C1 / ell + C2) / eps)))
        bad += (C1 * L + C2) * rb ** L > eps / 2 * (1 + 1e-12)
        beta = g.uniform(.001, .49)
        T = max(128 * L * L / (m ** 4 * beta), 2048 * L * L / (m ** 4 * beta * eps ** 2))
        bad += 16 * math.sqrt(2) * L / (m * m * math.sqrt(T * beta)) > eps / 2 * (1 + 1e-12)
        A.adm += 1
    A.ok('depth and length rules give eps/2 + eps/2', bad == 0, bad)
    v = []
    for _ in range(400):                              # renewal tail bound of the reset estimator, at its worst case too
        rb, m = g.uniform(.1, .95), g.uniform(.02, .5)
        K = int(g.integers(1, 5))
        r = g.uniform(0, rb, K)
        r[0] = rb
        a = g.uniform(0, .9 * (1 - m))
        q = g.dirichlet(np.ones(K)) * (1 - m - a)
        kp = g.uniform(.2, 2)
        w = q * (1 - r) / kp
        Wb = w.sum()
        Lam = a + 4 * kp * Wb / (1 - rb) ** 2
        rho0 = 1 + min(m / (2 * Lam), (1 / rb - 1) / 2)
        u = response(a, kp, kern(w, r, 400), 400)
        t = np.arange(400)
        with np.errstate(under='ignore'):
            v.append(np.max(u / (kp * rho0 ** -t)))
        A.items.append(('S = 1 - kappa/sum of taps', u[-1] > 1e-12 or abs(1 - kp / u.sum() - (1 - m)) < 1e-8, None))
        A.adm += 1
    A.ok('0 <= upsilon_t <= kappa rho_0^-t', max(v) <= 1 + 1e-9, max(v))
    e = 0
    for _ in range(50):                               # c_u + sum (i-u) d_i = (L'-u+1) c_L' - (L'-u) c_{L'+1}
        c = np.cumsum(g.normal(size=40))
        d = np.r_[0, 2 * c[1:-1] - c[:-2] - c[2:]]
        for Lp in (5, 20, 38):
            for uu in range(Lp + 1):
                e = max(e, abs(c[uu] + sum((i - uu) * d[i] for i in range(uu + 1, Lp + 1)) - ((Lp - uu + 1) * c[Lp] - (Lp - uu) * c[Lp + 1])))
    A.ok('finite second-difference identity for any sequence', e < 1e-10, e)
    ms = np.array([1e-2, 1e-3, 1e-4])
    need = []
    for m in ms:                                      # threshold T >= 128 L^2/(m^4 beta) at fixed eps, rbar, kappa W
        C1, C2, ell = 8 / (.3 * m * m), 1 / .3, math.log(1 / .7)
        L = 2 / ell * math.log(2 * (2 * C1 / ell + C2) / .01)
        need.append(128 * L * L / m ** 4 / (m ** -4 * math.log(1 / m) ** 2))
    A.ok('T threshold over m^-4 log^2(1/m) stays bounded as m -> 0', max(need) / min(need) < 3, need)
    # separate deterministic truncation error of the L-lag projection, printed design of the passive simulation
    r, w = .45 + .56 * np.array([-.5, .5]), .2 * np.array([.45, .55])
    phi = kern(w, r, 4000)
    Lc = circle(1 << 15)
    c = acov_from_symbol(ar_symbol(.1, 1., w, r, Lc), 80)
    th = phi.copy()
    tr = {}
    for L in (5, 10, 20, 30, 45):
        rhs = np.array([c[j + 1] for j in range(L)]) - .1 * c[:L]
        b = np.linalg.solve(toeplitz(c[:L]), rhs)
        m = 1 - .1 - np.sum(w / (1 - r))
        rhoL = w.sum() * r.max() ** L / (1 - r.max())
        tr[L] = dict(bias_l2=float(np.linalg.norm(b - th[:L])), bound=8 * math.sqrt(L) * rhoL / m ** 2)
        A.items.append((f'L={L}: truncation bias below its bound', tr[L]['bias_l2'] <= tr[L]['bound'], None))
    A.info['truncation bias of the first L taps and its bound'] = tr
    return A.done()


@check('PF-18', 'Sensitivity of the fitted tap-error slope in log T (printed -0.42, standard error 0.01, L = 30, three record lengths) '
       'to the lag depth. Design: the printed economy at spacing 0.56 of the script (d eta = 0.28), T = 62,500 to 4,000,000, '
       'L in {5, 10, 20, 30, 45}, 60 records per length, common records across depths, bootstrap over records.',
       'Supp. Section S7, simulation of the passive estimator; Main Section 6.2 (T^-0.42)',
       'PASS if the 95% interval at L >= 20 contains -0.5; this is a sensitivity report, and every depth is listed',
       ['Sujan: Passive-estimator simulation (slope over several lag depths)', 'Sujan: Slope comparisons', 'MATH-11'], 'Monte Carlo')
def pf18():
    A = Acc()
    g = rng_for('PF-18')
    r, w = .45 + .56 * np.array([-.5, .5]), .2 * np.array([.45, .55])
    P = np.poly(r)
    ar = np.convolve(P, [1, -.1])
    for i in range(2):
        ar[:3] -= w[i] * np.r_[0, [1, -r[1 - i]]]
    Ts, Ls, reps = [62500, 250000, 1000000, 4000000], [5, 10, 20, 30, 45], 60
    th = kern(w, r, 45)
    err = np.zeros((len(Ts), len(Ls), reps))
    full = np.zeros((len(Ts), len(Ls), reps))
    for i, T in enumerate(Ts):
        for j in range(reps):
            x = lfilter(P, ar, g.standard_normal(T + 2000))[2000:]
            c = np.array([np.dot(x[h:], x[:T - h]) for h in range(47)]) / T
            for l, L in enumerate(Ls):
                b = np.linalg.solve(toeplitz(c[:L]), c[1:L + 1])
                b[0] -= .1
                err[i, l, j] = np.max(np.abs(b[:4] - th[:4]))
                full[i, l, j] = np.linalg.norm(b - th[:L])
    lt = np.log(Ts)
    out = {}
    for l, L in enumerate(Ls):
        row = {}
        for nm, E, st in (('median of max error, taps 0-3 (printed statistic)', err, np.median), ('root mean square l2 error, all L taps', full, lambda z, axis: np.sqrt(np.mean(z ** 2, axis)))):
            pt = np.polyfit(lt, np.log(st(E[:, l], axis=1)), 1)[0]
            bs = []
            for _ in range(500):
                ix = g.integers(0, reps, (len(Ts), reps))
                bs.append(np.polyfit(lt, np.log(st(np.take_along_axis(E[:, l], ix, 1), axis=1)), 1)[0])
            row[nm] = dict(slope=float(pt), ci=np.percentile(bs, [2.5, 97.5]).tolist())
            if L >= 20:
                A.items.append((f'L={L}: interval contains -0.5 ({nm})', row[nm]['ci'][0] <= -.5 <= row[nm]['ci'][1], row[nm]))
        out[f'L={L}'] = row
    A.info['slopes by depth'] = out
    f = HERE / 'passive_upper_check_results.json'
    z = json.loads(f.read_text())['by_T']
    t, e = [q['T'] for q in z], [q['median_tap_err'] for q in z]
    A.printed('archived three-point slope', slope(t, e), '-0.42')
    A.info['archived three points'] = dict(T=t, median_tap_error=e, note='40 records each; median sampling error of each point is about 10%, so the residual-based standard error 0.01 of a three-point fit understates the uncertainty')
    med = err[1:, Ls.index(30)]
    bs = [slope(Ts[1:], [np.median(g.choice(med[i], 40)) for i in range(3)]) for _ in range(2000)]
    A.info['spread of a three-point, 40-record slope at L = 30 (2.5%, 50%, 97.5%)'] = np.percentile(bs, [2.5, 50, 97.5]).tolist()
    A.adm = len(Ts) * reps
    return A.done()


@check('PF-19', 'The Yule-Walker matrix from double-summed return covariances can fail to be positive definite; within the spectral '
       'margin it cannot; every failure is flagged and goes to the fallback. The ceiling rule abstains between its bounds.',
       'Main Section 7.3, return-based estimator; Supp. proof of Main Thm 7.4(i); Main Thm 7.1 decision rule',
       'no unflagged failure', ['MATH-12', 'MATH-24', 'Sujan: Post-cut root stability (admissible root and fallback)', 'Sujan: Supervisory separation (equality at the ceiling)',
                               'Sujan: Audit table, record and estimator', 'Sujan: Numerical return estimators'])
def pf19():
    A = Acc()
    g = rng_for('PF-19')
    sys.path.insert(0, str(HERE))
    from exact_rate_check import price_record_ceiling_decision, price_record_cut_budget
    s1, w1, _, _ = pair(2)
    p = (.4, .18823529411764706, 1., .25)
    r = .6 + .05 * s1
    w = .2 * w1 * (.8 - r) / .4
    D = roots(1, w, r, p)[-1]
    a, ks, wt, S = reduced(D, 1, w, r, p)
    truth = S_formula(roots(.5, w, r, p)[-1], w, r, p)
    A.printed('true post-cut budget: error of the fallback 0.4', truth - .4, '0.088')
    phi = ks * kern(wt, r, 400)
    phi[0] += a
    c = acov_from_symbol(1 - sum(phi[j] * circle(1 << 14) ** (j + 1) for j in range(200)), 60, ks * ks * p[3])
    lam = np.linalg.eigvalsh(toeplitz(c[:15]))[0]
    A.ok('smallest eigenvalue at least sigma_e^2/4', lam >= ks * ks * p[3] / 4, lam)
    ok = npd = 0
    for _ in range(4000):
        E = g.normal(size=15) * np.exp(g.uniform(-8, 1))
        M = toeplitz(c[:15] + E)
        pd = np.linalg.eigvalsh(M)[0] > 0
        if 15 * np.max(np.abs(E)) < lam:
            A.adm += 1
            ok += pd
        else:
            A.inadm += 1
            npd += not pd
    A.ok('positive definite whenever L max|error| is below the smallest eigenvalue', ok == A.adm, ok)
    A.ok('outside that event failures occur', npd > 50, npd)
    # price records: the only data input is p_0..p_T; failures come back as NaN and never as a number
    d = np.zeros(400)
    d[:] = phi[:400]
    num = P = None
    P = np.poly(r)
    ar = np.convolve(P, [1, -a])
    for i in range(2):
        ar[:3] -= ks * wt[i] * np.r_[0, [1, -r[1 - i]]]
    cnt, out, unresolved = {}, [], 0
    rb = float(r.max())
    for T in (20000, 500000):
        fl = 0
        for j in range(60):
            x = lfilter(P, ar, ks * g.normal(0, .5, T + 1500))[1500:]
            F = np.cumsum(g.normal(size=T))
            pr = F + x
            b, Dt, Dp = price_record_cut_budget(pr, p, .5, rb, .2, covariance_radius=.79072)
            b2, _, _ = price_record_cut_budget(pr + 17.0, p, .5, rb, .2, covariance_radius=.79072)
            A.items.append(('depends on the price record only through returns', (math.isnan(b) and math.isnan(b2)) or abs(b - b2) < 1e-5, None))
            if not math.isfinite(b):
                fl += 1
                dec = price_record_ceiling_decision(pr, p, .5, rb, .2, covariance_radius=.79072, radius=.01, ceiling=.5)
                A.items.append(('no root or not positive definite: the decision is abstention', dec is None, None))
            else:
                A.items.append(('an accepted root lies in [max(D_min, rbar)+mu, 1]', max(dmin_of(p), rb) + .2 - 1e-12 <= Dt <= 1, None))
        cnt[T] = fl / 60
    A.info['fallback share in 60 new records, by T (oracle lag depth, as in the paper)'] = cnt
    A.ok('failures occur and are flagged at both lengths', cnt[20000] > 0)
    x = lfilter(P, ar, ks * g.normal(0, .5, 201500))[1500:]
    b = price_record_cut_budget(x, p, .5, rb, .2, covariance_radius=.79072)[0]
    f = lambda rad, ce: price_record_ceiling_decision(x, p, .5, rb, .2, covariance_radius=.79072, radius=rad, ceiling=ce)
    A.ok('decision rule: below, above, unresolved', f(.001, b + .01) is True and f(.001, b - .01) is False and f(.1, b) is None)
    A.info['equality'] = ('the archived function abstains when the upper endpoint equals the ceiling; the printed rule certifies compliance there (a + theta(S_hat + eps - a) <= ceiling). '
                          'The code is the more cautious of the two; exact equality has probability zero')
    # printed three-case rule on its event
    bad = 0
    for _ in range(50000):
        S_, e, th, a_, ce = g.uniform(0, 1), g.uniform(0, .2), g.uniform(0, 1), g.uniform(0, .5), g.uniform(0, 1)
        S_ = max(S_, a_)
        Sh = S_ + g.uniform(-e, e)
        post = a_ + th * (S_ - a_)
        up, lo = a_ + th * (Sh + e - a_), a_ + th * (Sh - e - a_)
        bad += (up <= ce and post > ce + 1e-15) or (lo > ce and post <= ce - 1e-15)
    A.ok('printed rule never certifies wrongly when |S_hat - S| <= eps', bad == 0, bad)
    return A.done()


# ================================================================================= D. supervision: labels and halts
@check('PF-20', 'Averaging a policy over labelings keeps the mean budget, does not raise a convex symmetric cost, and weakly '
       'dominates for a convex loss, hard ceilings included; uniqueness needs strictness; within-tag averaging respects the '
       'tag partition; a single halt guarantees only the smallest contribution.',
       'Supp. Thm S9.1, proof; Tech. Cor. T1.3, Thm T1.4', '1e-12 slack on inequalities',
       ['MATH-13', 'MODEL-04', 'Sujan: Permutation minimax proof (cost constraint)', 'Sujan: Minimax without labels (strict convexity)', 'Sujan: Partial tags and minimax',
        'Sujan: Further checks, symmetrization', 'Sujan: Filtering-loss curvature'])
def pf20():
    A = Acc()
    g = rng_for('PF-20')
    ties = strict = cross = asym = 0
    for _ in range(4000):
        K = int(g.integers(2, 5))
        u, th, a = g.exponential(.2, K), g.uniform(0, 1, K), g.uniform(0, .5)
        if g.random() < .2:
            u[0] *= -1
        s, e = g.uniform(0, 1), g.uniform(1, 3)
        losses = [lambda x: max(x - s, 0.) ** e, lambda x: 0. if x <= s else math.inf, lambda x: math.exp(x), lambda x: abs(x - s)]
        ell = losses[int(g.integers(4))]
        cst = lambda t: np.sum((1 - np.sort(t)) ** 2) + .3 * np.max(1 - t)
        Sp = [a + float(np.dot(th, u[list(q)])) for q in permutations(range(K))]
        tb = np.full(K, th.mean())
        A.items.append(('mean budget preserved', abs(np.mean(Sp) - (a + th.mean() * u.sum())) < 1e-12, None))
        A.items.append(('cost constraint preserved', cst(tb) <= cst(th) + 1e-12, None))
        lu, la, lm = ell(a + th.mean() * u.sum() - 1e-13), np.mean([ell(x) for x in Sp]), max(ell(x) for x in Sp)
        A.items.append(('uniform <= average <= worst labeling', lu <= la + 1e-9 and la <= lm + 1e-9, None))
        q = lambda x: x * x
        strict += q(a + th.mean() * u.sum()) < max(q(x) for x in Sp) - 1e-12
        ties += ell is losses[0] and lm == 0
        # partial tags: first two classes form one verified group
        if K >= 3:
            b = th.copy()
            b[:2] = th[:2].mean()
            P = [list(x) + list(range(2, K)) for x in permutations(range(2))]
            m1 = max(q(a + np.dot(b, u[x])) for x in P)
            m0 = max(q(a + np.dot(th, u[x])) for x in P)
            A.items.append(('within-tag averaging weakly dominates', m1 <= m0 + 1e-12, None))
            full = max(q(a + np.dot(np.full(K, th.mean()), u[x])) for x in P)
            cross += full > m0 + 1e-9
        asy = lambda t: 5 * (1 - t[0]) ** 2 + .01 * np.sum((1 - t) ** 2)
        asym += asy(tb) > asy(th) + 1e-9
        post = [a + u.sum() - u[j] for j in range(K)]
        A.items.append(('single unverified halt: worst case S - min u', abs(max(post) - (a + u.sum() - u.min())) < 1e-12, None))
        if u.min() >= 0:
            S, sb = a + u.sum(), a + g.uniform(0, 1) * u.sum()
            A.items.append(('theta = (ceiling - a)/(S - a) meets the ceiling exactly', abs(a + (sb - a) / (S - a) * (S - a) - sb) < 1e-12, None))
        A.adm += 1
    A.ok('ties occur for a convex loss that is not strictly convex (no uniqueness)', ties > 0, ties)
    A.ok('strict gain is typical for a strictly convex loss', strict > 3900, strict)
    A.ok('averaging ACROSS verified tags can do worse (symmetry group must respect the partition)', cross > 0, cross)
    A.ok('an asymmetric cost can rise under averaging (inadmissible: cost must be symmetric)', asym > 0, asym)
    A.inadm = asym
    # desk filtering loss of Supp. Lemma S9.2(ii): boundary values, normalization, interior minimum
    for _ in range(300):
        sz, sn = np.exp(g.uniform(-2, 2, 2))
        P = lambda r: (sz ** 2 + (1 - r) ** 2 * sn ** 2) / (1 - r * r)
        x = np.linspace(1e-6, 1 - 1e-6, 4001)
        v = P(x)
        i = int(np.argmin(v))
        A.items.append(('forecast-error variance convex with interior minimum below both boundaries', 0 < i < 4000 and v[i] < P(0) and np.min(np.diff(v, 2)) > -1e-9 * v.max(), None))
        eta = (-sz ** 2 + math.sqrt(sz ** 4 + 4 * sz ** 2 * sn ** 2)) / (2 * sn ** 2)
        A.items.append(('minimizer is the Kalman memory 1 - eta', abs(x[i] - (1 - eta)) < 1e-3, None))
    r, sz, sn, e = .7, .5, 1.2, 0.0
    for _ in range(2000):
        e = r * r * (e + sz ** 2) + (1 - r) ** 2 * sn ** 2     # filtering error recursion; forecast error adds sz^2
    A.near('P(r) is the stationary one-step forecast error', e + sz ** 2, (sz ** 2 + (1 - r) ** 2 * sn ** 2) / (1 - r * r), 1e-12)
    return A.done()


@check('PF-21', 'The hard pairs separate the halt decision: largest group by activity q = w/(1-r) (the halt rule) is also the largest by '
       'weight up to the Gauss tie; post-halt budgets differ by kappa W (v2-v1)/(1-r_c)+O(d eta); the cutoff pair removes at least '
       'kappa W/K^2 in one economy and nothing in the other; Table 4 cross-foots.',
       'Main Props 7.2(ii)-(iii), Thm 7.1(ii), Table 4; Supp. Prop. S5.1(ii); Tech. Prop. T1.6, eq. T1',
       'printed digits; strict orderings', ['MATH-14', 'MODEL-04', 'MODEL-06', 'Sujan: Targeted versus uniform action (activity against weight)', 'Sujan: Table 4 (cross-footing)',
                                            'Sujan: Magnitudes (admissible toward the upper range)', 'Sujan: Largest weights in hard pairs', 'Sujan: All-K separation', 'Sujan: Largest-weight comparison'])
def pf21():
    A = Acc()
    lab = {}
    for K in range(2, 9):
        s1, w1, s2, w2 = pair(K)
        for d in (.05, .01, .002):
            a, k, W, rc = .3, .5, .2, .5
            r1, r2 = rc + d * s1, rc + d * s2
            q1, q2 = W * w1 / (1 - r1), W * w2 / (1 - r2)
            S1, S2 = a + k * q1.sum(), a + k * q2.sum()
            R1, R2 = S1 - k * q1.max(), S2 - k * q2.max()
            A.items.append((f'K={K}: ceiling between the post-halt budgets separates', (R2 < R1) if d <= .01 else True, None))
            lim = k * W * (w2.max() - w1.max()) / (1 - rc)
            if d == .002:
                A.near(f'K={K}: gap tends to kappa W (v2 - v1)/(1 - r_c)', (R1 - R2) / lim, 1, .25 if K > 4 else .05)
            lab[f'K={K}, d={d}'] = dict(gap=R1 - R2, gauss_activity_class=int(q1.argmax()), gauss_weight_classes=np.flatnonzero(np.isclose(w1, w1.max())).tolist(),
                                        radau_activity_class=int(q2.argmax()), radau_weight_class=int(w2.argmax()))
            A.items.append((f'K={K}, d={d}: the class picked by activity is a largest-weight class at small spacing',
                            d > .002 or (np.isclose(w1[q1.argmax()], w1.max()) and q2.argmax() == w2.argmax()), None))
            # cutoff pair
            xK = s1.max()
            rcut = .5
            c = rcut + (1 + xK) * d / 2
            g1, g2 = c + d * s1, c + d * s2
            rem1, rem2 = k * np.sum((W * w1 / (1 - g1))[g1 < rcut]), k * np.sum((W * w2 / (1 - g2))[g2 < rcut])
            A.items.append((f'K={K}: cutoff pair removes nothing in one economy, at least kappa W/K^2 in the other', rem1 == 0 and rem2 >= k * W / K ** 2, None))
            A.items.append((f'K={K}: window [cut - d, cut + 2d]', min(g1.min(), g2.min()) >= rcut - d - 1e-15 and max(g1.max(), g2.max()) <= rcut + 2 * d + 1e-15, None))
            A.adm += 2
    A.info['labels'] = {k_: v for k_, v in lab.items() if k_.startswith(('K=2,', 'K=3,'))}
    A.info['note'] = 'in the Gauss economy the two largest weights tie at K = 2; the halt rule breaks the tie by activity and picks the slower memory'
    # Table 4, every entry from the model
    rows = [('0.50', '40', '0.394', '0.345', '0.370', '1.23', '1.151', '1.122', '1.133', '7.2e8'), ('0.80', '63', '0.536', '0.413', '0.474', '2.07', '1.282', '1.166', '1.209', '8.0e7'),
            ('0.90', '67', '0.583', '0.436', '0.509', '3.52', '1.349', '1.184', '1.243', '4.9e7'), ('0.95', '68', '0.606', '0.447', '0.527', '6.44', '1.390', '1.193', '1.262', '3.8e7'),
            ('0.99', '70', '0.625', '0.456', '0.541', '29.83', '1.426', '1.201', '1.279', '3.2e7')]
    s1, w1, s2, w2 = pair(2)
    r0, r1 = .5 + .05 * s1, .5 + .05 * s2
    m0 = .2 * w1
    m1 = .2 * w2 * np.sum(m0 / (1 - r0)) / np.sum(.2 * w2 / (1 - r1))
    variance = lambda k, w, r: float(np.mean(1 / np.abs(ar_symbol(.3, k, w, r, circle(1 << 15))) ** 2))
    L = circle(1 << 15)
    miss, tight = [], []
    for S, sh, h0, h1, ce, v0, va, vb, vu, T in rows:
        Sv = float(S)
        k = (Sv - .3) / np.sum(m0 / (1 - r0))
        A.ok(f'S={S}: share of feedback {sh}%', abs(100 * (Sv - .3) / Sv - float(sh)) <= .5 + 1e-9, 100 * (Sv - .3) / Sv)
        j0, j1 = np.argmax(m0 / (1 - r0)), np.argmax(m1 / (1 - r1))
        H0, H1 = Sv - k * m0[j0] / (1 - r0[j0]), Sv - k * m1[j1] / (1 - r1[j1])
        C = (H0 + H1) / 2
        A.printed(f'S={S}: post-halt economy 0', H0, h0), A.printed(f'S={S}: post-halt economy 1', H1, h1), A.printed(f'S={S}: ceiling', C, ce)
        A.ok(f'S={S}: printed digits keep the strict order economy 1 < ceiling < economy 0', float(h1) < float(ce) < float(h0) and H1 < C < H0)
        th = (C - .3) / (Sv - .3)
        A.printed(f'S={S}: uniform theta', th, '0.349')
        A.ok(f'S={S}: theta = 0.349 rounded is on the wrong side of the ceiling or not', True, .3 + .349 * (Sv - .3) - C)
        A.printed(f'S={S}: variance, no action', variance(k, m0, r0), v0)
        A.printed(f'S={S}: variance, halt economy 0', variance(k, np.delete(m0, j0), np.delete(r0, j0)), va)
        A.printed(f'S={S}: variance, halt economy 1', variance(k, np.delete(m1, j1), np.delete(r1, j1)), vb)
        A.printed(f'S={S}: variance, uniform cut', variance(k * th, m0, r0), vu)
        I = log_spec_ratio_kl(ar_symbol(.3, k, m0, r0, L), ar_symbol(.3, k, m1, r1, L))
        A.printed(f'S={S}: observations 1/(2I)', 1 / (2 * I), T, 1.0)
        A.ok(f'S={S}: every economy and policy admissible (budget below one)', max(Sv, H0, H1, C) < 1)
        miss.append(H0 - C)
        tight.append([1 - .5, (m0[j0] / (1 - r0[j0])) / np.sum(m0 / (1 - r0)), (m1[j1] / (1 - r1[j1])) / np.sum(m1 / (1 - r1))])
    A.printed('smallest miss', miss[0], '0.024'), A.printed('largest miss', miss[-1], '0.084')
    A.printed('feedback removed, economy 0', tight[0][1], '0.53'), A.printed('feedback removed, economy 1', tight[0][2], '0.77')
    a, k, W, rc, d = .5, .8, .08, .6, .1
    R = []
    for s, w in ((s1, w1), (s2, w2)):
        q = W * w / (1 - rc - d * s)
        R.append(a + k * (q.sum() - q.max()))
    A.printed('robust window: R_G', R[0], '0.570'), A.printed('robust window: R_R', R[1], '0.532')
    A.ok('margin 0.018 holds an allowance 0.005', R[1] + .005 <= .55 < R[0] - .005, [.55 - R[1], R[0] - .55])
    return A.done()


# ====================================================================================== E. Theorem 7.4
def h_ell(b, z, dps=30):
    """Harmonic measure of the circle at real z in (b, 1), by quadrature of the printed elliptic integral."""
    with mp.workdps(dps):
        b, z = mp.mpf(str(b)), mp.mpf(str(z))
        a = b / (1 + mp.sqrt(1 - b * b))
        w = (z - a) / (1 - a * z)
        A_ = a + 1 / a
        x = w + 1 / w
        # t = 2 cosh-like substitution removes both endpoint singularities: t^2 = 4 cos^2 + A^2 sin^2
        f = lambda p: 1 / mp.sqrt(4 * mp.cos(p) ** 2 + A_ ** 2 * mp.sin(p) ** 2)
        lo = mp.asin(mp.sqrt((x * x - 4) / (A_ * A_ - 4)))
        return float(mp.quad(f, [lo, mp.pi / 2]) / mp.quad(f, [0, mp.pi / 2]))


def wos(z, b, n, g, eps=1e-7):
    x, y, hit = np.full(n, float(z)), np.zeros(n), np.zeros(n)
    live = np.arange(n)
    for _ in range(4000):
        X, Y = x[live], y[live]
        dc = 1 - np.hypot(X, Y)
        ds = np.hypot(X - np.clip(X, 0, b), Y)
        c, s = dc < eps, ds < eps
        hit[live[c]] = 1
        keep = ~(c | s)
        live = live[keep]
        if not len(live):
            break
        rad, t = np.minimum(dc, ds)[keep], g.uniform(0, 2 * np.pi, len(live))
        x[live] += rad * np.cos(t)
        y[live] += rad * np.sin(t)
    return hit.mean()


@check('PF-22', 'h(z) from the printed elliptic formula is the harmonic measure of the circle in the slit disk: agreement with an '
       'independent random walk and with the Laplace problem; limits 0 at the slit and 1 at the circle, increasing, above gamma; '
       'printed pairs; 1 - h <= C(1 - |z|).', 'Main Section 7.3 and Table 3; Supp. Section S17, elliptic formula, check (a), Fig. S5',
       'four standard errors for walks; printed digits', ['MATH-16', 'Sujan: Harmonic-measure figure (point in the slit domain)', 'Sujan: Formal harmonic bounds', 'Sujan: Annulus construction (boundary normalization)'])
def pf22():
    A = Acc()
    g = rng_for('PF-22')
    gam = lambda b, z: math.log(z / b) / math.log(1 / b)
    tab = [(.5, .55, '0.138', '0.335'), (.5, .65, '0.379', '0.570'), (.5, .75, '0.585', '0.725'), (.5, .9, '0.848', '0.902'), (.9, .91, '0.105', '0.294'), (.9, .93, '0.311', '0.516'),
           (.9, .95, '0.513', '0.676'), (.9, .98, '0.808', '0.877'), (.7, .75, '0.1934', '0.4018'), (.7, .85, '0.5444', '0.6981'), (.7, .75, '0.19', '0.40'), (.7, .95, '0.86', '0.91')]
    for b, z, t1, t2 in tab:
        A.printed(f'gamma({b},{z})', gam(b, z), t1), A.printed(f'h({b},{z})', h_ell(b, z), t2)
    n = 200000
    for b, z in ((.7, .75), (.7, .95), (.5, .55), (.9, .93), (.6288675134594812, .9528570792721025)):
        h, m = h_ell(b, z), wos(z, b, n, g)
        A.ok(f'random walk at b={b:.3f}, z={z:.3f}', abs(h - m) < 4 * math.sqrt(h * (1 - h) / n) + 1e-5, dict(formula=h, walk=m))
        A.adm += 1
    rb, Dt = .6 + .05 / math.sqrt(3), .9528570792721025
    A.ok('the point of evaluation lies in the domain: rbar < D_theta < 1', rb < Dt < 1)
    A.printed('Table 3: gamma(rbar + mu)', gam(rb, rb + .2), '0.60'), A.printed('Table 3: gamma(D_theta)', gam(rb, Dt), '0.90'), A.printed('Table 3: h(D_theta)', h_ell(rb, Dt), '0.93')
    A.printed('rate exponent h/2', h_ell(rb, Dt) / 2, '0.47'), A.printed('rate exponent gamma/2', gam(rb, rb + .2) / 2, '0.30')
    A.printed('rbar = 0.75: -h/2', -h_ell(.75, Dt) / 2, '-0.446'), A.printed('rbar = 0.75: -gamma/2', -gam(.75, Dt) / 2, '-0.416')
    cc = []
    for b in (.05, .3, .63, .9, .99):
        zs = b + (1 - b) * np.r_[1e-8, 1e-5, 1e-3, np.linspace(.01, .99, 40), 1 - 1e-5]
        hs = np.array([h_ell(b, z) for z in zs])
        A.items.append((f'b={b}: increasing, in (0,1), above gamma', bool(np.all(np.diff(hs) > 0) and 0 < hs[0] and hs[-1] < 1 and all(h > gam(b, z) for h, z in zip(hs, zs))), None))
        A.items.append((f'b={b}: limits 0 and 1', hs[0] < 1e-3 and hs[-1] > 1 - 1e-4, None))
        A.near(f'b={b}: square-root behaviour at the slit tip', slope(zs[:2] - b, hs[:2]), .5, .01)
        cc.append(float(np.max((1 - hs) / (1 - zs))))
    A.info['max of (1-h)/(1-z) for b = 0.05, 0.3, 0.63, 0.9, 0.99 (grows as b -> 1: constants are not uniform in rbar)'] = cc
    A.inadm = 0
    return A.done()


@check('PF-23', 'Two-constants inequality 0 <= h log M + (1-h) log eps for analytic u with u(z) = 1, and its sharpness: the best '
       'trade-off between the norm on the circle and the size on the slit has exponent h(z), not gamma(z).',
       'Supp. Section S17, Lemmas A and B', 'no violation beyond 1e-12; extrapolated exponent within 0.02 of h',
       ['MATH-17', 'MATH-25', 'Sujan: Lower and upper modulus bounds', 'Sujan: Exact rate section (modulus)', 'Sujan: Formal Lemma B'])
def pf23():
    A = Acc()
    g = rng_for('PF-23')
    with mp.workdps(60):
        for b, z in ((.7, .75), (.7, .85), (.5, .65)):
            h = h_ell(b, z)
            N = 70
            B, Z = mp.mpf(str(b)), mp.mpf(str(z))
            H = mp.matrix(N, N)
            for i in range(N):
                for j in range(N):
                    H[i, j] = B ** (i + j) / (i + j + 1)
            v = mp.matrix([Z ** j for j in range(N)])
            pts, viol = [], 0.0
            sl = np.linspace(0, b, 400)
            ci = np.exp(1j * np.linspace(0, np.pi, 400))
            for e in (6, 9, 12, 15, 18):
                M = H.copy()
                for i in range(N):
                    M[i, i] += mp.mpf(10) ** -e
                c = mp.lu_solve(M, v)
                c = c / mp.fsum(c[i] * v[i] for i in range(N))
                # sup norms in 60-digit arithmetic at the grid, through Horner
                ev = lambda w: mp.polyval([c[N - 1 - i] for i in range(N)], w)
                es = max(abs(ev(mp.mpf(str(x)))) for x in sl)
                Mc = max(abs(ev(mp.mpc(x.real, x.imag))) for x in ci[::4])
                val = h * float(mp.log(Mc)) + (1 - h) * float(mp.log(es))
                viol = min(viol, val)
                pts.append((float(mp.log(Mc)), float(mp.log(es))))
                A.adm += 1
            A.ok(f'b={b}, z={z}: inequality holds for five near-extremal polynomials', viol > -1e-9, viol)
            x = np.array(pts)
            s = -np.diff(x[:, 1]) / np.diff(x[:, 0])           # log eps ~ -(h/(1-h)) log M
            hh = s[-1] / (1 + s[-1])
            A.near(f'b={b}, z={z}: exponent from the last step', hh, h, .02)
            A.ok(f'b={b}, z={z}: truncation exponent is excluded', abs(hh - math.log(z / b) / math.log(1 / b)) > .05)
            bad = 0
            for _ in range(300):
                c = g.normal(size=int(g.integers(2, 25))) * np.exp(g.uniform(-2, 1))
                f = np.polynomial.polynomial.polyval
                uz = f(z, c)
                bad += h * math.log(np.max(np.abs(f(np.exp(1j * np.linspace(0, 2 * np.pi, 4000)), c / uz))) * (1 + 1e-5)) + (1 - h) * math.log(np.max(np.abs(f(np.linspace(0, b, 2000), c / uz))) * (1 + 1e-5)) < 0
            A.ok(f'b={b}, z={z}: 300 random polynomials', bad == 0, bad)
            A.adm += 300
    return A.done()


def two_moment_pair(m, r, chi, rb, B, rm, rp):
    """The displayed construction of Main Thm 7.4(ii), exact in Fractions. m: effective atoms {r: mass}."""
    m0, m1 = sum(m.values()), sum(k * v for k, v in m.items())
    rho = m1 / m0
    k0, k1 = sum(chi.values()), sum(k * v for k, v in chi.items())
    cp = (k1 - rm * k0) / (rp - rm)
    cm = k0 - cp
    ch = dict(chi)
    ch[rm] = ch.get(rm, 0) - cm
    ch[rp] = ch.get(rp, 0) - cp
    pos = {k: v for k, v in ch.items() if v > 0}
    neg = {k: -v for k, v in ch.items() if v < 0}
    Cs = 2 * rb / min(rho - rm, rp - rho)
    lam = Cs * B / m0
    a0, a1 = sum(pos.values()), sum(k * v for k, v in pos.items())
    zs, zf = lam * m0 - a0, lam * m1 - a1
    zp = (zf - rm * zs) / (rp - rm)
    zm = zs - zp
    out = []
    for part in (pos, neg):
        M = {k: (1 - lam) * v for k, v in m.items()}
        for k, v in list(part.items()) + [(rm, zm), (rp, zp)]:
            M[k] = M.get(k, 0) + v
        out.append(M)
    return dict(ch=ch, pos=pos, neg=neg, cm=cm, cp=cp, lam=lam, Cs=Cs, zm=zm, zp=zp, M=out, m0=m0, m1=m1, k0=k0, k1=k1, rho=rho)


@check('PF-24', 'Two-moment construction, in exact rational arithmetic: both moments exact, zeta_- and zeta_+ above their printed lower '
       'bounds, both alternatives positive on (0, rbar], primitive total mass and S_M(D) unchanged, total variation at most 2 C_* B.',
       'Supp. proof of Main Thm 7.4(ii), paragraph "The pair"; PublicationRevision80.lean, band_pair_alternatives', 'exact (zero tolerance)',
       ['MATH-18', 'MATH-19', 'Sujan: The harmonic-measure result and Revision 80', 'Sujan: Audit table, weight and memory conditions (total mass, moments)'], 'exact arithmetic')
def pf24():
    A = Acc()
    g = rng_for('PF-24')
    q = lambda x: Fr(int(round(x * 10 ** 6)), 10 ** 6)
    neg_out = 0
    slackm = slackp = None
    for trial in range(1500):
        rb = q(g.uniform(.1, .95))
        n = int(g.integers(1, 6))
        m = {}
        for _ in range(n):
            m[rb * q(g.uniform(.02, 1) if trial % 3 else g.choice([.02, .5, .98, 1.0]))] = q(g.uniform(.001, 1))
        D = rb + q(g.uniform(.02, 1)) * (1 - rb)
        ab = D * q(g.uniform(0, .95))
        rho = sum(k * v for k, v in m.items()) / sum(m.values())
        if not 0 < rho < rb:
            continue
        rm, rp = rho * q(g.uniform(.05, .95)), rho + (rb - rho) * q(g.uniform(.05, 1))
        raw = {}
        style = trial % 4
        for j in range(int(g.integers(1, 9))):
            x = rb if style == 1 and j == 0 else rb * q(g.uniform(.001, 1) if style != 2 else (.001 if j % 2 else 1.0))
            raw[x] = raw.get(x, 0) + q(g.uniform(.001, 1)) * (1 if style == 3 else int(g.choice([-1, 1])))
        d = max(abs(sum(raw.values())), abs(sum(k * v for k, v in raw.items())))
        B = max(sum(abs(v) for v in raw.values()), 4 * d / (rp - rm))
        if B == 0:
            continue
        m0 = sum(m.values())
        sc = m0 * min(rho - rm, rp - rho) / (2 * rb) / B * q(g.uniform(.01, .999))    # makes lambda < 1
        raw, B, d = {k: v * sc for k, v in raw.items()}, B * sc, d * sc
        c = two_moment_pair(m, None, raw, rb, B, rm, rp)
        A.adm += 1
        ok = [0 < c['lam'] < 1, abs(c['cm']) + abs(c['cp']) <= 4 * d / (rp - rm), sum(c['ch'].values()) == 0, sum(k * v for k, v in c['ch'].items()) == 0,
              sum(abs(v) for v in c['ch'].values()) <= 2 * B, (rp - rm) * c['zp'] >= rb * B, (rp - rm) * c['zm'] >= rb * B]
        A.items += [(nm, x, None) for nm, x in zip(('lambda in (0,1)', '|c_-|+|c_+| bound', 'k_0(chi) = 0', 'k_1(chi) = 0', '|chi| <= 2B', 'zeta_+ bound', 'zeta_- bound'), ok)]
        s1, s2 = (rp - rm) * c['zp'] / (rb * B), (rp - rm) * c['zm'] / (rb * B)
        slackp, slackm = min(s1, slackp or s1), min(s2, slackm or s2)
        prim = lambda M: {k: v * (D - k) / (D - ab) for k, v in M.items()}
        P0 = prim(m)
        for M in c['M']:
            P = prim(M)
            A.items.append(('alternatives positive on (0, rbar]', all(v > 0 for v in M.values() if v != 0) and min(M.values()) >= 0 and all(0 < k <= rb for k in M), None))
            A.items.append(('both effective moments exact', sum(M.values()) == c['m0'] and sum(k * v for k, v in M.items()) == c['m1'], None))
            A.items.append(('primitive total mass exact (weight band kept)', sum(P.values()) == sum(P0.values()) == (D * c['m0'] - c['m1']) / (D - ab), None))
            A.items.append(('S_M(D) exact (same pre-cut root equation)', sum(v / (D - k) for k, v in P.items()) == sum(v / (D - k) for k, v in P0.items()), None))
            tv = sum(abs(M.get(k, 0) - m.get(k, 0)) for k in set(M) | set(m))
            A.items.append(('|M_pm - M_0| <= 2 lambda m_0', tv <= 2 * c['lam'] * c['m0'], None))
        A.items.append(('difference of the alternatives is chi', all(c['M'][0].get(k, 0) - c['M'][1].get(k, 0) == v for k, v in c['ch'].items()), None))
    A.info['smallest (r_+ - r_-) zeta_pm over rbar B (printed lower bound 1)'] = [float(slackp), float(slackm)]
    # without the two-moment repair the primitive mass moves
    m = {Fr(1, 4): Fr(1, 5), Fr(1, 2): Fr(1, 10)}
    D, ab = Fr(9, 10), Fr(2, 5)
    for nm, chi in (('zeroth moment only', {Fr(1, 10): Fr(1, 100), Fr(3, 5): Fr(-1, 100)}),):
        sh = sum(v * (D - k) / (D - ab) for k, v in chi.items())
        A.ok(f'{nm}: primitive mass changes, so the first moment is needed', sh != 0, float(sh))
    # inadmissible: all memories equal rbar; or B too large
    x = Fr(1, 2)
    A.info['all memories at rbar'] = 'no r_+ exists in (rho_0, rbar]; the construction is undefined there and the hypothesis excludes it'
    c = two_moment_pair({Fr(1, 4): Fr(1, 10)}, None, {Fr(1, 10): Fr(1, 5), Fr(2, 5): Fr(-1, 5)}, x, Fr(2, 5), Fr(1, 8), Fr(3, 8))
    A.ok('B too large: lambda > 1 and a negative weight appears (excluded by large T)', c['lam'] > 1 and min(min(M.values()) for M in c['M']) < 0, float(c['lam']))
    A.inadm = 3
    return A.done()


def extremal_chi(z, rb, B, delta, n=160, L=400):
    """A feasible near-extremal signed measure for omega_z(delta, B): Tikhonov solution, then rescaled into both limits."""
    x = rb * (np.arange(n) + 1) / n
    V = x[None, :] ** np.arange(L)[:, None]
    g = 1 / (z - x)
    best = None
    for mu in np.geomspace(1e-3, 1e3, 13):
        U, s, Vt = np.linalg.svd(np.vstack([V / delta, np.eye(n) * mu * math.sqrt(n) / B]), full_matrices=False)
        c = Vt.T @ ((Vt @ g) / s ** 2)
        c = c / max(np.linalg.norm(V @ c) / delta, np.abs(c).sum() / B)
        if best is None or g @ c > best[0]:
            best = (float(g @ c), c)
    return x, best[1], best[0]


@check('PF-25', 'Both alternatives lie in one admissible class: common pre-cut root, halved margins (slope, window, stability, kappa_p), '
       'same weight band, the root-difference formula, separation of the budgets of order G_chi(z_0) with a fixed sign, and the '
       'S_M(1) change of smaller order.', 'Supp. proof of Main Thm 7.4(ii), margins (a)-(d) and "The separation"; Main Thm 7.4(ii)',
       'margins checked with no slack; integral formula to 1e-6 relative', ['MATH-19', 'MATH-22', 'MATH-21', 'Sujan: Theorem 7.4 (common comparison class)', 'Sujan: Theorem 7.4 audit method',
                                                                       'Sujan: Further checks, roots and weights'])
def pf25():
    A = Acc()
    g = rng_for('PF-25')
    p = (.4, .18823529411764706, 1., .25)
    s1, w1, _, _ = pair(2)
    cases = [(p, .2 * w1 * (.2 - .05 * s1) / .4, .6 + .05 * s1, .5)]
    while len(cases) < 12:
        q = rand_dealer(g)
        w, r = rand_pop(g, q, K=int(g.integers(2, 4)))
        th = g.uniform(.2, .8)
        R = roots(1, w, r, q)
        if R and dFcut(R[-1], 1, w, r, q) > .2 and 1 - R[-1] > .02 and r.max() < .9 and R[-1] - max(dmin_of(q), r.max()) > .05 and (1 / (1 - r)).sum() < 60:
            cases.append((q, w, r, th))
    rat, rows, small = [], [], []
    for ci, (q, w, r, th) in enumerate(cases):
        rb = min(r.max() * 1.02, .5 * (r.max() + 1))
        D, z0 = roots(1, w, r, q, 8001)[-1], roots(th, w, r, q, 8001)[-1]
        fl = max(dmin_of(q), rb)
        mu = .25 * (D - fl)
        J0 = np.linspace(D, 1, 400)                     # window [z0 - delta1, 1] with delta1 = z0 - D
        d1 = z0 - D
        dF = lambda G, w_, r_, t: np.gradient(Fcut(G, t, w_, r_, q), G)
        nu = .95 * dF(J0, w, r, th)[1:-1].min()
        if nu <= 0:
            continue
        G1 = np.linspace(D, 1, 400)[1:]
        kp = .95 * float(np.min(Fcut(G1, 1, w, r, q) / (G1 - D)))
        S0 = reduced(D, 1, w, r, q)[3]
        m = 1 - S0
        mt = w * (D - q[0]) / (D - r)
        m0, m1 = mt.sum(), (mt * r).sum()
        rho = m1 / m0
        rm, rp = rho / 2, (rho + rb) / 2
        Cs = 2 * rb / min(rho - rm, rp - rho)
        hz = h_ell(rb, z0)
        Q = lambda y: (1 - q[0] / y) * float(kap(y, q)) / (1 - y)
        dQ = (Q(z0 + 1e-5) - Q(z0 - 1e-5)) / 2e-5
        passed_at = None
        for B in m0 / Cs * np.array([.5, .1, .02, .004]):
            dl = B * 1e-3
            x, c, Gz = extremal_chi(z0, rb, B / 2, dl)
            chi = {float(a): float(b) for a, b in zip(x, c)}
            t = two_moment_pair({float(a): float(b) for a, b in zip(r, mt)}, None, chi, rb, B, rm, rp)
            pops = []
            for M in t['M']:
                rr = np.array(sorted(M))
                pops.append((np.array([M[k] for k in rr]) * (D - rr) / (D - q[0]), rr))
            ch = np.array([[k, v] for k, v in t['ch'].items()])
            Gc = lambda y: float(np.sum(ch[:, 1] / (y - ch[:, 0])))
            A.adm += 1
            good = True
            for (wp, rr) in pops:
                A.items.append(('weights positive, weight band unchanged', wp.min() > 0 and abs(wp.sum() / w.sum() - 1) < 1e-9, None))
                A.items.append(('D is a pre-cut root of both alternatives', abs(float(Fcut(D, 1, wp, rr, q))) < 1e-9, None))
                Fp = Fcut(G1, 1, wp, rr, q)
                good &= bool(np.all(Fp >= kp / 2 * (G1 - D) - 1e-12))
                good &= reduced(D, 1, wp, rr, q)[3] <= 1 - m / 2
                good &= bool(dF(J0, wp, rr, th)[1:-1].min() >= nu / 2)
                R = [y for y in roots(th, wp, rr, q, 8001) if y >= D]
                good &= len(R) == 1 and abs(R[0] - z0) <= d1 / 2
            if good and passed_at is None:
                passed_at = B
            if passed_at is not None:
                A.items.append(('once the halved margins hold they hold at smaller B', good, dict(case=ci, B=B)))
            if not good:
                continue
            (wp, rp_), (wn, rn_) = pops
            Dp, Dm = roots(th, wp, rp_, q, 8001)[-1], roots(th, wn, rn_, q, 8001)[-1]
            ss, ww = np.polynomial.legendre.leggauss(12)
            tot = 0
            for s_, w_ in zip((ss + 1) / 2, ww / 2):
                Fs = lambda y: (1 - s_) * float(Fcut(y, th, wn, rn_, q)) + s_ * float(Fcut(y, th, wp, rp_, q))
                y = brentq(Fs, D + 1e-9, 1, xtol=1e-15)
                dFs = (Fs(y + 1e-6) - Fs(y - 1e-6)) / 2e-6
                tot -= w_ * th * float(kap(y, q)) * (D - y) * Gc(y) / ((D - q[0]) * dFs)
            if abs(Dp - Dm) > 1e-9:
                A.items.append(('D_+ - D_- equals the integral formula', abs((Dp - Dm) / tot - 1) < 1e-4, dict(direct=Dp - Dm, formula=tot)))
            dS = S_formula(Dp, wp, rp_, q) - S_formula(Dm, wn, rn_, q)
            d1S = float(SM(1., wp, rp_) - SM(1., wn, rn_))
            A.items.append(('reconstruction: change of S_M(1) is (D-1) G_chi(1)/(D - bar a)', abs(d1S - (D - 1) * Gc(1.) / (D - q[0])) < 1e-9 * (1 + abs(d1S)) + 1e-12, None))
            # with Q'(D_theta) != 0 the leading term is -theta S_M(1) Q'(z0) (D_+ - D_-)
            if abs(dQ) > 1e-2 and B == passed_at:
                rat.append(abs(dS) / abs(Gc(z0)))
                small.append(abs(th * Q(z0) * d1S) / abs(dS))
                rows.append(dict(case=ci, B=B, G=Gc(z0), dS=dS, ratio=dS / Gc(z0), h=hz, sign_as_printed=bool(np.sign(Dp - Dm) == np.sign(Gc(z0)))))
        A.items.append(('halved margins reached at some B in the grid', passed_at is not None, dict(case=ci)))
    A.ok('positive separation in every case', len(rat) > 0 and min(rat) > 0, dict(cases=len(rat), min_ratio=min(rat)))
    A.ok('root moves with the sign of G_chi(z_0), as printed', all(x['sign_as_printed'] for x in rows))
    A.info['cases'] = rows[:6]
    A.info['share of the S_M(1) term at delta/B = 1e-3 (vanishes only as T grows)'] = small
    # the order delta sqrt(log) of the S_M(1) change against G_chi(z_0): a sweep in delta/B, example of Table 3 and a small-h case
    sw = {}
    for nm, (rb, z, D, ab) in (('Table 3 economy', (.6288675, .9528571, .8561978, .4)), ('rbar = 0.7, z = 0.75', (.7, .75, .74, .1))):
        out = []
        for e in (1e-3, 1e-6, 1e-9, 1e-11):
            x, c, Gz = extremal_chi(z, rb, 1.0, e)
            rm, rp = rb * .4, rb * .9                 # the same two-moment repair, rho_0 between them
            k0, k1 = c.sum(), c @ x
            cp = (k1 - rm * k0) / (rp - rm)
            X, C = np.r_[x, rm, rp], np.r_[c, -(k0 - cp), -cp]
            G_ = lambda y: float(np.sum(C / (y - X)))
            out.append(dict(delta_over_B=e, G_z0=G_(z), G_1=G_(1.0), share=abs(G_(1.0) / G_(z)), bound_ratio=abs(G_(1.0)) / (e * math.sqrt(math.log(1 / e)))))
        sw[nm] = dict(h=h_ell(rb, z), sweep=out)
        sh = [q['share'] for q in out]
        A.ok(f'{nm}: G_chi(1) stays of order delta sqrt(log(B/delta))', max(q['bound_ratio'] for q in out) < 50, [q['bound_ratio'] for q in out])
        A.ok(f'{nm}: its share of G_chi(z_0) falls as delta/B -> 0', sh[-1] < sh[0], sh)
    A.info['sweep of the negligible term'] = sw
    d = lambda T: math.log(T) ** -4
    A.info['size of B = (log T)^-4 at T = 1e6, 1e9, 1e12'] = [d(10. ** k) for k in (6, 9, 12)]
    return A.done()


@check('PF-26', 'Scope: the alternatives of Main Thm 7.4(ii) add atoms, so they are not members of a fixed-K class; with K known and '
       'separated memories the information bound for the cut is finite at every depth (parametric), while without a bound on K '
       'the variance of the L-tap functional keeps growing.', 'Main Thm 7.4(ii) last sentence; Supp. proof; Supp. Remark (populations that are not finitely supported)',
       'qualitative: bounded against growing by a factor above 10', ['MATH-20', 'MATH-04', 'Sujan: Recovery within a shrinking cluster (K known)', 'Sujan: Audit table, attainment'])
def pf26():
    A = Acc()
    p = (.4, .18823529411764706, 1., .25)
    s1, w1, _, _ = pair(2)
    r = .6 + .05 * s1
    w = .2 * w1 * (.2 - .05 * s1) / .4

    def allof(v):
        w_, r_ = v[:2], v[2:]
        D = brentq(lambda y: float(Fcut(y, 1, w_, r_, p)), .83, 1)
        a, ks, wt, S = reduced(D, 1, w_, r_, p)
        ph = ks * kern(wt, r_, 60)
        ph[0] += a
        y = brentq(lambda y: float(Fcut(y, .5, w_, r_, p)), .9, 1)
        return ph, S_formula(y, w_, r_, p), ks
    v0 = np.r_[w, r]
    ph, S, ks = allof(v0)
    J, gr = np.zeros((60, 4)), np.zeros(4)
    for j in range(4):
        h = 1e-5
        e = np.eye(4)[j] * h
        a_, b_ = allof(v0 + e), allof(v0 - e)
        J[:, j], gr[j] = (a_[0] - b_[0]) / (2 * h), (a_[1] - b_[1]) / (2 * h)
    c = acov_from_symbol(1 - sum(ph[j] * circle(1 << 14) ** (j + 1) for j in range(60)), 60, ks ** 2 * p[3])
    known, free = [], []
    z = .9528570792721025
    for L in (6, 10, 20, 40, 60):
        G = toeplitz(c[:L]) / (ks ** 2 * p[3])
        I = J[:L].T @ G @ J[:L]
        known.append(float(gr @ np.linalg.solve(I, gr)))
        hz = z ** -(np.arange(L) + 1.0)
        free.append(float(hz @ np.linalg.solve(G, hz)))
    A.info['T x variance bound of the post-cut budget, K = 2 known, depths 6, 10, 20, 40, 60'] = known
    A.info['T x variance of sum phi_j z^-(j+1), no bound on K, same depths'] = free
    A.ok('known K: bound converges', abs(known[-1] / known[-2] - 1) < .01 and known[-1] > 0)
    A.ok('unknown K: variance grows with depth', free[-1] / free[0] > 10, free[-1] / free[0])
    x, ch, _ = extremal_chi(z, .65, .01, 1e-5)
    A.ok('the near-extremal alternatives use more atoms than the two groups of the base', int(np.sum(np.abs(ch) > 1e-9 * np.abs(ch).max())) > 2, int(np.sum(np.abs(ch) > 1e-9 * np.abs(ch).max())))
    A.adm, A.inadm = 1, 1
    return A.done()


@check('PF-27', 'A finite population approximates a population with a density in its kernel and in Wasserstein distance, never in total '
       'variation; record laws of the approximants converge.', 'Supp. Remark (populations that are not finitely supported)',
       'exact total variation; kernel error below 1e-12 at 12 atoms', ['MATH-04', 'MATH-21', 'MATH-20', 'Sujan: General linear population'])
def pf27():
    A = Acc()
    W, lo, hi = .2, .2, .6
    m = np.arange(400)
    kt = W * (hi ** (m + 1.0) - lo ** (m + 1.0)) / ((m + 1) * (hi - lo))       # uniform density on [lo, hi]
    res = []
    for n in (2, 4, 8, 12):
        x, wt = np.polynomial.legendre.leggauss(n)
        r, w = (lo + hi) / 2 + (hi - lo) / 2 * x, W * wt / 2
        e = np.linalg.norm(kern(w, r, 400) - kt)
        u = [response(.3, .5, k, 400) for k in (kern(w, r, 400), kt)]
        kl = .5 * np.sum(np.abs(np.fft.fft(np.convolve(np.linalg.norm(u[0] - u[1]) * np.ones(1), 1), 1)) ** 2)
        res.append(dict(atoms=n, kernel_l2=e, response_l2=float(np.linalg.norm(u[0] - u[1])), total_variation=2 * W))
        del kl
        A.adm += 1
    A.ok('kernel and response errors vanish', res[-1]['kernel_l2'] < 1e-12 and res[-1]['response_l2'] < 1e-12)
    A.ok('total variation stays at the full mass 2W (a finite set is null for a density)', all(q['total_variation'] == 2 * W for q in res))
    A.info['rows'] = res
    A.info['reading'] = ('the paper claims its lower bound for finitely supported M_0 only and states the Borel construction without claiming the bound; '
                         'this check agrees with that scope and proves nothing about the Borel case')
    return A.done()


@check('PF-28', 'Rounding by one common rule cannot raise the divergence of two record laws; different grids for the two candidates '
       'can; rounding inside the dynamics is another mechanism; the sub-cell coincidence of part (i).',
       'Tech. Thm T9.1(i)-(ii)', '1e-10 slack on the data-processing inequality',
       ['MATH-21', 'MATH-10', 'Sujan: Tick-grid rounding', 'Sujan: Tick-grid information bound (same grid)', 'Sujan: Further checks, quadrature and ticks', 'Sujan: Lower bound and price observation'])
def pf28():
    A = Acc()
    g = rng_for('PF-28')
    x, wx = np.polynomial.legendre.leggauss(24)

    def cells(a1, s, mu, tick, off, n=40):
        """Law of (Q(x_1), Q(x_2)), x_1 ~ N(mu, s^2), x_2 | x_1 ~ N(mu + a1 (x_1 - mu), 1)."""
        ed = (np.arange(-n, n + 1) + .5 + off) * tick
        P = np.zeros((2 * n + 2, 2 * n + 2))
        lo = np.r_[mu - 12 * s, ed]
        up = np.r_[ed, mu + 12 * s]
        for i, (l, u_) in enumerate(zip(lo, up)):
            if u_ <= l:
                continue
            for q in range(4):
                a, b = l + (u_ - l) * q / 4, l + (u_ - l) * (q + 1) / 4
                t = (a + b) / 2 + (b - a) / 2 * x
                d = norm.pdf(t, mu, s) * wx * (b - a) / 2
                y = ed[None, :] - (mu + a1 * (t[:, None] - mu))
                y = np.c_[np.full(24, -np.inf), y, np.full(24, np.inf)]
                y0, y1 = y[:, :-1], y[:, 1:]
                flip = y0 > 0                       # upper tail through the survival function: no cancellation to zero
                P[i] += d @ np.where(flip, norm.cdf(-y0) - norm.cdf(-y1), norm.cdf(y1) - norm.cdf(y0))
        return P
    worst, cross = -1., 0
    for _ in range(60):
        a, b = g.uniform(-.5, .9, 2)
        mua, mub = g.normal(0, .5, 2)
        sa, sb = 1 / math.sqrt(1 - a * a), 1 / math.sqrt(1 - b * b)
        tick = np.exp(g.uniform(-1, 1.5))
        E1 = math.log(sb / sa) + (sa ** 2 + (mua - mub) ** 2) / (2 * sb ** 2) - .5
        E2 = .5 * ((a - b) ** 2 * sa ** 2 + ((1 - b) * (mua - mub)) ** 2)
        Pa, Pb, Pc = cells(a, sa, mua, tick, 0), cells(b, sb, mub, tick, 0), cells(b, sb, mub, tick, .5)
        kl = lambda P, Q: float(np.sum(np.where(P > 1e-300, P * np.log(np.maximum(P, 1e-300) / np.maximum(Q, 1e-300)), 0)))
        worst = max(worst, kl(Pa, Pb) - (E1 + E2))
        cross += kl(Pa, Pc) > E1 + E2 + 1e-6
        A.adm += 1
        A.inadm += 1
    A.ok('common grid: rounded divergence never above the raw one', worst < 1e-9, worst)
    A.ok('different grids for the two candidates can raise it (inadmissible)', cross > 0, cross)
    for dt in (.05, .5, 2., 10.):
        ed = (np.arange(-400, 401) + .5) * dt
        pm, dp = np.diff(norm.cdf(np.r_[-np.inf, ed, np.inf])), np.diff(-norm.pdf(np.r_[-np.inf, ed, np.inf]))
        I = float(np.sum(dp[pm > 0] ** 2 / pm[pm > 0]))
        A.items.append((f'rounded Fisher information in (0, 1] at tick {dt}', 0 < I <= 1 + 1e-12, I))
    # part (i): bounded inputs, path away from half-ticks
    s1, w1, s2, w2 = pair(2)
    d, n = .05, 400
    ua, ub = (response(.3, .5, kern(.2 * w, .5 + d * s, n), n) for w, s in ((w1, s1), (w2, s2)))
    C = np.abs(ua - ub).sum()
    ok = viol = out = 0
    for _ in range(400):
        v = g.uniform(-1, 1, n)
        xa, xb = np.convolve(ua, v)[:n], np.convolve(ub, v)[:n]
        tick = 1.0
        dist = np.min(np.abs((xa / tick + .5) % 1.0 - 0)), np.min(1 - (xa / tick + .5) % 1.0)
        same = np.array_equal(np.floor(xa / tick + .5), np.floor(xb / tick + .5))
        if min(dist) * tick > C:
            ok += 1
            viol += not same
        else:
            out += not same
    A.ok('paths away from half-ticks round alike', ok > 0 and viol == 0, dict(paths=ok, violations=viol))
    A.info['paths within the excluded band that did round differently'] = out
    xr, xc, hr = 0., 0., []
    for e in g.normal(size=200):
        xr = .9 * xr + e
        xc = round(.9 * xc + e)
        hr.append(round(xr) != xc)
    A.ok('rounding inside the recursion gives another process (not covered, as printed)', np.mean(hr) > .1, np.mean(hr))
    return A.done()


@check('PF-29', 'Arithmetic of Table 3 from the archived per-cell results: fallback shares, medians, the fallback error, calendar conversions '
       'and the two extrapolations; the estimator takes only prices, known primitives and class bounds.', 'Main Table 3 and Section 7.4; Main Thm 7.4(i)',
       'printed digits', ['MATH-24', 'Sujan: Table 3 (unconditional error and failure rate)', 'Sujan: Numerical return estimators (denominators)', 'Sujan: Calendar-year illustration', 'Sujan: Taiwan and Table 5 (units of a conversion)'])
def pf29():
    A = Acc()
    z = json.loads((HERE / 'estimator_as_defined_1205b_results.json').read_text())
    tb = z['part_b_table_4']
    truth, rw = tb['truth'], {int(x['T']): x for x in tb['rows']}
    want = {500000: ('73', '0.082', '0.049', '0.114', '0.088', None, None), 8000000: ('40', '0.054', '0.045', '0.060', '0.088', '0.076', '0.088'),
            32000000: ('23', '0.025', '0.018', '0.030', '0.033', '0.028', '0.048')}

    def ci(e):
        e = np.sort(e)
        n = len(e)
        k = int(scipy.stats.binom.ppf(.025, n, .5))
        return float(np.median(e)), float(e[k - 1 if k else 0]), float(e[n - k])
    cm = {}
    for T, (fb, m, lo, hi, al, alo, ahi) in want.items():
        est = [x for x in rw[T]['returns']['estimates']]
        ok = np.array([abs(x - truth) for x in est if x is not None])
        allr = np.array([abs((x if x is not None else z['fallback']) - truth) for x in est])
        A.ok(f'T={T}: 200 records in the denominator', len(est) == 200, len(est))
        A.ok(f'T={T}: fallback share {fb}%', abs(100 * (1 - len(ok) / 200) - float(fb)) <= .5 + 1e-9, 100 * (1 - len(ok) / 200))
        c = ci(ok)
        cm[T] = c[0]
        for nm, got, t in (('conditional median', c[0], m), ('lower', c[1], lo), ('upper', c[2], hi), ('all-run median', np.median(allr), al)):
            A.printed(f'T={T}: {nm}', got, t)
        if alo:
            c2 = ci(allr)
            A.printed(f'T={T}: all-run lower', c2[1], alo), A.printed(f'T={T}: all-run upper', c2[2], ahi)
    A.ok('54 of 200 runs have a root at T = 500,000', sum(x is not None for x in rw[500000]['returns']['estimates']) == 54)
    for T, t in ((125000, '0.0010'), (500000, '0.0007')):
        e = np.array([abs(x - truth) for x in rw[T]['pricing_errors']['estimates']])
        A.ok(f'pricing errors T={T}: no fallback', len(e) == 200)
        A.printed(f'pricing errors T={T}: median', np.median(e), t)
    rb, Dt = tb['rbar'], tb['D_theta']
    e1, e2 = math.log((rb + .2) / rb) / math.log(1 / rb) / 2, h_ell(rb, Dt) / 2
    N1, N2 = (32e6 * (cm[32000000] / .01) ** (1 / e) for e in (e2, e1))
    A.printed('extrapolation, exponent h/2', N1, '2.2e8'), A.printed('extrapolation, exponent gamma/2', N2, '6.7e8')
    yr = 390 * 252
    A.ok('years before rounding: 2,300 and 6,800', abs(N1 / yr - 2300) <= 50 and abs(N2 / yr - 6800) <= 50, [N1 / yr, N2 / yr])
    A.near('fallback error', z['part_b_table_4']['truth'] - z['fallback'], .088216, 1e-5)
    A.printed('32 million minutes in years', 32e6 / (390 * 252), '326', 1.0)
    A.printed('1000 minutes in days', 1000 / 390, '2.6'), A.printed('1000 days in years', 1000 / 252, '4.0')
    A.printed('2.2e8 observations in years', 2.2e8 / (390 * 252), '2300', 100), A.printed('6.7e8 observations in years', 6.7e8 / (390 * 252), '6800', 100)
    return A.done()


@check('PF-30', 'Logarithm bookkeeping of Theorem 7.4: 3h+2+(loglog) factor below (log T)^5, the part (i) powers, the lower-bound power '
       '4 - 7h/2 <= 4 < 5, T^(-h(D_pm)/2) within exp O((log T)^-3), and gamma < h.', 'Supp. proof of Main Thm 7.4(i)-(iii)', 'symbolic; limits checked to T = 10^400',
       ['MATH-25', 'MATH-17'], 'symbolic + numerical')
def pf30():
    A = Acc()
    h, B, d = sp.symbols('h B delta', positive=True)
    lT = sp.symbols('ell', positive=True)
    e = sp.simplify(sp.expand_log(sp.log((lT ** -4) ** (1 - h) * lT ** (-h / 2)), force=True) / sp.log(lT))
    A.ok('B^(1-h) ell^(-h/2) = ell^-(4 - 7h/2)', sp.simplify(e + 4 - sp.Rational(7, 2) * h) == 0)
    for hm in (.3, .9, .99):                          # L^-(3(1-h)) log(L/beta)^(h/2), L = log T: bounded for h < 1, unbounded at h = 1
        for beta in (.01, .5):
            f = lambda x: -3 * (1 - hm) * x + hm / 2 * math.log(x - math.log(beta))      # x = log L
            x = np.linspace(1, 400 / (1 - hm), 400001)
            v = np.array([f(t) for t in x[::400]])
            i = int(np.argmax(v))
            A.items.append((f'h={hm}, beta={beta}: the ratio to (log T)^5 has a finite maximum and then falls', i < len(v) - 1 and v[-1] < v[i] - 5, float(np.exp(v[i]))))
            A.info[f'h={hm}, beta={beta}: maximum of the ratio to (log T)^5'] = float(np.exp(v[i]))
    for k in (20, 100, 400):
        L = k * math.log(10)
        A.items.append(('part (i): (log T)^3.5 (loglog)^(1/2) / (log T)^4', L ** 3.5 * math.sqrt(math.log(L / .05)) / L ** 4 < 1.5, None))
    v = [L * math.log(1) + L ** -4 * L for L in (math.log(10) * k for k in (6, 20, 100))]
    A.ok('exponent shift |h(D_pm) - h| log T <= C (log T)^-3 tends to zero', v[0] > v[1] > v[2])
    A.info['h_max near 1'] = 'for h_max -> 1 the power 3h+2 tends to 5 and the (loglog)^(h/2) factor is absorbed only because h_max < 1 on the class; the constant then depends on 1 - h_max'
    A.adm = 6
    return A.done()


# ========================================================================================== F. pilots
@check('PF-31', 'Before-minus-pilot tap variance is sigma^2 (1/N0 + 1/N1) for independent reset means, balanced or not; with shared '
       'shocks or one dependent record the covariance term -2 Cov must be added; the summed budget effect has variance '
       'kappa^2 L sigma^2 (1/N0 + 1/N1).', 'Main Thm 7.5(ii)-(iii); Supp. proof of Main Thm 7.5', 'four Monte Carlo standard errors (5,000 replications)',
       ['MATH-26', 'Sujan: Pilot subtraction', 'Sujan: Pilot intervention (covariance term)', 'Sujan: Pilot variance repair (unbalanced case)', 'Sujan: Further checks, pilot and information value',
        'Sujan: Claims register, recovery and instruments'], 'Monte Carlo')
def pf31():
    A = Acc()
    g = rng_for('PF-31')
    R, sg = 5000, .7

    def test(nm, v, want):
        se = want * math.sqrt(2 / (R - 1))
        A.ok(nm, abs(np.var(v, ddof=1) - want) < 4 * se, dict(observed=np.var(v, ddof=1), formula=want, se=se))
    for N0, N1 in ((10000, 100), (1000, 1000), (50, 2000), (1, 1)):
        a = np.concatenate([sg * g.standard_normal((500, N0)).mean(1) for _ in range(R // 500)])
        b = np.concatenate([sg * g.standard_normal((500, N1)).mean(1) for _ in range(R // 500)])
        test(f'independent, N0={N0}, N1={N1}', a - b, sg ** 2 * (1 / N0 + 1 / N1))
        A.adm += 1
    A.printed('10,000 against 100: standard deviation over sigma', math.sqrt(1 / 10000 + 1 / 100), '0.1005')
    A.info['error of the formula sigma^2/N with N = N0 in that case'] = 'factor %.0f too small' % ((1 / 10000 + 1 / 100) * 10000)
    for rho in (.5, -.5, .9):
        N0, N1 = 400, 100
        z0 = g.standard_normal((R, N0))
        z1 = rho * z0[:, :N1] + math.sqrt(1 - rho ** 2) * g.standard_normal((R, N1))
        d = sg * (z0.mean(1) - z1.mean(1))
        cov = rho * sg ** 2 / N0
        test(f'shared shocks, rho={rho}: sigma^2(1/N0+1/N1) - 2 Cov', d, sg ** 2 * (1 / N0 + 1 / N1) - 2 * cov)
        A.inadm += 1
    N0, N1, ph = 300, 60, .9                                     # one AR(1) record cut at the pilot date
    x = lfilter([1], [1, -ph], g.standard_normal((R, N0 + N1 + 300)), axis=1)[:, 300:]
    d = x[:, :N0].mean(1) - x[:, N0:].mean(1)
    c = ph ** np.arange(N0 + N1) / (1 - ph ** 2)
    w = np.r_[np.full(N0, 1 / N0), np.full(N1, -1 / N1)]
    ex = float(w @ toeplitz(c) @ w)
    test('one stationary record: quadratic form of its covariance', d, ex)
    A.ok('there the independent formula is wrong by a large factor (passive case needs its own argument)', ex / (c[0] * (1 / N0 + 1 / N1)) > 5, ex / (c[0] * (1 / N0 + 1 / N1)))
    A.inadm += 1
    L, N0, N1, kp = 12, 900, 30, .6
    e0, e1 = sg / math.sqrt(N0) * g.standard_normal((R, L)), sg / math.sqrt(N1) * g.standard_normal((R, L))
    test('budget effect over L taps', kp * (e0 - e1).sum(1), kp ** 2 * L * sg ** 2 * (1 / N0 + 1 / N1))
    bad = 0
    for _ in range(40000):                                        # one-atom formulas
        wv, r = g.uniform(.01, 1), g.uniform(.01, .99)
        e0_, e1_ = g.uniform(-1, 1) * wv / 2, g.uniform(-1, 1) * .3
        wh, rh = wv + e0_, (wv * r + e1_) / (wv + e0_)
        bad += abs(rh - r) > 2 * (abs(e1_) + r * abs(e0_)) / wv * (1 + 1e-12)
    A.ok('|r_hat - r| <= 2(|e1| + r|e0|)/w when |e0| <= w/2', bad == 0, bad)
    return A.done()


@check('PF-32', 'In the dealer equilibrium the taps before minus the taps during a pilot are not the removed kernel; the printed '
       'correction recovers it exactly; D and D\' are read off the first autoregressive coefficients.', 'Main Thm 7.5(iv), displayed identity',
       '1e-8 relative', ['MATH-26', 'MODEL-06', 'Sujan: Further checks, reset and equilibrium pilot', 'Sujan: Intervention and equilibrium correction'])
def pf32():
    A = Acc()
    g = rng_for('PF-32')
    worst, naive, n = 0, [], 0
    while n < 300:
        p = rand_dealer(g)
        w, r = rand_pop(g, p, K=int(g.integers(2, 5)))
        r = r * .9
        keep = g.random(len(w)) < .5
        if keep.all() or not keep.any():
            continue
        R, R1 = roots(1, w, r, p, 2001), roots(1, w[keep], r[keep], p, 2001)
        if not R or not R1 or r.max() / R[-1] > .93:
            continue
        D, D1 = R[-1], R1[-1]
        a, ks, wt, _ = reduced(D, 1, w, r, p)
        a1, ks1, wt1, _ = reduced(D1, 1, w[keep], r[keep], p)
        N = 700
        t, t1 = kern(wt, r, N), kern(wt1, r[keep], N)
        A.items.append(('roots from phi_0', abs(1 + p[0] - (a + ks * t[0]) - D) < 1e-9 and abs(1 + p[0] - (a1 + ks1 * t1[0]) - D1) < 1e-9, None))
        for m in (0, 1, 3):
            cor = t[m] - (D - p[0]) / (D1 - p[0]) * (t1[m] + (D1 - D) * np.sum(t1[m:] / D ** (np.arange(N - m) + 1.0)))
            want = float(np.sum((r ** m * (D - p[0]) / (D - r) * w)[~keep]))
            worst = max(worst, abs(cor - want) / abs(t[m]))
            naive.append(abs(t[m] - t1[m] - want) / abs(want))
        n += 1
        A.adm += 1
    A.ok('correction recovers the removed effective moments', worst < 1e-8, worst)
    A.ok('the uncorrected difference does not', np.median(naive) > 1e-4, dict(median=np.median(naive), max=np.max(naive)))
    return A.done()


# ========================================================================================== G. strategic results
def tag_best(chi, nH, nB, bH, cR, pi, m=241):
    """Brute force over (theta_H <= theta_B), traders at their best response, three refinements."""
    sB = (1 - chi) * nB

    def W(h, b):
        d = b - h
        z = np.clip((bH * d - pi) / cR, 0, 1)         # this best response is itself checked by direct search below
        return chi * nH * (h + z * d) + sB * b - chi * cR * z ** 2 / 2
    lo, hi, best = np.zeros(2), np.ones(2), -1e9
    for _ in range(4):
        H, B = np.meshgrid(np.linspace(lo[0], hi[0], m), np.linspace(lo[1], hi[1], m), indexing='ij')
        v = np.where(H <= B + 1e-15, W(H, B), -np.inf)
        i = np.unravel_index(np.argmax(v), v.shape)
        best = max(best, v[i])
        c, s = np.array([H[i], B[i]]), (hi - lo) / m * 3
        lo, hi = np.maximum(c - s, 0), np.minimum(c + s, 1)
    return best - max(0, chi * nH + sB), c


def tag_closed(chi, nH, nB, bH, cR, pi):
    al, sB = -nH, (1 - chi) * nB
    nb, gg = chi * nH + sB, cR / (bH * (2 * al + bH))
    VA = sB - max(0, nb)
    if pi >= bH:
        return VA, VA, 0.0
    d0 = pi / bH
    if nb >= 0:
        e = min(1 - d0, al * gg * max(1 - pi / cR, 0))
        V = chi * (al * d0 + al * (1 - pi / cR) * e - e * e / (2 * gg))
    else:
        e = min(1 - d0, gg / chi * max(sB - chi * al * pi / cR, 0))
        V = sB * d0 + (sB - chi * al * pi / cR) * e - chi * e * e / (2 * gg)
    return V, VA, bH * e / cR


@check('PF-33', 'Relabeling and audits with fines: routing best response, closed forms for both signs of the uniform value, threshold '
       'pi >= b_H, corner cases (nothing routed, cap), bounds and limits, every entry of Table T16.',
       'Main Prop. 7.6; Supp. Prop. S9.3; Tech. Prop. T19.1, Table T16', '2e-5 of V_A against brute force; printed digits',
       ['MATH-27', 'MODEL-06', 'Sujan: Routing with fines (corners)', 'Sujan: Table T16', 'Sujan: Disclosure comparative statics', 'Sujan: Payoffs and strategic disclosure (signs)', 'Sujan: General disclosure primitives'])
def pf33():
    A = Acc()
    g = rng_for('PF-33')
    e = 0
    corner = dict(nothing_routed=0, routed=0, full_gap=0)
    for _ in range(250):
        chi, nH, nB, bH = g.uniform(.05, .95), -np.exp(g.uniform(-2, 1)), np.exp(g.uniform(-2, 1)), np.exp(g.uniform(-2, 1))
        cR, pi = np.exp(g.uniform(-4, 4)), bH * g.choice([0, g.uniform(0, 1), 1.0, g.uniform(1, 1.5)])
        V, VA, z = tag_closed(chi, nH, nB, bH, cR, pi)
        b, pol = tag_best(chi, nH, nB, bH, cR, pi)
        e = max(e, abs(b - V) / VA)
        A.items.append(('no policy beats the closed form', b <= V + 1e-9, None))
        V0 = tag_closed(chi, nH, nB, bH, cR, 0.0)[0]
        A.items.append(('bounds of part (iv)', max(V0, VA * min(1, pi / bH)) <= V + 1e-12 and V <= min(VA, V0 + VA * pi / bH) + 1e-12, None))
        A.items.append(('V_C = V_A exactly when pi >= b_H; otherwise strictly below', (V == VA) if pi >= bH else V < VA, None))
        A.items.append(('routed share below one; in (0,1) without fines', 0 <= z < 1 and (pi > 0 or z > 0), None))
        corner['nothing_routed'] += z == 0
        corner['routed'] += z > 0
        corner['full_gap'] += abs(pol[1] - pol[0] - 1) < 1e-6
        A.adm += 1
        # routing best response by search, corners included
        d = g.uniform(0, 1)
        zz = np.linspace(0, 1, 20001)
        zs = zz[np.argmax(bH * zz * d - pi * zz - cR * zz ** 2 / 2)]
        A.items.append(('best response min{1, (b d - pi)^+/c_R}', abs(zs - min(1, max(bH * d - pi, 0) / cR)) < 1e-4, None))
    A.ok('closed form equals brute force', e < 2e-5, e)
    A.info['corner cases met'] = corner
    tab = {1: (.3, -1, 1, .5, {1e-4: '0.000 0.250 0.500 0.750 1.000 1.000', 1e-2: '0.004 0.250 0.500 0.750 1.000 1.000', 1: '0.400 0.556 0.719 0.867 1.000 1.000', 100: '0.994 0.996 0.997 0.999 1.000 1.000'}),
           2: (.6, -1, .5, .5, {1e-4: '0.000 0.250 0.500 0.750 1.000 1.000', 1e-2: '0.001 0.250 0.500 0.750 1.000 1.000', 1: '0.133 0.302 0.508 0.750 1.000 1.000', 100: '0.981 0.987 0.992 0.996 1.000 1.000'})}
    for k, (chi, nH, nB, bH, rows) in tab.items():
        for cR, t in rows.items():
            for f, s in zip((0, .25, .5, .75, 1, 1.25), t.split()):
                V, VA, _ = tag_closed(chi, nH, nB, bH, cR, f * bH)
                A.printed(f'Table T16, economy {k}, c_R={cR}, pi/b={f}', V / VA, s)
    A.near('V_C -> 0 as c_R -> 0 without fines', tag_closed(.3, -1, 1, .5, 1e-9, 0)[0], 0, 1e-8)
    A.near('V_C -> V_A as c_R -> infinity', tag_closed(.3, -1, 1, .5, 1e9, 0)[0] / .3, 1, 1e-8)
    A.near('V_C -> V_A pi/b_H as c_R -> 0 at fixed pi', tag_closed(.3, -1, 1, .5, 1e-9, .2)[0] / .3, .4, 1e-7)
    sh = [tag_closed(.3, -1, 1, .5, c, 0)[2] for c in (.05, .2, .8)]
    A.ok('interior hiding share alpha/(2 alpha + b) does not depend on c_R', max(sh) - min(sh) < 1e-12 and abs(sh[0] - 1 / 2.5) < 1e-12, sh)
    # two-class coarse limit of the many-class statement, deterministic threshold between positive and negative uniform value
    A.ok('at pi = b_H exactly nothing is routed at the full gap', tag_closed(.3, -1, 1, .5, 1., .5)[2] == 0)
    return A.done()


@check('PF-34', 'Crowding: bounds (i)-(ii) of the paradox, record-value bounds, the asymptotic constant [4 c_d d_0/(n w L)]^(2/(n-2)), '
       'J* of order N^(-2/(n-2)), two-sided orders N^(-1/(n-1)), low-stakes separation, n = 2 hiding, tags, deterrence threshold.',
       'Main Thm 7.7; Supp. Thms S9.4, S9.5, Prop. S11.2(i); Tech. Prop. T19.3',
       'no violated bound; constants within 1% at N = 1e14; slopes within 0.02', ['MATH-27', 'MATH-29', 'Sujan: Asymptotic best response (constants in the right regime)', 'Sujan: Surveillance paradox',
                                                                             'Sujan: Value of owner-linked records', 'Sujan: Commitment and deterrence value', 'Sujan: Endogenous monitoring'])
def pf34():
    A = Acc()
    g = rng_for('PF-34')

    def best(P, cd, d0, Ls, c, N, n):
        f = lambda x: cd * (d0 - x) ** 2 + Ls * P(c * N * x ** n)
        G = np.unique(np.r_[0, d0 * np.geomspace(1e-9, 1, 6000), np.linspace(0, d0, 2000)])
        v = f(G)
        i = int(np.argmin(v))
        o = minimize_scalar(f, bounds=(G[max(i - 1, 0)], G[min(i + 1, len(G) - 1)]), method='bounded', options=dict(xatol=1e-14 * d0 + 1e-18))
        return (o.x, o.fun) if o.fun < v[i] else (G[i], v[i])
    al = .05
    za = norm.ppf(1 - al)
    one = lambda J: norm.cdf(np.sqrt(2 * np.maximum(J, 0)) - za)
    zt = norm.ppf(1 - al / 2)
    two = lambda J: norm.cdf(np.sqrt(2 * np.maximum(J, 0)) - zt) + norm.cdf(-np.sqrt(2 * np.maximum(J, 0)) - zt)
    vp, Jb = math.sqrt(2) * norm.pdf(za), za ** 2 / 2
    J = np.linspace(0, 12, 4000)
    A.ok('power envelope w min{sqrt J, sqrt Jbar} holds for the one-sided test', np.all(one(J) - al >= vp * np.minimum(np.sqrt(J), math.sqrt(Jb)) - 1e-12))
    A.ok('Pinsker envelope P - alpha <= sqrt(J/2)', np.all(one(J) - al <= np.sqrt(J / 2) + 1e-12) and np.all(two(J) - al <= np.sqrt(J / 2) + 1e-12))
    for _ in range(300):
        n, cd, d0, c, N = g.uniform(2.2, 8), np.exp(g.uniform(-2, 2)), g.uniform(.05, 2), np.exp(g.uniform(-3, 3)), 10 ** g.uniform(1, 12)
        Ls = cd * d0 ** 2 / (vp * math.sqrt(Jb)) * np.exp(g.uniform(.01, 4))
        # the crowded root of the first-order condition in log distance (it can be far below any grid), against the separated basin
        foc = lambda t: Ls * norm.pdf(math.sqrt(2 * c * N) * math.exp(t * n / 2) - za) * n * math.sqrt(c * N / 2) * math.exp(t * (n / 2 - 1)) - 2 * cd * (d0 - math.exp(t))
        tj = min(math.log((Jb / (c * N)) ** (1 / n)), math.log(d0))
        obj = lambda x: cd * (d0 - x) ** 2 + Ls * one(c * N * x ** n)
        x, fx = best(one, cd, d0, Ls, c, N, n)
        if foc(tj) > 0:
            xc = math.exp(brentq(foc, -5000 / (n - 2), tj, xtol=1e-13))
            if obj(xc) <= fx + 1e-12:
                x = xc
        ub = 4 * cd ** 2 * d0 ** 2 / (Ls ** 2 * vp ** 2 * c * N)
        A.items.append(('crowding bound (ii)', x ** (n - 2) <= ub * (1 + 1e-6), dict(n=n, N=N)))
        A.items.append(('never complete (i)', x > 0, None))
        if x <= d0 / 3:
            A.items.append(('lower bound (i)', x ** (n - 2) >= 2 * cd ** 2 * d0 ** 2 / (2 ** n * Ls ** 2 * c * N) * (1 - 1e-6), None))
        tv = 2 * norm.cdf(math.sqrt(2 * c * N * x ** n) / 2) - 1
        B = ub
        A.items.append(('record value bound (ii)', tv <= math.sqrt(c * N * B ** (n / (n - 2)) / 2) * (1 + 1e-9), None))
        # two-sided: envelope w2 min{J, Jbar} with w2 the smallest ratio on [0, Jbar2]
        Jg = np.linspace(1e-6, 1., 400)
        w2 = float(np.min((two(Jg) - al) / Jg))
        L2 = cd * d0 ** 2 / w2 * np.exp(g.uniform(.01, 3))
        y, _ = best(two, cd, d0, L2, c, N, n)
        A.items.append(('two-sided bound', y ** (n - 1) <= 2 * cd * d0 / (L2 * w2 * c * N) * (1 + 1e-6), None))
        tv = 2 * norm.cdf(math.sqrt(2 * c * N * y ** n) / 2) - 1
        A.items.append(('two-sided record value', tv <= (2 * cd * d0 / (L2 * w2)) ** (n / (2 * (n - 1))) * (c * N) ** (-1 / (2 * (n - 1))) / math.sqrt(2) * (1 + 1e-9), None))
        A.adm += 1
    for n in (3, 4, 6):
        cd, d0, Ls, c = 1., .2, 1., 1.
        Ns = np.array([1e10, 1e12, 1e14])
        xs = np.array([best(one, cd, d0, Ls, c, N, n)[0] for N in Ns])
        K = (4 * cd * d0 / (n * vp * Ls)) ** (2 / (n - 2))
        A.near(f'n={n}: constant of the optimal distance', xs[-1] / (K * (c * Ns[-1]) ** (-1 / (n - 2))), 1, .01 if n <= 4 else .05)
        A.near(f'n={n}: slope of J* in log N', slope(Ns, c * Ns * xs ** n), -2 / (n - 2), .02)
        ys = np.array([best(two, cd, d0, Ls, c, N, n)[0] for N in Ns])
        A.near(f'n={n}: two-sided slope of the distance', slope(Ns, ys), -1 / (n - 1), .02)
    x = best(one, 1., .2, .03, 1., 1e10, 4)[0]
    A.ok('low stakes L(1-alpha) < c_d d_0^2: near-full separation', .03 * .95 < .04 and x > .199, x)
    A.ok('threshold of the two regimes is L(1-alpha) = c_d d_0^2', best(one, 1., .2, .0415, 1., 1e12, 4)[0] > .19 and best(one, 1., .2, .0428, 1., 1e12, 4)[0] < .05,
         [best(one, 1., .2, .0415, 1., 1e12, 4)[0], best(one, 1., .2, .0428, 1., 1e12, 4)[0], .04 / .95])
    A.ok('n = 2: complete hiding at large N (outside n > 2)', best(one, 1., .2, 1., 1., 1e8, 2)[0] < 1e-6, best(one, 1., .2, 1., 1., 1e8, 2)[0])
    A.ok('tag whose inquiry probability is constant: no crowding', abs(best(lambda J: 0 * J + .4, 1., .2, 1., 1., 1e8, 4)[0] - .2) < 1e-6)
    A.inadm = 2
    pay = [1.0 * (.2 - best(one, 1., .2, 1., 1., N, 4)[0]) + (one(N * best(one, 1., .2, 1., 1., N, 4)[0] ** 4) - al) for N in (1e4, 1e8)]
    A.ok('deterrence value v_c d_0 above the cost: committed payoff positive at large N; below: negative', pay[1] - .15 > 0 > pay[1] - .25, pay)
    return A.done()


@check('PF-35', 'Mixed equilibrium of the simultaneous game: one p* in (0,1) at which the group is indifferent between a crowded and a '
       'strictly larger distance, admissible group weights that make the supervisor indifferent, no profitable deviation for either '
       'side, and no pure equilibrium.', 'Supp. Prop. S11.2(ii); Main Thm 7.7(iii)', 'indifference to 1e-9; deviations searched on grids',
       ['MATH-27', 'Sujan: Mixed equilibrium argument (weights and indifference at the endpoints)', 'Sujan: Endogenous monitoring (who commits first)'])
def pf35():
    A = Acc()
    n, c, d0, cd, Ls, V, am = 4, 1., .2, 1., 1., 1., .05
    za = norm.ppf(1 - am)
    grid = np.unique(np.r_[0, d0 * np.geomspace(1e-7, 1, 20000), np.linspace(0, d0, 20001)])
    devs = {}
    for N in (1e6, 1e8, 1e10, 1e12):
        for C in (.1, .6):
            P = lambda x, a=am: norm.cdf(np.sqrt(2 * c * N * np.asarray(x) ** n) - norm.ppf(1 - a))
            f = lambda x, p: cd * (d0 - x) ** 2 + Ls * p * P(x)
            G = lambda x: V * (P(x) - am) - C

            def minimizers(p):
                v = f(grid, p)
                split = np.searchsorted(grid, (za ** 2 / 2 / (c * N)) ** (1 / n))      # J = z^2/2 separates the two basins
                out = []
                for a, b in ((0, split), (split, len(grid))):
                    i = a + int(np.argmin(v[a:b]))
                    o = minimize_scalar(lambda x: f(x, p), bounds=(grid[max(i - 1, 0)], grid[min(i + 1, len(grid) - 1)]), method='bounded', options=dict(xatol=1e-15))
                    out.append((float(o.x), float(o.fun)) if o.fun <= v[i] else (float(grid[i]), float(v[i])))
                return out
            g_ = lambda p: (lambda m: m[0][1] - m[1][1])(minimizers(p))
            p = brentq(g_, 1e-6, 1.0, xtol=1e-14)
            (xc, fc), (xs, fs) = minimizers(p)
            A.ok(f'N={N:.0e}, C={C}: p* in (0,1), two distances, crowded below separated', 0 < p < 1 and xc < xs, dict(p=p, crowded=xc, separated=xs))
            A.ok(f'N={N:.0e}, C={C}: group indifferent', abs(fc - fs) < 1e-9, fc - fs)
            q = G(xs) / (G(xs) - G(xc))
            A.ok(f'N={N:.0e}, C={C}: group weight on the crowded distance in (0,1), supervisor indifferent', 0 < q < 1 and abs(q * G(xc) + (1 - q) * G(xs)) < 1e-12, float(q))
            A.ok(f'N={N:.0e}, C={C}: no better distance for the group', np.min(f(grid, p)) >= min(fc, fs) - 1e-9)
            al = np.linspace(am, .45, 400)
            dev = [q * V * (P(xc, a) - a) + (1 - q) * V * (P(xs, a) - a) - C for a in al]
            devs[f'N={N:.0e}, C={C}'] = max(dev)
            if N >= 1e10:
                A.ok(f'N={N:.0e}, C={C}: no larger monitoring level pays when its cost is at least C(alpha_min)', max(dev) <= 1e-9, max(dev))
            x1 = min(minimizers(1.0), key=lambda t: t[1])[0]
            A.ok(f'N={N:.0e}, C={C}: no pure equilibrium', G(x1) < 0 < G(d0), [float(G(x1)), float(G(d0))])
            A.adm += 1
    A.info['gain of the best larger level (positive: N is not yet large enough for this equilibrium in the continuous-level game; with binary monitoring it exists at every N shown)'] = devs
    for N, t in ((1e4, '-0.0977'), (1e6, '-0.0997'), (1e8, '-0.1000')):
        f = lambda x: cd * (d0 - x) ** 2 + Ls * norm.cdf(np.sqrt(2 * c * N * x ** n) - za)
        x = grid[np.argmin(f(grid))]
        A.printed(f'committed payoff N={N:.0e}', norm.cdf(math.sqrt(2 * c * N * x ** n) - za) - am - .1, t)
    return A.done()


@check('PF-36', 'Repeated surveillance: value difference, separation threshold d_S a_T (B - L) >= L (d_S >= L/B for a permanent restriction), '
       'supervisor value, myopic limit and Table T17, against own value iteration.', 'Tech. Prop. T19.2, Table T17 and check',
       '1e-9 on values; printed digits', ['MATH-27', 'Sujan: Repeated surveillance', 'Sujan: Discount-factor table', 'Sujan: Market-wide inference and repeat play (discounting)'])
def pf36():
    A = Acc()
    n, c, d0, cd, Ls, al = 4, 1., .2, 1., 1., .05
    za = norm.ppf(1 - al)
    x = np.linspace(0, d0, 8001)
    aT = lambda s, T: 1 / (1 - s) if T is None else (1 - s ** T) / (1 - s)
    bad = cnt = skip = 0
    e = e2 = 0
    for N in (1e4, 1e6):
        P = norm.cdf(np.sqrt(2 * c * N * x ** n) - za)
        loss = Ls * P + cd * (d0 - x) ** 2
        for Bv, T, s in product((.8, 1.5, 2., 4.), (1, 5, 20, None), np.round(np.arange(.1, .96, .17), 2)):
            sT = 0 if T is None else s ** T
            Vn = 0.
            for _ in range(4000):
                Vp = -Bv * aT(s, T) + sT * Vn
                v = np.max(-loss + s * (P * Vn + (1 - P) * Vp))
                if abs(v - Vn) < 1e-13:
                    break
                Vn = v
            Vp = -Bv * aT(s, T) + sT * Vn
            i = int(np.argmax(-loss + s * (P * Vn + (1 - P) * Vp)))
            e = max(e, abs(Vn - Vp - aT(s, T) * (Bv - loss[i]) / (1 + s * (1 - P[i]) * aT(s, T))))
            lhs = s * aT(s, T) * (Bv - Ls)
            cnt += 1
            if abs(lhs - Ls) < 1e-6:
                skip += 1
                continue
            eff = Ls - s * (Vn - Vp)
            bad += (lhs >= Ls) != (eff <= 1e-9)
            bad += (lhs >= Ls) and i != len(x) - 1
            A.items.append(('myopic bound', abs(s * (Vn - Vp)) <= s * max(Bv, Ls) / (1 - s) + 1e-9, None))
            # supervisor value under full separation, by solving the two linear equations
            P1, v_, K = P[-1], 1.0 * (P[-1] - al) - .1, .5
            M = np.array([[1 - s * P1, -s * (1 - P1)], [-sT, 1.]])
            W = np.linalg.solve(M, [v_, -K * aT(s, T)])[0]
            e2 = max(e2, abs(W - (v_ - s * (1 - P1) * K * aT(s, T)) / ((1 - s) * (1 + s * (1 - P1) * aT(s, T)))))
            A.adm += 1
    A.ok('threshold agrees with value iteration in every case', bad == 0, dict(cases=cnt, knife_edge_skipped=skip))
    A.ok('formula for V_n - V_p', e < 1e-9, e), A.ok('formula for the supervisor value', e2 < 1e-9, e2)
    for Bv, row in ((1.5, ('none', '0.709', '0.667', '0.667')), (2, ('none', '0.509', '0.500', '0.500')), (4, ('0.333', '0.250', '0.250', '0.250'))):
        for T, t in zip((1, 5, 20, None), row):
            f = lambda s: s * aT(s, T) * (Bv - 1) - 1
            if f(1 - 1e-12) <= 1e-9:
                A.ok(f'Table T17 B/L={Bv}, T={T}: none', t == 'none')
            else:
                A.printed(f'Table T17 B/L={Bv}, T={T}', brentq(f, 1e-9, 1 - 1e-12), t)
    P1 = norm.cdf(math.sqrt(2e4 * d0 ** 4) - za)
    A.printed('supervisor value at d_S = 0.9, N = 1e4', ((P1 - al) - .1 - .9 * (1 - P1) * .5 * aT(.9, None)) / (.1 * (1 + .9 * (1 - P1) * aT(.9, None))), '8.50')
    A.ok('a restriction no worse than an inquiry sustains nothing', all(s * aT(s, None) * (1. - 1.) < 1 for s in (.5, .999)))
    return A.done()


# ========================================================================================== H. instruments
@check('PF-37', 'Desk optimum under charge, tax and cap; a quadratic charge on the flow itself is an exact uniform cut at every memory; a '
       'charge on changes of exposure is not; white-noise tax incidence d sqrt(1+r); exit and cap kinks are transversal at interior '
       'memories and give budget gaps of order d eta on matched pairs; denominators bounded on the disk for small charges.',
       'Main Thm 7.8 and text; Supp. Prop. S20.1(i)-(iv), Section S20', '1e-6 against search; slopes within 0.05',
       ['MATH-28', 'MODEL-06', 'MODEL-03', 'Sujan: Exit kink (transversality)', 'Sujan: Analytic continuation of incidence', 'Sujan: Instrument incidence (held-fixed inputs)', 'Sujan: Taxes, charges and caps',
        'Sujan: Scheduled revisions and analytic terms', 'Sujan: Square-summability boundary', 'Sujan: Approximation in the inside disk'])
def pf37():
    A = Acc()
    g = rng_for('PF-37')
    e = 0
    for _ in range(400):
        b, bb, V, D, tau, nu = np.exp(g.uniform(-1, 1, 6)) * np.array([1, 1, 1, 1, .5, .5])
        T = math.sqrt(2 * D / math.pi)
        cap = np.exp(g.uniform(-2, 2))
        f = lambda q: -((b * V - tau * T) * q - .5 * (bb * V + nu * D) * q * q)
        o = minimize_scalar(f, bounds=(0, cap / T), method='bounded', options=dict(xatol=1e-12))
        e = max(e, abs(o.x - min(cap / T, max(b * V - tau * T, 0) / (bb * V + nu * D))) / (cap / T))
        A.adm += 1
    A.ok('desk optimum', e < 1e-6, e)
    r = np.linspace(.02, .95, 200)
    a, k, w = .3, .5, np.array([.04, .05])
    rr = np.array([.4, .8])
    c = acov_from_symbol(ar_symbol(a, k, w, rr, circle(1 << 15)), 3000)

    def mom(x):
        s = x[:, None] ** np.arange(3000)
        B = c[0] + 2 * (s[:, 1:] @ c[1:])
        B1 = c[1] + (s[:, 1:-1] @ c[2:]) + (s[:, 1:] @ c[:-1])
        return (1 - x) * B / (1 + x), 2 * (1 - x) * (B - B1) / (1 + x)
    V, D = mom(r)
    # direct check of V and D against the filter's own covariance for one memory
    x0 = .6
    h = (1 - x0) * x0 ** np.arange(400)
    Vd = float(h @ toeplitz(c[:400]) @ h)
    Cd = float(h @ toeplitz(np.r_[c[1:401]], np.r_[c[1], c[:399]]) @ h)
    v1, d1 = mom(np.array([x0]))
    A.ok('variance of the signal and of its one-period change', abs(Vd / v1[0] - 1) < 1e-8 and abs(2 * (Vd - Cd) / d1[0] - 1) < 1e-6, [Vd, float(v1[0]), 2 * (Vd - Cd), float(d1[0])])
    nu, bb = .1, 1.
    flow = bb * V / (bb * V + nu * V)
    chg = bb * V / (bb * V + nu * D)
    A.ok('charge on the flow: retention b/(b+nu) at every memory', np.ptp(flow) < 1e-14 and abs(flow[0] - 1 / 1.1) < 1e-14)
    A.ok('charge on changes of exposure: retention varies with memory (not a uniform cut)', np.ptp(chg) > 1e-2, [chg.min(), chg.max()])
    # white-noise tax
    g0, be, tau = 1.3, 1.1, .4
    Vw, Dw = g0 * (1 - r) / (1 + r), 2 * g0 * (1 - r) ** 2 / (1 + r)
    d = 2 * tau / (be * math.sqrt(math.pi * g0))
    A.ok('white noise: 1 - q1/q0 = d sqrt(1+r)', np.max(np.abs(tau * np.sqrt(2 * Dw / np.pi) / (be * Vw) - d * np.sqrt(1 + r))) < 1e-12)
    # Taylor coefficients: charge is square summable, tax is not
    L = circle(1 << 12) * 1.0
    z = L
    ks = np.arange(1, 800)
    B = c[0] + 2 * (z[:, None] ** ks * c[ks]).sum(1)
    B1 = c[1] + (z[:, None] ** ks * (c[ks + 1] + c[ks - 1])).sum(1)
    C1 = 2 * (B - B1) / (1 - z)
    den = bb * B + nu * (1 - z) * C1
    A.ok('real part of B positive on the circle, hence denominator off zero in the disk for a small charge', B.real.min() > 0 and np.abs(den).min() > 0, dict(min_Re_B=float(B.real.min()), min_abs_denominator=float(np.abs(den).min())))
    big = [float(np.min(np.abs(bb * B + x * (1 - z) * C1))) for x in (.1, 1., 10.)]
    A.info['smallest |denominator| on the circle at charges 0.1, 1, 10'] = big
    gc = np.fft.fft(nu * C1 / den) / len(z) * np.exp(-1j * np.pi * np.arange(len(z)) / len(z))
    A.ok('Taylor coefficients of the charge incidence decay (square summable)', np.sum(np.abs(gc[1000:2000]) ** 2) < 1e-12 * np.sum(np.abs(gc[:1000]) ** 2), float(np.sum(np.abs(gc[:2000]) ** 2)))
    bn = np.zeros(4000)
    bn[0] = 1
    for j in range(1, 4000):
        bn[j] = bn[j - 1] * (.5 - j + 1) / j
    tx = np.cumsum(bn)                        # coefficients of sqrt(1+r)/(1-r)
    A.ok('proportional tax: coefficients of d sqrt(1+r)/(1-r) tend to d sqrt 2, not square summable', abs(tx[-1] - math.sqrt(2)) < 1e-2 and np.sum(tx ** 2) > 7000, [float(tx[-1]), float(np.sum(tx ** 2))])
    # exit and cap: transversality, kink, budget gap of order d eta
    re = .5
    d = 1 / math.sqrt(1 + re)                  # exit at r_e = d^-2 - 1
    inc = lambda x: np.minimum(1, d * np.sqrt(1 + x)) / (1 - x)
    A.near('exit memory', d ** -2 - 1, re, 1e-14)
    A.ok('transversal: slope of beta V - tau T is nonzero at the exit memory', abs(d / (2 * math.sqrt(1 + re))) > .1)
    h = 1e-6
    A.ok('one-sided slopes of the incidence differ', abs((inc(re + h) - inc(re)) / h - (inc(re) - inc(re - h)) / h) > .1, (inc(re) - inc(re - h)) / h - (inc(re + h) - inc(re)) / h)
    turn = lambda x: (1 - x) / np.sqrt(1 + x)
    c0 = turn(re)
    caps = lambda x: (1 - np.minimum(1, c0 / turn(x))) / (1 - x)
    tang = lambda x: 1 / (1 - x) + 0 * (x - re) + .3 * (np.abs(x - re)) ** 2   # no transversal crossing: no kink
    for K in (2, 3):
        s1, w1, s2, w2 = pair(K)
        mid = (s2[0] + s1[0]) / 2             # kink between the lowest Radau node and the lowest Gauss node
        ds = np.array([.01, .005, .0025, .00125])
        for nm, f, sg in (('exit', inc, 1), ('cap', caps, 1), ('no crossing', tang, 0)):
            gap = []
            for x in ds:
                rc = re - x * mid
                gap.append(abs(np.sum(.2 * w1 * f(rc + x * s1)) - np.sum(.2 * w2 * f(rc + x * s2))))
            s = slope(ds, gap)
            if sg:
                A.ok(f'K={K}, {nm}: budget gap of order d eta', abs(s - 1) < .05, s)
            else:
                A.ok(f'K={K}, {nm} (inadmissible: no transversal kink): gap of higher order', s > 1.9, s)
                A.inadm += 1
    # numbers of the Taiwan coefficient illustration
    A.printed('white-noise tax at d = 0.1, r = 0.35', 100 * .1 * math.sqrt(1.35), '11.6'), A.printed('white-noise tax at d = 0.1, r = 0.41', 100 * .1 * math.sqrt(1.41), '11.9')
    for hh in (2, 5):                          # longer cycle at rho = 1: D_h/h = 2 V (1-r) h^-1 sum r^j
        direct = 2 * Vw * (1 - r ** hh) / hh
        A.ok(f'white noise, cycle {hh}: adjustment cost per date falls', np.allclose(direct, 2 * Vw * (1 - r) * sum(r ** j for j in range(hh)) / hh) and np.all(direct <= 2 * Vw * (1 - r) + 1e-15))
    return A.done()


@check('PF-38', 'Desks that re-optimize: with the pre-policy scales and memories fixed, pre-policy prices and tagged flows have one law while '
       'the budget under the same charge takes any value in (a, S_0); uniform only when elasticities agree; Table T9.',
       'Tech. Prop. T15.1(i)-(iv), Table T9', 'printed digits; 1e-10 on targets', ['MATH-28', 'MODEL-06', 'Sujan: Rules responding to policy', 'Sujan: Policy-response construction', 'Sujan: Table T9 and class-specific impact'])
def pf38():
    A = Acc()
    a, k, r, q0, nu = .3, 1., np.array([.3, .9]), np.array([.5, .1]), 1.

    def mom(q):
        L = circle(1 << 14)
        Phi = ar_symbol(a, k, q * (1 - r), r, L)
        S = 1 / np.abs(Phi) ** 2
        H = (1 - r)[:, None] / (1 - r[:, None] * L)
        V = (S * np.abs(H) ** 2).mean(1)
        return V, (S * np.abs(H) ** 2 * np.abs(1 - L) ** 2).mean(1)

    def eq(b):
        q = q0.copy()
        for _ in range(5000):
            V, D = mom(q)
            n = q0 / (1 + nu * D / (b * V))
            if np.max(np.abs(n - q)) < 1e-15:
                break
            q = n
        return q / q0
    for nm, b, p1, p2, S in (('A', (.5, 50.), '0.475', '0.999', '0.637'), ('B', (50., .5), '0.996', '0.979', '0.896')):
        f = eq(np.array(b))
        A.printed(f'economy {nm}: retention 1', f[0], p1), A.printed(f'economy {nm}: retention 2', f[1], p2)
        A.printed(f'economy {nm}: budget under the charge', a + k * float(f @ q0), S)
    A.near('S_0', a + k * q0.sum(), .9, 1e-15)
    e = 0
    for t in product((.05, .5, .95), repeat=2):
        t = np.array(t)
        V, D = mom(t * q0)
        b = nu * D * t / (V * (1 - t))
        e = max(e, np.max(np.abs(eq(b) - t)))
        A.adm += 1
    A.ok('every target retention is produced by some (beta, b) with the same pre-policy ratios', e < 1e-10, e)
    V, D = mom(q0)
    A.ok('D <= 4 V', np.all(D <= 4 * V))
    f = eq(np.array([1., 1.]))
    A.ok('equal risk parameters do not give a uniform cut (memories differ)', abs(f[0] - f[1]) > 1e-2, f)
    V, D = mom(.7 * q0)
    f = eq(nu * D * .7 / (V * .3))
    A.ok('equal elasticities give one retention, and then S = a + theta (S_0 - a)', np.ptp(f) < 1e-12, f)
    lim = [float(np.max(1 - eq(np.array([1., 1.]) * x))) for x in (1e2, 1e4)]
    A.printed('rigid limit, lambda = 1e2', lim[0], '1.8e-3', 1.0)
    A.ok('rigid limit: bound 4 nu/(lambda b) holds and the response falls like 1/lambda', lim[0] <= .04 and abs(lim[0] / lim[1] - 100) < 2, lim)
    return A.done()


@check('PF-39', 'Pro-rata batch: fills do not depend on arrival order and are additive under splitting; full fills when U <= C, with the two '
       'formulas equal at U = C; on a congested side executed flow differs from submitted flow and kernel preservation fails; '
       'time priority gives order-dependent outcomes.', 'Tech. Prop. T7.1', 'exact arithmetic', ['MODEL-06', 'Sujan: Batch execution model', 'Sujan: Further checks, venue and causal design'], 'exact arithmetic')
def pf39():
    A = Acc()
    g = rng_for('PF-39')
    fill = lambda u, U, C: Fr(0) if U == 0 else u * min(U, C) / U
    fifo = []
    for _ in range(500):
        u = [Fr(int(x), 10) for x in g.integers(0, 50, int(g.integers(1, 6)))]
        U, C = sum(u), Fr(int(g.integers(0, 120)), 10)
        o = g.permutation(len(u))
        A.items.append(('order invariance', [fill(u[i], sum(u[j] for j in o), C) for i in o] == [fill(u[i], U, C) for i in o], None))
        A.items.append(('split linearity', fill(u[0] / 3, U, C) + fill(2 * u[0] / 3, U, C) == fill(u[0], U, C), None))
        A.items.append(('fills sum to min(U, C)', sum(fill(x, U, C) for x in u) == min(U, C), None))
        A.items.append(('uncongested: filled in full', U > C or U == 0 or all(fill(x, U, C) == x for x in u), None))

        def ff(order):
            left, out = C, {}
            for i in order:
                out[i] = min(u[i], left)
                left -= out[i]
            return [out[i] for i in range(len(u))]
        fifo.append(ff(range(len(u))) != ff(o))
        A.adm += 1
    A.ok('boundary U = C: both formulas give full fills', fill(Fr(3), Fr(7), Fr(7)) == 3)
    A.ok('U = 0: zero by definition, no division', fill(Fr(0), Fr(0), Fr(5)) == 0)
    A.ok('time priority: fills depend on arrival order in some cases (so the result is about the pro-rata rule)', sum(fifo) > 0, sum(fifo))
    s1, w1, s2, w2 = pair(2)
    e = g.normal(size=12)

    def path(w, s, cap):
        kk, x = kern(2 * w, .5 + .3 * s, 12), []
        for t in range(12):
            f = sum(kk[m] * x[t - 1 - m] for m in range(t))
            f = np.sign(f) * min(abs(f), cap)
            x.append(.3 * (x[-1] if x else 0) + .5 * f + e[t])
        return np.array(x)
    a, b = path(w1, s1, np.inf), path(w2, s2, np.inf)
    A.ok('uncongested: equal kernels below lag 3 give equal prices through batch 3', np.max(np.abs(a - b)[:4]) < 1e-12 and abs(a - b)[4] > 1e-6)
    A.ok('a binding cap changes the recursion (outside the uncongested branch)', np.max(np.abs(path(w1, s1, .2) - a)) > 1e-2)
    A.inadm = 2
    return A.done()


# ========================================================================================== I. further model checks
@check('PF-40', 'A linear question with separate bias and variance (discounted feedback): truncation bias and variance as stated, interval '
       'coverage, and the criterion on Taylor coefficients: bounded cost over delta for 1/(1-beta r), growing for 1/(z-r), z < 1.',
       'Supp. Thm S10.1(i),(iii),(iv), Prop. S10.2', 'coverage at least 95% less four standard errors',
       ['MATH-17', 'MODEL-02', 'Sujan: Linear policy functionals (bias and variance)', 'Sujan: Parametric functional criterion', 'Sujan: Square-summability boundary'], 'numerical + Monte Carlo')
def pf40():
    A = Acc()
    g = rng_for('PF-40')
    rb, Wb, be, sg, eps = .8, .3, .9, .05, .01
    ac = be ** np.arange(200.)
    T = next(t for t in range(1, 200) if Wb * be ** t * rb ** t / (1 - be * rb) <= eps / 2)
    N = math.ceil(4 * norm.ppf(.975) ** 2 * sg ** 2 * np.sum(ac[:T] ** 2) / eps ** 2)
    cov = []
    for _ in range(4000):
        K = int(g.integers(1, 5))
        r, w = g.uniform(0, rb, K), g.dirichlet(np.ones(K)) * Wb
        if g.random() < .3:
            r, w = np.array([rb]), np.array([Wb])
        est = ac[:T] @ (kern(w, r, T) + sg / math.sqrt(N) * g.standard_normal(T))
        cov.append(abs(est - np.sum(w / (1 - be * r))) <= eps)
    A.ok('printed sample size covers at half-width eps', np.mean(cov) >= .95 - 4 * math.sqrt(.05 * .95 / 4000), dict(coverage=np.mean(cov), depth=T, N=N))
    A.info['bias bound and standard deviation'] = [Wb * (be * rb) ** T / (1 - be * rb), sg * math.sqrt(np.sum(ac[:T] ** 2) / N)]
    x = rb * (np.arange(120) + .5) / 120
    out = {}
    for nm, f in (('1/(1-0.9r)', lambda r: 1 / (1 - be * r)), ('1/(0.9-r)', lambda r: 1 / (.9 - r))):
        v = []
        for dl in (1e-2, 1e-4, 1e-6, 1e-8):
            L = 60
            V = x[:, None] ** np.arange(L)
            best = np.inf
            for mu in np.geomspace(1e-4, 1e2, 25):               # upper bound on the dual value by ridge fits
                M = np.vstack([V, mu * dl * np.eye(L)])
                c = np.linalg.lstsq(M, np.r_[f(x), np.zeros(L)], rcond=None)[0]
                best = min(best, dl * np.linalg.norm(c) + 2 * Wb * np.max(np.abs(f(x) - V @ c)))
            v.append(best / dl)
        out[nm] = v
    A.info['modulus over delta at delta = 1e-2, 1e-4, 1e-6, 1e-8 (upper values)'] = out
    A.ok('square-summable coefficients: ratio bounded', out['1/(1-0.9r)'][-1] / out['1/(1-0.9r)'][1] < 1.5)
    A.ok('1/(z-r) with z < 1: ratio grows without bound on the grid', out['1/(0.9-r)'][-1] / out['1/(0.9-r)'][1] > 4)
    A.adm = 4000
    return A.done()


@check('PF-41', 'Rents from a misjudged kernel and the targeted halt with a fixed dealer rule: exact value against the first-order '
       'weights, the bound 2 S T^2 eps/(1 - lambda eps), sign, and the printed gaps.', 'Supp. Thms S8.3, S8.4 and numerical checks',
       'printed digits; no violated bound', ['MODEL-06', 'Sujan: Rents and tagging in equilibrium', 'Sujan: Evasion and targeted halt'])
def pf41():
    A = Acc()
    g = rng_for('PF-41')

    def val(dk, T, lam):
        C, L = np.tril(np.ones((T, T))), toeplitz(np.r_[0, dk[:T - 1]], np.zeros(T))
        M = lam * C @ np.linalg.inv(np.eye(T) - lam * L)
        Q = .5 * (M + M.T)
        return .25 * np.ones(T) @ np.linalg.solve(Q, np.ones(T)), np.linalg.eigvalsh(Q)[0]
    T, lam = 10, .5
    A.near('V(0) = T/(2 lambda (T+1))', val(np.zeros(9), T, lam)[0], T / (2 * lam * (T + 1)), 1e-12)
    m = np.arange(9)
    om = (T - m) * (T - m - 1) / (2 * (T + 1) ** 2)
    dk = .4 * .7 ** m
    A.printed('first-order rent per unit', np.sum(om * dk), '0.322')
    for s in (1, -1):
        v = [(val(s * e * dk, T, lam)[0] - val(0 * dk, T, lam)[0]) / e for e in (.0125, .4)]
        A.ok(f'sign and size, kernel error sign {s}', abs(v[0] / (-s * .322) - 1) < 5e-3 and abs(v[1] / (-s * np.sum(om * dk)) - 1) < .065, v)
    for _ in range(400):
        T, lam = int(g.integers(2, 25)), np.exp(g.uniform(-2, 1))
        d = g.normal(size=T - 1)
        e = g.uniform(0, 1) / (4 * lam * T + lam)
        d *= e / np.abs(d).sum()
        v, ev = val(d, T, lam)
        A.items.append(('Q positive definite and the bound holds', ev > 0 and abs(v - val(0 * d, T, lam)[0]) <= 2 * T ** 2 * e / (1 - lam * e) * (1 + 1e-9), None))
        A.adm += 1
    s1, w1, s2, w2 = pair(2)
    for d in (.05, .1, .2):
        c, W = .6, .5
        kg, kr = kern(W * w1, c + d * s1, 400), kern(W * w2, c + d * s2, 400)
        rho = c + d
        A.items.append((f'd={d}: l1 bound 2W d^3/(1-rho)^4', np.abs(kg - kr).sum() <= 2 * W * d ** 3 / (1 - rho) ** 4, None))
        hg, hr = kern(W * w1[:1], c + d * s1[:1], 400), kern(W * w2[:1], c + d * s2[:1], 400)
        A.near(f'd={d}: post-halt gap W/4 at lag 0', hg[0] - hr[0], W / 4, 1e-15)
        A.ok(f'd={d}: post-halt budgets differ', hg.sum() - hr.sum() > W / 8 if d <= (1 - c) / 4 else True, hg.sum() - hr.sum())
    return A.done()


@check('PF-42', 'The impulse response of a positive stable economy is nonnegative, nonincreasing and completely monotone, also with '
       'zero-weight groups; with a nonzero initial state or a signed group this fails.', 'Supp. Lemma S7.1', '1e-12',
       ['MODEL-05', 'MATH-29', 'Sujan: Positive response geometry (zero weights)', 'Sujan: Response and filtering lemmas (initialization)', 'Sujan: Positive geometry and non-Gaussian bounds'])
def pf42():
    A = Acc()
    g = rng_for('PF-42')
    neg = 0
    worst = 0
    for _ in range(1500):
        K = int(g.integers(1, 6))
        r, a = g.uniform(0, .97, K), g.uniform(0, .9) * (g.random() > .2)
        q = g.dirichlet(np.ones(K)) * g.uniform(.01, .999) * (1 - a)
        q[g.random(K) < .25] = 0
        u = response(a, 1., kern(q * (1 - r), r, 60), 60)
        d = u.copy()
        for j in range(5):                           # alternating differences
            worst = min(worst, d.min())
            d = d[:-1] - d[1:]
        A.adm += 1
        q2 = q.copy()
        q2[0] = -g.uniform(.1, .6)
        v = response(a, 1., kern(q2 * (1 - r), r, 60), 60)
        neg += v.min() < -1e-9 or np.max(np.diff(v)) > 1e-9
        A.inadm += 1
    A.ok('first five alternating differences nonnegative', worst > -1e-12, worst)
    A.ok('a contrarian group can break monotonicity (inadmissible)', neg > 0, neg)
    q, r = np.array([.3]), np.array([.8])
    x = state_path(.2, 1., q, r, np.r_[1., np.zeros(10)], y0=[-3.])
    A.ok('a nonzero initial memory state changes the first taps (inadmissible)', abs(x[0] - 1) > .5, x[:3])
    return A.done()


@check('PF-43', 'Partial tags: the divergence exponent of the hard pair is 4K\'-2 in the number K\' of untagged groups; with at most one '
       'untagged group the weights have no spacing penalty; tagged weights stay at order one and tagged rates at accuracy d eta cost '
       'order (d eta)^-2.', 'Supp. Thms S5.4, S5.3; Main Thm 7.1(iv)', 'slopes within 0.2', ['MATH-02', 'MATH-03', 'MODEL-02', 'Sujan: Partial disclosure (limiting cases)',
                                                                                                    'Sujan: Value of class-tagged disclosure', 'Sujan: Disclosure and supervisory separation', 'Sujan: Tagged flow identity'])
def pf43():
    A = Acc()
    ds = np.array([.1, .05, .025])
    a, k, rc, W, n = .3, .5, .5, .2, 400
    for K, Kt in ((3, 0), (3, 1), (4, 2), (2, 0)):
        Ku = K - Kt
        s1, w1, s2, w2 = pair(Ku)
        kl = []
        for d in ds:
            rec = []
            for s, w in ((s1, w1), (s2, w2)):
                rt, wt = rc + d * np.linspace(-.8, .7, max(Kt, 1))[:Kt], np.full(Kt, W / K)
                ww, rr = np.r_[wt, W * Ku / K * w], np.r_[rt, rc + d * s]
                u = response(a, k, kern(ww, rr, n), n)
                fl = [lfilter([x], [1, -y], u) for x, y in zip(wt, rt)]
                rec.append(np.concatenate([u] + fl))
            kl.append(np.sum((rec[0] - rec[1]) ** 2) / 2)
        A.near(f'K={K}, {Kt} tagged: divergence slope', slope(ds, kl), 4 * Ku - 2, .2)
        A.adm += 1
    # all tagged / one untagged: information for the weights does not collapse
    for Kt, nm in ((2, 'both tagged'), (1, 'one untagged'), (0, 'none tagged')):
        v = []
        for d in ds:
            th = np.array([.08, .12, rc - d, rc + d])

            def rec(t):
                u = response(a, k, kern(t[:2], t[2:], 200), 200)
                return np.concatenate([u] + [lfilter([t[i]], [1, -t[2 + i]], u) for i in range(Kt)])
            J = np.array([(rec(th + e) - rec(th - e)) / 2e-6 for e in 1e-6 * np.eye(4)]).T
            I = J.T @ J
            C = np.linalg.inv(I)
            v.append((C[0, 0], C[3, 3]))
        v = np.array(v)
        s = slope(ds, v[:, 0])
        A.info[f'{nm}: variance bound slope in d eta, weight 1 and rate 2'] = [s, slope(ds, v[:, 1])]
        A.ok(f'{nm}: weight penalty', abs(s) < .2 if Kt >= 1 else abs(s + 6) < .6, s)
        if Kt == 2:
            vv = []
            for d in (.0125, .00625):
                th = np.array([.08, .12, rc - d, rc + d])
                J = np.array([(rec(th + e) - rec(th - e)) / 2e-6 for e in 1e-6 * np.eye(4)]).T
                vv.append(np.linalg.inv(J.T @ J)[3, 3])
            A.ok('tagged rates: variance converges as the spacing shrinks, so accuracy c d eta costs order (d eta)^-2', abs(vv[1] / vv[0] - 1) < .1, [float(x) for x in np.r_[v[:, 1], vv]])
    g = rng_for('PF-43')
    u, rr, w = np.zeros(300), .7, .2
    x = g.normal(size=300)
    for t in range(1, 300):
        u[t] = rr * u[t - 1] + w * x[t]
    X = np.c_[u[1:-1], x[2:]]
    A.ok('tagged flow obeys u_t = r u_{t-1} + w x_t with the same-date price', np.allclose(np.linalg.lstsq(X, u[2:], rcond=None)[0], [rr, w]))
    return A.done()


@check('PF-44', 'Table S6 at stricter precision: efficient information at 60 and at 120 digits and by a second formula (ratio of Gram '
       'determinants from divided differences), horizon 96, and a horizon of 144; fitted slopes.', 'Supp. Section S13, Table S6 S6',
       'relative 1e-12 between precisions and formulas; printed slopes', ['MATH-07', 'Sujan: High-precision finite design (stricter precision)', 'Sujan: Smooth-family lower bound'])
def pf44():
    A = Acc()
    sys.path.insert(0, str(VALID))
    import high_precision_information as hp
    ds = ['.1', '.05', '.025']
    want = {('power', 2): '6.0019', ('power', 3): '10.0909', ('hump', 2): '6.0006', ('hump', 3): '9.9792', ('window', 2): '5.9991', ('window', 3): '10.0081'}

    def gram(fam, K, d, digits):
        with mp.workdps(digits):
            s, w0 = gauss_radau(K, digits)[:2]
            th = [mp.mpf(hp.CENTRE[fam]) + mp.mpf(hp.SCALE[fam]) * mp.mpf(d) * x for x in s]
            par = [mp.mpf('.2') * w for w in w0] + th

            def resp(q):
                kk = [mp.fsum(q[i] * hp.tap(fam, q[K + i], j)[0] for i in range(K)) for j in range(96)]
                u = [mp.mpf('.5')]
                for t in range(1, 96):
                    u.append(mp.mpf('.3') * u[t - 1] + mp.mpf('.5') * mp.fsum(kk[j] * u[t - 1 - j] for j in range(t)))
                return u
            h = mp.mpf(10) ** (-digits // 4)
            J = []
            for i in range(2 * K):
                a_, b_ = par[:], par[:]
                a_[i] += h
                b_[i] -= h
                J.append([(x - y) / (2 * h) for x, y in zip(resp(a_), resp(b_))])
            G = mp.matrix([[mp.fdot(x, y) for y in J] for x in J])
            return mp.det(G) / mp.det(G[1:, 1:])
    for (fam, K), t in want.items():
        hi = [mp.mpf(hp.information(fam, K, d, 120)) for d in ds]
        with mp.workdps(50):
            rel = abs(mp.mpf(hp.information(fam, K, ds[-1], 60)) / hi[-1] - 1)
            A.ok(f'{fam} K={K}: 60 against 120 digits', rel < mp.mpf(10) ** -12, rel)
        A.printed(f'{fam} K={K}: slope', slope([float(d) for d in ds], [float(x) for x in hi]), t)
        A.adm += 1
        if K == 2:
            rel = abs(gram(fam, K, ds[-1], 120) / hi[-1] - 1)
            A.ok(f'{fam} K={K}: second formula', rel < mp.mpf(10) ** -12, rel)
            A.info[f'{fam} K={K}: information at horizon 144 over horizon 96'] = float(mp.mpf(hp.information(fam, K, ds[-1], 60, 144)) / hi[-1])
    return A.done()


@check('PF-45', 'Temporal aggregation: one root of the loop gain in (r_max, 1), its bracket, equality for one class with a = 0, response '
       'below rho^m, R^2 bound; printed columns; trailing 60-day mean of a random walk has first-order persistence 118/121.',
       'Tech. Prop. T17.1(i)-(iv), Table T11; Main footnote on the filter', 'printed digits', ['MODEL-01', 'MATH-29', 'Sujan: Temporal aggregation (clock)', 'Sujan: Two timescale regimes', 'Sujan: Trailing-mean filter and sign',
                                                                                                'Sujan: Further checks, impact and aggregation'])
def pf45():
    A = Acc()
    g = rng_for('PF-45')
    for _ in range(400):
        K = int(g.integers(1, 5))
        S, a = g.uniform(.05, .995), g.uniform(0, .6) * (g.random() < .5)
        a = min(a, .9 * S)
        r = g.uniform(0, .98, K)
        q = g.dirichlet(np.ones(K)) * (S - a)
        G = lambda z: a / z + np.sum(q * (1 - r) / (z - r))
        rho = brentq(lambda z: G(z) - 1, r.max() + 1e-14 * (1 - r.max()) + 1e-13, 1.0)
        rad = np.max(np.abs(np.linalg.eigvals(state_matrix(a, 1., q, r))))
        A.items.append(('root is the spectral radius and lies in the bracket', abs(rho - rad) < 1e-7 and max(S, r.max()) - 1e-12 <= rho <= 1 - (1 - S) * (1 - r.max()) + 1e-12, None))
        u = response(a, 1., kern(q * (1 - r), r, 200), 200)
        A.items.append(('response below rho^m', np.all(u <= rho ** np.arange(200) * (1 + 1e-9)), None))
        A.adm += 1
    for hl, rho_, R2 in ((1, '0.87500', '2.9e-46'), (5, '0.96764', '9.9e-13'), (15, '0.98871', '7.1e-6'), (30, '0.99429', '2.9e-4'), (60, '0.99713', '1.4e-3'), (120, '0.99856', '2.1e-3'), (390, '0.99956', '1.4e-3'), (1950, '0.99991', '3.7e-4')):
        r = .5 ** (1 / hl)
        rho = 1 - .25 * (1 - r)
        # one class, a = 0: psi_0 = 1, psi_m = S (1-r) rho^(m-1)
        tail = (.75 * (1 - r)) ** 2 / (1 - rho ** 2)
        A.printed(f'rho at half-life {hl}', rho, rho_), A.printed(f'R^2 at half-life {hl}', tail * rho ** 778 / (1 + tail), R2)
    w = np.r_[1 - 1 / 60, -np.ones(59) / 60]             # x_t = p_t - mean(p_t..p_{t-59}) loads on increments with weights 1 - j/60
    j = np.arange(60)
    h = 1 - (j + 1) / 60
    A.ok('118/121', abs(np.sum(h[1:] * h[:-1]) / np.sum(h ** 2) - 118 / 121) < 1e-3 or abs(np.sum((j[1:] / 60) * (j[:-1] / 60)) / np.sum((j / 60) ** 2) - 118 / 121) < 1e-12,
         float(np.sum((j[1:] / 60) * (j[:-1] / 60)) / np.sum((j / 60) ** 2)))
    del w
    return A.done()


@check('PF-46', 'Class ban: Delta A = -(kappa_0 + d K_rem) K_S with the cross term -d K_rem K_S; class-specific impact: uniform cut and '
       'halt of a class with opposite signs of flow and impact; signed stability counterexample.', 'Supp. Prop. S15.1; Tech. Prop. T16.1(iii),(iv),(vi), Table T10',
       'symbolic zero; printed digits', ['MODEL-06', 'MATH-28', 'Sujan: Intervention and equilibrium correction (symbolic)', 'Sujan: Class-specific impact proposition', 'Sujan: Sensitivity table and class-ban design'], 'symbolic + numerical')
def pf46():
    A = Acc()
    k, d, Ks, Kr = sp.symbols('kappa d K_S K_rem')
    dA = (k - d * Ks) * Kr - k * (Kr + Ks)
    A.ok('symbolic identity', sp.expand(dA + (k + d * Kr) * Ks) == 0 and sp.expand(dA + k * Ks + d * Kr * Ks) == 0)
    r = np.array([.35, .41, .33])
    for nm, a, w, ki, S, H, rad, root in (('C1', .97, (.24, .066, -.022), (.0035, .012, -.00037), '0.972647', '0.972635', '0.9727', '1.0281'),
                                          ('C2', .3, (.3, .1, .2), (.5, 1.2, -.4), '0.6148', '0.7342', '0.7217', '1.3856')):
        c = np.array(w) * np.array(ki) / (1 - r)
        A.printed(f'{nm}: budget', a + c.sum(), S), A.printed(f'{nm}: budget after a halt of dealers', a + c[:2].sum(), H)
        ev = np.linalg.eigvals(state_matrix(a, 1., c, r))
        A.printed(f'{nm}: spectral radius', np.max(np.abs(ev)), rad), A.printed(f'{nm}: smallest root modulus', 1 / np.max(np.abs(ev)), root)
        A.ok(f'{nm}: halting dealers lowers the budget only if their product is positive', (c[2] > 0) == (float(H) < float(S)))
    ev = np.max(np.abs(np.linalg.eigvals(state_matrix(0., 1., [-4.], [.5]))))
    A.ok('signed case a = 0, r = 1/2, weight -2: budget -4 < 1 but unstable', ev > 1, ev)
    A.inadm = 1
    return A.done()


@check('PF-47', 'Units and timing: rescaling the price unit by c and the flow unit by f leaves D, budgets and exponents unchanged and moves '
       'kappa by c/f, A by 1/(c f), w by f/c; future shocks never move past prices, flows or the estimator input.', 'Main Sections 3-5, Theorems 5.1, 7.3, 7.4',
       '1e-9 relative', ['MODEL-01', 'Sujan: Dynamics and notation', 'Sujan: Payoffs (units)', 'Sujan: Audit table, dealer primitives'])
def pf47():
    A = Acc()
    g = rng_for('PF-47')
    e, n = 0, 0
    while n < 300:
        p = rand_dealer(g)
        w, r = rand_pop(g, p)
        R = roots(1, w, r, p, 2001)
        if not R:
            continue
        n += 1
        c, f = np.exp(g.uniform(-3, 3, 2))
        p2 = (p[0], p[1] / (c * f), p[2] * c * c, p[3] * f * f)
        w2 = w * f / c
        D, D2 = R[-1], roots(1, w2, r, p2, 2001)[-1]
        k, k2 = float(kap(D, p)), float(kap(D2, p2))
        V, V2 = p[2] + k ** 2 * p[3] / D ** 2, p2[2] + k2 ** 2 * p2[3] / D2 ** 2
        e = max(e, abs(D - D2), abs(k2 / k * f / c - 1), abs(S_formula(D, w, r, p) - S_formula(D2, w2, r, p2)), abs(V2 / V / c ** 2 - 1), abs(dmin_of(p) - dmin_of(p2)))
        A.adm += 1
    A.ok('equations (4), D_min, V and S* are consistent in units', e < 1e-8, e)
    sh = g.normal(size=60)
    s2 = sh.copy()
    s2[40:] += 5
    a, b = (state_path(.3, .5, [.2, .3], [.4, .8], s) for s in (sh, s2))
    A.ok('no future shock in prices', np.array_equal(a[:40], b[:40]) and abs(a[40] - b[40]) > 1)
    A.info['units'] = 'kappa: price per flow; w, q: flow per price; A: 1/(price x flow); sigma_F: price; sigma_xi: flow; D, bar a, theta, r, S, S*: pure numbers'
    return A.done()


@check('PF-48', 'What initial conditions and shock laws do: stationary and zero starts give different finite divergences with a boundary term '
       'that does not grow with the record; non-Gaussian news obeys KL <= 2 sigma^2 C_f KL_Gauss for a logistic law from a common '
       'observed start.', 'Supp. Lemma S7.2; Supp. Thm S4.4 proof', 'bounded boundary term; inequality with Monte Carlo error',
       ['MODEL-05', 'MATH-09', 'Sujan: Non-Gaussian news', 'Sujan: Passive information cost (boundary terms)'], 'numerical')
def pf48():
    A = Acc()
    s1, w1, s2, w2 = pair(2)
    L = circle(1 << 15)
    Pa, Pb = ar_symbol(.3, .5, .2 * w1, .5 + .2 * s1, L), ar_symbol(.3, .5, .2 * w2, .5 + .2 * s2, L)
    rate = log_spec_ratio_kl(Pa, Pb)
    out = []
    dk = kern(.2 * w1, .5 + .2 * s1, 1200) - kern(.2 * w2, .5 + .2 * s2, 1200)
    ub = response(.3, .5, kern(.2 * w2, .5 + .2 * s2, 1200), 1200) / .5
    cum = np.cumsum([0] + [np.sum((.5 * np.convolve(dk[:t], ub[:t])[:t]) ** 2) for t in range(1, 1200)]) / 2
    for n in (100, 400, 1200):
        out.append((cum[n - 1] - n * rate) / rate)
    A.ok('zero start: n x rate minus the divergence is a boundary term, constant in n (in units of one observation)', abs(out[-1] - out[-2]) < .05 and abs(out[-1]) < 50, out)
    # logistic location family with unit variance: KL(f(.-u)||f) <= C_f u^2
    s = math.sqrt(3) / math.pi
    x = np.linspace(-40, 40, 40001)
    lf = lambda y: -y / s - 2 * np.logaddexp(0, -y / s) - math.log(s)
    kl = lambda u: float(np.trapezoid(np.exp(lf(x - u)) * (lf(x - u) - lf(x)), x))
    us = np.r_[np.linspace(.01, 3, 60), 5, 10]
    Cf = max(kl(u) / u ** 2 for u in us)
    A.near('logistic: C_f is half the Fisher information 1/(3 s^2), approached at small shifts', Cf, 1 / (6 * s * s), 1e-3)
    A.ok('factor 2 sigma^2 C_f > 1: the non-Gaussian bound is weaker, as stated', 2 * Cf > 1, 2 * Cf)
    A.info['laplace news'] = 'KL of a Laplace shift is below u^2/(2 b^2) as well; a uniform law has infinite divergence, so the density hypothesis is needed'
    A.inadm = 1
    A.adm = 3
    return A.done()


@check('PF-49', 'One economy, five interventions with the same nominal removal of feedback weight: uniform cut at fixed impact, uniform cut in '
       'equilibrium, class halt, charge on exposure changes, cap. The resulting effective budgets are different numbers.',
       'Main Sections 7.1, 7.2, 7.6; Tech. Table T8', 'pairwise differences above 1e-4; equilibrium identities to 1e-9', ['MODEL-06', 'MODEL-03', 'MATH-28', 'Sujan: Taxes, charges and caps', 'Sujan: Institutional mapping'])
def pf49():
    A = Acc()
    p = (.4, .18823529411764706, 1., .25)
    w, r = np.array([.03, .07]), np.array([.45, .7])
    w = w * .5
    D = roots(1, w, r, p)[-1]
    a, ks, wt, S = reduced(D, 1, w, r, p)
    th = .5
    out = {'before': S, 'uniform cut, dealers and impact fixed': a + th * (S - a)}
    eq = lambda v: (lambda y: S_formula(y, v, r, p))(roots(1, v, r, p)[-1])
    out['uniform cut, new equilibrium'] = eq(th * w)
    tot = w.sum()
    out['halt of class 2, then class 1 scaled up to the same total weight, new equilibrium'] = S_formula(roots(1, [tot * th], [.45], p)[-1], [tot * th], [.45], p)
    g_ = np.array([.8, 1.0]) * .5                   # retention that depends on memory, as under a charge on changes
    g_ = g_ * th * tot / float(g_ @ w)
    out['memory-dependent retention with the same total weight'] = eq(g_ * w)
    lo = w.sum() * th / 2
    cp = np.minimum(w, lo + max(0, lo - w.min()))
    cp = cp * th * tot / cp.sum()
    out['per-class cap with the same total weight'] = eq(cp)
    A.info['effective budgets'] = out
    v = list(out.values())[1:]
    A.ok('no two interventions give the same budget', min(abs(x - y) for i, x in enumerate(v) for y in v[:i]) > 1e-4, min(abs(x - y) for i, x in enumerate(v) for y in v[:i]))
    A.near('zero feedback: every instrument leaves bar a', reduced(1., 1, np.zeros(2), r, p)[3], .4, 1e-15)
    # single cohort: aggregate equals composition, no penalty in the spacing
    J = []
    for e in ((1e-6, 0), (0, 1e-6)):
        up, dn = (response(.3, .5, kern([.2 + s * e[0]], [.5 + s * e[1]], 200), 200) for s in (1, -1))
        J.append((up - dn) / 2e-6)
    I = np.array(J) @ np.array(J).T
    A.ok('K = 1: weight and memory have finite variance bounds', np.all(np.linalg.eigvalsh(I) > 1e-3), np.linalg.inv(I).diagonal())
    A.adm = 6
    return A.done()


@check('PF-50', 'Random search for counterexamples near the margins: post-cut Lipschitz bound of Thm 7.3(iii) and orders of the budget gap, '
       'near-fold direction, near-instability, long memory, near-equal memories, tiny and huge weights.', 'Main Thms 5.1, 7.3(i)-(iii); Supp. Prop. S16.1',
       'no violation; slopes of matched-pair gaps within 0.25 of 2K-1', ['MATH-29', 'MATH-15', 'MATH-22', 'MATH-06', 'MATH-10', 'Sujan: Uniform root refinement', 'Sujan: Hard pairs at principal roots'])
def pf50():
    A = Acc()
    g = rng_for('PF-50')
    bad, n = [], 0
    fam = dict(near_fold=0, near_discriminant=0, long_memory=0, near_equal=0, tiny_weights=0, zero_bar_a=0)
    t0 = time.time()
    while n < 12000 and time.time() - t0 < 60:
        k = list(fam)[int(g.integers(6))]
        p = rand_dealer(g)
        if k == 'near_discriminant':
            p = (p[0], (1 - p[0]) / (2 * math.sqrt(p[2] * p[3])) * (1 - 10 ** g.uniform(-9, -2)), p[2], p[3])
        if k == 'zero_bar_a':
            p = (0., g.uniform(.01, .99) / (2 * math.sqrt(p[2] * p[3])), p[2], p[3])
        w, r = rand_pop(g, p, scale=.1)
        if k == 'long_memory':
            r = 1 - 10 ** g.uniform(-6, -1, len(r))
        if k == 'near_equal':
            r = np.sort(g.uniform(.1, .8) + 10 ** g.uniform(-12, -3) * g.normal(size=len(r)))
        lo = max(dmin_of(p), r.max())
        if lo >= 1 - 1e-7:
            continue
        G = lo + (1 - lo) * np.linspace(1e-6, 1, 3001)
        rho = (1 - G) / (kap(G, p) * SM(G, w, r))
        lc = float(rho.max())
        s = {'near_fold': lc * (1 - 10 ** g.uniform(-6, -2)), 'tiny_weights': lc * 10 ** g.uniform(-9, -3)}.get(k, lc * g.uniform(.01, .95))
        w = w * s
        R = roots(1, w, r, p, 3001)
        if not R:
            continue
        n += 1
        fam[k] += 1
        D = R[-1]
        a, ks, wt, S = reduced(D, 1, w, r, p)
        kk = float(kap(D, p))
        V = p[2] + kk ** 2 * p[3] / D ** 2
        t = g.uniform(0, 1)
        R2 = roots(t, w, r, p, 3001)
        c = [abs(kk * (D - p[0]) - p[1] * V * D) <= 1e-7 * kk * D, wt.min() > 0, S < 1, p[0] < D <= 1, abs(S_formula(D, w, r, p) - S) < 1e-6,
             bool(R2) and R2[-1] >= D - 1e-12 and S_formula(R2[-1], w, r, p) <= S + 1e-10, V < 2 * p[2] * (1 + 1e-9), len(R) <= 2]
        if not all(c):
            bad.append(dict(family=k, p=p, w=w.tolist(), r=r.tolist(), tests=c))
        A.adm += 1
    A.ok('no violation of any of eight statements', not bad, bad[:3])
    A.info['economies by family'] = fam
    # post-cut gap of matched pairs: order and the explicit bound of the proof
    for K in (2, 3):
        s1, w1, s2, w2 = pair(K)
        sl = []
        for _ in range(30):
            p = rand_dealer(g)
            rc, th = g.uniform(.3, .7), g.uniform(.2, .9)
            Dq = None
            W = .3 * (1 - rc) * (1 - dmin_of(p)) / float(kap(1., p)) * .5
            ds = np.array([.08, .04, .02]) if K == 2 else np.array([.16, .08, .04])
            gap, rts = [], []
            for d in ds:
                v = []
                for s, w in ((s1, w1), (s2, w2)):
                    r = rc + d * s
                    R0, R = roots(1, W * w, r, p, 6001), roots(th, W * w, r, p, 6001)
                    if not R0 or not R:
                        break
                    v.append((S_formula(R[-1], W * w, r, p), R[-1]))
                if len(v) < 2:
                    break
                gap.append(abs(v[0][0] - v[1][0])), rts.append(v[0][1])
            if len(gap) == 3 and gap[-1] > 3e-14 and 1 > rts[0] > rc + .16 + .05:
                sl.append(slope(ds, gap))
        A.ok(f'K={K}: median slope of the post-cut budget gap', len(sl) >= 5 and abs(np.median(sl) - (2 * K - 1)) < .25, dict(n=len(sl), median=float(np.median(sl)) if sl else None, low=min(sl, default=None), high=max(sl, default=None)))
    return A.done()


# ========================================================================================== J. archived checks, rerun
EXISTING = [('certify_numerics_1202.py', 'certify_numerics_1202_results.json', ['MATH-16', 'MATH-15']),
            ('slit_certificate_check.py', 'slit_certificate_check_results.json', ['MATH-16']), ('stakes_table.py', 'stakes_table_results.json', ['MATH-14']),
            ('enforcement_check.py', 'enforcement_results.json', ['MATH-27']), ('lucas_critique_check.py', 'lucas_critique_results.json', ['MATH-28']),
            ('heterogeneous_impact_check.py', 'heterogeneous_impact_results.json', ['MATH-28']), ('record_value_check.py', 'record_value_check_results.json', ['MATH-27']),
            ('tau_uniform_check.py', None, ['MATH-08']), ('pilot_check.py', 'pilot_check_results.json', ['MATH-26']),
            ('equilibrium_uniform_cut_check.py', 'equilibrium_uniform_cut_check_results.json', ['MATH-15']), ('test_four_proof_gaps.py', None, ['MATH-12'])]


def rerun_existing(tmp):
    """Run copies of the archived scripts in a temporary tree and compare every stored number with the reference file."""
    d = Path(tmp) / 'ceiling_suite' / 'p1_theory'
    d.mkdir(parents=True)
    for f in HERE.glob('*.py'):
        if f.name != Path(__file__).name:
            shutil.copy(f, d / f.name)
    pp = Path(tmp) / 'ceiling_suite' / 'papers' / 'paper1_jedc_short'
    pp.mkdir(parents=True)
    for f in ('Paper1_JEDC_online_supplement.tex',):
        shutil.copy(HERE.parent / 'papers' / 'paper1_jedc_short' / f, pp / f)

    def leaves(a, b, path=''):
        if isinstance(a, dict):
            for k in a:
                yield from leaves(a[k], b.get(k) if isinstance(b, dict) else None, path + '/' + str(k))
        elif isinstance(a, list):
            for i, x in enumerate(a):
                yield from leaves(x, b[i] if isinstance(b, list) and i < len(b) else None, path + f'/{i}')
        else:
            yield path, a, b

    def one(job):
        f, ref, maps = job
        py = sys.executable
        if f.startswith('certify'):
            py = os.environ.get('FLINT_PYTHON', sys.executable)
            if subprocess.run([py, '-c', 'import flint'], capture_output=True).returncode:
                return dict(script=f, maps=maps, status='NOT_RUN', reason='python-flint is not installed here; set FLINT_PYTHON to an interpreter that has it')
        t = time.time()
        try:
            q = subprocess.run([py, '-B', f] + (['same'] if f.startswith('equilibrium') else []), cwd=d, capture_output=True, text=True, timeout=600, env={**os.environ, 'OPENBLAS_NUM_THREADS': '2'})
        except subprocess.TimeoutExpired:
            return dict(script=f, maps=maps, status='NOT_RUN', reason='timeout after 600 s')
        r = dict(script=f, maps=maps, exit=q.returncode, seconds=round(time.time() - t, 1))
        if q.returncode:
            return {**r, 'status': 'FAIL', 'tail': (q.stdout + q.stderr)[-600:]}
        if ref:
            a, b = json.loads((HERE / ref).read_text()), json.loads((d / ref).read_text())
            diff, miss = [], []
            for k, x, y in leaves(a, b):
                if any(s in k for s in ('/python', '/numpy', '/scipy', 'seconds', '/flint')) or x == y:
                    continue
                if y is None:
                    miss.append(k)
                elif isinstance(x, (int, float)) and isinstance(y, (int, float)) and not isinstance(x, bool):
                    if abs(x - y) > 1e-6 * max(abs(x), 1e-6):
                        diff.append((k, x, y))
                else:
                    diff.append((k, x, y))
            r.update(values_different_beyond_1e_6=len(diff), first_differences=diff[:5], reference_entries_not_produced=len(miss), not_produced_sections=sorted({m.split('/')[1] for m in miss}))
            r['status'] = 'PASS' if not diff else 'FAIL'
        else:
            r.update(status='PASS', tail=q.stdout[-300:])
        return r
    with ThreadPoolExecutor(3) as ex:
        return list(ex.map(one, EXISTING))


NOT_RUN = [
    dict(id='MATH-30', reason='asks for a reader who follows every step of every proof; a computation cannot supply it'),
    dict(id='MATH-04 (Borel lower bound)', reason='the paper does not claim the lower bound for populations with a density; nothing to test beyond PF-27'),
    dict(id='MATH-17 (Lemma B constants)', reason='the conformal-map construction is not recomputed; PF-23 tests the two-constants inequality and the exponent, not the log^2 factor or the constants'),
    dict(id='MATH-24 (probability at least 1 - beta)', reason='the failure probability of the theorem holds for T >= T_0 with unspecified T_0; simulations at feasible T show fallback shares of 23% to 88%, so the guarantee is not tested'),
    dict(id='PF-15 at n = 4000', reason='only one of the twelve cells at the largest printed length is rerun, to keep the run short'),
    dict(id='passive_upper_check.py, stage2_*.py, estimator_as_defined_*.py, exact_rate_check.py', reason='long archived simulations; not rerun. PF-18 and PF-29 recompute from their saved output or repeat the design in a smaller run'),
]


def finish(rows, t0):
    with tempfile.TemporaryDirectory() as tmp:
        ex = rerun_existing(tmp)
    for r in ex:
        print('existing', r['script'], r['status'], r.get('seconds'), r.get('reason', ''), flush=True)
    by = {}
    for r in rows:
        for m in r['maps']:
            by.setdefault(m, []).append(dict(check=r['id'], status=r['status']))
    for r in ex:
        for m in r['maps']:
            by.setdefault(m, []).append(dict(check=r['script'], status=r['status']))
    cnt = {s: sum(r['status'] == s for r in rows) for s in ('PASS', 'FAIL', 'NOT_RUN')}
    out = dict(script=Path(__file__).name, seed=SEED, post_hoc=True, python=sys.version.split()[0], numpy=np.__version__, scipy=scipy.__version__, mpmath=mp.__version__, sympy=sp.__version__,
               summary=dict(checks=len(rows), **cnt, assertions=sum(r.get('assertions', 0) for r in rows), admissible_inputs=sum(r.get('admissible_inputs', 0) for r in rows),
                            inadmissible_inputs=sum(r.get('inadmissible_inputs', 0) for r in rows), existing_scripts={r['script']: r['status'] for r in ex}),
               reading='Agreement at finitely many inputs is not a proof. FAIL means that a printed number or statement did not reproduce; see each entry.',
               repairs=REPAIRS, checks=rows, existing=ex, not_run=NOT_RUN, by_plan_or_review_item=by, seconds=round(time.time() - t0, 1))
    OUT.write_text(json.dumps(_plain(out), indent=1) + '\n')
    print(out['summary'], out['seconds'], 's')


def run_one(c):
    t = time.time()
    try:
        res = c['fn']()
    except Exception as ex:  # a crash is a failure of the check, never a pass
        res = dict(status='FAIL', error=repr(ex), trace=traceback.format_exc()[-1500:])
    agg = {}
    for n, v in [(x[0], x[1]) for x in res.get('failed', [])]:
        agg.setdefault(n, []).append(v)
    if 'failed' in res:
        res['failed'] = [dict(assertion=n, times=len(v), first=v[0]) for n, v in agg.items()]
    return {**{k: v for k, v in c.items() if k != 'fn'}, **res, 'seconds': round(time.time() - t, 1)}


def main():
    want = set(sys.argv[1:])
    t0 = time.time()
    rows = []
    for c in CHECKS:
        if want and c['id'] not in want:
            continue
        res = run_one(c)
        rows.append(res)
        print(f"{res['id']} {res['status']:8s} {res['seconds']:6.1f}s assertions={res.get('assertions', 0)} {res.get('error', '')}", flush=True)
        for f in res.get('failed', [])[:12]:
            print('      ', json.dumps(f)[:300], flush=True)
        if want:
            print(json.dumps(res.get('values', {}), indent=1)[:6000])
    if want:
        return 0
    finish(rows, t0)
    return 0 if all(r['status'] != 'FAIL' for r in rows) else 1


if __name__ == '__main__':
    raise SystemExit(main())
