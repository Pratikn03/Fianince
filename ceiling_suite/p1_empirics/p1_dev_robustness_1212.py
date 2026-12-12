"""Development-data robustness of the Taiwan calibration (post hoc, exploratory, not registered).

Written 11-12 December 2026, after the calibration, the registered holdout and the earlier post hoc checks were known.
It answers an internal review that asked whether the tag-to-price information ratio (about 4.7e5) survives
class-specific impact or ONE alternative common to prices and tags, what the preprocessing does to data without
feedback, how well the rules are identified under AR(2) errors, and how certain the sign of a dealers' halt is.

Data: the TWSE responses of 2013-01-02 to 2016-12-30 only, read through P1T_RAW_DIR exactly as
p1_ratio_interval_1205.py reads them (its load_prep, with its date assertions; this script asserts again that no file
and no panel date is later than 2016-12-30). The validation and holdout periods and their outputs are not opened.
p1t_executor.py, p1m_core.py and p1_dev_checks.py are used unchanged.

DESIGN. Fixed before the full run. The code was debugged on a simulated market (--smoke, another seed) and against
point values that were already published; every specification listed here is reported.

1. PROVENANCE. File counts, SHA-256 of every response against the download manifest, missing and duplicate days against
   the exchange's own trading-day list (FMTQIK), duplicate codes, date stamps, buy - sell = net and the sum of the
   classes, TAIEX in MI_INDEX against FMTQIK, the panel's size, and an independent rebuild of the proxy x (pandas)
   with a test that x_t does not change when later prices are removed (beta held).

2. NOTATION. Estimated economy P0: price equation x_t = sum_j a_j x_{t-j} + sum_c k_c u_{c,t-1} + e_t and rules
   u_{c,t} = r_c u_{c,t-1} + w_c x_{t-d} + n_{c,t}. COMMON impact: k_c = kappa for all c (equation "price"). CLASS impact:
   k_c from the equation "price_by_class" (with that equation's own a_j). An alternative P1(R, W) gives every class one
   feedback memory R and free weights W_c; impacts, a_j and the law of non-feedback flow are the same as in P0.
     J_price(R, K): Whittle rate KL(P0 || P1) per stock-day of prices alone; it depends on P1 only through R and
                    K = sum_c k_c W_c (p1m_core.kl_rate, rewritten with log1p for accuracy).
     J_tags(R, W):  rate of prices and class flows, (1/2) E[d' Om^-1 d] (p1m_core.q1_tags).
   Ratios (tags over prices):
     SEP   min J_tags / min J_price, each record against its own closest alternative (the published definition).
   and, with ONE alternative for both records:
     TAGCLOSE    P1 = the alternative closest for the tags. Its ratio is never above SEP.
     PRICECLOSE  P1 = the alternative closest for prices, the split of K over classes chosen to minimize J_tags.
                 Its ratio is never below SEP.
     MEANW       R = the mean of the r_c weighted by k_c w_c; weights W_c = w_c. Chosen without looking at either rate.
     MEANH       the same R, weights that keep every class's budget contribution: W_c = w_c (1 - R) / (1 - r_c).
     NOFB        W = 0: no feedback at all.
     WORST       the smallest J_tags / J_price over all single-memory alternatives with |R| <= 0.99 and aggregate
                 contribution |K / (1 - R)| <= max(1 - sum a_j, 0.01) (the box of the calibration), found on a 43 x 61
                 grid and polished by Nelder-Mead; a local search, not a certified minimum.
   Sensitivity of J_tags: Om replaced by the covariance of the flow residuals given the same day's price residual
   (OMCOND), because same-day flow and price residuals are correlated and the published rate ignores it.

3. RATIO RUNS. Specifications of p1_dev_checks (baseline, limit_excluded, first_differenced, first_differenced_all_days),
   each under COMMON and CLASS impact. Intervals: stationary date-block bootstrap, mean block 20, B = 199, seed
   20261212, the same dates for every equation; parameters re-estimated and every alternative re-optimized in each
   resample; the tagged record's moments and Om held at the full sample, as in p1_ratio_interval_1205.py. Baseline
   again with mean block 60.

4. AR(2) RULE ERRORS on the panel itself (baseline only): the same ratios with each rule's two minima (8 combinations, point
   values), and at the lowest sum of squares with the bootstrap of item 3 (each resample takes its own global minimum).
   The flow part of d is whitened with the class's AR(2) polynomial; Om is the covariance of the whitened residuals.

5. AR(2) PROFILE. For each class: 200 random starts (seed 20261213) and the share of starts per minimum; profile sum of
   squares over r on [-0.95, 0.98] (step 0.01); LR(r) = n log(SSR(r) / min SSR). Near-optimal set at two cutoffs: 3.84
   (independent rows, too narrow here) and the 95th percentile over the date-block resamples of the LR at the
   full-sample minimizer. Share of resamples whose global minimum is in the other basin.

6. DEALERS' HALT. H_D = k_D w_D / (1 - r_D); a halt changes the budget by -H_D. Estimate, interval, share of resamples
   with H_D < 0, for common and class impact, white and AR(2) errors, the four specifications, and the dealers' own
   account. "Sign determined" means that the 95% interval excludes zero.

7. NULL PANELS: the whole preprocessing and estimator on data with no response of flows to prices (20 panels each, seed
   20261214; 300 stocks, 982 days; price = beta_i x market random walk + own random walk, beta re-estimated).
     N0  flows AR(1) at the estimated r_c, no impact, independent of prices.
     N1  flows AR(5) fitted to the panel, with permanent same-day and next-day impact on the price fitted to the
         panel, and still no response of flows to prices. This is reverse causality with the panel's own sizes.
     N2  the real panel with every flow shifted circularly by 20 equally spaced offsets of 60 to 922 days: the real
         prices, the real flows with their common-date shocks, and no link between them.
   Reported: estimates, SEP, TAGCLOSE, NOFB and whole-panel nats. Reading fixed now: if the null panels return ratios of the
   size of the published one, the ratio is not evidence of feedback; if N1 returns a foreign response w or a total U whose
   5%-95% range over panels reaches the development estimate, reverse causality alone can produce that estimate.
     KPSS (constant, automatic lags, 5% value 0.463) on x, first 5 panels of N0 and N1, against the real panel.

8. STABLE COHORTS (point values, and intervals for the first two): dealers' own account; the dealer total on the same
   stock-days; same-day timing d = 0; one price lag; halves 2013-14 and 2015-16; 2015-16 with beta estimated on
   2013-14 only (no look-ahead in beta).

9. TIMELINE. Commit times of protocol and result files and the run times stored in the development outputs.

Runs: the full analysis was run once, then a second time with the same seeds after one timeline label (the draft's commit
had been labelled as the registration) and a division warning were fixed. Every number of the two runs agrees.

Usage:
  P1T_RAW_DIR=/path/to/P1T_raw_dev_2013_2016 python p1_dev_robustness_1212.py            # writes results once
  python p1_dev_robustness_1212.py --smoke                                               # simulated market, no file
"""
import datetime
import gzip
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from collections import Counter
from multiprocessing import get_context
from pathlib import Path

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ.setdefault(_v, '1')
import numpy as np  # noqa: E402
from scipy.optimize import minimize, minimize_scalar  # noqa: E402

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import p1_dev_checks as dc  # noqa: E402
import p1m_core as pm  # noqa: E402
import p1t_executor as ex  # noqa: E402
from p1_ratio_interval_1205 import load_prep  # noqa: E402

OUT = HERE / 'results' / 'p1_dev_robustness_1212.json'
LAST = '20161230'
CL = pm.CLASSES
B, SEED, MEAN_BLOCK = 199, 20261212, 20
SEED_START, SEED_NULL, N_NULL = 20261213, 20261214, 20
RMAX = pm.R_MAX
PAIRS = ('TAGCLOSE', 'PRICECLOSE', 'MEANW', 'MEANH', 'NOFB', 'WORST')
M_HALF = pm.M_GRID // 2
Z = np.exp(-1j * np.pi * (np.arange(M_HALF) + 0.5) / M_HALF)      # upper half of p1m_core's grid; the rest is conjugate
WORKERS = 8


# ---------------------------------------------------------------------------------------------------------------------
# Rates
# ---------------------------------------------------------------------------------------------------------------------

class Price:
    """J_price(R, K) for the economy (a, impacts k, r, w, delay)."""

    def __init__(self, a, k, r, w, delay):
        self.a, self.k, self.r, self.w, self.delay = (np.asarray(a, float), np.asarray(k, float),
                                                      np.asarray(r, float), np.asarray(w, float), delay)
        self.zd = Z ** (1 + delay)
        self.kern = sum(kc * wc / (1 - rc * Z) for kc, rc, wc in zip(self.k, self.r, self.w))
        self.A = 1 - sum(aj * Z ** (j + 1) for j, aj in enumerate(self.a)) - self.zd * self.kern
        self.q = -self.zd / self.A

    def delta(self, R, K):
        e = self.q * (K / (1 - R * Z) - self.kern)                # (A' - A) / A
        return 2 * e.real + e.real ** 2 + e.imag ** 2

    def rate(self, R, K):
        d = self.delta(R, K)
        if np.min(d) <= -1:
            return np.inf
        return float(0.5 * np.mean(d - np.log1p(d)))

    def best_K(self, R):
        g = self.q / (1 - R * Z)
        e0 = -self.q * self.kern
        K = -np.mean(g.real * e0.real) / np.mean(g.real ** 2)
        for _ in range(4):                                         # Gauss-Newton on the exact rate
            e = e0 + K * g
            d = 2 * e.real + np.abs(e) ** 2
            dd = 2 * g.real + 2 * (g.conj() * e).real
            h = np.mean(dd ** 2)
            K -= np.mean(dd * d / (1 + d)) / h
        return float(K)

    def closest(self):
        grid = np.linspace(-RMAX, RMAX, 199)
        v = np.array([self.rate(R, self.best_K(R)) for R in grid])
        best = (np.inf, None)
        loc = [i for i in range(len(v)) if v[i] <= v[max(i - 1, 0)] and v[i] <= v[min(i + 1, len(v) - 1)]]
        for i in loc:
            s = minimize_scalar(lambda R: self.rate(R, self.best_K(R)), method='bounded',
                                bounds=(grid[max(i - 1, 0)], grid[min(i + 1, len(v) - 1)]), options={'xatol': 1e-11})
            for f, R in ((s.fun, s.x), (v[i], grid[i])):
                if f < best[0]:
                    best = (float(f), float(R))
        return best[0], best[1], self.best_K(best[1])


class Record:
    """Second moments, over the tagged rows, of s_t, s_{t-1}, s_{t-2} and of G(R)_t, ..., G(R)_{t-3}, G(R) = s/(1 - R L);
    computed at 64 Chebyshev nodes in atanh(R) and interpolated (checked against p1m_core.q1_tags)."""
    NODES = 64

    def __init__(self, S, ok):
        self.n = int(ok.sum())
        h = np.arctanh(RMAX)
        j = np.arange(self.NODES)
        self.x = np.cos(np.pi * j / (self.NODES - 1))
        self.h = h
        self.wb = (-1.0) ** j
        self.wb[[0, -1]] *= 0.5
        sl = [self._lag(S, m)[ok] for m in range(3)]
        out = []
        for t in self.x:
            G = pm.ar_filter(S, np.tanh(h * t))
            V = np.vstack(sl + [self._lag(G, m)[ok] for m in range(4)])
            out.append(V @ V.T / self.n)
        self.g = np.array(out)

    @staticmethod
    def _lag(a, m):
        if m == 0:
            return a
        o = np.zeros_like(a)
        o[:, m:] = a[:, :-m]
        return o

    def gram(self, R):
        d = np.arctanh(np.clip(R, -RMAX, RMAX)) / self.h - self.x
        if np.any(np.abs(d) < 1e-14):
            return self.g[int(np.argmin(np.abs(d)))]
        c = self.wb / d
        return np.tensordot(c, self.g, 1) / c.sum()


class Tags:
    """J_tags(R, W) for rules (r, w) with AR(2) errors phi (zeros: white errors) and innovation covariance om."""

    def __init__(self, rec, r, w, om, phi=None):
        self.rec, self.oi = rec, np.linalg.inv(om)
        self.r, self.w = np.asarray(r, float), np.asarray(w, float)
        phi = np.zeros((3, 2)) if phi is None else np.asarray(phi, float)
        ph = np.column_stack([np.ones(3), -phi])
        self.a = self.w[:, None] * ph
        self.b = np.array([np.convolve(ph[c], [1.0, -self.r[c]]) for c in range(3)])

    def terms(self, R):
        g = self.rec.gram(R)
        M = self.oi * (self.b @ g[3:, 3:] @ self.b.T)
        b = (self.oi * (self.b @ g[3:, :3] @ self.a.T)).sum(1)
        c0 = float((self.oi * (self.a @ g[:3, :3] @ self.a.T)).sum())
        return M, b, c0

    def rate(self, R, W):
        M, b, c0 = self.terms(R)
        W = np.asarray(W, float)
        return max(float(0.5 * (c0 - 2 * W @ b + W @ M @ W)), 0.0)

    def free(self, R):
        M, b, c0 = self.terms(R)
        W = np.linalg.solve(M, b)
        return 0.5 * (c0 - float(W @ b)), W

    def given_K(self, R, k):
        """(J*, K*, q): min of J_tags over W with k'W = K is J* + (K - K*)^2 / (2 q)."""
        M, b, c0 = self.terms(R)
        W = np.linalg.solve(M, b)
        Mk = np.linalg.solve(M, k)
        return 0.5 * (c0 - float(W @ b)), float(k @ W), float(k @ Mk), W, Mk

    def closest(self):
        grid = np.linspace(-RMAX, RMAX, 133)
        v = np.array([self.free(R)[0] for R in grid])
        best = (np.inf, None)
        for i in [i for i in range(len(v)) if v[i] <= v[max(i - 1, 0)] and v[i] <= v[min(i + 1, len(v) - 1)]]:
            s = minimize_scalar(lambda R: self.free(R)[0], method='bounded',
                                bounds=(grid[max(i - 1, 0)], grid[min(i + 1, len(v) - 1)]), options={'xatol': 1e-10})
            for f, R in ((s.fun, s.x), (v[i], grid[i])):
                if f < best[0]:
                    best = (float(f), float(R))
        return best[0], best[1], self.free(best[1])[1]


def worst(P, T, hbar):
    """Smallest J_tags / J_price over single-memory alternatives in the calibration's box."""
    Rs = np.r_[-RMAX, np.linspace(-0.98, 0.98, 41), RMAX]
    hs = np.linspace(-0.999, 0.999, 61) * hbar

    def val(R, h, t=None):
        if abs(R) > RMAX or abs(h) > 0.999 * hbar:
            return np.inf
        Js, Ks, q, _, _ = T.given_K(R, P.k) if t is None else t
        K = h * (1 - R)
        p = P.rate(R, K)
        if not np.isfinite(p) or p <= 0:
            return np.inf
        return (Js + 0.5 * (K - Ks) ** 2 / q) / p

    best = (np.inf, 0.0, 0.0)
    e0 = -P.q * P.kern
    for R in Rs:
        Js, Ks, q, _, _ = T.given_K(R, P.k)
        K = hs * (1 - R)
        g = P.q / (1 - R * Z)
        e = e0[None, ::4] + K[:, None] * g[None, ::4]
        d = 2 * e.real + e.real ** 2 + e.imag ** 2
        bad = d.min(1) <= -1
        p = 0.5 * np.mean(d - np.log1p(np.maximum(d, -0.999999)), 1)
        v = np.where(bad | (p <= 0), np.inf, (Js + 0.5 * (K - Ks) ** 2 / q) / np.maximum(p, 1e-300))
        i = int(np.argmin(v))
        if v[i] < best[0]:
            best = (float(v[i]), float(R), float(hs[i]))
    f0 = val(best[1], best[2])
    s = minimize(lambda v: val(v[0], v[1] * hbar), [best[1], best[2] / hbar], method='Nelder-Mead',
                 options={'xatol': 1e-5, 'fatol': 1e-6 * f0, 'maxiter': 400})
    if np.isfinite(s.fun) and s.fun < f0:
        return float(s.fun), float(s.x[0]), float(s.x[1] * hbar)
    return f0, best[1], best[2]


def ratios(th, k, rec, om, phi=None, detail=False, do_worst=True):
    """All ratios of the docstring. th: a, r, w, delay; k: the three impacts."""
    k = np.asarray(k, float)
    P, T = Price(th['a'], k, th['r'], th['w'], th['delay']), Tags(rec, th['r'], th['w'], om, phi)
    jp, Rp, Kp = P.closest()
    jt, Rt, Wt = T.closest()
    out = {'SEP': {'price': jp, 'tags': jt, 'R_price': Rp, 'K_price': Kp, 'R_tags': Rt, 'W_tags': Wt.tolist()}}

    def put(name, R, W):
        if not np.isfinite(R) or abs(R) > RMAX:
            out[name] = {'price': np.nan, 'tags': np.nan, 'R': float(R), 'W': None}
            return
        out[name] = {'price': P.rate(R, float(k @ W)), 'tags': T.rate(R, W), 'R': float(R), 'W': np.asarray(W).tolist()}
    put('TAGCLOSE', Rt, Wt)
    Js, Ks, q, W, Mk = T.given_K(Rp, k)
    put('PRICECLOSE', Rp, W + Mk * (Kp - Ks) / q)
    kw = k * th['w']
    R = float((kw * th['r']).sum() / kw.sum())
    put('MEANW', R, np.asarray(th['w'], float))
    put('MEANH', R, th['w'] * (1 - R) / (1 - th['r']))
    put('NOFB', 0.0, np.zeros(3))
    if do_worst:
        hbar = max(1 - float(np.sum(th['a'])), 0.01)
        f, Rw, hw = worst(P, T, hbar)
        Js, Ks, q, W, Mk = T.given_K(Rw, k)
        put('WORST', Rw, W + Mk * (hw * (1 - Rw) - Ks) / q)
        out['WORST']['aggregate_contribution'] = hw
        out['WORST']['box'] = hbar
    for v in out.values():
        v['ratio'] = v['tags'] / v['price'] if v['price'] and v['price'] > 0 else float('nan')
    if not detail:
        return {n: (v['price'], v['tags'], v['ratio']) for n, v in out.items()}
    return out


# ---------------------------------------------------------------------------------------------------------------------
# Estimation
# ---------------------------------------------------------------------------------------------------------------------

def restrict(prep):
    """The universe's rows only; p1m_core then gives the same numbers on a smaller array."""
    U = np.asarray(prep['U'])
    q = {k: prep[k][U] for k in ('x', 'limit', 'usable', 'beta', 'level')}
    q['u'] = {k: v[U] for k, v in prep['u'].items()}
    q['U'] = np.arange(len(U))
    q['codes'] = prep['universe_codes']
    return q


def thetas(eqs, idx=None, p=pm.P_LAGS, delay=pm.DELAY):
    b = {c: pm.ols_from(eqs[c], idx)[0] for c in list(CL) + ['price', 'price_by_class']}
    r, w = np.array([b[c][0] for c in CL]), np.array([b[c][1] for c in CL])
    common = {'a': b['price'][:p], 'r': r, 'w': w, 'delay': delay}
    klass = {'a': b['price_by_class'][:p], 'r': r, 'w': w, 'delay': delay}
    return b, {'common': (common, np.full(3, b['price'][p])), 'class': (klass, b['price_by_class'][p:p + 3])}


def contributions(th, k):
    H = np.asarray(k) * th['w'] / (1 - th['r'])
    return H, float(H.sum()), float(np.sum(th['a']) + H.sum())


def setup(q, mask, p=pm.P_LAGS, delay=pm.DELAY, dealer='DealerTotal'):
    eqs = pm.build_equations(q, mask, delay, p, dealer)
    b, th = thetas(eqs, None, p, delay)
    S, ok = pm.tag_filters(q, mask, {'delay': delay}, dealer)
    common = ok & eqs['price']['ok']
    for c in CL:
        common = common & eqs[c]['ok']
    res = [(eqs[c]['yd'] - eqs[c]['Xd'] @ b[c])[common] for c in CL]
    om = np.cov(np.vstack(res))
    full = np.cov(np.vstack(res + [(eqs['price']['yd'] - eqs['price']['Xd'] @ b['price'])[common]]))
    omc = full[:3, :3] - np.outer(full[:3, 3], full[:3, 3]) / full[3, 3]
    corr = (full[:3, 3] / np.sqrt(np.diag(full)[:3] * full[3, 3])).tolist()
    return eqs, th, Record(S, ok), om, omc, corr, ok


def summary(point, draws):
    d = np.asarray(draws, float)
    d = d[np.isfinite(d)]
    return {'est': float(point), 'ci95': [float(np.percentile(d, 2.5)), float(np.percentile(d, 97.5))],
            'median': float(np.median(d)), 'draws': int(len(d))}


# AR(2) errors -----------------------------------------------------------------------------------------------------------

def ar2_moments(q, mask, c):
    x, u, lag = q['x'], pm.class_flows(q)[c], pm.lag
    base = q['usable'] & mask[None, :]
    m = pm.fe_moments(u, [lag(u, 1), lag(u, 2), lag(u, 3), lag(x, 1), lag(x, 2), lag(x, 3)], base)
    ZZ = np.concatenate([m['yd'][..., None], m['Xd']], -1)
    return np.einsum('itk,itl->tkl', ZZ, ZZ), ZZ, m['ok']


def ar2_w(M, r, f1, f2):
    c0 = np.array([1.0, -(r + f1), r * f1 - f2, r * f2, 0, 0, 0])
    c1 = np.array([0, 0, 0, 0, 1.0, -f1, -f2])
    s = c1 @ M @ c1
    w = float(c1 @ M @ c0 / s)
    return w, float(c0 @ M @ c0 - w * w * s)


def ar2_fit(M, start):
    f = lambda v: ar2_w(M, *v)[1] / M[0, 0]
    s = minimize(f, start, method='BFGS', options={'gtol': 1e-9, 'maxiter': 2000})
    return np.r_[s.x[0], ar2_w(M, *s.x)[0], s.x[1:]], float(s.fun)          # r, w, phi1, phi2


def ar2_profile(M, r, starts):
    f = lambda v: ar2_w(M, r, *v)[1] / M[0, 0]
    best = (np.inf, None)
    for s0 in starts:
        s = minimize(f, s0, method='BFGS', options={'gtol': 1e-9})
        if s.fun < best[0]:
            best = (float(s.fun), s.x)
    return best


PSTART = [np.array(v) for v in ((0.0, 0.0), (0.45, 0.1), (-0.4, -0.15), (0.2, 0.2))]


# ---------------------------------------------------------------------------------------------------------------------
# Null panels
# ---------------------------------------------------------------------------------------------------------------------

def kpss_stat(y):
    """KPSS with a constant and the Hobijn-Franses-Ooms automatic bandwidth (statsmodels' nlags='auto')."""
    n = len(y)
    e = y - y.mean()
    cl = int(np.power(n, 2.0 / 9.0))
    s0, s1 = e @ e / n, 0.0
    for i in range(1, cl + 1):
        g = e[i:] @ e[:-i] / (n / 2.0)
        s0 += g
        s1 += i * g
    l = min(int(1.1447 * np.power((s1 / s0) ** 2, 1.0 / 3.0) * np.power(n, 1.0 / 3.0)), n - 1)
    s = e @ e + 2 * sum((1 - i / (l + 1.0)) * (e[i:] @ e[:-i]) for i in range(1, l + 1))
    return float(np.sum(np.cumsum(e) ** 2) / n ** 2 / (s / n))


def kpss_reject(q):
    v = [kpss_stat(q['x'][i][q['usable'][i]]) for i in range(len(q['x'])) if q['usable'][i].sum() >= 200]
    return float(np.mean(np.array(v) > 0.463)), len(v)


def make_panel(rng, kind, par, n, T):
    burn = 60
    L = np.linalg.cholesky(np.asarray(par['om5'] if kind == 'N1' else par['om']))
    e = np.einsum('ce,eit->cit', L, rng.standard_normal((3, n, T + burn)))
    u = np.zeros_like(e)
    for t in range(T + burn):
        if kind == 'N1':
            u[:, :, t] = e[:, :, t]
            for j in range(1, min(t, 5) + 1):
                u[:, :, t] += np.asarray(par['ar5'])[:, j - 1][:, None] * u[:, :, t - j]
        else:
            u[:, :, t] = e[:, :, t] + (np.asarray(par['r'])[:, None] * u[:, :, t - 1] if t else 0)
    own = rng.normal(0, par['sd_own_net'] if kind == 'N1' else par['sd_own'], (n, T + burn))
    if kind == 'N1':
        own += np.einsum('c,cit->it', np.asarray(par['impact_same_day']), u)
        own[:, 1:] += np.einsum('c,cit->it', np.asarray(par['impact_next_day']), u)[:, :-1]
    u, own = u[:, :, burn:], own[:, burn:]
    market = rng.normal(0, par['sd_market'], T)
    beta = rng.choice(np.asarray(par['betas']), n)
    close = 50 * np.exp(np.cumsum(beta[:, None] * market[None, :] + own, 1))
    vol = np.full((n, T), 1.0e6)
    flows = {k: np.zeros((n, T)) for k in ex.T86_FIELDS}
    flows['foreign_ex'], flows['trust'], flows['dealer_total'] = (u[c] * 1.0e6 for c in range(3))
    flows['dealer_own'] = flows['dealer_total'].copy()
    flows['total3'] = u.sum(0) * 1.0e6
    dates = [f'2013{1 + t // 28:02d}{1 + t % 28:02d}' if t < 336 else f'3{t:07d}' for t in range(T)]
    return ex.Panel(dates, [f'{1000 + i}' for i in range(n)], vol, vol * close, close, np.zeros((n, T), bool), flows,
                    8000.0 * np.exp(np.cumsum(market)))


def null_row(q, mask):
    eqs, th, rec, om, omc, _, _ = setup(q, mask)
    out = {'r': th['common'][0]['r'].tolist(), 'w': th['common'][0]['w'].tolist(), 'kappa': float(th['common'][1][0]),
           'kappa_class': th['class'][1].tolist(), 'sum_a': float(th['common'][0]['a'].sum()),
           'R2_price': pm.ols_from(eqs['price'])[2], 'rows': int(eqs['price']['n'].sum())}
    for m in ('common', 'class'):
        H, U, S = contributions(*th[m])
        rr = ratios(*th[m], rec, om, do_worst=False)
        out[m] = {'H': H.tolist(), 'U': U, 'SEP': rr['SEP'][2], 'TAGCLOSE': rr['TAGCLOSE'][2], 'NOFB': rr['NOFB'][2],
                  'price_rate': rr['SEP'][0], 'tag_rate': rr['SEP'][1], 'panel_nats_tags': out['rows'] * rr['SEP'][1],
                  'panel_nats_tags_nofb': out['rows'] * rr['NOFB'][1]}
    return out


# ---------------------------------------------------------------------------------------------------------------------
# Parallel work; the globals are filled before the pool forks
# ---------------------------------------------------------------------------------------------------------------------

G = {}


def job_boot(a):
    """One resample of one specification: parameters and every ratio, white errors and (baseline) AR(2) errors."""
    key, idx = a
    s = G['specs'][key]
    try:
        _, th = thetas(s['eqs'], idx, s['p'], s['delay'])
    except np.linalg.LinAlgError:
        return None
    out = {}
    for m, (t, k) in th.items():
        H, U, S = contributions(t, k)
        rr = ratios(t, k, s['rec'], s['om'])
        out[m] = {'H': H, 'U': U, 'S': S, 'k': k, 'r': t['r'], 'w': t['w'], 'rates': {n: v for n, v in rr.items()}}
    if s.get('ar2') is not None:
        fits, lr, basin = [], [], []
        for c in range(3):
            M = s['ar2'][c]['Mt'][idx].sum(0)
            two = [ar2_fit(M, np.r_[m[0], m[2:]]) for m in s['ar2'][c]['minima']]
            j = int(np.argmin([f for _, f in two]))
            fits.append(two[j][0])
            at = ar2_profile(M, s['ar2'][c]['best'][0], PSTART + [np.asarray(s['ar2'][c]['best'][2:])])[0]
            lr.append(s['ar2'][c]['n'] * np.log(at / two[j][1]))
            basin.append(int(abs(two[j][0][0] - s['ar2'][c]['best'][0]) > 0.3))
        fits = np.array(fits)
        out['lr'], out['basin'] = lr, basin
        for m, (t, k) in th.items():
            t2 = dict(t, r=fits[:, 0], w=fits[:, 1])
            H, U, S = contributions(t2, k)
            rr = ratios(t2, k, s['rec'], s['om_ar2'], fits[:, 2:])
            out[m + '_ar2'] = {'H': H, 'U': U, 'S': S, 'k': k, 'r': t2['r'], 'w': t2['w'], 'rates': dict(rr)}
    return out


def job_null(a):
    kind, i = a
    mask = G['mask']
    if kind == 'N2':
        q = dict(G['q'])
        q['u'] = {k: np.roll(v, G['shifts'][i], axis=1) for k, v in q['u'].items()}
        return kind, i, null_row(q, mask), None
    rng = np.random.default_rng([SEED_NULL, 0 if kind == 'N0' else 1, i])
    q = restrict(ex.prepare(make_panel(rng, kind, G['par'], *G['size']), mask))
    return kind, i, null_row(q, mask), (kpss_reject(q) if i < 5 else None)


def boot_summary(point, draws):
    """point and draws: dict model -> {'H','U','S','k','rates'}; returns intervals for every quantity."""
    out = {}
    for m in point:
        p, d = point[m], [x[m] for x in draws]
        o = {'rates': {}}
        for j, c in enumerate(CL):
            v = np.array([x['H'][j] for x in d])
            o['H_' + c] = dict(summary(p['H'][j], v), share_below_zero=float(np.mean(v < 0)))
            o['impact_' + c] = summary(p['k'][j], [x['k'][j] for x in d])
            o['w_' + c] = summary(p['w'][j], [x['w'][j] for x in d])
            o['r_' + c] = summary(p['r'][j], [x['r'][j] for x in d])
        o['U'] = summary(p['U'], [x['U'] for x in d])
        for n in p['rates']:
            o['rates'][n] = {lab: summary(p['rates'][n][i], [x['rates'][n][i] for x in d])
                             for i, lab in enumerate(('price', 'tags', 'ratio'))}
        out[m] = o
    return out


def point_of(th, rec, om, phi=None):
    out, det = {}, {}
    for m, (t, k) in th.items():
        H, U, S = contributions(t, k)
        d = ratios(t, k, rec, om, phi, detail=True)
        det[m] = d
        out[m] = {'H': H, 'U': U, 'S': S, 'k': k, 'r': t['r'], 'w': t['w'],
                  'rates': {n: (v['price'], v['tags'], v['ratio']) for n, v in d.items()}}
    return out, det


# ---------------------------------------------------------------------------------------------------------------------
# Provenance and timeline
# ---------------------------------------------------------------------------------------------------------------------

def read(root, sub, name):
    return json.loads(gzip.open(os.path.join(root, sub, name + '.json.gz')).read())


def provenance(root, P, prep):
    out = {'files': {}, 'checks': {}}
    man = {}
    for line in open(os.path.join(root, 'manifest.jsonl')):
        e = json.loads(line)
        man.setdefault(e['path'], []).append(e)
    bad, total = [], 0
    for sub in ('FMTQIK', 'MI', 'T86', 'TWT49U'):
        names = sorted(f[:-8] for f in os.listdir(os.path.join(root, sub)) if f.endswith('.json.gz'))
        assert max(names) <= (LAST if len(names[0]) == 8 else LAST[:6]), 'a file after the development period'
        digests = {}
        for n in names:
            h = hashlib.sha256(gzip.open(os.path.join(root, sub, n + '.json.gz')).read()).hexdigest()
            digests.setdefault(h, []).append(n)
            e = man.get(f'{sub}/{n}')
            total += 1
            if not e or e[-1]['sha256'] != h:
                bad.append(f'{sub}/{n}')
        out['files'][sub] = {'count': len(names), 'first': names[0], 'last': names[-1],
                             'identical_content_groups': [v for v in digests.values() if len(v) > 1],
                             'sha256_of_sorted_name_hash_list': hashlib.sha256('\n'.join(
                                 f'{n[0]} {h}' for h, n in sorted(digests.items(), key=lambda z: z[1])).encode()).hexdigest()}
    out['checks']['responses_hashed'] = total
    out['checks']['hash_mismatch_with_manifest'] = bad
    out['checks']['manifest_entries'] = sum(map(len, man.values()))
    out['checks']['manifest_request_times'] = [min(e['utc'] for v in man.values() for e in v),
                                               max(e['utc'] for v in man.values() for e in v)]
    days, idx_fmt = [], {}
    for y in range(2013, 2017):
        for m in range(1, 13):
            for row in read(root, 'FMTQIK', f'{y}{m:02d}').get('data', []):
                dg = re.sub(r'[^0-9]', '', row[0])
                d = str(int(dg[:-4]) + 1911) + dg[-4:]
                days.append(d)
                idx_fmt[d] = ex._num(row[4])
    dup_days = [d for d, n in Counter(days).items() if n > 1]
    days = sorted(set(days))
    assert days[-1] <= LAST and max(P.dates) <= LAST
    c = Counter()
    worst_idx, all_eras = 0.0, {}
    for d in days:
        t, mi = read(root, 'T86', d), read(root, 'MI', d)
        c['date_stamp_mismatch'] += (t.get('date') != d) + (mi.get('date') != d)
        f = t['fields']
        era = all_eras.setdefault(tuple(f), [d, d, 0])
        era[1], era[2] = d, era[2] + 1
        codes = [r[0].strip() for r in t['data'] if len(r[0].strip()) == 4 and r[0].strip().isdigit()]
        c['t86_duplicate_codes'] += len(codes) - len(set(codes))
        c['t86_rows'] += len(codes)
        g = lambda r, name: ex._num(r[f.index(name)])
        for r in t['data']:
            if not (len(r[0].strip()) == 4 and r[0].strip().isdigit()):
                continue
            fo = g(r, '外資買賣超股數') if '外資買賣超股數' in f else np.nan
            if np.isfinite(fo):
                c['net_checks'] += 2
                c['net_fail'] += abs(g(r, '外資買進股數') - g(r, '外資賣出股數') - fo) > 0.5
                tr = g(r, '投信買賣超股數')
                c['net_fail'] += abs(g(r, '投信買進股數') - g(r, '投信賣出股數') - tr) > 0.5
                c['sum_checks'] += 1
                c['sum_fail'] += abs(fo + tr + g(r, '自營商買賣超股數') - g(r, '三大法人買賣超股數')) > 0.5
            if '自營商買賣超股數(避險)' in f:
                c['dealer_split_checks'] += 1
                c['dealer_split_fail'] += abs(g(r, '自營商買賣超股數(自行買賣)') + g(r, '自營商買賣超股數(避險)')
                                              - g(r, '自營商買賣超股數')) > 0.5
        q, idx = ex.parse_mi_index(mi)
        worst_idx = max(worst_idx, abs(idx - idx_fmt[d]))
    out['checks'].update({k: int(v) for k, v in c.items()})
    out['checks']['largest_TAIEX_difference_MI_vs_FMTQIK'] = float(worst_idx)
    out['checks']['trading_days_FMTQIK'] = len(days)
    out['checks']['duplicate_days_FMTQIK'] = dup_days
    for sub in ('T86', 'MI'):
        have = {f[:-8] for f in os.listdir(os.path.join(root, sub)) if f.endswith('.json.gz')}
        out['checks'][f'{sub}_missing_days'] = sorted(set(days) - have)
        out['checks'][f'{sub}_extra_days'] = sorted(have - set(days))
    out['checks']['T86_schema_eras'] = [{'first': v[0], 'last': v[1], 'days': v[2], 'columns': len(k)}
                                        for k, v in all_eras.items()]
    g = np.isfinite(P.value) & (P.vol > 0) & np.isfinite(P.close)
    v = P.value[g] / P.vol[g] / P.close[g]
    out['checks']['traded_value_over_volume_over_close_quantiles_0.1_50_99.9'] = np.percentile(v, [0.1, 50, 99.9]).tolist()
    out['panel'] = {'codes_all': len(P.codes), 'stocks': len(prep['U']), 'days': len(P.dates), 'first': P.dates[0],
                    'last': P.dates[-1], 'event_counts': P.event_counts,
                    'universe_sha256': hashlib.sha256('\n'.join(prep['universe_codes']).encode()).hexdigest(),
                    'limit_days_in_universe': int(np.nansum(prep['limit'][prep['U']])),
                    'usable_days_per_stock_min_median_max': [int(v) for v in np.percentile(
                        prep['usable'][prep['U']].sum(1), [0, 50, 100])],
                    'dealer_own_available_from': next(d for t, d in enumerate(P.dates)
                                                      if np.isfinite(prep['u']['DealerOwn'][prep['U'], t]).any())}
    return out


def rebuild_x(P, prep, upto=None, beta=None):
    """Independent rebuild of x with pandas from closes, events, index and beta; optionally with days after `upto` removed."""
    import pandas as pd
    U = prep['U']
    T = len(P.dates) if upto is None else upto
    close = pd.DataFrame(P.close[U][:, :T].T)
    traded = pd.DataFrame(((P.vol[U] > 0) & np.isfinite(P.close[U]))[:, :T].T)
    lp = np.log(close.where(traded))
    mk = pd.Series(np.log(P.index[:T]))
    b = (prep['beta'][U] if beta is None else beta)
    last = lp.ffill().shift(1)
    inc = lp - last
    n_ev = pd.DataFrame(P.event[U][:, :T].T.astype(float)).cumsum()
    ev = (n_ev - n_ev.where(traded).ffill().shift(1)) > 0.5
    mk_at = pd.DataFrame(np.repeat(mk.values[:, None], len(U), 1)).where(traded)
    mk_inc = mk_at - mk_at.ffill().shift(1)
    inc = inc.where(~ev, mk_inc * b).where(traded).fillna(0.0)
    basis = inc.cumsum() - np.outer(mk - mk.iloc[0], b)
    return (basis - basis.shift(1).rolling(60).mean()).T.values


def timeline():
    repo = HERE.parents[1]
    paths = {'P1T specification, first draft': 'P1T_taiwan_spec.md',
             'P1M protocol': 'P1M_measurement_protocol.md', 'P1M result': 'results/p1m_results.json',
             'P1M-A1 protocol': 'P1M_A1_protocol.md', 'P1M-A1 part B result': 'results/p1m_a1_partB_results.json',
             'development checks, code': 'p1_dev_checks.py', 'development checks, result': 'results/p1_dev_checks_results.json',
             'stationarity checks, code': 'p1_stationarity_checks.py',
             'stationarity checks, result': 'results/p1_stationarity_results.json',
             'ratio interval, B = 199': 'results/p1_ratio_interval_1205.json',
             'ratio interval, B = 999': 'results/p1_ratio_interval_999_1205.json',
             'rule residual autocorrelation': 'results/p1_rule_residual_autocorr_1206.json'}
    reg = subprocess.run(['git', '-C', str(repo), 'show', '-s', '--format=%h %cI', 'a52ceeaf'], capture_output=True,
                         text=True).stdout.strip()
    out = [{'item': 'P1T registration commit (printed in the supplement)', 'file': 'P1T_taiwan_spec.md', 'first_commit': reg}]
    for lab, f in paths.items():
        g = subprocess.run(['git', '-C', str(repo), 'log', '--diff-filter=A', '--follow', '--format=%h %cI', '--',
                            f'ceiling_suite/p1_empirics/{f}'], capture_output=True, text=True).stdout.split('\n')
        g = [x for x in g if x]
        e = {'item': lab, 'file': f, 'first_commit': g[-1] if g else None}
        if f.endswith('.json'):
            e['computed_utc'] = json.loads((HERE / f).read_text()).get('computed_utc')
        out.append(e)
    return out


# ---------------------------------------------------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------------------------------------------------

def fit_null_parameters(P, prep, q, mask, om, th):
    """What N0 and N1 need, estimated on the development panel."""
    U = prep['U']
    u = pm.class_flows(q)
    base = q['usable']
    ar5, res = [], []
    for c in CL:
        m = pm.fe_moments(u[c], [pm.lag(u[c], j) for j in range(1, 6)], base)
        b = pm.ols_from(m)[0]
        ar5.append(b.tolist())
        res.append((m['yd'] - m['Xd'] @ b, m['ok']))
    ok = res[0][1] & res[1][1] & res[2][1]
    om5 = np.cov(np.vstack([r[ok] for r, _ in res]))
    basis = q['level'] - q['beta'][:, None] * (np.log(P.index) - np.log(P.index[0]))[None, :]
    ret = basis - pm.lag(basis, 1)
    m = pm.fe_moments(ret, [u[c] for c in CL] + [pm.lag(u[c], 1) for c in CL], base)
    b, s2, r2 = pm.ols_from(m)
    sd_all = float(np.sqrt(np.sum(m['yy']) / np.sum(m['n'])))
    return {'ar5': ar5, 'om5': om5.tolist(), 'om': om.tolist(), 'r': th['r'].tolist(),
            'impact_same_day': b[:3].tolist(), 'impact_next_day': b[3:].tolist(), 'R2_impact_regression': r2,
            'sd_own': sd_all, 'sd_own_net': float(np.sqrt(s2)),
            'sd_market': float(np.std(np.diff(np.log(P.index)))), 'betas': q['beta'].tolist()}


def panel_stats(rows):
    def s(v):
        v = np.array(v, float)
        return {'mean': float(v.mean()), 'sd': float(v.std(ddof=1)), 'q05_q50_q95': np.percentile(v, [5, 50, 95]).tolist()}
    o = {k: s([r[k] for r in rows]) for k in ('kappa', 'sum_a', 'R2_price')}
    for j, c in enumerate(CL):
        o['w_' + c] = s([r['w'][j] for r in rows])
        o['r_' + c] = s([r['r'][j] for r in rows])
        o['kappa_class_' + c] = s([r['kappa_class'][j] for r in rows])
    for m in ('common', 'class'):
        o[m] = {k: s([r[m][k] for r in rows]) for k in rows[0][m] if k != 'H'}
        for j, c in enumerate(CL):
            o[m]['H_' + c] = s([r[m]['H'][j] for r in rows])
    o['panels'] = len(rows)
    return o


def smoke_market():
    """A simulated market WITH feedback, only to exercise the code."""
    rng = np.random.default_rng(1)
    par = {'om': np.diag([0.06, 0.008, 0.013]), 'r': [0.35, 0.41, 0.33], 'sd_own': 0.02, 'sd_market': 0.008,
           'betas': [0.8, 1.0, 1.2]}
    P = make_panel(rng, 'N0', par, 60, 982)
    F = P.flows
    noise = {k: F[k].copy() for k in ('foreign_ex', 'trust', 'dealer_total')}
    lm = np.log(P.index)
    lp = np.log(P.close)
    x = np.zeros_like(lp)
    for t in range(61, 982):
        x[:, t - 1] = lp[:, t - 1] - lm[t - 1] - (lp[:, t - 61:t - 1] - lm[t - 61:t - 1]).mean(1)
        for k, r, w in (('foreign_ex', .35, .24), ('trust', .41, .066), ('dealer_total', .33, -.022)):
            F[k][:, t] = r * F[k][:, t - 1] + (noise[k][:, t] - r * noise[k][:, t - 1]) + w * 1e6 * x[:, t - 1]
        lp[:, t:] += (0.0038 * (F['foreign_ex'] + F['trust'] + F['dealer_total'])[:, t - 1] / 1e6)[:, None]
    P.close[:] = np.exp(lp)
    F['dealer_own'][:] = F['dealer_total']
    mask = np.ones(982, bool)
    return ex.prepare(P, mask), mask, P


def main():
    smoke = '--smoke' in sys.argv
    t0 = time.time()
    say = lambda *a: print(f'[{time.time() - t0:6.0f} s]', *a, flush=True)
    if smoke:
        prep, mask, P = smoke_market()
        n_b, n_null, seed = 4, 2, 1
        out = {}
    else:
        if OUT.exists():
            raise SystemExit(f'{OUT} exists; the analysis is run once')
        root = os.environ.get('P1T_RAW_DIR')
        if not root:
            raise SystemExit('set P1T_RAW_DIR to the cached development responses')
        prep, mask, P = load_prep(root)
        assert max(P.dates) == LAST and min(P.dates) == '20130102' and len(P.dates) == 982 and len(prep['U']) == 300
        n_b, n_null, seed = B, N_NULL, SEED
        out = {'spec': __doc__.split('\n\n')[0], 'design': __doc__, 'status': 'post hoc, exploratory, not registered',
               'computed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
               'period': [P.dates[0], P.dates[-1]], 'B': B, 'seed': SEED, 'mean_block': MEAN_BLOCK,
               'source_sha256': {f: hashlib.sha256((HERE / f).read_bytes()).hexdigest()
                                 for f in ('p1t_executor.py', 'p1m_core.py', 'p1_dev_checks.py', Path(__file__).name)}}
        out['provenance'] = provenance(root, P, prep)
        out['timeline'] = timeline()
        say('provenance', json.dumps(out['provenance']['checks'], ensure_ascii=False)[:1500])
    # x rebuilt independently; no future prices
    x0 = prep['x'][prep['U']]
    fin = np.isfinite(x0)
    cut = 600
    out['x_rebuild'] = {'largest_difference_from_registered_code': float(np.nanmax(np.abs(rebuild_x(P, prep) - x0)[fin])),
                        'largest_difference_when_days_after_600_are_removed': float(np.nanmax(np.abs(
                            rebuild_x(P, prep, cut) - x0[:, :cut])[fin[:, :cut]]))}
    say(out['x_rebuild'])
    q = restrict(prep)
    T = len(P.dates)

    # 3. ratio runs ----------------------------------------------------------------------------------------------------
    G.update(specs={}, q=q, mask=mask)
    points, details = {}, {}
    names = dc.SPECS
    for s in names:
        eqs, th, rec, om, omc, corr, ok = setup(dc.spec_prep(q, s), mask)
        G['specs'][s] = {'eqs': eqs, 'rec': rec, 'om': om, 'p': pm.P_LAGS, 'delay': pm.DELAY}
        points[s], details[s] = point_of(th, rec, om)
        pc, dcnd = point_of(th, rec, omc)
        details[s]['om'] = om.tolist()
        details[s]['same_day_residual_correlation_flow_price'] = corr
        details[s]['omcond'] = {m: {n: v['ratio'] for n, v in dcnd[m].items()} for m in dcnd}
        details[s]['rows'] = {'price_equation': int(eqs['price']['n'].sum()), 'rules': int(eqs['Foreign']['n'].sum()),
                              'tagged': rec.n}
        if s == 'baseline':
            base = (eqs, th, rec, om, ok)
            t = dict(th['common'][0], kappa=float(th['common'][1][0]))
            S, okk = pm.tag_filters(q, mask, t)
            ap, at = pm.q1_price(t)['rate'], pm.q1_tags(t, S, okk, om)['rate']
            r = points[s]['common']['rates']['SEP']
            out['agreement_with_p1m_core'] = {'price': [r[0], ap], 'tags': [r[1], at], 'ratio': [r[2], at / ap]}
            say('agreement', out['agreement_with_p1m_core'])
    # 4-5. AR(2) -------------------------------------------------------------------------------------------------------
    eqs, th, rec, om, ok = base
    ar2, prof, whitened, okw = [], {}, [], ok.copy()
    rng = np.random.default_rng(SEED_START if not smoke else 1)
    for c in CL:
        Mt, ZZ, okc = ar2_moments(q, mask, c)
        M, n = Mt.sum(0), int(okc.sum())
        found = []
        for _ in range(200 if not smoke else 20):
            f2 = rng.uniform(-0.9, 0.9)
            f1 = rng.uniform(-(1 - f2), 1 - f2)
            v, f = ar2_fit(M, np.array([rng.uniform(-0.95, 0.98), f1, f2]))
            hit = next((m for m in found if np.allclose(m['theta'], v, atol=2e-3)), None)
            if hit:
                hit['starts'] += 1
            else:
                found.append({'theta': v.tolist(), 'ssr_share': f, 'starts': 1})
        found.sort(key=lambda m: m['ssr_share'])
        adm = [m for m in found if abs(m['theta'][0]) < 1][:2]
        grid = np.round(np.arange(-0.95, 0.981, 0.01), 2)
        pv = np.array([ar2_profile(M, r, PSTART)[0] for r in grid])
        best = min(adm[0]['ssr_share'], pv.min())
        prof[c] = {'rows': n, 'minima': found, 'grid': grid.tolist(), 'LR': (n * np.log(pv / best)).tolist()}
        ar2.append({'Mt': Mt, 'n': n, 'best': adm[0]['theta'], 'minima': [m['theta'] for m in adm]})
        whitened.append((ZZ, okc))
        okw &= okc

    def cov_ar2(fits):
        v = []
        for (ZZ, _), (r, w, f1, f2) in zip(whitened, fits):
            co = np.array([1.0, -(r + f1), r * f1 - f2, r * f2, -w, w * f1, w * f2])
            v.append((ZZ @ co)[okw])
        return np.cov(np.vstack(v))
    best_fit = np.array([a['best'] for a in ar2])
    G['specs']['baseline'].update(ar2=ar2, om_ar2=cov_ar2(best_fit))
    combos = []
    for mix in np.ndindex(*[len(a['minima']) for a in ar2]):
        f = np.array([a['minima'][i] for a, i in zip(ar2, mix)])
        th2 = {m: (dict(t, r=f[:, 0], w=f[:, 1]), k) for m, (t, k) in th.items()}
        p2, d2 = point_of(th2, rec, cov_ar2(f), f[:, 2:])
        combos.append({'minimum_used': dict(zip(CL, map(int, mix))), 'parameters': f.tolist(),
                       **{m: {'U': p2[m]['U'], 'H': p2[m]['H'].tolist(), 'S': p2[m]['S'],
                              'rates': {n: {'price': v['price'], 'tags': v['tags'], 'ratio': v['ratio']}
                                        for n, v in d2[m].items()}} for m in p2}})
        if not any(mix):
            for m in p2:
                points['baseline'][m + '_ar2'], details['baseline'][m + '_ar2'] = p2[m], d2[m]
    say('points done')
    # 8. stable cohorts ------------------------------------------------------------------------------------------------
    own = np.isfinite(q['u']['DealerOwn']).any(0)
    half = np.array([d < '20150101' for d in P.dates]) if not smoke else np.arange(T) < T // 2
    m1 = mask & half
    ri = pm.lag(np.log(P.index)[None, :], 1)[0]
    ri = np.log(P.index) - ri
    bh = []
    for i in prep['U']:
        tr = np.isfinite(P.close[i]) & (P.vol[i] > 0)
        rr = np.full(T, np.nan)
        rr[1:] = np.diff(np.log(P.close[i]))
        ev = P.event[i].copy()
        ev[1:] |= P.event[i][:-1]
        g = m1 & tr & ~ev & ~prep['limit'][i].astype(bool) & np.isfinite(rr) & np.isfinite(ri)
        bh.append(np.polyfit(ri[g], rr[g], 1)[0])
    xh = rebuild_x(P, prep, beta=np.array(bh))
    cohorts = {'dealers_own_account': (q, mask, {'dealer': 'DealerOwn'}),
               'dealer_total_on_the_own_account_days': (dict(q, usable=q['usable'] & np.isfinite(q['u']['DealerOwn'])
                                                             & np.isfinite(pm.lag(q['u']['DealerOwn'], 1))), mask, {}),
               'same_day_d0': (q, mask, {'delay': 0}), 'one_price_lag': (q, mask, {'p': 1}),
               'half_2013_2014': (q, m1, {}), 'half_2015_2016': (q, mask & ~half, {}),
               'half_2015_2016_beta_from_2013_2014': (dict(q, x=xh), mask & ~half, {})}
    for s, (qq, mm, kw) in cohorts.items():
        eq2, t2, rec2, om2, _, _, _ = setup(qq, mm, **kw)
        points[s], details[s] = point_of(t2, rec2, om2)
        details[s]['rows'] = {'price_equation': int(eq2['price']['n'].sum()), 'tagged': rec2.n}
        if s in ('dealers_own_account', 'dealer_total_on_the_own_account_days'):
            G['specs'][s] = {'eqs': eq2, 'rec': rec2, 'om': om2, 'p': kw.get('p', 5), 'delay': kw.get('delay', 1)}
    out['dealer_own_days'] = int(own.sum())
    say('cohorts done')
    # bootstraps -------------------------------------------------------------------------------------------------------
    jobs = []
    for s in G['specs']:
        rng = np.random.default_rng(seed)
        jobs += [((s, 20), (s, pm.stationary_indices(T, MEAN_BLOCK, rng))) for _ in range(n_b)]
    rng = np.random.default_rng(seed)
    jobs += [(('baseline', 60), ('baseline', pm.stationary_indices(T, 60, rng))) for _ in range(n_b)]
    # the moment sums are all the resamples need
    for s in G['specs'].values():
        s['eqs'] = {k: {f: v[f] for f in ('M', 'm', 'yy', 'n', 'n_stocks')} for k, v in s['eqs'].items()}
    par = fit_null_parameters(P, prep, q, mask, om, th['common'][0])
    G.update(par=par, size=(300, 982) if not smoke else (60, 982),
             shifts=[int(round(v)) for v in np.linspace(60, T - 60, n_null)])
    ctx = get_context('fork')
    with ctx.Pool(WORKERS) as pool:
        draws = pool.map(job_boot, [j[1] for j in jobs], chunksize=4)
        say('bootstrap done')
        nulls = pool.map(job_null, [(k, i) for k in ('N0', 'N1', 'N2') for i in range(n_null)], chunksize=1)
    say('nulls done')
    boots = {}
    for (key, _), d in zip(jobs, draws):
        if d is not None:
            boots.setdefault(key, []).append(d)
    out['ratio_runs'] = {}
    for s in points:
        out['ratio_runs'][s] = {'point': details[s], 'estimates': {
            m: {'r': v['r'].tolist(), 'w': v['w'].tolist(), 'impacts': np.asarray(v['k']).tolist(),
                'H': v['H'].tolist(), 'U': v['U'], 'S': v['S']} for m, v in points[s].items()}}
        for mb in (20, 60):
            if (s, mb) in boots:
                d = boots[(s, mb)]
                out['ratio_runs'][s][f'bootstrap_block{mb}'] = dict(boot_summary(points[s], d), resamples_used=len(d))
    out['ar2_combinations'] = combos
    d = boots[('baseline', 20)]
    for j, c in enumerate(CL):
        LR, grid = np.array(prof[c]['LR']), np.array(prof[c]['grid'])
        cut95 = float(np.percentile([x['lr'][j] for x in d], 95))
        for lab, cu in (('cutoff_3.84', 3.84), ('cutoff_bootstrap', cut95)):
            inset = grid[LR <= cu]
            seg = np.split(inset, np.where(np.diff(inset) > 0.011)[0] + 1) if len(inset) else []
            prof[c][lab] = {'cutoff': cu, 'segments': [[float(v[0]), float(v[-1])] for v in seg],
                            'share_of_grid': float(len(inset) / len(grid))}
        prof[c]['share_of_resamples_with_global_minimum_in_the_other_basin'] = float(np.mean([x['basin'][j] for x in d]))
        prof[c]['LR_of_second_minimum'] = float(prof[c]['rows'] * np.log(
            ar2_fit(ar2[j]['Mt'].sum(0), np.r_[ar2[j]['minima'][-1][0], ar2[j]['minima'][-1][2:]])[1]
            / prof[c]['minima'][0]['ssr_share']))
    out['ar2_profile'] = prof
    out['null_parameters'] = {k: v for k, v in par.items() if k != 'betas'}
    out['null_panels'] = {k: panel_stats([r for kk, _, r, _ in nulls if kk == k]) for k in ('N0', 'N1', 'N2')}
    out['null_panels']['development_panel'] = {k: v for k, v in null_row(q, mask).items()}
    out['kpss_rejection_share_of_x'] = {'development_panel': kpss_reject(q), **{
        k: [v for kk, _, _, v in nulls if kk == k and v] for k in ('N0', 'N1')}}
    out['null_rows'] = [{'kind': k, 'i': i, **r} for k, i, r, _ in nulls]
    out['seconds'] = time.time() - t0

    def clean(o):
        if isinstance(o, dict):
            return {str(k): clean(v) for k, v in o.items()}
        if isinstance(o, (list, tuple, np.ndarray)):
            return [clean(v) for v in o]
        if isinstance(o, np.generic):
            o = o.item()
        return None if isinstance(o, float) and not np.isfinite(o) else o
    out = clean(out)
    if smoke:
        print(json.dumps({k: v for k, v in out.items() if k not in ('null_rows', 'ar2_profile')}, indent=0)[:6000])
    else:
        OUT.write_text(json.dumps(out, indent=1, ensure_ascii=False) + '\n')
        say('wrote', OUT)


if __name__ == '__main__':
    main()
