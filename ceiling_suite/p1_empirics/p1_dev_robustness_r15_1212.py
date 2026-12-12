"""Follow-up to p1_dev_robustness_1212.py: 999 resamples, and a check of the AR(2) form of the rule errors (post hoc,
exploratory, not registered).

Written 12 December 2026, after every result it refers to was known. It answers round-15 findings on the Taiwan
calibration: intervals from 199 resamples (R2-8), the whole-panel information under AR(2) rule errors (R2-1), the
missing diagnostics of the AR(2) form (R2-3), and values that were saved but not printed (R2-4, R2-10, R2-11, R2-13).

Data: the TWSE responses of 2013-01-02 to 2016-12-30 only, read through P1T_RAW_DIR with the loader of
p1_dev_robustness_1212.py (load_prep). The script asserts that no file name in the directory and no panel date is later
than 2016-12-30. The validation and holdout periods and their outputs are not opened. p1_dev_robustness_1212.py,
p1m_core.py and p1t_executor.py are used unchanged.

DESIGN. Fixed before the full run; the code was debugged on a simulated market (--smoke, another seed, no file). Every
quantity listed is reported.

1. INTERVALS (R2-8, R2-1). Baseline specification, exactly item 3 and item 4 of p1_dev_robustness_1212.py (its function
   job_boot): stationary date-block resamples with mean block 20, the same dates for every equation, parameters
   re-estimated and every alternative re-optimized in each resample, each AR(2) rule at its own global minimum, the
   tagged record's moments and the residual covariance held at the full sample. Only B (999 for 199) and the seed
   (20261215 for 20261212) differ. All alternatives, common and class-specific impact, white and AR(2) errors. Whole-panel
   information = rows of the price equation x rate per stock-day. Pinsker bound = min(1, sqrt(nats / 2)). To show what
   999 resamples leave undetermined, each interval end carries a 95% Monte Carlo band from the order statistics of the
   draws (binomial ranks).

2. THE AR(2) FORM (R2-3). Per class, within-stock demeaned, on the rows where all lags exist:
     U  u_t on u_{t-1}, u_{t-2}, u_{t-3}, x_{t-1}, x_{t-2}, x_{t-3}  (six free coefficients);
     R  the rule u_t = r u_{t-1} + w x_{t-1} + eta_t with AR(2) eta (four parameters), which is U under two restrictions.
   Statistic LR = n log(SSR_R / SSR_U), SSR_R at the global minimum.
   Null imposed by recentring the dependent variable: y0 = y - X (b_U - b_R), so that least squares of y0 on X in the
   full sample returns exactly b_R and leaves the residuals of U. Whole dates of (y0, X) are resampled (mean block 20,
   B = 999, the index draws of item 1) and LR is recomputed with both models refitted; R is started at both minima of the
   sample, at its full-sample fit and at four fixed points. p = (1 + #{LR* >= LR}) / (B + 1). Regressors are resampled as observed: the
   bootstrap does not regenerate the flows recursively. The same with mean block 60 (seed 20261216).
   Residual autocorrelations at lags 1 to 5 of the rule without error dynamics, of R and of U, pooled over stocks, with
   95% intervals over the same resamples (residuals held at the full-sample fit).
   Breusch-Godfrey type test: the residual on its own lags 1..q and on the derivatives of the fitted model with respect to
   its parameters (Gauss-Newton form; for U its six regressors), with stock fixed effects; q = 5, and q = 2 as in the check
   of 6 December. Wald statistic of the q coefficients with their date-block bootstrap covariance; the null is imposed
   by recentring the bootstrap coefficients at the full-sample estimate. p as above. Blocks 20 and 60.

3. THE RATIO WITH THE UNRESTRICTED RULE (R2-3). Under U the response of class c to x is the transfer function
   C_c(L) / B_c(L), with B_c = 1 - b1 L - b2 L^2 - b3 L^3 and C_c = c1 + c2 L + c3 L^2, and the non-feedback flow is
   e / B_c(L). There is then no single memory r_c. What stays defined is the divergence from this economy to the same
   alternatives as before (one GEOMETRIC memory R for all classes, free weights; or no feedback), with impacts, a_j and the
   law of non-feedback flow unchanged: SEP, TAGCLOSE, PRICECLOSE, NOFB and WORST as defined in p1_dev_robustness_1212.py.
   MEANW and MEANH need the r_c and are not defined. Two facts fixed in advance for the reading: (i) this SEP also counts
   the departure of each class's kernel from a geometric one, so it is not only about differences between the classes;
   (ii) if the alternative may have any common kernel, the price rate is zero (prices depend on the aggregate kernel
   only), so the ratio has no finite value and only the geometric alternatives give a number. Reported with the intervals
   of item 1, and with the smallest root modulus of the loop.
   Added after the first full run: OWN, the tag rate to the closest economy in which every class has its OWN geometric
   memory R_c and weight W_c (point value; Nelder-Mead from 12 starts). It splits the tag rate of SEP: the part that
   remains under OWN is departure from a geometric kernel and not a difference between class memories. (Under the rules
   of Table 5, white or AR(2) errors, OWN is zero by construction.)

4. SAVED VALUES (R2-4, R2-11, R2-13, R2-10), read from existing development outputs and copied here with their paths; no
   new computation. R2-10 also gets the interval of sum_j a_j from the resamples of item 1.

Runs: two full runs with the same seeds. The second added OWN to item 3 and nothing else; every number of the first
run was reproduced (compared field by field).

Usage:
  P1T_RAW_DIR=/path/to/P1T_raw_dev_2013_2016 python p1_dev_robustness_r15_1212.py        # writes results once
  python p1_dev_robustness_r15_1212.py --smoke                                           # simulated market, no file
"""
import datetime
import hashlib
import json
import os
import sys
import time
from multiprocessing import get_context
from pathlib import Path

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ.setdefault(_v, '1')
import numpy as np  # noqa: E402
from numpy.polynomial import polynomial as Pl  # noqa: E402
from scipy.stats import binom  # noqa: E402

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import p1_dev_robustness_1212 as rb  # noqa: E402
import p1m_core as pm  # noqa: E402

OUT = HERE / 'results' / 'p1_dev_robustness_r15_1212.json'
OLD = HERE / 'results' / 'p1_dev_robustness_1212.json'
DEV = HERE / 'results' / 'p1_dev_checks_results.json'
P1M = HERE / 'results' / 'p1m_results.json'
LAST = '20161230'
CL = pm.CLASSES
B, SEED, SEED60, MEAN_BLOCK = 999, 20261215, 20261216, 20
WORKERS = 4
G = {}


# ---------------------------------------------------------------------------------------------------------------------
# Unrestricted rules: flow on three lags of flow and three lags of x
# ---------------------------------------------------------------------------------------------------------------------

def fit_u(M):
    """b (six coefficients) and SSR of the unrestricted regression from the moment matrix of (y, X)."""
    b = np.linalg.solve(M[1:, 1:], M[1:, 0])
    return b, float(M[0, 0] - M[1:, 0] @ b)


def coef_r(v):
    """The six coefficients that the AR(2)-error rule v = (r, w, phi1, phi2) implies."""
    r, w, f1, f2 = v
    return np.array([r + f1, -(r * f1 - f2), -r * f2, w, -w * f1, -w * f2])


def fit_r(M, starts):
    best = (np.inf, None)
    for s in starts:
        v, f = rb.ar2_fit(M, np.asarray(s, float))
        if f < best[0]:
            best = (f, v)
    return best[1], best[0] * M[0, 0]


class PriceU(rb.Price):
    """rb.Price with the kernel C_c(z) / B_c(z) in place of w_c / (1 - r_c z)."""

    def __init__(self, a, k, bu, delay):
        super().__init__(a, k, np.zeros(3), np.zeros(3), delay)
        z = rb.Z
        self.kern = sum(kc * (b[3] + b[4] * z + b[5] * z ** 2) / (1 - b[0] * z - b[1] * z ** 2 - b[2] * z ** 3)
                        for kc, b in zip(self.k, bu))
        self.A = 1 - sum(aj * z ** (j + 1) for j, aj in enumerate(self.a)) - self.zd * self.kern
        self.q = -self.zd / self.A


class TagsU(rb.Tags):
    def __init__(self, rec, bu, om):
        super().__init__(rec, np.zeros(3), np.ones(3), om)
        bu = np.asarray(bu)
        self.a = bu[:, 3:6].copy()
        self.b = np.column_stack([np.ones(3), -bu[:, :3]])


def ratios_u(a, k, bu, rec, om, delay):
    k = np.asarray(k, float)
    P, T = PriceU(a, k, bu, delay), TagsU(rec, bu, om)
    jp, Rp, Kp = P.closest()
    jt, Rt, Wt = T.closest()
    out = {'SEP': (jp, jt), 'TAGCLOSE': (P.rate(Rt, float(k @ Wt)), jt)}
    Js, Ks, q, W, Mk = T.given_K(Rp, k)
    W = W + Mk * (Kp - Ks) / q
    out['PRICECLOSE'] = (P.rate(Rp, float(k @ W)), T.rate(Rp, W))
    out['NOFB'] = (P.rate(0.0, 0.0), T.rate(0.0, np.zeros(3)))
    f, Rw, hw = rb.worst(P, T, max(1 - float(np.sum(a)), 0.01))
    Js, Ks, q, W, Mk = T.given_K(Rw, k)
    W = W + Mk * (hw * (1 - Rw) - Ks) / q
    out['WORST'] = (P.rate(Rw, float(k @ W)), T.rate(Rw, W))
    where = {'SEP': {'R_price': Rp, 'R_tags': Rt, 'W_tags': Wt.tolist()}, 'WORST': {'R': Rw}}
    return {n: (p, t, t / p if p > 0 else np.nan) for n, (p, t) in out.items()}, where


def min_root(a, k, bu):
    """Smallest root modulus of (1 - sum a_j z^j) prod B_c - z^2 sum_c k_c C_c prod_{e != c} B_e (delay 1)."""
    Bs = [np.r_[1.0, -b[:3]] for b in bu]
    full = Pl.polymul(Pl.polymul(Bs[0], Bs[1]), Bs[2])
    left = Pl.polymul(np.r_[1.0, -np.asarray(a)], full)
    right = np.zeros(1)
    for c in range(3):
        e = [Bs[j] for j in range(3) if j != c]
        right = Pl.polyadd(right, k[c] * Pl.polymul(bu[c][3:6], Pl.polymul(*e)))
    poly = Pl.polysub(left, Pl.polymul([0, 0, 1.0], right))
    return float(np.min(np.abs(Pl.polyroots(poly))))


def own_memories(S, ok, bu, om, common):
    """min over (R_c, W_c), c = 1..3, of the tag rate from the unrestricted economy; `common` = (R, rate) of SEP."""
    from scipy.optimize import minimize
    oi = np.linalg.inv(om)
    lg = lambda a, m: rb.Record._lag(a, m)[ok]
    tgt = np.array([sum(b[3 + m] * lg(S, m) for m in range(3)) for b in bu])
    n = tgt.shape[1]
    c0 = float((oi * (tgt @ tgt.T)).sum() / n)

    def at(R):
        Q = []
        for b, Rc in zip(bu, R):
            g = pm.ar_filter(S, Rc)
            Q.append(lg(g, 0) - sum(b[m - 1] * lg(g, m) for m in (1, 2, 3)))
        Q = np.array(Q)
        M, v = oi * (Q @ Q.T) / n, (oi * (Q @ tgt.T)).sum(1) / n
        W = np.linalg.solve(M, v)
        return 0.5 * (c0 - float(W @ v)), W
    chk = at([common[0]] * 3)[0]
    assert abs(chk / common[1] - 1) < 1e-6, (chk, common)
    tr = lambda v: rb.RMAX * np.tanh(v)
    best = (np.inf, None)
    starts = [[common[0]] * 3] + [[a, b, c] for a in (-0.5, 0.7) for b in (-0.5, 0.6) for c in (-0.3, 0.7)] + [
        [0.0, 0.0, 0.0], [0.9, 0.9, 0.9], [-0.9, -0.9, -0.9]]
    for s in starts:
        z = minimize(lambda v: at(tr(v))[0], np.arctanh(np.array(s) / rb.RMAX), method='Nelder-Mead',
                     options={'xatol': 1e-3, 'fatol': 1e-9, 'maxiter': 150})
        if z.fun < best[0]:
            best = (float(z.fun), tr(z.x))
    return {'tag_rate': best[0], 'R': best[1].tolist(), 'W': at(best[1])[1].tolist(),
            'share_of_the_SEP_tag_rate': best[0] / common[1]}


# ---------------------------------------------------------------------------------------------------------------------
# Residual checks
# ---------------------------------------------------------------------------------------------------------------------

def autocorr_moments(e, lags=5):
    """Per-date sums, for each lag, of e_t e_{t-k}, e_t^2 and e_{t-k}^2 over the pairs that exist."""
    out = []
    for k in range(1, lags + 1):
        a, b = e, pm.lag(e, k)
        ok = np.isfinite(a) & np.isfinite(b)
        a, b = np.where(ok, a, 0.0), np.where(ok, b, 0.0)
        out.append(np.stack([(a * b).sum(0), (a * a).sum(0), (b * b).sum(0)], 1))
    return np.array(out)                                                  # lags x dates x 3


def autocorr(m, idx=None):
    s = m.sum(1) if idx is None else m[:, idx].sum(1)
    return s[:, 0] / np.sqrt(s[:, 1] * s[:, 2])


def bg_moments(e, cols, q, base):
    m = pm.fe_moments(e, [pm.lag(e, j) for j in range(1, q + 1)] + cols, base)
    return {k: m[k] for k in ('M', 'm', 'yy', 'n', 'n_stocks')}


# ---------------------------------------------------------------------------------------------------------------------
# Jobs
# ---------------------------------------------------------------------------------------------------------------------

def form_checks(idx):
    """LR under the imposed null, autocorrelations and BG coefficients in one resample."""
    out = []
    for c in G['form']:
        M0 = c['M0t'][idx].sum(0)
        n = float(c['nt'][idx].sum())
        su = fit_u(M0)[1]
        sr = fit_r(M0, c['starts'])[1]
        out.append({'lr': n * float(np.log(sr / su)),
                    'ac': {m: autocorr(v, idx) for m, v in c['ac'].items()},
                    'bg': {m: pm.ols_from(v, idx)[0][:int(m.split('_')[-1])] for m, v in c['bg'].items()}})
    return out


def job(a):
    kind, idx = a
    out = {'form': form_checks(idx)}
    if kind == 60:
        return out
    out['boot'] = rb.job_boot(('baseline', idx))
    _, th = rb.thetas(rb.G['specs']['baseline']['eqs'], idx)
    out['sum_a'] = {m: float(np.sum(t['a'])) for m, (t, _) in th.items()}
    bu = np.array([fit_u(c['Mt'][idx].sum(0))[0] for c in G['form']])
    out['unres'] = {}
    for m, (t, k) in th.items():
        H = np.asarray(k) * bu[:, 3:].sum(1) / (1 - bu[:, :3].sum(1))
        out['unres'][m] = {'rates': ratios_u(t['a'], k, bu, G['rec'], G['om_u'], t['delay'])[0], 'H': H,
                           'U': float(H.sum()), 'min_root': min_root(t['a'], k, bu)}
    return out


def interval(point, draws):
    """Percentile interval with a 95% Monte Carlo band for each end."""
    d = np.asarray(draws, float)
    bad = int((~np.isfinite(d)).sum())
    d = np.sort(d[np.isfinite(d)])
    n = len(d)
    if n == 0:
        return None

    def band(p):
        lo, hi = binom.ppf([0.025, 0.975], n, p)
        return [float(d[int(np.clip(lo - 1, 0, n - 1))]), float(d[int(np.clip(hi, 0, n - 1))])]
    return {'est': None if point is None or not np.isfinite(point) else float(point),
            'ci95': np.percentile(d, [2.5, 97.5]).tolist(), 'median': float(np.median(d)), 'draws': n,
            'draws_undefined': bad, 'mc_band_lower_end': band(0.025), 'mc_band_upper_end': band(0.975)}


def pinsker(nats):
    return float(min(1.0, np.sqrt(max(nats, 0) / 2)))


def rates_table(point, draws, rows):
    """point: name -> (price, tags, ratio); draws: list of the same."""
    o = {}
    for n, p in point.items():
        o[n] = {lab: interval(p[i], [d[n][i] for d in draws]) for i, lab in enumerate(('price', 'tags', 'ratio'))}
        for i, lab in enumerate(('price', 'tags')):
            v = interval(rows * p[i], [rows * d[n][i] for d in draws])
            if v:
                v['pinsker_bound_est'] = pinsker(v['est']) if v['est'] is not None else None
                v['pinsker_bound_ci95'] = [pinsker(x) for x in v['ci95']]
            o[n]['panel_nats_' + lab] = v
    return o


# ---------------------------------------------------------------------------------------------------------------------
# Saved values
# ---------------------------------------------------------------------------------------------------------------------

def saved_values():
    old, dev, m = (json.loads(p.read_text()) for p in (OLD, DEV, P1M))
    rr = old['ratio_runs']
    nofb = {i: {s: rr[s]['point'][i]['NOFB']['ratio'] for s in rr} for i in ('common', 'class')}
    table = ('baseline', 'limit_excluded', 'first_differenced', 'first_differenced_all_days')
    other = [s for s in rr if s not in table]
    worst = {i: rr['baseline']['point'][i]['WORST'] for i in ('common', 'class', 'common_ar2', 'class_ar2')}
    n1 = old['null_panels']['N1']
    ci = lambda r: r['bootstrap']['ci']['sum_a']
    return {
        'R2_13_no_feedback_ratio': {
            'by_run': nofb, 'source': 'p1_dev_robustness_1212.json: ratio_runs.<run>.point.<impact>.NOFB.ratio',
            'four_table_specifications': {i: [min(nofb[i][s] for s in table), max(nofb[i][s] for s in table)] for i in nofb},
            'other_least_squares_runs': {i: [min(nofb[i][s] for s in other), max(nofb[i][s] for s in other)] for i in nofb},
            'other_runs': other},
        'R2_13_local_search_minimum': {
            'values': {i: {'ratio': v['ratio'], 'R': v['R']} for i, v in worst.items()},
            'source': 'p1_dev_robustness_1212.json: ratio_runs.baseline.point.<impact>.WORST.ratio'},
        'R2_4_R2_11_null_panels_N1': {
            'values': {**{f'{i}.{k}': n1[i][k] for i in ('common', 'class') for k in ('SEP', 'TAGCLOSE', 'NOFB', 'U')},
                       'w_Foreign': n1['w_Foreign']}, 'panels': n1['panels'],
            'brackets_are': '5% and 95% quantiles over 20 simulated panels (with the median), not confidence intervals',
            'source': 'p1_dev_robustness_1212.json: null_panels.N1'},
        'R2_4_separate_ratio_of_the_other_null_designs': {
            k: {i: old['null_panels'][k][i]['SEP'] for i in ('common', 'class')} for k in ('N0', 'N2')},
        'R2_4_no_feedback_ratio_of_the_other_null_designs': {
            k: {i: old['null_panels'][k][i]['NOFB'] for i in ('common', 'class')} for k in ('N0', 'N2')},
        'R2_10_sum_a': {
            'printed_run': dict(ci(dev['specs']['baseline']), computed_utc=dev['computed_utc'],
                                seed=dev['specs']['baseline']['bootstrap']['seed'],
                                source='p1_dev_checks_results.json: specs.baseline.bootstrap.ci.sum_a'),
            'calibration_run': dict(ci(m['runs']['primary']), computed_utc=m['computed_utc'],
                                    seed=m['runs']['primary']['bootstrap']['seed'],
                                    source='p1m_results.json: runs.primary.bootstrap.ci.sum_a'),
            'random_walk_first_order_value': 118 / 121},
    }


# ---------------------------------------------------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------------------------------------------------

def check_files(root):
    n = 0
    for sub in ('FMTQIK', 'MI', 'T86', 'TWT49U'):
        for f in os.listdir(os.path.join(root, sub)):
            if f.endswith('.json.gz'):
                s = f[:-8]
                assert s.isdigit() and '2013' <= s[:4] <= '2016' and s <= (LAST if len(s) == 8 else LAST[:6]), f
                n += 1
    return n


def main():
    smoke = '--smoke' in sys.argv
    t0 = time.time()
    say = lambda *a: print(f'[{time.time() - t0:6.0f} s]', *a, flush=True)
    if smoke:
        prep, mask, P = rb.smoke_market()
        n_b, seed, seed60 = 12, 1, 2
        out = {}
    else:
        if OUT.exists():
            raise SystemExit(f'{OUT} exists; the analysis is run once')
        root = os.environ.get('P1T_RAW_DIR')
        if not root:
            raise SystemExit('set P1T_RAW_DIR to the cached development responses')
        n_files = check_files(root)
        prep, mask, P = rb.load_prep(root)
        assert max(P.dates) == LAST and min(P.dates) == '20130102' and len(P.dates) == 982 and len(prep['U']) == 300
        n_b, seed, seed60 = B, SEED, SEED60
        out = {'spec': __doc__.split('\n\n')[0], 'design': __doc__, 'status': 'post hoc, exploratory, not registered',
               'computed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'files_checked': n_files,
               'period': [P.dates[0], P.dates[-1]], 'B': B, 'seed': SEED, 'seed_block60': SEED60, 'mean_block': MEAN_BLOCK,
               'source_sha256': {f: hashlib.sha256((HERE / f).read_bytes()).hexdigest() for f in (
                   'p1t_executor.py', 'p1m_core.py', 'p1_dev_robustness_1212.py', Path(__file__).name)}}
    q = rb.restrict(prep)
    T = len(P.dates)
    del prep, P
    eqs, th, rec, om, _, _, ok = rb.setup(q, mask)
    rows = int(eqs['price']['n'].sum())

    # the AR(2) rules: minima by the 200 random starts of the earlier run (its seed), so the two runs share them
    rng = np.random.default_rng(rb.SEED_START if not smoke else 1)
    x, base = q['x'], q['usable'] & mask[None, :]
    ar2, form, okw, res_r, res_u, desc = [], [], ok.copy(), [], [], {}
    for j, c in enumerate(CL):
        Mt, ZZ, okc = rb.ar2_moments(q, mask, c)
        M, n = Mt.sum(0), int(okc.sum())
        found = []
        for _ in range(200 if not smoke else 20):
            f2 = rng.uniform(-0.9, 0.9)
            f1 = rng.uniform(-(1 - f2), 1 - f2)
            v, f = rb.ar2_fit(M, np.array([rng.uniform(-0.95, 0.98), f1, f2]))
            if not any(np.allclose(m['theta'], v, atol=2e-3) for m in found):
                found.append({'theta': v.tolist(), 'ssr_share': f})
        found.sort(key=lambda m: m['ssr_share'])
        adm = [m for m in found if abs(m['theta'][0]) < 1][:2]
        best = np.array(adm[0]['theta'])
        ar2.append({'Mt': Mt, 'n': n, 'best': best.tolist(), 'minima': [m['theta'] for m in adm]})
        bu, su = fit_u(M)
        br, sr = coef_r(best), adm[0]['ssr_share'] * M[0, 0]
        lr = n * float(np.log(sr / su))
        # null imposed: y0 = y - X (b_U - b_R)
        Tm = np.eye(7)
        Tm[1:, 0] = -(bu - br)
        M0t = np.einsum('ka,tkl,lb->tab', Tm, Mt, Tm)
        M0 = M0t.sum(0)
        b0, s0 = fit_u(M0)
        starts = [np.r_[m['theta'][0], m['theta'][2:]] for m in adm] + [[r0, p0, p1] for r0, p0, p1 in (
            (0.0, 0.0, 0.0), (0.6, 0.0, 0.0), (-0.2, 0.45, 0.15), (0.7, -0.45, -0.15))]
        r0fit, s0r = fit_r(M0, starts)
        assert np.allclose(b0, br, atol=1e-9) and abs(s0 / su - 1) < 1e-9 and n * np.log(s0r / s0) < 1e-3
        # residuals
        nan = lambda v: np.where(okc, v, np.nan)
        r, w, f1, f2 = best
        e_r = nan(ZZ @ np.r_[1.0, -br])
        e_u = nan(ZZ @ np.r_[1.0, -bu])
        eq = eqs[c]
        e_w = np.where(eq['ok'], eq['yd'] - eq['Xd'] @ pm.ols_from(eq)[0], np.nan)
        grad = [nan(ZZ @ np.array(g)) for g in ([0, -1, f1, f2, 0, 0, 0], [0, 0, 0, 0, -1, f1, f2],
                                                [0, -1, r, 0, 0, w, 0], [0, 0, -1, r, 0, 0, w])]
        assert np.nanmax(np.abs(np.nansum(np.stack(grad, -1) * e_r[..., None], (0, 1)))) < 1e-3 * M[0, 0]  # first-order condition
        regs = [nan(ZZ[..., 1 + i]) for i in range(6)]
        u = pm.class_flows(q)[c]
        rule = [pm.lag(u, 1), pm.lag(x, 1)]
        bg = {f'{lab}_{k}': bg_moments(e, cols, k, base) for k in (5, 2) for lab, e, cols in (
            ('ar2', e_r, grad), ('unrestricted', e_u, regs), ('rule', e_w, rule))}
        form.append({'Mt': Mt, 'M0t': M0t, 'nt': okc.sum(0), 'starts': starts,
                     'ac': {'ar2': autocorr_moments(e_r), 'unrestricted': autocorr_moments(e_u), 'rule': autocorr_moments(e_w)},
                     'bg': bg})
        okw &= okc
        res_r.append(e_r)
        res_u.append(e_u)
        b2 = np.linalg.solve(M[np.ix_([1, 4], [1, 4])], M[[1, 4], 0])
        poles = np.roots(np.r_[1.0, -bu[:3]])
        desc[c] = {'rows': n, 'minima': adm, 'ssr_share': {'rule_white_errors_same_rows': float(
            (M[0, 0] - M[[1, 4], 0] @ b2) / M[0, 0]), 'rule_ar2_errors': adm[0]['ssr_share'], 'unrestricted': su / M[0, 0]},
            'LR': lr, 'coefficients_unrestricted': bu.tolist(), 'coefficients_implied_by_ar2_rule': br.tolist(),
            'unrestricted_autoregressive_roots': {'modulus': np.abs(poles).tolist(), 'real': poles.real.tolist(),
                                                  'imag': poles.imag.tolist()},
            'long_run_response': {'unrestricted': float(bu[3:].sum() / (1 - bu[:3].sum())), 'ar2': float(w / (1 - r)),
                                  'white': float(pm.ols_from(eq)[0][1] / (1 - pm.ols_from(eq)[0][0]))}}
        say(c, json.dumps(desc[c]))
    fits = np.array([a['best'] for a in ar2])
    bu = np.array([desc[c]['coefficients_unrestricted'] for c in CL])
    om_ar2 = np.cov(np.vstack([e[okw] for e in res_r]))
    om_u = np.cov(np.vstack([e[okw] for e in res_u]))
    del res_r, res_u
    # points
    p_white, _ = rb.point_of(th, rec, om)
    th2 = {m: (dict(t, r=fits[:, 0], w=fits[:, 1]), k) for m, (t, k) in th.items()}
    p_ar2, _ = rb.point_of(th2, rec, om_ar2, fits[:, 2:])
    points = {**p_white, **{m + '_ar2': v for m, v in p_ar2.items()}}
    pu, where = {}, {}
    for m, (t, k) in th.items():
        pu[m], where[m] = ratios_u(t['a'], k, bu, rec, om_u, t['delay'])
        # code check: the AR(2)-error rule written in the unrestricted form gives the AR(2) numbers
        chk = ratios_u(t['a'], k, np.array([coef_r(f) for f in fits]), rec, om_ar2, t['delay'])[0]
        dif = {n: max(abs(chk[n][i] / points[m + '_ar2']['rates'][n][i] - 1) for i in (0, 1)) for n in chk}
        out.setdefault('check_unrestricted_code_at_ar2_parameters', {})[m] = dif
        say('check', m, dif)
    if not smoke:
        old = json.loads(OLD.read_text())['ratio_runs']['baseline']['point']
        out['check_points_against_p1_dev_robustness_1212'] = {m: {n: abs(points[m]['rates'][n][2] / old[m][n]['ratio'] - 1)
                                                                  for n in ('SEP', 'TAGCLOSE', 'PRICECLOSE', 'NOFB', 'WORST')}
                                                              for m in points}
        say('check old', out['check_points_against_p1_dev_robustness_1212'])
    S, oks = pm.tag_filters(q, mask, {'delay': pm.DELAY})
    own = own_memories(S, oks, bu, om_u, (where['common']['SEP']['R_tags'], pu['common']['SEP'][1]))
    del S, oks
    say('own memories', own)
    say('points', {m: v[1] for m, v in {a: (0, b) for a, b in pu.items()}.items()})

    # bootstrap
    rb.G['specs'] = {'baseline': {'eqs': {k: {f: v[f] for f in ('M', 'm', 'yy', 'n', 'n_stocks')} for k, v in eqs.items()},
                                  'rec': rec, 'om': om, 'p': pm.P_LAGS, 'delay': pm.DELAY, 'ar2': ar2, 'om_ar2': om_ar2}}
    G.update(form=form, rec=rec, om_u=om_u)
    del eqs, q, x, base, ZZ, regs, grad, e_r, e_u, e_w, rule, u, eq
    rng = np.random.default_rng(seed)
    jobs = [(20, pm.stationary_indices(T, MEAN_BLOCK, rng)) for _ in range(n_b)]
    rng = np.random.default_rng(seed60)
    jobs += [(60, pm.stationary_indices(T, 60, rng)) for _ in range(n_b)]
    with get_context('fork').Pool(WORKERS) as pool:
        draws = pool.map(job, jobs, chunksize=4)
    say('bootstrap done')
    d20, d60 = draws[:n_b], draws[n_b:]
    good = [d for d in d20 if d['boot'] is not None]

    # 1
    res = {'rows_price_equation': rows, 'resamples_used': len(good)}
    for m, p in points.items():
        dd = [d['boot'][m] for d in good]
        o = {'rates': rates_table(p['rates'], [d['rates'] for d in dd], rows)}
        o['U'] = interval(p['U'], [d['U'] for d in dd])
        for j, c in enumerate(CL):
            v = [d['H'][j] for d in dd]
            o['H_' + c] = dict(interval(p['H'][j], v), share_below_zero=float(np.mean(np.array(v) < 0)))
            o['r_' + c] = interval(p['r'][j], [d['r'][j] for d in dd])
            o['w_' + c] = interval(p['w'][j], [d['w'][j] for d in dd])
        res[m] = o
    out['intervals_B999'] = res
    out['sum_a'] = {m: interval(float(np.sum(th[m][0]['a'])), [d['sum_a'][m] for d in good]) for m in th}
    out['ar2_profile'] = {c: {'cutoff_bootstrap_95': float(np.percentile([d['boot']['lr'][j] for d in good], 95)),
                              'share_of_resamples_with_global_minimum_in_the_other_basin': float(np.mean(
                                  [d['boot']['basin'][j] for d in good]))} for j, c in enumerate(CL)}
    # 2
    out['ar2_form'] = {}
    for j, c in enumerate(CL):
        o = desc[c]
        for mb, dd in ((20, d20), (60, d60)):
            lr = np.array([d['form'][j]['lr'] for d in dd])
            e = {'LR_test': {'LR': o['LR'], 'p': float((1 + (lr >= o['LR']).sum()) / (len(lr) + 1)),
                             'null_quantiles_50_95_99_max': np.r_[np.percentile(lr, [50, 95, 99]), lr.max()].tolist()}}
            e['residual_autocorrelation'] = {
                m: [interval(v, [d['form'][j]['ac'][m][k] for d in dd]) for k, v in enumerate(autocorr(form[j]['ac'][m]))]
                for m in form[j]['ac']}
            e['breusch_godfrey'] = {}
            for m, mom in form[j]['bg'].items():
                nq = int(m.split('_')[-1])
                g, _, r2 = pm.ols_from(mom)
                g = g[:nq]
                gb = np.array([d['form'][j]['bg'][m] for d in dd])
                Vi = np.linalg.inv(np.cov(gb.T))
                W = float(g @ Vi @ g)
                Wb = np.einsum('bi,ij,bj->b', gb - g, Vi, gb - g)
                e['breusch_godfrey'][m] = {
                    'coefficients_on_lagged_residuals': g.tolist(), 'ci95': np.percentile(gb, [2.5, 97.5], 0).T.tolist(),
                    'wald': W, 'p': float((1 + (Wb >= W).sum()) / (len(Wb) + 1)), 'rows': int(mom['n'].sum()),
                    'aux_R2': r2, 'null_quantile_95': float(np.percentile(Wb, 95))}
            o[f'block{mb}'] = e
        out['ar2_form'][c] = o
    # 3
    out['unrestricted_rule_ratio'] = {
        'defined': 'against geometric single-memory alternatives and against no feedback; not against an arbitrary common '
                   'kernel (price rate zero); MEANW and MEANH need class memories and are undefined',
        'innovation_covariance': om_u.tolist(), 'OWN': dict(own, panel_nats_tags=rows * own['tag_rate'])}
    for m, (t, k) in th.items():
        dd = [d['unres'][m] for d in d20]
        H = np.asarray(k) * bu[:, 3:].sum(1) / (1 - bu[:, :3].sum(1))
        out['unrestricted_rule_ratio'][m] = {
            'rates': rates_table(pu[m], [d['rates'] for d in dd], rows), 'alternatives': where[m],
            'H': {c: interval(H[j], [d['H'][j] for d in dd]) for j, c in enumerate(CL)},
            'U': interval(float(H.sum()), [d['U'] for d in dd]),
            'min_root_modulus': min_root(t['a'], k, bu),
            'resamples_with_min_root_at_or_below_one': int(sum(d['min_root'] <= 1 for d in dd))}
    if not smoke:
        out['saved_values'] = saved_values()
        out['runs'] = 'two full runs with the same seeds; the second added unrestricted_rule_ratio.OWN only'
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
        print(json.dumps(out)[:9000])
    else:
        OUT.write_text(json.dumps(out, indent=1, ensure_ascii=False) + '\n')
        say('wrote', OUT)


if __name__ == '__main__':
    main()
