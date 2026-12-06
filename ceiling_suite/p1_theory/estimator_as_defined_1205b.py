"""The as-defined simulations again, with every record's error saved and short pricing-error records (post hoc).

Blind panel round 4 (R5-001, R5-004, R5-005): the first as-defined run (estimator_as_defined_1205.py) saved only medians.
This run, written and run on 5 December 2026, repeats it from the same seeds (the same draws) and saves every record's
estimate, so that medians conditional on no fallback, order-statistic intervals and a bootstrap over records of the
Section 7.3 slopes can be reported; part C adds pricing-error records of 500 to 16,000 observations (seed 20261207).
The estimator is the printed one with the pre-cut root projected onto the search interval.

Blind panel of 5 December 2026, round 3 (AI review passes, not independent review), defects R4-001 to R4-005. The earlier
simulations (equilibrium_uniform_cut_check.py part (e), raw_return_penalty.py, return_median_intervals_1205.py) called
the root search without the compact search interval of Theorems 7.3(iv) and 7.4(i) and counted a failed search as an
infinite error. This script, written and run on 5 December 2026, uses the estimators as printed:

  * search interval [max(D_min, rbar) + mu, 1] with mu = 0.2, which meets the hypotheses of Theorem 7.3(iv) at every
    spacing used here (pre-cut roots 0.855 to 0.862, largest memories 0.614 to 0.658), the pre-cut root estimate clipped
    into it (`post_cut_from_phi(..., search_floor=...)`; for returns `exact_rate_check.price_record_cut_budget`);
  * a fixed fallback output when the plug-in is undefined or no root is found: abar = 0.4, the budget after a full cut,
    a value fixed before the run. The share of fallbacks is reported, and so are medians with fallbacks counted as
    infinite errors, so that both readings are available;
  * Part A (Section 7.3): the first example's principal equilibrium, Gauss economy, spacings 0.1, 0.05 and 0.025,
    record lengths 2,000 to 64,000 (six lengths), 200 records each, a 50% cut; slopes of log median error on log T with
    OLS standard errors and t-based 95% intervals;
  * Part B (Table 4): the realization of exact_rate_check.realization() (spacing 0.05), returns at 125,000, 500,000,
    2, 8 and 32 million with the moment estimator of Theorem 7.4(i) (return lag depth as in exact_rate_check part (d)),
    and pricing errors at 125,000 and 500,000; 200 records each; medians with distribution-free 95% order-statistic
    intervals.

Seed 20261205 (part A) and 20261206 (part B), fixed before the run. Writes estimator_as_defined_1205_results.json once.
"""
import json
import sys
import time
from math import ceil, log
from pathlib import Path

import numpy as np
from scipy.linalg import solve, toeplitz
from scipy.stats import binom
from scipy.stats import t as tdist

import exact_rate_check as E
from equilibrium_uniform_cut_check import (ar_coeffs, gauss_pair, long_ar, post_cut_from_phi, reduced, roots,
                                           simulate_ar)

HERE = Path(__file__).resolve().parent
OUT = HERE / 'estimator_as_defined_1205b_results.json'
MU = 0.2
FALLBACK = 0.4          # abar: the budget after a full cut
REPS = 200


def median_interval(n, level=0.95):
    best = None
    for j in range(1, n // 2 + 1):
        k = n + 1 - j
        cover = binom.cdf(k - 1, n, 0.5) - binom.cdf(j - 1, n, 0.5)
        if cover >= level:
            best = (j, k)
    return best


def summarize(errs_raw, truth):
    """errs_raw: list of estimates (NaN = fallback). Returns medians and intervals for both readings."""
    est = np.array(errs_raw, float)
    fb = ~np.isfinite(est)
    with_fb = np.where(fb, abs(FALLBACK - truth), abs(est - truth))
    as_inf = np.where(fb, np.inf, abs(est - truth))
    n = len(est)
    j, k = median_interval(n)
    a, b = np.sort(with_fb), np.sort(as_inf)
    ok = with_fb[~fb]
    jo = median_interval(len(ok)) if len(ok) >= 6 else None
    so = np.sort(ok)
    cond = dict(n_no_fallback=int((~fb).sum()), median_no_fallback=float(np.median(ok)) if len(ok) else None,
                ci95_no_fallback=[float(so[jo[0] - 1]), float(so[jo[1] - 1])] if jo else None)
    return dict(n=n, fallback_share=float(fb.mean()), estimates=[float(x) if np.isfinite(x) else None for x in est],
                truth=float(truth), **cond,
                median_with_fallback=float(np.median(with_fb)), ci95_with_fallback=[float(a[j - 1]), float(a[k - 1])],
                median_fallback_infinite=float(np.median(as_inf)), ci95_fallback_infinite=[float(b[j - 1]),
                                                                                          float(b[k - 1])],
                order_stats=[j, k])


def slope(xs, ys):
    lx, ly = np.log(xs), np.log(ys)
    X = np.c_[np.ones_like(lx), lx]
    bcoef, *_ = np.linalg.lstsq(X, ly, rcond=None)
    r = ly - X @ bcoef
    df = len(lx) - 2
    se = float(np.sqrt(r @ r / df * np.linalg.inv(X.T @ X)[1, 1]))
    q = float(tdist.ppf(0.975, df))
    return dict(slope=float(bcoef[1]), se=se, df=df, ci95=[float(bcoef[1] - q * se), float(bcoef[1] + q * se)])


def part_a():
    prim = (0.4, 0.2 / 1.0625, 1.0, 0.25)
    abar, A, sF2, sX2 = prim
    dmin = abar + 2 * A * np.sqrt(sF2 * sX2)
    rng = np.random.default_rng(20261205)
    out = []
    for deta in (0.1, 0.05, 0.025):
        (wG, rG), _ = gauss_pair(2, 0.6, deta, 0.2, 0.8, 0.4)
        D = max(d for d, s in roots(1.0, wG, rG, prim) if s > 0)
        floor = max(dmin, rG.max()) + MU
        assert floor < D, (deta, floor, D)
        phi, _ = ar_coeffs(D, 1.0, wG, rG, prim, 80)
        truth = reduced(max(d for d, s in roots(0.5, wG, rG, prim) if s > 0), 0.5, wG, rG, prim)['S_direct']
        rows = []
        for T in (2000, 4000, 8000, 16000, 32000, 64000):
            L = int(np.ceil(np.log(T) / (2 * np.log(1 / rG.max()))))
            est = []
            for _ in range(REPS):
                x = simulate_ar(phi, T, rng)
                S, _, _ = post_cut_from_phi(long_ar(x, L), prim, 0.5, search_floor=floor)
                est.append(S)
            row = dict(T=T, L=L, **summarize(est, truth))
            rows.append(row)
            print('A', deta, T, {k: v for k, v in row.items() if k in ('median_with_fallback', 'fallback_share')},
                  flush=True)
        gam = log((rG.max() + MU) / rG.max()) / log(1 / rG.max())
        out.append(dict(deta=deta, rbar=float(rG.max()), D_pre=float(D), search_floor=float(floor), truth=truth,
                        gamma_at_floor=gam, rows=rows,
                        slope_with_fallback=slope([r['T'] for r in rows], [r['median_with_fallback'] for r in rows])))
    return out


def part_b():
    prim, wG, rG, D, Dt, phi, S_true, sig_e, rho = E.realization()
    abar, A, sF2, sX2 = prim
    dmin = abar + 2 * A * np.sqrt(sF2 * sX2)
    floor = max(dmin, rG.max()) + MU
    assert floor < D
    rng = np.random.default_rng(20261206)
    rows = []
    for T in (125000, 500000, 2000000, 8000000, 32000000):
        L = int(np.ceil(np.log(T) / (2 * np.log(1 / rG.max()))))
        Lp = int(np.ceil(np.log(T) / (2 * np.log(1 / rho)))) + 5
        est_r, est_x = [], []
        t0 = time.time()
        for _ in range(REPS):
            x = simulate_ar(phi, T + 1, rng, sigma=sig_e)
            dp = np.diff(x) + rng.standard_normal(T) * np.sqrt(prim[2])
            if T <= 500000:
                S1, _, _ = post_cut_from_phi(long_ar(x, L), prim, 0.5, search_floor=floor)
                est_x.append(S1)
            del x
            prices = np.concatenate([[0.0], np.cumsum(dp)])
            S2, _, _ = E.price_record_cut_budget(prices, prim, 0.5, float(rG.max()), MU, Lp)
            est_r.append(S2)
        row = dict(T=T, L=L, Lprime=Lp, returns=summarize(est_r, S_true),
                   pricing_errors=summarize(est_x, S_true) if est_x else None, seconds=round(time.time() - t0))
        rows.append(row)
        print('B', T, row['returns']['median_with_fallback'], row['returns']['fallback_share'], row['seconds'],
              flush=True)
    return dict(search_floor=float(floor), truth=float(S_true), rbar=float(rG.max()), D_pre=float(D),
                D_theta=float(Dt), rows=rows)


def part_c():
    prim, wG, rG, D, Dt, phi, S_true, sig_e, rho = E.realization()
    abar, A, sF2, sX2 = prim
    floor = max(abar + 2 * A * np.sqrt(sF2 * sX2), rG.max()) + MU
    rng = np.random.default_rng(20261207)
    rows = []
    for T in (500, 1000, 2000, 4000, 8000, 16000):
        L = int(np.ceil(np.log(T) / (2 * np.log(1 / rG.max()))))
        est = []
        for _ in range(REPS):
            x = simulate_ar(phi, T + 1, rng, sigma=sig_e)
            S1, _, _ = post_cut_from_phi(long_ar(x, L), prim, 0.5, search_floor=floor)
            est.append(S1)
        rows.append(dict(T=T, L=L, pricing_errors=summarize(est, S_true)))
        print('C', T, rows[-1]['pricing_errors']['median_with_fallback'], rows[-1]['pricing_errors']['fallback_share'],
              flush=True)
    return rows


def boot_slopes(a, B=2000, seed=20261208):
    """Bootstrap over records of the Section 7.3 slope: resample each length's records, refit."""
    rng = np.random.default_rng(seed)
    out = []
    for s in a:
        Ts = [r['T'] for r in s['rows']]
        errs = [np.abs(np.array([e if e is not None else FALLBACK for e in r['estimates']]) - s['truth']) for r in s['rows']]
        sl = []
        for _ in range(B):
            meds = [np.median(e[rng.integers(0, len(e), len(e))]) for e in errs]
            sl.append(slope(Ts, meds)['slope'])
        out.append(dict(deta=s['deta'], ci95=[float(np.percentile(sl, 2.5)), float(np.percentile(sl, 97.5))]))
    return out


def main():
    if OUT.exists() and '--force' not in sys.argv:
        raise SystemExit(f'{OUT} exists; the run is made once')
    res = dict(spec=__doc__.split('\n\n')[1].strip(), mu=MU, fallback=FALLBACK, reps=REPS)
    res['part_a_section_7_3'] = part_a()
    res['part_b_table_4'] = part_b()
    res['part_c_short_pricing_errors'] = part_c()
    res['part_a_slope_bootstrap'] = boot_slopes(res['part_a_section_7_3'])
    res.update(python=sys.version.split()[0], numpy=np.__version__, scipy=__import__('scipy').__version__)
    OUT.write_text(json.dumps(res, indent=1, default=lambda v: None) + '\n')
    print('wrote', OUT)


if __name__ == '__main__':
    main()
