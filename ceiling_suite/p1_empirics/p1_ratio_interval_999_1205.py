"""A sampling interval for the tag-to-price information ratio of main Section 8.2, with 999 resamples (post hoc, not registered).

Blind panel round 4 (R5-009): the first run (p1_ratio_interval_1205.py) used 199 resamples, so its percentile ends were
the 5th and 195th order statistics; this run, written and run on 5 December 2026, repeats the same design with
B = 999 and seed 20261207. Nothing else changes.

Blind panel of 5 December 2026, defect R4-002: the ratio 4.7e5 is printed without any interval. This script gives
one, on the 2013-2016 development data only (the validation and holdout periods are not read; nothing after
2016-12-30 is loaded).

Design, fixed before the run (5 December 2026):
  * data: the cached TWSE responses of the development period (T86, MI_INDEX, TWT49U), built into the P1M panel by
    p1t_executor.build_panel / prepare, exactly as the per-stock checks of 4 December did (archived p1t_executor.py and
    p1m_core.py, unchanged);
  * point estimate: p1m_core.estimate and the two divergence rates of p1m_core.measure (q1_price, q1_tags), so the
    point value is the archived-code baseline of Supplement Table S4 (about 4.8e5), not the 4.7e5 of the run of
    21 November whose code differs (Section S15);
  * interval: B = 199 stationary date-block resamples (mean block 20, seed 20261205), the same dates for every
    equation, as in the P1M bootstrap. In each resample the parameters (impact, persistence, class rules) are
    re-estimated and both rates are recomputed with their closest single-memory comparators re-optimized; the
    tagged-record moments (filtered series, rows, residual covariance) are held at the full sample. The interval
    therefore covers the uncertainty of the estimated parameters, not that of the record moments;
  * reported: the 2.5% and 97.5% percentiles of the ratio and of each rate over the resamples.

Usage:
  P1T_RAW_DIR=/path/to/P1T_raw_dev_2013_2016 python p1_ratio_interval_1205.py           # the run (writes once)
  P1T_RAW_DIR=... python p1_ratio_interval_1205.py --smoke                               # 3 resamples, seed 1, no file
"""
import datetime
import gzip
import json
import os
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import p1m_core as pm  # noqa: E402
import p1t_executor as ex  # noqa: E402

OUT = HERE / 'results' / 'p1_ratio_interval_999_1205.json'
START, END = '20130102', '20161230'
B, SEED, MEAN_BLOCK = 999, 20261207, 20


def load_prep(root):
    days = []
    import re
    for y in range(2013, 2017):
        for m in range(1, 13):
            j = json.loads(gzip.open(os.path.join(root, 'FMTQIK', f'{y}{m:02d}.json.gz')).read())
            for row in j.get('data', []):
                dg = re.sub(r'[^0-9]', '', row[0])
                d = str(int(dg[:-4]) + 1911) + dg[-4:]
                if START <= d <= END:
                    days.append(d)
    days = sorted(set(days))
    assert days[0] >= START and days[-1] <= END, 'dates outside the development period'
    ev = set()
    for y in range(2013, 2017):
        for m in range(1, 13):
            ev |= ex.parse_twt49u(json.loads(gzip.open(os.path.join(root, 'TWT49U', f'{y}{m:02d}.json.gz')).read()))

    def load(sub, d):
        return json.loads(gzip.open(os.path.join(root, sub, d + '.json.gz')).read())
    P = ex.build_panel(((d, load('T86', d), load('MI', d)) for d in days), ev)
    assert max(P.dates) <= END
    mask = np.ones(len(P.dates), bool)
    return ex.prepare(P, mask), mask, P


def rates(th, S, ok, Om):
    p = pm.q1_price(th)['rate']
    t = pm.q1_tags(th, S, ok, Om)['rate']
    return p, t


def main():
    smoke = '--smoke' in sys.argv
    if not smoke and OUT.exists():
        raise SystemExit(f'{OUT} exists; the interval is computed once')
    root = os.environ.get('P1T_RAW_DIR')
    if not root:
        raise SystemExit('set P1T_RAW_DIR to the cached development responses')
    t0 = time.time()
    prep, mask, P = load_prep(root)
    eqs = pm.build_equations(prep, mask)
    point = {k: pm.ols_from(eqs[k])[0] for k in list(pm.CLASSES) + ['price']}
    th = pm.theta_from(point)
    S, ok = pm.tag_filters(prep, mask, th)
    common = ok.copy()
    for c in pm.CLASSES:
        common &= eqs[c]['ok']
    res = []
    for c in pm.CLASSES:
        b = np.asarray(point[c])
        res.append((eqs[c]['yd'] - eqs[c]['Xd'] @ b)[common])
    Om = np.cov(np.vstack(res))
    p0, t0r = rates(th, S, ok, Om)
    print(f'point: price {p0:.4g}, tags {t0r:.4g}, ratio {t0r / p0:.4g}', flush=True)
    n_b, seed = (3, 1) if smoke else (B, SEED)
    rng = np.random.default_rng(seed)
    T = len(eqs['price']['n'])
    draws = []
    for k in range(n_b):
        idx = pm.stationary_indices(T, MEAN_BLOCK, rng)
        try:
            bb = {c: pm.ols_from(eqs[c], idx)[0] for c in list(pm.CLASSES) + ['price']}
        except np.linalg.LinAlgError:
            continue
        tb = pm.theta_from(bb)
        pb, tbr = rates(tb, S, ok, Om)
        draws.append((pb, tbr, tbr / pb if pb > 0 else float('inf')))
        if k % 10 == 0:
            print(f'resample {k}: price {pb:.3g}, tags {tbr:.3g}, ratio {draws[-1][2]:.3g} '
                  f'({time.time() - t0:.0f} s)', flush=True)
    d = np.array(draws)

    def pct(j):
        return [float(np.percentile(d[:, j], 2.5)), float(np.percentile(d[:, j], 97.5))]
    out = {'spec': __doc__.split('\n\n')[1].strip(), 'computed_utc': datetime.datetime.now(datetime.timezone.utc)
           .isoformat(), 'period': [P.dates[0], P.dates[-1]], 'n_days': len(P.dates), 'B': n_b, 'B_used': len(d),
           'seed': seed, 'mean_block': MEAN_BLOCK, 'point': {'price_rate': p0, 'tag_rate': t0r, 'ratio': t0r / p0},
           'ci95': {'price_rate': pct(0), 'tag_rate': pct(1), 'ratio': pct(2)},
           'stock_days_tagged_rows': int(ok.sum()), 'seconds': time.time() - t0}
    print(json.dumps(out['point']), json.dumps(out['ci95']))
    if not smoke:
        OUT.write_text(json.dumps(out, indent=1) + '\n')


if __name__ == '__main__':
    main()
