"""Median errors of the return-based estimator with more records and distribution-free intervals (post hoc).

Blind panel of 5 December 2026, round 2 (AI review passes, not independent review), defects R4-004 and R4-016. The
return cells of Main Table 4 rest on 20 records per length and carry no interval, and two runs of the same seeded
simulation (exact_rate_check.py, saved; raw_return_penalty.py, re-run) disagree at the short lengths, where many
records have no admissible post-cut root. This script, written and run on 5 December 2026, repeats the moment
estimator of Main Theorem n:exactrate(i) (the common-denominator variant of exact_rate_check.py part (d), no
numerical optimizer) on the realization of Supplement Section S-sec:eqcut with 200 records per length, and saves
every record's error.

Design, fixed before the run: lengths 125,000, 500,000, 2,000,000 and 8,000,000 with 200 records each and 32,000,000
with 100 records (run time); seed 20261205; a record with no admissible post-cut root counts as an infinite error; the
95% interval for the median is the distribution-free order-statistic interval [X_(j), X_(k)] with the binomial
indices that give coverage at least 95%. Nothing else is estimated. The 20-record numbers in the paper are not
replaced; these are printed beside them.

Writes return_median_intervals_1205_results.json (once).
"""
import json
import sys
import time
from pathlib import Path

import numpy as np
from scipy.linalg import solve, toeplitz
from scipy.stats import binom

import exact_rate_check as E
from equilibrium_uniform_cut_check import post_cut_from_phi, simulate_ar

HERE = Path(__file__).resolve().parent
OUT = HERE / 'return_median_intervals_1205_results.json'
SEED = 20261205
DESIGN = ((125000, 200), (500000, 200), (2000000, 200), (8000000, 200), (32000000, 100))


def median_interval(n, level=0.95):
    """Indices (1-based) j <= k of the order-statistic interval for the median, symmetric, coverage >= level."""
    best = None
    for j in range(1, n // 2 + 1):
        k = n + 1 - j
        cover = binom.cdf(k - 1, n, 0.5) - binom.cdf(j - 1, n, 0.5)
        if cover >= level:
            best = (j, k, float(cover))
    return best


def main():
    if OUT.exists() and '--force' not in sys.argv:
        raise SystemExit(f'{OUT} exists; the run is made once')
    prim, wG, rG, D, Dt, phi, S_true, sig_e, rho = E.realization()
    rng = np.random.default_rng(SEED)
    rows = []
    for T, reps in DESIGN:
        L = int(np.ceil(np.log(T) / (2 * np.log(1 / rG.max()))))
        Lp = int(np.ceil(np.log(T) / (2 * np.log(1 / rho)))) + 5
        err = []
        t0 = time.time()
        for _ in range(reps):
            x = simulate_ar(phi, T + 1, rng, sigma=sig_e)
            dp = np.diff(x) + rng.standard_normal(T) * np.sqrt(prim[2])
            del x
            d = E.acov(dp, Lp + 1)
            c = np.array([-sum((i - h) * d[i] for i in range(h + 1, Lp + 1)) for h in range(L + 1)])
            try:
                S2, _, _ = post_cut_from_phi(solve(toeplitz(c[:L]), c[1:L + 1]), prim, 0.5)
            except Exception:
                S2 = np.nan
            err.append(float(abs(S2 - S_true)) if np.isfinite(S2) else float('inf'))
        s = np.sort(np.array(err))
        j, k, cover = median_interval(reps)
        row = dict(T=T, L=L, Lprime=Lp, reps=reps, median=float(np.median(s)),
                   no_root_share=float(np.mean(~np.isfinite(s))), ci_order_stats=[j, k], ci_coverage=cover,
                   ci95=[float(s[j - 1]), float(s[k - 1])], errors=[e if np.isfinite(e) else 'inf' for e in err],
                   seconds=round(time.time() - t0))
        rows.append(row)
        print({k_: v for k_, v in row.items() if k_ != 'errors'}, flush=True)
    res = dict(spec=__doc__.split('\n\n')[1].strip(), seed=SEED, S_true=float(S_true), rows=rows,
               python=sys.version.split()[0], numpy=np.__version__, scipy=__import__('scipy').__version__)
    OUT.write_text(json.dumps(res, indent=1, default=lambda v: 'inf' if v == float('inf') else v) + '\n')
    print('wrote', OUT)


if __name__ == '__main__':
    main()
