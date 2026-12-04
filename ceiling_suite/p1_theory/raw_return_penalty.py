"""Observable returns against unobservable pricing errors: the numbers of the comparison table in Section 7
(Fix 6 of the master plan of 4 December 2026). Setting: the realization of Supplement Section S-sec:eqcut, as in
exact_rate_check.py.

Part A  re-executes, from their seed (20261129), parts (c) and (d) of exact_rate_check.py: the Fisher information
        about the truncation functional from returns and from pricing errors, and the simulation of the three
        estimators of the post-cut budget. The fresh numbers are compared with the saved
        exact_rate_check_results.json. Part (b) of that script needs a cone solver (cvxpy) and is not part of this
        comparison; it is replaced by a stub here and its saved numbers are not touched.
Part B  new, seed 20261204: the pricing-error estimator of Main Theorem n:eqcut(iv) on short records (200
        replications each), to find the record length at which its median error is at most the target 0.01.
Part C  arithmetic on A and B. Record lengths in trading time (one-minute bars: 390 a day, 252 days a year; daily
        bars: 252 a year). The return-based estimators do not reach the target in the simulated range, so the record
        they would need is an extrapolation, given under two stated exponents: the asymptotic exponent h/2 of Main
        Theorem n:exactrate, and the exponent fitted to the last two simulated record lengths. The paper's table
        extrapolates from the moment estimator of Main Theorem n:exactrate(i), which uses no numerical optimizer and
        is the same in every environment; the Whittle-based extrapolation is saved beside it.

Writes raw_return_penalty_results.json next to this file (or to the path given as first argument, for a re-run that
is compared with the saved file) and prints one line per number, `TABLE <key> <value>`, which test T6.1 compares
with the numbers printed in the paper. Needs numpy and scipy. The Whittle fits use scipy's L-BFGS-B and move in
the third digit, and at short records more, with the scipy version; the results file records the versions.
"""
import json
import sys
import tempfile
from math import ceil, log
from pathlib import Path

import numpy as np

import exact_rate_check as E
from equilibrium_uniform_cut_check import long_ar, post_cut_from_phi, simulate_ar

HERE = Path(__file__).resolve().parent
SAVED = HERE / 'exact_rate_check_results.json'
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'raw_return_penalty_results.json'   # other path: a re-run
TARGET = 0.01
SEED_B = 20261204
SHORT_T = (500, 1000, 2000, 4000, 8000, 16000, 32000, 64000, 125000)
PER_YEAR = {'one_minute': 390 * 252, 'daily': 252}


def rel(a, b):
    return abs(a - b) / max(abs(a), 1e-300)


def part_a():
    saved = json.loads(SAVED.read_text())
    with tempfile.TemporaryDirectory() as tmp:
        E.OUT = Path(tmp) / 'again.json'
        E.modulus = lambda *a, **k: float('nan')                    # part (b): not re-executed
        E.main()
        again = json.loads(E.OUT.read_text())
    diffs = {}
    for s, a in zip(saved['fisher'], again['fisher']):
        assert (s['L'], round(s['z'], 9)) == (a['L'], round(a['z'], 9))
        diffs[f"fisher/L={s['L']}/z={s['z']:.3f}"] = rel(s['variance_ratio_returns_over_x'],
                                                         a['variance_ratio_returns_over_x'])
    for s, a in zip(saved['returns_simulation'], again['returns_simulation']):
        assert s['T'] == a['T']
        for k in s:
            if k != 'seconds' and isinstance(s[k], float):
                diffs[f"simulation/T={s['T']}/{k}"] = rel(s[k], a[k])
    for k in ('D_pre', 'D_theta', 'S_true', 'sigma_e', 'closed_loop_radius', 'rbar', 'gamma_at_D_theta',
              'h_at_D_theta'):
        diffs[f'realization/{k}'] = rel(saved['realization'][k], again['realization'][k])
    return saved, again, diffs


def part_b():
    prim, wG, rG, D, Dt, phi, S_true, sig_e, rho = E.realization()
    rng = np.random.default_rng(SEED_B)
    rows = []
    for T in SHORT_T:
        L = int(ceil(log(T) / (2 * log(1 / rG.max()))))
        err = []
        for _ in range(200):
            x = simulate_ar(phi, T + 1, rng, sigma=sig_e)
            S1, _, _ = post_cut_from_phi(long_ar(x, L), prim, 0.5)
            err.append(abs(S1 - S_true) if np.isfinite(S1) else np.inf)
        rows.append(dict(T=T, L=L, reps=200, median_error=float(np.median(err)),
                         no_root_share=float(np.mean(~np.isfinite(err)))))
        print(rows[-1], flush=True)
    return rows


def main():
    saved, again, diffs = part_a()
    short = part_b()
    real = again['realization']
    fis = [r['variance_ratio_returns_over_x'] for r in again['fisher']]
    sim = {r['T']: r for r in again['returns_simulation']}
    ok = [r['T'] for r in short if r['median_error'] <= TARGET]
    t_x = min(t for t in ok if all(r['median_error'] <= TARGET for r in short if r['T'] >= t))
    wh2, wh8 = sim[2000000]['returns_whittle_median'], sim[8000000]['returns_whittle_median']
    mo8, mo32 = sim[8000000]['returns_moment_median'], sim[32000000]['returns_moment_median']
    h_half = real['h_at_D_theta'] / 2
    fit_wh = log(wh2 / wh8) / log(4)
    fit_mo = log(mo8 / mo32) / log(4)
    need = {'whittle_theory_exponent': 8e6 * (wh8 / TARGET) ** (1 / h_half),
            'whittle_fitted_exponent': 8e6 * (wh8 / TARGET) ** (1 / fit_wh),
            'moment_theory_exponent': 32e6 * (mo32 / TARGET) ** (1 / h_half),
            'moment_fitted_exponent': 32e6 * (mo32 / TARGET) ** (1 / fit_mo)}
    table = {
        'sigma_F_over_sigma_e': 1.0 / real['sigma_e'],
        'fisher_ratio_min': min(fis), 'fisher_ratio_max': max(fis),
        'h_at_D_theta': real['h_at_D_theta'], 'gamma_at_D_theta': real['gamma_at_D_theta'],
        'x_error_T500000': sim[500000]['x_record_median'],
        'returns_moment_error_T500000': sim[500000]['returns_moment_median'],
        'returns_moment_error_T32000000': mo32,
        'matched_T_error_ratio_moment': sim[500000]['returns_moment_median'] / sim[500000]['x_record_median'],
        'x_record_for_target': float(t_x),
        'x_error_at_that_record': next(r['median_error'] for r in short if r['T'] == t_x),
        'x_days_one_minute': t_x / 390, 'x_years_daily': t_x / PER_YEAR['daily'],
        'returns_moment_error_T8000000': mo8,
        'returns_moment_no_root_T500000': sim[500000]['returns_moment_no_root_share'],
        'returns_years_one_minute_at_32e6': 32e6 / PER_YEAR['one_minute'],
        'fitted_exponent_moment': fit_mo, 'theory_exponent': h_half,
        'returns_record_for_target_theory_exponent': need['moment_theory_exponent'],
        'returns_record_for_target_fitted_exponent': need['moment_fitted_exponent'],
        'returns_years_for_target_theory_exponent': need['moment_theory_exponent'] / PER_YEAR['one_minute'],
        'returns_years_for_target_fitted_exponent': need['moment_fitted_exponent'] / PER_YEAR['one_minute'],
        'record_ratio_theory_exponent': need['moment_theory_exponent'] / t_x,
        'record_ratio_fitted_exponent': need['moment_fitted_exponent'] / t_x,
    }
    optimizer_dependent = {'returns_whittle_error_T500000': sim[500000]['returns_whittle_median'],
                           'returns_whittle_no_root_T500000': sim[500000]['returns_whittle_no_root_share'],
                           'returns_whittle_error_T8000000': wh8, 'fitted_exponent_whittle': fit_wh,
                           'returns_record_whittle_theory_exponent': need['whittle_theory_exponent'],
                           'returns_record_whittle_fitted_exponent': need['whittle_fitted_exponent']}
    res = {'target': TARGET, 'per_year': PER_YEAR, 'seed_part_a': 20261129, 'seed_part_b': SEED_B,
           'part_a_fresh': {k: again[k] for k in ('realization', 'fisher', 'returns_simulation')},
           'part_a_largest_relative_difference_from_saved': max(diffs.values()),
           'part_a_differences': diffs, 'part_b_short_records': short, 'needed_records': need, 'table': table,
           'optimizer_dependent': optimizer_dependent,
           'python': sys.version.split()[0], 'numpy': np.__version__, 'scipy': __import__('scipy').__version__}
    OUT.write_text(json.dumps(res, indent=1, default=float))
    print('largest relative difference from the saved results:', max(diffs.values()))
    for k, v in table.items():
        print('TABLE', k, f'{v:.6g}')
    for k, v in optimizer_dependent.items():
        print('WHITTLE', k, f'{v:.6g}')


if __name__ == '__main__':
    main()
