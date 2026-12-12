"""Returns estimator of Theorem 7.4(i) with a lag depth computed from declared bounds only (post hoc, exploratory).

The returns arm of Main Table 3 (estimator_as_defined_1205b.py, part B) uses the depth ceil(log T / (2 log(1/rho))) + 5
with rho = 0.79072, the true closed-loop radius: an oracle choice. Section S17 says that a radius 1/R0 can be chosen from
the class bounds and the dealer primitives. This script does that, on the same draws (seed 20261206, same order), with
the bounds set equal to their true values, which is the most favourable declaration a supervisor could make:

  rbar = largest memory, Wbar = total primitive weight, m = 1 - S* (pre-cut stability margin), mu = 0.2,
  phi_0 <= 1 and phi_j <= C rbar^j for j >= 1 with C = Wbar (1 - abar) / (2 A sigma_xi^2 mu), and sum_j phi_j <= 1 - m.

  simple:  R1 = (1 + 1/rbar)/2, M = 1 + C{(1 - rbar R1)^(-2) - 1}, R0 = 1 + min{R1 - 1, m/(2M)};
  sharp:   the largest R0 at which the greatest value of sum_j phi_j R0^(j+1) under the same constraints is 1 - m/2. That
           value is attained by putting the mass 1 - m on the highest lags allowed by the caps C rbar^j.

Either way L = ceil(log T / (2 log(1/rbar))) and L' = max{L + 1, ceil(log T / (2 log R0))}, so R0^(-L') <= T^(-1/2). If L' >= T
the method is unavailable. Otherwise the estimator is the printed one, with the fallback 0.4 when the Yule-Walker matrix
is not positive definite or no root is found. The oracle arm is recomputed from the same covariances and must equal the
saved estimates. A second table varies the declared bounds (no new draws: depths only).

Design and arms fixed in this file before the run. Writes feasible_lag_choice_1212_results.json; --depths prints depths only.
"""
import json
import sys
import time
from math import ceil, isqrt, log
from pathlib import Path

import numpy as np
from scipy.linalg import LinAlgError, solve, toeplitz

import exact_rate_check as E
from equilibrium_uniform_cut_check import post_cut_from_phi, simulate_ar
from estimator_as_defined_1205b import FALLBACK, MU, REPS, summarize

HERE = Path(__file__).resolve().parent
OUT = HERE / 'feasible_lag_choice_1212_results.json'
LENGTHS = (125000, 500000, 2000000, 8000000, 32000000)


def cap(prim, Wbar, mu):
    abar, A, _, sX2 = prim
    return Wbar * (1 - abar) / (2 * A * sX2 * mu)


def radius_simple(rbar, C, m):
    R1 = (1 + 1 / rbar) / 2
    M = 1 + C * ((1 - rbar * R1) ** -2 - 1)
    return 1 + min(R1 - 1, m / (2 * M))


def worst_value(R, rbar, C, m):
    """sup of sum_j phi_j R^(j+1) over phi_0 <= 1, 0 <= phi_j <= C rbar^j (j >= 1), sum phi_j <= 1 - m (1 < R < 1/rbar)."""
    left, total, J = 1 - m, 0.0, 1
    while C * rbar ** J / (1 - rbar) > left:  # whole tail from lag J is heavier than the mass allowed
        J += 1
    tail = C * rbar ** J / (1 - rbar)
    total = C * R * (rbar * R) ** J / (1 - rbar * R)
    left -= tail
    for j in range(J - 1, -1, -1):
        take = min(left, 1.0 if j == 0 else C * rbar ** j)
        total += take * R ** (j + 1)
        left -= take
        if left <= 0:
            break
    return total


def radius_sharp(rbar, C, m):
    lo, hi = 1.0, 1 / rbar * (1 - 1e-12)
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if worst_value(mid, rbar, C, m) <= 1 - m / 2 else (lo, mid)
    return lo


def depths(T, rbar, R0):
    L = ceil(log(T) / (2 * log(1 / rbar)))
    return L, max(L + 1, ceil(log(T) / (2 * log(R0))))


def estimate(cov, T, L, Lp, prim, rbar):
    """Theorem 7.4(i) from the unbiased return autocovariances: (budget or NaN, reason)."""
    lags = np.arange(Lp + 1)
    c = np.array([-np.dot(lags[h + 1:] - h, cov[h + 1:Lp + 1]) for h in range(L + 1)])
    try:
        phi = solve(toeplitz(c[:L]), c[1:], assume_a='pos')
    except LinAlgError:
        return np.nan, 'not positive definite'
    abar, A, sF2, sX2 = prim
    floor = max(abar + 2 * A * np.sqrt(sF2 * sX2), rbar) + MU
    S, _, _ = post_cut_from_phi(phi, prim, 0.5, search_floor=floor, grid_points=max(4001, isqrt(T) + 1))
    return S, 'ok' if np.isfinite(S) else 'no root'


def main():
    prim, wG, rG, D, Dt, phi, S_true, sig_e, rho = E.realization()
    rbar, Wbar, m = float(rG.max()), float(wG.sum()), float(1 - phi.sum())
    C = cap(prim, Wbar, MU)
    R = {'oracle': 1 / rho, 'simple': radius_simple(rbar, C, m), 'sharp': radius_sharp(rbar, C, m)}
    for name in ('simple', 'sharp'):  # the true coefficients satisfy the bound the radius is built on
        assert sum(phi[j] * R[name] ** (j + 1) for j in range(len(phi))) <= 1 - m / 2 + 1e-12
    res = dict(spec=__doc__.split('\n\n')[0], inputs=dict(rbar=rbar, Wbar=Wbar, margin=m, mu=MU, C=C), radius_R0=R,
               truth=float(S_true), fallback=FALLBACK, reps=REPS)
    res['depths'] = {name: {str(T): list(depths(T, rbar, r)) for T in LENGTHS} for name, r in R.items() if name != 'oracle'}
    sens = []
    for k, (rb, Wb, mm) in enumerate(((rbar, Wbar, m), (rbar, Wbar, m / 2), (rbar, 2 * Wbar, m), (0.7, Wbar, m), (0.8, 2 * Wbar, m / 2))):
        CC = cap(prim, Wb, MU)
        sens.append(dict(rbar=rb, Wbar=Wb, margin=mm, C=CC,
                         **{n: dict(R0=f(rb, CC, mm), depth_32_million=depths(32000000, rb, f(rb, CC, mm))[1])
                            for n, f in (('simple', radius_simple), ('sharp', radius_sharp))}))
    res['sensitivity_to_declared_bounds'] = sens
    print(json.dumps({k: res[k] for k in ('inputs', 'radius_R0', 'depths', 'sensitivity_to_declared_bounds')}, indent=1), flush=True)
    if '--depths' in sys.argv:
        return
    saved = {r['T']: r for r in json.loads((HERE / 'estimator_as_defined_1205b_results.json').read_text())['part_b_table_4']['rows']}
    rng = np.random.default_rng(20261206)
    rows = []
    for T in LENGTHS:
        arms = {'oracle': (saved[T]['L'], saved[T]['Lprime'])}
        arms.update({n: depths(T, rbar, R[n]) for n in ('simple', 'sharp')})
        top = max(lp for _, lp in arms.values())
        est = {n: [] for n in arms}
        why = {n: {} for n in arms}
        t0 = time.time()
        for _ in range(REPS):
            x = simulate_ar(phi, T + 1, rng, sigma=sig_e)
            dp = np.diff(x) + rng.standard_normal(T) * np.sqrt(prim[2])
            del x
            dp = np.diff(np.concatenate([[0.0], np.cumsum(dp)]))  # through the price record, as in the first run
            cov = E.acov(dp, top) * (T / (T - np.arange(top + 1)))
            for n, (L, Lp) in arms.items():
                S, reason = estimate(cov, T, L, Lp, prim, rbar)
                est[n].append(S)
                why[n][reason] = why[n].get(reason, 0) + 1
        old = [np.nan if e is None else e for e in saved[T]['returns']['estimates']]
        gap = float(np.nanmax(np.abs(np.array(old) - np.array(est['oracle'])))) if np.isfinite(old).any() else 0.0
        same_fallbacks = bool((np.isfinite(old) == np.isfinite(est['oracle'])).all())
        rows.append(dict(T=T, seconds=round(time.time() - t0), oracle_gap_to_saved=gap, oracle_same_fallbacks=same_fallbacks,
                         arms={n: dict(L=arms[n][0], Lprime=arms[n][1], outcomes=why[n], **summarize(est[n], S_true)) for n in arms}))
        res['rows'] = rows
        OUT.write_text(json.dumps(res, indent=1) + '\n')
        print(T, gap, same_fallbacks, {n: (arms[n][1], why[n], rows[-1]['arms'][n]['median_with_fallback'],
                                           rows[-1]['arms'][n]['median_no_fallback']) for n in arms}, flush=True)
    res.update(python=sys.version.split()[0], numpy=np.__version__, scipy=__import__('scipy').__version__)
    OUT.write_text(json.dumps(res, indent=1) + '\n')


if __name__ == '__main__':
    main()
