"""Residual autocorrelation in the rule equations of main Table 4, and the rules with AR(2) errors (post hoc, not
registered; blind panel round 12, R4-020; written and run 6 December 2026).

Supplement Section S15 said that no test of residual autocorrelation in the rule equations was reported. With a lagged
dependent variable, autocorrelated errors make least squares inconsistent, so the question bears on Table 4. This
script uses the 2013-2016 development data only (the validation and holdout periods are not read; nothing after
2016-12-30 is loaded), built into the P1M panel exactly as p1_ratio_interval_1205.py builds it.

Design, fixed before the run:
  (a) the rule equations of Table 4, u_{c,t} = r_c u_{c,t-1} + w_c x_{t-1} + eta_{c,t}, by least squares with stock
      fixed effects (p1m_core.build_equations, unchanged);
  (b) a Breusch-Godfrey auxiliary regression for each class: the least-squares residual on the two regressors and its
      own first two lags, with stock fixed effects; the coefficients on the lagged residuals are reported with
      stationary date-block bootstrap intervals (mean block 20, B = 999, seed 20261206; the residuals are held at the
      full-sample fit in each resample);
  (c) the same rule with AR(2) errors, eta_t = phi_1 eta_{t-1} + phi_2 eta_{t-2} + eps_t, by nonlinear least squares
      on the quasi-differenced equation with stock fixed effects, started at the least-squares rule with phi = 0 and at
      a fixed grid of other starts; every distinct local minimum is saved, because the memory r_c and the error
      persistence are separated only through the lags of x and are weakly separated when w_c is small. Intervals: the
      same date-block bootstrap, each resample started at the full-sample estimate of the reported minimum.

Usage:
  P1T_RAW_DIR=/path/to/P1T_raw_dev_2013_2016 python p1_rule_residual_autocorr_1206.py     # writes once
"""
import datetime
import json
import os
import sys
import time
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import p1m_core as pm  # noqa: E402
from p1_ratio_interval_1205 import load_prep  # noqa: E402

OUT = HERE / 'results' / 'p1_rule_residual_autocorr_1206.json'
B, SEED, MEAN_BLOCK = 999, 20261206, 20
STARTS_R = (0.0, 0.3, 0.6, 0.9)
STARTS_PHI = (0.0, 0.3, 0.6)


def pct(v):
    return [float(np.percentile(v, 2.5)), float(np.percentile(v, 97.5))]


def coef_vector(th):
    r, w, f1, f2 = th
    return np.array([1.0, -(r + f1), r * f1 - f2, r * f2, -w, w * f1, w * f2])


def nls(M, start):
    n = M[0, 0]

    def f(th):
        c = coef_vector(th)
        return float(c @ M @ c) / n
    res = minimize(f, start, method='BFGS', options=dict(gtol=1e-10, maxiter=2000))
    return res.x, float(res.fun)


def one_class(prep, base, c, x, rng_seed):
    u = pm.class_flows(prep)[c]
    lag = pm.lag
    # (a) the rule of Table 4
    eq = pm.fe_moments(u, [lag(u, 1), lag(x, pm.DELAY)], base)
    b, s2, r2 = pm.ols_from(eq)
    resid = np.where(eq['ok'], eq['yd'] - eq['Xd'] @ b, np.nan)
    # pooled residual autocorrelations
    ac = {}
    for k in (1, 2, 3):
        a, bb = resid[:, k:], resid[:, :-k]
        ok = np.isfinite(a) & np.isfinite(bb)
        ac[k] = float((a[ok] * bb[ok]).sum() / np.sqrt((a[ok] ** 2).sum() * (bb[ok] ** 2).sum()))
    # (b) Breusch-Godfrey auxiliary regression
    aux = pm.fe_moments(resid, [lag(u, 1), lag(x, pm.DELAY), lag(resid, 1), lag(resid, 2)], base)
    g, _, aux_r2 = pm.ols_from(aux)
    n_aux = int(aux['n'].sum())
    T = len(aux['n'])
    rng = np.random.default_rng(rng_seed)
    idxs = [pm.stationary_indices(T, MEAN_BLOCK, rng) for _ in range(B)]
    gb = np.array([pm.ols_from(aux, idx)[0] for idx in idxs])
    cov = np.cov(gb[:, 2:].T)
    wald = float(g[2:] @ np.linalg.solve(cov, g[2:]))
    centred = gb[:, 2:] - gb[:, 2:].mean(0)
    wald_b = np.einsum('bi,ij,bj->b', centred, np.linalg.inv(cov), centred)
    # (c) AR(2) errors: within-stock moments of (u_t, u_{t-1}, u_{t-2}, u_{t-3}, x_{t-1}, x_{t-2}, x_{t-3})
    q = pm.fe_moments(u, [lag(u, 1), lag(u, 2), lag(u, 3), lag(x, 1), lag(x, 2), lag(x, 3)], base)
    Z = np.concatenate([q['yd'][..., None], q['Xd']], -1)
    Mt = np.einsum('itk,itl->tkl', Z, Z)
    M = Mt.sum(0)
    # the rule by least squares on the same rows (phi = 0), for comparison on one sample
    b_same = np.linalg.solve(M[np.ix_([1, 4], [1, 4])], M[[1, 4], 0])
    minima = []
    starts = [np.array([b[0], b[1], 0.0, 0.0])] + [np.array([r0, b[1], f0, 0.0]) for r0 in STARTS_R for f0 in STARTS_PHI]
    for s in starts:
        th, val = nls(M, s)
        if not any(np.allclose(th, m['theta'], atol=1e-4) for m in minima):
            minima.append({'theta': th.tolist(), 'ssr_per_row': val, 'start': s.tolist()})
    from_ols = minima[0]
    best = min(minima, key=lambda m: m['ssr_per_row'])
    boot = {}
    for name, m in (('from_least_squares_start', from_ols), ('lowest_ssr', best)):
        draws = np.array([nls(Mt[idx].sum(0), np.array(m['theta']))[0] for idx in idxs])
        boot[name] = {'theta': dict(zip(('r', 'w', 'phi1', 'phi2'), m['theta'])), 'ssr_per_row': m['ssr_per_row'],
                      'ci95': {k: pct(draws[:, j]) for j, k in enumerate(('r', 'w', 'phi1', 'phi2'))}}
    # the unrestricted regression that nests (c): six free coefficients
    full = np.linalg.solve(M[1:, 1:], M[1:, 0])
    ssr_full = float(M[0, 0] - M[1:, 0] @ full) / M[0, 0]
    return {
        'least_squares_rule': {'r': float(b[0]), 'w': float(b[1]), 'R2': r2, 'rows': int(eq['n'].sum())},
        'least_squares_rule_on_the_rows_of_c': {'r': float(b_same[0]), 'w': float(b_same[1]), 'rows': int(q['n'].sum())},
        'residual_autocorrelation': {f'lag{k}': v for k, v in ac.items()},
        'breusch_godfrey': {'rows': n_aux, 'coef_resid_lag1': float(g[2]), 'coef_resid_lag2': float(g[3]),
                            'ci95_lag1': pct(gb[:, 2]), 'ci95_lag2': pct(gb[:, 3]), 'aux_R2': aux_r2,
                            'n_times_R2': n_aux * aux_r2, 'wald_both_lags_zero_bootstrap_cov': wald,
                            'centred_bootstrap_p': float((1 + (wald_b >= wald).sum()) / (B + 1))},
        'ar2_errors': {'minima': minima, 'reported': boot, 'ssr_share_unrestricted_six_coefficients': ssr_full,
                       'ssr_share_lowest_minimum': best['ssr_per_row']},
    }


def main():
    if OUT.exists():
        raise SystemExit(f'{OUT} exists; the diagnostic is computed once')
    root = os.environ.get('P1T_RAW_DIR')
    if not root:
        raise SystemExit('set P1T_RAW_DIR to the cached development responses')
    t0 = time.time()
    prep, mask, P = load_prep(root)
    assert max(P.dates) <= '20161230'
    x = prep['x']
    base = prep['usable'] & pm.universe_mask(prep, x.shape[1]) & mask[None, :]
    out = {'spec': __doc__.split('\n\n')[0], 'computed_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
           'period': [min(P.dates), max(P.dates)], 'B': B, 'seed': SEED, 'mean_block': MEAN_BLOCK, 'classes': {}}
    for j, c in enumerate(pm.CLASSES):
        out['classes'][c] = one_class(prep, base, c, x, SEED + j)
        print(c, json.dumps({k: v for k, v in out['classes'][c].items() if k != 'ar2_errors'}), flush=True)
        print(c, json.dumps(out['classes'][c]['ar2_errors']['reported']), flush=True)
    out['seconds'] = time.time() - t0
    OUT.write_text(json.dumps(out, indent=1))
    print('wrote', OUT)


if __name__ == '__main__':
    main()
