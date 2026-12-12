"""The tag-to-price information ratio when the rule equations have AR(2) errors (post hoc, not registered).

The Technical Appendix (paragraph "AR(2)-error weak identification and exploratory spectral sensitivity") prints a
range of this ratio over the eight combinations of the two local minima of each class. The range was first printed in
commit 800988c6 without a script. This script was written on 11 December 2026 to reproduce it. It opens no market data:
it reads two saved files of development-period estimates (2013-2016),

  results/p1m_results.json                        price equation, rules and residual covariance (run "primary")
  results/p1_rule_residual_autocorr_1206.json     the two minima of each class's rule with AR(2) errors

How the computation was fixed. Two choices the appendix does not spell out (the spectrum of the price includes the class
flows' own noise; the residual covariance is rescaled by the ratio of the sums of squares) were settled by
matching the printed numbers: without the first the baseline is 4.65e5, with it 4.68e5, as printed. The script is
therefore a reconstruction that agrees with every printed digit, not the original code.

Computation, per stock-day:
  * prices: p1m_core.q1_price, the smallest Whittle rate to a population with a single memory (unchanged archived code);
  * tags: (1/2) E[d' Om^-1 d] with d_c = Phi_c(L) {w_c - W_c (1 - r_c L)/(1 - R L)} x_{t-1}, minimized over the common
    memory R and the weights W, with Phi_c(L) = 1 - phi1_c L - phi2_c L^2 the filter that whitens class c's rule errors.
    The expectation is an average over frequencies (Parseval) under the spectrum of x implied by the estimates;
  * Om: the saved residual covariance, each class's standard deviation rescaled by the ratio of its sums of squares.

Usage:
  python p1_ar2_ratio_1211.py            # write results/p1_ar2_ratio_1211.json
  python p1_ar2_ratio_1211.py --check    # recompute and compare with the saved file and the printed digits; write nothing
"""
import itertools
import json
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import p1m_core as pm  # noqa: E402

BASE = HERE / 'results' / 'p1m_results.json'
AR2 = HERE / 'results' / 'p1_rule_residual_autocorr_1206.json'
OUT = HERE / 'results' / 'p1_ar2_ratio_1211.json'
N_FREQ = 1 << 15
PRINTED = {'baseline': '4.68e+05', 'saved_baseline': '4.75e+05', 'ratio_min': '1.47e+03', 'ratio_max': '3.22e+06',
           'U_min': '0.00030', 'U_max': '0.00143'}
Z = np.exp(-2j * np.pi * np.arange(N_FREQ) / N_FREQ)


def tag_rate(th, om, sigma2, phi):
    """Divergence rate of the tagged record to the closest population with one memory common to the classes."""
    r, w, oi = th['r'], th['w'], np.linalg.inv(om)
    k = len(r)
    white = np.array([1 - p[0] * Z - p[1] * Z ** 2 for p in phi])
    noise = np.array([1 / ((1 - r[c] * Z) * white[c]) for c in range(k)])
    flow_noise = np.einsum('cf,ce,ef->f', np.conj(noise), om, noise).real
    f = (sigma2 + th['kappa'] ** 2 * flow_noise) / np.abs(pm.A_of(th, z=Z)) ** 2

    def mean(u, v):
        return np.mean(f * (np.conj(u) * v).real)

    def at(decay):
        g = [white[c] * (1 - r[c] * Z) / (1 - decay * Z) for c in range(k)]
        m = np.array([[oi[c, e] * mean(g[c], g[e]) for e in range(k)] for c in range(k)])
        b = np.array([sum(oi[c, e] * w[e] * mean(g[c], white[e]) for e in range(k)) for c in range(k)])
        c0 = sum(oi[c, e] * w[c] * w[e] * mean(white[c], white[e]) for c in range(k) for e in range(k))
        return 0.5 * float(c0 - b @ np.linalg.solve(m, b))

    grid = np.linspace(-0.98, 0.98, 99)
    vals = [at(x) for x in grid]
    j = int(np.argmin(vals))
    res = minimize_scalar(at, bounds=(grid[max(j - 1, 0)], grid[min(j + 1, len(grid) - 1)]), method='bounded',
                          options={'xatol': 1e-8})
    return float(min(res.fun, vals[j]))


def compute():
    run = json.loads(BASE.read_text())['runs']['primary']
    classes = json.loads(AR2.read_text())['classes']
    th = {'a': np.array(run['theta']['a']), 'kappa': run['theta']['kappa'], 'r': np.array(run['theta']['r']),
          'w': np.array(run['theta']['w']), 'delay': run['delay']}
    om = np.array(run['Q1']['residual_cov'])
    sigma2 = run['equations']['price']['sigma2']
    base_price = pm.q1_price(th)['rate']
    base = {'price_rate': base_price, 'tag_rate': tag_rate(th, om, sigma2, [(0.0, 0.0)] * 3)}
    base['ratio'] = base['tag_rate'] / base_price
    rows = []
    for combo in itertools.product(range(2), repeat=3):
        mins = [classes[c]['ar2_errors']['minima'][i] for c, i in zip(pm.CLASSES, combo)]
        t = dict(th, r=np.array([m['theta'][0] for m in mins]), w=np.array([m['theta'][1] for m in mins]))
        scale = np.sqrt([m['ssr_per_row'] / (1 - classes[c]['least_squares_rule']['R2'])
                         for m, c in zip(mins, pm.CLASSES)])
        stationary, root = pm.stationary(t)
        eff = pm.effects(t)
        price = pm.q1_price(t)['rate']
        tags = tag_rate(t, om * np.outer(scale, scale), sigma2, [m['theta'][2:] for m in mins])
        rows.append({'minimum_used': dict(zip(pm.CLASSES, combo)), 'stationary': stationary, 'min_root_modulus': root,
                     'U': eff['U'], 'S': eff['S'], 'price_rate': price, 'tag_rate': tags, 'ratio': tags / price})
    return {'spec': __doc__.split('\n\n')[0], 'status': 'post hoc, not registered; reconstruction of a printed range',
            'inputs': [BASE.name, AR2.name], 'baseline_saved_ratio': run['Q1']['information_ratio_tags_to_prices'],
            'baseline': base, 'combinations': rows,
            'range': {'ratio': [min(r['ratio'] for r in rows), max(r['ratio'] for r in rows)],
                      'U': [min(r['U'] for r in rows), max(r['U'] for r in rows)],
                      'min_root_modulus': min(r['min_root_modulus'] for r in rows),
                      'all_stationary': all(r['stationary'] for r in rows)}}


def printed(out):
    r = out['range']
    return {'baseline': f"{out['baseline']['ratio']:.2e}", 'saved_baseline': f"{out['baseline_saved_ratio']:.2e}",
            'ratio_min': f"{r['ratio'][0]:.2e}", 'ratio_max': f"{r['ratio'][1]:.2e}",
            'U_min': f"{r['U'][0]:.5f}", 'U_max': f"{r['U'][1]:.5f}"}


def main():
    out = compute()
    got = printed(out)
    same_print = got == PRINTED and out['range']['all_stationary'] and out['range']['min_root_modulus'] >= 1.027
    print(json.dumps(got), 'printed digits reproduced:', same_print)
    if '--check' in sys.argv:
        old = json.loads(OUT.read_text())
        pairs = [(out['baseline']['ratio'], old['baseline']['ratio'])]
        pairs += [(a['ratio'], b['ratio']) for a, b in zip(out['combinations'], old['combinations'])]
        # the price rate is the minimum of a very small number, so the comparison is to 1e-3, not to the last digit
        same = all(abs(a / b - 1) < 1e-3 for a, b in pairs)
        print('saved file reproduced:', same)
        raise SystemExit(0 if same and same_print else 1)
    OUT.write_text(json.dumps(out, indent=1) + '\n')
    raise SystemExit(0 if same_print else 1)


if __name__ == '__main__':
    main()
