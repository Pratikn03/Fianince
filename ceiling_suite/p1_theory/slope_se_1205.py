"""Standard errors of the fitted simulation slopes printed in the main text (blind panel of 5 December 2026, R4-013).

No simulation is run. The script reads the saved points of two earlier simulations and fits, for each printed slope,
the same least-squares line in logs that produced it, and adds the usual OLS standard error of the slope. With three or
four points per line these standard errors are rough; they are printed so that the reader sees how loose the fits are.

  passive_upper_check_results.json         Section 6.2: tap and weight errors against the spacing and the record length
  equilibrium_uniform_cut_check_results.json  Section 7.3: error of the post-cut budget against the record length

Writes slope_se_1205_results.json.
"""
import json
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent


def fit(x, y):
    """Slope of log y on log x, its OLS standard error and the number of points."""
    lx, ly = np.log(np.asarray(x, float)), np.log(np.asarray(y, float))
    X = np.column_stack([np.ones_like(lx), lx])
    b, *_ = np.linalg.lstsq(X, ly, rcond=None)
    r = ly - X @ b
    s2 = float(r @ r) / (len(lx) - 2)
    se = float(np.sqrt(s2 * np.linalg.inv(X.T @ X)[1, 1]))
    return {'slope': float(b[1]), 'se': se, 'points': len(lx)}


def main():
    p = json.loads((HERE / 'passive_upper_check_results.json').read_text())
    d, t = p['by_delta'], p['by_T']
    out = {'section_6_2': {
        'tap_vs_spacing': fit([r['delta'] for r in d], [r['median_tap_err'] for r in d]),
        'tap_vs_T': fit([r['T'] for r in t], [r['median_tap_err'] for r in t]),
        'weight_vs_spacing': fit([r['delta'] for r in d], [r['median_err'] for r in d]),
        'weight_vs_T': fit([r['T'] for r in t], [r['median_err'] for r in t]),
    }}
    for k, saved in (('tap_vs_spacing', 'tap_slope_log_delta'), ('tap_vs_T', 'tap_slope_log_T'),
                     ('weight_vs_spacing', 'slope_log_delta'), ('weight_vs_T', 'slope_log_T')):
        assert abs(out['section_6_2'][k]['slope'] - p[saved]) < 1e-9, k   # the printed slopes are these fits
    e = json.loads((HERE / 'equilibrium_uniform_cut_check_results.json').read_text())
    sim = e['passive_estimator_simulation']
    out['section_7_3'] = {}
    for deta, saved in e['error_slope_in_logT'].items():
        rows = [r for r in sim if abs(r['deta'] - float(deta)) < 1e-12]
        f = fit([r['T'] for r in rows], [r['median_abs_error'] for r in rows])
        assert abs(f['slope'] - saved) < 1e-9, deta
        out['section_7_3'][deta] = f
    (HERE / 'slope_se_1205_results.json').write_text(json.dumps(out, indent=1) + '\n')
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
