"""What a screened decision costs when persistence is estimated (exploratory simulation; reads no market data).

Records: two-group economies at rates 0.6 -/+ D/sqrt(3), kappa w = 0.12 each, a = 0.2, unit Gaussian news, 20,000 dates after
2,000 discarded, widths D = 0.2, 0.1, 0.05, 0.025 with equal weight. Three estimates of the budget after half retention
from the same record: S12 (the sum of twelve least-squares coefficients) with the true a; S12 with the fitted a; the
joint two-group fit. This is the design of paired.py, whose saved counts run "archived" must reproduce.

Policies at ceiling s: an estimate more than `band` below s retains 1/2, more than `band` above s retains 1/3, otherwise (or on
a failed fit) it defers, pays `delay` and retains 1/3. Comparison policies: always 1/2, always 1/3.
  Loss = (1 - theta)(S - a) + breach * 1{a + theta (S - a) > s} + delay * 1{defer}.

Fixed in this file before the sensitivity run (12 December 2026):
  primary comparison  S12 with fitted a minus always 1/2, at ceiling 0.51, breach 0.25, delay 0.01, band 0.02, a = 0.2;
  sensitivity grid    ceilings 0.49, 0.51, 0.53; delay 0, 0.01, 0.05; breach 0.10, 0.25, 0.50; band 0, 0.01, 0.02, 0.04; true
                      a = 0.1, 0.2, 0.3 (the ceilings move with the truth: s + (a - 0.2)/2); and "known a" wrong by -0.05, +0.05;
  every cell is saved, favourable or not. Costs applied to the same draws are dependent.
Runs: "archived" (seed family 20261212, 200 per width), "second" (73219, 400 per width), "grid" (81212, 200 per width and a).
No run is a market test, and the screen has no coverage guarantee.

Writes deferral.json and deferral_draws.csv (one line per draw). --check recomputes the tables from the saved draws;
--analyse rewrites the tables from them;
--replay N also regenerates the first N draws of every width of the archived run. Use OPENBLAS_NUM_THREADS=1.
"""
import csv
import io
import json
import math
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
OUT, DRAWS = HERE / 'deferral.json', HERE / 'deferral_draws.csv'
WIDTHS = (0.2, 0.1, 0.05, 0.025)
CEILINGS = (0.49, 0.51, 0.53)
RULES = ('S12_known_a', 'S12_fitted_a', 'joint_fit')
DELAY, BREACH, BAND = 0.01, 0.25, 0.02
FIELDS = ['run', 'seed', 'a', 'width', 'draw', 'S12', 'a_fitted', 'S_fitted', 'status', 'fit_cost']
STARTS = ((.1, .1, .1, .45, .7), (.2, .2, .05, .55, .65), (.0, .05, .2, .4, .6))
LOW, HIGH = [0, 0, 0, .3, .3], [.99, 2, 2, .9, .9]


def truth(a, width):
    r = .6 + width * np.array([-1, 1]) / math.sqrt(3)
    return r, a + float(np.sum(.12 / (1 - r)))


def fit(ph):
    """Two-group fit to the first five coefficients: (a, S, cost, status). Never raises: a failure is a status."""
    from scipy.optimize import least_squares
    if not np.isfinite(ph).all():
        return math.nan, math.nan, math.nan, 'coefficients not finite'

    def residual(p):
        u = p[3:]
        return np.array([(p[0] if j == 0 else 0) + p[1] * u[0] ** j + p[2] * u[1] ** j for j in range(5)]) - ph[:5]
    try:
        best = min((least_squares(residual, x0, bounds=(LOW, HIGH), xtol=1e-14, ftol=1e-14, gtol=1e-14) for x0 in STARTS),
                   key=lambda f: f.cost)
    except (ValueError, np.linalg.LinAlgError) as ex:
        return math.nan, math.nan, math.nan, f'solver: {type(ex).__name__}'
    p = best.x
    return float(p[0]), float(p[0] + sum(p[1:3] / (1 - p[3:]))), float(best.cost), 'ok' if best.success else 'not converged'


def long_regression(x, lags=12):
    X = np.column_stack([x[lags - 1 - j:len(x) - 1 - j] for j in range(lags)])
    ph, _, rank, _ = np.linalg.lstsq(X, x[lags:], rcond=None)
    return ph if rank == lags else np.full(lags, np.nan)


def simulate(run, seed, a, per_width, only=None):
    from scipy.signal import lfilter
    for width in WIDTHS:
        r, _ = truth(a, width)
        c = np.array([.12, .12])
        num = np.convolve([1, -r[0]], [1, -r[1]])
        den = np.convolve([1, -a], num)
        den[1:3] -= c[0] * np.array([1, -r[1]]) + c[1] * np.array([1, -r[0]])
        key = [seed, int(width * 1e4)] + ([] if a == 0.2 else [int(round(a * 1000))])
        g = np.random.default_rng(key)
        for draw in range(per_width if only is None else min(only, per_width)):
            x = lfilter(num, den, g.standard_normal(22000))[2000:]
            ph = long_regression(x)
            af, Sf, cost, status = fit(ph)
            yield dict(run=run, seed=seed, a=a, width=width, draw=draw, S12=float(ph.sum()), a_fitted=af, S_fitted=Sf,
                       status=status, fit_cost=cost)


def estimates(rows, a_used=None):
    """Post-cut budgets at half retention: array (draws, 3); NaN where the estimate is missing."""
    a = np.array([r['a'] for r in rows]) if a_used is None else a_used
    S12, af, Sf = (np.array([r[k] for r in rows], float) for k in ('S12', 'a_fitted', 'S_fitted'))
    bad = np.array([r['status'] != 'ok' for r in rows])
    out = np.column_stack([.5 * (S12 + a), .5 * (S12 + af), .5 * (Sf + af)])
    out[bad, 1:] = np.nan
    return out


def world(rows):
    S = np.array([truth(r['a'], r['width'])[1] for r in rows])
    return S, np.array([r['a'] for r in rows]), np.array([r['width'] for r in rows])


def loss(theta, S, a, ceiling, breach):
    return (1 - theta) * (S - a) + breach * (a + theta * (S - a) > ceiling)


def decide(est, ceiling, band):
    """1/2, 1/3 or NaN (defer). Half only strictly below ceiling - band, one third only strictly above ceiling + band.

    An estimate inside the closed band, at its edge, or missing (NaN, infinite) defers. Differences within eight machine
    epsilons of an edge, at unit scale, count as the edge: 0.49 and 0.53 are on the edges of 0.51 -/+ 0.02, and the plain
    subtraction puts both just outside. The multiplier is a convention. It applies to estimates only, not to the breach
    of the true budget in loss(). No archived decision changes with it (deferral_designs.py checks this).
    """
    tol = 8 * np.finfo(float).eps * np.maximum(np.maximum(1.0, np.abs(ceiling)), abs(band))
    est = np.asarray(est, float)
    valid = np.isfinite(est)
    gap = np.where(valid, est, 0.0) - ceiling
    act = np.full(est.shape, np.nan)
    act[valid & (gap < -band - tol)] = 1 / 2
    act[valid & (gap > band + tol)] = 1 / 3
    return act


def stratified(x, width):
    """Mean with equal weight on the widths, and its standard error from the within-width variances."""
    g = [x[width == d] for d in WIDTHS]
    return float(np.mean([v.mean() for v in g])), float(math.sqrt(sum(v.var(ddof=1) / len(v) for v in g)) / len(g))


def table(rows, ceilings=CEILINGS, delay=DELAY, breach=BREACH, band=BAND, a_used=None, detail=True):
    S, a, width = world(rows)
    est = estimates(rows, a_used)
    out = []
    for s in ceilings:
        sv = s + (a - 0.2) / 2
        always = {'always_half': loss(1 / 2, S, a, sv, breach), 'always_third': loss(1 / 3, S, a, sv, breach)}
        row = dict(ceiling=s, **{k: float(np.mean([v[width == d].mean() for d in WIDTHS])) for k, v in always.items()})
        for j, rule in enumerate(RULES):
            act = decide(est[:, j], sv, band)
            defer = np.isnan(act)
            theta = np.where(defer, 1 / 3, act)
            cost = loss(theta, S, a, sv, breach) + delay * defer
            compliant = a + (S - a) / 2 <= sv
            false_ok = (act == 1 / 2) & ~compliant
            false_breach = (act == 1 / 3) & compliant
            issued = int((~defer).sum())
            wrong = int((false_ok | false_breach).sum())
            m, _ = stratified(cost, width)
            gap = {}
            for k, v in always.items():
                gap[k] = dict(zip(('difference', 'se'), stratified(cost - v, width)))
            row[rule] = dict(mean_loss=m, against=gap)
            if detail:
                row[rule].update(false_compliance=int(false_ok.sum()), false_breach=int(false_breach.sum()), deferred=int(defer.sum()),
                                 issued=issued, wrong_share_of_all=wrong / len(rows), wrong_share_of_issued=wrong / issued if issued else None,
                                 failed_fits=int(sum(r['status'] != 'ok' for r in rows)) if j else 0,
                                 by_width={str(d): float((cost - always['always_half'])[width == d].mean()) for d in WIDTHS})
        out.append(row)
    return out


def matched(rows):
    """The six cells of the appendix table: ceilings 0.02 below and above each record's true budget after half retention."""
    S, a, width = world(rows)
    err = estimates(rows) - ((S + a) / 2)[:, None]
    cells = []
    for gap, name in ((-.02, 'lower'), (.02, 'higher')):
        for j, rule in enumerate(RULES):
            diff = err[:, j] - gap
            wrong, defer = diff * gap > 0, ~(np.abs(diff) > .02)
            released = wrong & ~defer
            issued = int((~defer).sum())
            cells.append(dict(rule=rule, ceiling=name, wrong=int(wrong.sum()), deferred=int(defer.sum()), wrong_released=int(released.sum()),
                              issued=issued, share_of_all=released.sum() / len(rows), share_of_issued=released.sum() / issued if issued else None,
                              by_width={str(d): [int(x[width == d].sum()) for x in (wrong, defer, released)] for d in WIDTHS}))
    return dict(large_errors=[int((np.abs(err[:, j]) > .02).sum()) for j in range(3)], cells=cells)


def grid(rows):
    cells = []
    for a in (0.1, 0.2, 0.3):
        sub = [r for r in rows if r['a'] == a]
        for delay in (0, 0.01, 0.05):
            for breach in (0.10, 0.25, 0.50):
                for band in (0, 0.01, 0.02, 0.04):
                    for row in table(sub, delay=delay, breach=breach, band=band, detail=False):
                        best = min(row['always_half'], row['always_third'])
                        cells.append(dict(a=a, delay=delay, breach=breach, band=band, ceiling=row['ceiling'], always_half=row['always_half'],
                                          always_third=row['always_third'], **{k: row[k]['mean_loss'] for k in RULES},
                                          fitted_minus_best_fixed=row['S12_fitted_a']['mean_loss'] - best,
                                          fitted_minus_half=row['S12_fitted_a']['against']['always_half']['difference'],
                                          se=row['S12_fitted_a']['against']['always_half']['se']))
    wrong_a = []
    sub = [r for r in rows if r['a'] == 0.2]
    for shift in (-0.05, 0.05):
        for row in table(sub, a_used=np.full(len(sub), 0.2 + shift), detail=True):
            wrong_a.append(dict(shift=shift, ceiling=row['ceiling'], mean_loss=row['S12_known_a']['mean_loss'], always_half=row['always_half'],
                                always_third=row['always_third'], false_compliance=row['S12_known_a']['false_compliance'],
                                false_breach=row['S12_known_a']['false_breach'], deferred=row['S12_known_a']['deferred']))
    n = len(cells)
    # A fixed action that is best at one ceiling needs to know the side of the ceiling. Averaged over the three ceilings
    # (added after the first run was read; not the primary comparison):
    groups = {}
    for c in cells:
        groups.setdefault((c['a'], c['delay'], c['breach'], c['band']), []).append(c)
    mean = {k: {x: sum(c[x] for c in v) / len(v) for x in (*RULES, 'always_half', 'always_third')} for k, v in groups.items()}
    averaged = dict(number=len(mean), beats_both={k: sum(m[k] < min(m['always_half'], m['always_third']) for m in mean.values()) for k in RULES})
    summary = {k: sum(c[k] < min(c['always_half'], c['always_third']) for c in cells) for k in RULES}
    return dict(cells=cells, number_of_cells=n, cells_where_the_rule_beats_both_fixed_actions=summary,
                averaged_over_ceilings=averaged, known_a_wrong=wrong_a)


def failure_cases():
    """Forced failures take the stated fallback: defer, pay the delay, retain one third."""
    base = dict(run='forced', seed=0, a=0.2, width=0.2, draw=0, S12=0.8, a_fitted=0.2, S_fitted=0.8, status='ok', fit_cost=0.0)
    af, Sf, _, st = fit(np.full(12, np.nan))
    assert math.isnan(af) and math.isnan(Sf) and st == 'coefficients not finite'
    assert np.isnan(long_regression(np.ones(500))).all()                # a constant record: the regression is singular
    rows = [dict(base, width=d, draw=k, status='not converged') for d in WIDTHS for k in range(2)]
    t = table(rows)[0]
    S, a, _ = world(rows)
    assert t['S12_fitted_a']['deferred'] == 8 and t['S12_fitted_a']['wrong_share_of_issued'] is None
    assert math.isclose(t['S12_fitted_a']['mean_loss'], float(np.mean(loss(1 / 3, S, a, .49, BREACH))) + DELAY)
    edge = np.array([.48999, .49, .51, .53, .53001, np.nan, np.inf, -np.inf])
    np.testing.assert_allclose(decide(edge, .51, .02), [.5, np.nan, np.nan, np.nan, 1 / 3, np.nan, np.nan, np.nan], equal_nan=True)
    assert np.isnan(decide(np.array([.51]), .51, 0.0)[0])               # equality defers without a band as well
    return 'non-finite coefficients, singular regression and failed fits defer and pay the delay'


def average(t):
    return {k: sum(r[k]['mean_loss'] if k in RULES else r[k] for r in t) / len(t) for k in (*RULES, 'always_half', 'always_third')}


def analyse(rows):
    by = {run: [r for r in rows if r['run'] == run] for run in ('archived', 'second', 'grid')}
    return dict(matched=matched(by['archived']), archived=table(by['archived']), second=table(by['second']),
                average_over_ceilings={run: average(table(by[run])) for run in ('archived', 'second')}, sensitivity=grid(by['grid']),
                status={run: {s: sum(r['status'] == s for r in v) for s in sorted({r['status'] for r in v})} for run, v in by.items()},
                draws={run: len(v) for run, v in by.items()}, failure_cases=failure_cases())


def load():
    rows = list(csv.DictReader(io.StringIO(DRAWS.read_text())))
    assert rows and list(rows[0]) == FIELDS
    return [dict(run=r['run'], seed=int(r['seed']), draw=int(r['draw']), status=r['status'],
                 **{k: float(r[k]) for k in ('a', 'width', 'S12', 'a_fitted', 'S_fitted', 'fit_cost')}) for r in rows]


def main():
    from purchase import same
    if '--check' in sys.argv or '--replay' in sys.argv:
        rows = load()
        same(json.loads(json.dumps(analyse(rows))), json.loads(OUT.read_text()))
        if '--replay' in sys.argv:
            n = int(sys.argv[sys.argv.index('--replay') + 1])
            saved = {(r['width'], r['draw']): r for r in rows if r['run'] == 'archived'}
            worst = 0.0
            for r in simulate('archived', 20261212, 0.2, 200, only=n):
                s = saved[r['width'], r['draw']]
                assert math.isclose(r['S12'], s['S12'], abs_tol=1e-9), (r, s)
                worst = max(worst, abs(r['S_fitted'] - s['S_fitted']), abs(r['a_fitted'] - s['a_fitted']))
            print(f'replayed {n} draws per width; largest change of a fitted value {worst:.1e} (depends on the solver)')
        print('deferral.json: every table reproduced from the saved draws')
        return
    if '--analyse' in sys.argv:
        OUT.write_text(json.dumps(analyse(load()), indent=1) + '\n')
        return
    rows = list(simulate('archived', 20261212, 0.2, 200)) + list(simulate('second', 73219, 0.2, 400))
    for a in (0.1, 0.2, 0.3):
        rows += list(simulate('grid', 81212, a, 200))
    buf = io.StringIO()
    w = csv.DictWriter(buf, FIELDS, lineterminator='\n')
    w.writeheader()
    w.writerows([{k: repr(v) if isinstance(v, float) else v for k, v in r.items()} for r in rows])
    DRAWS.write_text(buf.getvalue())
    out = analyse(load())
    OUT.write_text(json.dumps(out, indent=1) + '\n')
    brief = {k: v for k, v in out.items() if k != 'sensitivity'}
    print(json.dumps(brief, indent=1))
    print(json.dumps({k: v for k, v in out['sensitivity'].items() if k != 'cells'}, indent=1))


if __name__ == '__main__':
    main()
