"""Two ceiling designs and two simpler rules for the deferral exercise (post hoc; saved draws only, nothing simulated).

deferral.py varies the true persistence a with ceilings that move with it: s = s0 + (a - 0.20)/2 for s0 = 0.49, 0.51, 0.53
(the "shifted" design; its 324 cells are in deferral.json and stay unchanged). Here the same 2,400 grid draws are also
evaluated at s = s0 for every a (the "fixed" design). The supervisor sees the applied ceiling; the true a only sets the
scenario and the loss. Decisions and breaches both use the applied ceiling.

Comparison rules, chosen after the first results had been read:
  immediate     the action of the screened rule with fitted a, and one third at once where that rule would wait;
  ceiling_only  one third if the applied ceiling is below 0.50 and one half otherwise; it uses no record.
No information arrives during the wait, so mean loss with delay minus mean loss without it is the delay cost times the
share of deferrals. Paired standard errors use the variances within widths, the four widths having equal weight; for a
mean over ceilings the difference is averaged within each record first. They leave out that the rules were chosen late.

Writes deferral_designs.csv (648 rows, full precision, one key per row) and deferral_designs.json (the tables and counts the
paper prints). --check recomputes both.
"""
import csv
import io
import json
import math
import sys
from pathlib import Path

import numpy as np

import deferral as D
from purchase import same

HERE = Path(__file__).resolve().parent
CSV, OUT = HERE / 'deferral_designs.csv', HERE / 'deferral_designs.json'
PUBLIC = 0.50
RULES = ('always_half', 'always_third', *D.RULES, 'immediate', 'ceiling_only')
KEY = ('design', 'a', 'base_ceiling', 'delay', 'breach', 'band')
FIELDS = (*KEY, 'applied_ceiling', 'draws', *RULES, 'deferred', 'failed_fits', 'false_compliance', 'false_breach', 'fitted_minus_half',
          'fitted_minus_half_se', 'fitted_minus_ceiling_only', 'fitted_minus_ceiling_only_se')


def applied(design, base, a):
    return base + (a - 0.20) / 2 if design == 'shifted' else base


def losses(rows, ceiling, delay, breach, band):
    """Loss of every rule on every record (columns in the order of RULES), and what the fitted rule did."""
    S, a, width = D.world(rows)
    est = D.estimates(rows)
    half, third = D.loss(1 / 2, S, a, ceiling, breach), D.loss(1 / 3, S, a, ceiling, breach)
    out, act = [half, third], None
    for j, rule in enumerate(D.RULES):
        x = D.decide(est[:, j], ceiling, band)
        wait = np.isnan(x)
        now = np.where(np.nan_to_num(x, nan=1 / 3) == 1 / 2, half, third)
        out.append(now + delay * wait)
        if rule == 'S12_fitted_a':
            act, immediate = x, now
    out += [immediate, third if ceiling < PUBLIC else half]
    ok = a + (S - a) / 2 <= ceiling
    return np.column_stack(out), dict(width=width, act=act, deferred=int(np.isnan(act).sum()), failed=int(sum(r['status'] != 'ok' for r in rows)),
                                      false_compliance=int(((act == 1 / 2) & ~ok).sum()), false_breach=int(((act == 1 / 3) & ok).sum()))


def plain_decide(est, ceiling, band):
    """The comparison without the rounding guard, as the code stood when the archived results were written."""
    with np.errstate(invalid='ignore'):
        return np.where(est - ceiling < -band, 1 / 2, np.where(est - ceiling > band, 1 / 3, np.nan))


def cells(rows):
    """648 rows: each design on the same grid draws."""
    by = {a: [r for r in rows if r['run'] == 'grid' and r['a'] == a] for a in (0.1, 0.2, 0.3)}
    archived = {(c['a'], c['ceiling'], c['delay'], c['breach'], c['band']): c for c in json.loads(D.OUT.read_text())['sensitivity']['cells']}
    out, guard = [], 0
    for design in ('shifted', 'fixed'):
        for a, sub in by.items():
            for delay in (0, 0.01, 0.05):
                for breach in (0.10, 0.25, 0.50):
                    for band in (0, 0.01, 0.02, 0.04):
                        for base in D.CEILINGS:
                            s = applied(design, base, a)
                            L, w = losses(sub, s, delay, breach, band)
                            est = D.estimates(sub)
                            guard += int((np.nan_to_num(D.decide(est, s, band)) != np.nan_to_num(plain_decide(est, s, band))).sum())
                            m = dict(zip(RULES, map(float, L.mean(axis=0))))
                            assert abs(m['S12_fitted_a'] - m['immediate'] - delay * w['deferred'] / len(sub)) < 1e-12
                            if design == 'shifted':
                                old = archived[a, base, delay, breach, band]
                                assert all(abs(old[k] - m[k]) < 1e-12 for k in RULES[:5]), (a, base, delay, breach, band)
                            d1, d2 = L[:, 3] - L[:, 0], L[:, 3] - L[:, 6]
                            out.append(dict(design=design, a=a, base_ceiling=base, delay=delay, breach=breach, band=band, applied_ceiling=s, draws=len(sub),
                                            **m, deferred=w['deferred'], failed_fits=w['failed'], false_compliance=w['false_compliance'],
                                            false_breach=w['false_breach'], fitted_minus_half=D.stratified(d1, w['width'])[0],
                                            fitted_minus_half_se=D.stratified(d1, w['width'])[1], fitted_minus_ceiling_only=D.stratified(d2, w['width'])[0],
                                            fitted_minus_ceiling_only_se=D.stratified(d2, w['width'])[1]))
    assert len(out) == 648 == len({tuple(r[k] for k in KEY) for r in out})
    assert guard == 0, 'the rounding guard changed an archived decision'
    return out


def counts(table):
    out = {}
    for design in ('shifted', 'fixed'):
        t = [r for r in table if r['design'] == design]
        groups = {}
        for r in t:
            groups.setdefault(tuple(r[k] for k in KEY if k not in ('design', 'base_ceiling')), []).append(r)
        assert len(t) == 324 and len(groups) == 108 and all(sorted(r['base_ceiling'] for r in g) == list(D.CEILINGS) for g in groups.values())
        mean = [{k: sum(r[k] for r in g) / 3 for k in RULES} for g in groups.values()]

        def wins(rows, rule):
            return [r for r in rows if r[rule] < min(r['always_half'], r['always_third']) - 1e-12]
        out[design] = dict(cells=len(t), groups=len(groups), beats_both_fixed={k: len(wins(t, k)) for k in D.RULES},
                           persistence_in_winning_cells=sorted({r['a'] for r in wins(t, 'S12_fitted_a')}),
                           averaged_beats_both_fixed={k: len(wins(mean, k)) for k in D.RULES},
                           averaged_wins_that_also_beat_ceiling_only=sum(r['S12_fitted_a'] < r['ceiling_only'] - 1e-12 for r in wins(mean, 'S12_fitted_a')))
    a, b = ({tuple(r[k] for k in KEY[1:]): r for r in table if r['design'] == d} for d in ('shifted', 'fixed'))
    change = [abs(a[k]['S12_fitted_a'] - b[k]['S12_fitted_a']) for k in a]
    assert all(a[k][x] == b[k][x] for k in a if k[0] == 0.2 for x in RULES)     # the designs agree at a = 0.20
    out['fitted_mean_loss_changed_in'] = sum(x > 1e-12 for x in change)
    out['largest_change'] = max(change)
    return out


def main_comparison(rows):
    """The two baseline samples at the default costs: each ceiling, and the mean over the three ceilings."""
    out = {}
    for run in ('archived', 'second'):
        sub = [r for r in rows if r['run'] == run]
        per, table = [], []
        for s in D.CEILINGS:
            L, w = losses(sub, s, D.DELAY, D.BREACH, D.BAND)
            per.append(L)
            d, se = D.stratified(L[:, 3] - L[:, 6], w['width'])
            table.append(dict(ceiling=s, **dict(zip(RULES, map(float, L.mean(axis=0)))), deferred=w['deferred'], draws=len(sub),
                              saving_without_delay=D.DELAY * w['deferred'] / len(sub), fitted_minus_ceiling_only=d, se=se))
        avg = np.mean(per, axis=0)                                                 # first within each record
        d, se = D.stratified(avg[:, 3] - avg[:, 6], w['width'])
        out[run] = dict(by_ceiling=table, mean=dict(zip(RULES, map(float, avg.mean(axis=0)))), fitted_minus_ceiling_only=d, se=se)
    return out


def as_csv(table):
    buf = io.StringIO()
    w = csv.DictWriter(buf, FIELDS, lineterminator='\n')
    w.writeheader()
    w.writerows([{k: repr(v) if isinstance(v, float) else v for k, v in r.items()} for r in table])
    return buf.getvalue()


def check_csv(text, table):
    """The saved file has exactly the 648 keys, and every field of every row equals the recomputed one."""
    saved = list(csv.DictReader(io.StringIO(text)))
    assert saved and list(saved[0]) == list(FIELDS), 'columns'
    key = lambda r: tuple(r[k] if k == 'design' else float(r[k]) for k in KEY)  # noqa: E731
    old = {key(r): r for r in saved}
    assert len(saved) == len(old) == 648 and old.keys() == {key(r) for r in table}, 'keys'
    for r in table:
        o = old[key(r)]
        assert all(math.isclose(float(o[k]), r[k], rel_tol=1e-10, abs_tol=1e-14) for k in FIELDS if k != 'design'), r


def main():
    rows = D.load()
    table = cells(rows)
    result = json.loads(json.dumps(dict(rules=list(RULES), ceiling_rule_threshold=PUBLIC, counts=counts(table), samples=main_comparison(rows),
                                        rounding_guard_changes_archived_decisions=0)))
    if '--check' in sys.argv:
        same(result, json.loads(OUT.read_text()))
        check_csv(CSV.read_text(), table)
        print('deferral_designs: 648 cells and the two samples reproduced; the 324 archived cells unchanged')
        return
    CSV.write_text(as_csv(table))
    OUT.write_text(json.dumps(result, indent=1) + '\n')
    print(json.dumps(result, indent=1))


if __name__ == '__main__':
    main()
