"""Printed numbers of the decision exhibits against the saved results in this folder, in the named and anonymous editions.

Checked: the fee table, the one-history table and the text numbers of the main section on verified reports; the deferral
table of the main text; the matched comparison (both tables) and the deferral tables of the Technical Appendix; the
cutoff counts; the lag-depth table of the supplement. The printed table rows are parsed and compared cell by cell with
the saved values, so a deleted row, a swapped column or a changed digit fails (test_corruption.py tries each).
The text is generated from the same files by plan16_1212.py; this check does not use that module.

Usage: python validation/paper1/decision_revision/check_print.py
"""
import json
import math
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PAPER = ROOT / 'ceiling_suite/papers/paper1_jedc_short'


def load(name, folder=HERE):
    return json.loads((folder / name).read_text())


def table(text, label):
    """Cells of the body rows of the tabular that carries the label."""
    i = text.index(r'\label{%s}' % label)
    a = text.rindex(r'\begin{table}', 0, i)
    t = text[a:text.index(r'\end{table}', i)]
    body = t[t.index(r'\midrule') + 8:t.index(r'\bottomrule')]
    return [[c.strip() for c in row.split('&')] for row in re.split(r'\\\\', body) if row.strip()]


def number(cell):
    """Value and unit in the last place of the first number of a cell; $a \\times 10^b$ is understood."""
    c = cell.replace('{,}', '').replace('$', '').replace(r'\%', '')
    m = re.search(r'([-+]?)(\d+(?:\.(\d+))?)(?:\s*\\times\s*10\^\{?(-?\d+)\}?)?', c)
    if not m:
        raise AssertionError(f'no number in {cell!r}')
    if re.fullmatch(r'\s*10\^\{?\d+\}?\s*', c):
        return 10.0 ** int(re.search(r'\^\{?(\d+)', c).group(1)), 0.0
    e = int(m.group(4) or 0)
    return float(m.group(1) + m.group(2)) * 10 ** e, 10.0 ** (e - len(m.group(3) or ''))


def close(cell, value, how='round', what=''):
    x, ulp = number(cell)
    slack = 1e-9 * max(1.0, abs(value))
    ok = {'round': abs(x - value) <= ulp / 2 + slack, 'up': -slack <= x - value <= ulp + slack,
          'down': -slack <= value - x <= ulp + slack}[how]
    assert ok, f'{what}: printed {cell}, saved {value} ({how})'


def rows_equal(rows, n, what):
    assert len(rows) == n, f'{what}: {len(rows)} rows, expected {n}'


def once(text, piece, what):
    assert text.count(piece) == 1, f'{what}: expected once, found {text.count(piece)}: {piece}'


def check_main(t):
    r, sh, d, roots = load('purchase.json'), load('same_history.json'), load('deferral.json'), load('targets_and_roots.json')
    rows = table(t, 'tab:fee')
    rows_equal(rows, len(r['contracts']), 'fee table')
    for row, x in zip(rows, r['contracts']):
        n, ulp = number(row[0])
        assert abs(n - x['price_responses']) <= ulp / 2 + 1e-6, (row[0], x['price_responses'])
        close(row[1], x['risk_P'], what='risk with prices')
        close(row[2], x['keep_P_add_V'], what='prices kept')
        if row[3] == 'none':
            assert abs(x['replace_P']) < 5e-7
        else:
            close(row[3], x['replace_P'], what='prices given up')
    head = t[t.rindex(r'\begin{table}', 0, t.index(r'\label{tab:fee}')):]
    assert re.search(r'Price responses & Risk with prices alone & Prices kept, reports added & Prices given up for reports', head)
    m = r['at_one_million']
    for piece in (f"giving up the prices loses ${-m['net_replace']:.6f}$", f"adding the reports to them gains ${m['net_keep']:.6f}$",
                  f"buys with probability ${m['optional']['purchase_probability']:.2f}$ and gains ${m['optional']['net_gain']:.6f}$",
                  f"the reports add ${next(x for x in m['correlation'] if x['correlation'] == .5)['keep_P_add_V']:.4f}$"):
        once(t, piece, 'text on contracts')
    rows = table(t, 'tab:history')
    rows_equal(rows, len(sh['rows']), 'history table')
    for row, x in zip(rows, sh['rows']):
        assert number(row[0])[0] == x['tau']
        close(row[1], x['affinity'], what='affinity')
        close(row[2], x['joint_risk_at_most'], 'up', 'joint risk')
        close(row[3], x['gross_gain_at_least'], 'down', 'value')
        net = x['gross_gain_at_least'] - .003
        assert ('not settled' in row[4]) == (net <= 0), row
        if net > 0:
            close(row[4], net, 'down', 'net gain')
    rows = table(t, 'tab:deferral')
    rows_equal(rows, 3, 'deferral table')
    for row, x in zip(rows, d['archived']):
        assert number(row[0])[0] == x['ceiling']
        values = [x['always_half'], x['always_third']] + [x[k]['mean_loss'] for k in ('S12_known_a', 'S12_fitted_a', 'joint_fit')]
        rows_equal(row[1:], 5, 'deferral columns')
        for c, v in zip(row[1:], values):
            close(c, v, what='mean loss')
    counts = [x['resets_for_5_percent'] for x in roots['cutoff']]
    once(t, ', '.join(f'${c}$' for c in counts[:-1]) + f" and ${counts[-1]:,}$".replace(',', '{,}') + ' tagged resets', 'cutoff counts')


def check_appendix(t):
    d = load('deferral.json')
    cells = {(c['rule'], c['ceiling']): c for c in d['matched']['cells']}
    order = ('S12_known_a', 'S12_fitted_a', 'joint_fit')
    # the first table of the matched comparison, from the saved output of paired.py
    part = t[t.index(r'\paragraph{A matched comparison near'):t.index(r'\paragraph{Every decision counted')]
    saved = (HERE / 'paired.txt').read_text()

    def total(pattern, column):
        found = re.findall(pattern + r'\s*\[([^\]]*)\]', saved)
        assert len(found) == 4, (pattern, found)
        return sum(int(x.split()[column]) for x in found)
    for column, name in enumerate(('$S_{12}$, true $a$', '$S_{12}$, fitted $a$', 'Joint fit')):
        row = next(line for line in part.splitlines() if line.startswith(name))
        printed = [int(x) for x in re.findall(r'&\s*(\d+)', row)]
        expected = [total(r'\|error\|>\.02', column)]
        for side in ('-0.02', '0.02'):
            line = 'ceiling minus truth ' + re.escape(side)
            expected += [total(line + ' wrong', column), total(line + r' wrong \[[^\]]*\] defer', column),
                         total(line + r' wrong \[[^\]]*\] defer \[[^\]]*\] wrong and released', column)]
        assert printed == expected, (name, printed, expected)
        c = [cells[order[column], s] for s in ('lower', 'higher')]   # the new run of the same design
        assert expected == [d['matched']['large_errors'][column]] + [x[k] for x in c for k in ('wrong', 'deferred', 'wrong_released')]
    rows = table(t, 'tab:denominators')
    rows_equal(rows, 6, 'denominators')
    for row, (rule, side) in zip(rows, [(r, s) for r in order for s in ('lower', 'higher')]):
        c = cells[rule, side]
        assert row[1] == side and [int(x) for x in row[2:6]] == [c[k] for k in ('wrong', 'deferred', 'wrong_released', 'issued')], row
        close(row[6], 100 * c['share_of_all'], what='share of all')
        close(row[7], 100 * c['share_of_issued'], what='share of issued')
    rows = table(t, 'tab:deferraldetail')
    rows_equal(rows, 6, 'deferral detail')
    for row, x in zip(rows, d['archived'] + d['second']):
        f = x['S12_fitted_a']
        assert number(row[1])[0] == x['ceiling'] and [int(v) for v in row[2:6]] == [f[k] for k in ('false_compliance', 'false_breach', 'deferred', 'issued')], row
        for c, v in zip(row[6:9], (f['mean_loss'], x['always_half'], x['always_third'])):
            close(c, v, what='mean loss')
        close(row[9], f['against']['always_half']['difference'], what='difference')
        close(row[9][row[9].index('('):], f['against']['always_half']['se'], what='standard error')


def check_supplement(t):
    arms = load('feasible_lag_choice_1212_results.json', ROOT / 'ceiling_suite/p1_theory')['rows']
    rows = table(t, 'tab:lagdepth')
    rows_equal(rows, 4, 'lag depths')
    for row, x in zip(rows, arms[1:]):
        n = number(row[0])[0] * (1e6 if 'million' in row[0] else 1)
        assert n == x['T']
        for c, k in zip(row[1:], ('oracle', 'sharp', 'simple')):
            a = x['arms'][k]
            depth, share, med = (number(v)[0] for v in re.split(r'[:](?=\s)|,(?=\s)', c))
            assert depth == a['Lprime'] and math.isclose(share, a['n_no_fallback'] / 2) and abs(med - a['median_with_fallback']) <= 5e-4 + 1e-9, (c, k)
    sh = load('same_history.json')
    rows = table(t, 'tab:historyfees')
    rows_equal(rows, len(sh['net_gain_at_least']), 'fees on one history')
    for row, x in zip(rows, sh['net_gain_at_least']):
        assert number(row[0])[0] == x['fee']
        for c, v in zip(row[1:], x['by_noise']):
            if v > 0:
                close(c, v, 'down', 'net gain')
            else:
                assert c == '---', (c, v)


def run(folder=PAPER, tails=('', '_anon')):
    for tail in tails:
        check_main((folder / f'Paper1_JEDC_main{tail}.tex').read_text())
        check_supplement((folder / f'Paper1_JEDC_online_supplement{tail}.tex').read_text())
        check_appendix((folder / f'Paper1_Technical_Appendix{tail}.tex').read_text())


if __name__ == '__main__':
    run()
    print('decision exhibits: every printed row equals its saved value in both editions')
