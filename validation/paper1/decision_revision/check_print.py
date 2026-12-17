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


def check_main(t, supp=''):
    r, sh, d, roots = load('purchase.json'), load('same_history.json'), load('deferral.json'), load('targets_and_roots.json')
    t_fee = t if r'\label{tab:fee}' in t else supp
    rows = table(t_fee, 'tab:fee')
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
    head = t_fee[t_fee.rindex(r'\begin{table}', 0, t_fee.index(r'\label{tab:fee}')):]
    assert re.search(r'Price responses & Risk with prices alone & Prices kept, reports added & Prices given up for reports', head)
    m = r['at_one_million']
    for piece in (f"giving up the prices yields a net loss of ${-m['net_replace']:.6f}$", f"adding the reports to them yields a net gain of ${m['net_keep']:.6f}$",
                  f"buys with probability ${m['optional']['purchase_probability']:.2f}$ and gains ${m['optional']['net_gain']:.6f}$",
                  f"the reports add ${next(x for x in m['correlation'] if x['correlation'] == .5)['keep_P_add_V']:.4f}$"):
        once(t, piece, 'text on contracts')
    t_hist = t if r'\label{tab:history}' in t else supp
    rows = table(t_hist, 'tab:history')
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
    if rows and rows[0][0].startswith('Always one half'):
        nd = load('results_nonoracle_deferral.json', ROOT / 'elevated_adaptive_ai/scripts')
        s_in = nd['splits']['in_dist_a02']['rules']
        s_a01 = nd['splits']['shift_a01']['rules']
        s_a03 = nd['splits']['shift_a03']['rules']
        s_sh = nd['splits']['shift_pooled']['rules']
        expected_rows = [
            ('Always one half', 'always_half'),
            ('Always one third', 'always_third'),
            ('Ceiling-only', 'ceiling_calibrated'),
            ('Known $a$ (fixed', 'known_a_band002'),
            ('Known $a$ (calibrated', 'known_a_calibrated'),
            ('Fitted $a$ (fixed', 'fitted_a_band002'),
            ('Fitted $a$ (calibrated', 'fitted_a_calibrated'),
        ]
        for row, (prefix, key) in zip(rows, expected_rows):
            assert row[0].startswith(prefix), (row[0], prefix)
            close(row[1], s_in[key]['mean'], what=f'{prefix} in-dist')
            close(row[2], s_a01[key]['mean'], what=f'{prefix} shift a=0.10')
            close(row[3], s_a03[key]['mean'], what=f'{prefix} shift a=0.30')
            close(row[4], s_sh[key]['mean'], what=f'{prefix} shift pooled')
    else:
        rows_equal(rows, 3, 'deferral table')
        for row, x in zip(rows, d['archived']):
            assert number(row[0])[0] == x['ceiling']
            values = [x['always_half'], x['always_third']] + [x[k]['mean_loss'] for k in ('S12_known_a', 'S12_fitted_a', 'joint_fit')]
            rows_equal(row[1:], 5, 'deferral columns')
            for c, v in zip(row[1:], values):
                close(c, v, what='mean loss')
        s2 = load('deferral_designs.json')['samples']
        once(t, f"on every deferral: ${s2['archived']['by_ceiling'][1]['saving_without_delay']:.4f}$ on average", 'saving without the wait')
        once(t, f"uses no record at all and costs ${s2['second']['mean']['ceiling_only']:.3f}$", 'ceiling-only rule')
        once(t, f"against ${s2['second']['mean']['S12_fitted_a']:.3f}$ for the rule with estimated $a$ and ${s2['second']['mean']['immediate']:.3f}$ without its wait", 'fitted rule')
    # part (v) of the proposition is a statement about a common best action, not about the signed densities
    assert 'weighted density is then zero' not in t + supp, 'the withdrawn argument for part (v) is back'
    once(t + supp, r'In either case the constant rule attains the smaller loss in each market.', 'proof of part (v)')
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


    D = load('deferral_designs.json')
    c, s2 = D['counts'], D['samples']
    rows = table(t, 'tab:simplerules')
    rows_equal(rows, 5, 'simple rules')
    for row, k in zip(rows, ('always_half', 'always_third', 'S12_fitted_a', 'immediate', 'ceiling_only')):
        values = [x[k] for x in s2['second']['by_ceiling']] + [s2['second']['mean'][k], s2['archived']['mean'][k]]
        rows_equal(row[1:], 5, 'simple rule columns')
        for cell, v in zip(row[1:], values):
            close(cell, v, what=k)
    once(t, r'$\bar s = \bar s_0 + (a - 0.20)/2$ for each base ceiling', 'the shift')
    once(t, f"mean loss changes in ${c['fitted_mean_loss_changed_in']}$ of ${c['shifted']['cells']}$ cells, by up to ${c['largest_change']:.2f}$", 'changed cells')
    for d in ('shifted', 'fixed'):
        assert c[d]['persistence_in_winning_cells'] == [0.2] and c[d]['averaged_wins_that_also_beat_ceiling_only'] == 0
        once(t, f"beats both fixed actions in ${c[d]['beats_both_fixed']['S12_fitted_a']}$ cells and in ${c[d]['averaged_beats_both_fixed']['S12_fitted_a']}$ of the ${c[d]['groups']}$ groups", d)
    a, b = s2['archived'], s2['second']
    assert a['fitted_minus_ceiling_only'] > 0 < b['fitted_minus_ceiling_only']
    once(t, f"the fitted rule costs ${a['fitted_minus_ceiling_only']:.5f}$ (paired standard error ${a['se']:.5f}$) more than the rule that reads only the ceiling "
            f"in the first sample and ${b['fitted_minus_ceiling_only']:.5f}$ (${b['se']:.5f}$) more in the second", 'difference from the ceiling-only rule')
    x = a['by_ceiling'][1]
    once(t, rf"$0.01 \times {x['deferred']}/{x['draws']} = {1000 * x['saving_without_delay']:.4f} \times 10^{{-3}}$", 'saving')


def check_supplement(t):
    once(t, r'At a tie the largest contribution does not define a unique target', 'tie rule')
    assert 'exchanging the names changes nothing' not in t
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
        supp = (folder / f'Paper1_JEDC_online_supplement{tail}.tex').read_text()
        check_main((folder / f'Paper1_JEDC_main{tail}.tex').read_text(), supp)
        check_supplement(supp)
        check_appendix((folder / f'Paper1_Technical_Appendix{tail}.tex').read_text())


if __name__ == '__main__':
    run()
    print('decision exhibits: every printed row equals its saved value in both editions')
