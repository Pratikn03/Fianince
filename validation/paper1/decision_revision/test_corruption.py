"""Deliberate damage to copies of the papers and results: every one must be caught (tasks K2 and K3 of the first revision plan, item 20 of the final one).

Usage: python validation/paper1/decision_revision/test_corruption.py
"""
import copy
import json
import shutil
import tempfile
from pathlib import Path

import check_print as C
from purchase import same

DOCS = ('Paper1_JEDC_main.tex', 'Paper1_JEDC_online_supplement.tex', 'Paper1_Technical_Appendix.tex')


def line_of(text, label, k):
    """The k-th body row of a table, as it stands in the source."""
    i = text.index(r'\label{%s}' % label)
    a = text.rindex(r'\begin{table}', 0, i)
    m = text.index(r'\midrule', a) + 9
    return text[m:text.index(r'\bottomrule', m)].splitlines()[k]


def change_digit(row, column):
    cells = row.split('&')
    j = max(i for i, ch in enumerate(cells[column]) if ch.isdigit())
    cells[column] = cells[column][:j] + str((int(cells[column][j]) + 3) % 10) + cells[column][j + 1:]
    return '&'.join(cells)


def swap(row, a, b):
    cells = row.replace(r'\\', '').split('&')
    cells[a], cells[b] = cells[b], cells[a]
    return '&'.join(cells) + r' \\'


def cases(texts):
    main, supp, tech = texts
    for label, k, col, two in (('tab:fee', 2, 2, (2, 3)), ('tab:history', 1, 3, (2, 3)), ('tab:deferral', 1, 4, (1, 4))):
        if not any(rf'\label{{{label}}}' in t for t in (main, supp)):
            continue  # tab:deferral was cut from the JEDC main text in the v34 sync; its rows live in tab:deferraldetail
        idx = 0 if rf'\label{{{label}}}' in main else 1
        row = line_of(texts[idx], label, k)
        yield f'{label}: digit changed', idx, row, change_digit(row, col)
        yield f'{label}: row removed', idx, row + '\n', ''
        yield f'{label}: columns swapped', idx, row, swap(row, *two)
    for label, k, col, two in (('tab:denominators', 3, 5, (3, 4)), ('tab:deferraldetail', 4, 6, (7, 8))):
        row = line_of(tech, label, k)
        yield f'{label}: digit changed', 2, row, change_digit(row, col)
        yield f'{label}: row removed', 2, row + '\n', ''
        yield f'{label}: columns swapped', 2, row, swap(row, *two)
    row = line_of(supp, 'tab:lagdepth', 3)
    yield 'tab:lagdepth: digit changed', 1, row, change_digit(row, 2)
    yield 'tab:lagdepth: row removed', 1, row + '\n', ''
    yield 'tab:lagdepth: columns swapped', 1, row, swap(row, 1, 2)
    old = next(x for x in tech.splitlines() if x.startswith('Joint fit &398'))
    yield 'matched comparison: count changed', 2, old, old.replace('&398', '&389', 1)


def text_cases(texts):
    """Wrong statements put back or reversed in the text."""
    main, supp, tech = texts
    idx_v = 0 if r'(v)~If $b_0 \le 0' in main else 1
    doc_v = texts[idx_v]
    i = doc_v.index(r'(v)~If $b_0 \le 0')
    end_v = doc_v.index(r'\end{proof}', i) if r'\end{proof}' in doc_v[i:i+800] else doc_v.index('\n', i)
    yield 'withdrawn proof of part (v) restored', idx_v, doc_v[i:end_v], '(v)~The smaller weighted density is then zero everywhere.\n'
    a = next(x for x in tech.splitlines() if 'more than the rule that reads only the ceiling' in x)
    yield 'sign of the excess loss reversed', 2, a, a.replace('the fitted rule costs $', 'the fitted rule costs $-', 1)
    yield 'sign of the excess loss reversed in words', 2, a, a.replace('more than the rule that reads', 'less than the rule that reads', 1)
    yield 'ceiling shift changed in the text', 2, r'\bar s_0 + (a - 0.20)/2$ for each', r'\bar s_0 + (a - 0.20)$ for each'
    row = line_of(tech, 'tab:simplerules', 2)
    yield 'tab:simplerules: digit changed', 2, row, change_digit(row, 4)
    yield 'tab:simplerules: row removed', 2, row + '\n', ''
    yield 'tab:simplerules: columns swapped', 2, row, swap(row, 1, 3)


def csv_cases(text):
    """Damage to the 648-cell file."""
    lines = text.splitlines(keepends=True)
    names = lines[0].strip().split(',')
    cells = lines[5].strip().split(',')

    def put(name, value):
        c = list(cells)
        c[names.index(name)] = value
        return ''.join(lines[:5] + [','.join(c) + '\n'] + lines[6:])
    yield 'one cell removed', ''.join(lines[:5] + lines[6:])
    yield 'one cell repeated in place of another', ''.join(lines[:5] + [lines[6]] + lines[6:])
    yield 'ceiling shift changed', put('applied_ceiling', cells[names.index('base_ceiling')])
    yield 'failed-fit count dropped from the denominator', put('draws', str(int(cells[names.index('draws')]) - 1))
    yield 'failed fits suppressed', put('failed_fits', '1')
    yield 'sign of a difference reversed', put('fitted_minus_ceiling_only', repr(-float(cells[names.index('fitted_minus_ceiling_only')])))


def main():
    texts = [(C.PAPER / d).read_text() for d in DOCS]
    caught = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name, doc, old, new in [*cases(texts), *text_cases(texts)]:
            assert texts[doc].count(old) >= 1 and old != new, name
            for d, t in zip(DOCS, texts):
                (Path(tmp) / d).write_text(t)
            (Path(tmp) / DOCS[doc]).write_text(texts[doc].replace(old, new, 1))
            try:
                C.run(Path(tmp), tails=('',))
            except (AssertionError, ValueError, IndexError):
                caught += 1
                continue
            raise SystemExit(f'not caught: {name}')
        for d in DOCS:   # and the undamaged copies pass
            shutil.copy(C.PAPER / d, tmp)
        C.run(Path(tmp), tails=('',))
    for file in ('purchase.json', 'same_history.json', 'targets_and_roots.json', 'deferral.json', 'deferral_designs.json'):
        good = json.loads((C.HERE / file).read_text())
        for damage in ('row', 'key', 'value'):
            bad = copy.deepcopy(good)
            level = bad['samples']['archived'] if file == 'deferral_designs.json' else bad
            key = next(k for k, v in level.items() if isinstance(v, list) and v and isinstance(v[0], dict))
            if damage == 'row':
                level[key].pop()
            elif damage == 'key':
                level[key][0].pop(next(iter(level[key][0])))
            else:
                k = next(k for k, v in level[key][0].items() if isinstance(v, float) and v)
                level[key][0][k] *= 1.001
            try:
                same(good, bad)
            except AssertionError:
                caught += 1
                continue
            raise SystemExit(f'not caught: {file} {damage}')
    import deferral
    import deferral_designs as DD
    table_648, text = DD.cells(deferral.load()), DD.CSV.read_text()
    DD.check_csv(text, table_648)
    for name, bad in csv_cases(text):
        assert bad != text, name
        try:
            DD.check_csv(bad, table_648)
        except AssertionError:
            caught += 1
            continue
        raise SystemExit(f'not caught: {name}')
    print(f'{caught} deliberate changes to copies of the papers and result files, all caught')


if __name__ == '__main__':
    main()
