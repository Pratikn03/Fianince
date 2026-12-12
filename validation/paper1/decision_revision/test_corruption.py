"""Deliberate damage to copies of the papers and results: every one must be caught (tasks K2 and K3 of the revision plan).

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
        row = line_of(main, label, k)
        yield f'{label}: digit changed', 0, row, change_digit(row, col)
        yield f'{label}: row removed', 0, row + '\n', ''
        yield f'{label}: columns swapped', 0, row, swap(row, *two)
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


def main():
    texts = [(C.PAPER / d).read_text() for d in DOCS]
    caught = 0
    with tempfile.TemporaryDirectory() as tmp:
        for name, doc, old, new in cases(texts):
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
    for file in ('purchase.json', 'same_history.json', 'targets_and_roots.json', 'deferral.json'):
        good = json.loads((C.HERE / file).read_text())
        for damage in ('row', 'key', 'value'):
            bad = copy.deepcopy(good)
            key = next(k for k, v in bad.items() if isinstance(v, list) and v and isinstance(v[0], dict))
            if damage == 'row':
                bad[key].pop()
            elif damage == 'key':
                bad[key][0].pop(next(iter(bad[key][0])))
            else:
                k = next(k for k, v in bad[key][0].items() if isinstance(v, float) and v)
                bad[key][0][k] *= 1.001
            try:
                same(good, bad)
            except AssertionError:
                caught += 1
                continue
            raise SystemExit(f'not caught: {file} {damage}')
    print(f'{caught} deliberate changes to copies of the papers and result files, all caught')


if __name__ == '__main__':
    main()
