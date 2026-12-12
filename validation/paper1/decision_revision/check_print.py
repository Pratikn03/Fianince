"""The numbers printed for the value of a record (main Section 7.9) and for the matched comparison of the Technical
Appendix, compared with the saved results in this folder. Exits non-zero on any difference.

Usage: python validation/paper1/decision_revision/check_print.py
"""
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAPER = HERE.parents[2] / 'ceiling_suite/papers/paper1_jedc_short'


def part(doc, start, end):
    text = (PAPER / doc).read_text()
    i = text.index(start)
    return text[i:text.index(end, i)]


def need(text, piece):
    assert text.count(piece) == 1, f'expected once: {piece}'


def main():
    fee = part('Paper1_JEDC_main.tex', r'\label{sec:fee}', r'\section{Magnitudes}')
    r = json.loads((HERE / 'fee_curve.json').read_text())
    (u0, h0), (u1, h1) = r['losses_cut_halt']
    by_length = {row['price_responses']: row['break_even_fee'] for row in r['curve']}
    need(fee, f'$({u0:.4f}, {h0:.4f})$ in market~0 and $({u1:.4f}, {h1:.4f})$ in market~1')
    need(fee, f"expected excess loss ${r['no_record_regret']:.4f}$")
    need(fee, f"lower it to ${r['two_reports_regret']:.4f}$")
    need(fee, f'the break-even fee is ${by_length[2]:.4f}$')
    assert f'{by_length[2]:.4f}' == f'{by_length[100000]:.4f}'  # "does not change this"
    need(fee, f'falls to ${by_length[1000000]:.4f}$ after $10^6$ responses and to ${by_length[2026833]:.4f}$ after the $2.03')
    need(fee, f"from about ${r['price_responses_at_which_the_fee_is_zero'] / 1e6:.2f} \\times 10^6$ on")

    table = part('Paper1_Technical_Appendix.tex', r'\paragraph{A matched comparison near', r'\paragraph{A certificate')
    saved = (HERE / 'paired.txt').read_text()

    def total(pattern, column):
        rows = re.findall(pattern + r'\s*\[([^\]]*)\]', saved)
        assert len(rows) == 4, (pattern, rows)
        return sum(int(x.split()[column]) for x in rows)
    for column, name in enumerate(('$S_{12}$, true $a$', '$S_{12}$, fitted $a$', 'Joint fit')):
        row = next(line for line in table.splitlines() if line.startswith(name))
        printed = [int(x) for x in re.findall(r'&\s*(\d+)', row)]
        expected = [total(r'\|error\|>\.02', column)]
        for side in ('-0.02', '0.02'):
            line = 'ceiling minus truth ' + re.escape(side)
            expected += [total(line + ' wrong', column), total(line + r' wrong \[[^\]]*\] defer', column),
                         total(line + r' wrong \[[^\]]*\] defer \[[^\]]*\] wrong and released', column)]
        assert printed == expected, (name, printed, expected)
    print('Section 7.9 and the matched comparison: every printed result equals its saved value')


if __name__ == '__main__':
    main()
