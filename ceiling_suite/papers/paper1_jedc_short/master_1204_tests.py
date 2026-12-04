"""Tests of the master revision plan of 4 December 2026. Usage: python master_1204_tests.py T1.1 T1.2 ...
Each test prints one line, `<id> PASS|FAIL <detail>`, and the script exits nonzero if any test fails. The tests read
the delivered PDFs and the LaTeX logs of the last build; they change nothing."""
import re
import sys
from pathlib import Path

import pypdf

HERE = Path(__file__).resolve().parent
DELIVERED = HERE.parents[2] / 'pdf_delivered'
SSRN = DELIVERED / 'Paper1_SSRN.pdf'
ANON = DELIVERED / 'Paper1_JEDC_anonymous_submission.pdf'
LOGS = ('Paper1_JEDC_main', 'Paper1_JEDC_online_supplement', 'Paper1_Technical_Appendix', 'Paper1_Lean_Statements',
        'Paper1_JEDC_main_anon', 'Paper1_JEDC_online_supplement_anon')


def pages(pdf):
    return [(p.extract_text() or '').replace('\n', ' ') for p in pypdf.PdfReader(str(pdf)).pages]


def t1_1():
    """No stale title or header date: every 'November 2026' in the PDFs is the date of an event (it follows a day
    number or 'in', 'from', 'to')."""
    stale = []
    for pdf in (SSRN, ANON, DELIVERED / 'Paper1_Technical_Appendix.pdf', DELIVERED / 'Paper1_Lean_Statements.pdf'):
        for i, t in enumerate(pages(pdf)):
            for m in re.finditer('November 2026', t):
                if not re.search(r'(\d{1,2}|in|from|to)\s+November 2026$', t[max(0, m.start() - 60):m.end()]):
                    stale.append((pdf.name, i + 1))
    return not stale, f'stale title/header dates: {stale}'


def t1_2():
    """No undefined reference or citation in any LaTeX log, and no '??' in the PDFs."""
    bad = {s: len(re.findall(r'(Reference|Citation) .* undefined', (HERE / (s + '.log')).read_text(errors='replace')))
           for s in LOGS}
    marks = sum(t.count('??') for pdf in (SSRN, ANON) for t in pages(pdf))
    return not any(bad.values()) and marks == 0, f'undefined in logs: {sum(bad.values())}; "??" in PDFs: {marks}'


TESTS = {'T1.1': t1_1, 'T1.2': t1_2}

if __name__ == '__main__':
    failed = False
    for name in sys.argv[1:] or sorted(TESTS):
        ok, detail = TESTS[name]()
        failed |= not ok
        print(name, 'PASS' if ok else 'FAIL', detail)
    sys.exit(1 if failed else 0)
