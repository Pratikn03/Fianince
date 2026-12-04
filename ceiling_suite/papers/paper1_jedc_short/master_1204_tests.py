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


def t2_1():
    """The working-paper file contains the Technical Appendix: its last pages are that document, every result,
    table or section numbered T that the main text or the supplement cites exists there, and no link leaves the
    file for another PDF."""
    reader = pypdf.PdfReader(str(SSRN))
    n = {s: len(pypdf.PdfReader(str(DELIVERED / (s + '.pdf'))).pages)
         for s in ('Paper1_JEDC_main', 'Paper1_JEDC_online_supplement', 'Paper1_Technical_Appendix')}
    text = [(p.extract_text() or '').replace('\n', ' ') for p in reader.pages]
    tech = pages(DELIVERED / 'Paper1_Technical_Appendix.pdf')
    front = n['Paper1_JEDC_main'] + n['Paper1_JEDC_online_supplement']
    bundled = len(text) == sum(n.values()) and text[front:] == tech
    kinds = r'(?:Theorems?|Propositions?|Corollar(?:y|ies)|Lemmas?|Conjectures?|Tables?|Sections?|Figures?)'
    cited = set()
    for t in text[:front]:
        for m in re.finditer(kinds + r'[\s~]+((?:T\d+(?:\.\d+)?(?:(?:,| and|–|-)\s*)?)+)', t):
            cited.update(re.findall(r'T\d+(?:\.\d+)?', m.group(1)))
    body = ' '.join(tech)
    missing = sorted(c for c in cited if not re.search(r'(?<![\w.])' + re.escape(c) + r'(?![\d.]*\d)', body))
    remote = 0
    for page in reader.pages:
        for ref in page.get('/Annots', []) or []:
            action = ref.get_object().get('/A')
            if action and action.get_object().get('/S') == '/GoToR':
                remote += 1
    ok = bundled and not missing and remote == 0
    return ok, (f'pages {len(text)} = {n["Paper1_JEDC_main"]} + {n["Paper1_JEDC_online_supplement"]} + '
                f'{n["Paper1_Technical_Appendix"]}: {bundled}; T-numbers cited {len(cited)}, not found in the bundled '
                f'appendix: {missing}; links to other files: {remote}')


TESTS = {'T1.1': t1_1, 'T1.2': t1_2, 'T2.1': t2_1}

if __name__ == '__main__':
    failed = False
    for name in sys.argv[1:] or sorted(TESTS):
        ok, detail = TESTS[name]()
        failed |= not ok
        print(name, 'PASS' if ok else 'FAIL', detail)
    sys.exit(1 if failed else 0)
