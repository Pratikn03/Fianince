"""Produce a versioned receipt for exactly the PDFs delivered in this revision."""
import hashlib
import json
from pathlib import Path
import re
import sys

from pypdf import PdfReader

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SHORT = ROOT / 'ceiling_suite/papers/paper1_jedc_short'
RECEIPT = ROOT / 'final_scientific_closure/FINAL_BUILD_RECEIPT.json'
BASE = 'cc6f838d4c9032973682ab202589ba932153c9c6'


def fingerprint(path):
    return {'bytes': path.stat().st_size, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest()}


def generate():
    pdfs = {}
    pages = {}
    names = ['JEDC_main', 'JEDC_online_supplement', 'Technical_Appendix', 'Lean_Statements',
             'JEDC_main_and_supplement', 'SSRN', 'JEDC_anonymous_submission']
    for name in names:
        path = ROOT / 'pdf_delivered' / ('Paper1_' + name + '.pdf')
        pdf = PdfReader(path)
        pages[name] = len(pdf.pages)
        pdfs[path.relative_to(ROOT).as_posix()] = dict(
            pages=pages[name], **fingerprint(path), author=pdf.metadata.author or '', title=pdf.metadata.title or '')
    assert pages['SSRN'] == pages['JEDC_main_and_supplement'] + pages['Technical_Appendix']
    assert pages['JEDC_main_and_supplement'] == pages['JEDC_main'] + pages['JEDC_online_supplement']
    assert pdfs['pdf_delivered/Paper1_JEDC_anonymous_submission.pdf']['author'] == ''
    src = [SHORT / ('Paper1_'+name+suffix+'.tex') for name in names[:3] for suffix in ('', '_anon')]
    src.extend([SHORT / 'Paper1_Lean_Statements.tex', SHORT / 'build_short.py', SHORT / 'decision_revision.py', SHORT / 'round15_1212.py', SHORT / 'plan16_1212.py', SHORT / 'lean17_1212.py', SHORT / 'true1213.py', SHORT / 'submission_revision_1214.py', SHORT / 'upgrade_t1_t4_1214.py',
                ROOT / 'research_extension/paper1_publication_revision/Paper1Decision.lean',
                *(ROOT / f'research_extension/paper1_publication_revision/PublicationRevision{n}.lean' for n in range(81, 86)),
                SHORT / 'author_signoff.py', ROOT / 'docs/submission_package/JEDC/author_confirmation_reported.json', SHORT / 'literature_plan16_1212.json',
                *(HERE / x for x in ('purchase.py', 'purchase.json', 'same_history.py', 'same_history.json', 'targets_and_roots.py',
                                     'targets_and_roots.json', 'deferral.py', 'deferral.json', 'deferral_draws.csv', 'deferral_designs.py',
                                     'deferral_designs.json', 'deferral_designs.csv', 'check_print.py', 'test_corruption.py')),
                ROOT / 'ceiling_suite/p1_theory/feasible_lag_choice_1212.py',
                ROOT / 'ceiling_suite/p1_theory/feasible_lag_choice_1212_results.json'])
    main = src[0].read_text()
    abstract = main.split(r'\begin{abstract}')[1].split(r'\end{abstract}')[0].strip()
    assert len(re.findall(r'\\begin\{abstract\}', main)) == 1
    lock = json.loads((HERE.parent / 'BASELINE_LOCK.json').read_text())
    for path, props in pdfs.items():
        if Path(path).name in lock['delivered_pdfs']:
            assert props['sha256'] == lock['delivered_pdfs'][Path(path).name]
    return {
        'schema_version': 'paper1.decision-revision.v2',
        'base_commit': BASE,
        'repository_branch': 'main',
        'scope': 'Final pass on the tracked named and anonymous sources. Check Actions independently for clean rebuilds and Lean.',
        'historical_receipt': 'https://github.com/Pratikn03/Fianince/blob/'+BASE+'/final_scientific_closure/FINAL_BUILD_RECEIPT.json',
        'authors': 'Approval of this revision pending for all authors.',
        'environments': {'lean_toolchain_pinned': lock['lean_toolchain'], 'mathlib_commit': lock['mathlib_commit'],
                         'pdflatex_version': 'pdfTeX 3.141592653-2.6-1.40.27 (TeX Live 2025/Homebrew)',
                         'simulation_python': '3.12.16', 'numpy': '2.3.5', 'scipy': '1.17.0', 'pandas': '2.2.3'},
        'manuscript_metrics': {
            'main_pdf_physical_pages': pages['JEDC_main'], 'main_pdf_numbered_pages': pages['JEDC_main'] - 1,
            'main_abstract_words': len(abstract.split()), 'count_method': 'Whitespace tokens in TeX abstract',
            'online_supplement_pdf_pages': pages['JEDC_online_supplement'],
            'technical_appendix_pdf_pages': pages['Technical_Appendix'], 'ssrn_pdf_pages': pages['SSRN'],
            'lean_statements_pdf_pages': pages['Lean_Statements'],
            'anonymous_submission_pdf_pages': pages['JEDC_anonymous_submission']},
        'delivered_pdfs': pdfs,
        'source_and_working_artifacts': {p.relative_to(ROOT).as_posix(): fingerprint(p) for p in src},
    }


if __name__ == '__main__':
    content = json.dumps(generate(), indent=2) + '\n'
    if '--check' in sys.argv:
        if RECEIPT.read_text() != content:
            raise SystemExit('Receipt differs from the delivered files')
        print('Receipt matches all seven delivered PDFs and the listed source files')
    else:
        RECEIPT.parent.mkdir(parents=True, exist_ok=True)
        RECEIPT.write_text(content)
