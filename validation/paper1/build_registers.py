"""Build the claim, test and baseline registers of Paper 1 from its sources.

Nothing is typed in by hand: the claims come from the theorem environments and the Lean coverage tables of the LaTeX
sources, the tests from the recorded statuses and the audit runner, the checksums from the files. A register states what
the sources say; it is not evidence that a claim is true or that a person has reviewed it.

Run from anywhere:  python validation/paper1/build_registers.py [--check]
--check rebuilds in memory and fails if a committed register differs.
"""
import csv
import hashlib
import io
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
P = ROOT / 'ceiling_suite/papers/paper1_jedc_short'
DOCS = {'main': ('Paper1_JEDC_main', 'M-'), 'supplement': ('Paper1_JEDC_online_supplement', 'S-'),
        'appendix': ('Paper1_Technical_Appendix', 'T-')}
ENV = r'\\begin\{(theorem|proposition|lemma|corollary|remark|definition|assumption)\}'
DELIVERED = ('Paper1_JEDC_main.pdf', 'Paper1_JEDC_online_supplement.pdf', 'Paper1_Technical_Appendix.pdf',
             'Paper1_JEDC_main_and_supplement.pdf', 'Paper1_SSRN.pdf', 'Paper1_JEDC_anonymous_submission.pdf',
             'Paper1_Lean_Statements.pdf')


def plain(s):
    s = s.replace(r'\allowbreak{}', '').replace(r'\_', '_')
    s = re.sub(r'\\(?:texttt|emph|textbf)\{([^{}]*)\}', r'\1', s)
    return re.sub(r'\s+', ' ', s).strip()


def numbers(stem):
    aux = P / (stem + '.aux')
    return dict(re.findall(r'\\newlabel\{([^}]*)\}\{\{([^{}]*)\}', aux.read_text(errors='replace'))) if aux.exists() else {}


def coverage():
    """Label with its document prefix -> [proved in Lean, Lean hypotheses, on paper only], from the full coverage table of
    the appendix (continued rows joined), and from the shorter table of the supplement where that has no row."""
    out = {}
    for doc, table in (('appendix', 'tab:claims_full'), ('supplement', 'tab:claims')):
        t = (P / (DOCS[doc][0] + '.tex')).read_text()
        i = t.find(r'\label{%s}' % table)
        found = {}
        for row in re.split(r'\\\\\s*', t[i:t.find(r'\end{longtable}', i)]):
            cells = re.split(r'(?<!\\)&', row)
            if len(cells) != 4 or r'\ref{' not in cells[0]:
                continue
            for lab in re.findall(r'\\ref\{([^}]*)\}', cells[0]):
                key = lab if re.match(r'[MST]-', lab) else DOCS[doc][1] + lab
                old = found.get(key, ['', '', ''])
                found[key] = ['; '.join(x for x in (o, plain(c)) if x) for o, c in zip(old, cells[1:])]
        for key, cells in found.items():
            out.setdefault(key, cells)
    out.setdefault('M-n:relabelmain', out['S-n:relabel'])  # the main proposition restates the supplement's
    return out


def further():
    """Labels cited in the appendix sections on the machine checks and on further results checked in Lean."""
    t = (P / 'Paper1_Technical_Appendix.tex').read_text()
    sec = [x for x in re.split(r'(?=\\section\{)', t)
           if re.search(r'\\label\{app:(mc|newlean|claims_full)\}', x[:400])]
    return {lab if re.match(r'[MST]-', lab) else 'T-' + lab
            for x in sec for lab in re.findall(r'\\ref\{([^}]*)\}', x)}


def claims():
    cov, more, rows = coverage(), further(), []
    for doc, (stem, pre) in DOCS.items():
        t, num = (P / (stem + '.tex')).read_text(), numbers(stem)
        tests = (P / 'master_1204_tests.py').read_text() + (P / 'test_jedc_audit_runner.py').read_text()
        for m in re.finditer(ENV, t):
            tail = t[m.end():m.end() + 600]
            lab = re.match(r'(?:\[(?:[^\[\]]|\[[^\]]*\])*\])?\s*\\label\{([^}]*)\}', tail)
            title = re.match(r'\[((?:[^\[\]]|\[[^\]]*\])*)\]', tail)
            label = lab.group(1) if lab else ''
            end = t.find(r'\end{%s}' % m.group(1), m.end())
            body = t[m.end():end]
            c = cov.get(pre + label, ['', '', ''])
            rows.append({'document': doc, 'kind': m.group(1), 'number': num.get(label, ''), 'label': label,
                         'title': plain(title.group(1)) if title else '', 'line': t.count('\n', 0, m.start()) + 1,
                         'parts': len(re.findall(r'\\item\[\(', body)),
                         'lean_coverage': 'table row' if c[0] else 'cited among the further checks' if pre + label in more
                         else 'no entry found', 'lean_hypotheses_added': c[1], 'paper_only_steps': c[2],
                         'label_named_in_tests': 'yes' if label and label in tests else 'no',
                         'statement_sha256': hashlib.sha256(re.sub(r'\s+', ' ', body).encode()).hexdigest()[:16]})
    return rows


def tests():
    rows = []
    src = (P / 'master_1204_tests.py').read_text()
    for tid, status in json.loads((P / 'master_1204_expected.json').read_text())['status'].items():
        m = re.search(r'def %s\(\):\s*"""(.*?)"""' % tid.lower().replace('.', '_'), src, re.S)
        kind = 'FAIL' if status == 'FAIL' else 'PASS' if status == 'PASS' else 'REPORTED'
        rows.append({'id': tid, 'suite': 'plan tests (master_1204_tests.py)', 'what': plain(m.group(1))[:400] if m else '',
                     'recorded_status': status, 'class': kind,
                     'command': 'python master_1204_tests.py --expect master_1204_expected.json'})
    run = (P / 'test_jedc_audit_runner.py').read_text()
    for n, name in re.findall(r'check\(\s*(\d+),\s*f?"((?:[^"\\]|\\.)*)"', run):
        rows.append({'id': f'A{int(n):02d}', 'suite': 'audit (test_jedc_audit_runner.py)', 'what': name,
                     'recorded_status': 'must pass', 'class': 'PASS', 'command': 'python test_jedc_audit_runner.py'})
    for i, (what, cmd) in enumerate((
            ('Every Taiwan number printed in the main text and supplement equals a saved result', 'verify_taiwan_numbers.py'),
            ('Every GMX v2 number printed in its sections equals a saved result', 'verify_gmx_numbers.py')), 1):
        rows.append({'id': f'N{i}', 'suite': 'number checks', 'what': what, 'recorded_status': 'must pass', 'class': 'PASS',
                     'command': 'python ' + cmd})
    return rows


def lock():
    def sha(p):
        return hashlib.sha256(p.read_bytes()).hexdigest()
    lake = json.loads((ROOT / 'research_extension/current_manuscript_lean_20261008/lake-manifest.json').read_text())
    math = next(p['rev'] for p in lake['packages'] if p['name'] == 'mathlib')
    return {'about': 'Checksums of the delivered PDFs and sources, and the pinned toolchain. The commit is the one that '
                     'contains this file; see git log.',
            'lean_toolchain': (ROOT / 'research_extension/current_manuscript_lean_20261008/lean-toolchain').read_text().strip(),
            'mathlib_commit': math,
            'delivered_pdfs': {n: sha(ROOT / 'pdf_delivered' / n) for n in DELIVERED},
            'sources': {stem + '.tex': sha(P / (stem + '.tex')) for stem, _ in DOCS.values()}}


def as_csv(rows):
    f = io.StringIO()
    w = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
    return f.getvalue()


def main():
    c, t = claims(), tests()
    files = {'CLAIM_REGISTER.csv': as_csv(c), 'TEST_REGISTRY.csv': as_csv(t),
             'BASELINE_LOCK.json': json.dumps(lock(), indent=1) + '\n'}
    cov = [sum(r['lean_coverage'].startswith(k) for r in c) for k in ('table', 'cited', 'no')]
    print(f'{len(c)} numbered statements: {cov[0]} with a Lean coverage row, {cov[1]} cited among the further checks, '
          f'{cov[2]} without an entry; '
          f'{len(t)} tests, {sum(r["class"] == "FAIL" for r in t)} recorded failures')
    if '--check' in sys.argv:
        bad = [n for n, s in files.items() if (HERE / n).read_text() != s]
        print('registers that differ from the sources:', bad or 'none')
        raise SystemExit(1 if bad else 0)
    for n, s in files.items():
        (HERE / n).write_text(s)


if __name__ == '__main__':
    main()
