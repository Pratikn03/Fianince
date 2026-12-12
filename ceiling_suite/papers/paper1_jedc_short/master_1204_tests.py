"""Tests of the master revision plan of 4 December 2026. Usage: python master_1204_tests.py T1.1 T1.2 ...
Each test prints one line, `<id> <status> <detail>`, and the script exits nonzero if any test fails. The tests read
the delivered PDFs and the LaTeX logs of the last build; they change nothing.

    python master_1204_tests.py --expect master_1204_expected.json
compares the status of every test with the recorded one and exits nonzero on any difference (a test that is
recorded as FAIL and turns PASS is a difference too). This is the form the CI workflow runs.

In the CI workflow (PLAN_TESTS_CI=1) two things differ from a local run, because the job that builds the papers has
no Lean toolchain and other library versions: the Lean parts of the tests are left to the Lean job of the same
workflow, which compiles every revision file and its axiom receipts with warnings as errors; and a repeated
numerical run is compared with the saved one to a relative tolerance of 1e-6 instead of number by number
(a quantity at rounding level, below 1e-9, must stay below 1e-9). The strings printed in the papers must still be
the ones the repeated run gives; only a printed rounding-level quantity (d.d x 10^-n, n >= 9) may differ.

    python master_1204_tests.py --write-expected master_1204_expected.json
writes the record from a full local run."""
import os
import re
import sys
from pathlib import Path

import pypdf

CI_MODE = os.environ.get('PLAN_TESTS_CI') == '1'
LEAN_ELSEWHERE = 'left to the Lean job of the CI workflow'


def _main_tex():
    """The main text, with the text that round 15 moved to Supplement Section sec:evidence read in its old place."""
    import round15_1212
    return round15_1212.main_for_checks()


def _same_numbers(fresh, saved, rel=1e-6):
    """Number by number locally; in the CI workflow, floats to a relative tolerance and everything else exactly.
    Keys that describe the machine (versions, timings) are not compared in the CI workflow."""
    if not CI_MODE:
        return fresh == saved
    skip = {'python', 'numpy', 'scipy', 'platform', 'seconds', 'timestamp_utc', 'made'}

    def same(x, y):
        if isinstance(x, dict) and isinstance(y, dict):
            return set(x) - skip == set(y) - skip and all(same(x[k], y[k]) for k in x if k not in skip)
        if isinstance(x, list) and isinstance(y, list):
            return len(x) == len(y) and all(same(u, v) for u, v in zip(x, y))
        if isinstance(x, bool) or isinstance(y, bool):
            return x == y
        if isinstance(x, (int, float)) and isinstance(y, (int, float)):
            # a quantity at rounding level (a largest gap of order 1e-16) depends on the library version: both
            # values must stay below 1e-9; every other number must agree to the relative tolerance
            return abs(x - y) <= rel * max(abs(x), abs(y), 1e-12) or (abs(x) < 1e-9 and abs(y) < 1e-9)
        return x == y
    return same(fresh, saved)


_ROUNDING = re.compile(r'^\d(\.\d+)? \\times 10\^\{-(\d+)\}$')


def _same_strings(fresh, saved):
    """The printed strings of a fresh run against those of the saved run. Locally: identical. In the CI workflow a
    string may differ only if both versions print a rounding-level quantity (d.d x 10^-n with n >= 9), which depends
    on the library version; every other string must be identical."""
    if not CI_MODE:
        return fresh == saved

    def same(a, b):
        if isinstance(a, dict) and isinstance(b, dict):
            return set(a) == set(b) and all(same(a[k], b[k]) for k in a)
        if isinstance(a, (list, tuple)) and isinstance(b, (list, tuple)):
            return len(a) == len(b) and all(same(u, v) for u, v in zip(a, b))
        if a == b:
            return True
        if isinstance(a, str) and isinstance(b, str):
            ma, mb = _ROUNDING.match(a), _ROUNDING.match(b)
            return bool(ma and mb and int(ma.group(2)) >= 9 and int(mb.group(2)) >= 9)
        return False
    return same(fresh, saved)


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


STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
LEAN_DIR = HERE.parents[2] / 'research_extension' / 'paper1_publication_revision'
LAKE_DIR = HERE.parents[2] / 'research_extension' / 'current_manuscript_lean_20261008'


def t3_1():
    """Axioms of Theorem 7.4. (a) The audit file names exactly the declarations cited in the Theorem 7.4 row of the
    claims register. (b) The record of the last Lean run (lean_statements.json) gives only the three standard axioms
    for each. (c) No revision file contains a forbidden token. (d) If LEAN_OLEAN points to the compiled revision
    files, the audit file is compiled now with warnings as errors: exit code 0 and 36 receipts with the standard
    axioms only. Without LEAN_OLEAN, (d) is reported as not run and the test fails."""
    import json
    import os
    import subprocess
    import thm74_audit_1204 as audit
    tech = (HERE / 'Paper1_Technical_Appendix.tex').read_text()
    start = tech.index(r'Thm.~\ref{M-n:exactrate} &')
    row_parts = []
    for line in tech[start:].splitlines():
        if row_parts and not line.startswith(r'Thm.~\ref{M-n:exactrate} (cont.) &'):
            break
        row_parts.append(line)
        if not line.rstrip().endswith(r'\\'):
            continue
    row = '\n'.join(row_parts).replace(r'\allowbreak{}', '').replace(r'\_', '_')
    cited = re.findall(r'\\(?:texttt|nolinkurl)\{([^}]*)\}', row)
    audited = audit.audited_names()
    same = sorted(n.split('.', 1)[1] for n in audited) == sorted(cited) and len(audited) >= 36
    record = json.loads((HERE / 'lean_statements.json').read_text())['statements']
    wrong = {n: record[n].get('axioms') for n in cited
             if n not in record or not set(record[n].get('axioms') or ['?']) <= STANDARD}
    tokens = []
    for source in sorted(LEAN_DIR.glob('PublicationRevision*.lean')):
        code = re.sub(r'/-.*?-/|--[^\n]*', '', source.read_text(), flags=re.S)
        if re.search(r'\b(sorry|admit|native_decide|implemented_by|unsafe)\b|^\s*axiom\s', code, re.M):
            tokens.append(source.name)
    olean = os.environ.get('LEAN_OLEAN')
    lake_dir = Path(os.environ.get('PAPER1_LAKE_DIR', str(LAKE_DIR)))
    compiled = 'not run (set LEAN_OLEAN)'
    ok_compile = False
    if CI_MODE and not olean:
        compiled, ok_compile = LEAN_ELSEWHERE, True
    if olean:
        env = dict(os.environ, PATH=str(Path.home() / '.elan' / 'bin') + os.pathsep + os.environ['PATH'])
        run = subprocess.run(['lake', 'env', 'bash', '-c',
                              f'export LEAN_PATH="{olean}:$LEAN_PATH"; lean -DwarningAsError=true '
                              f'--root={LEAN_DIR} {audit.AUDIT_LEAN}'],
                             cwd=lake_dir, env=env, capture_output=True, text=True)
        receipts = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", run.stdout)
        clean = [n for n, axioms in receipts if {x.strip() for x in axioms.split(',')} <= STANDARD]
        ok_compile = (run.returncode == 0 and sorted(clean) == sorted(audited) and 'sorryAx' not in run.stdout
                      and 'nonstandard axioms: #[]' in run.stdout)
        compiled = f'exit {run.returncode}, {len(clean)} of {len(audited)} receipts with the standard axioms only'
    ok = same and not wrong and not tokens and ok_compile
    return ok, (f'audit file names the {len(cited)} cited declarations: {same}; nonstandard in the last Lean record: '
                f'{wrong}; files with a forbidden token: {tokens}; audit file compiled now: {compiled}')


def t3_2():
    """The hypothesis table of Theorem 7.4. The table has 21 rows; its counts by verdict are the ones the paper
    prints; the correspondence note beside the audit file holds the same table; the verification note follows the
    theorem directly in the main text; the Technical Appendix section is in the working-paper file; and the AI
    declaration states the scope of the audit."""
    import thm74_audit_1204 as audit
    c = audit.counts()
    main = _main_tex()
    i = main.index(r'\label{n:exactrate}')
    after = main[main.index(r'\end{theorem}', i):][:60]
    follows = after.replace('\n', '').startswith(r'\end{theorem}\textbf{Verification note.}')
    printed = '13 agree as stated, in 4 the Lean statement is wider, and 4 differ' in main
    counts_ok = (len(audit.ROWS), c['same'], c['wider'], c['narrower'] + c['reading'] + c['other']) == (21, 13, 4, 4)
    note = audit.NOTE.read_text() if audit.NOTE.exists() else ''
    note_ok = audit.markdown_table() in note and all(n in note for n in audit.audited_names())
    text = ' '.join(pages(SSRN))
    squeezed = re.sub(r'\s+', ' ', text)
    in_pdf = ('Audit of the Lean statements of Main' in squeezed
              and 'What the audit does not cover' in squeezed and 'Verification note.' in squeezed)
    # reworded on 12 December 2026: the old sentence said that every part was matched, although four rows differ
    declared = 'compared each hypothesis and conclusion of the printed statement with the Lean one that stands for it. The two differ in places' in main
    ok = follows and printed and counts_ok and note_ok and in_pdf and declared
    return ok, (f'rows {len(audit.ROWS)}: same {c["same"]}, Lean wider {c["wider"]}, Lean narrower {c["narrower"]}, '
                f'reading {c["reading"]}, other estimator {c["other"]}; counts match the printed note: '
                f'{printed and counts_ok}; note follows the theorem: {follows}; correspondence note holds the table '
                f'and the 36 names: {note_ok}; section and note in Paper1_SSRN.pdf: {in_pdf}; AI declaration states '
                f'the scope: {declared}')


T41_TERMS = {'Hyperliquid': r'Hyperliquid', 'Dec 10, 2026': r'Dec(?:ember)?\.? 10, 2026|10 Dec(?:ember)?\.? 2026',
             'Jan 31, 2027': r'Jan(?:uary)?\.? 31, 2027|31 Jan(?:uary)?\.? 2027', '0/30': r'\b0/30\b|\b0 of 30\b',
             'void': r'\bvoid\b', 'collecting': r'\bcollecting\b'}


def t4_1():
    """The plan's search of Paper1_SSRN.pdf for tests without analysed data: Hyperliquid, the two opening dates,
    0/30 (also written "0 of 30"), void and collecting, as whole words ("avoiding" is not a hit). Hits are counted
    separately for the main text, the Online Supplement and the Technical Appendix.

    The plan's first rule was 0 hits in all three parts. The authors' decision of 4 December 2026 (second
    instruction) is that no pre-specified row is removed, so the rule cannot be met and the test never reports
    PASS. It reports RESOLVED-BY-TRANSPARENCY when all of the following hold, and FAIL otherwise:
      (a) Table T3 of the Technical Appendix has its nine rows, and every row carries one of the three labels
          (Completed; Inconclusive / Underpowered; Pending --- Not Yet Collected), in the tex and in the PDF;
      (b) the main text and the Online Supplement have no hit at all, so no statement there rests on a pending or
          void row;
      (c) every hit in the Technical Appendix is on a page of the section that holds Table T3 (the pages are
          reported)."""
    import status_1204
    n = {s: len(pypdf.PdfReader(str(DELIVERED / (s + '.pdf'))).pages)
         for s in ('Paper1_JEDC_main', 'Paper1_JEDC_online_supplement', 'Paper1_Technical_Appendix')}
    text = pages(SSRN)
    a, b = n['Paper1_JEDC_main'], n['Paper1_JEDC_main'] + n['Paper1_JEDC_online_supplement']
    parts = {'main': text[:a], 'supplement': text[a:b], 'appendix': text[b:]}
    hits = {}
    for part, pp in parts.items():
        found = {}
        for i, page in enumerate(pp):
            for term, pattern in T41_TERMS.items():
                k = len(re.findall(pattern, re.sub(r'\s+', ' ', page)))
                if k:
                    found.setdefault(term, []).append(i + 1)
        hits[part] = found
    rows = status_1204.facts((HERE / 'Paper1_Technical_Appendix.tex').read_text())
    labelled = len(rows) == 9 and all(s in status_1204.LABELS for _, s in rows)
    flat = re.sub(r'\s+', '', ''.join(parts['appendix']))
    printed = all(re.sub(r'\s+', '', lab.replace('---', '—')) in flat for lab in status_1204.LABELS)
    counts = {lab: sum(1 for _, s in rows if s == lab) for lab in status_1204.LABELS}
    clean = not hits['main'] and not hits['supplement']
    flats = [re.sub(r'\s+', '', s) for s in parts['appendix']]
    marks = ('Logofpre-specifiedtests', 'TestDataRegisteredStatusOutcome',  # heading renamed 6 December (R7-024)
             'Ahigh-frequencyon-chainillustrationthatwasnotrun')      # the heading, the table, the note after it
    allowed = sorted({max(i for i, s in enumerate(flats) if mark in s) + 1 for mark in marks
                      if any(mark in s for s in flats)})
    # the note after the table can run on until the next section begins (5 December 2026, round 5): every page from
    # the section's heading to the page where the next section starts belongs to the section of Table T3
    nxt = 'Continuousdoubleauctions,latencypreemption'
    # 6 December (R4-014): Table T2 now names that section too, so only pages from the heading on are searched
    if allowed and any(nxt in s for s in flats[allowed[0] - 1:]):
        end = min(i for i, s in enumerate(flats) if nxt in s and i + 1 >= allowed[0]) + 1
        allowed = list(range(allowed[0], max(end, allowed[-1]) + 1))
    hit_pages = sorted({q for pp in hits['appendix'].values() for q in pp})
    inside = len(allowed) >= 2 and all(q in allowed for q in hit_pages)
    ok = labelled and printed and clean and inside
    status = 'RESOLVED-BY-TRANSPARENCY' if ok else False
    return status, (f'Table T3: {len(rows)} rows, every row labelled {labelled}, labels printed in the PDF {printed}, '
                    f'counts {counts}; hits in the main text {hits["main"]} and in the supplement '
                    f'{hits["supplement"]} (both must be empty: {clean}); hits in the Technical Appendix, where '
                    f'the table and the registered specifications are (term: pages within the appendix): '
                    f'{hits["appendix"]}; all on the pages of the section of Table T3 (its heading, the table and the '
                    f'note after it: appendix pages {allowed}): {inside}. The plan\'s first rule (0 hits everywhere) is not met, by the authors\' '
                    f'decision to keep every row')


def t4_2():
    """Framing of the empirical material in the abstract, the introduction, Section 8 and the conclusion: the
    wording that read as validation is gone, the sentences that say what the exercise is not are present, the
    registered quotes are unchanged, and the information ratio is stated with the two rates. The number of sentences
    with a causal or confirmatory word is reported for the reading that the log records."""
    main = _main_tex()

    def part(a, b):
        i = main.index(a)
        return main[i:main.index(b, i)]
    parts = {'abstract': part(r'\begin{abstract}', r'\end{abstract}'),
             'introduction': part(r'\section{Introduction}', r'\section{Related literature}'),
             'Section 8': part(r'\section{Magnitudes}', r'\section{Scope and conclusion}'),
             'conclusion': part(r'\section{Scope and conclusion}', r'\section*{Declarations}')}
    flagged = (r'\b(confirm\w*|validat\w*|corroborat\w*|demonstrat\w*|establish\w*|evidence|support\w*|causal\w*|'
               r'caus(?:e|es|ed)|destabiliz\w*|consistent with)\b')
    counts = {}
    for name, text in parts.items():
        sentences = re.split(r'(?<=[.!?])\s+(?=[A-Z\\$])', text.replace('\n', ' '))
        counts[name] = sum(1 for s in sentences if re.search(flagged, s, re.I))
    gone = [s for s in ('Taiwan evidence', 'Evidence beyond Taiwan', 'Two episodes show the separation',
                        'Empirical illustration.') if s in main]
    needed = ['The exercise is an illustration, not a test.',
              'we do not claim that daily institutional flows destabilize Taiwanese equities',
              'These are not direct tests of the theorems.', 'Neither is a test of the model.',
              'We do not claim that tagged flow in Taiwan responds to price deviations.',
              'Read with its pre-specified diagnostic, the test does not provide evidence of feedback beyond prices '
              'revealing past flow.',
              r'The ratio, $4.7 \times 10^{5}$, is the number this calibration is for',
              'calibration and information ratio}']
    missing = [s for s in needed if s not in main]
    abstract_empirical = bool(re.search(r'Taiwan|TWSE|Binance|CFTC|holdout|empiric', parts['abstract']))
    ok = not gone and not missing and not abstract_empirical
    return ok, (f'validation wording still present: {gone}; required sentences missing: {missing}; empirical claim '
                f'in the abstract: {abstract_empirical}; sentences with a causal or confirmatory word, read one by '
                f'one for the log: {counts}')


def _posthoc():
    import noise_posthoc_1204 as n
    return n, n.load()


def t5_0():
    """Reproduction: the four saved runs of the post hoc noise analysis (runs 1 and 2 on the local archive, runs 3
    and 4 on the registered archive) are re-executed from their fixed seeds (to scratch files) and compared with the
    saved results, number by number. Takes about six minutes; runs when REPRODUCE=1."""
    import json, os, subprocess, tempfile
    n, runs = _posthoc()
    if os.environ.get('REPRODUCE') != '1':
        return True, 'skipped (set REPRODUCE=1 to re-execute the four runs)'
    script = n.INJ / 'posthoc_noise_robustness.py'
    worst = 0.0

    def compare(x, y, path=''):
        if isinstance(x, dict):                                    # every saved key; run 1 was saved before the
            assert set(x) <= set(y), path                           # script wrote a few more descriptive keys
            return max([compare(x[k], y[k], path + '/' + k) for k in x] + [0.0])
        if isinstance(x, list):
            assert len(x) == len(y), path
            return max([compare(u, v, path) for u, v in zip(x, y)] + [0.0])
        if isinstance(x, float) and isinstance(y, float):
            return abs(x - y) / max(abs(x), 1e-300)
        assert x == y, (path, x, y)
        return 0.0
    for saved, flag in zip(runs, ([], ['--centred'])):
        with tempfile.TemporaryDirectory() as tmp:
            out = os.path.join(tmp, 'again.json')
            subprocess.run([sys.executable, '-W', 'ignore', str(script), '--reproduce', out] + flag, check=True,
                           capture_output=True)
            again = json.load(open(out))
        for d in (saved, again):
            d.pop('timestamp_utc')
            for arm in d['arms'].values():
                arm.pop('seconds')
        worst = max(worst, compare(saved, again))
    saved3, _ = n.load3()                                           # run 3: the registered archive
    with tempfile.TemporaryDirectory() as tmp:
        out = os.path.join(tmp, 'again.json')
        subprocess.run([sys.executable, '-W', 'ignore', str(n.INJ / 'posthoc_noise_registered_days.py'),
                        '--reproduce', out], check=True, capture_output=True)
        again3 = json.load(open(out))
    for d in (saved3, again3):
        d.pop('timestamp_utc')
        for arm in d['arms'].values():
            arm.pop('seconds')
    worst = max(worst, compare(saved3, again3))
    saved4 = n.load4()                                              # run 4: the stationary bootstrap
    with tempfile.TemporaryDirectory() as tmp:
        out = os.path.join(tmp, 'again.json')
        subprocess.run([sys.executable, '-W', 'ignore', str(n.INJ / 'posthoc_noise_stationary.py'),
                        '--reproduce', out], check=True, capture_output=True)
        again4 = json.load(open(out))
    for d in (saved4, again4):
        d.pop('timestamp_utc')
        for arm in d['arms'].values():
            arm.pop('seconds')
    worst = max(worst, compare(saved4, again4))
    return worst == 0.0, (f'runs 1, 2, 3 and 4 re-executed from seeds {runs[0]["seed"]}, {runs[1]["seed"]}, '
                          f'{saved3["seed"]} and {saved4["seed"]}; largest relative difference {worst}')


def t5_1():
    """Tail preservation: sample excess kurtosis of the drawn noise at N = 1e4, 1e5, 1e6 above 15. The criterion is
    applied to the arms that resample a price archive: three in runs 1 and 2 (local archive) and in run 3 (the
    registered archive), two in run 4 (the registered archive, stationary bootstrap). The Student-t GARCH arms are a
    secondary check; their values are listed, and any below 15 are named. PASS needs every archive-resampling arm
    of every run above 15."""
    n, runs = _posthoc()
    low, garch_low, listing = [], [], {}
    for tag, run in zip(('run1', 'run2', 'run3', 'run4'), list(runs) + [n.load3()[0], n.load4()]):
        for arm in (n.EMPIRICAL if tag == 'run3' else n.STATIONARY if tag == 'run4' else n.HEAVY):
            k = run['arms'][arm]['draw_excess_kurtosis']
            listing[f'{tag}/{arm}'] = [round(k[m], 1) for m in ('10000', '100000', '1000000')]
            for m, v in k.items():
                if v <= 15:
                    (low if arm in n.EMPIRICAL + n.STATIONARY else garch_low).append(f'{tag}/{arm}/N={m}: {v:.1f}')
    clear = sorted(k for k, v in listing.items() if min(v) > 15 and k.split('/')[1] in n.EMPIRICAL + n.STATIONARY)
    return not low, (f'archive-resampling arms below 15: {low or "none"}; archive-resampling arms above 15 at the '
                     f'three N: {clear}; Student-t GARCH arms below 15 (secondary check, reported): '
                     f'{garch_low or "none"}; all values {listing}')


def t5_2():
    """Barrier slope recovery for every heavy-tailed arm of runs 1 and 2 and every arm of runs 3 and 4 (the
    registered archive): (a) the slope is within 10% of -(4K-2); (b) the 95% resampling interval contains -(4K-2).

    The plan's first rule was (a) and (b) everywhere; it is not met, because some intervals lie wholly on the
    steeper side of the exponent, and the test never reports PASS. The second instruction of 4 December 2026 asks
    for the exact slopes and intervals, with a note where a slope is steeper than the exponent. The test reports
    REPORTED - n OF m INTERVALS STEEPER THAN THE EXPONENT when (a) holds everywhere, no interval lies wholly on the
    flatter side (which would be against the lower bound), and the Technical Appendix has the paragraph that says
    which intervals miss and on which side; FAIL otherwise. Arms without a requirement at some spacing are named."""
    n, runs = _posthoc()
    f = n.facts()
    out, ok = {}, True
    steeper, flatter = [], []
    for tag in ('run1', 'run2', 'run3', 'run4'):
        for K in ('K2', 'K3'):
            g = f[tag][K]
            outside = [a for a in g['slopes'] if a not in g['within10']]
            not_cover = [a for a in g['slopes'] if a not in g['covers']]
            ok &= not outside and not not_cover and not g['missing']
            theory = n.THEORY[K]
            steeper += [f'{tag}/{K}/{a}' for a in not_cover if g['ci'][a][1] < theory]
            flatter += [f'{tag}/{K}/{a}' for a in not_cover if g['ci'][a][0] > theory]
            out[f'{tag}/{K}'] = {'slopes': {a: round(v, 2) for a, v in g['slopes'].items()},
                                 'intervals': {a: [round(x, 2) for x in g['ci'][a]] for a in g['slopes']},
                                 'outside 10%': outside, 'interval misses exponent': not_cover,
                                 'no N* at some spacing': g['missing']}
    n_out = sum(len(v["outside 10%"]) for v in out.values())
    n_all = sum(len(v["slopes"]) for v in out.values())
    missing = [f'{k}/{a}' for k, v in out.items() for a in v['no N* at some spacing']]
    n_main = len(pypdf.PdfReader(str(DELIVERED / 'Paper1_JEDC_main.pdf')).pages)
    n_supp = len(pypdf.PdfReader(str(DELIVERED / 'Paper1_JEDC_online_supplement.pdf')).pages)
    flat = re.sub(r'\s+', '', ''.join(pages(SSRN)[n_main + n_supp:]))
    noted = 'Slopessteeperthantheexponent.' in flat and 'asteeperslopedoesnotcontradictit' in flat
    reported = n_out == 0 and not flatter and noted
    status = True if ok else (f'REPORTED - {len(steeper)} OF {n_all} INTERVALS STEEPER THAN THE EXPONENT'
                              if reported else False)
    return status, (f'part (a), slopes outside 10% of the exponent: {n_out}; part (b), intervals that miss the '
                    f'exponent: {len(steeper) + len(flatter)} of {n_all}, steeper than the exponent {steeper}, '
                    f'flatter {flatter}; arms with no requirement at some spacing (printed as "none" in Table T7): '
                    f'{missing}; the appendix has the paragraph on steeper slopes: {noted}; ' + str(out))


def t5_3():
    """The post hoc section and its numbers (runs 1 to 4) are in the delivered Technical Appendix and
    Paper1_SSRN.pdf, and the registered noise-injection table is unchanged (its three slopes and the registered wording are still printed)."""
    n, _ = _posthoc()
    f = n.facts()
    norm = lambda t: re.sub(r'\s+', ' ', t.replace('\u2212', '-'))
    tech = norm(' '.join(pages(DELIVERED / 'Paper1_Technical_Appendix.pdf')))
    ssrn = norm(' '.join(pages(SSRN)))
    supp = norm(' '.join(pages(DELIVERED / 'Paper1_JEDC_online_supplement.pdf')))
    want = [n.num(f['run2'][K][e]) for K in ('K2', 'K3') for e in ('lo', 'hi')]
    want += [n.num(f['run1'][K][e]) for K in ('K2', 'K3') for e in ('lo', 'hi')]
    want += [n.num(f['run3'][K][e]) for K in ('K2', 'K3') for e in ('lo', 'hi')]
    want += [n.num(v) for K in ('K2', 'K3') for c in f['run3'][K]['ci'].values() for v in c]
    want += [n.num(f['run4'][K][e]) for K in ('K2', 'K3') for e in ('lo', 'hi')]
    want += [n.num(v) for K in ('K2', 'K3') for c in f['run4'][K]['ci'].values() for v in c]
    want += [n.num(v, 1) for a in n.STATIONARY for v in f['run4']['kurt'][a].values()]
    run4 = 'Run 4: the registered archive, stationary bootstrap'
    run3 = 'Run 3: the registered archive'
    miss = [w for w in want if w not in tech or w not in ssrn]
    title = 'The sample requirement without the Gaussian draw'
    kept = all(w in supp for w in ('-6.01', '-9.81', '-6.22', '-9.96', 'Test opened once',
                                   'use the pre-specified covariance-matched Gaussian CLT draw'))
    ok = (not miss and title in tech and title in ssrn and kept and 'post hoc' in tech and 'not registered' in tech
          and run3 in tech and run3 in ssrn and run4 in tech and run4 in ssrn)
    return ok, (f'section in appendix and SSRN file: {title in tech and title in ssrn}; run 3 block in both: '
                f'{run3 in tech and run3 in ssrn}; run 4 block in both: {run4 in tech and run4 in ssrn}; slopes and interval ends missing: {miss or "none"}; registered '
                f'Table S2 text unchanged: {kept}')


def _scipy_python():
    """An interpreter with numpy and scipy: SCIPY_PYTHON if set, else this one, else the usual local installs."""
    import os, shutil, subprocess
    for exe in (os.environ.get('SCIPY_PYTHON'), sys.executable, '/opt/anaconda3/bin/python', '/usr/bin/python3',
                shutil.which('python3')):
        if exe and subprocess.run([exe, '-c', 'import numpy, scipy'], capture_output=True).returncode == 0:
            return exe
    return None


def t6_1():
    """Reproducibility: raw_return_penalty.py is run again from its seeds, in a fresh process, to a scratch file.
    Every number of the table of Section 7 must agree with the fresh output to 3 significant digits, the strings
    printed in the paper must be the ones the fresh output gives, and they must be in the delivered PDF."""
    import json, subprocess, tempfile
    import returns_table_1204 as r
    saved = r.load()
    exe = _scipy_python()
    if exe is None:
        return False, 'no interpreter with scipy found (set SCIPY_PYTHON)'
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / 'again.json'
        run = subprocess.run([exe, str(r.THEORY / 'raw_return_penalty.py'), str(out)], capture_output=True, text=True)
        if run.returncode:
            return False, 'script failed: ' + run.stderr[-300:]
        fresh = json.loads(out.read_text())
        stdout = dict(line.split()[1:3] for line in run.stdout.splitlines() if line.startswith('TABLE '))
    worst = max(abs(float(stdout[k]) - v) / abs(v) for k, v in saved['table'].items())
    same_strings = _same_strings(r.strings(fresh['table']), r.strings(saved['table']))
    norm = lambda t: re.sub(r'(\d) \.(\d)', r'\1.\2', re.sub(r'\s+', ' ', t.replace('\u2212', '-')))  # '0 .082'
    main = norm(' '.join(pages(DELIVERED / 'Paper1_JEDC_main.pdf')))
    s = r.strings()
    s.update(r.as_defined_strings())  # blind panel round 4: Table 3 from the 200-record as-defined run
    plain = lambda v: re.sub(r' \\times 10\^\{(\d+)\}', r' x 10\1', v.replace('{,}', ','))
    want = [plain(s[k]) for k in ('fisher_lo', 'fisher_hi', 'x500', 'r500_root', 'r8m', 'r32m', 'x1k')]
    # 12 December 2026 (task F4 of the revision plan): the calendar-year extrapolations left the table, and a row gives the
    # two lag depths that can be computed from declared bounds
    lag = json.loads((HERE.parents[1] / 'p1_theory/feasible_lag_choice_1212_results.json').read_text())
    arms = next(x for x in lag['rows'] if x['T'] == 32000000)['arms']
    want += [f"{arms['sharp']['Lprime']}", f"{arms['simple']['Lprime']:,}", f"{arms['sharp']['n_no_fallback'] / 2:g}%"]
    title = 'Observable returns and unobservable pricing errors'
    i = main.find('Learning the uniform cut from pricing errors and from returns')
    block = main[i:i + 3500]
    miss = [w for w in want if w not in block]
    env = (fresh['python'], fresh['numpy'], fresh['scipy']) == (saved['python'], saved['numpy'], saved['scipy'])
    ok = worst < 5e-4 and same_strings and not miss and title in main and i >= 0
    return ok, (f'{len(saved["table"])} table numbers re-run with {exe} (python {fresh["python"]}, numpy '
                f'{fresh["numpy"]}, scipy {fresh["scipy"]}; same versions as the saved run: {env}); largest relative '
                f'difference {worst:.2e}; printed strings identical: {same_strings}; subsection and table in the main '
                f'PDF: {title in main and i >= 0}; table numbers missing from the PDF: {miss or "none"}')


def t6_2():
    """The stale simulation line is gone from the supplement and the candid sentences are in the abstract and the
    introduction."""
    import returns_table_1204 as r
    supp = (HERE / 'Paper1_JEDC_online_supplement.tex').read_text()
    main = _main_tex()
    a, b = main.find('\\begin{abstract}'), main.find('\\end{abstract}')
    ok = (r.old_d() not in supp and r.new_d() in supp and 'thousands of times less information' in main[a:b]
          and r.intro_sentence() in main and r.OLD_PARAGRAPH not in main)
    return ok, (f'old line (d) gone: {r.old_d() not in supp}; new line (d) present: {r.new_d() in supp}; abstract '
                f'sentence: {"thousands of times less information" in main[a:b]}; introduction sentence: '
                f'{r.intro_sentence() in main}')


def t7_1():
    """Proposition S20.1 is stated and discussed as a theorem (in main Section 7 until 12 December 2026; since then, by
    task I2 of the revision plan of that day, in the supplement section on responses and instruments, which main Section
    7.7 summarizes); every stylized policy is mapped to an instrument in force (or the paper says that none has that
    form); that text, main Section 7.7 and Section 1 name the venues without verified tags; no reference or citation is undefined in any of the five LaTeX logs; the question marks of an
    unresolved reference appear nowhere in the delivered PDFs."""
    import re
    import instruments_1204 as m
    main = _main_tex()
    supp = (HERE / 'Paper1_JEDC_online_supplement.tex').read_text()
    tech = (HERE / 'Paper1_Technical_Appendix.tex').read_text()
    a, b = main.find(r'\section{What supervisors need}'), main.find(r'\section{Magnitudes}')
    sec7 = main[a:b]
    i, j = main.find(r'\section{Introduction}'), main.find(r'\section{Related literature')
    sec1 = main[i:j] if 0 <= i < j else main[:a]
    stated = (r'\begin{theorem}[Charges, taxes and caps]\label{n:instruments}' in sec7
              and all(x in sec7 for x in (r'\emph{Smooth charge.}', r'\emph{Exit.}', r'\emph{Cap.}', r'$O_P(T_{\mathrm{rec}}^{-1/2})$',
                                          r'(\Delta\eta)^{-(4K-2)}', r'Proposition~\ref{S-thm:instruments}(i), (iii)')))
    kept = (r'\label{thm:instruments}' in supp and r'Proof of Proposition~\ref{prop:instrument_bound}' in supp
            and r'Thm.~\ref{n:instruments} (Prop.\ \ref{thm:instruments})' in supp)
    numbers = [x for f in ('main', 'online_supplement') for x in
               re.findall(r'\\newlabel\{n:(separation|target|eqcut|exactrate|pilot|fee|relabelmain|crowding|instruments)\}'
                          r'\{\{([S0-9.]+)\}', (HERE / f'Paper1_JEDC_{f}.aux').read_text())]
    numbering = dict(numbers) == {'separation': '7.1', 'target': '7.2', 'eqcut': '7.3', 'exactrate': '7.4',
                                  'pilot': '7.5', 'fee': '7.6', 'relabelmain': 'S22.1', 'crowding': 'S22.2', 'instruments': 'S22.3'}
    short = (HERE / 'Paper1_JEDC_main.tex').read_text()
    k = short.index(r'\label{sec:respond}')
    summary = all(v in short[k:short.index(r'\subsection', k)] for v in ('decentralized exchanges', 'off-exchange pools', 'omnibus accounts',
                                                                        r'Theorem~\ref{S-n:instruments}'))
    x, y = tech.find(r'\label{tab:instrumentmap}'), tech.find(r'\end{longtable}', tech.find(r'\label{tab:instrumentmap}'))
    rows = {r.split('&')[0].strip().split('\n')[-1].strip(): [c.strip() for c in r.split('&')[1:]]
            for r in tech[x:y].split(r'\\') if r.count('&') == 3}
    mapped = all(p in rows and len(rows[p]) == 3 and all(len(c) > 15 for c in rows[p]) for p in m.POLICIES)
    venues7 = all(v in sec7 for v in m.UNTAGGED)
    venues1 = all(v in sec1 for v in ('decentralized exchanges', 'off-exchange pools', 'omnibus accounts',
                                      'sub-accounts'))
    logs = ['Paper1_JEDC_main', 'Paper1_JEDC_main_anon', 'Paper1_JEDC_online_supplement',
            'Paper1_JEDC_online_supplement_anon', 'Paper1_Technical_Appendix']
    undefined = {n: len(re.findall(r'(Reference|Citation) `[^\']*\' on page \d+ undefined|undefined references',
                                   (HERE / (n + '.log')).read_text(errors='replace'))) for n in logs}
    marks = sum(t.count('??') for pdf in (SSRN, ANON, DELIVERED / 'Paper1_Technical_Appendix.pdf') for t in pages(pdf))
    pdf = ''.join(' '.join(pages(DELIVERED / 'Paper1_JEDC_online_supplement.pdf')).split())      # PDF text, spaces removed
    in_pdf = 'TheoremS22.3(Charges,taxesandcaps)' in pdf and 'Institutionalmapping' in pdf
    ok = (summary and stated and kept and numbering and mapped and venues7 and venues1 and not any(undefined.values())
          and marks == 0 and in_pdf)
    return ok, (f'theorem stated with its three parts: {stated}; main Section 7.7 summarizes it and names the venues: {summary}; proposition and proof kept in the '
                f'supplement, claims-register row present: {kept}; Section 7 numbering {dict(numbers)}: {numbering}; '
                f'policies mapped in Table tab:instrumentmap: {sorted(rows)} -> {mapped}; Section 7 names '
                f'{list(m.UNTAGGED)}: {venues7}; Section 1 names them: {venues1}; undefined references or citations '
                f'per log: {undefined}; "??" in the delivered PDFs: {marks}; "Theorem S22.3 (Charges, taxes and caps)" '
                f'and the mapping paragraph in Paper1_JEDC_online_supplement.pdf: {in_pdf}')


_LUCAS = {}


def _lucas_fresh():
    """lucas_critique_check.py run again in a fresh process to a scratch file (once per test session)."""
    import json, subprocess, tempfile
    import lucas_1204 as m
    if not _LUCAS:
        exe = _scipy_python()
        if exe is None:
            _LUCAS['error'] = 'no interpreter with scipy found (set SCIPY_PYTHON)'
        else:
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / 'again.json'
                run = subprocess.run([exe, str(m.THEORY / 'lucas_critique_check.py'), str(out)], capture_output=True,
                                     text=True)
                if run.returncode:
                    _LUCAS['error'] = 'script failed: ' + run.stderr[-300:]
                else:
                    _LUCAS.update(fresh=json.loads(out.read_text()), exe=exe)
    return _LUCAS


def _lucas_lean(names):
    return _lean_revision(74, names)


def _lean_revision(rev, names):
    """Compile PublicationRevision<rev>.lean and its Axioms file now (needs LEAN_OLEAN, the folder of compiled
    revision files) and return (ok, text): ok if the run exits 0 with warnings as errors and every name has the
    standard axioms only."""
    import os, subprocess
    olean = os.environ.get('LEAN_OLEAN')
    if CI_MODE and not olean:
        return True, LEAN_ELSEWHERE
    if not olean:
        return False, 'not run (set LEAN_OLEAN)'
    lake_dir = Path(os.environ.get('PAPER1_LAKE_DIR', str(LAKE_DIR)))
    env = dict(os.environ, PATH=str(Path.home() / '.elan' / 'bin') + os.pathsep + os.environ['PATH'])
    run = subprocess.run(['lake', 'env', 'bash', '-c',
                          f'export LEAN_PATH="{olean}:$LEAN_PATH"; lean -DwarningAsError=true --root={LEAN_DIR} '
                          f'-o {olean}/PublicationRevision{rev}.olean {LEAN_DIR}/PublicationRevision{rev}.lean && '
                          f'lean -DwarningAsError=true --root={LEAN_DIR} '
                          f'{LEAN_DIR}/PublicationRevision{rev}Axioms.lean'],
                         cwd=lake_dir, env=env, capture_output=True, text=True)
    receipts = dict(re.findall(rf"'Paper1Revision{rev}\.([^']+)' depends on axioms: \[([^\]]*)\]", run.stdout))
    clean = [n for n in names if n in receipts and {x.strip() for x in receipts[n].split(',')} <= STANDARD]
    ok = run.returncode == 0 and len(clean) == len(names) and 'sorryAx' not in run.stdout
    return ok, f'exit {run.returncode}, {len(clean)} of {len(names)} receipts with the standard axioms only'


def _moved_refs(text, doc='tech'):
    import plan16_1212
    return plan16_1212.moved_refs(text, doc)


def _lucas_in_paper():
    """The section, the proposition, the table and the pointers are in the built documents."""
    import lucas_1204 as m
    tech = (HERE / 'Paper1_Technical_Appendix.tex').read_text()
    main = _main_tex()
    supp = (HERE / 'Paper1_JEDC_online_supplement.tex').read_text()
    aux = (HERE / 'Paper1_Technical_Appendix.aux').read_text()
    number = re.search(r'\\newlabel\{prop:lucas\}\{\{([^}]*)\}', aux)
    number = number.group(1) if number else None
    ref = _moved_refs  # statements moved to the supplement on 12 December 2026: only their reference changes
    section = ref(m.tex_section()) in tech and ref(m.newlean_row()) in tech
    pointers = m.MAIN_NEW_PAPER in main and m.MAIN_NEW_HOLD in main and m.SUPP_NEW in supp
    mapping = m.MAPPING_ROW_74 in (HERE / 'lean_mapping_table.tex').read_text() and f'Proposition {number},' in m.MAPPING_ROW_74
    pdf = ''.join(' '.join(pages(DELIVERED / 'Paper1_Technical_Appendix.pdf')).split())
    in_pdf = f'Proposition{number}(Endogenousrules)' in pdf and 'Tradingrulesthatrespondtopolicy' in pdf
    in_ssrn = 'Tradingrulesthatrespondtopolicy' in ''.join(' '.join(pages(SSRN)).split())
    ok = section and pointers and mapping and in_pdf and in_ssrn
    return ok, (f'section, proposition and register row in the Technical Appendix: {section}; pointers in Section 7.8 '
                f'and the supplement: {pointers}; proposition number {number}, archive mapping row: {mapping}; in the '
                f'appendix PDF: {in_pdf}; in Paper1_SSRN.pdf: {in_ssrn}')


def t8_1():
    """Boundary limit. Numerically: the script is run again; with both classes' (beta, b) scaled by lam, the largest
    difference from the fixed-rule economy over the kernel (Theorem 4.1), the price impulse response, the budget and
    the divergence rate of the price law (Theorem 6.2) and the dealer-equilibrium post-cut budget (Theorem 7.3) must
    be below 1e-10 at lam = 1e13 and exactly zero at lam = infinity, the bound |phi - 1| <= 4 nu / b must hold in
    every row, and the strings printed in the paper must be the ones the fresh run gives. Algebraically: the Lean
    statements rigid_bound, rigid_bound_four and rigid_limit compile with the standard axioms only."""
    import lucas_1204 as m
    got = _lucas_fresh()
    if 'error' in got:
        return False, got['error']
    a = got['fresh']['T8_1']
    numeric = (a['largest_at_1e13'] < 1e-10 and a['largest_at_infinity'] == 0.0
               and all(r['bound_holds'] for r in a['rows']) and a['passed'])
    same = _same_strings(m.strings(got['fresh']), m.strings())
    lean_ok, lean = _lucas_lean(('rigid_bound', 'rigid_bound_four', 'rigid_limit'))
    paper_ok, paper = _lucas_in_paper()
    ok = numeric and same and lean_ok and paper_ok
    return ok, (f'fresh run with {got["exe"]}: largest difference {a["largest_at_1e13"]:.3e} at lam = 1e13 (limit '
                f'1e-10), {a["largest_at_infinity"]} at infinity, bound holds in all {len(a["rows"])} rows: {numeric}; '
                f'printed strings identical to the fresh run: {same}; Lean (rigid_bound, rigid_bound_four, '
                f'rigid_limit): {lean}; {paper}')


def t8_2():
    """Non-identification counterexample. The script is run again: two economies with two classes each, the same
    pre-policy scales and memories and different risk parameters, solved forward. Pass: the divergence rate between
    the two pre-policy price laws is exactly 0, the two kernels are identical, and the budgets under the charge
    differ by more than 0.1. The Lean statements of non-identification compile with the standard axioms only."""
    import lucas_1204 as m
    got = _lucas_fresh()
    if 'error' in got:
        return False, got['error']
    b = got['fresh']['T8_2']
    eA, eB = b['economies']['A'], b['economies']['B']
    numeric = (b['pre_policy_kl_rate'] == 0.0 and b['pre_policy_kernel_difference'] == 0.0 and b['budget_gap'] > 0.1
               and eA['q_pre'] == eB['q_pre'] and eA['b'] != eB['b'] and max(eA['residual'], eB['residual']) < 1e-12)
    same = _same_strings(m.strings(got['fresh']), m.strings())
    lean_ok, lean = _lucas_lean(m.LEAN_NAMES)
    ok = numeric and same and lean_ok
    return ok, (f'pre-policy divergence rate {b["pre_policy_kl_rate"]}, kernel difference '
                f'{b["pre_policy_kernel_difference"]}; budgets under the charge {eA["budget_post"]:.6f} and '
                f'{eB["budget_post"]:.6f}, gap {b["budget_gap"]:.6f} (limit 0.1); fixed-point residuals '
                f'{eA["residual"]:.1e}, {eB["residual"]:.1e}: {numeric}; printed strings identical to the fresh run: '
                f'{same}; Lean, all {len(m.LEAN_NAMES)} statements: {lean}')


_HET = {}


def _het_fresh():
    """heterogeneous_impact_check.py run again in a fresh process to a scratch file (once per test session)."""
    import json, subprocess, tempfile
    import hetimpact_1204 as m
    if not _HET:
        exe = _scipy_python()
        if exe is None:
            _HET['error'] = 'no interpreter with scipy found (set SCIPY_PYTHON)'
        else:
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / 'again.json'
                run = subprocess.run([exe, str(m.THEORY / 'heterogeneous_impact_check.py'), str(out)],
                                     capture_output=True, text=True)
                if run.returncode:
                    _HET['error'] = 'script failed: ' + run.stderr[-300:]
                else:
                    _HET.update(fresh=json.loads(out.read_text()), exe=exe)
    return _HET


def _het_in_paper():
    import hetimpact_1204 as m
    tech = (HERE / 'Paper1_Technical_Appendix.tex').read_text()
    main = _main_tex()
    supp = (HERE / 'Paper1_JEDC_online_supplement.tex').read_text()
    number = re.search(r'\\newlabel\{prop:hetimpact\}\{\{([^}]*)\}', (HERE / 'Paper1_Technical_Appendix.aux').read_text())
    number = number.group(1) if number else None
    section = m.tex_section() in tech and m.newlean_row() in tech
    pointers = m.MAIN_NEW in main and m.SUPP_NEW in supp
    mapping = (m.MAPPING_ROW_75 in (HERE / 'lean_mapping_table.tex').read_text()
               and f'Proposition {number},' in m.MAPPING_ROW_75)
    pdf = ''.join(' '.join(pages(DELIVERED / 'Paper1_Technical_Appendix.pdf')).split())
    in_pdf = f'Proposition{number}(Class-specificimpact)' in pdf and 'Class-specificpriceimpact' in pdf
    in_ssrn = 'Class-specificpriceimpact' in ''.join(' '.join(pages(SSRN)).split())
    ok = section and pointers and mapping and in_pdf and in_ssrn
    return ok, (f'section, proposition and register row in the Technical Appendix: {section}; pointers in Section 8.2 '
                f'and the supplement: {pointers}; proposition number {number}, archive mapping row: {mapping}; in the '
                f'appendix PDF: {in_pdf}; in Paper1_SSRN.pdf: {in_ssrn}')


def t9_1():
    """Homogeneous reduction. The script is run again. With kappa_i = lam for every class, the kernel, the price
    impulse response, the spectrum and the budget computed class by class must equal the common-impact objects
    (Theorem 4.1), the dealer equilibrium roots with execution shares 1 must equal those of the main-text routine
    (Theorem 5.1), and the hard pair must keep its matched moments (Theorem 6.1): every difference at most 1e-12.
    Symbolically: the Lean statements impactKernel_common and impactBudget_common, and the other nine statements of
    PublicationRevision75.lean, compile with the standard axioms only."""
    import hetimpact_1204 as m
    got = _het_fresh()
    if 'error' in got:
        return False, got['error']
    a = got['fresh']['T9_1']
    numeric = a['passed'] and a['largest_difference'] <= 1e-12 and all(x['same_count'] for x in a['dealer'])
    same = _same_strings(m.strings(got['fresh']), m.strings())
    lean_ok, lean = _lean_revision(75, m.LEAN_NAMES)
    paper_ok, paper = _het_in_paper()
    ok = numeric and same and lean_ok and paper_ok
    return ok, (f'fresh run with {got["exe"]}: largest difference {a["largest_difference"]:.3e} over {len(a["rows"])} '
                f'kernel/impulse/budget/spectrum cases, {len(a["dealer"])} dealer equilibria and '
                f'{len(a["hard_pair"])} hard pairs (limit 1e-12): {numeric}; printed strings identical to the fresh '
                f'run: {same}; Lean, all {len(m.LEAN_NAMES)} statements: {lean}; {paper}')


def t9_2():
    """Sign-heterogeneity calibration. The script is run again with its fixed seed. Two three-class economies with
    kappa_Dealer < 0 < kappa_Foreign < kappa_Trust; the first uses the Taiwan point estimates that the paper prints
    (checked here against the main text and the supplement). Pass: in both a stationary law exists (spectral radius
    below one and every root outside the unit circle), the budget is below one, and every standardized difference
    between simulated autocovariances and those computed from the impact-weighted kernel is below 4 in absolute
    value (the rule fixed before the first run)."""
    import hetimpact_1204 as m
    got = _het_fresh()
    if 'error' in got:
        return False, got['error']
    c = got['fresh']['T9_2']
    main = _main_tex()
    supp = (HERE / 'Paper1_JEDC_online_supplement.tex').read_text()
    printed = (all(x in main for x in m.PRINTED_MAIN) and m.PRINTED_SUPP in supp and m.PRINTED_WALD in supp
               and {k: c['designs']['C1'][k] for k in m.PRINTED_C1} == m.PRINTED_C1)
    rows = {}
    for name, v in c['designs'].items():
        kF, kT, kD = v['kappa']
        rows[name] = dict(signs=kD < 0 < kF < kT, exists=v['stationary_law_exists'] and v['spectral_radius'] < 1
                          and v['smallest_root_modulus'] > 1, budget=v['budget'], max_abs_z=v['max_abs_z'])
    numeric = (not c['dry_run'] and c['passed'] and (c['reps'], c['T'], c['seed']) == (400, 20000, 20261204)
               and all(r['signs'] and r['exists'] and r['budget'] < 1 and r['max_abs_z'] < 4 for r in rows.values()))
    same = _same_strings(m.strings(got['fresh']), m.strings())
    ok = numeric and printed and same
    return ok, ('; '.join(f'{n}: signs {r["signs"]}, stationary law {r["exists"]}, budget {r["budget"]:.6f}, largest '
                          f'|z| {r["max_abs_z"]:.3f} (limit 4)' for n, r in rows.items())
                + f'; {c["reps"]} paths of length {c["T"]}, seed {c["seed"]}: {numeric}; design C1 equals the '
                f'estimates printed in the main text and the supplement: {printed}; printed strings identical to the '
                f'fresh run: {same}')


_AGG = {}


def _agg_fresh():
    """temporal_aggregation_check.py repeated in a fresh process, same seed and panel, to a scratch file (once per
    test session)."""
    import json, subprocess, tempfile
    import aggregation_1204 as m
    if not _AGG:
        exe = _scipy_python()
        if exe is None:
            _AGG['error'] = 'no interpreter with scipy found (set SCIPY_PYTHON)'
        else:
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / 'again.json'
                run = subprocess.run([exe, str(m.THEORY / 'temporal_aggregation_check.py'), '--reproduce', str(out)],
                                     capture_output=True, text=True)
                if run.returncode:
                    _AGG['error'] = 'script failed: ' + run.stderr[-300:]
                else:
                    _AGG.update(fresh=json.loads(out.read_text()), exe=exe)
    return _AGG


def _agg_in_paper():
    import aggregation_1204 as m
    tech = (HERE / 'Paper1_Technical_Appendix.tex').read_text()
    main = _main_tex()
    supp = (HERE / 'Paper1_JEDC_online_supplement.tex').read_text()
    number = re.search(r'\\newlabel\{prop:aggregation\}\{\{([^}]*)\}',
                       (HERE / 'Paper1_Technical_Appendix.aux').read_text())
    number = number.group(1) if number else None
    section = m.tex_section() in tech and m.newlean_row() in tech
    pointers = m.MAIN_NEW in main and m.SUPP_NEW in supp and m.PRINTED_MAIN in main
    mapping = (m.MAPPING_ROW_76 in (HERE / 'lean_mapping_table.tex').read_text()
               and f'Proposition {number},' in m.MAPPING_ROW_76)
    pdf = ''.join(' '.join(pages(DELIVERED / 'Paper1_Technical_Appendix.pdf')).split())
    title = 'Dailyestimatesandfeedbackinsidetheday'
    in_pdf = f'Proposition{number}(Temporalaggregation)' in pdf and title in pdf
    in_ssrn = title in ''.join(' '.join(pages(SSRN)).split())
    ok = section and pointers and mapping and in_pdf and in_ssrn
    return ok, (f'section, proposition and register row in the Technical Appendix: {section}; pointers in Section 8.2 '
                f'and the supplement, Taiwan figure still printed: {pointers}; proposition number {number}, archive '
                f'mapping row: {mapping}; in the appendix PDF: {in_pdf}; in Paper1_SSRN.pdf: {in_ssrn}')


def t10_1():
    """Aggregation simulation. The script is run again with its fixed seed. A stationary one-minute market with
    budget 0.75 (one class, a = 0, memory half-life 60 minutes: the primary design fixed in the script before any
    value was computed) is simulated for 300 stocks over 1,000 trading days of 390 minutes, aggregated to daily
    closes and daily flows, and passed through the daily estimator with stock fixed effects. Pass: the panel estimate
    of the daily feedback lies in [0.0005, 0.01]. The companions (half-lives 5 and 390 minutes) are reported with
    their outcome; they are not part of the pass rule. Also required: the fresh run equals the saved results number
    by number, the printed strings are those of the fresh run, the deterministic checks of the proposition and of
    the fold calibration hold (V < 2 sigma_F^2 on every row, budget below one at the fold), the ten Lean statements
    of PublicationRevision76.lean compile with the standard axioms only, and the section is in the built papers."""
    import json
    import aggregation_1204 as m
    got = _agg_fresh()
    if 'error' in got:
        return False, got['error']
    fresh, saved = got['fresh'], json.loads(m.RES.read_text())
    c, f = fresh['part_c'], fresh['part_d']
    p = c['primary']
    design = (not fresh['dry'] and (p['S'], p['half_life'], c['n_days'], c['n_stocks'], c['minutes_per_day'],
                                    c['seed']) == (0.75, 60, 1000, 300, 390, 20261204)
              and c['window'] == [0.0005, 0.01])
    inside = 0.0005 <= p['panel']['U_hat'] <= 0.01
    fold = f['passed'] and all(row['V_over_sF2'] < 2 for row in f['rows']) and f['rows'][-1]['S_star'] < 1
    checks = fresh['part_a']['passed'] and fold
    same_numbers = _same_numbers(fresh, saved)
    same = _same_strings(m.strings(fresh), m.strings())
    lean_ok, lean = _lean_revision(76, m.LEAN_NAMES)
    paper_ok, paper = _agg_in_paper()
    comps = '; '.join(f"half-life {x['half_life']}: panel {x['panel']['U_hat']:.3g} (s.e. {x['bootstrap_se']:.2g}, "
                      f"population {x['population']['U_hat']:.3g}), inside the window: {x['in_window']}"
                      for x in c['companions'])
    ok = design and inside and checks and same_numbers and same and lean_ok and paper_ok
    return ok, (f'fresh run with {got["exe"]}: primary design S = {p["S"]}, half-life {p["half_life"]} minutes, '
                f'{c["n_stocks"]} stocks, {c["n_days"]} days, seed {c["seed"]}: {design}; daily panel estimate '
                f'{p["panel"]["U_hat"]:.6f} (bootstrap s.e. {p["bootstrap_se"]:.6f}, population value '
                f'{p["population"]["U_hat"]:.6f}) in [0.0005, 0.01]: {inside}; companions, not part of the rule: '
                f'{comps}; proposition checks and fold calibration (largest V/sigma_F^2 '
                f'{max(row["V_over_sF2"] for row in f["rows"]):.4f}, budget at the fold {f["rows"][-1]["S_star"]:.4f}): '
                f'{checks}; fresh run equals the saved results: {same_numbers}; printed strings identical: {same}; '
                f'Lean, all {len(m.LEAN_NAMES)} statements: {lean}; {paper}')


_STAT = {}


def _stat_fresh():
    """p1_stationarity_checks.py repeated in fresh processes with its fixed seeds (the placebo and over-differencing
    parts, and the simulation at the saved distributed-lag estimates), to scratch files (once per test session)."""
    import json, subprocess, tempfile
    import stationarity_1204 as m
    if not _STAT:
        exe = _scipy_python()
        if exe is None:
            _STAT['error'] = 'no interpreter with scipy found (set SCIPY_PYTHON)'
        else:
            with tempfile.TemporaryDirectory() as tmp:
                a, b = Path(tmp) / 'local.json', Path(tmp) / 'horizon.json'
                script = str(m.EMP / 'p1_stationarity_checks.py')
                for args in (['--reproduce', str(a)], ['--a3', '--reproduce', str(b)]):
                    run = subprocess.run([exe, script] + args, capture_output=True, text=True, cwd=str(m.EMP))
                    if run.returncode:
                        _STAT['error'] = 'script failed: ' + run.stderr[-300:]
                        return _STAT
                _STAT.update(local=json.loads(a.read_text()), horizon=json.loads(b.read_text()), exe=exe)
    return _STAT


def _stat_offline_tests():
    """The two offline tests of the data part (synthetic economies; simulated exchange responses)."""
    import subprocess
    import stationarity_1204 as m
    exe = _scipy_python()
    if exe is None:
        return False, 'no interpreter with scipy found (set SCIPY_PYTHON)'
    out = []
    for name in ('test_p1_stationarity_checks.py', 'test_p1_stationarity_notebook.py'):
        run = subprocess.run([exe, str(m.EMP / name)], capture_output=True, text=True, cwd=str(m.EMP))
        out.append(run.returncode == 0)
    return all(out), f'offline tests of the per-stock code and of the notebook: {out}'


def t11_1():
    """White-noise placebo. Panels with no feedback (flows independent of prices) pass through the preprocessing and
    the estimator of the Taiwan calibration, unchanged. Rule fixed in the script before the run: PASS if the absolute
    mean over 20 panels of the sum of the five price coefficients is below 0.02 in the design "random walk,
    first-differenced proxy" (the cleaned pipeline on a price with a unit root). Reported with it: white noise through
    the registered proxy (the test as the plan words it) and a random walk through the registered proxy. Also
    required: the script, run again with its seeds, equals the saved results number by number; the printed strings
    are those of the fresh run; the section and its pointers are in the built papers."""
    import json
    import stationarity_1204 as m
    got = _stat_fresh()
    if 'error' in got:
        return False, got['error']
    saved_l, saved_h = json.loads(m.LOC.read_text()), json.loads(m.HOR.read_text())
    drop = lambda d: {k: v for k, v in d.items() if k != 'computed_utc'}
    same_numbers = (_same_numbers(drop(got['local']), drop(saved_l))
                    and _same_numbers(drop(got['horizon']), drop(saved_h)))
    a1 = got['local']['A1']
    v = {k: a1[k]['sum_a']['mean'] for k in ('rw_differenced', 'wn_trailing', 'rw_trailing')}
    rule = abs(v['rw_differenced']) < 0.02 and a1['T11_1_passed']
    same = _same_strings(m.strings(got['local'], got['horizon']), m.strings())
    tech = (HERE / 'Paper1_Technical_Appendix.tex').read_text()
    section = m.tex_section() in tech
    pointers = (m.MAIN_NEW in _main_tex()
                and m.SUPP_NEW in (HERE / 'Paper1_JEDC_online_supplement.tex').read_text())
    title = 'Thetrailing-meanfilterandthesignoftheforeignresponse'
    in_pdf = title in ''.join(' '.join(pages(DELIVERED / 'Paper1_Technical_Appendix.pdf')).split())
    in_ssrn = title in ''.join(' '.join(pages(SSRN)).split())
    ok = rule and same_numbers and same and section and pointers and in_pdf and in_ssrn
    return ok, (f'fresh run with {got["exe"]}: 300 stocks, 982 days, 20 panels, seed 20261204; sum of the five price '
                f'coefficients, mean over panels: random walk with the first-differenced proxy {v["rw_differenced"]:.4f} '
                f'(rule: absolute value below 0.02: {rule}); white noise with the registered proxy '
                f'{v["wn_trailing"]:.4f} (below 0.02: {abs(v["wn_trailing"]) < 0.02}); random walk with the registered '
                f'proxy {v["rw_trailing"]:.4f} (below 0.02: {abs(v["rw_trailing"]) < 0.02}; the registered '
                f'specification stays in the paper, with this value printed beside it); fresh run equals the saved '
                f'results: {same_numbers}; printed strings identical: {same}; section in the Technical Appendix: '
                f'{section}; pointers in Section 8.3 and the supplement: {pointers}; in the appendix PDF: {in_pdf}; '
                f'in Paper1_SSRN.pdf: {in_ssrn}')


def _stat_colab():
    import json
    import stationarity_1204 as m
    path = m.EMP / 'results' / 'p1_stationarity_results.json'
    return json.loads(path.read_text()) if path.exists() else None


def _panel_printed():
    """The per-stock paragraphs and Tables T-panelstat and T-panelresp: every printed string of
    stationarity_1204.panel_strings() is in the Technical Appendix source and, as text, in its PDF."""
    import re
    import stationarity_1204 as m
    P = m.panel_strings()
    tex = (HERE / 'Paper1_Technical_Appendix.tex').read_text()
    cells = [c for rows in (P['stat_rows'], P['resp_rows'], P['lp_rows']) for row in rows for c in row[1:] if c != '--']
    cells += [P[k] for k in ('F_lev', 'F_inn', 'F_fd', 'F_enc_lev', 'F_enc_chg', 'proxy_adf', 'proxy_kpss',
                             'kpss_F_rejects', 'new_lev', 'new_fd', 'rho1', 'responses')]
    missing = [c for c in cells if c not in tex]
    squash = lambda x: re.sub(r'\s+', '', x.replace('\u2212', '-'))
    pdf = squash(' '.join((pg.extract_text() or '') for pg in
                          pypdf.PdfReader(str(DELIVERED / 'Paper1_Technical_Appendix.pdf')).pages))
    plain = lambda c: squash(c.replace('$', '').replace('\\%', '%').replace('{,}', ','))
    missing_pdf = [c for c in cells if plain(c) not in pdf]
    heads = all(h in tex for h in (r'\paragraph{The per-stock tests on the development panel.}', r'\paragraph{Unit roots.}',
                                   r'\paragraph{The sign of the foreign response on the panel.}',
                                   r'\label{tab:panelstat}', r'\label{tab:panelresp}'))
    gone = 'What was not run' not in tex
    return (not missing and not missing_pdf and heads and gone,
            f'printed strings checked {len(cells)}, missing in the source {missing}, in the PDF {missing_pdf}; '
            f'paragraphs and both tables present: {heads}; the "not run" paragraph is gone: {gone}'), P


def _panel_run():
    """The results file was written by the committed code on the development period, and the fetch record shows no
    request outside 2013-2016."""
    import hashlib
    import json
    import stationarity_1204 as m
    res, fetch = json.loads(m.RES.read_text()), json.loads(m.FETCH.read_text())
    code = all(hashlib.sha256((m.EMP / name).read_bytes()).hexdigest() == h for name, h in res['source_sha256'].items())
    period = res['period'] == ['20130102', '20161230'] and res['n_days'] == 982
    clean = (fetch['dates_after_development_period'] == 0 and fetch['dates_before_2013'] == 0
             and fetch['last_date_requested'] <= '20161231' and fetch['hosts'] == ['https://www.twse.com.tw'])
    return (code and period and clean,
            f'results written by the committed scripts (4 hashes): {code}; period {res["period"]}, {res["n_days"]} days; '
            f'{fetch["responses"]} responses fetched, dates requested {fetch["first_date_requested"]} to '
            f'{fetch["last_date_requested"]}, after 2016: {fetch["dates_after_development_period"]}')


def t11_2():
    """Stationarity gate. Rule fixed in p1_stationarity_checks.py: PASS if, for every class, more than 90% of stocks
    have an own persistence estimate below one in absolute value and an ADF p-value below 0.05 (first-differenced
    specification). Run once on 4 December 2026 on the development panel (2013-2016), which was fetched again for it;
    the test reads the saved results, checks that the committed code wrote them and that nothing after 2016 was
    requested, and that the paper prints them."""
    res = _stat_colab()
    code_ok, code = _stat_offline_tests()
    if res is None:
        return False, ('NOT RUN: the results file of the per-stock tests is not in results/; ' + code)
    ps = res['per_stock']
    shares = {c: ps['rules']['differenced'][c]['share_abs_r_below_1_and_adf'] for c in ps['rules']['differenced']}
    adf = {c: ps['series'][c]['share_adf_p_below_0_05'] for c in shares}
    kpss = {c: ps['series'][c]['share_kpss_p_above_0_05'] for c in shares}
    run_ok, run = _panel_run()
    (pr_ok, pr), _ = _panel_printed()
    ok = bool(ps['T11_2_passed']) and all(v > 0.90 for v in shares.values()) and run_ok and code_ok and pr_ok
    r3 = lambda d: {c: round(v, 3) for c, v in d.items()}
    return ok, (f'{ps["stocks"]} stocks; share with |r| < 1 and ADF p < 0.05 by class: {r3(shares)} (rule: above '
                f'0.90 for every class); ADF p < 0.05: {r3(adf)}; KPSS p > 0.05: {r3(kpss)}; {run}; {pr}; {code}')


def t11_3():
    """Sign stability. Rule fixed in p1_stationarity_checks.py: PASS if the foreign response has the same sign under
    the registered level proxy and under the innovations of the proxy, with both 95% intervals excluding zero. Run
    once on 4 December 2026 on the development panel. The rule is not met: the signs differ. The test reports the
    figures, the pooled rule with both horizons and the local projections at lags 0, 1, 2, 3 and 5, and checks that
    the paper prints them and says that the rule is not met."""
    import json
    import stationarity_1204 as m
    res = _stat_colab()
    if res is None:
        return False, 'NOT RUN: the results file of the per-stock tests is not in results/'
    t3 = res['T11_3']
    a, b, c = t3['foreign_w_level'], t3['foreign_w_innovations'], t3['foreign_w_first_differenced']
    enc, lp = res['encompassing']['Foreign'], res['local_projections']['Foreign']
    r4 = lambda v: f'{v["est"]:.4f} [{v["ci95"][0]:.4f}, {v["ci95"][1]:.4f}]'
    (pr_ok, pr), P = _panel_printed()
    tex = (HERE / 'Paper1_Technical_Appendix.tex').read_text()
    said = ('The rule is not met: the sign of the foreign response is not stable across these specifications.' in tex)
    dev = json.loads(m.DEV.read_text())
    lev = dev['specs']['baseline']['bootstrap']['ci']['w_Foreign']
    fd = dev['specs']['first_differenced_all_days']['bootstrap']['ci']['w_Foreign']
    detail = (f'foreign response: level {r4(a)}, innovations {r4(b)}, first-differenced {r4(c)}; same sign with both '
              f'intervals excluding zero: {bool(t3["passed"])}; pooled rule: to the level {r4(enc["response_to_level"])}, '
              f'to the last change {r4(enc["response_to_last_change"])}; local projections at lags 0, 1, 2, 3, 5: '
              f'{ {h: round(lp[h]["est"], 4) for h in m.LP_LAGS} }; saved development estimates reproduced by the '
              f'rebuilt panel (level {lev["est"]:.4f}, first-differenced {fd["est"]:.4f}): {P["reproduces_saved"]}; '
              f'the paper says the rule is not met: {said}; {pr}')
    if not (pr_ok and said and P['reproduces_saved']):
        return False, 'the paper does not print the results as saved; ' + detail
    return bool(t3['passed']), detail


def t12_1():
    """Path A of Fix 12: a powered test on high-frequency tagged data. Second instruction of 4 December 2026: the
    authors allowed a post hoc on-chain pilot from public endpoints, with a clean fallback to the calibration and
    the registered holdout if the data cannot be had. The endpoints were asked once (onchain_pilot_probe.py; the
    record holds no trade). The test never reports PASS. It reports NOT RUN - FALLBACK TO OPTION 1 when the record
    shows why the pilot cannot be built (the public tape has no trader identity; fills with identity need an
    address; the historical archive of the other venue needs a paying account), the registered wallet record is
    still sealed, and the Technical Appendix says in words that the illustration was not run; FAIL otherwise."""
    import json
    import status_1204
    root = HERE.parents[2]
    h1 = json.loads((root / 'thesis/checks/prereg/H1_unlock.json').read_text())['opens']
    p1h = json.loads((root / 'ceiling_suite/p1_empirics/P1H_unlock.json').read_text())['opens']
    f = status_1204.probe_facts()                      # asserts the three facts of the record
    n_main = len(pypdf.PdfReader(str(DELIVERED / 'Paper1_JEDC_main.pdf')).pages)
    n_supp = len(pypdf.PdfReader(str(DELIVERED / 'Paper1_JEDC_online_supplement.pdf')).pages)
    flat = re.sub(r'\s+', '', ''.join(pages(SSRN)[n_main + n_supp:]))
    said = ('Ahigh-frequencyon-chainillustrationthatwasnotrun' in flat and 'Noon-chainresultentersthepaper' in flat
            and f"{f['per_day']:,}" in flat and f"{f['btc_equity']:,}" in flat)
    sealed = h1 == 0 and p1h == 0
    ok = said and sealed
    return ('NOT RUN - FALLBACK TO OPTION 1' if ok else False,
            f'probe record of 4 December 2026: public tape fields {f["fields"]} (trader identity: {f["identity"]}; '
            f'about {f["per_day"]:,} trades a day in the BTC market); fills without an address: HTTP '
            f'{f["fills_status"]}; market-making vault equity in that market about {f["btc_equity"]:,} USD; the '
            f'other venue\'s archive: HTTP {f["archive_status"]}, requester pays {f["requester_pays"]}; registered '
            f'wallet record sealed (counters H1 {h1}, P1H {p1h}): {sealed}; the appendix states that the '
            f'illustration was not run, with the two figures: {said}. No pilot was run; no power, root, impact or '
            f'lead-lag statistic exists')


def t12_2():
    """Path B of Fix 12: no holdout hypothesis test with power below 80% left in Paper1_SSRN.pdf. The authors'
    decision (second instruction of 4 December 2026) is that the registered holdout table stays word for word.
    The plan's first rule is therefore not met and the test never reports PASS. It reports INTENTIONAL
    TRANSPARENCY EXCEPTION when the table is in the supplement, its power is printed in the main text and beside the
    table, the account of the holdout calls it underpowered, and Table T3 labels the holdout Inconclusive /
    Underpowered; FAIL otherwise."""
    import status_1204
    n_main = len(pypdf.PdfReader(str(DELIVERED / 'Paper1_JEDC_main.pdf')).pages)
    n_supp = len(pypdf.PdfReader(str(DELIVERED / 'Paper1_JEDC_online_supplement.pdf')).pages)
    text = [re.sub(r'\s+', '', s) for s in pages(SSRN)]
    main, supp = ''.join(text[:n_main]), ''.join(text[n_main:n_main + n_supp])
    table = 'EveryregisteredoutcomeoftheTaiwanholdout' in supp
    # R4-012 (panel15_1206.py) added 'one-sided 5%' matching P1T_taiwan_spec alpha_one_sided=0.05.
    # 12 December 2026 (round 15): the main text prints the power of the registered statistic, and the sentence with
    # both figures stands with the full account of the holdout in the supplement
    power_main = ('Itspoweragainstfeedbackoftheestimatedsizewasabout10%' in main
                  and 'theirone-sided5%powerwasthereforeabout10%and4%' in supp)
    # 6 December: the sentence may straddle a page break in the PDF, so the source is read as well
    under = ('Theholdoutisunderpoweredagainstfeedbackofthissize' in supp
             or 'The holdout is underpowered against feedback of this size' in _main_tex())
    power_supp = 'power of 0.10 and 0.04'.replace(' ', '') in supp
    rows = dict(status_1204.facts((HERE / 'Paper1_Technical_Appendix.tex').read_text()))
    label = rows.get('Taiwan holdout') == status_1204.INCONCLUSIVE
    ok = table and power_main and under and power_supp and label
    return ('INTENTIONAL TRANSPARENCY EXCEPTION' if ok else False,
            f'holdout tests with power below 80% left in the file: 2 (the registered statistic and the '
            f'reverse-causality check; power 0.10 and 0.04 by the post hoc simulation), kept word for word by '
            f'the authors\' decision: table in the supplement {table}; power printed in the main text {power_main} '
            f'and beside the table {power_supp}; its account calls the holdout underpowered {under}; Table T3 '
            f'labels it "{rows.get("Taiwan holdout")}" {label}')


_ENF = {}


def _enf_fresh():
    """enforcement_check.py repeated in a fresh process, same seed, to a scratch file (once per test session)."""
    import json, subprocess, tempfile
    import enforcement_1204 as m
    if not _ENF:
        exe = _scipy_python()
        if exe is None:
            _ENF['error'] = 'no interpreter with scipy found (set SCIPY_PYTHON)'
        else:
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / 'again.json'
                run = subprocess.run([exe, str(m.THEORY / 'enforcement_check.py'), '--reproduce', str(out)],
                                     capture_output=True, text=True)
                if run.returncode:
                    _ENF['error'] = 'script failed: ' + run.stderr[-300:]
                else:
                    _ENF.update(fresh=json.loads(out.read_text()), exe=exe)
    return _ENF


def _enf_in_paper():
    import enforcement_1204 as m
    tech = (HERE / 'Paper1_Technical_Appendix.tex').read_text()
    main = _main_tex()
    supp = (HERE / 'Paper1_JEDC_online_supplement.tex').read_text()
    aux = (HERE / 'Paper1_Technical_Appendix.aux').read_text()
    num = {}
    for lab in ('prop:auditfine', 'prop:repeated'):
        hit = re.search(r'\\newlabel\{' + lab + r'\}\{\{([^}]*)\}', aux)
        num[lab] = hit.group(1) if hit else None
    ref = _moved_refs
    section = ref(m.tex_section()) in tech and ref(m.newlean_row()) in tech and ref(m.SCOPE_NEW) in tech
    pointers = m.MAIN_NEW in main and ref(m.SUPP_NEW, 'supp') in supp
    mapping = (m.MAPPING_ROW_77 in (HERE / 'lean_mapping_table.tex').read_text()
               and f"Propositions {num['prop:auditfine']} (" in m.MAPPING_ROW_77
               and f"and {num['prop:repeated']} (" in m.MAPPING_ROW_77)
    pdf = ''.join(' '.join(pages(DELIVERED / 'Paper1_Technical_Appendix.pdf')).split())
    title = 'Auditswithfines,andrepeatedsurveillance'
    in_pdf = (title in pdf and f"Proposition{num['prop:auditfine']}(Auditsandfines)" in pdf
              and f"Proposition{num['prop:repeated']}(Repeatedsurveillance)" in pdf)
    in_ssrn = title in ''.join(' '.join(pages(SSRN)).split())
    ok = section and pointers and mapping and in_pdf and in_ssrn
    return ok, (f'section, both propositions with proofs, register rows and scope clause in the Technical Appendix: '
                f'{section}; pointers in Section 7 and the supplement: {pointers}; proposition numbers '
                f"{num['prop:auditfine']} and {num['prop:repeated']}, archive mapping row: {mapping}; in the appendix "
                f'PDF: {in_pdf}; in Paper1_SSRN.pdf: {in_ssrn}')


def t13_1():
    """Limit recovery. The plan asks that the tag value with audits return to Proposition 7.6 as the expected fine
    p_a F vanishes (and to zero when the routing cost vanishes too), and that the repeated game return to the
    one-shot game of Theorem 7.7 as the discount factor vanishes; "verified analytically and numerically".
    Analytically: Proposition `prop:auditfine`(iv) and Proposition `prop:repeated`(iv) with their proofs, which the
    test finds in the built appendix. Numerically: enforcement_check.py is run again with its fixed seed. Its rules,
    fixed in the script before any value was computed: on 400 random economies no policy on a refined grid beats the
    closed form, the closed-form policy attains it, the threshold and the bounds hold, the value at a zero fine
    equals the closed form of Proposition S9.3, and the three limits hold (A1-A6); for the repeated game the
    solved effective stake is nonpositive exactly when the threshold inequality holds, the solved distance is the
    one-shot optimum at the solved stake, the solved distance converges to the one-shot optimum as the discount
    factor falls to 1e-4, and the supervisor's value under the rule is positive where its one-shot committed payoff
    is negative (B1-B4). Also required: the fresh run equals the saved results and the printed strings are those of
    the fresh run."""
    import json
    import enforcement_1204 as m
    got = _enf_fresh()
    if 'error' in got:
        return False, got['error']
    fresh, saved = got['fresh'], json.loads(m.RES.read_text())
    a, b = fresh['part_a'], fresh['part_b']
    design = not fresh['dry'] and (a['economies'], a['seed']) == (400, 20261204)
    checks = all(a['checks'].values()) and all(b['checks'].values()) and fresh['T13_1_passed']
    limits = a['checks']['A5'] and a['checks']['A6'] and b['checks']['B3']
    same_numbers = _same_numbers(fresh, saved)
    same = _same_strings(m.strings(fresh), m.strings())
    paper_ok, paper = _enf_in_paper()
    myo = b['myopic_limit'][0]
    path = ', '.join(f"{x['distance']:.6f} at {x['dS']:g}" for x in myo['path'])
    ok = design and checks and limits and same_numbers and same and paper_ok
    return ok, (f'fresh run with {got["exe"]}: {a["economies"]} economies, seed {a["seed"]}: {design}; checks A1-A6 '
                f'{a["checks"]}, B1-B4 {b["checks"]}; zero-fine value equals the closed form of Proposition S9.3 to '
                f'{a["worst"]["no_audit_gap"]:.1e} and the three limits of the tag value hold: '
                f'{a["checks"]["A5"] and a["checks"]["A6"]}; repeated game at N = {myo["N"]:.0e}, solved distance by '
                f'discount factor: {path}, one-shot optimum {myo["static_distance"]:.6f}: {b["checks"]["B3"]}; '
                f'threshold grid: {b["threshold_points"]} points, disagreements '
                f'{len(b["threshold_disagreements"])}; fresh run equals the saved results: {same_numbers}; printed '
                f'strings identical: {same}; {paper}')


def t13_2():
    """Lean build of the enforcement lemmas. PublicationRevision77.lean and its Axioms file are compiled now with
    warnings as errors; every one of the nineteen statements must list the three standard axioms only. Also
    required: no forbidden token in the file, a correspondence note, and the revision in the CI chain and in the
    closure audit."""
    import enforcement_1204 as m
    lean_ok, lean = _lean_revision(77, m.LEAN_NAMES)
    src = (LEAN_DIR / 'PublicationRevision77.lean').read_text()
    code = re.sub(r'/-.*?-/', '', src, flags=re.S)
    tokens = [w for w in ('sorry', 'admit', 'native_decide', 'implemented_by', 'unsafe') if re.search(rf'\b{w}\b', code)]
    tokens += ['axiom'] if re.search(r'^\s*axiom\b', code, flags=re.M) else []
    stated = sorted(re.findall(r'^theorem\s+(\S+)', code, flags=re.M)) == sorted(m.LEAN_NAMES)
    note = (LEAN_DIR / 'PublicationRevision77_CORRESPONDENCE.md').exists()
    ci = (HERE.parents[2] / '.github/workflows/ci.yml').read_text()
    audit = (LEAN_DIR / 'PublicationRevisionClosureAudit.lean').read_text()
    wired = (re.search(r' 76 77( \w+)*; do', ci) is not None and 'import PublicationRevision77' in audit
             and re.search(r'`PublicationRevision77[,\]]', audit) is not None)
    ok = lean_ok and not tokens and stated and note and wired
    return ok, (f'Lean, all {len(m.LEAN_NAMES)} statements: {lean}; forbidden tokens in the file: {tokens}; the '
                f'theorems of the file are the ones cited: {stated}; correspondence note: {note}; in the CI chain '
                f'and the closure audit: {wired}')


T141_TERMS = ('Niroula', 'Khatiwada', 'Mankato', 'Tribhuvan', 'github.com', 'Pratikn03', 'Fianince', '807a63b',
              '2691584', '67fedbe')                # the list of the second instruction of 4 December 2026
T141_EXTRA = ('Pratik', 'Prashant', 'Sujan', 'Minnesota State', 'a52ceea', '5045d00', 'd13f23b')


def _anon_scan(pdf):
    """Everything the leak scanner reads in one file: the text of every page, the document information and XMP
    metadata, and the raw bytes with PDF octal escapes decoded (link destinations and embedded file names are
    there and not in the page text)."""
    reader = pypdf.PdfReader(str(pdf))
    text = [(p.extract_text() or '') for p in reader.pages]
    meta = {str(k): str(v) for k, v in (reader.metadata or {}).items()}
    try:
        xmp = reader.xmp_metadata
    except Exception:
        xmp = None
    if xmp is not None:
        meta['xmp'] = xmp.rdf_root.toxml() if hasattr(xmp, 'rdf_root') else str(xmp)
    raw = re.sub(rb'\\([0-3][0-7]{2})', lambda m: bytes([int(m.group(1), 8)]), Path(pdf).read_bytes()).decode('latin-1')
    return text, meta, raw


def t14_1():
    """Anonymity leak scanner (double-blind copy only). The plan's rule: over all extracted text and the PDF
    metadata of Paper1_JEDC_anonymous_submission.pdf, zero matches of Niroula, Khatiwada, Mankato, Tribhuvan,
    github.com, Pratikn03, Fianince, 807a63b, 2691584, 67fedbe and of the pattern \\b[0-9a-f]{7,40}\\b. The test is stricter in four ways:
    terms are matched without regard to case and also after removing white space from the page text; the hash
    pattern is also applied without word boundaries to strings that contain a digit (a hash printed straight after
    a word has no boundary before it); further terms are searched (first names, the earlier withheld commit, the
    toolchain commits, the repository's name); and the terms are searched in the raw bytes of the file, where link
    destinations and embedded file names are. The author field must be empty.

    The switch (second instruction): every source defines \\ifanonymous. In the three named sources it is false and
    the identifiers are in its else branch; in the two anonymous sources it is true, every else branch is empty,
    no term of the lists above is in the file, and the PDF prints "[redacted for blind review]" for each of the
    four commit identifiers of the registration record."""
    text, meta, raw = _anon_scan(ANON)
    low_pages = [s.lower() for s in text]
    tight_pages = [re.sub(r'\s+', '', s) for s in low_pages]
    low_meta = ' '.join(meta.values()).lower()
    low_raw = raw.lower()
    hits = {}
    for term in T141_TERMS + T141_EXTRA:
        w = term.lower()
        where = {'pages': [i + 1 for i, (a, b) in enumerate(zip(low_pages, tight_pages))
                           if w in a or w.replace(' ', '') in b],
                 'metadata': w in low_meta, 'raw bytes': low_raw.count(w)}
        if where['pages'] or where['metadata'] or where['raw bytes']:
            hits[term] = where
    strict, loose = {}, {}
    for i, s in enumerate(text + [' '.join(meta.values())]):
        place = i + 1 if i < len(text) else 'metadata'
        for m in re.finditer(r'\b[0-9a-f]{7,40}\b', s):
            strict.setdefault(m.group(0), []).append(place)
        for m in re.finditer(r'(?<![0-9a-f])[0-9a-f]{7,40}(?![0-9a-f])', s):
            if re.search(r'\d', m.group(0)) and m.group(0) not in strict:
                loose.setdefault(m.group(0), []).append(place)
    author = meta.get('/Author', '')
    plan_hits = {k: v for k, v in hits.items() if k in T141_TERMS}
    # the fix is for the double-blind copy only: the named supplement still prints the three commits, and the
    # redaction is the last pass of the build on the anonymous copies
    named = ' '.join(pages(DELIVERED / 'Paper1_JEDC_online_supplement.pdf'))
    named_kept = all(c in named for c in ('807a63b', '2691584', '67fedbe'))
    build = (HERE / 'build_short.py').read_text()
    wired = ("write_text(blind_1204.main_text(" in build and "write_text(blind_1204.supplement(" in build)
    import blind_1204 as bl
    wrap = r'\ifanonymous' + bl.REDACTED + r'\else'
    src = {s: (HERE / (s + '.tex')).read_text() for s in ('Paper1_JEDC_main', 'Paper1_JEDC_online_supplement',
                                                         'Paper1_Technical_Appendix', 'Paper1_JEDC_main_anon',
                                                         'Paper1_JEDC_online_supplement_anon')}
    named_src = [s for s in src if not s.endswith('_anon')]
    anon_src = [s for s in src if s.endswith('_anon')]
    sw_named = (all(r'\newif\ifanonymous\anonymousfalse' in src[s] and r'\anonymoustrue' not in src[s]
                    for s in named_src)
                and src['Paper1_JEDC_online_supplement'].count(wrap + r' \texttt{') == 6
                and all(src[s].count(wrap + ' ') >= 2 for s in named_src))
    empty_else = all(src[s].count(wrap) == src[s].count(wrap + r'\fi') for s in anon_src)
    leaks_src = sorted({term for s in anon_src for term in T141_TERMS + T141_EXTRA if term.lower() in src[s].lower()})
    sw_anon = (all(r'\newif\ifanonymous\anonymoustrue' in src[s] and r'\anonymousfalse' not in src[s]
                   for s in anon_src)
               and empty_else and not leaks_src and src['Paper1_JEDC_online_supplement_anon'].count(wrap) == 4)
    redacted = sum(re.sub(r'\s+', ' ', s).count(bl.REDACTED) for s in text)
    switch = sw_named and sw_anon and redacted == 4
    ok = not hits and not strict and not loose and author == '' and named_kept and wired and switch
    return ok, (f'{len(text)} pages; the plan\'s ten terms: {len(plan_hits)} with a match {plan_hits}; the plan\'s '
                f'hash pattern: {len(strict)} strings {strict}; the same pattern without word boundaries: '
                f'{len(loose)} more {loose}; further terms with a match: '
                f'{ {k: v for k, v in hits.items() if k not in T141_TERMS} }; metadata keys {sorted(meta)}, author '
                f'field empty: {author == ""}; redaction is the last pass on the anonymous copies in build_short.py: '
                f'{wired}; the named supplement still prints the three commits (the fix is for the blind copy '
                f'only): {named_kept}; switch \\ifanonymous: false with the identifiers in its else branch in the '
                f'three named sources {sw_named}; true with empty else branches and no listed term in the two '
                f'anonymous sources {sw_anon} (terms found in them: {leaks_src}); "[redacted for blind review]" '
                f'printed {redacted} times in the anonymous PDF (4 commit identifiers)')


TESTS = {'T1.1': t1_1, 'T1.2': t1_2, 'T2.1': t2_1, 'T3.1': t3_1, 'T3.2': t3_2, 'T4.1': t4_1, 'T4.2': t4_2,
         'T5.0': t5_0, 'T5.1': t5_1, 'T5.2': t5_2, 'T5.3': t5_3, 'T6.1': t6_1, 'T6.2': t6_2, 'T7.1': t7_1, 'T8.1': t8_1, 'T8.2': t8_2, 'T9.1': t9_1, 'T9.2': t9_2,
         'T10.1': t10_1, 'T11.1': t11_1, 'T11.2': t11_2, 'T11.3': t11_3, 'T12.1': t12_1, 'T12.2': t12_2,
         'T13.1': t13_1, 'T13.2': t13_2, 'T14.1': t14_1}

if __name__ == '__main__':
    # A test returns True (PASS), False (FAIL) or a status in words. A status in words is used where the authors
    # decided against the plan's first rule (T4.1, T12.2), where the plan allows a fallback (T12.1) or where the
    # second instruction asks for a report and not a threshold (T5.2); such a test never prints PASS, and it prints
    # FAIL when the conditions of its status do not hold.
    import json
    args = sys.argv[1:]
    expected = None
    if '--expect' in args:
        i = args.index('--expect')
        expected = json.loads(Path(args[i + 1]).read_text())['status']
        del args[i:i + 2]
    record = None
    if '--write-expected' in args:      # the record that --expect reads: the statuses of a full local run
        i = args.index('--write-expected')
        record = Path(args[i + 1])
        del args[i:i + 2]
    failed, changed, seen = False, [], {}
    for name in args or list(TESTS):
        ok, detail = TESTS[name]()
        status = ok if isinstance(ok, str) else ('PASS' if ok else 'FAIL')
        failed |= ok is False
        seen[name] = status
        print(name, status, detail)
    if record is not None:
        if args:
            raise SystemExit('--write-expected needs a full run')
        record.write_text(json.dumps({
            '_about': 'Statuses of the tests of the master revision plan (master_1204_tests.py), from a full local run '
                      'with the Lean files compiled. The CI workflow runs the tests with --expect and fails if any '
                      'status differs. A FAIL recorded here is a test that does not pass and is reported as such in '
                      'the paper and in REVISION_LOG.md; it is recorded so that it cannot change silently.',
            'status': seen}, indent=1) + '\n')
    if expected is not None:
        for k_name, v_status in seen.items():
            if expected.get(k_name) != v_status:
                changed.append(f'{k_name}: recorded {expected.get(k_name)}, now {v_status}')
        print('statuses that differ from the record:', changed or 'none')
        sys.exit(1 if changed else 0)
    sys.exit(1 if failed else 0)
