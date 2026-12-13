"""Build the replication archive for Paper 1 (for upload to Zenodo or OSF by the authors).

Only files tracked by git are packed, taken from the commit named on the command line (default HEAD), so private working
files (review reports, approvals under discussion, local caches) cannot enter. Until 12 December 2026 this script walked
the folders instead; it would have packed the untracked review reports in this folder and it left out the validation
folder, the GMX study and the standalone Lean files.

The archive names the authors (the repository does too) and is not for an anonymous submission.

Usage: python make_archive_1129.py OUT.zip [COMMIT]        build
       python make_archive_1129.py --verify OUT.zip        compare every file with SHA256SUMS inside the archive
"""
import hashlib
import io
import posixpath
import subprocess
import sys
import tarfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
INCLUDE = (
    'LICENSE', 'CITATION.cff', 'docs/submission_package/JEDC/author_confirmation_reported.json',
    'pdf_delivered/Paper1_JEDC_main.pdf', 'pdf_delivered/Paper1_JEDC_online_supplement.pdf', 'pdf_delivered/Paper1_Technical_Appendix.pdf',
    'pdf_delivered/Paper1_JEDC_main_and_supplement.pdf', 'pdf_delivered/Paper1_SSRN.pdf', 'pdf_delivered/Paper1_Lean_Statements.pdf',
    'ceiling_suite/papers/paper1_jedc_short', 'ceiling_suite/papers/paper1_note', 'ceiling_suite/papers/paper1_core',
    'ceiling_suite/papers/pdf_text_tokens.py', 'ceiling_suite/p1_empirics', 'ceiling_suite/p1_theory', 'ceiling_suite/p1_injection', 'exploratory_dex_shock',
    'validation/paper1', 'final_scientific_closure/REPRODUCTION.md', 'final_scientific_closure/FINAL_BUILD_RECEIPT.json',
    'research_extension/current_manuscript_lean_20261008', 'research_extension/paper1_publication_revision', 'research_extension/paper1_uplift_1212',
    'thesis/evidence/H1_universe.json', 'thesis/evidence/h1_hyperliquid.py', 'thesis/evidence/h1_merge.py', 'thesis/evidence/h1_coverage_status.py',
    'thesis/checks/prereg')
EXCLUDE_PARTS = {'received', 'review', 'reviews', 'historical_reviews', 'referee', 'reviewer_requests', 'audit', '__pycache__'}
NEEDED = ('ceiling_suite/papers/paper1_jedc_short/received/Paper1_JEDC_final.tex',)   # input of make_short.py
EXCLUDE_WORDS = ('blind_panel', 'incoming_ceiling_review', 'review_package', 'review_checklist', 'attack', 'hostile', 'professor', 'referee_report', 'anonymous', '_anon')
MAX_BYTES = 50_000_000

README = """Replication archive: When Can Prices Guide Trading Restrictions?
Pratik Niroula, Prashant Niroula and Sujan Khatiwada, December 2026. Commit {commit}.

Start with final_scientific_closure/REPRODUCTION.md: it lists every step, what it needs and which steps need market data.

pdf_delivered/                         main text, Online Supplement, Technical Appendix, Lean statements
ceiling_suite/papers/paper1_jedc_short LaTeX sources and the build (build_short.py), number checks and plan tests
ceiling_suite/p1_theory                numerical scripts and their saved results
ceiling_suite/p1_empirics              registered protocols, executors and saved results (Taiwan, CFTC, Binance, noise tests)
ceiling_suite/p1_injection             the noise-injection test and its post hoc analysis
exploratory_dex_shock                  the unregistered GMX v2 study with its on-chain records
validation/paper1                      claim and test registers, decision exhibits, change register
research_extension/                    Lean 4 project and standalone revision files (Lean and Mathlib versions are pinned)
thesis/                                registered specification and collector of the Hyperliquid test (no trade data)

Not redistributed: the raw Taiwan Stock Exchange files. Their SHA-256 manifests and the download scripts are included.
SHA256SUMS covers every file except itself. Registered tests that failed or were not run are listed as such.
"""


def wanted(name, size):
    low = name.lower()
    return name in NEEDED or (any(name == x or name.startswith(x + '/') for x in INCLUDE) and not EXCLUDE_PARTS & set(low.split('/'))
            and not any(w in low for w in EXCLUDE_WORDS) and size <= MAX_BYTES)


def build(out, commit='HEAD'):
    sha = subprocess.run(['git', '-C', str(ROOT), 'rev-parse', commit], capture_output=True, text=True, check=True).stdout.strip()
    tar = subprocess.run(['git', '-C', str(ROOT), 'archive', '--format=tar', sha], capture_output=True, check=True).stdout
    sums = []
    with tarfile.open(fileobj=io.BytesIO(tar)) as t, zipfile.ZipFile(out, 'w', zipfile.ZIP_DEFLATED) as z:
        members = {m.name: m for m in t}
        todo = {m.name: m for m in members.values() if m.isfile() and wanted(m.name, m.size)}
        for m in members.values():   # a folder that is a link is packed as a real folder (zip files carry no links)
            if m.issym() and wanted(m.name, 0):
                target = posixpath.normpath(posixpath.join(posixpath.dirname(m.name), m.linkname))
                for x in members.values():
                    if x.isfile() and (x.name == target or x.name.startswith(target + '/')):
                        todo.setdefault(m.name + x.name[len(target):], x)
        for name, m in sorted(todo.items()):
            data = t.extractfile(m).read()
            z.writestr(name, data)
            sums.append(f'{hashlib.sha256(data).hexdigest()}  {name}')
        text = README.format(commit=sha).encode()
        z.writestr('README.txt', text)
        sums.append(f'{hashlib.sha256(text).hexdigest()}  README.txt')
        z.writestr('SHA256SUMS', '\n'.join(sums) + '\n')
    missing = [x for x in INCLUDE if not any(s.split('  ')[1] == x or s.split('  ')[1].startswith(x + '/') for s in sums)]
    assert not missing, f'nothing packed for {missing}'
    print(f'{out}: {len(sums)} files from commit {sha[:8]}')


def verify(path):
    with zipfile.ZipFile(path) as z:
        listed = dict(reversed(x.split('  ', 1)) for x in z.read('SHA256SUMS').decode().splitlines())
        names = set(z.namelist()) - {'SHA256SUMS'}
        assert names == set(listed), names ^ set(listed)
        for n in names:
            assert hashlib.sha256(z.read(n)).hexdigest() == listed[n], n
            assert not any(w in n.lower() for w in EXCLUDE_WORDS), n
    print(f'{path}: {len(names)} files match SHA256SUMS')


if __name__ == '__main__':
    if sys.argv[1:2] == ['--verify']:
        verify(sys.argv[2])
    elif len(sys.argv) in (2, 3):
        build(*sys.argv[1:])
    else:
        raise SystemExit(__doc__)
