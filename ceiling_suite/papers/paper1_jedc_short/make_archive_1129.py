"""Build the replication archive for Paper 1 (for upload to Zenodo or OSF by the authors).

Contents: the delivered PDFs (main text, Online Supplement, Technical Appendix, Lean statements), the LaTeX
sources and build scripts, the Lean 4 project sources (without the 16 GB build cache), the empirical protocols,
executors, notebooks and results files, the registered H1 specification and collector code (no trade data), and
the numerical scripts. Review reports and correspondence are not included. A SHA256SUMS file covers every file.

Usage: python make_archive_1129.py OUT.zip
"""
import hashlib
import sys
import zipfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]

INCLUDE = [
    ("pdf_delivered/Paper1_JEDC_main.pdf", None),
    ("pdf_delivered/Paper1_JEDC_online_supplement.pdf", None),
    ("pdf_delivered/Paper1_Technical_Appendix.pdf", None),
    ("pdf_delivered/Paper1_Lean_Statements.pdf", None),
    ("ceiling_suite/papers/paper1_jedc_short", (".py", ".tex", ".pdf", ".json", ".md")),
    ("ceiling_suite/papers/paper1_note", (".tex", ".py", ".pdf", ".bib", ".sty", ".json")),
    ("ceiling_suite/papers/paper1_core", (".tex", ".py", ".pdf", ".json")),
    ("ceiling_suite/p1_empirics", None),
    ("ceiling_suite/p1_theory", None),
    ("thesis/evidence/H1_universe.json", None),
    ("thesis/evidence/h1_hyperliquid.py", None),
    ("thesis/evidence/h1_merge.py", None),
    ("thesis/evidence/h1_coverage_status.py", None),
    ("thesis/checks/prereg/H1_hyperliquid.json", None),
    ("thesis/checks/prereg/H1_hyperliquid.sha256", None),
    ("research_extension/current_manuscript_lean_20261008", (".lean", ".toml", ".json", ".md")),
    ("research_extension/current_manuscript_lean_20261008/lean-toolchain", None),
]
EXCLUDE_PARTS = {".lake", "review", "received", "__pycache__", ".git", "referee", "reviews", "reviewer_requests", "audit"}
EXCLUDE_STEMS = ("review_package", "REVIEW_CHECKLIST", "attack", "hostile", "professor", "referee_report")
EXCLUDE_NAMES = ("_anon", "anonymous")

README = """Replication archive: Prices Reveal How Much, Not Who: Trading Algorithms and the Limits of Price-Based Supervision
(Niroula, Niroula and Khatiwada, November 2026)

pdf_delivered/                 main text, Online Supplement, Technical Appendix, Lean statements
ceiling_suite/papers/          LaTeX sources; `python paper1_jedc_short/build_short.py` rebuilds every PDF
                               (needs pdflatex and pypdf) and `python paper1_jedc_short/test_jedc_audit_runner.py`
                               runs the 72 consistency checks
ceiling_suite/p1_empirics/     registered protocols and amendments, executors, Colab notebooks, results files and
                               SHA-256 manifests for every empirical exercise (Taiwan calibration and holdout, CFTC,
                               Binance, noise injection, Korea power check, the P1H draft)
thesis/                        the registered H1 Hyperliquid specification and collector (trade data are not included;
                               the analysis opens no earlier than 10 December 2026)
research_extension/current_manuscript_lean_20261008/
                               Lean 4 project (toolchain and Mathlib pinned in lean-toolchain and lake-manifest.json);
                               `lake build` rebuilds it, which downloads Mathlib (several GB)

Taiwan Stock Exchange data are public (https://www.twse.com.tw); the download manifest with the SHA-256 of every
response is in ceiling_suite/p1_empirics. SHA256SUMS covers every file in this archive.
"""


def files():
    for rel, exts in INCLUDE:
        p = ROOT / rel
        if p.is_file():
            yield p
        elif p.is_dir():
            for f in sorted(p.rglob("*")):
                if not f.is_file() or EXCLUDE_PARTS & set(f.relative_to(ROOT).parts):
                    continue
                if any(x in f.name for x in EXCLUDE_NAMES) or any(x in f.name for x in EXCLUDE_STEMS):
                    continue
                if exts is None or f.suffix in exts:
                    yield f


def main(out):
    sums = []
    seen = set()
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as z:
        for f in files():
            rel = f.relative_to(ROOT).as_posix()
            if rel in seen or f.stat().st_size > 50_000_000:
                continue
            seen.add(rel)
            data = f.read_bytes()
            z.writestr(rel, data)
            sums.append(f"{hashlib.sha256(data).hexdigest()}  {rel}")
        z.writestr("README.txt", README)
        z.writestr("SHA256SUMS", "\n".join(sums) + "\n")
    print(f"{out}: {len(sums)} files")


if __name__ == "__main__":
    main(sys.argv[1])
