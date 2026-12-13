"""Build the 14 December 2026 submission revision from a clean checkout.

Run from the repository root:
    python ceiling_suite/papers/paper1_jedc_short/build_submission_revision.py

The historical build remains intact.  This entry point composes its final
true1213 pass with submission_revision_1214 for named and anonymous documents,
and supplies a Tectonic fallback when pdflatex is unavailable.
"""
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import build_short  # noqa: E402
import submission_revision_1214  # noqa: E402
import true1213  # noqa: E402


def compile_tex(cwd, filename):
    pdflatex = shutil.which('pdflatex')
    if pdflatex:
        command = [pdflatex, '-interaction=nonstopmode', '-halt-on-error', filename]
    else:
        tectonic = shutil.which('tectonic')
        if not tectonic:
            raise SystemExit('No TeX engine found: install TeX Live (pdflatex) or Tectonic')
        command = [tectonic, '-X', 'compile', '--keep-logs', '--keep-intermediates', filename]
    result = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
    if result.returncode:
        print((result.stdout + '\n' + result.stderr)[-6000:])
        raise SystemExit(f'TeX compilation failed: {cwd / filename}')


def revised_pdflatex(stem):
    path = HERE / (stem + '.tex')
    if not shutil.which('pdflatex'):
        source = path.read_text()
        primitive = r'\pdfsuppressptexinfo=-1'
        guard = r'\ifdefined\pdfsuppressptexinfo\pdfsuppressptexinfo=-1\fi'
        if primitive in source and guard not in source:
            path.write_text(source.replace(primitive, guard))
    compile_tex(HERE, stem + '.tex')


def revised_companion_aux():
    note = HERE.parent / 'paper1_note'
    if (note / 'paper1b_companion.aux').exists():
        return
    for _ in range(2):
        compile_tex(note, 'paper1b_companion.tex')


_original_apply = true1213.apply


def apply_true1213_then_submission(stem):
    _original_apply(stem)
    submission_revision_1214.apply(stem)


_original_join = build_short.join_review_pdfs


def join_with_tectonic_compatibility(*args, **kwargs):
    # XeTeX/xdvipdfmx can omit an auxiliary anchor that pdfTeX emits.  The
    # established lenient assembler removes only those unresolved link
    # annotations; all printed cross-reference text remains intact.
    if not shutil.which('pdflatex'):
        kwargs['lenient'] = True
    return _original_join(*args, **kwargs)


def ensure_tectonic_test_compatibility():
    """Normalize PDF text extraction in the legacy audit after a Tectonic build.

    The historical test file remains the canonical input.  As with the generated
    TeX sources, this clean-checkout entry point applies an exact, idempotent
    compatibility patch; stale upstream text fails loudly rather than being
    silently ignored.
    """
    path = HERE / 'master_1204_tests.py'
    source = path.read_text()
    old_pages = """def pages(pdf):
    return [(p.extract_text() or '').replace('\\n', ' ') for p in pypdf.PdfReader(str(pdf)).pages]
"""
    new_pages = """def pages(pdf):
    # Tectonic's fonts can expose fi/fl as Unicode ligatures through pypdf.
    # Normalize those extraction artifacts before checking the printed prose.
    return [(p.extract_text() or '').replace('\\ufb01', 'fi').replace('\\ufb02', 'fl').replace('\\n', ' ')
            for p in pypdf.PdfReader(str(pdf)).pages]
"""
    old_t2_text = "    text = [(p.extract_text() or '').replace('\\n', ' ') for p in reader.pages]\n"
    new_t2_text = "    text = pages(SSRN)\n"
    old_t2_tech = """    tech = [(p.extract_text() or '').replace('\\n', ' ')
            for p in pypdf.PdfReader(str(DELIVERED / 'Paper1_Technical_Appendix.pdf')).pages]
"""
    new_t2_tech = "    tech = pages(DELIVERED / 'Paper1_Technical_Appendix.pdf')\n"
    if old_pages in source:
        source = source.replace(old_pages, new_pages, 1)
    elif new_pages not in source:
        raise SystemExit('Tectonic test compatibility: pages() source has changed')
    if old_t2_text in source:
        source = source.replace(old_t2_text, new_t2_text, 1)
    elif new_t2_text not in source:
        raise SystemExit('Tectonic test compatibility: t2_1 SSRN extraction has changed')
    if old_t2_tech in source:
        source = source.replace(old_t2_tech, new_t2_tech, 1)
    elif new_t2_tech not in source:
        raise SystemExit('Tectonic test compatibility: t2_1 appendix extraction has changed')
    path.write_text(source)


build_short.pdflatex = revised_pdflatex
build_short.companion_aux = revised_companion_aux
build_short.join_review_pdfs = join_with_tectonic_compatibility
true1213.apply = apply_true1213_then_submission


if __name__ == '__main__':
    ensure_tectonic_test_compatibility()
    build_short.main()
