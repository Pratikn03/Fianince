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


build_short.pdflatex = revised_pdflatex
build_short.companion_aux = revised_companion_aux
true1213.apply = apply_true1213_then_submission


if __name__ == '__main__':
    build_short.main()
