"""Master revision plan of 4 December 2026 (applied in build_short.py after lean_1203e.apply), one function per fix.
Every replacement is counted; a wrong count stops the build. The tests of each fix and their results are logged in
REVISION_LOG.md.

Fix 1  One date for all documents. The main text said December 2026; the Online Supplement, the Technical Appendix
       and the Lean companion said November 2026. The date is now the macro \\paperdate, defined once in
       paperdate.tex, which every document reads. Dates of events (registrations, downloads, earlier working papers)
       are not touched.
"""
from pathlib import Path

import improve_1203 as base

_sub = base._sub
HERE = Path(__file__).resolve().parent
PAPER_DATE = 'December 2026'
INPUT_DATE = r'\input{paperdate}' + '\n'


def fix1_dates(main, supp, tech):
    who = 'fix1'
    (HERE / 'paperdate.tex').write_text('% the one date of the paper, read by every document (master_1204.py, Fix 1)\n'
                                       r'\newcommand{\paperdate}{' + PAPER_DATE + '}\n')
    main = _sub(main, r"{\normalsize December 2026}", r"{\normalsize \paperdate}", 1, who)
    main = _sub(main, r"\begin{document}", INPUT_DATE + r"\begin{document}", 1, who)
    for name in ('supp', 'tech'):
        doc = supp if name == 'supp' else tech
        doc = _sub(doc, r"\date{November 2026}", INPUT_DATE + r"\date{\paperdate}", 1, who)
        doc = _sub(doc, r"{\normalsize Niroula, Niroula and Khatiwada, November 2026}",
                   r"{\normalsize Niroula, Niroula and Khatiwada, \paperdate}", 1, who)
        if name == 'supp':
            supp = doc
        else:
            tech = doc
    return main, supp, tech


def lean_companion(doc):
    """The Lean companion is assembled in build_short.main; it reads the same date."""
    who = 'fix1'
    doc = _sub(doc, r"\\[2pt] November 2026\end{center}", r"\\[2pt] \paperdate\end{center}", 1, who)
    return _sub(doc, r"\begin{document}", INPUT_DATE + r"\begin{document}", 1, who)


def anon_supplement_pre(text):
    """Before anonymize_1129.supplement: the title block of the supplement, which now carries the date macro."""
    return _sub(text, r"Niroula, Niroula and Khatiwada, \paperdate}", r"Anonymous submission, \paperdate}", 1, 'fix1 anon')


def apply(main, supp, tech):
    main, supp, tech = fix1_dates(main, supp, tech)
    return main, supp, tech
