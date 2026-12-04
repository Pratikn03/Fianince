"""Master revision plan of 4 December 2026 (applied in build_short.py after lean_1203e.apply), one function per fix.
Every replacement is counted; a wrong count stops the build. The tests of each fix and their results are logged in
REVISION_LOG.md.

Fix 1  One date for all documents. The main text said December 2026; the Online Supplement, the Technical Appendix
       and the Lean companion said November 2026. The date is now the macro \\paperdate, defined once in
       paperdate.tex, which every document reads. Dates of events (registrations, downloads, earlier working papers)
       are not touched.
Fix 2  Paper1_SSRN.pdf is self-contained: the Technical Appendix is bound into it after the Online Supplement, with
       working links, so every result numbered T is in the posted file. The Lean listing is marked as optional.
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


def fix2_self_contained(main, supp, tech):
    """Fix 2: the working-paper file Paper1_SSRN.pdf now contains the Technical Appendix after the Online Supplement
    (build_short.main joins the three PDFs and rewrites the links between them), so every result numbered T is in
    the posted file. The text says where the appendix is, and marks the Lean listing as optional archival material
    on which no argument depends."""
    who = 'fix2'
    main = _sub(main, r"numbers beginning with T refer to its Technical Appendix, part of the replication archive.",
                r"numbers beginning with T refer to its Technical Appendix, which follows the Online Supplement in "
                r"the working-paper file and is part of the replication archive.", 1, who)
    supp = _sub(supp, r"are in the Technical Appendix, part of the replication archive; its sections, results and "
                r"tables are numbered T1, T2, \ldots.",
                r"are in the Technical Appendix, which follows this supplement in the working-paper file and is part "
                r"of the replication archive; its sections, results and tables are numbered T1, T2, \ldots.", 1, who)
    supp = _sub(supp, r"are printed in the companion document \emph{Lean statements of the claims register}, "
                r"available with the replication files.",
                r"are printed in \emph{Lean statements of the claims register}, an optional listing in the "
                r"replication archive (available from the authors on request). No argument here depends on it: the "
                r"statements of the results, their proofs and the registers of what is machine-checked are in the "
                r"main text, this supplement and the Technical Appendix.", 1, who)
    tech = _sub(tech, r"\noindent This appendix is part of the replication archive. It collects",
                r"\noindent This appendix follows the Online Supplement in the working-paper file and is part of the "
                r"replication archive. It collects", 1, who)
    return main, supp, tech


def anon_supplement_pre(text):
    """Before anonymize_1129.supplement: the title block of the supplement, which now carries the date macro."""
    return _sub(text, r"Niroula, Niroula and Khatiwada, \paperdate}", r"Anonymous submission, \paperdate}", 1, 'fix1 anon')


def apply(main, supp, tech):
    main, supp, tech = fix1_dates(main, supp, tech)
    main, supp, tech = fix2_self_contained(main, supp, tech)
    return main, supp, tech
