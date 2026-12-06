"""Author list of 6 December 2026: two authors, Pratik Niroula and Prashant Niroula.

The first author asked for the list to carry his name and his brother's only. This pass is the last one on the named
copies: build_short.py applies it to the text that blind_1204.switch_named returns, to the cover of the Lean statements
and to the PDF metadata. The double-blind copies are made from the text before this pass and print no names, so the
anonymizing passes see what they always saw.

Not changed here: reference entries of other working papers, which keep the author lists those papers carry.
"""

PDF_AUTHOR = 'Pratik Niroula, Prashant Niroula'
STATS = {}

_SUJAN_MAIN = (" \\qquad\n  Sujan Khatiwada\\footnote{Department of Electrical, Computer and Robotics Engineering, "
               "Minnesota State University, Mankato, MN 56001, USA. Email: \\texttt{sujan.khatiwada@mnsu.edu}.}\\fi}")
_SUJAN_SUPP = ("\n\\and Sujan Khatiwada\\thanks{Department of Electrical, Computer and Robotics Engineering, Minnesota "
               "State University, Mankato, MN 56001, USA. \\texttt{sujan.khatiwada@mnsu.edu}.}\\fi}")
_CREDIT = (" Sujan Khatiwada: validation (proofs, Lean~4 formalizations, and empirical calculations), writing (review "
           "and editing).")

EDITS = {
    'main': [
        ("pdfauthor={Pratik Niroula, Prashant Niroula, Sujan Khatiwada}", "pdfauthor={" + PDF_AUTHOR + "}", 1),
        ("Niroula, Niroula and Khatiwada", "Niroula and Niroula", 1),
        (_SUJAN_MAIN, "\\fi}", 1),
        (_CREDIT, "", 1),
    ],
    'supplement': [
        ("Niroula, Niroula and Khatiwada", "Niroula and Niroula", 2),
        (_SUJAN_SUPP, "\\fi}", 1),
    ],
    'appendix': [
        ("pdfauthor={Pratik Niroula, Prashant Niroula, Sujan Khatiwada}", "pdfauthor={" + PDF_AUTHOR + "}", 1),
        ("Niroula, Niroula and Khatiwada", "Niroula and Niroula", 2),
        (_SUJAN_SUPP, "\\fi}", 1),
    ],
    'lean': [
        ("Pratik Niroula, Prashant Niroula and Sujan Khatiwada", "Pratik Niroula and Prashant Niroula", 1),
    ],
}

# what may still name the third author after the pass: reference entries of other working papers
_ALLOWED = ("Niroula, P., Niroula, P., Khatiwada, S., 2026",)


def named(text, doc):
    """The named copy `doc` ('main', 'supplement', 'appendix' or 'lean') with the two-author list."""
    for old, new, n in EDITS[doc]:
        c = text.count(old)
        if c != n:
            raise SystemExit(f'authors_1206 [{doc}]: expected {n} of {old[:60]!r}, found {c}')
        text = text.replace(old, new)
    rest = text
    for a in _ALLOWED:
        rest = rest.replace(a, '')
    for word in ('Khatiwada', 'Sujan'):
        if word in rest:
            raise SystemExit(f'authors_1206 [{doc}]: {word!r} is still in the text outside a reference entry')
    STATS[doc] = len(EDITS[doc])
    return text
