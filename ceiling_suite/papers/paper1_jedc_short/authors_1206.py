"""Author list of 6 December 2026: two authors, Pratik Niroula and Prashant Niroula.

The first author asked for the list to carry his name and his brother's only. This pass is the last one on the named
copies: build_short.py applies it to the text that blind_1204.switch_named returns, to the cover of the Lean statements
and to the PDF metadata. The double-blind copies are made from the text before this pass and print no names, so the
anonymizing passes see what they always saw.

Not changed here: reference entries of other working papers, which keep the author lists those papers carry.
"""

PDF_AUTHOR = 'Pratik Niroula, Prashant Niroula'
STATS = {}

_mansi_MAIN = (" \\qquad\n  Mansi Bhavsar\\footnote{Department of Electrical, Computer and Robotics Engineering, "
               "Minnesota State University, Mankato, MN 56001, USA. Email: \\texttt{mansi.bhavsar@mnsu.edu}.}\\fi}")
_mansi_SUPP = ("\n\\and Mansi Bhavsar\\thanks{Department of Electrical, Computer and Robotics Engineering, Minnesota "
               "State University, Mankato, MN 56001, USA. \\texttt{mansi.bhavsar@mnsu.edu}.}\\fi}")
_CREDIT = (" Mansi Bhavsar: validation (proofs, Lean~4 formalizations, and empirical calculations), writing (review "
           "and editing).")

_ACK_mansi = (
    "\\textbf{Funding and competing interests.} This research received no external funding. "
    "The authors declare no competing interests.\n\n"
    "\\textbf{Acknowledgments.} We thank Mansi Bhavsar for a detailed page-by-page internal "
    "manuscript review of the December~2026 draft, including mathematical and expositional checks "
    "of the pilot variance bound, raw-returns reporting, and empirical presentation. All remaining "
    "errors are solely the authors' responsibility."
)

EDITS = {
    'main': [
        ("pdfauthor={Pratik Niroula, Prashant Niroula, Mansi Bhavsar}", "pdfauthor={" + PDF_AUTHOR + "}", 1),
        ("Bhavsar, Niroula and Niroula", "Niroula and Niroula", 1),
        (_mansi_MAIN, "\\fi}", 1),
        (_CREDIT, "", 1),
        ("\\textbf{Funding and competing interests.} This research received no external funding. The authors declare no competing interests.", _ACK_mansi, 1),
    ],
    'supplement': [
        ("Bhavsar, Niroula and Niroula", "Niroula and Niroula", 2),
        (_mansi_SUPP, "\\fi}", 1),
    ],
    'appendix': [
        ("pdfauthor={Pratik Niroula, Prashant Niroula, Mansi Bhavsar}", "pdfauthor={" + PDF_AUTHOR + "}", 1),
        ("Bhavsar, Niroula and Niroula", "Niroula and Niroula", 2),
        (_mansi_SUPP, "\\fi}", 1),
    ],
    'lean': [
        ("Mansi Bhavsar, Pratik Niroula and Prashant Niroula", "Pratik Niroula and Prashant Niroula", 1),
    ],
}

# what may still name the third author after the pass: reference entries of other working papers and Acknowledgments
_ALLOWED = (
    "Niroula, P., Niroula, P., Bhavsar, S., 2026",
    "We thank Mansi Bhavsar for a detailed page-by-page internal manuscript review",
)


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
    for word in ('Bhavsar', 'Mansi'):
        if word in rest:
            raise SystemExit(f'authors_1206 [{doc}]: {word!r} is still in the text outside a reference entry')
    STATS[doc] = len(EDITS[doc])
    return text
