"""Author list of 11 December 2026: three authors, Pratik Niroula, Prashant Niroula and Sujan Khatiwada.

The first author asked on 11 December 2026 for Sujan Khatiwada to be an author again. This pass replaces
authors_1206.py (two authors, 6 December) as the last pass on the named copies in build_short.py. The text that
reaches it already carries the three-author list (title block, running head, CRediT line, PDF author field), so the
pass checks that those pieces are present and makes one edit: the approval sentence added on 10 December said "Both
authors" and now says "All authors". The acknowledgment that authors_1206.py added (thanks to Sujan Khatiwada for an
internal review) is not added any more: an author is not thanked in the acknowledgments.

The double-blind copies are made from the text before this pass and print no names.
"""
import authors_1206 as _two

PDF_AUTHOR = 'Pratik Niroula, Prashant Niroula, Sujan Khatiwada'
STATS = {}

# pieces of the three-author list that must be in each named copy: (text, times)
REQUIRED = {
    'main': [("pdfauthor={" + PDF_AUTHOR + "}", 1), ("Niroula, Niroula and Khatiwada", 1), (_two._SUJAN_MAIN, 1),
             (_two._CREDIT, 1)],
    'supplement': [("Niroula, Niroula and Khatiwada", 2), (_two._SUJAN_SUPP, 1)],
    'appendix': [("pdfauthor={" + PDF_AUTHOR + "}", 1), ("Niroula, Niroula and Khatiwada", 2), (_two._SUJAN_SUPP, 1)],
    'lean': [("Pratik Niroula, Prashant Niroula and Sujan Khatiwada", 1)],
}
EDITS = {
    'main': [("Both authors reviewed and approved the December~2026",
              "All authors reviewed and approved the December~2026", 1)],
    'supplement': [], 'appendix': [], 'lean': [],
}
# wording of the two-author list that must not be left in a named copy
_GONE = ("Niroula and Niroula", "Both authors", "We thank Sujan Khatiwada")


def named(text, doc):
    """The named copy `doc` ('main', 'supplement', 'appendix' or 'lean') with the three-author list."""
    for piece, n in REQUIRED[doc]:
        c = text.count(piece)
        if c != n:
            raise SystemExit(f'authors_1211 [{doc}]: expected {n} of {piece[:60]!r}, found {c}')
    for old, new, n in EDITS[doc]:
        c = text.count(old)
        if c != n:
            raise SystemExit(f'authors_1211 [{doc}]: expected {n} of {old[:60]!r}, found {c}')
        text = text.replace(old, new)
    for phrase in _GONE:
        if phrase in text:
            raise SystemExit(f'authors_1211 [{doc}]: {phrase!r} is still in the text')
    STATS[doc] = len(REQUIRED[doc]) + len(EDITS[doc])
    return text
