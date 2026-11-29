"""Double-blind copies of the main text and Online Supplement (29 November 2026).

Removes names, affiliations, e-mail addresses, the CRediT statement and the related-manuscripts paragraph,
replaces self-citations with "Anonymous (2026x)", and strips PDF author metadata. Cross-references still
resolve through the non-anonymous .aux files, whose numbering is identical.
"""
import re

SELF_CITE = re.compile(r"Niroula et~?\s?al\.(?:\\ )?")
NAMES = ("Pratik Niroula", "Prashant Niroula", "Sujan Khatiwada")


def _self_bib_main(t):
    return re.sub(r"\\item Niroula, P\.,[^\n]*?, (2026[a-d])\.[^\n]*", r"\\item Anonymous, \1. Working paper; details withheld for review.", t)


def _self_bib_supp(t):
    return re.sub(r"\\bibitem\[Niroula et~al\.\((2026[a-d])\)\]\{([^}]+)\}[^\n]*",
                  r"\\bibitem[Anonymous(\1)]{\2} Anonymous (\1). Working paper; details withheld for review.", t)


def main_text(t):
    t = re.sub(r"pdfauthor=\{[^}]*\}", "pdfauthor={}", t)
    t = t.replace(r"\fancyhead[L]{\small\scshape Niroula, Niroula, and Khatiwada}", r"\fancyhead[L]{\small\scshape Anonymous}")
    a = t.index(r"{\large Pratik Niroula")
    b = t.index("\n", t.index("Sujan Khatiwada", a))
    t = t[:a] + r"{\large Anonymous submission}" + t[b:]
    t = re.sub(r"\\textbf\{Author contributions \(CRediT\)\.\}[^\n]*\n", r"\\textbf{Author contributions.} Withheld for review." + "\n", t)
    t = re.sub(r"\\textbf\{Related manuscripts\.\}[^\n]*\n", r"\\textbf{Related manuscripts.} Withheld for review." + "\n", t)
    t = _self_bib_main(t)
    t = SELF_CITE.sub("Anonymous, ", t).replace("Anonymous, , ", "Anonymous, ")
    t = re.sub(r"Anonymous,\s*\(", "Anonymous (", t)
    for n in NAMES:
        assert n not in t, n
    return t


def supplement(t):
    t = re.sub(r"\\author\{.*?\}\}\s*\n", r"\\author{Anonymous}" + "\n", t, flags=re.S)
    t = t.replace(r"\fancyhead[L]{\small Niroula, Niroula and Khatiwada}", r"\fancyhead[L]{\small Anonymous}")
    t = t.replace("Niroula, Niroula and Khatiwada, November 2026", "Anonymous submission, November 2026")
    t = _self_bib_supp(t)
    for n in NAMES:
        assert n not in t, n
    return t
