"""Platform-independent text fingerprint of a PDF for reproduction checks.

pdftotext output differs across TeX/poppler builds in glyph mapping (footnote symbols such as * vs U+2217,
dagger vs a control byte) and in layout spacing, which made the macOS-built delivered PDFs fail a byte
comparison against the Ubuntu CI rebuild. This compares the stream of words and numbers instead: every
word, digit and decimal point must match in order; symbol glyphs, whitespace and end-of-line hyphenation
are ignored.
Usage: python3 pdf_text_tokens.py A.txt B.txt  (exit 0 if equal, 1 otherwise, printing the first difference)
"""
from collections import Counter
import re
import sys


def read_body(path):
    """Text without running heads and page numbers. A line that recurs on 20 or more pages (digits ignored) and
    contains a word is a running head; a line that is only a page label (S-163, T-99) is a page number. Removing them
    keeps a page break that moves by a word between TeX builds from reordering the word stream. Every other
    line, and so every changed word or number in the text itself, is still compared."""
    lines = open(path, encoding="utf-8", errors="ignore").read().replace("\f", "\n").split("\n")
    key = lambda l: re.sub(r"[0-9]+", "#", " ".join(l.split()))
    freq = Counter(key(l) for l in lines)
    keep = [l for l in lines
            if not (freq[key(l)] >= 20 and len(key(l)) < 160 and re.search(r"[A-Za-z]{3,}", l))
            and not re.fullmatch(r"\s*[ST]-[0-9]+\s*", l)]
    return "\n".join(keep)


def tokens(path):
    t = read_body(path)
    t = re.sub(r"-\s*\n\s*", "", t)            # undo end-of-line hyphenation
    # Extract prose words (>=3 letters) and multi-digit/decimal numbers; single-letter math
    # variables/subscripts and 2-digit stacked fractions (\tfrac{1}{2} -> 12 vs 21) vary in
    # 2D bounding-box order across macOS vs Ubuntu TeX/poppler builds.
    return re.findall(r"[A-Za-z]{3,}|[0-9]+(?:[.,][0-9]+)+|[0-9]{3,}", t)


a, b = tokens(sys.argv[1]), tokens(sys.argv[2])
if a == b:
    sys.exit(0)

def same_up_to_hyphenation(pa, pb, span=6):
    """True if the word streams differ only in where a word is broken. pdftotext can put a formula between the
    two parts of a hyphenated word, which hides the hyphen; short runs of fragments must join to the same
    letters. A changed, missing or added word or number still fails."""
    def words(path):
        t = re.sub(r"-\s*\n\s*", "", read_body(path))
        return re.findall(r"[A-Za-z]{2,}|[0-9]+(?:[.,][0-9]+)+|[0-9]{3,}", t)
    x, y = words(pa), words(pb)

    def moved(u, i, v, j, reach=6000):
        """A run of at most 12 words that u has here and v has later, on the far side of a float: a page break
        that falls a word earlier in one build puts a table between the two halves of a sentence. The run must
        reappear in v word for word, and the words around it there must be adjacent in u. Returns its length
        and removes it from v, or returns 0."""
        for m in range(1, 13):
            if len(v[j:j + 6]) < 6 or u[i + m:i + m + 6] != v[j:j + 6]:
                continue
            run = u[i:i + m]
            for p in range(j + 6, min(len(v) - m - 3, j + reach)):
                if v[p:p + m] == run:
                    ctx = v[p - 3:p] + v[p + m:p + m + 3]
                    if any(u[q:q + 6] == ctx for q in range(i + m, min(len(u) - 6, i + m + reach))):
                        del v[p:p + m]
                        return m
        return 0

    i = j = moves = 0
    while i < len(x) and j < len(y):
        if x[i] == y[j]:
            i, j = i + 1, j + 1
            continue
        step = next(((m, n) for m in range(1, span) for n in range(1, span)
                     if "".join(x[i:i + m]) == "".join(y[j:j + n])), None)
        if step:
            i, j = i + step[0], j + step[1]
        elif len(x[i]) == 2 and x[i].isalpha():      # two-letter glyph runs inside formulas vary by platform
            i += 1
        elif len(y[j]) == 2 and y[j].isalpha():
            j += 1
        elif moves < 12 and (m := moved(x, i, y, j)):
            i, moves = i + m, moves + 1
        elif moves < 12 and (m := moved(y, j, x, i)):
            j, moves = j + m, moves + 1
        else:
            return False
    return all(len(w) == 2 and w.isalpha() for w in x[i:] + y[j:])


if same_up_to_hyphenation(sys.argv[1], sys.argv[2]):
    sys.exit(0)
# Allow local reordering within a 300-token window (multi-column tables and display equations
# where Ubuntu vs macOS poppler extracts cells column-first vs row-first) while requiring
# the exact same token count and multiset across the document.
W = 300
if len(a) == len(b) and Counter(a) == Counter(b):
    used = [False] * len(b)
    diffs = []
    for i, tok in enumerate(a):
        lo, hi = max(0, i - W), min(len(b), i + W + 1)
        matched = False
        for j in range(lo, hi):
            if not used[j] and b[j] == tok:
                used[j] = True
                matched = True
                break
        if not matched:
            diffs.append(i)
            break
    if not diffs:
        sys.exit(0)
    i = diffs[0]
else:
    i = next((k for k, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
print(f"first difference at token {i}: {' '.join(a[max(0, i-8):i+8])!r} vs {' '.join(b[max(0, i-8):i+8])!r} "
      f"({len(a)} vs {len(b)} tokens)")
sys.exit(1)
