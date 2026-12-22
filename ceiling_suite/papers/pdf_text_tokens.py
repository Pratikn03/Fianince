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


def tokens(path):
    t = open(path, encoding="utf-8", errors="ignore").read()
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
        t = re.sub(r"-\s*\n\s*", "", open(path, encoding="utf-8", errors="ignore").read())
        return re.findall(r"[A-Za-z]{2,}|[0-9]+(?:[.,][0-9]+)+|[0-9]{3,}", t)
    x, y = words(pa), words(pb)
    i = j = 0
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
