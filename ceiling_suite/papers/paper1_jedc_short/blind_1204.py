"""Fix 14 of the master revision plan of 4 December 2026: the double-blind copies only.

Applied by build_short.py to the anonymous copies of the main text and the Online Supplement, after
anonymize_1129, master_1204.anon_supplement_pre and improve_1203.anon_supplement. The named files (the journal files
with authors, Paper1_SSRN.pdf, the Technical Appendix) are not touched.

What the anonymous supplement still carried, found by scanning the built file:
  - three commits of the authors' repository in the list of amendments of the Taiwan test (807a63b, 2691584,
    67fedbe); an earlier pass had withheld one other commit (a52ceea);
  - the commits of the Lean toolchain and of Mathlib. They are public and do not identify the authors, but the
    plan's scanner counts every string of 7 to 40 hexadecimal characters, so the anonymous copy points to the
    replication archive for them;
  - citation keys of the authors' own working papers (niroula2026b, niroula2026c). The reference list already
    prints "Anonymous", but hyperref writes the keys into the PDF as link destinations;
  - two bootstrap seeds and one decimal that are not identifiers but match the scanner's pattern
    (20261128, 20261107, 0.0068764). In the anonymous copy the seeds are printed with thousands separators and the
    decimal in scientific notation. The values are unchanged.
PDF metadata: the anonymous copies already set pdfauthor={} and the joined file is written with an empty author.
"""
import re

REPO_COMMITS = ('807a63b', '2691584', '67fedbe', 'a52ceea')
TOOL_COMMITS = ('5045d00', 'd13f23b')
WITHHELD = 'commit identifier withheld for review'


def _sub(text, old, new, n, who):
    if text.count(old) != n:
        raise SystemExit(f'blind_1204 [{who}]: expected {n} of {old[:60]!r}, found {text.count(old)}')
    return text.replace(old, new)


def _keys(t):
    """Citation keys that carry a surname."""
    return re.sub(r'niroula(2026[a-z])', r'anon\1', t)


def _check(t, who):
    low = t.lower()
    for w in ('niroula', 'khatiwada', 'mankato', 'tribhuvan', 'github.com') + REPO_COMMITS + TOOL_COMMITS:
        if w in low:
            raise SystemExit(f'blind_1204 [{who}]: {w!r} is still in the anonymous copy')
    return t


def main_text(t):
    return _check(_keys(t), 'main')


def supplement(t):
    who = 'supplement'
    t = _sub(t, r"03:55 UTC (commit \texttt{807a63b})", r"03:55 UTC (" + WITHHELD + ")", 1, who)
    t = _sub(t, r"05:30 UTC, commit \texttt{2691584})", r"05:30 UTC; " + WITHHELD + ")", 1, who)
    t = _sub(t, r"15:58 UTC, commit \texttt{67fedbe})", r"15:58 UTC; " + WITHHELD + ")", 1, who)
    t = _sub(t, r"(Lean 4.34.1 commit \texttt{5045d00}, Mathlib commit \texttt{d13f23b})",
             r"(Lean 4.34.1 and a pinned Mathlib; the two commit identifiers are in the replication archive)", 1, who)
    t = _sub(t, r"seed $20261128$", r"seed $20{,}261{,}128$", 1, who)
    t = _sub(t, r"seed $20261107$", r"seed $20{,}261{,}107$", 1, who)
    t = _sub(t, r"$0.0068764$ at $w=10$, against $\Phi^*=0.0068764$",
             r"$6.8764\times10^{-3}$ at $w=10$, against $\Phi^*=6.8764\times10^{-3}$", 1, who)
    return _check(_keys(t), who)
