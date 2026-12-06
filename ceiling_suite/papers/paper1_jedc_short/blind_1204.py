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

Second instruction of 4 December 2026: the switch \\ifanonymous. Every source now defines it. In the named sources
(switch_named, applied by build_short.py when it writes the three named files) it is false, and the commit
identifiers, the author block with the affiliations, the running head and the title line with the names sit in
its \\else branch: \\ifanonymous[redacted for blind review]\\else ... \\fi. The named PDFs print what they
printed before. In the anonymous sources it is true and the \\else branch is EMPTY: the identifiers are not in
those files at all (a journal may ask for the source), and the PDF prints "[redacted for blind review]" where a
commit identifier stood. The anonymous copies are still made from the text without the switch, by the passes above;
the self-citations, the contribution statement and the list of related manuscripts are replaced there by the
earlier passes and are not inside the switch.
"""
import re

REPO_COMMITS = ('807a63b', '2691584', '67fedbe', 'a52ceea')
TOOL_COMMITS = ('5045d00', 'd13f23b')
WITHHELD = 'commit identifier withheld for review'
REDACTED = '[redacted for blind review]'
SWITCH = r'\newif\ifanonymous'
ANON_TRUE = SWITCH + r'\anonymoustrue' + '  % double-blind copy: the else branches of the switch are empty\n'
ANON_FALSE = SWITCH + r'\anonymousfalse' + '  % named copy; the double-blind copies are separate generated files\n'


def _wrap(x):
    return r'\ifanonymous' + REDACTED + r'\else ' + x + r'\fi'


def _define(t, line, who):
    """The switch, on the line after \\documentclass."""
    i = t.index('\n', t.index(r'\documentclass')) + 1
    if SWITCH in t:
        raise SystemExit(f'blind_1204 [{who}]: the switch is already defined')
    return t[:i] + line + t[i:]


def named_reading(t):
    """The named source as it prints: every wrapped commit identifier back to its bare form. Verifiers that match
    exact snippets of the named text (verify_taiwan_numbers.py) read the source through this."""
    return re.sub(r'\\ifanonymous' + re.escape(REDACTED) + r'\\else (\\texttt\{[0-9a-f]{7}\})\\fi', r'\1', t)


def switch_named(t, who):
    """The named sources: identifiers inside the else branch of the switch. Counts are checked."""
    t = _define(t, ANON_FALSE, who)
    n_commits = len(re.findall(r'\\texttt\{[0-9a-f]{7}\}', t))
    t = re.sub(r'(\\texttt\{[0-9a-f]{7}\})', lambda m: _wrap(m.group(1)), t)
    if who == 'main':
        a = t.index(r'{\large Pratik Niroula\footnote{')
        b = t.index('\n', t.index(r'Sujan Khatiwada\footnote{', a))
        block = t[a:b]
        if not (block.startswith(r'{\large ') and block.endswith('}}')):
            raise SystemExit('blind_1204 [main]: author block not recognised')
        t = t[:a] + r'{\large ' + _wrap(block[len(r'{\large '):-1]) + '}' + t[b:]
        t = _sub(t, r"\fancyhead[L]{\small\scshape Niroula, Niroula and Khatiwada}",
                 r"\fancyhead[L]{\small\scshape " + _wrap("Niroula, Niroula and Khatiwada") + "}", 1, who)
        want = 0
    else:
        a = t.index(r'\author{Pratik Niroula\thanks{')
        b = t.index('\n', t.index(r'\and Sujan Khatiwada\thanks{', a))
        block = t[a:b]
        if not block.endswith('}}'):
            raise SystemExit(f'blind_1204 [{who}]: author block not recognised')
        t = t[:a] + r'\author{' + _wrap(block[len(r'\author{'):-1]) + '}' + t[b:]
        t = _sub(t, r"\fancyhead[L]{\small Niroula, Niroula and Khatiwada}",
                 r"\fancyhead[L]{\small " + _wrap("Niroula, Niroula and Khatiwada") + "}", 1, who)
        t = _sub(t, r"{\normalsize Niroula, Niroula and Khatiwada, \paperdate}",
                 r"{\normalsize " + _wrap("Niroula, Niroula and Khatiwada") + r", \paperdate}", 1, who)
        want = 6 if who == 'supplement' else 0
    if n_commits != want:
        raise SystemExit(f'blind_1204 [{who}]: {n_commits} commit identifiers found, {want} expected')
    return t


def _switch_anon(t, who):
    """The anonymous sources: the switch is true and its else branches are empty. Blind panel of 5 December 2026
    (R5-032): pdfTeX writes no file names or dates of the included figures into the blind PDF."""
    return _define(t, ANON_TRUE + '\\pdfsuppressptexinfo=-1\n', who)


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
    return _check(_switch_anon(_keys(t), 'main'), 'main')


def supplement(t):
    who = 'supplement'
    t = _sub(t, r"03:55 UTC (commit \texttt{807a63b})", r"03:55 UTC (" + WITHHELD + ")", 1, who)
    t = _sub(t, r"05:30 UTC, commit \texttt{2691584})", r"05:30 UTC; " + WITHHELD + ")", 1, who)
    t = _sub(t, r"15:58 UTC, commit \texttt{67fedbe})", r"15:58 UTC; " + WITHHELD + ")", 1, who)
    t = _sub(t, r"(Lean 4.34.1 commit \texttt{5045d00}, Mathlib commit \texttt{d13f23b})",
             r"(Lean 4.34.1 and a pinned Mathlib; the two commit identifiers are in the replication archive)", 1, who)
    t = _sub(t, r"seed $20261128$", r"seed $20{,}261{,}128$", 1, who)
    t = _sub(t, r"seed $20261107$", r"seed $20{,}261{,}107$", 1, who)
    # post hoc runs of 5 December 2026 (seeds printed plain in the named copy)
    t = _sub(t, r"seed $20261205$", r"seed $20{,}261{,}205$", 1, who)
    t = _sub(t, r"seed $20261206$", r"seed $20{,}261{,}206$", 2, who)  # round 12 added the 200-panel run
    t = _sub(t, r"$0.0068764$ at $w=10$:", r"$6.8764\times10^{-3}$ at $w=10$:", 1, who)
    t = _sub(t, r"seed $20261207$", r"seed $20{,}261{,}207$", 1, who)  # round 4: the 999-resample bootstrap
    t = _sub(t, r"$0.00032288$", r"$3.2288\times10^{-4}$", 1, who)  # round 4: eight digits read as a hash
    n = t.count(WITHHELD)
    if n != 4:
        raise SystemExit(f'blind_1204 [{who}]: {n} withheld commit identifiers, 4 expected')
    t = t.replace(WITHHELD, 'commit ' + r'\ifanonymous' + REDACTED + r'\else\fi')
    # blind panel of 5 December 2026 (R5-003): no clock time of a commit or a data request in the blind copy
    # blind panel round 3 (R5-002): the timeline stays grammatical without the clock times
    t = t.replace(r"and validation data (2017--2018) at 16:38 UTC.", r"and validation data (2017--2018) the same day.")
    t = t.replace(r"and last at 15:38 UTC.", r"and last requested later that day.")
    t = re.sub(r",? at \d{2}:\d{2} UTC", "", t)
    t = re.sub(r" \(\d{2}:\d{2} UTC\)", "", t)
    t = re.sub(r", \d{2}:\d{2} UTC", "", t)
    if re.search(r"\d{2}:\d{2} UTC", t):
        raise SystemExit(f'blind_1204 [{who}]: a clock time is left')
    return _check(_switch_anon(_keys(t), who), who)
