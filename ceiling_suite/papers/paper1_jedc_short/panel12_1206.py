"""Twelfth revision pass: the findings of the blind panel's eleventh round (6 December 2026).

Seven AI review passes (not independent review) read the build of commit 5c872353; the reports are in the git-ignored
BLIND_PANEL_REVIEW_ROUND11.md. Applied by master_1204.apply after panel11_1206.apply and before signoff_1204.apply.
"""
STATS = {}


def _r(t, old, new, who, n=1):
    c = t.count(old)
    if c != n:
        raise SystemExit(f'panel12_1206 [{who}]: expected {n} of {old[:100]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t.replace(old, new)


def _apply(t, edits, doc):
    for e in edits:
        old, new, who = e[:3]
        t = _r(t, old, new, f'{doc} {who}', e[3] if len(e) > 3 else 1)
    return t


MAIN_R = [
    # R3-009 (round 11): the published version is 2024
    (r"Katz et al.\ (2023)", r"Katz et al.\ (2024)", 'R3-009'),
]
SUPP_R = []
TECH_R = []


def main_text(t):
    return _apply(t, MAIN_R, 'main')


def supplement(t):
    return _apply(t, SUPP_R, 'supp')


def technical(t):
    return _apply(t, TECH_R, 'tech')


def apply(main, supp, tech):
    return main_text(main), supplement(supp), technical(tech)
