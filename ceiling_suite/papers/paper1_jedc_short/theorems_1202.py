"""Pass of 2 December 2026: readable theorem statements (applied after clarity_1202.main_text).

Twelve main-text theorems and propositions are restructured without changing their mathematical content: shared
setup and estimator constructions move to an unnumbered setting paragraph just before the statement, which then opens
"In this setting" or refers to "the estimate defined above"; long sentences are split; one explanation moves to the
paragraph after the theorem. No numbered environment is added, so numbering of results, parts and labels is unchanged.
The edits are in theorems_1202_edits.json; an independent check compared every hypothesis and conclusion of each old
statement with the new text (leanbuild/fresh/theorem_check.md), and its amendments are applied in that file.
"""
import json
from pathlib import Path

EDITS = Path(__file__).resolve().parent / 'theorems_1202_edits.json'


def main_text(t):
    for e in json.loads(EDITS.read_text()):
        n = t.count(e['old'])
        if n != 1:
            raise SystemExit(f"theorems_1202: expected 1 occurrence, found {n}: {e['old'][:100]!r}")
        t = t.replace(e['old'], e['new'])
    return t
