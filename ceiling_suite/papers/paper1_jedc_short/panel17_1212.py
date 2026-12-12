"""Edits of 12 December 2026: S. Khatiwada's review of the 226-page version and the checks of the revision plan.

Applied by build_short.py right after panel16_1211.apply. Each edit in panel17_1212_edits.json names the document, the
exact text it replaces, how often that text occurs, the review entry or check it answers and the list it comes from
(src). A count that differs stops the build.

Three sections of the Technical Appendix are written by their own modules, and the plan tests require the printed section
to equal the module's text. Their edits are in panel17_1212_sections.json and are made inside the module, by the
decorator in_section.

Sources of the new numbers:
  ceiling_suite/p1_empirics/p1_dev_robustness_1212.py   Taiwan development data 2013-2016 (post hoc, not registered)
  exploratory_dex_shock/gmx_robustness_1212.py          GMX v2 study (post hoc, not registered)
  ceiling_suite/p1_theory/proof_falsification_1212.py   numerical checks of statements of the theory
"""
import functools
import json
from pathlib import Path

EDITS = Path(__file__).with_name('panel17_1212_edits.json')
SECTIONS = Path(__file__).with_name('panel17_1212_sections.json')
STATS = {}


def in_section(module):
    """Decorator for tex_section of `module`: make the edits that panel17_1212_sections.json lists for it."""
    def wrap(f):
        @functools.wraps(f)
        def g():
            text = f()
            for e in json.loads(SECTIONS.read_text()):
                if e['module'] == module:
                    if text.count(e['old']) != e['n']:
                        raise SystemExit(f"panel17_1212 [{module}: {e['finding']}]: expected {e['n']} of {e['old'][:70]!r}")
                    text = text.replace(e['old'], e['new'])
            return text
        return g
    return wrap


def apply(main, supp, tech):
    docs = {'main': main, 'supp': supp, 'tech': tech}
    for i, e in enumerate(json.loads(EDITS.read_text())):
        got = docs[e['doc']].count(e['old'])
        if got != e['n']:
            raise SystemExit(f"panel17_1212 [{i}: {e['finding']}, {e['doc']}]: expected {e['n']} of {e['old'][:70]!r}, found {got}")
        docs[e['doc']] = docs[e['doc']].replace(e['old'], e['new'])
        STATS[e['src']] = STATS.get(e['src'], 0) + 1
    return docs['main'], docs['supp'], docs['tech']
