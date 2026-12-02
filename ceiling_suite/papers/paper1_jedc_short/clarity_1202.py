"""Pass of 2 December 2026: clarity edits to the main text (applied after ssrn_1202.main_text).

The edits are sentence- and paragraph-level rewrites that keep every claim, number, qualification, reference and
registered quote. They live in clarity_1202_edits.json as a list of {"old", "new", "why"}; each "old" must occur exactly
once in the text the pass receives. Theorem-type environments, displays, tables, figures, the Declarations and the
References are not edited. The abstract is replaced by a shorter version with the same claims and qualifications.
An independent check compared every old/new pair and the abstract; its nine amendments and two abstract fixes are
applied (leanbuild/fresh/clarity_claims_check.md).
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
EDITS = HERE / 'clarity_1202_edits.json'

ABSTRACT = (
    r"A supervisor can measure how strongly a market feeds back on its own prices long before it can say which traders "
    r"produce the feedback. We show where that line falls and what crossing it costs. In a linear market, and in a "
    r"stationary equilibrium with inventory-averse dealers, every public outcome depends on the trading algorithms only "
    r"through one aggregate, their feedback kernel. With persistence, impact and a memory bound known, one passive record "
    r"of pricing errors shows whether a uniform cut in feedback trading meets a stability ceiling, at a rate free of how "
    r"similar the traders are. Deciding from that record whether halting one class does the same can take of order "
    r"$(\Delta\eta)^{-(4K-2)}$ observations for $K$ classes whose memories lie within $\Delta\eta$, even near "
    r"instability. Verified class records remove this penalty before a halt, and a pilot removes it after. When dealer "
    r"impact responds, the uniform cut still lowers feedback in the principal equilibrium (the one reached continuously "
    r"from a market without feedback) but can raise it in another. Its effect is also learned more slowly: near any regular "
    r"population, with the number of trader groups unrestricted, the best attainable error is $T^{-h/2}$ up to "
    r"logarithms, and an estimator using prices alone attains it. Here $h \in (0,1)$ is the harmonic measure of the unit "
    r"circle, seen from the post-cut root, in the unit disk slit along the memory range $[0, \bar r]$. Relabeling erodes "
    r"class records and untagged surveillance provokes crowding, which favors audit trails that link accounts to owners. "
    r"Formal versions of the main theorems, for finite populations, are machine-checked in Lean~4.")


def _apply(t, old, new):
    n = t.count(old)
    if n != 1:
        raise SystemExit(f'clarity_1202: expected 1 occurrence, found {n}: {old[:100]!r}')
    return t.replace(old, new)


def abstract(t):
    a = t.index(r'\begin{abstract}')
    b = t.index(r'\end{abstract}', a)
    if 'A supervisor can measure how strongly a market feeds back' not in t[a:b]:
        raise SystemExit('clarity_1202: abstract has changed upstream')
    return t[:a] + '\\begin{abstract}\n\\noindent\n' + ABSTRACT + '\n' + t[b:]


def main_text(t):
    t = abstract(t)
    if EDITS.exists():
        for e in json.loads(EDITS.read_text()):
            t = _apply(t, e['old'], e['new'])
    return t
