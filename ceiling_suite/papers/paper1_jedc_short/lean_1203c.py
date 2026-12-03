"""Third pass of 3 December 2026 (applied in build_short.py after improve_1203b.apply): results that were proved on
paper only and are now machine-checked, one block per Lean revision. Each block updates the claims register of the
Online Supplement, the full register of the Technical Appendix and the archive table, and, where the paper's proof
used an argument that Lean replaces, the proof text. Every replacement is counted; a wrong count stops the build.

Revision 61: Theorem 5.1(iv), stability for weights of both signs. For fixed distinct rates, a bound on S_M over the
interval of part (iv) bounds the total variation of the weights (the partial fractions 1/(D - r_i) are linearly
independent), so the bound of Revision 59 applies. The paper's proof said "by continuity of eigenvalues"; it now gives
this argument. The threshold depends on the rates, and the registers say so.
"""
from pathlib import Path

import improve_1203 as base

_sub = base._sub
_tt = base._tt


def rev61(supp, tech):
    who = 'rev61'
    # proof of Theorem 5.1(iv)
    supp = _sub(supp, r"Stability holds by continuity of eigenvalues from $M = 0$.",
                r"Stability: the state dynamics are Schur stable whenever $\kappa\sum_i|w_i/(D-r_i)|/(1-r_i)<1$. For "
                r"positive weights this holds at every solution with rates below $D$. For weights of both signs, merge "
                r"groups with equal rates; the functions $D\mapsto1/(D-r_i)$ are then linearly independent, so for "
                r"fixed rates $\sum_i|w_i|\le C\sup_{|D-1|\le\delta}|S_M(D)|\le C\epsilon$, and the bound holds for "
                r"small $\epsilon$. The threshold then depends on the rates.", 1, who)
    # claims register (supplement)
    supp = _sub(supp, r"Schur stability for positive weights with rates below $D$, and for signed weights of small total "
                r"variation & --- & stability in~(iv) for signed weights that are small only in the norm of that part\\",
                r"Schur stability for positive weights with rates below $D$, and in~(iv) for weights of any sign & "
                r"(iv), weights of both signs: distinct rates and a threshold for $\epsilon$ that depends on them & ---\\",
                1, who)
    # full register (Technical Appendix)
    tech = _sub(tech, r"and for signed weights of small total variation (" + _tt('inventory_schur_stable_of_abs')
                + r") & --- & stability in~(iv) for signed weights that are small only in the norm of that part "
                r"(continuity of eigenvalues)\\",
                r"and for signed weights of small total variation (" + _tt('inventory_schur_stable_of_abs')
                + r"); in~(iv), for weights of any sign with $|S_M|$ small on the interval ("
                + _tt('weights_bounded_by_SM') + r", " + _tt('inventory_schur_stable_small_signed')
                + r") & (iv), weights of both signs: distinct rates and a threshold that depends on them & ---\\",
                1, who)
    return supp, tech


MAPPING_OLD = (r"each with a correspondence note) & stability in Theorem~5.1(iv) for signed weights that are small only "
               r"in the norm of that part\\")
MAPPING_NEW = r"each with a correspondence note) & ---\\"
MAPPING_ROW = (
    r"""Revision 61 & Theorem~5.1(iv): Schur stability for weights of any sign, for fixed distinct rates and $|S_M|$ """
    r"""small on the interval of that part (\nolinkurl{PublicationRevision61.lean}, with a correspondence note) & ---\\""")


def mapping_table():
    """The archive table lean_mapping_table.tex (rewritten on every build by the earlier passes)."""
    p = Path(__file__).with_name('lean_mapping_table.tex')
    t = p.read_text()
    end = '\\bottomrule\n\\end{longtable}'
    if t.count(MAPPING_OLD) != 1 or 'Revision 61' in t or t.count(end) != 1:
        raise SystemExit('lean_1203c [mapping_table]: unexpected state of lean_mapping_table.tex')
    t = t.replace(MAPPING_OLD, MAPPING_NEW)
    p.write_text(t.replace(end, MAPPING_ROW + '\n' + end))


def apply(main, supp, tech):
    supp, tech = rev61(supp, tech)
    mapping_table()
    return main, supp, tech
