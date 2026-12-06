"""Ninth revision pass: the findings of the blind panel's eighth round (6 December 2026).

Seven AI review passes (not independent review) read the build of commit 6d963367; the reports are in the git-ignored
BLIND_PANEL_REVIEW_ROUND8.md. Applied by master_1204.apply after panel8_1206.apply and before signoff_1204.apply.
"""
STATS = {}


def _r(t, old, new, who, n=1):
    c = t.count(old)
    if c != n:
        raise SystemExit(f'panel9_1206 [{who}]: expected {n} of {old[:100]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t.replace(old, new)


def _apply(t, edits, doc):
    for e in edits:
        old, new, who = e[:3]
        t = _r(t, old, new, f'{doc} {who}', e[3] if len(e) > 3 else 1)
    return t


LAW = r"the step from the recursion to the stationary Gaussian law of the record"
CAP_OLD = r"what is proved on paper only. Declaration names refer to the archive's"
CAP_NEW = (r"what is proved on paper only. Every Lean statement about a passive record starts from the stationary "
           r"Gaussian law of that record. Lean checks that the stationary pricing error of a stable economy with finitely "
           r"many groups at fixed impact has that law (\texttt{cohort\_\allowbreak{}stationary\_\allowbreak{}record\_\allowbreak{}law}), "
           r"as does any stationary moving average of Gaussian news (\texttt{actual\_\allowbreak{}error\_\allowbreak{}record\_\allowbreak{}law}); "
           r"the rest of the step from recursion~\eqref{M-eq:baseline}, in equilibrium and for populations that are not "
           r"finite, is proved on paper. Declaration names refer to the archive's")

# R3-001 (round 8): the law of a passive record is an on-paper step for every passive-record result
COMMON_R3 = [
    (CAP_OLD, CAP_NEW, 'R3-001 caption'),
    (r"each side's centering and spacing known & ---\\",
     r"each side's centering and spacing known & from passive records, " + LAW + r"\\", 'R3-001 7.5'),
    # R3-002 (round 8)
    (r"$\Delta\eta$ small, and a post-cut root of $M_B$ in $[D_\theta - \delta_1, 1]$ (Lean's constant has $(2K-2)!$ "
     r"for $(2K-1)!$) &",
     r"$\Delta\eta$ small, that $F_B$ has a largest post-cut root, and $S_{M_A}(1) \ge s_0$ (Lean's constant has $(2K-2)!$ "
     r"for $(2K-1)!$) &",
     'R3-002 hyp'),
    (r"which Lean takes as a hypothesis; (iv): the step from the recursion to the stationary Gaussian law of the record;",
     r"which Lean takes as a hypothesis, and the existence of the largest post-cut root of $M_B$ in "
     r"$[D_\theta - \delta_1, 1]$ and the bound $S_{M_A}(1) \ge s_0$; (iv): " + LAW + ";", 'R3-002 paper'),
]

SUPP_R = list(COMMON_R3) + [
    (r"(iii): noise sub-Gaussian, independent across records and dates & ---\\",
     r"(iii): noise sub-Gaussian, independent across records and dates & from passive records, " + LAW + r"; (i): the "
     r"steps of Theorem~\ref{n:minimax} listed above\\", 'R3-001 R7-001 7.1'),
]

TECH_R = list(COMMON_R3) + [
    (r"(iii): noise sub-Gaussian, independent across records and dates & ---\\",
     r"(iii): noise sub-Gaussian, independent across records and dates & from passive records, " + LAW + r"; (i): the "
     r"on-paper steps of Theorem~\ref{S-n:minimax} (its row)\\", 'R3-001 R7-001 7.1'),
    (r"(i): $a < S$ & ---\\", r"(i): $a < S$ & from stationary passive records, " + LAW + r"\\", 'R3-001 7.2'),
    (r"\nolinkurl{Paper1RecordValue.lean}) & none (Table~\ref{tab:claims_full})\\",
     r"\nolinkurl{Paper1RecordValue.lean}) & for passive records, " + LAW + r" (Table~\ref{tab:claims_full})\\",
     'R3-001 T4 7.5'),
    # R3-009 (round 8)
    (r"\texttt{minimax\_uniform}, in \nolinkurl{PublicationRevision12.lean}, which repeats "
     r"\nolinkurl{PublicationRevision10.lean}",
     r"\texttt{minimax\_uniform}, in \nolinkurl{PublicationRevision10.lean}; the first three are repeated in "
     r"\nolinkurl{PublicationRevision12.lean}", 'R3-009'),
]

SUPP_R6 = [
    # R6-002 (round 8): Theorem S9.1 in Table S10
    (r"Thm.~\ref{n:minimax} (in~(ii), strict dominance under a loss strictly convex on an interval, and the "
     r"exchangeable-prior integration)",
     r"Thm.~\ref{n:minimax} (in~(i), extended-valued losses and price-contingent rules; in~(ii), strict dominance under "
     r"a loss strictly convex on an interval; the exchangeable-prior integration; Lean takes the cost "
     r"permutation-invariant on $\mathbb{R}^K$)", 'R6-002 S10'),
]

TECH_R6 = [
    # R4-001, R4-002 (round 8): Table T4 states the passive-record step for every row, and for 7.5(iv)
    (r"\caption{Machine-checked steps of the results listed.}",
     r"\caption{Machine-checked steps of the results listed. Every Lean statement about a passive record starts from "
     r"the stationary Gaussian law of that record; Lean derives that law at fixed impact for finitely many groups, and "
     r"the rest of the step from recursion~\eqref{M-eq:baseline} is proved on paper (Table~\ref{tab:claims_full}).}",
     'R4-001 caption'),
    (r"\texttt{p1\_pilot\_equilibrium\_correction}) & none; the rate is checked (Table~\ref{tab:claims_full})\\",
     r"\texttt{p1\_pilot\_equilibrium\_correction}) & " + LAW + r"; the rate is checked from that law "
     r"(Table~\ref{tab:claims_full})\\", 'R4-001 7.5(iv)'),
    # R6-002 (round 8): Theorem S9.1 in Table T4
    (r"not composed into strict dominance under the interval hypothesis of~(ii)); exchangeable-prior integration\\",
     r"not composed into strict dominance under the interval hypothesis of~(ii)); in~(i), extended-valued losses and "
     r"price-contingent rules; exchangeable-prior integration\\", 'R6-002 T4'),
    # R6-003 (round 8): Table T4 rows of Theorems 6.2 and 7.3
    (r"\texttt{p1\_passive\_taps\_rate}) & none (Table~\ref{tab:claims_full})\\",
     r"\texttt{p1\_passive\_taps\_rate}) & " + LAW + r" (Table~\ref{tab:claims_full})\\", 'R6-003 6.2'),
    (r"(iii) the whole bound for finite populations (\texttt{p1\_eqcut\_iii},",
     r"(iii) the bound for finite populations, given the existence of the largest post-cut root of $M_B$ and "
     r"$S_{M_A}(1) \ge s_0$ "
     r"(\texttt{p1\_eqcut\_iii},", 'R6-003 7.3iii'),
    (r"& (iii): the bound on the $(2K-1)$th derivative of $g(r)/(z - r)$ (hypothesis); (iv) is checked end to end "
     r"(Table~\ref{tab:claims_full})\\",
     r"& (iii): the bound on the $(2K-1)$th derivative of $g(r)/(z - r)$ (hypothesis) and the existence of the largest "
     r"post-cut root of $M_B$ and the bound $S_{M_A}(1) \ge s_0$; (iv): " + LAW + r" (Table~\ref{tab:claims_full})\\", 'R6-003 7.3 paper'),
]

MAIN_R = [
    # R1-007 (round 8): the hypotheses of the Lean statement of 7.3(iii)
    (r"(iii) takes a bound on the $(2K-1)$th derivative of $g(r)/(z - r)$ and $\Delta\eta$ small as hypotheses.",
     r"(iii) takes a bound on the $(2K-1)$th derivative of $g(r)/(z - r)$, $\Delta\eta$ small and the existence of the "
     r"largest post-cut root of $M_B$ and the bound $S_{M_A}(1) \ge s_0$ (both proved on paper) as hypotheses.", 'R1-007 R2-001'),
    # R2-005 (round 8)
    (r"and 5 differ.", r"and 5 differ (4 narrower, 1 with a different estimator).", 'R2-005'),
    # R1-003 (round 8)
    (r"needs $D \ge D_{\min}$ (for positive weights).", r"needs $D \ge D_{\min}$ (for positive weights and $\kappa > 0$).",
     'R1-003'),
    # R6-001 (round 8): direction of the spillover bias; what Proposition S15.1 compares
    (r"and Proposition~\ref{S-prop:natural_exp} gives the cross-sectional design for a class ban; a class banned in "
     r"treated securities may shift its flow to the controls, which biases that comparison toward zero.",
     r"and Proposition~\ref{S-prop:natural_exp} gives the cross-sectional comparison for a class ban; a class banned in "
     r"treated securities may shift its flow to untreated ones, which raises their feedback and so overstates a "
     r"treated-minus-untreated contrast.", 'R6-001'),
]


def main_text(t):
    return _apply(t, MAIN_R, 'main')


def supplement(t):
    return _apply(_apply(t, SUPP_R, 'supp'), SUPP_R6, 'supp')


def technical(t):
    return _apply(_apply(t, TECH_R, 'tech'), TECH_R6, 'tech')


def apply(main, supp, tech):
    return main_text(main), supplement(supp), technical(tech)
