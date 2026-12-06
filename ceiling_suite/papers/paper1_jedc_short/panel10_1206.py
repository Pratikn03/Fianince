"""Tenth revision pass: the findings of the blind panel's ninth round (6 December 2026).

Seven AI review passes (not independent review) read the build of commit 2233b2f0; the reports are in the git-ignored
BLIND_PANEL_REVIEW_ROUND9.md. Applied by master_1204.apply after panel9_1206.apply and before signoff_1204.apply.
"""
STATS = {}


def _r(t, old, new, who, n=1):
    c = t.count(old)
    if c != n:
        raise SystemExit(f'panel10_1206 [{who}]: expected {n} of {old[:100]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t.replace(old, new)


def _apply(t, edits, doc):
    for e in edits:
        old, new, who = e[:3]
        t = _r(t, old, new, f'{doc} {who}', e[3] if len(e) > 3 else 1)
    return t


SIG = (r"signals that also depend on the fundamental path and exogenous public variables (in Lean the signal is a "
       r"function of the price path; the claims about laws for a random fundamental are argued on paper)")

SUPP_R = [
    # R3-001 (round 9): Theorem 4.1 is not checked in full
    (r"(what is proved for each is in Table~\ref{T-tab:claims_full}): Thm.~\ref{M-n:suff}; Thm.~\ref{M-n:ident};",
     r"(what is proved for each is in Table~\ref{T-tab:claims_full}): Thm.~\ref{M-n:ident};", 'R3-001 S10 full'),
    (r"Checked except for steps on paper: Thm.~\ref{n:minimax}",
     r"Checked except for steps on paper: Thm.~\ref{M-n:suff} (" + SIG + r"); Thm.~\ref{n:minimax}", 'R3-001 S10'),
]

TECH_R = [
    (r"\texttt{condExp\_\allowbreak{}eq\_\allowbreak{}of\_\allowbreak{}kernel}) & --- & ---\\",
     r"\texttt{condExp\_\allowbreak{}eq\_\allowbreak{}of\_\allowbreak{}kernel}) & a public signal that depends on the "
     r"price path only & " + SIG + r"\\", 'R3-001 T5'),
]

S81 = (r"in~(i), that $F_-$ has at most two roots, that $\rho$ has a single local maximum, and that the root is the "
       r"largest one, continued from $\lambda = 0$ (Lean: a root in $(D_c, 1]$ below $\lambda_{\mathrm{crit}}$, none "
       r"above, and local branches near $D_c$)")
INV = (r"(i), the converse: that the stationary state law is nondegenerate, so that the equilibrium condition holds in "
       r"every state, and the computation of $E_t x_{t+1}$")

SUPP_R1 = [
    # R1-001 (round 9): Theorem S8.1
    (r"the maximizer, part~(i) and the branch;", r"the maximizer; in~(i), a root in $(D_c, 1]$ below "
     r"$\lambda_{\mathrm{crit}}$ and none above, and local branches near $D_c$;", 'R1-001 S10 Lean'),
    (r"(iii): $\Var(H_t)=\sigma_\xi^2\sum_nh_n^2$, $h$ the inventory response to a noise trade & ---\\",
     r"(iii): $\Var(H_t)=\sigma_\xi^2\sum_nh_n^2$, $h$ the inventory response to a noise trade & " + S81 + r"\\",
     'R1-001 S10 paper'),
    # R1-002 (round 9): Theorem 5.1
    (r"(iv), weights of both signs: distinct rates and a threshold for $\epsilon$ that depends on them & ---\\",
     r"(iv), weights of both signs: distinct rates and a threshold for $\epsilon$ that depends on them & " + INV + r"\\",
     'R1-002 S10'),
]

TECH_R1 = [
    (r"the interior maximizer $D_{\mathrm{crit}}$, part~(i) with stability, and a differentiable branch through every "
     r"point near the fold",
     r"the interior maximizer $D_{\mathrm{crit}}$; in~(i), a root in $(D_c, 1]$ below $\lambda_{\mathrm{crit}}$, with "
     r"stability, and none above; a differentiable branch through every point near the fold", 'R1-001 T5 Lean'),
    (r"(iii): $\Var(H_t)=\sigma_\xi^2\sum_nh_n^2$, with $h$ the response of inventory to a noise trade & ---\\",
     r"(iii): $\Var(H_t)=\sigma_\xi^2\sum_nh_n^2$, with $h$ the response of inventory to a noise trade & " + S81 + r"\\",
     'R1-001 T5 paper'),
    (r"the maximizer, part~(i), the branch and $\Var(H_t)<\infty$ (Table~\ref{tab:claims_full}) & ---\\",
     r"the maximizer, part~(i) as far as Table~\ref{tab:claims_full} states, the branch and $\Var(H_t)<\infty$ "
     r"(Table~\ref{tab:claims_full}) & " + S81 + r"\\", 'R1-001 T4'),
    (r"(iv), weights of both signs: distinct rates and a threshold that depends on them & ---\\",
     r"(iv), weights of both signs: distinct rates and a threshold that depends on them & " + INV + r"\\", 'R1-002 T5'),
    (r"\texttt{p1\_\allowbreak{}eqreduced\_\allowbreak{}minimax\_\allowbreak{}lower\_\allowbreak{}bound\_\allowbreak{}"
     r"uniform}) (\nolinkurl{Paper1EquilibriumAndMinimalityClosure.lean}) & none\\",
     r"\texttt{p1\_\allowbreak{}eqreduced\_\allowbreak{}minimax\_\allowbreak{}lower\_\allowbreak{}bound\_\allowbreak{}"
     r"uniform}) (\nolinkurl{Paper1EquilibriumAndMinimalityClosure.lean}) & the steps Table~\ref{tab:claims_full} "
     r"lists on paper for these results\\", 'R1-002 T4 group'),
]

EX_PAPER = r"(i): the two-population example, numerical (certified by ball arithmetic); "
SUPP_R7 = [
    # R7-001 (round 9): the example in Theorem 7.3(i) is numerical
    (r"Thm.~\ref{M-n:eqcut} & (i)--(iii) for finite populations;",
     r"Thm.~\ref{M-n:eqcut} & (i): the post-cut budget formula; (ii)--(iii) for finite populations;", 'R7-001 S10'),
    (r"(iii): the derivative bound, which Lean takes as a hypothesis,",
     EX_PAPER + r"(iii): the derivative bound, which Lean takes as a hypothesis,", 'R7-001 S10 paper'),
    (r"Parts~(i) and~(ii) are machine-checked.", r"Parts~(i) and~(ii) are machine-checked, except the example in~(i), "
     r"which is numerical.", 'R7-001 S7a'),
    # R7-004 (round 9)
    (r"(iv) end to end for finite populations, from the stationary Gaussian law of the record",
     r"(iv) for finite populations, from the stationary Gaussian law of the record", 'R7-004 S10'),
]
TECH_R7 = [
    # R4-001 (round 9): the shock bound must hold almost surely
    (r"\emph{Sub-cell coincidence.} If, for almost every shock path with $\|v\|_\infty \le \bar{v}$, the baseline "
     r"trajectory",
     r"\emph{Sub-cell coincidence.} If $\|v\|_\infty \le \bar{v}$ almost surely and, for almost every shock path, the "
     r"baseline trajectory", 'R4-001'),
    (r"Thm.~\ref{M-n:eqcut} & (i)--(iii) for finite populations (",
     r"Thm.~\ref{M-n:eqcut} & (i): the post-cut budget formula, and (ii)--(iii), for finite populations (", 'R7-001 T5'),
    (r"(iii): the derivative bound, which Lean takes as a hypothesis,",
     EX_PAPER + r"(iii): the derivative bound, which Lean takes as a hypothesis,", 'R7-001 T5 paper'),
    (r"(iv) end to end for finite populations, from the stationary Gaussian law of the record",
     r"(iv) for finite populations, from the stationary Gaussian law of the record", 'R7-004 T5'),
]

MAIN_R = [
    # R5-009 (round 9): recomputed with p1_theory/stakes_table.py: 1.4096 against 1.4260 at S = 0.99, 1.15% lower
    (r"variance only $0.2\%$ and $1.2\%$ lower", r"variance only $0.2\%$ and $1.1\%$ lower", 'R5-009'),
    # R4-009 (round 9)
    (r"and the bound $S_{M_A}(1) \ge s_0$ (both proved on paper) as hypotheses.",
     r"and the bound $S_{M_A}(1) \ge s_0$ as hypotheses (all but the smallness proved on paper; Lean's constant has "
     r"$(2K-2)!$ for $(2K-1)!$).", 'R4-009'),
    # R7-004 (round 9)
    (r"Part~(iv) is machine-checked end to end for finite populations,", r"Part~(iv) is machine-checked for finite "
     r"populations,", 'R7-004 main'),
    # R6-004 (round 9)
    (r"(or of the loss, with distinct class contributions)", r"(or of the loss, with $U \ne 0$ and distinct class "
     r"contributions)", 'R6-004'),
]


def main_text(t):
    return _apply(t, MAIN_R, 'main')


def supplement(t):
    return _apply(_apply(_apply(t, SUPP_R, 'supp'), SUPP_R1, 'supp'), SUPP_R7, 'supp')


def technical(t):
    return _apply(_apply(_apply(t, TECH_R, 'tech'), TECH_R1, 'tech'), TECH_R7, 'tech')


def apply(main, supp, tech):
    return main_text(main), supplement(supp), technical(tech)
