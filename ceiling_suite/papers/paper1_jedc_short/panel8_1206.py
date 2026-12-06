"""Eighth revision pass: the findings of the blind panel's seventh round (6 December 2026).

Seven AI review passes (not independent review) read Paper1_SSRN.pdf, the Technical Appendix and the Lean files of
commit fb67bbda line by line; the reports are in the git-ignored BLIND_PANEL_REVIEW_ROUND7.md. Applied by
master_1204.apply after panel7_1206.apply and before signoff_1204.apply. Every replacement is counted. Text of the
Theorem 7.4 audit is edited in thm74_audit_1204.
"""
STATS = {}


def _r(t, old, new, who, n=1):
    c = t.count(old)
    if c != n:
        raise SystemExit(f'panel8_1206 [{who}]: expected {n} of {old[:100]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t.replace(old, new)


def _apply(t, edits, doc):
    for e in edits:
        old, new, who = e[:3]
        t = _r(t, old, new, f'{doc} {who}', e[3] if len(e) > 3 else 1)
    return t


# ------------------------------------------------------------------------------ R3: Lean registers --------------------
ALT_OLD = (r"in~(ii), total variation to $M_0$, the target at $\theta = 0$ and the weight band of the alternatives;")
ALT_NEW = (r"in~(i), the target at $\theta = 0$; in~(ii), total variation to $M_0$, the weight band of the alternatives, "
           r"and that they can be taken with positive weights and memories in $(0, \bar r]$;")
NOT0_OLD = r"and not all $0$,"
NOT0_NEW = r"and not all $0$ (implied by the model),"
ROOT_OLD = r"& (iii): a bound on the $(2K-1)$th derivative of $g(r)/(z-r)$, and $\Delta\eta$ small &"
ROOT_NEW = (r"& (iii): a bound on the $(2K-1)$th derivative of $g(r)/(z-r)$, $\Delta\eta$ small, and a post-cut root of "
            r"$M_B$ in $[D_\theta - \delta_1, 1]$ (Lean's constant has $(2K-2)!$ for $(2K-1)!$) &")
LAW62_OLD = r"& memories in $[0, \bar r]$ & ---\\"
LAW62_NEW = r"& memories in $[0, \bar r]$ & the step from the recursion to the stationary Gaussian law of the record\\"

SUPP_R3 = [
    (ALT_OLD, ALT_NEW, 'R3-001 R3-002'),
    (NOT0_OLD, NOT0_NEW, 'R3-003'),
    (ROOT_OLD, ROOT_NEW, 'R3-005'),
    (LAW62_OLD, LAW62_NEW, 'R3-007'),
]

TECH_R3 = [
    (ALT_OLD, ALT_NEW, 'R3-001 R3-002'),
    (NOT0_OLD, NOT0_NEW, 'R3-003'),
    (ROOT_OLD, ROOT_NEW, 'R3-005'),
    (LAW62_OLD, LAW62_NEW, 'R3-007'),
    # R3-001 in Table T4
    (r"in~(ii) total variation to $M_0$ and the weight band of the alternatives;",
     r"in~(ii) total variation to $M_0$, the weight band of the alternatives, and that they can be taken with positive "
     r"weights and memories in $(0, \bar r]$;", 'R3-001 T4'),
    (r"each side's centring and spacing known", r"each side's centering and spacing known", 'R7-024'),
    # R3-004
    (r"from the stationary Gaussian law of the record (\texttt{uniform\_\allowbreak{}finite\_\allowbreak{}population\_"
     r"\allowbreak{}error\_\allowbreak{}rate}),",
     r"from the stationary Gaussian law of the record (\texttt{uniform\_\allowbreak{}finite\_\allowbreak{}population\_"
     r"\allowbreak{}error\_\allowbreak{}rate}), a one-group population meeting every hypothesis of (iv) "
     r"(\texttt{thm73iv\_\allowbreak{}nonvacuous}),", 'R3-004'),
    # R3-006
    (r"(\texttt{prop\_\allowbreak{}7\_\allowbreak{}2\_\allowbreak{}iii\_\allowbreak{}horizon\_\allowbreak{}gauss\_"
     r"\allowbreak{}paper}) & --- & ---\\",
     r"(\texttt{prop\_\allowbreak{}7\_\allowbreak{}2\_\allowbreak{}iii\_\allowbreak{}horizon\_\allowbreak{}gauss\_"
     r"\allowbreak{}paper}) & (i): $a < S$ & ---\\", 'R3-006'),
    # R3-010
    (r"turnover-orthogonal stock separation (\texttt{class\_removal\_kernel\_did})",
     r"the stock separation of the kernel change (\texttt{class\_removal\_kernel\_did}; orthogonality to turnover is "
     r"argued on paper)", 'R3-010'),
    # R3-011
    (r"Lemma~A: a conformal-map certificate (\texttt{slitAnnulusCert\_\allowbreak{}exists}),",
     r"Lemma~A: a conformal-map certificate, which \texttt{slitAnnulusCert\_\allowbreak{}exists} proves to exist,",
     'R3-011'),
    # R3-014
    (r"\allowbreak{}loss\_\allowbreak{}dominance}) & --- & (ii) under the hypothesis on the loss; exchangeable-prior "
     r"integration\\",
     r"\allowbreak{}loss\_\allowbreak{}dominance}) & a cost permutation-invariant on $\mathbb{R}^K$ (printed: on "
     r"$[0,1]^K$) & (ii) under the hypothesis on the loss; in~(i), extended-valued losses and price-contingent rules; "
     r"exchangeable-prior integration\\", 'R3-014 R6-004'),
]

MAIN_R6 = [
    # R6-001: what the results support about certification
    (r"First, before any instrument is applied and without class records, prices certify compliance with a ceiling "
     r"only for instruments whose incidence across memories is known and smooth: the idealized uniform cut (every "
     r"feedback group's flow scaled by a known factor, rules fixed, dealers and non-feedback flow spared) and, in "
     r"partial equilibrium, a small charge on desks with common, known preferences; not a halt;",
     r"First, before any instrument is applied and without class records, prices certify compliance with a ceiling at "
     r"a cost free of the memory spacing for the idealized uniform cut (every feedback group's flow scaled by a known "
     r"factor, rules fixed, dealers and non-feedback flow spared) and, in partial equilibrium, a small charge on desks "
     r"with common, known preferences; not for a halt, nor for exit taxes and binding caps to accuracy of order "
     r"$\Delta\eta$ (Theorem~\ref{n:instruments});", 'R6-001'),
    # R5-001: only the foreign response changes sign (p1_dev_checks_results.json)
    (r"The information gap survives the specifications under which the responses change sign",
     r"The information gap survives the specification under which the foreign response changes sign", 'R5-001 main'),
    # R7-009 (round 7)
    (r"This is Proposition~\ref{S-thm:instruments}(i), (iii) and~(iv), proved in Section~\ref{S-app:instruments}.",
     r"This is Proposition~\ref{S-thm:instruments}(i), (iii) and~(iv), proved in Sections~\ref{S-app:proofs} "
     r"and~\ref{S-app:instruments}.", 'R7-009'),
    # R2 (round 7)
    (r"and four supporting theorems, and the two estimators it defines elaborate,",
     r"and four supporting theorems, and two Lean grid estimators elaborate,", 'R2 note'),
    (r"Under strict convexity the minimax policy is unique and uniform",
     r"Under strict convexity of the cost (or of the loss, with distinct class contributions) the minimax policy is "
     r"unique and uniform", 'R2 7.7'),
    # R6-008
    (r"for a class defined by its accounts prices carry no information at all (Theorem~\ref{S-n:minimax}),",
     r"for a class defined by its accounts prices carry no information at all (Theorem~\ref{n:suff}),", 'R6-008'),
    # R6-009
    (r"are the closest models of monitoring; there evasion changes trade size, while in Theorem~\ref{n:crowding} it "
     r"moves memory",
     r"are the closest models of monitoring; in the last two evasion changes trade size, while in "
     r"Theorem~\ref{n:crowding} it moves memory", 'R6-009'),
    # R6-011
    (r"a $50\%$ cut on the lower root raises the budget from $0.755$ to $0.913$.",
     r"a $50\%$ cut raises the budget on the continuation of the lower root from $0.755$ to $0.913$.", 'R6-011 concl'),
    (r"the same cut raises the budget from $0.755$ to $0.913$.",
     r"the same cut raises the budget on the continuation of that root from $0.755$ to $0.913$.", 'R6-011 7.4'),
]


SUPP_R6 = [
    # R6-002: the separation across securities needs common coefficients
    (r"Whenever $\kappa_{i,0} + d_{\kappa,i} K_{i,\mathrm{rem}} > 0$, $\Delta A_i$ separates securities with different "
     r"pre-ban feedback sums,",
     r"Across securities with common $\kappa_0$, $d_\kappa$ and $K_{\mathrm{rem}}$ and with "
     r"$\kappa_0 + d_\kappa K_{\mathrm{rem}} > 0$, $\Delta A_i$ separates securities with different pre-ban feedback "
     r"sums (without common coefficients, the normalized change $\Delta A_i/(\kappa_{i,0} + d_{\kappa,i} "
     r"K_{i,\mathrm{rem}}) = -K_{i,S}$ does),", 'R6-002 statement'),
    (r"For $K_{i,S1} < K_{i,S2}$, $\Delta A_{i,1} - \Delta A_{i,2} = (\kappa_{i,0} + d_{\kappa,i} K_{i,\mathrm{rem}})"
     r"(K_{i,S2} - K_{i,S1}) > 0$.",
     r"For two securities $i$ and $j$ with common $\kappa_0$, $d_\kappa$ and $K_{\mathrm{rem}}$ and $K_{i,S} < K_{j,S}$, "
     r"$\Delta A_i - \Delta A_j = (\kappa_0 + d_\kappa K_{\mathrm{rem}})(K_{j,S} - K_{i,S}) > 0$; without common "
     r"coefficients the same holds for the normalized change.", 'R6-002 proof'),
    # R5-001
    (r"Under first differencing the responses change sign for foreign investors and dealers, so",
     r"Under first differencing the foreign response changes sign (the dealers' stays negative), so", 'R5-001 supp'),
    # R1-001 (round 7): the projection only shrinks the error
    (r"also $|\hat D - D| = |\hat\phi_0 - \phi_0| \le E_\phi$.", r"also $|\hat D - D| \le |\hat\phi_0 - \phi_0| \le E_\phi$.",
     'R1-001'),
    # R1-002 (round 7)
    (r"For finite populations this is machine-checked, with the derivative bound $C_{2K-1}$ a hypothesis.",
     r"For finite populations this is machine-checked, with the derivative bound $C_{2K-1}$ a hypothesis and "
     r"$(2K-2)!$ in place of $(2K-1)!$ in $\varepsilon_S$ (a larger constant).", 'R1-002'),
    # R7-024 (round 7)
    (r"each side's centring and spacing known", r"each side's centering and spacing known", 'R7-024'),
    # R6-017
    (r"(to $4(K-K_{\mathrm{tag}})-2$), so tagging all but one class removes the spacing penalty for weights entirely.",
     r"(to $4(K-K_{\mathrm{tag}})-2$ while at least two groups stay untagged); with one untagged class its weight is "
     r"the remainder, and the spacing penalty for weights disappears.", 'R6-017'),
    # R6-005
    (r"): for every main-text result, what Lean~4 proves", r"): for the main-text results (Proposition~\ref{M-n:target} "
     r"within the rows of Theorems~\ref{M-n:separation} and~\ref{M-n:pilot}), what Lean~4 proves", 'R6-005'),
]


MAIN_R = []
SUPP_R = []
TECH_R = []


def main_text(t):
    return _apply(_apply(t, MAIN_R6, 'main'), MAIN_R, 'main')


def supplement(t):
    return _apply(_apply(_apply(t, SUPP_R3, 'supp'), SUPP_R6, 'supp'), SUPP_R, 'supp')


def technical(t):
    return _apply(_apply(t, TECH_R3, 'tech'), TECH_R, 'tech')


def apply(main, supp, tech):
    return main_text(main), supplement(supp), technical(tech)
