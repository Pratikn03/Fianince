"""Eleventh revision pass: the findings of the blind panel's tenth round (6 December 2026).

Seven AI review passes (not independent review) read the build of commit c28230a5; the reports are in the git-ignored
BLIND_PANEL_REVIEW_ROUND10.md. Applied by master_1204.apply after panel10_1206.apply and before signoff_1204.apply.
"""
STATS = {}


def _r(t, old, new, who, n=1):
    c = t.count(old)
    if c != n:
        raise SystemExit(f'panel11_1206 [{who}]: expected {n} of {old[:100]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t.replace(old, new)


def _apply(t, edits, doc):
    for e in edits:
        old, new, who = e[:3]
        t = _r(t, old, new, f'{doc} {who}', e[3] if len(e) > 3 else 1)
    return t


PHI0 = (r"(iii): the step from the law of the record to its autoregressive coefficients, by which prices identify "
        r"$D = 1 + \bar a - \phi_0$ (Lean proves the identity, \texttt{p1\_\allowbreak{}eqcut\_\allowbreak{}phi0}); "
        r"(iv): that the realized economies sit on the low-impact root, $\kappa = \kappa_-(D)$, under "
        r"$\sigma_F > \kappa^*\sigma_\xi$ (Lean shows that $\kappa = \kappa^* D$ solves the dealers' quadratic, which "
        r"holds at either root), and Schur stability of the common root (Lean checks a budget inequality, "
        r"\texttt{p1\_\allowbreak{}eq\_\allowbreak{}stability\_\allowbreak{}K})")  # round 11 (R3-001)

KATZ = (r"""Katz, R., Diab, N., Batenkov, D., 2023. On the accuracy of Prony's method for recovery of exponential sums with closely spaced exponents. Working paper, arXiv:2302.05883 (version 2, 2024).""", r"""Katz, R., Diab, N., Batenkov, D., 2024. On the accuracy of Prony's method for recovery of exponential sums with closely spaced exponents. \emph{Applied and Computational Harmonic Analysis} 73, 101687.""", 'R6-009 (Crossref)')

SUPP_R = [
    KATZ,
    # R3-002 (round 10): Theorem 5.4 is not checked in full
    (r"Thm.~\ref{M-n:ident}; Thm.~\ref{M-n:thm_eqreduced}, at a root common to the two economies of~(iv), whose Schur "
     r"stability is \texttt{p1\_\allowbreak{}eq\_\allowbreak{}stability\_\allowbreak{}K};",
     r"Thm.~\ref{M-n:ident};", 'R3-002 S10 full'),
    (r"Checked except for steps on paper: Thm.~\ref{M-n:suff} (",
     r"Checked except for steps on paper: Thm.~\ref{M-n:thm_eqreduced} (" + PHI0 + r"); Thm.~\ref{M-n:suff} (",
     'R3-002 S10'),
]

TECH_R = [
    # R2-003 (round 10): Theorem T9.1 weakened to observer rounding, where the proof is exact
    (r"(under either open-loop observer rounding or closed-loop exchange tick clearing) for two $K$-group economies "
     r"satisfying $\|h^A - h^B\|_1 \le C (\Delta\eta)^{2K-1}$ (or $\|k^A - k^B\|_1 \le C_k(\Delta\eta)^{2K-1}$ in "
     r"closed loop).",
     r"by an observer of the unrounded record, for two $K$-group economies satisfying "
     r"$\|h^A - h^B\|_1 \le C (\Delta\eta)^{2K-1}$. Closed-loop tick clearing, in which the rounding error feeds back "
     r"into the dynamics, is not covered.", 'R2-003 setting'),
    (r"the baseline trajectory $p_t^A$ stays strictly farther than $C_{\mathrm{cl}}(\bar{v} + \|\tilde{x}^A\|_\infty)"
     r"(\Delta\eta)^{2K-1}$ from every half-tick boundary $(m + \tfrac{1}{2})\Delta_{\mathrm{tick}}$, then",
     r"the baseline trajectory $p_t^A$ stays strictly farther than $C\bar{v}(\Delta\eta)^{2K-1}$ from every half-tick "
     r"boundary $(m + \tfrac{1}{2})\Delta_{\mathrm{tick}}$, then", 'R2-003 (i)'),
    (r" Here $C_{\mathrm{cl}}$ is $C$ under observer rounding and $C_k$ under tick clearing, and $\tilde x^A_t = "
     r"\mathcal{Q}(p^A_t) - p^A_t$ is the rounding error that tick clearing feeds back ($\tilde x^A = 0$ under observer "
     r"rounding).", r"", 'R2-003 constant'),
    (r"For~(i), $|p_t^A - p_t^B| \le C_{\mathrm{cl}}(\bar{v} + \|\tilde{x}^A\|_\infty)(\Delta\eta)^{2K-1}$ whenever both "
     r"trajectories remain inside the same tick cell through $t - 1$ (inductively, quantized state deviations vanish "
     r"while $\tilde{x}_s^B = \tilde{x}_s^A$); hence $\max_t |p_t^A - m_t \Delta_{\mathrm{tick}}| + C_{\mathrm{cl}}"
     r"(\bar{v} + \|\tilde{x}^A\|_\infty)(\Delta\eta)^{2K-1} < \Delta_{\mathrm{tick}}/2$",
     r"For~(i), the fundamental is common and the pricing errors are the responses to the shocks, so "
     r"$|p_t^A - p_t^B| = |\sum_j (h^A_j - h^B_j) v_{t-j}| \le \|h^A - h^B\|_1\|v\|_\infty \le C\bar{v}"
     r"(\Delta\eta)^{2K-1}$ for every $t$; hence $\max_t |p_t^A - m_t \Delta_{\mathrm{tick}}| + C\bar{v}"
     r"(\Delta\eta)^{2K-1} < \Delta_{\mathrm{tick}}/2$", 'R2-003 proof'),
    (r"\texttt{eqreduced\_\allowbreak{}iv\_\allowbreak{}explicit}) & --- & ---\\",
     r"\texttt{eqreduced\_\allowbreak{}iv\_\allowbreak{}explicit}) & --- & " + PHI0 + r"\\", 'R3-002 T5'),
    # R3-001 (round 10): Theorem T9.1, closed loop
    (r"(\nolinkurl{PublicationRevision16.lean}; \nolinkurl{Paper1MPVQuantization.lean}) & Gaussian score integration "
     r"over tick cells",
     r"(\nolinkurl{PublicationRevision16.lean}; \nolinkurl{Paper1MPVQuantization.lean}) & the pathwise bound over "
     r"dates (Lean checks the one-date rounding step, \texttt{sub\_\allowbreak{}tick\_\allowbreak{}closed\_\allowbreak{}loop\_\allowbreak{}coincidence}); closed-loop "
     r"tick clearing is not covered; Gaussian score integration over tick cells", 'R3-001 T4'),
    (r"closed-loop coincidence", r"one-date rounding coincidence", 'R3-001 T4 Lean'),
]


MAIN_R = [
    # R2-001 (round 10): the middle tier needs coefficients that grow at most polynomially (Theorem S10.1(i): cost
    # sigma^2 A_g(T) eps^-2; geometric growth, as for 1/(z - r) with z < 1, costs a power of 1/eps)
    (r"An incidence analytic near $[0, \bar r]$ whose coefficients are not square-summable,",
     r"An incidence whose Taylor coefficients grow at most polynomially but are not square-summable,", 'R2-001'),
    KATZ,
    # R6-002, R7 (round 10)
    (r"part~(ii) a parametric estimate of a tap sum,", r"part~(ii) a near-parametric estimate of a tap sum,", 'R6-002'),
    # R6-001 (round 10)
    (r"Both are sub-minute events outside the model's horizon", r"Both are events of minutes, shorter than the model's "
     r"period,", 'R6-001'),
]


def main_text(t):
    return _apply(t, MAIN_R, 'main')


def supplement(t):
    return _apply(t, SUPP_R, 'supp')


def technical(t):
    return _apply(t, TECH_R, 'tech')


def apply(main, supp, tech):
    return main_text(main), supplement(supp), technical(tech)
