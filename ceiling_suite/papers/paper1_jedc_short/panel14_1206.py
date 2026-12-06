"""Fourteenth revision pass (6 December 2026): the authors' own working papers in the reference lists, and the
findings of the blind panel's twelfth round.

Round 12: six AI review passes (not independent review) read only Paper1_SSRN.pdf and Paper1_Technical_Appendix.pdf of
commit 2fe44e70; one of them could search the web for third-party works. The reports are in the git-ignored
BLIND_PANEL_REVIEW_ROUND12.md. Applied by master_1204.apply after panel13_1206.apply and before signoff_1204.apply.

Own papers (the first author's decision of 6 December 2026): the two earlier versions of this article are no longer
separate reference entries; the companion note and the paper with a different author list stay, relettered 2026b
and 2026a in alphabetical order of their author lists.
"""
STATS = {}


def _r(t, old, new, who, n=1):
    c = t.count(old)
    if c != n:
        raise SystemExit(f'panel14_1206 [{who}]: expected {n} of {old[:100]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t.replace(old, new)


def _apply(t, edits, doc):
    for e in edits:
        old, new, who = e[:3]
        t = _r(t, old, new, f'{doc} {who}', e[3] if len(e) > 3 else 1)
    return t


OWN_MAIN = [
    (r"\textbf{Related manuscripts.} Two earlier working papers of the same authors studied the same model, a short "
     r"version dated 5 November 2026 (Niroula et al., 2026a) and a longer one (Niroula et al., 2026d); this article "
     r"supersedes both for every result it states, and no result here depends on them. Niroula et al.\ (2026b), with a "
     r"different author list (P.~Niroula, S.~Alkhushayni, Y.~Chen, M.~Bhavsar and P.~Niroula), studies transient "
     r"amplification and pre-trade guards; no result here uses it. The note (Niroula et al., 2026c) that accompanies "
     r"the earlier version (2026d) collects results this article does not use; all four are available from the authors "
     r"on request. All four are unpublished working papers, and none is under consideration at a journal or conference.",
     r"\textbf{Related manuscripts.} Two earlier working-paper versions of this article, dated 5 and 21 November 2026, "
     r"studied the same model; this article supersedes both for every result it states, no result here depends on "
     r"them, and they are not listed as separate references. Niroula et al.\ (2026a), with a different author list "
     r"(P.~Niroula, S.~Alkhushayni, Y.~Chen, M.~Bhavsar and P.~Niroula), studies transient amplification and pre-trade "
     r"guards; no result here uses it. A companion note to those versions (Niroula et al., 2026b) collects results "
     r"this article does not use. These are unpublished working papers, available from the authors on request, and none is under "
     r"consideration at a journal or conference.", 'own papers: declarations'),
    (r"Niroula et al., 2026c", r"Niroula et al., 2026b", 'own papers: citations', 2),
    (r"\item Niroula, P., Niroula, P., Khatiwada, S., 2026a. What prices cannot tell a market supervisor: The cost of "
     r"identifying trader groups and the value of class disclosure. Working paper, 5 November 2026." "\n\n"
     r"\item Niroula, P., Alkhushayni, S., Chen, Y., Bhavsar, M., Niroula, P., 2026b. From human markets",
     r"\item Niroula, P., Alkhushayni, S., Chen, Y., Bhavsar, M., Niroula, P., 2026a. From human markets",
     'own papers: entry a'),
    (r"\item Niroula, P., Niroula, P., Khatiwada, S., 2026c. After a breach, and beyond linear rules: Companion results "
     r"to ``Observationally equivalent algorithms''. Working paper, 13 November 2026." "\n\n"
     r"\item Niroula, P., Niroula, P., Khatiwada, S., 2026d. Observationally equivalent algorithms: Full working paper "
     r"with all supplementary results. Working paper, 21 November 2026." "\n\n",
     r"\item Niroula, P., Niroula, P., Khatiwada, S., 2026b. After a breach, and beyond linear rules: Companion results "
     r"to ``Observationally equivalent algorithms''. Working paper, 13 November 2026." "\n\n", 'own papers: entry b'),
]

OWN_SUPP = [
    (r"\bibitem[Niroula et~al.(2026c)]{niroula2026c} Niroula, P., Niroula, P., Khatiwada, S., 2026c.",
     r"\bibitem[Niroula et~al.(2026b)]{niroula2026c} Niroula, P., Niroula, P., Khatiwada, S., 2026b.",
     'own papers: supplement entry'),
]

# ------------------------------------------------------------------------------ R1 (round 12): proofs, part 1 --------
MAIN_R1 = [
    (r"and every realization of $(\bar v, z)$,", r"and every realization of $(\bar v, z)$ and of the exogenous public "
     r"variables,", 'R1-008'),
    (r"are mutually independent." "\n" r"  \item \emph{Competitive dealers.}",
     r"are mutually independent and i.i.d.\ over time." "\n" r"  \item \emph{Competitive dealers.}", 'R1-009'),
    (r"anticipation leaves $r_i$ untouched and up-weights slower-memory groups by $(D - \bar{a})/(D - r_i)$.",
     r"anticipation leaves $r_i$ untouched and re-weights group $i$ by $(D - \bar{a})/(D - r_i)$, which rises with "
     r"$r_i$.", 'R1-010'),
    (r"and rescaled merged weights $\tilde{w}_i = w_i (D - \bar{a})/(D - r_i)$.",
     r"and rescaled merged weights $\tilde{w}_i = w_i (D - \bar{a})/(D - r_i)$ (with $v_t = \xi_t$, "
     r"$\varepsilon_t \equiv 0$).", 'R1-012'),
    (r"With the primitives of the realization in Section~\ref{S-sec:eqcut} ($\Delta\eta = 0.1$),",
     r"With the primitives of the realization studied in Section~\ref{S-sec:eqcut} ($\Delta\eta = 0.1$),", 'R1-017'),
    (r"and prices pin down the kernel.", r"and, with persistence and impact known, noiseless price responses pin down "
     r"the kernel.", 'R1-018'),
]

SUPP_R1 = [
    # R1-013: stability at every root below the threshold
    (r"keeping $\Var(H_t) < \infty$. At the non-degenerate fold",
     r"keeping $\Var(H_t) < \infty$; the same identity gives $S^* < 1$ at every root in the admissible interval, so each "
     r"equilibrium below the threshold is Schur stable. At the non-degenerate fold", 'R1-013'),
    # R1-001 (MAJOR): the paragraph of Section S8 was stale; every part has a declaration (Revisions 55b, 56b, 65)
    (r"Parts of both theorems are machine-checked.",
     r"All parts of both theorems are machine-checked, under the hypotheses that Table~\ref{T-tab:claims_full} lists. "
     r"The first steps formalized were:", 'R1-001 a'),
    (r"\item \emph{Theorem~\ref{thm:eqhalt}(iii):} the post-halt gap $W/4$." "\n" r"\end{itemize}" "\n"
     r"The remaining parts are proved on paper.",
     r"\item \emph{Theorem~\ref{thm:eqhalt}(iii):} the post-halt gap $W/4$." "\n" r"\end{itemize}", 'R1-001 b'),
    (r"for arbitrary causal insider, dealer and signal rules, and part (iv)",
     r"for arbitrary causal insider and dealer rules and any signal rule of the price path (signals that also depend "
     r"on the fundamental are on paper), and part (iv)", 'R1-002'),
    (r"So $N^*\asymp\sigma^2(\Delta\eta)^{-(4K-2)}$ in equilibrium.",
     r"So $N^*\asymp\sigma^2(\Delta\eta)^{-(4K-2)}$ in equilibrium, the upper bound for an observer who also knows "
     r"$D$.", 'R1-003'),
    (r"within $\sigma N^{-1/2}\sqrt{2\log(8K/\beta)}$ of its mean (probability at least $1-\beta/2$ by the Gaussian "
     r"tail and a union bound over $2K+2$ taps, with the doubled variance absorbed into the constant)",
     r"within $2\sigma N^{-1/2}\sqrt{\log(8K/\beta)}$ of its mean (probability at least $1-\beta/2$: each tap has "
     r"variance at most $2\sigma^2/N$, a Gaussian exceeds $u$ standard deviations in absolute value with probability "
     r"at most $e^{-u^2/2}$, and a union bound over $2K+2$ taps gives $(2K+2)\beta/(8K)\le\beta/2$)", 'R1-004'),
    (r"$-u^\top(\lambda^2CD)u$", r"$-u^\top(\lambda^2CL)u$", 'R1-005'),
    (r"\omega_m=\frac{(T-m)(T-m-1)}{2(T+1)^2}>0$ and", r"\omega_m=\frac{(T-m)(T-m-1)}{2(T+1)^2}>0$ for $m\le T-2$ (the "
     r"range of the sum) and", 'R1-006'),
    (r"\item Rents, with $T=10$, $\lambda=0.5$ and $\Delta k_m=\pm0.4\,\epsilon\,(0.7)^m$:",
     r"\item Rents, with $T=10$, $\lambda=0.5$, $\Sigma_0=1$ and $\Delta k_m=\pm0.4\,\epsilon\,(0.7)^m$ (here "
     r"$\epsilon$ is a scale, not the $\varepsilon$ of the theorem):", 'R1-007'),
    (r"(1) public signals $s_j = \mathcal{S}_j(p_0, \dots, p_j)$ coincide",
     r"(1) public signals $s_j = \mathcal{S}_j(p_0, \dots, p_j; F_0, \dots, F_j)$ coincide, the exogenous public "
     r"variables being common, ", 'R1-008'),
    (r"is positive when $D$ exceeds every memory rate.", r"is positive when $D$ exceeds $\bar a$ and every memory "
     r"rate.", 'R1-011'),
    (r"H=\kappa zD(z)/[(z-a)D(z)-\kappa N(z)]$ with $D=\prod(z-r_i)$",
     r"H=\kappa z\Pi(z)/[(z-a)\Pi(z)-\kappa N(z)]$ with $\Pi=\prod(z-r_i)$", 'R1-014'),
    (r"$\alpha$, $\gamma$, $\theta$ (Lemma~\ref{lem:micro})", r"$\alpha$, $\gamma$, $\theta$, $v_t$, $r_t$, $H$, $q$ "
     r"(Lemma~\ref{lem:micro})", 'R1-015'),
    (r"Online gradient descent with $L_2$ regularization $\gamma\in(0,1)$,",
     r"Online gradient descent with weight decay $\gamma\in(0,1)$,", 'R1-016'),
]

TECH_R1 = [
    (r"in the rational form $\kappa zD(z)/((z-a)D(z)-\kappa N(z))$", r"in the rational form "
     r"$\kappa z\Pi(z)/((z-a)\Pi(z)-\kappa N(z))$", 'R1-014'),
]

# ------------------------------------------------------------------------------ R6 (round 12): registers, presentation
SCHUR_OLD = (r", and Schur stability of the common root (Lean checks a budget inequality, "
             r"\texttt{p1\_\allowbreak{}eq\_\allowbreak{}stability\_\allowbreak{}K})")
SCHUR_NEW = (r"; Schur stability of the pair is the case of positive weights with rates below $D$ that the row of "
             r"Theorem~5.1 credits to Lean")
SUPP_R6 = [
    # R6-007
    (SCHUR_OLD, SCHUR_NEW.replace('Theorem~5.1', r'Theorem~\ref{M-n:thm_inventory}'), 'R6-007'),
    # R6-003
    (r"): for the main-text results (Proposition~\ref{M-n:target}",
     r"): for the main-text results, and for the supplement and appendix results named in its first block "
     r"(Proposition~\ref{M-n:target}", 'R6-003'),
    # R6-004, R6-005
    (r"Thm.~\ref{M-n:separation} & through its parts;",
     r"Thm.~\ref{M-n:separation} & through its parts (the passive estimate of~(i): the row of "
     r"Theorem~\ref{M-n:passiveupper}; (iv): the row of Theorem~\ref{thm:discvalue}; Proposition~\ref{M-n:target}(i) "
     r"takes $a < S$);", 'R6-004'),
    # R6-006
    (r"(ii): the matching price-only upper bound for the rates\\",
     r"(ii): the matching price-only upper bound for the rates; in Proposition~\ref{prop:tagged}, the limiting "
     r"law~(a), which rests on two quoted limit theorems\\", 'R6-006'),
    # R6-014
    (r"detection has no behavioral bite (Theorem~\ref{n:minimax}).",
     r"detection has no behavioral bite (Theorem~\ref{n:paradox}).", 'R6-014'),
    # R6-015
    (r"the Gaussian coverage in (ii) and the $\ell^2$ converse are machine-checked as well (Table~\ref{tab:claims}).",
     r"the Gaussian coverage in (i) and the $\ell^2$ converse are machine-checked as well "
     r"(Table~\ref{T-tab:claims_full}).", 'R6-015'),
    # R6-029
    (r"fixed per stock afterwards,", r"fixed per stock afterward,", 'R6-029'),
    # R6-025
    (r"its interval contains zero and $D^* = 0.0035$,",
     r"its interval contains zero and $D^* = 0.0035$, the registered smallest effect of interest,", 'R6-025'),
    # R6-011
    (r"Its complete rebuild and axiom scan are in the replication archive;",
     r"The project's complete rebuild and axiom scan are in the replication archive;", 'R6-011'),
    # R6-024
    (r"$K$, $T$, $S$, $B$ (Sections~\ref{T-app:restored_policy} and~\ref{T-app:enforcement}).",
     r"$K$, $T$, $S$, $B$ (Sections~\ref{T-app:restored_policy} and~\ref{T-app:enforcement}); $L$ (the loss from a "
     r"rejection, Theorem~\ref{n:paradox}); $\beta$ (a discount in Section~\ref{app:questions}, a belief parameter in "
     r"Section~\ref{app:instruments}).", 'R6-024'),
]

TECH_R6 = [
    (SCHUR_OLD, SCHUR_NEW.replace('Theorem~5.1', r'Theorem~\ref{M-n:thm_inventory}'), 'R6-007'),
    # R6-001: the two declarations that Table S10 names
    (r"\texttt{recordvalue\_\allowbreak{}iii}, \texttt{S9\_\allowbreak{}5\_\allowbreak{}ii\_\allowbreak{}iii\_"
     r"\allowbreak{}gaussian})",
     r"\texttt{recordvalue\_\allowbreak{}iii}, \texttt{recordvalue\_\allowbreak{}iii\_\allowbreak{}strict\_"
     r"\allowbreak{}general}, \texttt{recordvalue\_\allowbreak{}iii\_\allowbreak{}choice\_\allowbreak{}general}, "
     r"\texttt{S9\_\allowbreak{}5\_\allowbreak{}ii\_\allowbreak{}iii\_\allowbreak{}gaussian})", 'R6-001'),
    # R6-004
    (r"Thm.~\ref{M-n:separation} & through its parts;",
     r"Thm.~\ref{M-n:separation} & through its parts (the passive estimate of~(i): the row of "
     r"Theorem~\ref{M-n:passiveupper}; (iv): the row of Theorem~\ref{S-thm:discvalue});", 'R6-004'),
    # R6-009
    (r"closed-loop tick clearing is not covered; Gaussian score integration over tick cells",
     r"closed-loop tick clearing is not covered; the data-processing inequality of~(ii); Gaussian score integration "
     r"over tick cells", 'R6-009'),
    # R6-010
    (r"$\KL(P_{\mathcal{Q}}^A \| P_{\mathcal{Q}}^B) = 0$, and $N = \infty$.",
     r"$\KL(P_{\mathcal{Q}}^A \| P_{\mathcal{Q}}^B) = 0$, and no number of records distinguishes the economies.",
     'R6-010'),
]

MAIN_R6 = [
    # R6-027: one spelling of the journal
    (r"\emph{Journal of Banking \& Finance} 28(5), 1069--1087.", r"\emph{Journal of Banking and Finance} 28(5), "
     r"1069--1087.", 'R6-027'),
]

LANG = (r"\hypersetup{bookmarksnumbered=true}", r"\hypersetup{bookmarksnumbered=true, pdflang={en-US}}",
        'R6-028 language')


def _move_fragility_figure(t):
    """R6-018: Figure S3 illustrates Theorem S8.1; it floated into the statement of Theorem S9.1."""
    a = t.index(r'\begin{figure}[!htbp]\centering\includegraphics[width=.94\linewidth]{fig_supp_fragility_equilibrium.pdf}')
    b = t.index(r'\end{figure}', a) + len(r'\end{figure}')
    fig = t[a:b]
    t = t[:a] + t[b:]
    i = t.index(r'\label{thm:fragility}')
    j = t.index(r'\end{theorem}', i) + len(r'\end{theorem}')
    STATS['supp R6-018'] = 1
    return t[:j] + '\n\n' + fig + t[j:]

# ------------------------------------------------------------------------------ R2 and R5 (round 12) -----------------
MAIN_R25 = [
    # R2-001 (MAJOR): one logarithm needs bounded coefficients (Theorem S10.1(i): N <= 4 z^2 sigma^2 A_g(T) / eps^2)
    (r"An incidence whose Taylor coefficients grow at most polynomially but are not square-summable,",
     r"An incidence whose Taylor coefficients are bounded but not square-summable,", 'R2-001'),
    # R5-001 (MAJOR): the conditions of Theorem 7.7(ii)
    (r"when the test's information grows faster than quadratically in the distance between memories, surveillance "
     r"without them invites crowding that a longer record does not undo",
     r"at high stakes and against a fixed test whose information grows faster than quadratically in the distance "
     r"between memories, surveillance without them invites crowding that a longer record does not undo", 'R5-001'),
    # R5-002
    (r"likewise fails to be kernel-determined.", r"is likewise not determined by the budget or by the kernel's first "
     r"$2K-1$ moments.", 'R5-002'),
    # R5-004
    (r"the one reached continuously from the no-feedback equilibrium as",
     r"the one reached continuously from the low-impact no-feedback equilibrium as", 'R5-004'),
    # R5-005
    (r"so the default needs the market to sit on the principal equilibrium.",
     r"so the default needs the principal equilibrium and the low-impact dealer root (the cut is not signed on "
     r"high-impact equilibria).", 'R5-005'),
    # R5-006
    (r"\textbf{Which ceiling.} In equilibrium the binding limit is the fold",
     r"\textbf{Which ceiling.} On the principal branch the binding limit is the fold", 'R5-006'),
    # R5-008
    (r"& pre-cut reduced form, or the price record (primitives known) &",
     r"& pre-cut autoregressive form, or the price record (primitives known) &", 'R5-008'),
    # R5-013, R2-013
    (r"the levy also needs the pre-policy budget (Proposition~\ref{S-thm:instruments}(i)).",
     r"the levy also needs the pre-policy budget (shown for white-noise reference prices, "
     r"Section~\ref{S-app:instruments}).", 'R5-013'),
    # R5-014
    (r"accounts at cost $c_{\mathrm{R}} z^2/2$", r"accounts at resource cost $c_{\mathrm{R}} z^2/2$", 'R5-014'),
    # R5-015
    (r"unlike the inspector-leadership game (Maschler, 1966), where commitment sustains deterrence;",
     r"unlike Maschler's (1966) inspector, who values compliance (when deterrence is valued, commitment again "
     r"sustains monitoring, Proposition~\ref{T-prop:deterrence});", 'R5-015'),
    # R5-017 (Crossref: Journal of Finance 64(1), 37-73)
    (r"are the nearest institutional form,",
     r"and the Regulation SHO pilot, which suspended short-sale price tests for a set of stocks (Diether et al., "
     r"2009), are institutional forms,", 'R5-017'),
    # R5-018 (Crossref: Springer volume, pp. 99-113; Review of Financial Studies 35(7), 3272-3302)
    (r"from public prices and volume (Balcau et al., 2024).",
     r"from public prices and volume (Gupta et al., 2007; Balcau et al., 2024), and Lou and Polk (2022) infer the "
     r"amount of arbitrage capital from return correlations.", 'R5-018'),
    # R5-019 (Crossref: Review of Financial Studies 5(1), 35-63)
    (r"how much dynamic hedging is present unless it is observed;",
     r"how much dynamic hedging is present unless it is observed (see also Jacklin et al., 1992);", 'R5-019'),
    # R5-020
    (r"ask what supervisors see of homogeneous algorithms,",
     r"argue that AI can make behavior more homogeneous and procyclical,", 'R5-020'),
    # R2-003
    (r"slows crowding: $\delta^* \lesssim N^{-1/(n-1)}$", r"weakens the bound to $\delta^* \lesssim N^{-1/(n-1)}$",
     'R2-003'),
    # R2-005
    (r"therefore requires known $(a,\kappa)$ and a memory bound", r"therefore requires known $a$ (and $\kappa$ for "
     r"reset records) and a memory bound", 'R2-005'),
    # R2-006
    (r"its memory rates are not all equal to $\bar r$,", r"its memory rates are not all equal to $\bar r$ (used in "
     r"the formal version),", 'R2-006'),
    # R2-008
    (r"for its own number of groups.", r"for its own number of groups (one group: read off its first two taps).",
     'R2-008'),
    # R1-012, R2-007, R5-002 (earlier rounds): the probability the proof gives
    (r"with probability at least $1 - 3\beta$,", r"with probability at least $1 - 2\beta$,", 'R2-007 a'),
    (r"and a level $\beta \in (0, 1/3)$.", r"and a level $\beta \in (0, 1/2)$.", 'R2-007 b'),
    (r"in place of $\beta \in (0, 1/3)$,", r"in place of $\beta \in (0, 1/2)$,", 'R2-007 c'),
]

MAIN_REFS_R12 = [
    r"\item Diether, K.B., Lee, K.-H., Werner, I.M., 2009. It's SHO time! Short-sale price tests and market quality. "
    r"\emph{Journal of Finance} 64(1), 37--73.",
    r"\item Gupta, N., Hauser, R., Johnson, N.F., 2007. Inferring the composition of a trader population in a "
    r"financial market. In: \emph{Econophysics of Markets and Business Networks}. Springer, Milan, pp.~99--113.",
    r"\item Jacklin, C.J., Kleidon, A.W., Pfleiderer, P., 1992. Underestimation of portfolio insurance and the crash "
    r"of October 1987. \emph{Review of Financial Studies} 5(1), 35--63.",
    r"\item Lou, D., Polk, C., 2022. Comomentum: Inferring arbitrage activity from return correlations. \emph{Review "
    r"of Financial Studies} 35(7), 3272--3302.",
]

SUPP_R25 = [
    (r"The proof gives probability $1 - 2\beta$, which implies the stated $1 - 3\beta$. \emph{Step 1.}",
     r"\emph{Step 1.}", 'R2-007 proof'),
    # R2-009: the source has no factor 2 (r-bar = r_c + Delta-eta_0 max|s_i|); nothing to change
    # R2-012
    (r"Both economies have $S\simeq0.5006<1$.", r"The economies have $S\simeq0.5007$ and $0.5006$, both below $1$.",
     'R2-012'),
    # R5-021: the rule of the supplement's list, as it is
    (r"Works cited in this supplement and not listed above are in the main text's "
     r"reference list.", r"Some works cited in this supplement are listed only in the main text's reference list.",
     'R5-021'),
    # Table 2's note: the realization and the depth rule move here (page budget of the main text; R6-030)
    (r"when the plug-in is undefined or no root is found; $200$ records per length.",
     r"when the plug-in is undefined or no root is found; $200$ records per length. For returns the plug-in is "
     r"also undefined when the Yule--Walker matrix of $(\hat c_u)$ is not positive definite (the solver's Cholesky "
     r"factorization fails), a case counted among the fallbacks. The realization is "
     r"$\bar a = 0.4$, $A = 0.18824$, $\sigma_F^2 = 1$, $\sigma_\xi^2 = 0.25$, two groups at "
     r"$r_c = 0.6 \pm 0.05/\sqrt3$ with primitive weights $0.0572$ and $0.0428$ (pre-cut principal root "
     r"$D = 0.8562$) and cut $\theta = 0.5$; the returns estimator's depth is "
     r"$L' = \lceil \log T/(2\log(1/\rho)) \rceil + 5$ with $\rho = 0.79072$, the true closed-loop radius (an oracle "
     r"choice).", 'Table 2 note moved'),
]

TECH_R25 = [
    # R5-003
    (r"A uniform cut is implementable from prices (Main Proposition~\ref{M-n:target}); we take it to be the only "
     r"restriction available without class identity.",
     r"A uniform cut is evaluated from prices (Main Proposition~\ref{M-n:target}) and needs no class identity among "
     r"feedback traders; applying it presupposes separating feedback flow from other flow (Main "
     r"Section~\ref{M-sec:instruments}). We take it to be the only restriction available without class identity.",
     'R5-003'),
    # R5-011
    (r"These sources are cited here in full and are not repeated in the reference list.",
     r"Sources that are in no reference list are cited here in full.", 'R5-011'),
]


# ---------------------------------------------------------------------------------------------------------------------
# Reviewer 4 (empirics), round 12: 22 minors. Numbers come from saved outputs; three new no-holdout computations are
# reported as post hoc: first_run_cause_1206.py (R4-005), p1t_detectable_feedback_more_panels_1206.py (R4-014) and
# p1_rule_residual_autocorr_1206.py (R4-020, development data only). R4-003, R4-004 and R4-005 are in
# returns_table_1204.py. The holdout output was not opened: the resample counts of the sensitivity rows (R4-012) and
# the sample of the post hoc split (R4-010) are disclosed as not stated, not reconstructed.
# ---------------------------------------------------------------------------------------------------------------------
MAIN_R4 = [
    (r"and let $\hat\phi$ solve the Yule--Walker equations of order $L$ for $(\hat c_u)$.",
     r"and let $\hat\phi$ solve the Yule--Walker equations of order $L$ for $(\hat c_u)$; if their matrix is not "
     r"positive definite, the fallback applies.", 'R4-001'),
    (r"with the tighter cap of twice the largest tagged contribution in Table~\ref{tab:taiwan} the range is "
     r"$[0, 0.0027]$.",
     r"with the tighter cap of twice the largest tagged contribution in Table~\ref{tab:taiwan} ($0.00137$ unrounded) "
     r"the range is $[0, 0.0027]$.", 'R4-006'),  # not "before": the blind PDF's hash scan read "00137bef"
    (r"puts it between $1.8 \times 10^{5}$ and $3.3 \times 10^{7}$",
     r"puts it between $1.79 \times 10^{5}$ and $3.34 \times 10^{7}$", 'R4-007'),
    (r"and at the power computed next it can neither confirm nor exclude feedback of the estimated size.",
     r"and at the power computed next it can neither confirm nor exclude feedback of the estimated size; its mean "
     r"is negative while $67.6\%$ of stocks have a positive value (median $0.0118$).", 'R4-008a'),
    (r"In the same simulation ($4$ panels per value) feedback $2.9$ times",
     r"In the same simulation ($4$ panels per value; $3.0$ with $200$ panels) feedback $2.9$ times", 'R4-014'),
    (r"so it has less than $80\%$ power against feedback up to $10$ times the estimate, though",
     r"so it has less than $80\%$ power against feedback up to $10$ times the estimate and does not separate "
     r"reverse causality from feedback on the level of $x$, though", 'R4-008b'),
    (r"(the dealers' proprietary-account series, $\hat w = +0.00295$)",
     r"(the dealers' proprietary-account series, $\hat w = +0.00295$, $95\%$ interval $[-0.00031, 0.00677]$, which "
     r"contains zero)", 'R4-018'),
    (r"lies outside the positive class.",
     r"lies outside the positive class. Fourth, the residuals of the rule equations are serially correlated (post "
     r"hoc test, Section~\ref{S-app:barrier}), so least squares is inconsistent for $r_i$ and $w_i$: with AR(2) "
     r"errors the foreign rule is $(0.70, 0.094)$ at the better of two local fits, and the foreign contribution "
     r"$0.0012$ at the impact of Table~\ref{tab:taiwan}.", 'R4-020 main'),
]

SUPP_R4 = [
    # R4-001: the proof's fallback event is the one the code uses
    (r"If the sample matrix is singular, use a fixed fallback.",
     r"If the sample matrix is not positive definite, use the fixed fallback; on the sampling event it is positive "
     r"definite for large $T$, because $\|\hat\Gamma_L-\Gamma_L\|\le LE_c$ is then below the smallest eigenvalue of "
     r"$\Gamma_L$.", 'R4-001 proof'),
    # R4-002
    (r"the Whittle information about $\sum_{j < L}\phi_jz^{-(j+1)}$ from returns is $2{,}900$ to $20{,}400$ times "
     r"smaller than from pricing errors",
     r"the Whittle information about $\sum_{j < L}\phi_jz^{-(j+1)}$ from returns, with $\sigma_e^2$ and $\sigma_F^2$ "
     r"held at their true values (the information matrix is that of $\phi_0, \dots, \phi_{L-1}$ alone), is "
     r"$2{,}900$ to $20{,}400$ times smaller than from pricing errors", 'R4-002'),
    # R4-009
    (r"for $20$ effectively independent stocks (about $0.0009$)",
     r"for $20$ effectively independent stocks ($0.00088$ in its design with $1{,}000$ fit and $1{,}000$ evaluation "
     r"days, where the studentized mean of $20$ draws is compared with $1.645$)", 'R4-009'),
    # R4-010
    (r"we did not reopen the holdout files to reconcile the two.",
     r"we did not reopen the holdout files to reconcile the two. The day-weighted mean of the two parts is "
     r"$0.0397$, which is neither the registered $0.0426$ nor the masked $0.0410$; the difference is unexplained, "
     r"and the split is a description only.", 'R4-010'),
    # R4-011
    (r"Each period is opened once, and an unlock counter records each opening.",
     r"Each period is opened once for its registered run, and an unlock counter records each opening; the post "
     r"hoc analyses of 27~November (below) used the holdout period again after it had been opened.", 'R4-011'),
    # R4-012
    (r"Every registered outcome of the Taiwan holdout (2019--2023), from the single run's output.",
     r"Every registered outcome of the Taiwan holdout (2019--2023). Rows are from the registered run's output, "
     r"except the block-length and aggregated-period rows.", 'R4-012a'),
    (r"are separate sensitivity runs whose resample counts and stock universes ($285$ stocks) differ.",
     r"are separate sensitivity runs whose resample counts and stock universes ($285$ stocks) differ; their "
     r"resample counts are not printed here, so the bound that a zero $p$ carries is stated in the notes for the "
     r"primary row and the diagnostics only.", 'R4-012b'),
    # R4-013: the registered heading, quoted
    (r"(S1: the same test for investment trusts and dealers' own account, with Holm adjustment; S2: tagged "
     r"instrumental-variable estimates per class, descriptive; S3: formula against bootstrap standard errors)",
     r"(S1: the same test for investment trusts and dealers' own account; S2: tagged instrumental-variable "
     r"estimates per class, descriptive; S3: formula against bootstrap standard errors; the registered heading "
     r"reads ``Holm adjustment across the three'', and the notes of Table~\ref{tab:p1t_all} say how it was "
     r"applied)", 'R4-013'),
    # R4-014: the 200-panel run
    (r"The expected statistic turns down above $\lambda = 7$ ($0.108$ at $7$, $0.093$ at $10$);",
     r"A second run with $200$ panels for each $\lambda$ (6~December 2026, seed $20261206$, post hoc; it reads "
     r"no market data and no holdout file) gives, at $\lambda = 1$, an expected statistic of $0.00380$ "
     r"$[0.00375, 0.00384]$ and an expected check of $-0.00112$ $[-0.00115, -0.00110]$ ($95\%$ Monte Carlo "
     r"intervals), so the observed statistic is $11.2$ $[11.1, 11.4]$ times the expected one; the observed "
     r"statistic is matched at $\lambda = 2.96$ $[2.96, 2.97]$ and the check's observed upper bound at "
     r"$\lambda = 8.39$ $[8.33, 8.46]$, against $2.9$ and $8.4$ from $4$ panels. "
     r"The expected statistic turns down above $\lambda = 7$ ($0.108$ at $7$, $0.093$ at $10$; $0.106$ and "
     r"$0.094$ with $200$ panels, Monte Carlo standard errors below $0.0002$, so the turn-down is not simulation "
     r"noise; we have not derived its cause);", 'R4-014'),
    # R4-015
    (r"the less persistent prediction holds in 6 of 8 (pass) and 3 of 12 (fail).",
     r"the less persistent prediction holds in 6 of 8 (pass) and 3 of 12 (fail); the two tests registered after "
     r"earlier results both fail (flows pin persistence in 3 of 8 markets; a second memory root in 2 of 8).",
     'R4-015'),
    # R4-016
    (r"gives $-6.27$ and $-6.27$ for two groups, both steeper than $-6$, and $-9.96$ and $-9.65$ for three.",
     r"gives $-6.27$ and $-6.27$ for two groups, both steeper than $-6$ and with intervals that exclude it "
     r"($[-6.60, -6.01]$ and $[-6.76, -6.16]$), and $-9.96$ and $-9.65$ for three. Across the four runs every "
     r"interval that misses the exponent is for two groups and on the steep side.", 'R4-016'),
    # R4-017
    (r"(64, 362 and 1{,}448 experiments, against 64, 362 and 1{,}024 with Gaussian noise).",
     r"(64, 362 and 1{,}448 experiments, against 64, 362 and 1{,}024 with Gaussian noise). Fitted to those three "
     r"points alone, the slope is $-6.99$ with real noise and $-6.21$ with Gaussian noise, both inside the "
     r"criterion; the registered $-6.01$ is reached with the four finer points, which use Gaussian draws.",
     'R4-017'),
    # R4-019
    (r"is $225$ ($p = 2 \times 10^{-49}$ against $\chi^2_2$; centered bootstrap $p = 0.001$); with mean block 60 "
     r"it is $211$ ($p = 1 \times 10^{-46}$).",
     r"is $224.5$ (centered bootstrap $p = 0.001$, the operative value; the asymptotic $\chi^2_2$ tail is far "
     r"smaller than a covariance from $999$ resamples can support and is not reported); with mean block 60 it is "
     r"$211.1$.", 'R4-019'),
    # R4-020
    (r"We report no test of residual autocorrelation in the rule equations; Table~\ref{tab:distlag} finds serially "
     r"correlated non-feedback flow, under which the coefficient on lagged flow mixes feedback memory with the "
     r"persistence of non-feedback flow (the maintained restriction of Main Section~\ref{M-sec:taiwan}).",
     r"Table~\ref{tab:distlag} finds serially correlated non-feedback flow. A post hoc check, not registered "
     r"(6~December 2026, development data only), tests it in the rule equations: a Breusch--Godfrey regression of "
     r"each rule's residual on the two regressors and two lags of the residual rejects no autocorrelation for all "
     r"three classes (centered date-block bootstrap $p = 0.001$, the floor with $999$ resamples; residual "
     r"autocorrelations at lags one and two of $-0.06$ and $0.11$ for foreign flow, $-0.04$ and $0.06$ for trusts, "
     r"$-0.10$ and $0.24$ for dealers). With a lagged dependent variable, least squares is then inconsistent for "
     r"both coefficients of a rule, $r_i$ and $w_i$, and the intervals of Main Table~\ref{M-tab:taiwan} cover the "
     r"limits of the least-squares coefficients, not the rule. The same rule with AR(2) errors, fitted by nonlinear "
     r"least squares with stock fixed effects, has two local minima for each class, one for each assignment of the "
     r"roots to the rule's memory and to the errors. For foreign flow they are $(\hat r, \hat w) = (0.70, 0.094)$, "
     r"with intervals $[0.68, 0.72]$ and $[0.079, 0.109]$ and error coefficients $(-0.43, -0.17)$, and "
     r"$(-0.17, 0.144)$ with error coefficients $(0.45, 0.11)$; the first has the lower sum of squares, by $1.3\%$. "
     r"For trusts they are $(0.63, 0.031)$ and $(-0.12, 0.145)$, whose sums of squares differ by $0.04\%$; for "
     r"dealers $(-0.25, -0.160)$ and $(0.74, -0.017)$, by $0.13\%$. At the first foreign minimum the long-run "
     r"response $\hat w/(1 - \hat r)$ is $0.316$, against $0.365$ by least squares, so at the impact of Main "
     r"Table~\ref{M-tab:taiwan} (not re-estimated) the foreign contribution is $0.0012$ in place of $0.0014$. This "
     r"record therefore does not separate the rule's memory from the persistence of non-feedback flow, and the "
     r"values of $r_i$ and $w_i$ in Main Table~\ref{M-tab:taiwan} hold under white rule errors (the maintained "
     r"restriction of Main Section~\ref{M-sec:taiwan}).", 'R4-020'),
    # R4-021
    (r"to within $5\%$ at every nonzero endpoint.",
     r"to within $1\%$ at every nonzero panel endpoint and within $6\%$ at the one-stock endpoints (the lower end "
     r"of the one-stock uniform range differs most).", 'R4-021'),
    # R4-022: each specification's two ranges start on the line of its label
    ("\\vspace{6pt}\n\\resizebox{\\textwidth}{!}{\\begin{tabular}{@{}lccccccc@{}}\\toprule\n"
     "& \\multicolumn{4}{c}{Information} & \\multicolumn{3}{c}{Ranges: foreign (top), uniform (bottom)}",
     "\\vspace{6pt}\n\\renewcommand{\\shortstack}[1]{\\begin{tabular}[t]{@{}c@{}}#1\\end{tabular}}"
     "\\renewcommand{\\arraystretch}{1.15}%\n"
     "\\resizebox{\\textwidth}{!}{\\begin{tabular}{@{}lccccccc@{}}\\toprule\n"
     "& \\multicolumn{4}{c}{Information} & \\multicolumn{3}{c}{Ranges: foreign (top), uniform (bottom)}",
     'R4-022'),
]

TECH_R4 = [
    (r"The registered test used 21 other days ($30{,}219$ changes); three of them lie inside this archive.",
     r"The registered test used 21 days ($30{,}219$ changes), three of which lie inside this archive.",
     'R4-016b / R3-027'),
]

# ---------------------------------------------------------------------------------------------------------------------
# Reviewer 3 (Technical Appendix), round 12: 1 MAJOR (R3-001, the register cell of Proposition T7.1) and 34 minors.
# R3-002: the finite-sample band mixed the two directions of the divergence (finite_sample_check_1206.py recomputes
# it). R3-016, R3-017 are in lucas_1204.py and R3-018 in hetimpact_1204.py (module-generated sections).
# ---------------------------------------------------------------------------------------------------------------------
_T71_OLD_HEAD = r"\begin{proposition}[A fixed batch]\label{prop:batch_fixed}"
_T71_OLD_TAIL = (r"The deterministic call-auction, permutation-invariance, order-splitting, kernel-convolution and "
                 r"clearing-price monotonicity claims of Proposition~\ref{prop:batch_fixed} are formalized in Lean~4.")
_T71_NEW = r"""\begin{proposition}[A fixed batch]\label{prop:batch_fixed}
Consider one uniform-price call auction \citep{budish2015} for the batch interval $[T_{k-1}, T_k)$. On one side of the market let the submitted gross quantities be $u_1, \dots, u_n \ge 0$ with total $U = \sum_j u_j$, and let $C \ge 0$ be the volume that this side can trade at the clearing price (its cap, set by the other side and the exogenous schedules). Fills are pro rata: an order of size $u$ receives
\[
  \mathrm{fill}(u; U, C) = u\,\frac{\min(U, C)}{U} \quad \text{if } U > 0, \qquad \mathrm{fill}(u; U, C) = 0 \quad \text{if } U = 0,
\]
so the fill ratio $\min(U, C)/U$ is the same for every order on the side. The side is \emph{uncongested} when $U \le C$. Then, within one batch:
\begin{enumerate}
  \item[(i)] \emph{Arrival-order invariance and split linearity.} With gross buy total $U^+$, gross sell total $U^-$ and exogenous quantities $\bar D$ and $\bar S$ at the clearing price, the matched volume $\min(U^+ + \bar D, U^- + \bar S)$ and every fill are unchanged by any permutation of the order in which the submissions arrive. Fills are nonnegative and, at given $U$ and $C$, additive in order size: $\mathrm{fill}(u + u'; U, C) = \mathrm{fill}(u; U, C) + \mathrm{fill}(u'; U, C)$, so splitting an order changes no trader's total fill. On an uncongested side with $U > 0$ every order is filled in full.
  \item[(ii)] \emph{Kernel preservation on the uncongested branch.} Suppose that in each of the first $N$ batches both sides are uncongested, so that executed net flow equals submitted net flow, and that submitted aggregate net flow in batch $t$ is the kernel convolution $\sum_{m < t} k_m x_{t-1-m}$ of the history of pricing errors from zero initial states, as in Main Theorem~\ref{M-n:suff}. If two populations satisfy $\sum_i w_i r_i^m = \sum_i w'_i (r'_i)^m$ for all $m < N$, they generate the same aggregate net flow in each of those batches along every path of pricing errors, and hence, batch by batch, the same pricing errors.
\end{enumerate}
\end{proposition}
\begin{proof}
(i) The totals $U^\pm$ are sums, which a permutation of the submissions does not change, and the matched volume and the fill are functions of the totals, the cap and the order's own size; the fill is linear in that size, and equals it when $0 < U \le C$. (ii) On the uncongested branch executed flow is submitted flow. Matched moments give equal kernels $k_m$ for $m < N$, hence equal convolutions of any common history; induction on the batch with the pricing-error recursion of Main Theorem~\ref{M-n:suff} gives equal paths.
\end{proof}
Lean~4 checks each step: the permutation invariance of the matched volume and of the fill, the additivity of the fill, the full fill on an uncongested side and the equality of the convolutions (the fill is the function \texttt{batchSideFill}; Table~\ref{tab:newlean}). Two accompanying facts, not parts of the proposition, are also machine-checked: the example before it, in which executed volume in a continuous book depends on the order of arrival, and a monotonicity property of the clearing price."""


def _fixed_batch(t):
    i = t.index(_T71_OLD_HEAD)
    j = t.index(_T71_OLD_TAIL, i) + len(_T71_OLD_TAIL)
    assert r'\begin{conjecture}' not in t[i:j] and 'batchSideFill' in t[i:j], 'R3-003: Proposition T7.1 moved'
    return t[:i] + _T71_NEW + t[j:]


TECH_R3 = [
    # R3-001 (MAJOR): the "on paper only" cell of Proposition T7.1
    (r"& Poisson/uniform jitter arrival clocks and continuous-time limit order book dynamics\\",
     r"& none for the fixed batch; stochastic batch clocks and continuous-time book dynamics are not proved "
     r"(Conjecture~\ref{thm:batch_restoration}, open), and the sniping bounds are informal\\", 'R3-001'),
    # R3-002
    (r"Numerically, the exact divergence of $n$ consecutive stationary observations lies between $98.0\%$ and "
     r"$99.8\%$ of $n$ times the per-observation rate for $K=2$, $\Delta\eta\in\{0.1,0.2\}$, "
     r"$\epsilon\in\{10^{-1},10^{-2},10^{-3}\}$ and $n\in\{250,1000,4000\}$.",
     r"Numerically, the exact divergence of $n$ consecutive stationary observations lies between $99.4\%$ and "
     r"$99.98\%$ of $n$ times the per-observation rate in the same direction, in either direction, for $K=2$, "
     r"$\Delta\eta\in\{0.1,0.2\}$, $\epsilon\in\{10^{-1},10^{-2},10^{-3}\}$ and $n\in\{250,1000,4000\}$, with "
     r"$r_c = 0.5$, total weight $0.3$ and $\kappa = 0.5$. An earlier "
     r"print of this check ($98.0\%$ to $99.8\%$) divided the divergence in one direction by the rate in the other.",
     'R3-002'),
    # R3-006: the conjecture's objects are named
    (r"and let order books evolve in continuous time within each batch. Then the record",
     r"and let orders be submitted, revised and cancelled in continuous time within each batch, the orders "
     r"standing at its close being cleared by the auction of Proposition~\ref{prop:batch_fixed} and the pricing "
     r"error moving with the batch's executed net flow as in Main model~\eqref{M-eq:baseline}. Then the record",
     'R3-006'),
    # R3-007, R3-009
    # R3-009: closed by R6-010 above (N = infinity replaced by words)
    (r"and data processing preserves $\KL(P_{\mathcal{Q}}^A \| P_{\mathcal{Q}}^B) \le C T (\Delta\eta)^{4K-2}$.",
     r"and rounding cannot raise the divergence: if the unrounded record of $T$ periods satisfies "
     r"$\KL(P^A \| P^B) \le C' T (\Delta\eta)^{4K-2}$ for a constant $C'$ (the bound of "
     r"Theorem~\ref{S-prop:passive} under its hypotheses), then "
     r"$\KL(P_{\mathcal{Q}}^A \| P_{\mathcal{Q}}^B) \le C' T (\Delta\eta)^{4K-2}$.", 'R3-007'),
    # R3-008
    (r" This preserves the $(\Delta\eta)^{4K-2}$ order on independent reset impulses.", r"", 'R3-008'),
    # R3-010
    (r"& the risk bound and the unbounded sample complexity of~(i);",
     r"& the conclusion of~(i) that no test tells the economies apart;", 'R3-010'),
    # R3-011: a lone subsection
    ("\\subsection{Minimum price variation and stochastic dithering details}\\label{sec:mpv_supp}\n\n",
     "\\label{sec:mpv_supp}", 'R3-011'),
    # R3-012
    (r" The $K=3$ rows below are numerical examples for the Gauss and Gauss--Radau pair.", r"", 'R3-012'),
    # R3-013
    (r"the exact gain from tailoring policy intensities across verified groups.",
     r"the exact gain from tailoring policy intensities across verified groups. Here $S'_\pi$ is the post-policy "
     r"budget under the labeling $\pi$ (Theorem~\ref{S-n:minimax}); the first minimum is over policies with one "
     r"intensity for all classes and the second over policies with one intensity per verified group.", 'R3-013'),
    # R3-014
    (r"The next result is an immediate corollary of Blackwell (1953) and Le Cam (1964).",
     r"The next result is an immediate corollary of Blackwell (1953) and Le Cam (1964), and is machine-checked in "
     r"full (Table~\ref{tab:claims_full}). The other three results of this opening part are proved in the Online "
     r"Supplement: Corollary~\ref{n:decisionloss} in Section~\ref{S-app:revisiondecision}, and "
     r"Corollary~\ref{cor:robustuniform} and Theorem~\ref{n:minimaxtags} in Section~\ref{S-app:proofs}, with "
     r"Theorem~\ref{S-n:minimax}. Standard tools are used by name throughout: Whittle's formula for the divergence "
     r"rate of stationary Gaussian laws \citep{whittle1953}, Pinsker's inequality \citep[Section~2.4]{tsybakov2009}, "
     r"Sion's minimax theorem \citep{sion1958}, Brouwer's fixed-point theorem \citep{brouwer1911} and the renewal "
     r"theorem for lattice distributions \citep{erdos1949}.", 'R3-014 / R3-029'),
    # R3-015
    (r"so that $H_X=\kappa z/D_X$ and the stationary price spectrum is "
     r"$f_X(\omega)=\sigma^2\kappa^2/|D_X(e^{i\omega})|^2$.",
     r"so that $H_X=\kappa z/D_X$ and the stationary price spectrum $f_X(\omega)$ is proportional to "
     r"$1/|D_X(e^{i\omega})|^2$, with the same constant in both economies (only the ratio $f_B/f_A$ is used).",
     'R3-015'),
    # R3-019
    (r"initial-state residual (\texttt{initial\_state\_residual}) & the Ing--Wei expansion\\",
     r"initial-state residual (\texttt{initial\_state\_residual}) & the Ing--Wei expansion and the truncation bound "
     r"on $A_L$ in part~(ii)\\", 'R3-019'),
    # R3-022
    (r"what is machine-checked in Lean~4 and what is proved on paper only.",
     r"what is machine-checked in Lean~4 and what is proved on paper only. Results of this appendix without a row "
     r"state their machine-checked steps where they are printed: Proposition~\ref{prop:nearcritn} (the eigenvalue "
     r"step), Proposition~\ref{prop:maxweight} (the two polynomial inequalities of Step~1), "
     r"Theorem~\ref{thm:relabelgeneral} (the three per-class steps) and Proposition~\ref{prop:deterrence} (the "
     r"whole proposition). For Propositions~\ref{prop:gap}, \ref{prop:endogenous_kappa}, \ref{prop:strategic} and "
     r"\ref{prop:relabelK} and Corollaries~\ref{cor:relabelstatics} and~\ref{cor:relabelspacing} this appendix "
     r"claims no machine-checked step.", 'R3-022'),
    # R3-023
    (r"\raggedright Smooth-family lower bounds; forecast comparisons &",
     r"\raggedright Sections~\ref{S-app:univirr} and~\ref{app:incoming}: smooth-family lower bounds; forecast "
     r"comparisons &", 'R3-023a'),
    (r"\raggedright Main Section~\ref{M-sec:stakes}: what is at stake &",
     r"\raggedright Main Section~\ref{M-sec:stakes} &", 'R3-023b'),
    # R3-024: the two names of Table S10 are in Table T5's row
    (r"\texttt{S9\_\allowbreak{}5\_\allowbreak{}ii\_\allowbreak{}iii\_\allowbreak{}gaussian}) & $J=cN\delta^n$, as "
     r"in the setting;",
     r"\texttt{S9\_\allowbreak{}5\_\allowbreak{}ii\_\allowbreak{}iii\_\allowbreak{}gaussian}; at general $n$ the "
     r"strict bound and the record choice, "
     r"\texttt{recordvalue\_\allowbreak{}iii\_\allowbreak{}strict\_\allowbreak{}general}, "
     r"\texttt{recordvalue\_\allowbreak{}iii\_\allowbreak{}choice\_\allowbreak{}general}) & $J=cN\delta^n$, as "
     r"in the setting;", 'R3-024'),
    # R3-025, R3-026
    (r"Every pre-specified test tied to this model or its companions, from the authors' record of every "
     r"pre-specified test.",
     r"Every pre-specified test tied to this model or its companions, from the authors' record of every "
     r"pre-specified test, with three entries that are not pre-specified tests and are marked in their rows (the "
     r"Korea design study, the exploratory Binance checks and the Taiwan calibration). Where a row has a registered "
     r"verdict and a status, the verdict is the test's outcome and the status a later qualification of its power.",
     'R3-025 / R3-026'),
    # R3-030 (one of the reused symbols; the others are local and defined where used)
    (r"decreases strictly in the window length $W$.", r"decreases strictly in the window length $W$ (here $W$ is "
     r"a length, not the total merged weight).", 'R3-030'),
    # R3-031
    (r"For every $K$, Lean checks part (i) and part (ii) starting from equal spectra at every frequency",
     r"In the notation of Theorem~\ref{S-thm:minphase} (its $D$ and $N$ are not the $D_X$ of "
     r"Section~\ref{app:nearcrit}): for every $K$, Lean checks part (i) and part (ii) starting from equal spectra "
     r"at every frequency", 'R3-031'),
    # R3-032
    ("\n\n\nConsider $M$ markets, a supervisory cycle of $\\bar T$ periods,",
     "\n\n\\paragraph{Setting for Proposition~\\ref{prop:choice}.} Consider $M$ markets, a supervisory cycle of "
     "$\\bar T$ periods,", 'R3-032'),
    # R3-034
    (r"The interior Gauss--Radau nodes and weights are those of the $(K-1)$-point Gauss--Jacobi rule for the weight "
     r"$1+x$, divided by $1+x$.",
     r"The interior Gauss--Radau nodes are those of the $(K-1)$-point Gauss--Jacobi rule for the weight $1+x$, and "
     r"the interior weights are that rule's weights divided by $1+x$ at the nodes.", 'R3-034'),
]

TECH_REFS_R3 = [
    (r"\bibitem[Budish et~al.(2015)]{budish2015}",
     r"\bibitem[Brouwer(1911)]{brouwer1911} Brouwer, L.E.J., 1911. \"Uber Abbildung von Mannigfaltigkeiten. "
     r"\emph{Mathematische Annalen} 71(1), 97--115." + "\n" + r"\bibitem[Budish et~al.(2015)]{budish2015}",
     'ref Brouwer'),
    (r"\bibitem[Gautschi(2004)]{gautschi2004}",
     r"\bibitem[Erd\H{o}s et~al.(1949)]{erdos1949} Erd\H{o}s, P., Feller, W., Pollard, H., 1949. A property of power "
     r"series with positive coefficients. \emph{Bulletin of the American Mathematical Society} 55(2), 201--204."
     + "\n" + r"\bibitem[Gautschi(2004)]{gautschi2004}", 'ref Erdos'),
]


def _tech_refs(t):
    """Sion (1958), Tsybakov (2009) and Whittle (1953) go in alphabetically; the list is a thebibliography."""
    import re
    i = t.index(r'\begin{thebibliography}')
    j = t.index(r'\end{thebibliography}', i)
    items = re.split(r'(?=\\bibitem\[)', t[i:j])
    head, items = items[0], items[1:]
    new = [
        r"\bibitem[Sion(1958)]{sion1958} Sion, M., 1958. On general minimax theorems. \emph{Pacific Journal of "
        r"Mathematics} 8(1), 171--176." + "\n",
        r"\bibitem[Tsybakov(2009)]{tsybakov2009} Tsybakov, A.B., 2009. \emph{Introduction to Nonparametric "
        r"Estimation}. Springer, New York." + "\n",
        r"\bibitem[Whittle(1953)]{whittle1953} Whittle, P., 1953. The analysis of multiple stationary time series. "
        r"\emph{Journal of the Royal Statistical Society, Series B} 15(1), 125--139." + "\n",
    ]

    def key(s):
        return re.match(r'\\bibitem\[([^\]]*)\]', s).group(1).lower().replace(r'\h{o}', 'o').replace('{', '')
    for n in new:
        assert re.match(r'\\bibitem\[[^\]]*\]\{([^}]+)\}', n).group(1) + '}' not in t[i:j], 'reference already listed'
        k = next((x for x, it in enumerate(items) if key(it) > key(n)), len(items))
        items.insert(k, n)
    return t[:i] + head + ''.join(items) + t[j:]


_ERR_CURVE_HEAD = r"The error curve $\Phi(-\sqrt{\Lambda}/2)$ is exact for a deterministic Gaussian mean difference"
_ERR_CURVE_TAIL = r"This distinction limits what a numerical collapse onto a Gaussian reference curve can establish."
_ERR_CURVE_DEST = r"This section states the forecasting benchmarks and proves them, together with Theorem~\ref{n:dual};"


def _move_error_curve(t):
    """R3-033: the paragraph qualifies Theorem T8.1 and goes back under T8(a), before the heading of T8(b)."""
    i = t.index(_ERR_CURVE_HEAD)
    j = t.index(_ERR_CURVE_TAIL, i) + len(_ERR_CURVE_TAIL)
    para = t[i:j]
    assert '\n\n' not in para and t[j:j + 2] == '\n\n', 'R3-033: the paragraph changed'
    t = t[:i] + t[j + 2:]
    k = t.index(_ERR_CURVE_DEST)
    assert k < i, 'R3-033: destination after the paragraph'
    return t[:k] + para + '\n\n' + t[k:]

MAIN_TRIM = [
    # Round 12 added sentences to the main text; these cuts hold it at 40 pages. Each removes a statement that is
    # printed elsewhere in the paper (the place is named beside the cut) or joins two sentences; no result goes.
    (r" France's tax of 2012 exempted intraday round trips, so it changed composition by holding horizon rather than "
     r"by feedback memory: holdings shifted from short-term to long-term investors (Colliard and Hoffmann, 2017).",
     r"", 'trim: France (Table T-instrumentmap has it)'),
    (r" The reversal is not local: in the realization of Section~\ref{S-sec:eqcut} a $50\%$ cut raises the budget on "
     r"the continuation of the lower root from $0.755$ to $0.913$.", r"", 'trim: reversal (Section 7.4 has it)'),
    (r" For taxes that drive desks out and for binding caps, accuracy of order $\Delta\eta$ can cost "
     r"$(\Delta\eta)^{-(4K-2)}$ reset records (Theorem~\ref{n:instruments}). Second,", r" Second,",
     'trim: exit taxes (the first conclusion and the introduction have it)'),
    (r" In the European Union, transaction reports under Article~26 of Regulation (EU) No~600/2014 identify the "
     r"client and the person or algorithm responsible for the investment decision. Germany's",
     r" Germany's", 'trim: EU reports joined (a)'),
    (r"EU venues keep order records naming the algorithm responsible for the investment decision (Commission "
     r"Delegated Regulation (EU) 2017/580)",
     r"EU transaction reports and venue order records name the client and the person or algorithm responsible for "
     r"the investment decision (Regulation (EU) No~600/2014, Article~26; Commission Delegated Regulation (EU) "
     r"2017/580)", 'trim: EU reports joined (b)'),
    (r"That is informed order flow, outside our benchmark of a common public signal. Our setting isolates a distinct "
     r"mechanism: under a common public signal, identity is irrelevant for price discovery and forecasting, yet "
     r"essential for assigning targeted supervisory interventions.",
     r"That is informed order flow; under our common public signal, identity is irrelevant for price discovery and "
     r"forecasting, yet essential for assigning targeted interventions.", 'trim: identity sentence joined'),
    (r" Our results say which features of a trader population prices reveal, and at what statistical cost.", r"",
     'trim: restatement of the introduction'),
    (r" Both take the population as given. We ask what the price record reveals about it.",
     r" Both take the population as given; we ask what prices reveal about it.", 'trim: joined'),
    (r"this article supersedes both for every result it states, no result here depends on them, and they are not "
     r"listed as separate references.",
     r"this article supersedes both, no result here depends on them, and they are not listed as references.",
     'trim: related manuscripts (a)'),
    (r"studies transient amplification and pre-trade guards; no result here uses it. A companion note to those "
     r"versions (Niroula et al., 2026b) collects results this article does not use. These are unpublished working "
     r"papers, available from the authors on request, and none is under consideration at a journal or conference.",
     r"studies transient amplification and pre-trade guards, and a companion note to those versions (Niroula et "
     r"al., 2026b) collects further results; this article uses neither. These are unpublished working papers, "
     r"available on request, and none is under consideration at a journal or conference.",
     'trim: related manuscripts (b)'),
    (r"while the conditional price variance stays below $2\sigma_F^2$ and the effective budget below one "
     r"(Theorem~\ref{S-thm:fragility}).",
     r"while the conditional price variance stays below $2\sigma_F^2$ and the effective budget below one.",
     'trim: repeated pointer'),
    (r" Economically, forward-looking dealers anticipate predictable feedback trades and incorporate them into "
     r"current quotes. They know the feedback rules, hence $S_M$;",
     r" Dealers know the feedback rules, hence $S_M$;", 'trim: anticipation joined (a)'),
    (r"Rather than obscuring the memory rates, anticipation leaves $r_i$ untouched",
     r"Dealers anticipate predictable feedback trades in their quotes; this leaves $r_i$ untouched",
     'trim: anticipation joined (b)'),
    (r" The other upper bounds still assume pricing errors are observed.", r"",
     'trim: repeated (the same paragraph says it three sentences earlier)'),
    (r" We ask what the loop reveals about the population and at what cost.", r"",
     'trim: restatement of the introduction (b)'),
    (r" At daily frequency, feedback is a small share of the budget.", r"",
     'trim: repeated (the same paragraph gives the share)'),
    (r"for the idealized uniform cut (every feedback group's flow scaled by a known factor, rules fixed, dealers and "
     r"non-feedback flow spared) and,",
     r"for the idealized uniform cut (applying it needs a record that tells feedback flow from other flow) and,",
     'trim: definition repeated in the conclusion'),
    (r"(Theorem~\ref{n:eqcut}; knowing $\bar a$ matters, since a zero-memory group mimics persistence)",
     r"(Theorem~\ref{n:eqcut})", 'trim: zero-memory remark (Sections 5 and 7.4 have it)'),
    (r" Class records have strategic limits. If restricted traders", r" If restricted traders",
     'trim: heading sentence (the conclusion states it)'),
    (r"In Theorem~\ref{n:pilot}, part~(i) is the lower bound of Proposition~\ref{n:target}(ii)--(iii), part~(ii) a "
     r"near-parametric estimate of a tap sum, and part~(iii) follows from Theorem~\ref{n:cost}(iii); part~(iv), the "
     r"correction in the dealer equilibrium, does not follow from Theorem~\ref{n:cost}(iii).",
     r"In Theorem~\ref{n:pilot}, part~(i) is the lower bound of Proposition~\ref{n:target}(ii)--(iii), part~(ii) a "
     r"near-parametric estimate of a tap sum, and part~(iii) follows from Theorem~\ref{n:cost}(iii); part~(iv), the "
     r"correction in the dealer equilibrium, does not.", 'trim: pilot sentence'),
    (r"Theorem~\ref{S-n:paradox} fixes the test. With an optimizing supervisor, high stakes give Stackelberg collapse "
     r"(no monitoring) under commitment for a supervisor paid for detection only (one that values deterrence "
     r"monitors, Proposition~\ref{T-prop:deterrence}) and randomized auditing in the simultaneous game "
     r"(Proposition~\ref{S-prop:endogenous_supervisor}).",
     r"Theorem~\ref{S-n:paradox} fixes the test; with an optimizing supervisor paid for detection only, high stakes "
     r"give Stackelberg collapse (no monitoring) under commitment and randomized auditing in the simultaneous game "
     r"(Proposition~\ref{S-prop:endogenous_supervisor}; one that values deterrence monitors, "
     r"Proposition~\ref{T-prop:deterrence}).", 'trim: supervisor sentence joined'),
    (r"Figure~\ref{S-fig:overview} in the Online Supplement summarizes the argument, and Table~\ref{tab:summary} the "
     r"results; Table~\ref{S-tab:known} sets them beside the closest known results.",
     r"Figure~\ref{S-fig:overview} summarizes the argument and Table~\ref{tab:summary} the results; "
     r"Table~\ref{S-tab:known} sets them beside the closest known ones.", 'trim: pointer sentence'),
    (r"Our aggregate, by contrast, is a closed-loop object", r"Our aggregate is a closed-loop object",
     'trim: connective'),
    (r"Any policy whose effect depends on more than the kernel needs data that prices do not contain.",
     r"A policy whose effect depends on more than the kernel needs data that prices lack.", 'trim: wording'),
    (r"against about $0.2\%$ in Taiwan, where most of the budget is persistence that the detrending filter creates "
     r"(Section~\ref{sec:taiwan}).", r"against about $0.2\%$ in Taiwan (Section~\ref{sec:taiwan}).",
     'trim: detrending remark (the introduction, Section 8.2 and Section 9 have it)'),
    # the Declarations are set one size smaller, as journals set them
    ("\\pdfbookmark[1]{Declarations}{decl}\\section*{Declarations}\n",
     "\\pdfbookmark[1]{Declarations}{decl}\\section*{Declarations}\n\\begingroup\\small\n", 'trim: declarations small (a)'),
    ("\n\\pdfbookmark[1]{References}{mainrefs}\\section*{References}",
     "\\par\\endgroup\n\n\\pdfbookmark[1]{References}{mainrefs}\\section*{References}", 'trim: declarations small (b)'),
]

MAIN = []
SUPP = []
TECH = []


# Minors of R2, R5 and R6 not closed in the first passes of this round.
MAIN_X = [
    (r"The required years fall by factors of $1.35$ to $2.3$ as $1 - S$ falls from $0.1$ to $10^{-6}$ "
     r"(Table~\ref{S-tab:years}, last two columns).",
     r"The required years fall by factors of $1.35$ to $2.3$ as $1 - S$ falls from $0.1$ to $10^{-6}$ (ratios of the "
     r"rounded entries in the last two columns of Table~\ref{S-tab:years}).", 'R2-002'),
    (r"\item[(iii)] \emph{An optimizing supervisor.} If the supervisor chooses its monitoring level at a positive cost "
     r"and commits to it first, then under high stakes its net payoff from monitoring is negative for large $N$ and it "
     r"does not monitor. In the Gaussian setting of Proposition~\ref{S-prop:endogenous_supervisor}, with its "
     r"high-stakes condition, if it moves at the same time as the group",
     r"\item[(iii)] \emph{An optimizing supervisor.} In the Gaussian setting of "
     r"Proposition~\ref{S-prop:endogenous_supervisor}, with its high-stakes condition: if the supervisor chooses its "
     r"monitoring level at a positive cost and commits to it first, its net payoff from monitoring is negative for "
     r"large $N$ and it does not monitor; if it moves at the same time as the group", 'R2-004'),
    (r"at a lower equilibrium root, a small cut leaves the market with a higher budget (Theorem~\ref{n:eqcut}).",
     r"at a lower equilibrium root, a small cut leaves the market with a higher budget (Theorem~\ref{n:eqcut}). The "
     r"budget here is an effective-persistence statistic; whether the distance to the fold is learnable is open.",
     'R5-007'),
    (r"is our application of Marschak's maxim (Marschak, 1953; Heckman, 2010; Chetty, 2009).",
     r"is our application of Marschak's maxim (Marschak, 1953; Heckman, 2010; Chetty, 2009), and that the uniform "
     r"cut is minimax over labelings (Theorem~\ref{S-n:minimax}) is the finite-group Hunt--Stein theorem applied to "
     r"labels (Lehmann and Romano, 2005).", 'R5-016'),
    (r"it tends to $V_A\min\{1, \pi/b_{\mathcal{H}}\}$ as $c_{\mathrm{R}} \to 0$ "
     r"(Proposition~\ref{T-prop:auditfine})",
     r"a positive share of it survives as $c_{\mathrm{R}} \to 0$ (Proposition~\ref{T-prop:auditfine})", 'R6-021'),
    (r"Write $S^*_\theta$ for the effective budget of a post-cut equilibrium, the budget of its reduced form in "
     r"Theorem~\ref{n:thm_eqreduced}(i).",
     r"Write $S^*_\theta$ for the effective budget of a post-cut equilibrium, the budget of its reduced form in "
     r"Theorem~\ref{n:thm_eqreduced}(i), and $S^* = S^*_1$ for the pre-cut one.", 'R6-022'),
]

SUPP_X = [
    (r"with equal activity weights $q/2$ each (so the zeroth moments agree and the first moments differ by "
     r"$q\delta^2$)",
     r"with equal activity weights $q/2$ each (the activity-weighted moments $\sum_iq_i\eta_i^m$ agree for $m=0,1$ "
     r"and differ by $q\delta^2$ at $m=2$)", 'R2-011'),
    (r"Combining the two displays proves the bound." "\n" r"\end{proof}",
     r"Combining the two displays proves the bound." "\n\n"
     r"The Gaussian bound of Main Theorem~\ref{M-n:cost} is stated for stationary records; for records from a common "
     r"observed initial state it is obtained as follows (on paper). At fixed $(a,\kappa)$ the two predictors differ "
     r"by $\kappa\sum_j\Delta k_jx_{t-1-j}$ up to sign, with $\Delta k$ the difference of the two kernels, so by "
     r"Minkowski's inequality $\E_{Q_1}(\mu^1_t-\mu^0_t)^2\le\kappa^2\|\Delta k\|_1^2\sup_s\E_{Q_1}x_s^2$. The hard "
     r"pair has merged measures of total weight $W$, rates in $r_c+\Delta\eta[-1,1]$ and equal moments of order "
     r"$0,\dots,2K-2$. Since $k_m=\int r^m\,dM(r)$, Taylor's formula for $r^m$ about $r_c$ gives $\Delta k_m=0$ for "
     r"$m\le2K-2$ and $|\Delta k_m|\le2W\binom{m}{2K-1}\rho^{m-2K+1}(\Delta\eta)^{2K-1}$ for $m\ge2K-1$, with "
     r"$\rho=r_c+\Delta\eta<1$, and $\sum_{m\ge2K-1}\binom{m}{2K-1}\rho^{m-2K+1}=(1-\rho)^{-2K}$. Hence "
     r"$\KL(Q_1^T\|Q_0^T)\le C\,T(\Delta\eta)^{4K-2}$ with "
     r"$C=2\kappa^2W^2(1-\rho)^{-4K}\sup_s\E_{Q_1}x_s^2/\sigma^2$, which is where the uniform moment bound of the "
     r"main text enters." "\n" r"\end{proof}", 'R2-010'),
    (r"are given first." "\n",
     r"are given first; proofs of results stated in this supplement follow them in the same section." "\n",
     'R2-016'),
    (r"fitted slopes $-5.07$, $-3.02$ and $0.36$ for $K'=3,2,1$ untagged groups of three, against $-5$, $-3$ and "
     r"$0$.",
     r"fitted slopes $-5.07$, $-3.02$ and $0.36$ for $K'=3,2,1$ untagged groups of three, against $-5$, $-3$ and "
     r"$0$ (no standard errors were computed; the third slope is the least exact of the three).", 'R2-017'),
    (r"\begin{proof}[Proof of Main Proposition~\ref{M-n:target}(i)--(ii) and Corollary~\ref{T-n:decisionloss}]",
     r"\begin{proof}[Proof of Main Proposition~\ref{M-n:target}(i)--(ii)]", 'R6-017 heading'),
    (r"For the binary decision let $A$ be the event of choosing the halt. Its excess loss is "
     r"$(bP_0(A)+cP_1(A^c))/2\ge \min(b,c)(1-\TV)/2$. Apply Pinsker and solve for the required length. For "
     r"equal-covariance Gaussian records the equal-prior likelihood rule has each error "
     r"$\Phi(-\sqrt{N}\|d\|/(2\tau))$; the normal tail bound gives the displayed risk bound.",
     r"The binary decision, Corollary~\ref{T-n:decisionloss}, is proved in Section~\ref{app:revisiondecision}.",
     'R6-017 one proof'),
    (r"$P_{\mathrm{d}}(J) - \alpha \ge \varphi(z_\alpha)\sqrt{2J}$ for $J \le z_\alpha^2/2$",
     r"$P_{\mathrm{d}}(J) - \alpha \ge \varphi(z_\alpha)\sqrt{2J}$ for $J \le z_\alpha^2/2$ ($\varphi$ is the "
     r"standard normal density and $z_\alpha$ its upper $\alpha$-quantile)", 'R6-023 definition'),
]

TECH_X = [
    (r"In the first three settings class composition has to be inferred from prices, at the cost given in Main "
     r"Section~\ref{M-sec:cost}. In the fourth it is read from tags whose value depends on what relabeling costs.",
     r"In the second and third settings no record ties flow to owners, and class composition has to be inferred "
     r"from prices, at the cost given in Main Section~\ref{M-sec:cost}. In the first and fourth, flow is tagged and "
     r"the tag's value depends on what relabeling costs.", 'R5-009'),
    (r"; Italy, 2013, with a levy on orders changed or canceled within half a second & composition near",
     r" & composition near", 'R5-010'),
    (r"& one price record (Main Theorems~\ref{M-n:separation}(i), \ref{M-n:eqcut}, \ref{M-n:exactrate})\\",
     r"& one pricing-error record, with $(a, \kappa)$ or the dealer primitives and the memory bound $\bar r$ known "
     r"(Main Theorems~\ref{M-n:separation}(i), \ref{M-n:eqcut}, \ref{M-n:exactrate})\\", 'R5-012a'),
    (r"one passive record, error $O_P(n^{-1/2})$ (Main Theorem~\ref{M-n:instruments}(i))",
     r"one passive record, error $O_P(T_{\mathrm{rec}}^{-1/2})$ (Main Theorem~\ref{M-n:instruments}(i))", 'R5-012b'),
]


def _density_symbol(t):
    """R6-023: the normal density is varphi in the main text; the supplement wrote phi, its autoregressive coefficient."""
    n = t.count(r"\phi(z_")
    if n != 9:
        raise SystemExit(f'panel14_1206 [R6-023]: expected 9 density uses, found {n}')
    STATS['supp R6-023 symbol'] = n
    return t.replace(r"\phi(z_", r"\varphi(z_")


def _lean_count_scope(t):
    """R6-002: say which names the count of cited Lean declarations covers (lean_statements.cited_names)."""
    import re
    t, n = re.subn(r"(All \d+ Lean declarations) cited in the main text, this supplement, and the full claims register "
                   r"depend only on the three standard axioms\.",
                   lambda m: m.group(1) + r" named in the main text, this supplement and the two Lean tables of the "
                   r"Technical Appendix (Tables~\ref{T-tab:claims_full} and~\ref{T-tab:newlean}) depend only on the "
                   r"three standard axioms; names that occur only elsewhere in the Technical Appendix are not in "
                   r"this count.", t)
    if n != 1:
        raise SystemExit(f'panel14_1206 [R6-002]: expected the count sentence once, found {n}')
    STATS['supp R6-002'] = 1
    return t


def main_text(t):
    import panel6_1205
    t = _apply(_apply(_apply(t, OWN_MAIN, 'main'), MAIN_R1, 'main'), MAIN_R6 + [LANG], 'main')
    t = _apply(_apply(_apply(t, MAIN_R25, 'main'), MAIN_R4, 'main'), MAIN, 'main')
    t = _apply(t, MAIN_TRIM, 'main')
    t = _apply(t, MAIN_X, 'main')
    return panel6_1205._add_main_refs(t, MAIN_REFS_R12)


def supplement(t):
    t = _apply(_apply(_apply(t, OWN_SUPP, 'supp'), SUPP_R1, 'supp'), SUPP_R6 + [LANG], 'supp')
    t = _apply(_apply(_apply(_move_fragility_figure(t), SUPP_R25, 'supp'), SUPP_R4, 'supp'), SUPP, 'supp')
    return _lean_count_scope(_apply(_density_symbol(t), SUPP_X, 'supp'))


def technical(t):
    t = _apply(_apply(_apply(t, TECH_R1, 'tech'), TECH_R6 + [LANG], 'tech'), TECH_R25, 'tech')
    t = _apply(_apply(_fixed_batch(t), TECH_R4, 'tech'), TECH_R3 + TECH_REFS_R3, 'tech')
    return _apply(_apply(_move_error_curve(_tech_refs(t)), TECH, 'tech'), TECH_X, 'tech')


def apply(main, supp, tech):
    return main_text(main), supplement(supp), technical(tech)
