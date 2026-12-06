"""Thirteenth revision pass: every open minor of the blind panel's rounds 10 and 11 (6 December 2026).

The latest report of each of the seven AI review passes (not independent review; R3 from round 11, the others from
round 10) listed about 115 minor findings. This pass works every one of them that a text change can close; the ones
that need new data, the holdout files or a new Lean proof are listed in REVISION_LOG.md. Applied by master_1204.apply
after panel12_1206.apply and before signoff_1204.apply. Text of module-generated sections is edited in the modules
(thm74_audit_1204, returns_table_1204, stationarity_1204, enforcement_1204).
"""
import re

STATS = {}


def _r(t, old, new, who, n=1):
    c = t.count(old)
    if c != n:
        raise SystemExit(f'panel13_1206 [{who}]: expected {n} of {old[:100]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t.replace(old, new)


def _apply(t, edits, doc):
    for e in edits:
        old, new, who = e[:3]
        t = _r(t, old, new, f'{doc} {who}', e[3] if len(e) > 3 else 1)
    return t


# ====================================================================================== main text ==================
MAIN = [
    (r"is linear in dealer inventory $H_t$ and next-period feedback trades $\{u_{i,t+1}\}$.",
     r"is linear in dealer inventory $H_t$ and next-period feedback trades $\{u_{i,t+1}\}$ and the market clears "
     r"at every state.", 'R1-015 statement'),
    # R7-024: numbered bookmarks, and bookmarks for the unnumbered parts
    (r"\begin{document}", r"\hypersetup{bookmarksnumbered=true}" "\n" r"\begin{document}", 'R7-024 bookmarks'),
    (r"\section*{Declarations}", r"\pdfbookmark[1]{Declarations}{decl}\section*{Declarations}", 'R7-024 decl'),
    (r"\section*{References}", r"\pdfbookmark[1]{References}{mainrefs}\section*{References}", 'R7-024 refs'),
    # R1-004, R7-010: kappa_-(D) defined where it is first used
    (r"with $\kappa_-(D)$ the impact of Theorem~\ref{n:thm_inventory}(ii) at $D$ (Section~\ref{sec:eqcutsec}).",
     r"with $\kappa_-(D)$ the smaller root in $\kappa$ of $A\sigma_\xi^2\kappa^2 - D(D - \bar a)\kappa + "
     r"A\sigma_F^2D^2 = 0$ (Section~\ref{sec:eqcutsec}).", 'R1-004'),
    (r"and when $S_M(1) \ge c\epsilon$ (as for positive weights),",
     r"and when $S_M(1) \ge c\epsilon$ for some $c > 0$ (as for positive weights),", 'R7-010'),
    # R1-005, R1-006, R1-007: Theorem 5.4(iv)
    (r"\item[(iv)] \emph{The lower bound is preserved.} Given",
     r"\item[(iv)] \emph{The lower bound is preserved (an existence statement).} Given", 'R1-007'),
    (r"there exist two inventory equilibria with identical primitives",
     r"there exist two low-impact inventory equilibria with identical primitives", 'R1-006'),
    (r"Each reset experiment records the equilibrium price response to a probe with Gaussian noise of variance "
     r"$\sigma^2$.",
     r"Each reset experiment records the equilibrium price response to a probe, which dealers price as noise, with "
     r"Gaussian noise of variance $\sigma^2$.", 'R1-005'),
    # R1-016
    (r"both $D = 0.80$ and $D = 0.862$ are equilibria.",
     r"both $D = 0.80$ and $D = 0.862$ are equilibria of its Gauss economy.", 'R1-016'),
    # R2-005
    (r"than the bound $8\sqrt L\rho_L/\mathfrak{m}^2$ of Theorem",
     r"than the bound $8\sqrt L\rho_L/(\kappa\mathfrak{m}^2)$ of Theorem", 'R2-005'),
    # R2-009
    (r"or from one passive record in each regime at rate $O(\epsilon^{-2}\beta^{-1}\log^2(1/\epsilon))$,",
     r"or from one passive record in each regime at rate $O(\epsilon^{-2}\beta^{-1}\log^2(1/\epsilon))$ with "
     r"probability $1 - 4\beta$,", 'R2-009'),
    # R6-005: one name for the ceiling
    (r"meets a stability ceiling (at fixed impact),", r"meets a prudential ceiling (at fixed impact),", 'R6-005 a'),
    (r"meets a stability ceiling on the budget in one",
     r"meets a prudential ceiling on the budget, a bound inside the stable region, in one", 'R6-005 b'),
    (r"stability ceiling is learned from prices.", r"prudential ceiling is learned from prices.", 'R6-005 c'),
    # R6-006
    (r"so it describes the short run of an intervention, intraday or in a crisis, while dealer capital and carry are "
     r"sticky.",
     r"so it compares stationary equilibria at fixed dealer primitives, a horizon shorter than dealer entry; the "
     r"transition after a cut is not modeled.", 'R6-006'),
    # R6-004
    (r"with an effect that changes smoothly with a trader's memory,",
     r"with a known incidence that changes smoothly with a trader's memory,", 'R6-004'),
    # R6-012
    (r"though memory rates still cost $(\Delta\eta)^{-2}$",
     r"though memory rates to an accuracy proportional to $\Delta\eta$ still cost $(\Delta\eta)^{-2}$", 'R6-012'),
    # R7-009
    (r"Near any regular population,", r"Near any population that meets the hypotheses of "
     r"Theorem~\ref{n:exactrate}(ii),", 'R7-009 a'),
    (r"with the dealer primitives and the memory bound known, attains it;",
     r"with the dealer primitives and the class bounds known, attains it;", 'R7-009 b'),
    (r"given the dealers' risk parameters, returns alone attain that rate,",
     r"given the dealer primitives and class bounds, returns alone attain that rate,", 'R7-009 abstract'),
    # R7-011
    (r"(a conjecture) (Section~\ref{S-sec:mixed_sign} and Figure~\ref{S-fig:supp_fragility}).",
     r"(a conjecture; Section~\ref{S-sec:mixed_sign}).", 'R7-011'),
    # R6-008, R1-014
    (r"it becomes absolute (zero information) when shocks stay inside one tick cell.",
     r"it becomes absolute (zero information) when bounded shocks keep prices a margin away from every half-tick "
     r"boundary.", 'R6-008'),
    # R6-001
    (r"Both are events of minutes, shorter than the model's period, (Section~\ref{sec:model}) and illustrate only",
     r"Both unfolded over minutes, with sub-minute dynamics outside the model (Section~\ref{sec:model}), and "
     r"illustrate only", 'R6-001'),
    # R6-003
    (r"No instrument in force does exactly this,",
     r"Applying it presupposes telling feedback flow from other flow, itself a coarse record; we study its "
     r"evaluation. No instrument in force does exactly this,", 'R6-003'),
    # R7-030, R7-031
    (r"which Lean shows can all hold together (for a one-group population) (Table~\ref{S-tab:claims}).",
     r"which Lean shows can all hold together for one group (Table~\ref{S-tab:claims}; none for~(iii)).",
     'R7-030'),
    (r"(no such bound is needed for $M_B$), with $D_\theta - \delta_1 \ge",
     r"(no such bound is needed for $M_B$), and $D_\theta - \delta_1 \ge", 'R7-030 b'),
    # R7-004
    (r"and the bound $S_{M_A}(1) \ge s_0$ as hypotheses",
     r"and the bound $S_{M_A}(1) \ge s_0$ of Section~\ref{S-sec:eqcut} as hypotheses", 'R7-004'),
    # R7-021
    (r"under first differencing $\hat w_F = -1.82$", r"under first differencing (limit days excluded) "
     r"$\hat w_F = -1.82$", 'R7-021'),
    # R7-028
    (r"were downloaded on 7--8 November 2026;",
     r"were downloaded on 7--8 November 2026 (2013--2016 again on 4~December, Section~\ref{T-app:stationarity});",
     'R7-028'),
    # R5-014
    (r"the compositions the panel cannot tell apart imply",
     r"the compositions the panel cannot tell apart (whole-panel divergence at most $0.02$ nats; "
     r"Section~\ref{S-app:barrier}) imply", 'R5-014'),
    # R7-018
    (r"Reaching $5\%$ error takes roughly", r"Reaching $5\%$ error (dotted line) takes roughly", 'R7-018'),
    # R7-022
    (r"The companion note (Niroula et al., 2026c), written for the earlier version (2026d), collects",
     r"The note (Niroula et al., 2026c) that accompanies the earlier version (2026d) collects", 'R7-022'),
    # R2-008, R7-036
    (r"Variances are of the stationary pricing error with unit news variance.",
     r"Variances are of the stationary pricing error with unit news variance; the no-action and uniform-cut columns "
     r"are for the first economy.", 'R2-008'),
    # R7-003
    (r"(or of the loss, with $U \ne 0$ and distinct class contributions)",
     r"(or of the loss, with nonzero total feedback contribution and distinct class contributions)", 'R7-003'),
    # R6-010: nearest empirical counterparts (Crossref-verified)
    (r"both are class records in our sense.",
     r"both are class records in our sense, as are the broker identifiers with which T\'oth et al.\ (2015) split "
     r"order-flow persistence into splitting and herding and the trader identifiers of van Kervel and Menkveld "
     r"(2019); Dan\'ielsson et al.\ (2004) model feedback induced by risk regulation.", 'R6-010'),
]

# ------------------------------------------------------------------------------ page budget (40 pages) --------------
MAIN_FIT = [
    (r"which the model takes as a property of the audit trail, not as a result.",
     r"which the model takes as given, not as a result.", 'fit 1'),
    (r"Table~\ref{S-tab:known} in the Online Supplement sets them beside the closest known results.",
     r"Table~\ref{S-tab:known} sets them beside the closest known results.", 'fit 2'),
    (r"Panel~B is a reset benchmark, not a market policy.}", r"Panel~B is a reset benchmark, not a policy.}", 'fit 3'),
    (r"\}$, whatever the number of groups and the spacing of their memories.",
     r"\}$, whatever the number of groups and their spacing.", 'fit 4'),
    (r"specialize Donoho's (1994) modulus of continuity to the feedback market.",
     r"specialize Donoho's (1994) modulus of continuity.", 'fit 5'),
    (r"it is not a cheap question even with direct tap measurements.",
     r"it is not cheap even with direct tap measurements.", 'fit 6'),
    (r"Without some such condition on the cost, an equilibrium need not exist.",
     r"Without such a condition on the cost, none need exist.", 'fit 7'),
    (r"to every probe sequence if and only if their merged measures $M$ coincide.",
     r"to every probe sequence if and only if their measures $M$ coincide.", 'fit 8'),
    (r"$C$ is of order $\mathfrak{m}^{-4}$ in the stability margin, up to a factor $\log^2(1/\mathfrak{m})$.",
     r"$C$ is of order $\mathfrak{m}^{-4}\log^2(1/\mathfrak{m})$ in the stability margin.", 'fit 9'),
    (r"a case of weak identification in the sense of Andrews and Cheng (2012). Our minimax results are decisions under "
     r"ambiguity in the sense of Manski (2000).",
     r"a case of weak identification (Andrews and Cheng, 2012). Our minimax results are decisions under ambiguity "
     r"(Manski, 2000).", 'fit 10'),
    (r"derives $a$ and $\kappa$ from competitive inventory-averse dealers.",
     r"derives $a$ and $\kappa$.", 'fit 11'),
    (r"at every state. Dealers know the feedback rules, hence $S_M$, and no order flow is informed.",
     r"at every state. Dealers know the feedback rules, hence $S_M$; no flow is informed.", 'fit 12'),
    (r"with memory rates at most $\bar r \in (0, 1)$, and a probability level $\beta \in (0, 1/3)$.",
     r"with memory rates at most $\bar r \in (0, 1)$, and a level $\beta \in (0, 1/3)$.", 'fit 13'),
    (r"At the optimal policy the hiding share lies strictly in $(0, 1)$.",
     r"At the optimum $z^* \in (0, 1)$.", 'fit 14'),
    (r"from above; the matching lower bound is not proved.", r"from above only.", 'fit 15'),
    (r"Distinguishing them then requires $N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$ experiments.",
     r"Telling them apart needs $N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$ experiments.", 'fit 17'),
    (r"where $C$ depends only on $(\nu, \delta_1, \mu, W_{\min}, \bar W, K, g)$ and the dealer primitives.",
     r"with $C$ set by $(\nu, \delta_1, \mu, W_{\min}, \bar W, K, g)$ and the dealer primitives.", 'fit 18'),
    (r"and while at least two groups stay untagged, each tagged group lowers the exponent by four",
     r"and each tag lowers the exponent by four while two groups stay untagged", 'fit 19'),
    (r"lists every pre-specified test, including designs whose analysis has not opened.",
     r"lists every pre-specified test, opened or not.", 'fit 20'),
    (r"which does not separate their effects; in Taiwan feedback is about $0.2\%$ of the budget.",
     r"which cannot separate them; Taiwan's feedback share is $0.2\%$.", 'fit 21'),
    (r"A machine check certifies a formal statement, not its correspondence with the prose.",
     r"A machine check certifies the formal statement only.", 'fit 22'),
    (r"Distinguishing them with both error probabilities below $1/4$ requires $T \ge c (\Delta\eta)^{-(4K-2)}$ passive "
     r"observations.",
     r"Telling them apart with both errors below $1/4$ takes $T \ge c (\Delta\eta)^{-(4K-2)}$ passive observations.",
     'fit 23'),
]

MAIN_REFS = [
    r"\item Dan\'ielsson, J., Shin, H.S., Zigrand, J.-P., 2004. The impact of risk regulation on price dynamics. "
    r"\emph{Journal of Banking \& Finance} 28(5), 1069--1087.",
    r"\item T\'oth, B., Palit, I., Lillo, F., Farmer, J.D., 2015. Why is equity order flow so persistent? \emph{Journal "
    r"of Economic Dynamics and Control} 51, 218--239.",
    r"\item van Kervel, V., Menkveld, A.J., 2019. High-frequency trading around large institutional orders. "
    r"\emph{Journal of Finance} 74(3), 1091--1137.",
]

SUPP = [
    (r"must hold identically in $(H_t, \{u_{i,t+1}\})$; with distinct rates and nonzero weights (merge equal rates and "
     r"drop null groups) the state is reachable from the single shock (a left eigenvector of the state matrix "
     r"orthogonal to the input vector $\kappa^*(1, \tilde w_1, \dots, \tilde w_K)$ would make some $r_i$ a common pole "
     r"and zero of the price response, which Theorem~\ref{thm:merged} excludes for distinct rates and nonzero weights), "
     r"so its stationary law is nondegenerate and coefficients can be matched.",
     r"is required at every value of the state $(H_t, \{u_{i,t+1}\})$: the pricing law is a function of the state, and "
     r"an equilibrium law clears the market wherever it is defined (the Lean statement assumes the same). Coefficients "
     r"can therefore be matched; no nondegeneracy of the stationary state law is used.", 'R1-015'),
    # R7-024: numbered bookmarks, and bookmarks for the unnumbered parts
    (r"\begin{document}", r"\hypersetup{bookmarksnumbered=true}" "\n" r"\begin{document}", 'R7-024 bookmarks'),
    (r"\begin{thebibliography}{99}", r"\pdfbookmark[1]{References}{supprefs}\begin{thebibliography}{99}",
     'R7-024 refs'),
    # R1-003: D_crit defined in the statement
    (r"exists with $D(\lambda) \in (D_{\mathrm{crit}}, 1]$,",
     r"exists with $D(\lambda) \in (D_{\mathrm{crit}}, 1]$, where $D_{\mathrm{crit}}$ maximizes the function $\rho$ "
     r"defined below and $\lambda_{\mathrm{crit}} = \rho(D_{\mathrm{crit}})$,", 'R1-003'),
    # R1-011: the limiting case eta = 1
    (r"The ordering is \emph{price first}: the price responds to the probe, then groups update.",
     r"The ordering is \emph{price first}: the price responds to the probe, then groups update. The value "
     r"$\eta_i = 1$ (memory rate $0$) is admitted only as a limiting case, in Theorem~\ref{thm:merged} and in the "
     r"example after Main Theorem~\ref{M-n:eqcut}, where such a group acts as part of the anchor.", 'R1-011'),
    # R2-006
    (r"\upsilon_{t+1}=a\upsilon_t+\kappa\sum_jk_jh_{t-j}$", r"\upsilon_{t+1}=a\upsilon_t+\kappa\sum_jk_j\upsilon_{t-j}$",
     'R2-006 a'),
    (r"\Delta k_jh^B_{t-j}\bigr)$", r"\Delta k_j\upsilon^B_{t-j}\bigr)$", 'R2-006 b'),
    # R2-010
    (r"that is exactly the growth beyond which part~(iii) rules out certification",
     r"that growth is at the boundary of the region where part~(iii) rules out certification", 'R2-010'),
    # R6-007
    (r"a + \sum_d \max(0, u_d)]$---then", r"a + \sum_d \max(0, u_d)]$, which is $[a, a + U]$ when every "
     r"$u_d \ge 0$---then", 'R6-007'),
    # R7-029
    (r"and $\Delta=0.05$.", r"and $\Delta=\Delta\eta=0.05$.", 'R7-029'),
    # R5-001
    (r"and $(2K-2)!$ in place of $(2K-1)!$ in $\varepsilon_S$ (a larger constant).",
     r"and $(2K-2)!$ in place of $(2K-1)!$ in $\varepsilon_S$ (a larger constant). The existence of the largest "
     r"post-cut root of $M_B$ and the bound $S_{M_A}(1) \ge s_0$ are also Lean hypotheses; both are proved above.",
     'R5-001'),
    # R1-012, R2, R5-002: the probability level of Theorem 7.3(iv)
    (r"\paragraph{Proof of Main Theorem~\ref{M-n:eqcut}(iv).} \emph{Step 1.}",
     r"\paragraph{Proof of Main Theorem~\ref{M-n:eqcut}(iv).} The proof gives probability $1 - 2\beta$, which implies "
     r"the stated $1 - 3\beta$. \emph{Step 1.}", 'R5-002'),
    # R5-003: what the split is
    (r"and $0.0421$ $[0.0145, 0.0701]$ after (925 days).",
     r"and $0.0421$ $[0.0145, 0.0701]$ after (925 days). The split comes from this post hoc run, not from the "
     r"registered one, and is not a day-weighted decomposition of the registered annual rows of "
     r"Table~\ref{tab:p1t_all}; we did not reopen the holdout files to reconcile the two.", 'R5-003'),
    # R5-005
    (r"gives a foreign contribution of $0.0013$ $[0.0011, 0.0015]$.",
     r"gives a foreign contribution of $0.0013$ $[0.0011, 0.0015]$ (from the run of 22~November 2026 under its own "
     r"protocol, P1M-A1, not the run of 28~November).", 'R5-005'),
    # R5-006
    (r"Post hoc and not registered (5~December 2026,",
     r"Post hoc and not registered (completed at 00:50 UTC on 6~December 2026,", 'R5-006'),
    # R5-007
    (r"Price only, $K=2$ (H1) & $-6$ & $-6.01$ & $-6.22$",
     r"Price only, $K=2$ (H1)$^\dagger$ & $-6$ & $-6.01^\dagger$ & $-6.22$", 'R5-007'),
    # R5-010
    (r"is about twelve times the one the sizing study implied",
     r"is about thirteen times the one the sizing study implied", 'R5-010'),
    # R5-011
    (r"(Monte Carlo standard errors below $0.0004$; for the statistic at $\lambda = 5$ it is $0.0013$).",
     r"(Monte Carlo standard errors below $0.0004$; for the statistic at $\lambda = 5$ it is $0.0013$; they rest on "
     r"$4$ panels for each $\lambda$). The expected statistic turns down above $\lambda = 7$ ($0.108$ at $7$, $0.093$ "
     r"at $10$); on the grid the match at $\lambda = 2.9$ is the only one.", 'R5-011'),
    # R5-012
    (r"equals the cap at one, five and ten times the largest estimated contribution, at spacing $0$ and $0.05$,",
     r"equals the cap at one, two, five and ten times the largest estimated contribution (at twice, at every "
     r"spacing from $0$ to $0.10$; at the others, at spacing $0$ and $0.05$),", 'R5-012'),
    # R5-013
    (r"and runs 3 and 4 there reuse them)", r"and runs 3 and 4 there use the whole 21-day archive)", 'R5-013'),
    # R5-015
    (r"The share of stocks whose holdout $\hat r_F$ lies in its fit-period interval is 59.4\%.",
     r"The share of stocks whose holdout $\hat r_F$ lies in its fit-period interval is 59.4\% (the registered text "
     r"says the development interval; the registered executor computes the fit-period interval, which is printed).",
     'R5-015'),
    # R5-016
    (r"uniform cut, Whittle integrand, Pinsker record length & Whittle's formula; Pinsker & the estimates themselves\\",
     r"uniform cut, Whittle integrand, the record length that follows from Pinsker's bound (declarations in "
     r"Table~\ref{T-tab:newlean}) & Whittle's formula; Pinsker's bound, a premise of the record-length step (proved "
     r"for Corollary~\ref{T-n:decisionloss}) & the estimates themselves\\", 'R5-016'),
    # R5-018: no residual-autocorrelation diagnostic
    (r"are estimated with stock fixed effects;",
     r"are estimated with stock fixed effects. We report no test of residual autocorrelation in the rule equations; "
     r"Table~\ref{tab:distlag} finds serially correlated non-feedback flow, under which the coefficient on lagged flow "
     r"mixes feedback memory with the persistence of non-feedback flow (the maintained restriction of Main "
     r"Section~\ref{M-sec:taiwan}). Intervals", 'R5-018'),
    (r" Intervals intervals use a stationary date-block bootstrap", r" Intervals use a stationary date-block bootstrap",
     'R5-018 b'),
    # R3-006
    (r"except Main Theorem~\ref{M-n:instruments}, whose declarations are in Table~\ref{T-tab:newlean}, and",
     r"except Main Theorem~\ref{M-n:instruments} and Main Section~\ref{M-sec:taiwan}, whose declarations are in "
     r"Table~\ref{T-tab:newlean}, and", 'R3-006'),
    # R7-001
    (r"Theorem~\ref{n:paradox} and Proposition~\ref{prop:endogenous_supervisor} & Section~\ref{app:paradox} \\",
     r"Theorem~\ref{n:paradox} & Section~\ref{app:proofs} \\" "\n"
     r"Proposition~\ref{prop:endogenous_supervisor} & Section~\ref{app:paradox} \\", 'R7-001'),
    # R7-002
    (r"\noindent Extensions that no main-text argument needs, the declaration-by-declaration Lean tables",
     r"\noindent Extensions, two steps that main results use (the proof of Proposition~\ref{prop:nearcrit} and the "
     r"general-$K$ construction behind Main Proposition~\ref{M-n:target}(ii)), the declaration-by-declaration Lean "
     r"tables", 'R7-002 a'),
    (r"state the results the main text uses in full,", r"state most of the results the main text uses in full (later "
     r"sections state the rest),", 'R7-002 b'),
    # R7-014: the notation table
    (r"Stieltjes transform $\sum_i w_i/(D - r_i)$ \\",
     r"Stieltjes transform $\sum_i w_i/(D - r_i)$, kernel transform $G(z) = \sum_i w_i z/(z - r_i)$ \\", 'R7-014 G'),
    (r"is a slope bound in Sections~\ref{M-sec:eqcutsec} and", r"is a slope bound in Section~\ref{M-sec:eqcutsec} and",
     'R7-014 a'),
    (r"$T, L, \beta$ & Record length, autoregression order, probability level \\",
     r"$T, L, \beta$ & Length of a passive record ($N$ counts experiments or observations of a test), "
     r"autoregression order, probability level \\" "\n"
     r"Reused locally & $S_t$ (signal map, Main Section~\ref{M-sec:sufficiency}); $\alpha$, $\gamma$, $\theta$ "
     r"(Lemma~\ref{lem:micro}); $\gamma_j$ (autocovariances); $\lambda$ (feedback scale in Theorem~\ref{thm:fragility}, "
     r"dealers' slope in Section~\ref{app:eqinv}, clock rate in Section~\ref{T-sec:latency_batch}); $A$, $V$ "
     r"(Sections~\ref{app:eqinv} and~\ref{sec:exactrate}); $h$ (revision period, Section~\ref{app:instruments}); "
     r"$r_c$, $\eta_{c,t}$ (class persistence and residual, Sections~\ref{app:barrier} and~\ref{sec:p1t}); $K$, $T$, "
     r"$S$, $B$ (Sections~\ref{T-app:restored_policy} and~\ref{T-app:enforcement}). Each is defined where it is "
     r"used. \\", 'R7-014 T'),
    # R7-015
    (r"A value $v$ and noise trades $z_t$.", r"A value $v$ (written $\bar v$ in the main text) and noise trades $z_t$.",
     'R7-015'),
    # R7-019: what Figure S6 draws
    (r"and adaptive vs.\ unadapted passive-incidence RMSE across sample sizes (Panel~B).}",
     r"and adaptive vs.\ unadapted passive-incidence RMSE across sample sizes (Panel~B). Panel~A draws the rates "
     r"$N^{-1/2}$, $N^{-1/3}$ and $N^{-1}$, normalized at $N = 100$ (spacing $0.25$, divergence $1$); they are rate "
     r"curves, not solved equilibria. Panel~B uses $96$ replications per sample size (seed $924$).}", 'R7-019'),
    # R7-024: the title of main Section 6.4 is not repeated
    (r"\section{Which questions prices answer cheaply}\label{app:questions}",
     r"\section{Which questions prices answer cheaply: statements and proofs}\label{app:questions}", 'R7-024'),
    # R7-035
    (r"The primary test was run once on 11 November 2026. A pre-specified test on Binance perpetual futures was "
     r"inconclusive (calm",
     r"The primary test was run once on 11 November 2026 and was inconclusive (calm", 'R7-035 a'),
    (r", and the largest-weight comparison for every $K$ (Proposition~\ref{T-prop:maxweight}).",
     r". The largest-weight comparison for every $K$ is in this paper's Technical Appendix "
     r"(Proposition~\ref{T-prop:maxweight}).", 'R7-035 b'),
    # R3-009
    (r"\bibitem[Katz et~al.(2023)]{katz2023}", r"\bibitem[Katz et~al.(2024)]{katz2023}", 'R3-009'),
    # R7-034
    (r"Decoupled memory.} A free ten-day distributed lag of $x$,",
     r"Decoupled memory.} A free ten-day distributed lag of $x$ (Table~\ref{tab:distlag}),", 'R7-034'),
]
LAW = r"the step from the recursion to the stationary Gaussian law of the record"
PART = r"the part of the step from the recursion to the stationary Gaussian law of the record that the caption leaves on paper"
S0 = r"$S_{M_A}(1) \ge s_0$, with $s_0 = W_{\min}\min_I g$"

# register edits that apply to Table S10 (supplement) and Table T5 (appendix) alike
COMMON = [
    # R2-011, R3-008: what the two record-law declarations state
    (r"Lean checks that the stationary pricing error of a stable economy with finitely many groups at fixed impact has "
     r"that law",
     r"Lean checks that the causal moving-average solution of the recursion for a stable economy with finitely many "
     r"groups at fixed impact has that law", 'R2-011'),
    (r"as does any stationary moving average of Gaussian news",
     r"as does any causal moving average of Gaussian news whose covariance sections are positive semidefinite",
     'R3-008'),
    (r"the rest of the step from recursion~\eqref{M-eq:baseline}, in equilibrium and for populations that are not "
     r"finite, is proved on paper.",
     r"that this solution is the stationary one, and the step from recursion~\eqref{M-eq:baseline} in equilibrium and "
     r"for populations that are not finite, are proved on paper.", 'R2-011 b'),
    # R4-004: fixed-impact rows name the part that stays on paper
    (r"& memories in $[0, \bar r]$ & " + LAW + r"\\", r"& memories in $[0, \bar r]$ & " + PART + r"\\", 'R4-004 6.2'),
    (r"independent across records and dates & from passive records, " + LAW,
     r"independent across records and dates & from passive records, " + PART, 'R4-004 7.1'),
    (r"centering and spacing known & from passive records, " + LAW,
     r"centering and spacing known & from passive records, " + PART, 'R4-004 7.5'),
    # R1-008
    (r"(i), the converse: that the stationary state law is nondegenerate, so that the equilibrium condition holds in "
     r"every state, and the computation of $E_t x_{t+1}$",
     r"(i), necessity: the computation of $E_t x_{t+1}$ (the equilibrium condition is required at every state, as in "
     r"the Lean statement)", 'R1-008 R1-015'),
    # R4-012
    (r"Lemma~B for real $K$", r"Lemma~B at real points", 'R4-012'),
    # R7-013
    (r"$D_c$", r"$D_{\mathrm{crit}}$", 'R7-013', 2),
    # R4-005, R7-004, R7-005: the hypotheses of the Lean statement of 7.3(iii)
    (r"$\Delta\eta$ small, that $F_B$ has a largest post-cut root, and $S_{M_A}(1) \ge s_0$ (Lean's constant has "
     r"$(2K-2)!$ for $(2K-1)!$) &",
     r"$\Delta\eta$ small, that $F(\cdot;\theta)$ for $M_B$ has a largest root $D_B \le 1$, and " + S0 + r" &",
     'R4-005'),
]

SUPP_REG = [
    (r"(i): the post-cut budget formula; (ii)--(iii) for finite populations;",
     r"(i): the post-cut budget formula; (ii)--(iii) for finite populations, (iii) with $(2K-2)!$ for $(2K-1)!$ in "
     r"the constant;", 'R7-005 S10'),
    # R1-009
    (r"(iv), weights of both signs: distinct rates and a threshold for $\epsilon$ that depends on them &",
     r"(iv): $D_{\min} < 1 - \delta$ and bounds on $\kappa_-$ and its first two derivatives near $1$; weights of both "
     r"signs: distinct rates and a threshold for $\epsilon$ that depends on them &", 'R1-009 S10'),
]

TECH = [
    # R7-024: numbered bookmarks, and bookmarks for the unnumbered parts
    (r"\begin{document}", r"\hypersetup{bookmarksnumbered=true}" "\n" r"\begin{document}", 'R7-024 bookmarks'),
    (r"\begin{thebibliography}{99}", r"\pdfbookmark[1]{References}{techrefs}\begin{thebibliography}{99}",
     'R7-024 refs'),
    # R7-025: the keywords of the printed title page
    (r"pdfkeywords={algorithmic trading, feedback trading, market supervision, identification, uniform cut}",
     r"pdfkeywords={algorithmic trading; feedback trading; aggregate response; observational equivalence; market "
     r"supervision; disclosure}", 'R7-025'),
    (r"(i): the post-cut budget formula, and (ii)--(iii), for finite populations (",
     r"(i): the post-cut budget formula, and (ii)--(iii), for finite populations, (iii) with $(2K-2)!$ for $(2K-1)!$ "
     r"in the constant (", 'R7-005 T5'),
    (r"(iv), weights of both signs: distinct rates and a threshold that depends on them &",
     r"(iv): $D_{\min} < 1 - \delta$ and bounds on $\kappa_-$ and its first two derivatives near $1$; weights of both "
     r"signs: distinct rates and a threshold that depends on them &", 'R1-009 T5'),
    (r"(i): $a < S$ & from stationary passive records, " + LAW, r"(i): $a < S$ & from stationary passive records, "
     + PART, 'R4-004 7.2'),
    (r"\nolinkurl{Paper1RecordValue.lean}) & for passive records, " + LAW,
     r"\nolinkurl{Paper1RecordValue.lean}) & for passive records, " + PART, 'R4-004 T4 7.5'),
    (r"\texttt{p1\_passive\_taps\_rate}) & " + LAW, r"\texttt{p1\_passive\_taps\_rate}) & " + PART, 'R4-004 T4 6.2'),
    (r"Lean derives that law at fixed impact for finitely many groups,",
     r"Lean derives that law for the causal moving-average solution at fixed impact with finitely many groups,",
     'R2-011 T4'),
    # R5-016 (Table T5 row of Section 8.2)
    (r"uniform cut, Whittle integrand, Pinsker record length & Whittle's formula; Pinsker & the estimates themselves\\",
     r"uniform cut, Whittle integrand, the record length that follows from Pinsker's bound (declarations in "
     r"Table~\ref{tab:newlean}) & Whittle's formula; Pinsker's bound, a premise of the record-length step (proved "
     r"for Corollary~\ref{n:decisionloss}) & the estimates themselves\\", 'R5-016 T5'),
    # R3-007: the declarations of Theorem 5.4(i) and the realization
    (r"(\texttt{p1\_\allowbreak{}eq\_\allowbreak{}realize\_\allowbreak{}D}, \texttt{p1\_\allowbreak{}eq\_\allowbreak{}"
     r"scaled\_\allowbreak{}cohort},",
     r"(\texttt{p1\_\allowbreak{}eq\_\allowbreak{}reduced\_\allowbreak{}form}, \texttt{p1\_\allowbreak{}eq\_\allowbreak{}"
     r"realize\_\allowbreak{}D}, \texttt{p1\_\allowbreak{}eq\_\allowbreak{}realize\_\allowbreak{}dealer}, "
     r"\texttt{p1\_\allowbreak{}eq\_\allowbreak{}scaled\_\allowbreak{}cohort},", 'R3-007'),
    # R4-003
    (r"\texttt{p1\_\allowbreak{}kalman\_\allowbreak{}profit\_\allowbreak{}loss\_\allowbreak{}taylor\_\allowbreak{}cubic\_"
     r"\allowbreak{}bound}) & --- & ---\\",
     r"\texttt{p1\_\allowbreak{}kalman\_\allowbreak{}profit\_\allowbreak{}loss\_\allowbreak{}taylor\_\allowbreak{}cubic\_"
     r"\allowbreak{}bound}) & --- & that $P(r)$ is the stationary forecast-error variance of the filter\\",
     'R4-003 T5'),
    (r"(\nolinkurl{PublicationRevision18.lean}; \nolinkurl{Paper1FragilityAndDesign.lean}, "
     r"\nolinkurl{Paper1QuadratureAndStatisticalClosure.lean}) & ---\\",
     r"(\nolinkurl{PublicationRevision18.lean}; \nolinkurl{Paper1FragilityAndDesign.lean}, "
     r"\nolinkurl{Paper1QuadratureAndStatisticalClosure.lean}) & that $P(r)$ is the stationary forecast-error "
     r"variance of the filter\\", 'R4-003 T4'),
    # R4-006, R5-017: Table T4, Theorem 7.3
    (r"(iii) the bound for finite populations, given the existence of the largest post-cut root of $M_B$ and "
     r"$S_{M_A}(1) \ge s_0$ (",
     r"(iii) the bound for finite populations, with $(2K-2)!$ for $(2K-1)!$ in the constant, given $\Delta\eta$ "
     r"small, the existence of the largest post-cut root of $M_B$ and $S_{M_A}(1) \ge s_0$ (", 'R4-006'),
    (r"& (iii): the bound on the $(2K-1)$th derivative of $g(r)/(z - r)$ (hypothesis) and the existence",
     r"& (i): the two-population example, numerical; (iii): the bound on the $(2K-1)$th derivative of $g(r)/(z - r)$ "
     r"(hypothesis) and the existence", 'R5-017'),
    # R4-007
    (r"(\texttt{decision\_loss\_tv}, \texttt{decision\_loss\_kl}, \texttt{decision\_record\_length}, "
     r"\texttt{decision\_tag\_loss});",
     r"(\texttt{decision\_loss\_tv}, \texttt{decision\_loss\_kl}, \texttt{decision\_record\_length}, "
     r"\texttt{decision\_tag\_loss}; earlier steps, Table~\ref{tab:claims_full} names the final declarations);",
     'R4-007'),
    # R4-008
    (r"& Gaussian KL chain rule; Pinsker's inequality; existence of the Gauss and Gauss--Radau rules\\",
     r"& Gaussian KL chain rule; Pinsker's inequality; existence of the Gauss and Gauss--Radau rules (each "
     r"machine-checked for other rows of Table~\ref{tab:claims_full}, not composed into this theorem in Lean)\\",
     'R4-008'),
    # R4-009
    (r"& the Gaussian testing bound for these declarations; the proposition: none\\",
     r"& the Gaussian testing bound for these declarations; Lemma~\ref{lem:everyK}(i); part~(i) of "
     r"Proposition~\ref{prop:targetK}\\", 'R4-009'),
    # R4-010
    (r"\le 2(|e_1| + r|e_0|)/w$ (\texttt{pilot\_difference}", r"\le 2(|e_1| + r|e_0|)/w$ for $|e_0| \le w/2$ "
     r"(\texttt{pilot\_difference}", 'R4-010'),
    # R7-012
    (r"with probability $1-2(L^2+L)e^{-\ell}$ in the form of the remark after the theorem",
     r"with probability $1-2(L^2+L)e^{-u}$ in the sub-exponential form of Section~\ref{S-app:proofs}", 'R7-012'),
    # R7-015
    (r"for any law of $(v,z)$", r"for any law of $(\bar v,z)$", 'R7-015'),
    # R7-032
    (r"(\texttt{tag\_\allowbreak{}minimax\_\allowbreak{}on}) & none (group-uniform strict-cost uniqueness is "
     r"machine-checked: \nolinkurl{p1_minimax_partial_tags_strict_unique}); compact existence via "
     r"\texttt{minimax\_\allowbreak{}compact\_\allowbreak{}existence}\\",
     r"(\texttt{tag\_\allowbreak{}minimax\_\allowbreak{}on}); group-uniform strict-cost uniqueness "
     r"(\nolinkurl{p1_minimax_partial_tags_strict_unique}); compact existence (\texttt{minimax\_\allowbreak{}compact\_\allowbreak{}existence}) & none\\",
     'R7-032'),
    # R2-004
    (r"& topological Sion minimax over infinite weak*-compact Radon measures, and stationary mixing CLT\\",
     r"& stationary mixing CLT (the Sion minimax step of Theorem~\ref{S-thm:questions}(iv) is machine-checked, "
     r"Table~\ref{tab:claims_full})\\", 'R2-004'),
    # R1-010
    (r"unconditional $F_{DD}>0$ for all $K\ge 1$ and $\sqrt{\lambda_{\mathrm{crit}}-\lambda}$ fold asymptotics (",
     r"unconditional $F_{DD}>0$ for all $K\ge 1$ and the algebraic last step of the "
     r"$\sqrt{\lambda_{\mathrm{crit}}-\lambda}$ fold asymptotics, from its Taylor bounds (", 'R1-010'),
    # R3-002, R7-006: Table T4, Theorem T9.1
    (r"one-date rounding coincidence, the arithmetic of the zero-divergence case (the risk bound and unbounded sample "
     r"complexity are proved on paper), and deterministic $(0,1)$ scalar interval bounds on "
     r"$1 - \alpha^2/(12\sigma^2)$ and $1 - (1-a^2)\alpha^2/(6\sigma^2)$ (",
     r"one-date rounding coincidence; arithmetic identities that credit no part of the theorem (the zero-divergence "
     r"case, and $(0,1)$ bounds on the factors $1 - \Delta_{\mathrm{tick}}^2/(12\sigma^2)$ and "
     r"$1 - (1-a^2)\Delta_{\mathrm{tick}}^2/(6\sigma^2)$ of the remark that is not proved) (", 'R3-002'),
    (r"& the pathwise bound over dates (Lean checks the one-date rounding step,",
     r"& the risk bound and the unbounded sample complexity of~(i); the pathwise bound over dates (Lean checks the "
     r"one-date rounding step; the declaration's name dates from Revision~16 and does not mean closed-loop clearing,",
     'R7-006'),
    (r"(the Sheppard and Whittle expansions and the conditioning loss", r"(the Sheppard expansions and the "
     r"conditioning loss", 'R7-006 b'),
    # R4-002, R6-008, R7-007, R1-014: Theorem T9.1, notation and scope
    (r"Closed-loop tick clearing, in which the rounding error feeds back into the dynamics, is not covered.",
     r"Here $v$ is the whole input sequence (probe and news), common to the two economies together with the "
     r"fundamental path; $h^A$ and $h^B$ are the price responses to it (not the harmonic measure); and $\bar v$ is a "
     r"bound on it (not the asset value of Main Section~\ref{M-sec:sufficiency}). Closed-loop tick clearing, in which "
     r"the rounding error feeds back into the dynamics, is not covered.", 'R4-002'),
    (r"then $\mathcal{Q}(p_t^A) = \mathcal{Q}(p_t^B)$ pathwise, $\KL(P_{\mathcal{Q}}^A \| P_{\mathcal{Q}}^B) = 0$, and "
     r"$N = \infty$.",
     r"then $\mathcal{Q}(p_t^A) = \mathcal{Q}(p_t^B)$ pathwise, $\KL(P_{\mathcal{Q}}^A \| P_{\mathcal{Q}}^B) = 0$, and "
     r"$N = \infty$. The hypothesis needs bounded inputs and excludes Gaussian news and a random-walk fundamental "
     r"with continuous innovations.", 'R1-014'),
    # R4-013: Table T1
    (r"\raggedright Smooth-family lower bounds and forecast comparisons &",
     r"\raggedright Smooth-family lower bounds; forecast comparisons &", 'R4-013 a'),
    (r"\raggedright Derived incidence of price and quantity instruments & \raggedright "
     r"\nolinkurl{instrument_incidence.py}\tabularnewline",
     r"\raggedright Derived incidence of price and quantity instruments & \raggedright "
     r"\nolinkurl{instrument_incidence.py}\tabularnewline" "\n"
     r"\raggedright Do the rates survive real market noise? & \raggedright \nolinkurl{injection_core.py}, "
     r"\nolinkurl{injection_test.py}\tabularnewline" "\n"
     r"\raggedright The exact rate of the uniform cut, and calibration from prices & \raggedright "
     r"\nolinkurl{exact_rate_check.py}, \nolinkurl{raw_return_penalty.py}, \nolinkurl{estimator_as_defined_1205b.py}, "
     r"\nolinkurl{certify_numerics_1202.py}\tabularnewline" "\n"
     r"\raggedright The sample requirement without the Gaussian draw: a post hoc analysis & \raggedright "
     r"\nolinkurl{posthoc_noise_robustness.py}, \nolinkurl{posthoc_noise_registered_days.py}, "
     r"\nolinkurl{posthoc_noise_stationary.py}\tabularnewline" "\n"
     r"\raggedright Audits with fines, and repeated surveillance & \raggedright "
     r"\nolinkurl{enforcement_check.py}\tabularnewline" "\n"
     r"\raggedright Main Section~\ref{M-sec:stakes}: what is at stake & \raggedright \nolinkurl{stakes_table.py}, "
     r"\nolinkurl{stakes_same_activity_1206.py}\tabularnewline", 'R4-013 b'),
    # R4-014: Table T2
    (r"\texttt{class\_\allowbreak{}removal\_\allowbreak{}kernel\_\allowbreak{}did}, \texttt{cda\_\allowbreak{}fifo\_"
     r"\allowbreak{}noncommutative\_\allowbreak{}witness}\tabularnewline",
     r"\texttt{class\_\allowbreak{}removal\_\allowbreak{}kernel\_\allowbreak{}did}\tabularnewline" "\n"
     r"\raggedright Continuous double auctions, latency preemption, and frequent batch auctions & \raggedright "
     r"\texttt{cda\_\allowbreak{}fifo\_\allowbreak{}noncommutative\_\allowbreak{}witness}\tabularnewline", 'R4-014'),
    # R4-015
    (r"Theorem~\ref{S-thm:eqinv} below covers them.", r"Supplement Theorem~\ref{S-thm:eqinv} covers them.", 'R4-015'),
    # R4-017
    (r"and one stylized policy, the quadratic charge, has no exact counterpart.",
     r"and two stylized policies, the uniform cut and the quadratic charge, have no exact counterpart.", 'R4-017'),
    # R4-018
    (r"Its empirical part remains the 2013--2016 calibration and the registered holdout, reported as registered.",
     r"Its market-data results remain those of Table~\ref{tab:prespec}.", 'R4-018'),
    # R4-019
    (r"or the window is still open, and nothing has been analyzed.",
     r"or the window is still open, and no registered statistic has been computed.", 'R4-019'),
    # R4-020
    (r"inconclusive by the registered rule, power about $4\%$ (Table~\ref{S-tab:p1t_all})",
     r"inconclusive by the registered rule (Table~\ref{S-tab:p1t_all}), power about $4\%$ (Main "
     r"Section~\ref{M-sec:taiwan}, post hoc)", 'R4-020'),
    # R4-021
    (r"shifting the measured rate of a unit of activity into a neighboring class's band costs "
     r"$c_0(\Delta\eta)^2(s_k-s_j)^2$ without",
     r"routing a share $z$ of a unit of activity into a neighboring class's band costs "
     r"$c_0(\Delta\eta)^2(s_k-s_j)^2z^2/2$ without", 'R4-021'),
    # R4-023
    (r"(In institutional US equity trails, offshore total-return swaps and net-zero multi-desk pods inside one LEI "
     r"create synthetic routing channels",
     r"(A conjecture we do not test: in institutional US equity trails, offshore total-return swaps and net-zero "
     r"multi-desk pods inside one legal entity may create synthetic routing channels", 'R4-023'),
    # R4-024
    (r"both were read on 5~December 2026.", r"both were read on 5~December 2026. These sources are cited here in full "
     r"and are not repeated in the reference list.", 'R4-024'),
    # R7-024
    (r"\section{Every pre-specified test tied to the model}\label{app:prespec}",
     r"\section{Log of pre-specified tests}\label{app:prespec}", 'R7-024'),
    # R7-027
    (r"and numbers prefixed Main to the main text.",
     r"and numbers prefixed Main to the main text (in the register tables, theorem numbers without S or T are "
     r"main-text numbers).", 'R7-027'),
    # R7-034
    (r"are produced by the scripts below and by the scripts each later section",
     r"are produced by the scripts of Table~\ref{tab:scripts} and by the scripts each later section", 'R7-034 T1'),
    (r"the declarations listed below for its section are the main ones,",
     r"the declarations listed in Table~\ref{tab:decls} for its section are the main ones,", 'R7-034 T2'),
    # R4-016, R6-013, R7: a proposition for what is proved, a conjecture for what is open
    (r"Parts~(i) and~(ii) below hold for a fixed batch on a fixed clearing branch, and their algebra is machine-checked "
     r"(Table~\ref{tab:newlean}). Part~(iii) is the conjecture: that kernel sufficiency survives the stochastic batch "
     r"clocks and continuous-time book dynamics, which we do not model.",
     r"Proposition~\ref{prop:batch_fixed} holds for a fixed batch on a fixed clearing branch, and its algebra is "
     r"machine-checked (Table~\ref{tab:newlean}). Conjecture~\ref{thm:batch_restoration} is the open claim: that "
     r"kernel sufficiency survives the stochastic batch clocks and continuous-time book dynamics, which we do not "
     r"model.", 'R4-016 lead'),
    (r"\begin{conjecture}[Frequent batch auctions restore kernel sufficiency]\label{thm:batch_restoration}" "\n"
     r"Discretize trading",
     r"\begin{proposition}[A fixed batch]\label{prop:batch_fixed}" "\n" r"Discretize trading", 'R4-016 open'),
    (r" Let batch durations follow either a deterministic baseline plus bounded uniform jitter $T_k - T_{k-1} = \tau + "
     r"\tilde{\zeta}_k$ ($\tilde\zeta_k \sim U[0, \tau_{\mathrm{jitter}}]$) or an unbounded exponential clock "
     r"$\mathrm{Exp}(\lambda)$. Then:", r" Then, within one batch:", 'R4-016 clocks'),
    (r"\emph{Uncongested kernel preservation and sniping bounds.}", r"\emph{Uncongested kernel preservation.}",
     'R4-016 title'),
    (r"generate pathwise identical batch net flows and pricing errors. Under an unbounded memoryless clock "
     r"$\mathrm{Exp}(\lambda)$, boundary sniping probability is $1 - e^{-\lambda \Delta_{\mathrm{lat}}} \le \lambda "
     r"\Delta_{\mathrm{lat}}$; under $\tau + U[0, \tau_{\mathrm{jitter}}]$ with $\Delta_{\mathrm{lat}} \le \tau$, the "
     r"probability that a signal arriving uniformly in the batch falls in its last $\Delta_{\mathrm{lat}}$ is at most "
     r"$\Delta_{\mathrm{lat}}/\tau$, whereas conditional on surviving into the closing jitter window "
     r"$[\tau, \tau+\tau_{\mathrm{jitter}}]$, the residual sniping share on entering it is "
     r"$\min(1, \Delta_{\mathrm{lat}}/\tau_{\mathrm{jitter}})$ and rises as the window runs." "\n"
     r"  \item[(iii)] \emph{The conjecture.} With batch durations drawn from either clock and order books that evolve "
     r"in continuous time within each batch, the record of batch clearing prices depends on the trader population "
     r"only through the kernel $k_m = \sum_i w_i r_i^m$, as in Main Theorem~\ref{M-n:suff}, for every population whose "
     r"orders clear on the uncongested branch." "\n"
     r"\end{enumerate}" "\n" r"\end{conjecture}" "\n"
     r"The deterministic call-auction, permutation-invariance, order-splitting, kernel-convolution and clearing-price "
     r"monotonicity claims of~(i) and~(ii) are formalized in Lean~4, and Lean checks that a sniping share "
     r"$\Delta_{\mathrm{lat}}/W$ lies in $[0, 1]$ and decreases strictly in the window length $W$. The probabilities "
     r"under the exponential and uniform clocks in~(ii) are elementary and argued informally; part~(iii) is open.",
     r"generate pathwise identical batch net flows and pricing errors." "\n"
     r"\end{enumerate}" "\n" r"\end{proposition}" "\n"
     r"The deterministic call-auction, permutation-invariance, order-splitting, kernel-convolution and clearing-price "
     r"monotonicity claims of Proposition~\ref{prop:batch_fixed} are formalized in Lean~4." "\n\n"
     r"\begin{conjecture}[Frequent batch auctions restore kernel sufficiency]\label{thm:batch_restoration}" "\n"
     r"Let batch durations follow either a deterministic baseline plus bounded uniform jitter, $T_k - T_{k-1} = \tau + "
     r"\tilde{\zeta}_k$ with $\tilde\zeta_k \sim U[0, \tau_{\mathrm{jitter}}]$, or an exponential clock with rate "
     r"$\lambda_c$, and let order books evolve in continuous time within each batch. Then the record of batch "
     r"clearing prices depends on the trader population only through the kernel $k_m = \sum_i w_i r_i^m$, as in Main "
     r"Theorem~\ref{M-n:suff}, for every population whose orders clear on the uncongested branch." "\n"
     r"\end{conjecture}" "\n"
     r"\emph{Sniping under the two clocks (argued informally, not part of either statement).} Let "
     r"$\Delta_{\mathrm{lat}} > 0$ be a latency advantage, such as $\ell_2 - \ell_1$. Under the exponential clock the "
     r"probability that a batch closes within $\Delta_{\mathrm{lat}}$ is $1 - e^{-\lambda_c \Delta_{\mathrm{lat}}} \le "
     r"\lambda_c \Delta_{\mathrm{lat}}$. Under the jittered clock with $\Delta_{\mathrm{lat}} \le \tau$, the probability "
     r"that a signal arriving uniformly in the batch falls in its last $\Delta_{\mathrm{lat}}$ is at most "
     r"$\Delta_{\mathrm{lat}}/\tau$; conditional on surviving into the closing jitter window, the residual sniping "
     r"share on entering it is $\min(1, \Delta_{\mathrm{lat}}/\tau_{\mathrm{jitter}})$ and rises as the window runs. "
     r"Lean checks only that a share $\Delta_{\mathrm{lat}}/W$ lies in $[0, 1]$ and decreases strictly in the window "
     r"length $W$.", 'R4-016 split'),
    (r"Conjecture~\ref{thm:batch_restoration}, parts (i)--(ii) &", r"Proposition~\ref{prop:batch_fixed} &",
     'R4-016 T4'),
]


def _cutoff_symbol(t):
    """R2-007: the cutoff of Proposition 7.2(iii) is r_cut in its proof too."""
    a = t.index(r'with $r_c = \hat r + (1 + x_K)')
    b = t.index(r'\end{proof}', a)
    s = t[a:b]
    n = len(re.findall(r'\\hat r(?![_a-zA-Z])', s))
    if n != 5:
        raise SystemExit(f'panel13_1206 [R2-007]: expected 5 cutoffs, found {n}')
    STATS['supp R2-007'] = n
    return t[:a] + re.sub(r'\\hat r(?![_a-zA-Z])', lambda m: r'r_{\mathrm{cut}}', s) + t[b:]


def _top_level_semicolons(cell):
    """Positions of '; ' outside parentheses, braces and mathematics."""
    out, depth, math = [], 0, False
    for i, ch in enumerate(cell):
        if ch == '$' and (i == 0 or cell[i - 1] != '\\'):
            math = not math
        elif not math and ch in '({':
            depth += 1
        elif not math and ch in ')}':
            depth -= 1
        elif ch == ';' and depth == 0 and not math and cell[i + 1:i + 2] == ' ':
            out.append(i)
    return out


def _split_long_rows(t, limit=1300):
    """R7-016: a longtable row cannot break across pages, so the longest rows of the claims register left pages
    mostly blank. Each row whose Lean cell is longer than `limit` is split in two at the top-level '; ' nearest its
    middle; the second row is marked (cont.) and its last two cells point back."""
    a = t.index(r'\label{tab:claims_full}')
    b = t.index(r'\end{longtable}', a)
    rows = t[a:b].split('\\\\\n')
    out, n = [], 0
    for row in rows:
        cells = row.split(' & ')
        head = cells[0].strip()
        if (len(cells) == 4 and len(cells[1]) > limit and '(cont.)' not in head
                and head.startswith(('Thm.', 'Prop.', 'Cor.', 'Lemma'))):
            cuts = _top_level_semicolons(cells[1])
            mid = len(cells[1]) / 2
            cuts = [c for c in cuts if 0.25 * len(cells[1]) < c < 0.75 * len(cells[1])]
            if cuts:
                c = min(cuts, key=lambda k: abs(k - mid))
                first, second = cells[1][:c], cells[1][c + 2:]
                out.append(' & '.join([cells[0], first, cells[2], cells[3]]))
                out.append(' & '.join([head + ' (cont.)', second, 'as above', 'as above']))
                n += 1
                continue
        out.append(row)
    if n < 6:
        raise SystemExit(f'panel13_1206 [R7-016]: expected at least 6 long rows to split, split {n}')
    STATS['tech R7-016 rows split'] = n
    return t[:a] + '\\\\\n'.join(out) + t[b:]


def main_text(t):
    import panel6_1205
    t = _apply(_apply(t, MAIN, 'main'), MAIN_FIT, 'main')
    return panel6_1205._add_main_refs(t, MAIN_REFS)


def supplement(t):
    t = _apply(_apply(_apply(t, SUPP, 'supp'), COMMON, 'supp'), SUPP_REG, 'supp')
    t = _cutoff_symbol(t)
    # R7-023: where the works missing from this list are
    return _r(t, r'\end{thebibliography}' '\n' r'\end{document}',
              r'\end{thebibliography}' '\n\n'
              r"\noindent{\footnotesize Works cited in this supplement and not listed above are in the main text's "
              r'reference list.}' '\n' r'\end{document}', 'supp R7-023')


def technical(t):
    return _split_long_rows(_apply(_apply(t, COMMON, 'tech'), TECH, 'tech'))


def apply(main, supp, tech):
    return main_text(main), supplement(supp), technical(tech)
