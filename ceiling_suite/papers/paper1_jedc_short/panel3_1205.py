"""Third revision pass after the blind panel of 5 December 2026: the minor defects of round 2.

AI review passes, not independent review; the reports are in the git-ignored BLIND_PANEL_REVIEW_ROUND2.md. Applied by
master_1204.apply after panel2_1205.apply and before signoff_1204.apply. Every replacement is counted; a count that
differs from the one expected stops the build. Edits that plan tests pin to a module's text were made in that module
(returns_table_1204.new_d; the "What is machine-checked" paragraphs of lucas, aggregation, enforcement and hetimpact;
spelling in enforcement, hetimpact, noise_posthoc, status and thm74_audit).
"""
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
THEORY = HERE.parents[1] / 'p1_theory'
STATS = {}


def _r(t, old, new, who, n=1):
    c = t.count(old)
    if c != n:
        raise SystemExit(f'panel3_1205 [{who}]: expected {n} of {old[:90]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t.replace(old, new)


def _apply(t, edits, doc):
    for e in edits:
        old, new, who = e[:3]
        n = e[3] if len(e) > 3 else 1
        t = _r(t, old, new, f'{doc} {who}', n)
    return t


# ------------------------------------------------------------------------------------------------ spelling ---------
SPELLING = [(r'\bcentred\b', 'centered'), (r'\banalysed\b', 'analyzed'), (r'\bbehaviours\b', 'behaviors'),
            (r'\bbehaviour\b', 'behavior'), (r'\bneighbourhood\b', 'neighborhood'), (r'\bneighbouring\b', 'neighboring'),
            (r'\bneighbours\b', 'neighbors'), (r'\bneighbour\b', 'neighbor'), (r'\blabelled\b', 'labeled'),
            (r'\brelabelling\b', 'relabeling'), (r'\bmodelled\b', 'modeled'), (r'\b(closed|unit|slit) disc\b', r'\1 disk')]


def us_spelling(t):
    """R5-025: US spelling throughout (centered, analyzed, behavior, neighbor, labeled, modeled, disk)."""
    for a, b in SPELLING:
        t = re.sub(a, b, t)
    return t


# ------------------------------------------------------------------------------------------------ main text --------
ABSTRACT_OLD_START = r"A supervisor can measure how strongly a market feeds back on its own prices long before it can say which traders produce the feedback. We ask"
ABSTRACT = (
    r"A supervisor can measure how strongly a market feeds back on its own prices long before it can say which traders "
    r"produce the feedback. For trading algorithms whose order flow responds to a filtered pricing error, every public "
    r"outcome, in a linear market and in a stationary equilibrium with inventory-averse dealers, depends on the "
    r"algorithms only through their aggregate feedback kernel. With persistence, impact and a memory bound known, one "
    r"passive pricing-error record shows whether a uniform cut in feedback trading meets a stability ceiling, at a rate "
    r"free of how similar the traders are; deciding whether halting one of $K$ classes does can take of order "
    r"$(\Delta\eta)^{-(4K-2)}$ observations when their memories lie within $\Delta\eta$ of a common center. Verified "
    r"class records or a pilot remove this penalty, but relabeling erodes class records unless false labels are fined. "
    r"When dealer impact responds, the uniform cut lowers feedback in the principal equilibrium but can raise it at a "
    r"lower root, and its effect is learned at a slower rate whose exponent we characterize; given the dealer "
    r"primitives, returns alone attain that rate, but in our calibration they carry thousands of times less "
    r"information than pricing errors. Formal versions of most parts of the main theorems are machine-checked in "
    r"Lean~4; the supplement lists the exceptions.")


def _abstract(t):
    """R5-036 (length), R3-015 (flow, not position, responds to the signal), R1-012 (most parts are machine-checked)."""
    i = t.index(r'\begin{abstract}')
    j = t.index(r'\end{abstract}')
    body = t[i:j]
    k = body.index(ABSTRACT_OLD_START)
    STATS['main abstract'] = 1
    return t[:i] + body[:k] + ABSTRACT + '\n\n' + t[j:]


MAIN = [
    # R1-003
    (r"once $T \ge C\epsilon^{-2}\beta^{-1}\log^2(1/\epsilon)$.",
     r"once $T \ge C\epsilon^{-2}\beta^{-1}\{1 + \log(1/\epsilon)\}^2$.", 'R1-003 7.1(i)'),
    (r"$C$ is of order $\mathfrak{m}^{-4}$ in the stability margin.",
     r"$C$ is of order $\mathfrak{m}^{-4}$ in the stability margin, up to a factor $\log^2(1/\mathfrak{m})$.",
     'R1-003 6.2'),
    # R1-001, R3-008
    (r"With the primitives of the realization in Section~\ref{S-sec:eqcut}, both equilibrium roots satisfy part~(iv) "
     r"numerically; the proof covers a root common to the two economies, which in that realization is the lower root; at "
     r"the principal root their roots differ slightly, and there the bound is supported numerically.",
     r"The proof covers a root common to the two economies, which in the realization of Section~\ref{S-sec:eqcut} is "
     r"the lower root; Proposition~\ref{S-prop:principalbarrier} gives the same order at the two principal roots "
     r"whenever $\partial_D F$ is bounded below there ($0.29$ and $0.28$ in that realization).", 'R1-001 5.4'),
    # R1-004
    (r"As feedback is scaled up, the largest root disappears in a fold at a finite feedback scale "
     r"$\lambda_{\mathrm{crit}}$,",
     r"As feedback is scaled up, the largest root disappears in a fold at a finite feedback scale, at most "
     r"$\lambda_{\mathrm{crit}}$ and equal to it when that fold is the only one,", 'R1-004 which equilibrium'),
    # R1-007
    (r"Theorem~\ref{n:pilot}(i)--(iii) follow from Theorem~\ref{n:cost}(iii); part~(iv), the correction in the dealer "
     r"equilibrium, does not.",
     r"In Theorem~\ref{n:pilot}, part~(i) is the lower bound of Proposition~\ref{n:target}(ii)--(iii), part~(ii) a "
     r"parametric estimate of a tap sum, and part~(iii) follows from Theorem~\ref{n:cost}(iii); part~(iv), the "
     r"correction in the dealer equilibrium, does not.", 'R1-007 2.3'),
    # R1-008
    (r"$T$ is the passive record length below which no test tells the two economies apart with both errors at most "
     r"$1/4$ (Whittle divergence rate and Pinsker's inequality).",
     r"$T$ is the asymptotic (rate-based) record length $1/(2I)$, with $I$ the Whittle divergence rate between the two "
     r"economies; by Pinsker's inequality, a record with divergence $TI$ below $1/2$ cannot tell them apart with both "
     r"errors at most $1/4$.", 'R1-008 Table 5'),
    (r"Telling the economies apart from one passive record needs at least $7.2 \times 10^{8}$ observations",
     r"At the asymptotic divergence rate, telling the economies apart from one passive record needs about "
     r"$7.2 \times 10^{8}$ observations", 'R1-008 8.1'),
    # R1-011, R5-015
    (r"with probability at least $1 - \beta$ and for $T \ge T_0$,",
     r"with probability at least $1 - \beta$ and for $T \ge T_0$, where $T_0$, like the constants, depends only on the "
     r"quantities named after part~(iii),", 'R5-015 T0'),
    (r"The constants in~(i) and~(iii) depend on $\theta$ and the bounds and primitives listed in "
     r"Theorem~\ref{n:eqcut}(iv).",
     r"The constants in~(i) and~(iii) depend on $\theta$ and the bounds and primitives listed in "
     r"Theorem~\ref{n:eqcut}(iv); these bounds also keep the innovation variance of the price record, "
     r"$\{\kappa_-(D)/D\}^2\sigma_\xi^2$, in a fixed band.", 'R1-011 7.4'),
    # R2-005
    (r"Batenkov et al.\ (2021) the analogous rate for super-resolution of point sources,",
     r"Batenkov et al.\ (2021) the analogous rate for super-resolution of point sources, Katz et al.\ (2023) the "
     r"matching upper bound for Prony's method with clustered exponents, which Theorem~\ref{n:cost}(iii) transfers,",
     'R2-005'),
    # R2-008
    (r"(DeMarzo et al., 1998) are the closest models of monitoring,",
     r"(DeMarzo et al., 1998) and size-dependent penalties in a Kyle market (Carr\'e et al., 2022) are the closest "
     r"models of monitoring (in Theorem~\ref{n:crowding} the supervisor sees prices only, and evasion moves memory, not "
     r"size),", 'R2-008'),
    # R2-009
    (r"This is Proposition~\ref{S-thm:instruments}(i), (iii) and~(iv), proved in",
     r"Parts~(ii)--(iii) apply the method of Cai and Low (2011) for non-smooth functionals. This is Proposition~\ref{S-thm:instruments}(i), (iii) and~(iv), proved in",
     'R2-009'),
    # R2-011
    (r"Feedback traders are central to models of destabilizing speculation and of return autocorrelation (De Long et al., "
     r"1990; Cutler et al., 1990; Sentana and Wadhwani, 1992).",
     r"Feedback traders are central to models of destabilizing speculation and of return autocorrelation (De Long et al., "
     r"1990; Cutler et al., 1990; Sentana and Wadhwani, 1992). The fold of our dealer equilibrium "
     r"(Theorem~\ref{S-thm:fragility}) is a linear counterpart of liquidity spirals (Brunnermeier and Pedersen, "
     r"2009).", 'R2-011'),
    # R2-016
    (r"We combine the results of this section into one statement, made inside a single experiment.",
     r"Theorem~\ref{n:separation} collects results proved in the rest of the paper into one statement, made inside a "
     r"single experiment; it is a summary, and its parts carry their sources.", 'R2-016'),
    # R2-018
    (r"Germany's High-Frequency Trading Act requires algorithmically generated orders to be tagged with the algorithm that "
     r"produced them (Coombs, 2016), a class record in the sense of Section~\ref{sec:supervision}.",
     r"Germany's High-Frequency Trading Act requires algorithmically generated orders to be tagged with the algorithm that "
     r"produced them (Coombs, 2016), a class record in the sense of Section~\ref{sec:supervision}; EU venues keep order "
     r"records naming the algorithm responsible for the investment decision (Commission Delegated Regulation (EU) "
     r"2017/580), and the SEC's large-trader identifiers (Rule~13h-1; Securities and Exchange Commission, 2011) are "
     r"owner-linked records.", 'R2-018'),
    # R2-019, R5-034
    (r"\emph{European Physical Journal B} 86(10), doi:10.1140/epjb/e2013-40107-3.",
     r"\emph{European Physical Journal B} 86(10), 442.", 'R2-019 Hardiman'),
    (r"Kukacka, J., Barunik, J., 2017.", r"Kuka\v{c}ka, J., Barun\'{\i}k, J., 2017.", 'R5-034 Kukacka ref'),
    (r"and Kukacka and Barunik (2017) estimate", r"and Kuka\v{c}ka and Barun\'{\i}k (2017) estimate", 'R5-034 Kukacka'),
    (r"Khatiwada, S., 2026d. Observationally equivalent algorithms: Full working paper with all supplementary results. "
     r"Working paper.",
     r"Khatiwada, S., 2026d. Observationally equivalent algorithms: Full working paper with all supplementary results. "
     r"Working paper, 21 November 2026.", 'R5-034 2026d date'),
    # R3-004
    (r"Near a lower root where $\partial_D F < 0$, a small uniform cut raises the budget, so the default needs the market "
     r"to sit on the principal equilibrium.",
     r"Near a lower root where $\partial_D F < 0$, a small uniform cut raises the budget, so the default needs the market "
     r"to sit on the principal equilibrium; we give no test, from prices, of which root a market is on.", 'R3-004'),
    # R3-006
    (r"They know the kernel, which prices reveal only slowly; we do not derive the equilibrium when dealers must estimate "
     r"the kernel.",
     r"They know the kernel, which prices reveal only slowly; we do not derive the equilibrium when dealers must estimate "
     r"the kernel. After a cut dealers need $S_M$ at the post-cut root, which a record reveals only at the rate of "
     r"Theorem~\ref{n:exactrate}, so Theorem~\ref{n:eqcut} compares equilibria once dealers have learned it.", 'R3-006'),
    # R3-007
    (r"Prices tell a supervisor how much feedback a market carries, not who carries it.",
     r"Prices tell a supervisor how strong a market's aggregate feedback loop is, not who carries it.", 'R3-007'),
    # R3-010
    (r"Against a fixed untagged test, a high-stakes algorithm crowds toward its neighbor's memory and drives the "
     r"supervisor's information to zero,",
     r"Against a fixed untagged test, a high-stakes algorithm crowds toward its neighbor's memory and drives the "
     r"supervisor's information to zero (at a fixed weight its contribution $w/(1 - r)$ to the budget rises if the "
     r"neighbor's memory is longer),", 'R3-010'),
    # R3-011
    (r"Proposition~\ref{S-prop:natural_exp} gives the cross-sectional design for a class ban.",
     r"Proposition~\ref{S-prop:natural_exp} gives the cross-sectional design for a class ban; a class banned in treated "
     r"securities may shift its flow to the controls, which biases that comparison toward zero.", 'R3-011'),
    # R3-012
    (r"When $S \ge 1$, no stationary equilibrium exists and inventory variance diverges.",
     r"When $S \ge 1$ the loop~\eqref{eq:baseline} has no stationary solution; in the dealer equilibrium this case "
     r"does not arise, and fragility is a fold (Theorem~\ref{S-thm:fragility}).", 'R3-012'),
    # R3-013
    (r"If the dealer primitives are estimated, Theorem~\ref{n:eqcut}(iv) holds given them, and its error must be "
     r"combined with theirs; we do not state the combined rate.",
     r"If the dealer primitives are estimated, Theorem~\ref{n:eqcut}(iv) holds given them, and its error must be "
     r"combined with theirs; we do not state the combined rate. The price record cannot separate $\bar a$ from a "
     r"zero-memory group without a lower bound on memory rates (Theorem~\ref{S-thm:merged}(i); under such a bound "
     r"Corollary~\ref{S-cor:unknown_primitives} separates them in the reset model).", 'R3-013'),
    # R3-014
    (r"Table~\ref{tab:taiwan} therefore illustrates the \emph{relative} identification gap",
     r"Since $x_t$ is a filtered price, not a pricing error against a measured fundamental (a fund's net asset value, a "
     r"futures--spot basis), this budget is not the theory's supervisory object; testing that object needs such a "
     r"fundamental, which our data lack. With same-day timing ($d = 0$) feedback contributes $0.0032$ (foreign "
     r"$0.0023$, information ratio $3.5 \times 10^{5}$; Section~\ref{S-app:barrier}). "
     r"Table~\ref{tab:taiwan} therefore illustrates the \emph{relative} identification gap", 'R3-014 R4-013'),
    # R3-015 (introduction)
    (r"The flow, not the holding, responds to the signal;", r"The flow, not the holding, responds to the signal, so the "
     r"results cover algorithms trading at minute-to-day horizons on filtered mispricing, not position-targeting "
     r"rules;", 'R3-015 R2-017'),
    # R4-004, R4-016
    (r"The return cells rest on 20 records each and carry no interval.",
     r"The return cells rest on 20 records each; their distribution-free $95\%$ interval for the median (6th to 15th "
     r"smallest error) is unbounded above up to $8$ million, where over a quarter of records have no root. A run with "
     r"200 records per length gives $0.124$ $[0.082, 0.300]$ at $500{,}000$ and $0.039$ $[0.028, 0.071]$ at $32$ "
     r"million; the short-record cells are numerically unstable (Section~\ref{S-sec:exactrate}). Realization: "
     r"$\bar a = 0.4$, $A = 0.188$, $\sigma_F^2 = 1$, $\sigma_\xi^2 = 0.25$, two groups around $r_c = 0.6$, cut "
     r"$\theta = 0.5$.", 'R4-004 Table 4'),
    # R4-011
    (r"Two semi-synthetic noise-injection checks also pass.",
     r"One pre-specified semi-synthetic noise-injection test (two hypotheses) passes, and a third, descriptive "
     r"hypothesis holds.", 'R4-011'),
    # R4-012
    (r"so the price persistence in Table~\ref{tab:taiwan} is largely a property of the filter.",
     r"and the same estimator on $20$ simulated random-walk panels without feedback gives $\sum_j \hat a_j = 0.9728$ on "
     r"average, so the price persistence in Table~\ref{tab:taiwan} is largely a property of the filter; the KPSS test "
     r"rejects stationarity of $x_t$ for $33\%$ of the stocks (Section~\ref{T-app:stationarity}).", 'R4-012'),
    # R4-015
    (r"with later amendments; Section~\ref{S-sec:p1t})",
     r"with later amendments, one of which, made after the outcome was known, moved the test out of the abstract; "
     r"Section~\ref{S-sec:p1t})", 'R4-015'),
    # R5-009
    (r"$\log P_t - \hat\beta \log\mathrm{TAIEX}_t$", r"$\log P_t - \hat\beta_{\mathrm{I}} \log\mathrm{TAIEX}_t$",
     'R5-009 index loading'),
    (r"$\hat\beta_{F,1} = -1.235$", r"$\hat\beta^{\mathrm{DL}}_{F,1} = -1.235$", 'R5-009 lag'),
    # R5-010
    (r"and $u_c$ is a class's flow or budget contribution as labeled.",
     r"$u_{c,t}$ is a class's flow, and $S_c$ its budget contribution, so that $S = \sum_j a_j + \sum_c S_c$.",
     'R5-010 text'),
    (r"Budget contribution $u_c = \kappa w_c / (1 - r_c)$", r"Budget contribution $S_c = \kappa w_c / (1 - r_c)$",
     'R5-010 table'),
    # R5-012
    (r"A dealer sets prices $P_t(\mathcal{H}_{t-1}, Y_t)$", r"A dealer sets prices $\mathcal{P}_t(\mathcal{H}_{t-1}, Y_t)$",
     'R5-012'),
    # R5-013
    (r"one passive pricing-error record of length $n$, with $a$ known, gives the budget reduction with error "
     r"$O_P(n^{-1/2})$,",
     r"one passive pricing-error record of length $T_{\mathrm{rec}}$, with $a$ known, gives the budget reduction with "
     r"error $O_P(T_{\mathrm{rec}}^{-1/2})$,", 'R5-013 7.8'),
    (r"Let $\hat\theta \in \R^L$ be the least-squares coefficients of $x_t - a x_{t-1}$ on $(x_{t-1}, \dots, x_{t-L})$, "
     r"$\hat k = \hat\theta / \kappa$ and $\hat S = a + \sum_{j < L} \hat\theta_j$.",
     r"Let $\kappa\hat k \in \R^L$ be the least-squares coefficients of $x_t - a x_{t-1}$ on $(x_{t-1}, \dots, "
     r"x_{t-L})$, and $\hat S = a + \kappa\sum_{j < L} \hat k_j$.", 'R5-013 6.2'),
    (r"with an expected fine $\pi$ it tends to $V_A\min\{1, \pi/b_{\mathcal{H}}\}$",
     r"with an expected fine $\pi_F$ it tends to $V_A\min\{1, \pi_F/b_{\mathcal{H}}\}$", 'R5-013 fine'),
    # R5-015
    (r"in an annulus it is Hadamard's three-circles theorem, whose exponent is our truncation exponent $\gamma$.",
     r"in an annulus it is Hadamard's three-circles theorem, whose exponent is our truncation exponent $\gamma$ "
     r"($\gamma(z) = \log(z/\bar r)/\log(1/\bar r)$, Section~\ref{sec:eqcutsec}).", 'R5-015 gamma'),
    (r"Fix the dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2)$ with $\Lambda_0 > 0$ and a positive population "
     r"($w_i > 0$) with memory rates at most $\bar r \in (0, 1)$.",
     r"Fix the dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2)$ with $\Lambda_0 > 0$, a positive population "
     r"($w_i > 0$) with memory rates at most $\bar r \in (0, 1)$, and a probability level $\beta \in (0, 1/3)$.",
     'R5-015 7.3 beta'),
    # R5-016
    (r"where $\Delta = 0.01$ is the half-spacing", r"where $\Delta\eta = 0.01$ is the half-spacing", 'R5-016 intro 1'),
    (r"differs by order $\Delta^2$, where", r"differs by order $(\Delta\eta)^2$, where", 'R5-016 intro 2'),
    (r"Detecting the difference takes of order $\Delta^{-4}$ noisy observations.",
     r"Detecting the difference takes of order $(\Delta\eta)^{-4}$ noisy observations.", 'R5-016 intro 3'),
    (r"differ at order $\Delta^3$ and need of order $\Delta^{-6}$ observations.",
     r"differ at order $(\Delta\eta)^3$ and need of order $(\Delta\eta)^{-6}$ observations.", 'R5-016 intro 4'),
    (r"the requirement is $\Delta^{-(4K-2)}$.", r"the requirement is $(\Delta\eta)^{-(4K-2)}$.", 'R5-016 intro 5'),
    (r"Panel~B fixes $\Delta = 0.05$", r"Panel~B fixes $\Delta\eta = 0.05$", 'R5-016 fig 1'),
    (r"coincide to $O(\Delta^3)$.", r"coincide to $O((\Delta\eta)^3)$.", 'R5-016 fig 1b'),
    (r"The rate $\Delta^{-(4K-2)}$ is the known", r"The rate $(\Delta\eta)^{-(4K-2)}$ is the known", 'R5-016 p4'),
    (r"The $\Delta^{-(4K-2)}$ rate of Theorem", r"The $(\Delta\eta)^{-(4K-2)}$ rate of Theorem", 'R5-016 p7'),
    (r"$W = 0.2$, $\Delta = 0.05$), with the impact", r"$W = 0.2$, $\Delta\eta = 0.05$), with the impact",
     'R5-016 Table 5'),
    (r"rescaled by $1 + O(\Delta^3)$", r"rescaled by $1 + O((\Delta\eta)^3)$", 'R5-016 Table 5b'),
    # R5-018
    (r"which coincided with the COVID-19 sell-off ($0.0319$ and $0.0421$).",
     r"which coincided with the COVID-19 sell-off ($0.0319$ and $0.0421$), and the reverse-causality check of the masked "
     r"sample ($-0.0083$). Dark blue marks the pooled registered estimate, light blue its annual subsamples, grey the "
     r"registered reverse-causality check, and orange the post hoc rows.", 'R5-018'),
    # R5-017: Figure 2 is drawn at the full text width with 8-point labels
    (r"\includegraphics[width=.80\linewidth]{fig_twse_sensitivity.pdf}",
     r"\includegraphics[width=\linewidth]{fig_twse_sensitivity.pdf}", 'R5-017 fig 2'),
    # R5-022
    (r"The price-only benchmark is the position of a supervisor with no record of flow by owner, as behind cross-border "
     r"omnibus accounts or in off-exchange pools that no consolidated trail covers; on decentralized exchanges every "
     r"trade carries an address that its owner can replace cheaply, as one owner can relabel sub-accounts, the case of "
     r"tags with a low relabeling cost (Section~\ref{sec:realinstruments}).",
     r"The price-only benchmark is the position of a supervisor with no record of flow by owner (Section~"
     r"\ref{sec:realinstruments} maps it to omnibus accounts, off-exchange pools, decentralized exchanges and "
     r"sub-accounts).", 'R5-022'),
    # R5-023
    (r"proprietary accounts (dealers' own account, \texttt{DealerOwn} in the exchange's data, $\hat w = +0.00295$)",
     r"proprietary accounts (the dealers' proprietary-account series, $\hat w = +0.00295$)",
     'R5-023 DealerOwn'),
    # R5-024
    (r"SEC Rule~613 required", r"Securities and Exchange Commission (SEC) Rule~613 required", 'R5-024 SEC'),
    (r"$\log P_t - \hat\beta_{\mathrm{I}} \log\mathrm{TAIEX}_t$ minus its trailing 60-day mean,",
     r"$\log P_t - \hat\beta_{\mathrm{I}} \log\mathrm{TAIEX}_t$ minus its trailing 60-day mean (TAIEX is the Taiwan "
     r"capitalization-weighted stock index),", 'R5-024 TAIEX'),
    (r"Panel~A: foreign proportional MSE gain $\bar R^2_{\mathrm{OOS}}$ with $95\%$ block-20 intervals.",
     r"Panel~A: foreign proportional gain in out-of-sample (OOS) mean squared error (MSE), $\bar R^2_{\mathrm{OOS}}$, "
     r"with $95\%$ block-20 intervals.", 'R5-024 MSE'),
    (r"estimated persistence $\hat{r}_c$ ($95\%$ CI)", r"estimated persistence $\hat{r}_c$ ($95\%$ confidence interval)",
     'R5-024 CI'),
    (r"the CFTC's weekly Commitments of Traders", r"the Commodity Futures Trading Commission's (CFTC) weekly "
     r"Commitments of Traders", 'R5-024 CFTC'),
    (r"FINRA members have reported Treasury cash transactions to TRACE since July 2017",
     r"Members of the Financial Industry Regulatory Authority (FINRA) have reported Treasury cash transactions to its "
     r"Trade Reporting and Compliance Engine (TRACE) since July 2017", 'R5-024 FINRA TRACE'),
    # R5-028 (named copy; the anonymous copy replaces the whole paragraph)
    (r"All four are unpublished working papers, and none is under consideration at a journal or conference.",
     r"All four are unpublished working papers, and none is under consideration at a journal or conference. Results of "
     r"Section~\ref{S-app:questions} also appear in the first author's doctoral thesis (in preparation).", 'R5-028'),
    # R2-015
    (r"it is cited once, for a fact no result here uses.", r"no result here uses or cites it.", 'R2-015 main'),
]

# R5-014: Table 3 without the unused harm symbol and with the symbols the main text uses
NOTATION_OLD = (r"$\theta_{\mathcal{B}}, \theta_{\mathcal{H}}, c_{\mathrm{R}}, \alpha_{\mathcal{H}}$ & Retention rates "
                r"for benign ($\mathcal{B}$) and harmful ($\mathcal{H}$) labels, relabeling cost $c_{\mathrm{R}}$, harm "
                r"$\alpha_{\mathcal{H}} = -n_{\mathcal{H}}$ \\")
NOTATION_NEW = (
    r"$\theta_{\mathcal{B}}, \theta_{\mathcal{H}}, c_{\mathrm{R}}$ & Retention rates for benign ($\mathcal{B}$) and "
    r"harmful ($\mathcal{H}$) labels, relabeling cost \\" + "\n"
    r"$\chi, n_{\mathcal{H}}, n_{\mathcal{B}}, b_{\mathcal{H}}, V_C, V_A$ & Harmful share, net social values, harmful "
    r"traders' private gain; welfare gains of tags and of an audit trail \\" + "\n"
    r"$k_m, D, D_\theta, h, \gamma$ & Kernel taps; dealer root before and after a cut; rate exponents "
    r"(Section~\ref{sec:eqcutsec}) \\" + "\n"
    r"$T, L, \beta$ & Record length, autoregression order, probability level \\")
DELTA_ROW_OLD = (r"$\Delta\eta$, $\Delta$ & Half-width of the interval of memory rates around center $r_c$; examples and "
                 r"figures write $\Delta$, as does Section~\ref{sec:cost} for a type parameter \\")
DELTA_ROW_NEW = r"$\Delta\eta$ & Half-width of the interval of memory rates around center $r_c$ \\"


def _desk_beta(t):
    """R5-009 and R5-013 inside Section 7.8: the desk's belief parameter is beta_d and its turnover is calligraphic T,
    so that beta stays the probability level and T the record length."""
    i = t.index(r'\subsection{Charges, taxes and caps}')
    j = t.index(r'This is Proposition~\ref{S-thm:instruments}', i)
    if r'Parts~(ii)--(iii) apply the method of Cai' in t[i:j]:
        j = t.index(r'Parts~(ii)--(iii) apply the method of Cai', i)
    s = t[i:j]
    n_b = len(re.findall(r'\\beta(?![_A-Za-z{^])', s))
    s = re.sub(r'\\beta(?![_A-Za-z{^])', r'\\beta_{\\mathrm{d}}', s)
    for old, new in ((r"(\beta_{\mathrm{d}} V - \tau T)q", r"(\beta_{\mathrm{d}} V - \tau \mathcal{T})q"),
                     (r"subject to $qT \le c$", r"subject to $q\mathcal{T} \le c$"),
                     (r"$T = \sqrt{2D/\pi}$", r"$\mathcal{T} = \sqrt{2D/\pi}$"),
                     (r"$V$, $D$ and $T$ are local", r"$V$, $D$ and $\mathcal{T}$ are local"),
                     (r"If $\beta_{\mathrm{d}} V - \tau T$ changes", r"If $\beta_{\mathrm{d}} V - \tau \mathcal{T}$ changes")):
        s = _r(s, old, new, 'main R5-013 turnover')
    if n_b != 3:
        raise SystemExit(f'panel3_1205 [main R5-009 desk beta]: {n_b} occurrences, 3 expected')
    STATS['main R5-009 desk beta'] = n_b
    return t[:i] + s + t[j:]


def _heading_case(t):
    """R5-037: sentence case for the main section headings, as in the subsections and the supplement."""
    for old, new in ((r'\section{Related Literature}', r'\section{Related literature}'),
                     (r'\section{Model and Notation}', r'\section{Model and notation}'),
                     (r'\section{What Prices Reveal: Kernel Sufficiency and Identification}',
                      r'\section{What prices reveal: kernel sufficiency and identification}'),
                     (r'\section{What Prices Reveal in Equilibrium}', r'\section{What prices reveal in equilibrium}'),
                     (r'\section{What Composition Costs}', r'\section{What composition costs}'),
                     (r'\section{What Supervisors Need}', r'\section{What supervisors need}'),
                     (r'\section{Scope and Conclusion}', r'\section{Scope and conclusion}')):
        t = _r(t, old, new, 'main R5-037 headings')
    return t


MAIN_REFS = [
    (r"\item Celov, ", r"\item Carr\'e, S., Collin-Dufresne, P., Gabriel, F., 2022. Insider trading with penalties. "
     r"\emph{Journal of Economic Theory} 203, 105461." + "\n\n" + r"\item Celov, ", 'ref Carre'),
    (r"\item Calvano, ", r"\item Cai, T.T., Low, M.G., 2011. Testing composite hypotheses, Hermite polynomials and optimal "
     r"estimation of a nonsmooth functional. \emph{Annals of Statistics} 39(2), 1012--1041." + "\n\n" + r"\item Calvano, ",
     'ref Cai Low'),
    (r"\item Khandani, ", r"\item Katz, R., Diab, N., Batenkov, D., 2023. On the accuracy of Prony's method for recovery of "
     r"exponential sums with closely spaced exponents. Working paper, arXiv:2302.05883." + "\n\n" + r"\item Khandani, ",
     'ref Katz'),
]


def _sec_2011(t):
    """R2-018: the 2011 release of the SEC's large-trader rule, before the 2012 entry."""
    m = re.search(r"\\item Securities and Exchange Commission, 2012\.", t)
    if not m:
        raise SystemExit('panel3_1205 [main ref SEC 2011]: 2012 entry not found')
    STATS['main ref SEC 2011'] = 1
    return (t[:m.start()] + r"\item Securities and Exchange Commission, 2011. Large trader reporting. Release No.\ "
            r"34-64976." + "\n\n" + t[m.start():])


def _self_refs_order(t):
    """R5-034: the four self-citations in the order of their letters (2026a, b, c, d)."""
    a = re.search(r"\\item Niroula, P\., Niroula, P\., Khatiwada, S\., 2026a\.[^\n]*\n\n", t)
    b = re.search(r"\\item Niroula, P\., Alkhushayni, S\.[^\n]*\n\n", t)
    if not a or not b or not b.start() < a.start():
        raise SystemExit('panel3_1205 [main self refs]: entries not found in the expected order')
    ea, eb = a.group(0), b.group(0)
    t = t.replace(ea, '', 1)
    t = t.replace(eb, ea + eb, 1)
    STATS['main self refs order'] = 1
    return t


def _table_sizes(t):
    """Page budget: the summary, known-results and notation tables at footnote size."""
    for lab in ('tab:summary', 'tab:known', 'tab:notation'):
        i = t.index('\\label{' + lab + '}')
        s = t.rfind('\\begin{table}', 0, i)
        k = t.index('\\small', s)
        if k > i + 400:
            raise SystemExit(f'panel3_1205 [table size]: {lab}')
        t = t[:k] + '\\footnotesize' + t[k + len('\\small'):]
        STATS['main table size'] = STATS.get('main table size', 0) + 1
    return t


def main_text(t):
    # page budget: slightly tighter spacing around floats in the main text
    t = _r(t, "\\begin{document}", "\\setlength{\\textfloatsep}{12pt plus 2pt minus 4pt}\\setlength{\\floatsep}{10pt plus 2pt "
           "minus 2pt}\\setlength{\\intextsep}{10pt plus 2pt minus 2pt}\n\\begin{document}", 'main float spacing')
    t = _abstract(t)
    t = _apply(t, MAIN, 'main')
    t = _r(t, NOTATION_OLD, NOTATION_NEW, 'main R5-014 notation')
    t = _r(t, DELTA_ROW_OLD, DELTA_ROW_NEW, 'main R5-016 notation')
    t = _desk_beta(t)
    t = _heading_case(t)
    t = _table_sizes(t)
    t = _apply(t, MAIN_REFS, 'main')
    t = _sec_2011(t)
    t = _self_refs_order(t)
    return us_spelling(t)


def return200():
    """The 200-record run (R4-004): median, its distribution-free 95% interval and the no-root share per length."""
    d = json.loads((THEORY / 'return_median_intervals_1205_results.json').read_text())

    def num(v):
        if v == 'inf' or v == float('inf') or v is None:
            return r'\infty'
        return f'{v:.3f}'
    parts = []
    for r in d['rows']:
        lo, hi = r['ci95']
        T = r['T']
        lab = f'{T // 1000000}$ million' if T >= 1000000 else f'{T:,}$'.replace(',', '{,}')
        parts.append(f'${num(r["median"])}$ $[{num(lo)}, {num(hi)}]$ at ${lab} '
                     f'(${100 * r["no_root_share"]:.0f}\\%$ without a root{", " + str(r["reps"]) + " records" if r["reps"] != 200 else ""})')
    return 'medians ' + ', '.join(parts)


# ------------------------------------------------------------------------------------------------ supplement ------
PRINCIPAL = r"""

\begin{proposition}[The barrier at the principal roots]\label{prop:principalbarrier}
Let $M_A = g\,Q_A$ and $M_B = g\,Q_B$ be as in Main Theorem~\ref{M-n:eqcut}(iii), with the dealer primitives of Main Theorem~\ref{M-n:thm_eqreduced}, and let $D_A$ and $D_B$ be the principal (largest) roots of $F_X(D) = D - 1 + \kappa_-(D)S_{M_X}(D)$, $X \in \{A, B\}$. Suppose that $\partial_D F_A \ge \nu > 0$ and $\partial_D F_B \ge \nu$ on $J = [D_A - \delta_1, 1]$ with $D_A - \delta_1 \ge \max(D_{\min}, \bar r) + \mu$, and that both principal equilibria have effective budget at most $1 - \mathfrak{m}$. Then $|D_A - D_B| \le C(\Delta\eta)^{2K-1}$, the autoregressive coefficients of the two principal equilibria differ by at most $C(\Delta\eta)^{2K-1}$ in $\ell^2$, and telling the two economies apart from their principal equilibria, with both error probabilities at most $1/4$, takes $N \ge c\,\sigma^2(\Delta\eta)^{-(4K-2)}$ reset experiments of Main Theorem~\ref{M-n:thm_eqreduced}(iv). Here $C$ and $c > 0$ depend only on $(\nu, \delta_1, \mu, \mathfrak{m}, W_{\min}, \bar W, K, g)$ and the dealer primitives. Proved on paper only.
\end{proposition}

\begin{proof}
\emph{Roots.} The proof of Main Theorem~\ref{M-n:eqcut}(iii) above uses only these hypotheses and applies with the cut scale equal to one: it gives $\eta = \sup_J |S_{M_A} - S_{M_B}| \le C(\Delta\eta)^{2K-1}$, $e = \sup_J |F_A - F_B| \le \eta/(2A\sigma_\xi^2)$ and, once $2e/\nu \le \delta_1$, $|D_A - D_B| \le 2e/\nu$. For larger $\Delta\eta$ the bound holds with a larger constant, since $|D_A - D_B| \le 1$. \emph{Equilibrium coefficients.} On $J$, $D - \bar a - 2A\sigma_F\sigma_\xi \ge \mu$, so the discriminant $\Lambda(D) = D^2[(D - \bar a)^2 - 4A^2\sigma_F^2\sigma_\xi^2] \ge D^2\mu^2$ and $\kappa_-(D)$ is Lipschitz on $J$; so are $a^* = \bar a/D$ and $\kappa^* = \kappa_-(D)/D$, because $D \ge \mu$. \emph{Effective taps.} With $\Upsilon_D(r) = (D - \bar a)/(D - r)$ and $\tilde k^X_m = \int r^m \Upsilon_{D_X}\, dM_X$,
\[
  \tilde k^A_m - \tilde k^B_m = \int r^m \Upsilon_{D_A}\, d(M_A - M_B) + \int r^m (\Upsilon_{D_A} - \Upsilon_{D_B})\, dM_B .
\]
The first integral is $\int f_m\, d(Q_A - Q_B)$ with $f_m(r) = r^m g(r)\Upsilon_{D_A}(r)$. As in the proof of part~(iii), expanding $f_m$ to degree $2K - 2$ on the window $I = r_c + \Delta\eta[-1, 1]$ bounds it by $C\sup_I |f_m^{(2K-1)}|(\Delta\eta)^{2K-1}$, and $\sup_I |f_m^{(2K-1)}| \le C(m + 1)^{2K-1}\bar r^{\,\max(m - 2K + 1, 0)}$ because $D_A - r \ge \mu$ on $I$; these bounds are square-summable in $m$. The second integral is at most $C\bar r^m |D_A - D_B|$, because $|\partial_D \Upsilon_D(r)| = |r - \bar a|/(D - r)^2 \le \mu^{-2}$ on $J \times [0, \bar r]$. Hence $\|\tilde k^A - \tilde k^B\|_{\ell^2} \le C(\Delta\eta)^{2K-1}$, and the autoregressive coefficients $\phi_0 = a^* + \kappa^*\tilde k_0$, $\phi_j = \kappa^*\tilde k_j$ of Section~\ref{sec:eqcut} differ by at most $C(\Delta\eta)^{2K-1}$ in $\ell^2$. \emph{Records.} The coefficients are nonnegative with sum at most $1 - \mathfrak{m}$, so $B_X = \{1 - \Phi_X\}^{-1}$ has $\|B_X\|_{\ell^1} \le \mathfrak{m}^{-1}$, and $B_A - B_B = B_A(\Phi_A - \Phi_B)B_B$ gives $\|B_A - B_B\|_{\ell^2} \le \mathfrak{m}^{-2}\|\Phi_A - \Phi_B\|_{\ell^2}$. The equilibrium responses to a probe are $\kappa^*_X B_X$ up to a common factor, so they differ by at most $C(\Delta\eta)^{2K-1}$ in $\ell^2$, and the divergence between the laws of $N$ reset experiments with Gaussian noise of variance $\sigma^2$ is at most $CN(\Delta\eta)^{4K-2}/\sigma^2$. Both error probabilities at most $1/4$ need total variation at least $1/2$, hence, by Pinsker's inequality, divergence at least $1/2$, which gives the bound on $N$.
\end{proof}
"""

SUPP = [
    # R1-001, R3-008
    (r"so the barrier of Theorem~\ref{thm:eqreduced}(iv) holds there too:",
     r"and Proposition~\ref{prop:principalbarrier} gives the barrier there:", 'R1-001 S'),
    (r"since we make no dynamic stability claim for the lower branch.",
     r"since we make no dynamic stability claim for the lower branch." + PRINCIPAL, 'R1-001 proposition'),
    # R1-004
    (r"such that a stable linear equilibrium $(\kappa(\lambda), D(\lambda), V(\lambda))$ exists on the principal branch "
     r"for $\lambda < \lambda_{\mathrm{crit}}$, whereas",
     r"such that for $\lambda < \lambda_{\mathrm{crit}}$ a linear equilibrium $(\kappa(\lambda), D(\lambda), V(\lambda))$ "
     r"exists with $D(\lambda) \in (D_{\mathrm{crit}}, 1]$, whereas", 'R1-004 S8.1(i)'),
    (r"no real equilibrium exists on $(\max(D_{\min}, \max_i r_i), 1]$ at fixed $A$.",
     r"no real equilibrium exists on $(\max(D_{\min}, \max_i r_i), 1]$ at fixed $A$. The principal branch, the largest "
     r"root continued from $\lambda = 0$, folds at the first local maximum $\lambda_1 \le \lambda_{\mathrm{crit}}$ of "
     r"$\rho(D) = (1 - D)/[\kappa_-(D)S_M(D)]$ reached from $D = 1$, and $\lambda_1 = \lambda_{\mathrm{crit}}$ when "
     r"$\rho$ has a single local maximum on $(\max(D_{\min}, \max_i r_i), 1)$.", 'R1-004 S8.1(i) branch'),
    (r"At the interior fold $D_{\mathrm{crit}} > D_*$,",
     r"For $0 < \lambda < \lambda_{\mathrm{crit}}$, $F_-(D_{\mathrm{crit}}; \lambda) < 0 < F_-(1; \lambda)$, so a root "
     r"lies in $(D_{\mathrm{crit}}, 1)$. For $D < 1$, $F_-(D; \lambda) = 0$ exactly when $\rho(D) = \lambda$, so the "
     r"largest root is $\max\{D : \rho(D) = \lambda\}$; it moves continuously as $\lambda$ rises until $\lambda$ "
     r"reaches the first local maximum $\lambda_1$ of $\rho$ met from $D = 1$, and jumps there if "
     r"$\lambda_1 < \lambda_{\mathrm{crit}}$. At the interior fold $D_{\mathrm{crit}} > D_*$,", 'R1-004 proof'),
    # R1-012
    (r"the bound $CT(\Delta\eta)^{4K-2}$ over $T$ observations, Prony upper bound & stability index below one; "
     r"sub-Gaussian, independent noise & ---\\",
     r"the bound $CT(\Delta\eta)^{4K-2}$ over $T$ observations, Prony upper bound & stability index below one; "
     r"sub-Gaussian, independent noise & the trade-off between the two error exponents, and uniformity of the exponents "
     r"in the separation (not claimed)\\", 'R1-012 S8 row'),
    # R2-014
    (r"\paragraph{Linearity.}",
     r"\paragraph{Memory.} The identification and cost results cover memory that is a finite mixture of exponentials "
     r"and, more generally, finite parametric families that meet the rank condition of Section~\ref{app:univirr} "
     r"(power-law memory included); continuous, completely monotone mixtures are not covered." + "\n\n"
     r"\paragraph{Linearity.}", 'R2-014'),
    # R2-015
    (r"has $a_t\equiv1$ and sits on the boundary: \citet{niroula2026b} show that it costs "
     r"$\sigma^2\epsilon^{-2}\log(1/\epsilon)$ experiments and that the logarithm cannot be removed.",
     r"has $a_t\equiv1$ and sits on the boundary of part~(iii); Main Theorem~\ref{M-n:separation}(iii) gives "
     r"$\sigma^2\epsilon^{-2}\log(1/\epsilon)$ experiments, and we do not show that the logarithm is needed.",
     'R2-015 S10'),
    # R4-018
    (r"the ordinary least-squares standard errors are $0.17$ and $0.47$ with real noise",
     r"the ordinary least-squares standard errors are $0.16$ and $0.47$ with real noise", 'R4-018'),
    # R4-019
    (r"minus its mean over the 60 preceding valid days.",
     r"minus its mean over the 60 preceding trading days (on a day a stock does not trade, its log level is carried "
     r"forward).", 'R4-019'),
    # R5-011 (proofs of the headline results)
    (r"uniquely identifying the closed-loop transfer function $H(z)$",
     r"uniquely identifying the closed-loop transfer function $H_{\mathrm{cl}}(z)$", 'R5-011 H(z)'),
    (r"so $\Phi' \le \Lambda \equiv a + 4\kappa\bar W/(1 - \bar r)^2$ and, with $\rho_0 = 1 + \min\{m/(2\Lambda), z_1 - 1\}$",
     r"so $\Phi' \le \Lambda' \equiv a + 4\kappa\bar W/(1 - \bar r)^2$ and, with $\rho_0 = 1 + \min\{m/(2\Lambda'), "
     r"z_1 - 1\}$", 'R5-011 Lambda'),
    # R5-012
    (r"the dealer's price $P_t(\mathcal{H}_{t-1}, Y_t)$", r"the dealer's price $\mathcal{P}_t(\mathcal{H}_{t-1}, Y_t)$",
     'R5-012 S'),
    # R5-020: the overview chart
    (r"\node[anchor=west] at (9.9, -1.0) {the atoms of $M$};", r"\node[anchor=west] at (10.35, -1.75) {the atoms of $M$};",
     'R5-020 label'),
    (r"\node[anchor=east] at (4.9, -1.2) {a functional of $k$};", r"\node[anchor=east] at (5.2, -1.5) {a functional of $k$};",
     'R5-020 label 2'),
    (r"(agg) at (3.5, -2.6)", r"(agg) at (3.5, -3.1)", 'R5-020 agg'),
    (r"(comp) at (10.7, -2.6)", r"(comp) at (10.7, -3.1)", 'R5-020 comp'),
    (r"\node[band] at (-1.15, -2.6)", r"\node[band] at (-1.15, -3.1)", 'R5-020 band 0'),
    (r"(uni) at (3.5, -4.8)", r"(uni) at (3.5, -5.75)", 'R5-020 uni'),
    (r"(tar) at (10.7, -4.8)", r"(tar) at (10.7, -5.75)", 'R5-020 tar'),
    (r"(ins) at (3.5, -7.15)", r"(ins) at (3.5, -8.75)", 'R5-020 ins'),
    (r"(lim) at (10.7, -7.15)", r"(lim) at (10.7, -8.75)", 'R5-020 lim'),
    (r"(mag) at (7.1, -9.85)", r"(mag) at (7.1, -11.6)", 'R5-020 mag'),
    (r"\node[band] at (-1.15, -5.95)", r"\node[band] at (-1.15, -7.25)", 'R5-020 band 1'),
    (r"\node[band] at (-1.15, -9.85)", r"\node[band] at (-1.15, -11.6)", 'R5-020 band 2'),
    # R4-004: the 200-record run
    (r"At these record lengths fundamental news dominates sampling error",
     r"A second, post hoc run (5~December 2026, seed $20{,}261{,}205$, moment estimator only) with 200 records per "
     r"length, 100 at $32$ million, gives RETURN200; the intervals are distribution-free $95\%$ order-statistic "
     r"intervals for the median, and a record without an admissible root counts as an infinite error. "
     r"At these record lengths fundamental news dominates sampling error", 'R4-004 S17'),
    # R5-023
    (r"The script \texttt{exact\_rate\_check.py} in the replication archive computes",
     r"A script in the replication archive computes", 'R5-023 script'),
    (r"\path{CurrentProofs/Paper1InstrumentIncidence.lean} also checks", r"The Lean file of these results also checks",
     'R5-023 lean'),
    # R5-027
    (r"The proof is in Supplement~\ref{T-app:nearcrit}.", r"The proof is in Section~\ref{T-app:nearcrit} of the "
     r"Technical Appendix.", 'R5-027 T'),
    (r"(Supplement~\ref{app:eqinv})", r"(Section~\ref{app:eqinv})", 'R5-027 eqinv', 2),
    (r"Supplement Section~\ref{app:dynamic}", r"Section~\ref{app:dynamic}", 'R5-027 dynamic'),
    # R5-029
    (r"\paragraph{Research use of AI tools.} Generative AI tools assisted with the numerical scripts and the Lean~4 files, "
     r"including the formal statements, and with checking formal against prose statements; the authors reviewed the "
     r"output (Main Declarations).",
     r"\paragraph{Research use of AI tools.} Generative AI use is declared in the main text; it includes drafting "
     r"Theorem~\ref{M-n:exactrate} and its proof, and the authors reviewed the output (Main Declarations).", 'R5-029'),
]


def _supp_headline_upsilon(t):
    """R5-011: in the proof of Theorem 7.1(iii) the sum of the impulse response is written Sigma_upsilon, since H is the
    dealer's inventory."""
    i = t.index(r"so $\upsilon_0 = \kappa$ and $H = \sum_t \upsilon_t")
    j = t.index(r"\end{proof}", i)
    s = t[i:j]
    n = len(re.findall(r'(?<![\\A-Za-z_{])H(?![A-Za-z_(])', s))
    s = re.sub(r'\\hat H_L', r'\\hat\\Sigma_L', s)
    s = re.sub(r'(?<![\\A-Za-z_{])H(?![A-Za-z_(])', r'\\Sigma_\\upsilon', s)
    STATS['supp R5-011 H'] = n
    if n < 3:
        raise SystemExit(f'panel3_1205 [supp R5-011 H]: {n} occurrences')
    return t[:i] + s + t[j:]


def _supp_drop_2026b(t):
    """R2-015: the supplement no longer cites the working paper 2026b, so its entry goes."""
    m = re.search(r"\\bibitem\[Niroula et~al\.\(2026b\)\]\{niroula2026b\}[^\n]*\n", t)
    if not m or 'niroula2026b' in t.replace(m.group(0), ''):
        raise SystemExit('panel3_1205 [supp 2026b]: entry missing or still cited')
    STATS['supp drop 2026b'] = 1
    return t.replace(m.group(0), '', 1)


SEEDS = [(r"seed $20261128$", r"seed $20{,}261{,}128$"), (r"seed $20261107$", r"seed $20{,}261{,}107$"),
         (r"$0.0068764$ at $w=10$, against $\Phi^*=0.0068764$",
          r"$6.8764\times10^{-3}$ at $w=10$, against $\Phi^*=6.8764\times10^{-3}$")]


def supplement(t):
    t = _apply(t, SUPP, 'supp')
    t = t.replace('RETURN200', return200())
    t = _supp_headline_upsilon(t)
    t = _supp_drop_2026b(t)
    # R5-033: the named copy prints seeds and the one long decimal as the blind copy does, so the two builds differ only
    # in the redactions
    for old, new in SEEDS:
        t = _r(t, old, new, 'supp R5-033')
    return us_spelling(t)


# ------------------------------------------------------------------------------------------------ appendix --------
TECH = [
    # R5-038
    (r"Part (iii), the invariance in the Stieltjes transform, is machine-checked "
     r"(\texttt{p1\_inventory\_stieltjes\_invariance}).",
     r"Part (iii), the invariance in the Stieltjes transform, is machine-checked "
     r"(\texttt{p1\_\allowbreak{}inventory\_\allowbreak{}stieltjes\_\allowbreak{}invariance}).", 'R5-038'),
]


def _tech_seeds(t):
    """R5-033: seeds printed with thousands separators in the named appendix too, as in the blind copy."""
    n = len(re.findall(r"(?<![\d{])(2026\d{4})(?!\d)", t))
    t = re.sub(r"(?<![\d{])(2026\d{4})(?!\d)",
               lambda m: m.group(1)[:2] + "{,}" + m.group(1)[2:5] + "{,}" + m.group(1)[5:], t)
    STATS['tech R5-033 seeds'] = n
    return t


def technical(t):
    # the appendix's seeds are printed by modules whose text the plan tests compare with the build, so the named
    # appendix keeps them verbatim; only the blind copy groups their digits (the plan's leak scanner counts any run of
    # seven or more hexadecimal digits)
    t = _apply(t, TECH, 'tech')
    return us_spelling(t)


def _move_twse(main, supp):
    """Page budget: with its labels at 8 points (R5-017) Figure 2, the holdout and specification sensitivity, moves to
    Supplement Section S-app:barrier, beside the sensitivity tables it summarizes; the main text points there."""
    import panel_1205
    main, fig = panel_1205._cut_float(main, "\\begin{figure}[!htbp]\n  \\centering\n  \\includegraphics[width=\\linewidth]"
                                      "{fig_twse_sensitivity.pdf}", 'fig:twse_sensitivity', 'figure')
    n = main.count(r"\ref{fig:twse_sensitivity}")
    main = main.replace(r"\ref{fig:twse_sensitivity}", r"\ref{S-fig:twse_sensitivity}")
    STATS['main move fig 2 refs'] = n
    m = supp.count(r"\ref{M-fig:twse_sensitivity}")
    supp = supp.replace(r"Main Figure~\ref{M-fig:twse_sensitivity}", r"Figure~\ref{fig:twse_sensitivity}")
    supp = supp.replace(r"\ref{M-fig:twse_sensitivity}", r"\ref{fig:twse_sensitivity}")
    STATS['supp move fig 2 refs'] = m
    j = supp.index('\n\n', supp.index('\\label{app:barrier}'))
    supp = supp[:j] + '\n\n' + panel_1205._to_supplement_refs(fig) + '\n' + supp[j:]
    return main, supp


def apply(main, supp, tech):
    main, supp = _move_twse(main_text(main), supplement(supp))
    return main, supp, technical(tech)
