"""Fifteenth revision pass (6 December 2026): the findings of the blind panel's thirteenth round.

Round 13: seven AI review passes (not independent review). Six read only the 40-page main text of commit 1814da8b
(Paper1_JEDC_main.pdf); one of them could search the web for third-party works. The seventh read the whole 227-page
file for length only. The reports are in the git-ignored BLIND_PANEL_REVIEW_ROUND13.md. Applied by master_1204.apply
after panel14_1206.apply and before signoff_1204.apply.

One major (R5-001, a cited paper's data called public when they are exchange-supplied) and 117 minors. Every edit
here is to the main text: definitions and qualifiers the reviewers could not find, pointers made to agree, and cuts
of sentences printed twice, which pay for the additions so that the main text stays at 40 pages. No theorem changes
its content: Theorem 5.1(ii) prints the exact low-impact root in place of an approximation, Theorem 6.1 uses one
error threshold, and Theorem 7.7(ii) says where the exact order is proved.
"""
STATS = {}


def _r(t, old, new, who, n=1):
    c = t.count(old)
    if c != n:
        raise SystemExit(f'panel15_1206 [{who}]: expected {n} of {old[:100]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t.replace(old, new)


def _apply(t, edits, doc):
    for e in edits:
        old, new, who = e[:3]
        t = _r(t, old, new, f'{doc} {who}', e[3] if len(e) > 3 else 1)
    return t


# ---------------------------------------------------------------------------------------------------------------
# Introduction, Table 1 and Section 2
# ---------------------------------------------------------------------------------------------------------------
INTRO = [
    (r"where $\Delta\eta = 0.01$ is the half-spacing of the memories.",
     r"where $\Delta\eta = 0.01$ is half the distance between the memories (the half-width of their window).",
     'R6-018 half-width, introduction'),
    (r"For linear rules this map is the \emph{feedback kernel}: the moment sequence of the population's \emph{merged "
     r"measure}, which places each group's merged trading weight at its memory rate (Theorem~\ref{n:suff}). Noiseless "
     r"prices recover the kernel (Theorem~\ref{n:ident}).",
     r"For linear rules this map is the \emph{feedback kernel}: the moment sequence of the population's \emph{merged "
     r"measure}, which places each group's merged trading weight at its memory rate (Theorem~\ref{n:suff}). With "
     r"persistence and impact known, noiseless price responses recover the kernel (Theorem~\ref{n:ident}).",
     'R3-015 Theorem 4.2 qualifiers'),
    (r"while market-wide questions such as discounted feedback are answered at the parametric rate whatever the "
     r"spacing (Theorem~\ref{S-thm:questions}).",
     r"while market-wide questions such as discounted feedback are answered at the parametric rate whatever the "
     r"spacing (Proposition~\ref{S-prop:parametric}).", 'R6-002 parametric pointer, introduction'),
    (r"though memory rates to an accuracy proportional to $\Delta\eta$ still cost $(\Delta\eta)^{-2}$ "
     r"(Theorem~\ref{n:separation}(iv); class-specific impacts: Proposition~\ref{T-prop:hetimpact}), and a pilot "
     r"removes it after the halt (Theorem~\ref{n:pilot}). Without tags, the uniform cut is minimax over labelings "
     r"(Theorem~\ref{S-n:minimax}). If restricted",
     r"though memory rates to an accuracy proportional to $\Delta\eta$ still cost $(\Delta\eta)^{-2}$ "
     r"(Theorem~\ref{n:separation}(iv) and the paragraph after it, in the reset benchmark; class-specific impacts: "
     r"Proposition~\ref{T-prop:hetimpact}), and a pilot removes it after the halt (Theorem~\ref{n:pilot}). If "
     r"restricted", 'R3-014 source of the tag claims; C-42'),
    (r"drives the supervisor's information to zero (at a fixed weight its activity, weight over one minus memory, "
     r"rises if the neighbor's memory is longer), provided",
     r"drives the supervisor's information to zero, provided", 'C-05 activity parenthesis'),
    (r"either stops monitoring or randomizes, unlike Maschler's (1966) inspector, who values compliance (when "
     r"deterrence is valued, commitment again sustains monitoring, Proposition~\ref{T-prop:deterrence}); the mixed",
     r"either stops monitoring or, where an equilibrium exists, randomizes, unlike Maschler's (1966) inspector, who "
     r"values compliance; the mixed", 'R3-021 existence qualifier; C-05'),
    (r" Records that link accounts to customers keep their value to the extent that they make relabeling visible, "
     r"which the model takes as given, not as a result." "\n"
     r"  \item \emph{How fast a market-wide cut can be learned} (Section~\ref{sec:eqcutsec}).",
     "\n"
     r"  \item \emph{How fast a market-wide cut can be learned} "
     r"(Sections~\ref{sec:eqcutsec}--\ref{sec:returnsvserrors}).", 'C-05 records sentence; R6-035 item label'),
    (r"the cut still lowers the budget and is still learned without the spacing penalty; at a lower equilibrium root",
     r"the cut still lowers the budget and is still learned without the spacing penalty (the extra cost of close "
     r"memories); at a lower equilibrium root", 'R6-015 spacing penalty glossed at first use'),
    (r"$h$ is the harmonic measure of the unit circle at $D$ in the disk slit along $[0, \bar r]$ "
     r"(Theorem~\ref{n:exactrate}, Figure~\ref{S-fig:exactrate}).",
     r"$h$ is the harmonic measure of the unit circle at $D_\theta$ in the disk slit along $[0, \bar r]$, with "
     r"$\bar r$ a bound on the memory rates (Theorem~\ref{n:exactrate}, Figure~\ref{S-fig:exactrate}).",
     'R6-005 post-cut root'),
    (r"Market-wide measures that apply one rule to every trader, with a known incidence that changes smoothly with a "
     r"trader's memory, can in principle be calibrated from prices: from a pricing-error record when persistence, "
     r"impact and a memory bound are known, while from raw returns an extrapolation from $200$ simulated records per "
     r"length suggests of order $10^8$ observations (Table~\ref{tab:returnsvserrors}).",
     r"Market-wide measures that apply one rule to all feedback flow, with a known incidence that changes smoothly "
     r"with a trader's memory, can in principle be calibrated from prices: from a pricing-error record when "
     r"persistence, impact and a memory bound are known, while in the numerical example of "
     r"Table~\ref{tab:returnsvserrors} (dealer equilibrium, primitives known, a $50\%$ cut) raw returns need of order "
     r"$10^8$ observations for a median error of $0.01$, by extrapolation.", 'R5-002 feedback flow; R3-018 returns'),
    (r"(Section~\ref{sec:realinstruments} maps it to omnibus accounts, off-exchange pools, decentralized exchanges and "
     r"sub-accounts).",
     r"(Section~\ref{sec:realinstruments} maps it to omnibus accounts and off-exchange pools, and maps decentralized "
     r"exchanges and sub-accounts to tags with a low relabeling cost).", 'R3-008 institutional mapping'),
    (r"the error exponent in the record length is $h/2$; locally no estimator beats it, up to logarithms, and one "
     r"that uses the price record, given the dealer primitives and the memory bound, attains it "
     r"(Theorem~\ref{n:exactrate}).",
     r"the error exponent in the record length is $h/2$, locally optimal up to logarithms and attained from the "
     r"price record given the dealer primitives and the class bounds (Theorem~\ref{n:exactrate}).",
     'R6-006 class bounds; C-30'),
    (r" Theorem~\ref{n:passiveupper} states the constants Lean proves, and Theorem~\ref{n:crowding}(iii) carries the "
     r"cost condition the formal proof needs.", "", 'C-28 constants sentence'),
    (r" A machine check certifies the formal statement only." "\n\n" r"\begin{table}[!tbp]",
     "\n\n" r"\begin{table}[!tbp]", 'R6-039 one copy of the machine-check caveat'),
    (r"for $K$ groups whose memory rates lie within $\Delta\eta$ of a common center; the dealer-equilibrium row",
     r"for $K$ groups whose memory rates lie within a fixed multiple of $\Delta\eta$ of a common center; the "
     r"dealer-equilibrium row", 'R3-011 Table 1 caption'),
    (r"Policy or question & Identifying object & One passive price record & Class tags or a pilot \\",
     r"Policy or question & Identifying object & One passive pricing-error record & Class tags or a pilot \\",
     'R3-012 Table 1 header'),
    (r"& memories still $(\Delta\eta)^{-2}$ with tags (Theorem~\ref{n:separation}(iv)) \\",
     r"& memories to accuracy proportional to $\Delta\eta$ still $(\Delta\eta)^{-2}$ with tags "
     r"(Theorem~\ref{n:separation}(iv)) \\", 'R3-013 Table 1 composition cell'),
    (r"with an expected fine $\pi$ (Section~\ref{T-app:enforcement}) a positive share of it survives as "
     r"$c_{\mathrm{R}} \to 0$",
     r"with an expected fine (Section~\ref{T-app:enforcement}) a positive share of the tag value survives as "
     r"$c_{\mathrm{R}} \to 0$", 'R3-010 Table 1 fine cell'),
    (r"a plug-in value at point estimates under a common impact that the data reject (about $2 \times 10^5$ to "
     r"$3 \times 10^7$ across specifications and runs; $1.8 \times 10^5$ to $3.3 \times 10^7$ in a parameter "
     r"bootstrap), much of which may reflect",
     r"a plug-in value at point estimates under a common impact that the data reject (Section~\ref{sec:taiwan} gives "
     r"its range across specifications and a bootstrap interval; the whole tagged panel carries only $0.22$ nats), "
     r"much of which may reflect", 'R4-001 range moved to its source; R4-017 absolute level'),
    (r"feedback is about $0.2\%$ of the budget in the one market we measure,",
     r"feedback contributes about $0.002$ to $0.003$ to a budget of $0.97$ in the one market we measure,",
     'R4-005 contribution, introduction'),
    (r"measure algorithmic activity from public message data, which lies outside our price-only benchmark.",
     r"measure algorithmic activity from order-message data (NYSE system order data; Nasdaq's public ITCH feed), "
     r"which lies outside our price-only benchmark.", 'R5-001 message data are not all public'),
    ("\n\n" r"Table~\ref{S-tab:known} (Online Supplement) collects the comparison." "\n\n", "\n\n",
     'C-36 third pointer to Table S2'),
]

# ---------------------------------------------------------------------------------------------------------------
# Sections 3 to 5
# ---------------------------------------------------------------------------------------------------------------
MODEL = [
    (r"of past pricing errors and submits feedback flow $q_i y_{i,t}$:",
     r"of past pricing errors and submits, at date $t + 1$, feedback flow $q_i y_{i,t}$:", 'R1-001 flow timing'),
    (r"Define the \emph{merged measure} $M = \sum_{i=1}^K w_i \delta_{r_i}$, which sums weights over any groups "
     r"sharing an identical memory rate.",
     r"Define the \emph{merged measure} $M = \sum_{i=1}^K w_i \delta_{r_i}$, which sums weights over any groups "
     r"sharing an identical memory rate. A zero-memory group ($r_i = 0$) is the limit $\eta_i = 1$, used in "
     r"Remark~\ref{rem:obs} and Section~\ref{sec:eqcutsec}.", 'R1-002 zero memory is a limit'),
    (r"in the dealer equilibrium this case does not arise, and the principal equilibrium is lost in a fold "
     r"(Theorem~\ref{S-thm:fragility}).",
     r"in the dealer equilibrium this case does not arise (Section~\ref{sec:equilibrium}; "
     r"Theorem~\ref{S-thm:fragility}).", 'R1-003 terms used before their definitions'),
    (r"Mechanical impact in~\eqref{eq:baseline} is linear, common to all traders and transitory: a linear "
     r"approximation of order-book impact at a reference trade size, or the impact of inventory-averse dealers "
     r"(Section~\ref{sec:equilibrium}). The positive results are for positive populations that respond to an "
     r"observed mispricing;",
     r"Mechanical impact in~\eqref{eq:baseline} is linear, common to all traders and transitory\footnote{Under "
     r"transient impact such as that of~\eqref{eq:baseline}, round-trip manipulation is ruled out by a "
     r"positive-definite decay kernel (Gatheral, 2010; Alfonsi et al., 2012); spreads or convex fees add a margin "
     r"(Section~\ref{S-sec:mixed_sign}).}: a linear approximation of order-book impact at a reference trade size, or "
     r"the impact of inventory-averse dealers (Section~\ref{sec:equilibrium}). The identification results and upper "
     r"bounds are for \emph{positive} populations ($w_i \ge 0$ for every group; a theorem that needs $w_i > 0$ says "
     r"so), which respond to an observed mispricing;", 'R1-004 positive defined; R6-023 footnote moved'),
    (r"take the overnight carry share $\bar{a} \in [0, 1)$ as given.\footnote{Under transient impact such as that "
     r"of~\eqref{eq:baseline}, round-trip manipulation is ruled out by a positive-definite decay kernel (Gatheral, "
     r"2010; Alfonsi et al., 2012); spreads or convex fees add a margin (Section~\ref{S-sec:mixed_sign}).} Kernel "
     r"sufficiency and the $(\Delta\eta)^{-(4K-2)}$ identification barrier both hold in this equilibrium.",
     r"take the overnight carry share $\bar{a} \in [0, 1)$ as given.", 'R6-023 footnote moved; C-35'),
    (r"Given public history $\mathcal{H}_{t-1}$, a strategic insider",
     r"Given the public history $\mathcal{H}_{t-1}$ (prices, signals and exogenous public variables through date "
     r"$t - 1$), a strategic insider", 'R1-005 public history'),
    (r"which may also depend on exogenous public variables such as the fundamental, and contribute",
     r"which may also depend on exogenous public variables such as the fundamental $F_t$ (which need not equal "
     r"$\bar v$), and contribute", 'R1-005 fundamental and asset value'),
    (r"then for every strategy profile $(X, P)$ and every realization",
     r"then for every strategy profile $(X, \mathcal{P})$ and every realization", 'R6-011 calligraphic P'),
    (r"and what is new is its extension to the dealer equilibrium (Theorem~\ref{n:thm_eqreduced}). We prove it by a "
     r"short induction on dates",
     r"and what is new is its extension to the dealer equilibrium (Theorems~\ref{n:thm_inventory}(iii) "
     r"and~\ref{n:thm_eqreduced}). We prove Theorem~\ref{n:suff} by a short induction on dates",
     'R1-007 pointer; R6-025 antecedent'),
    (r"is a \emph{minimal identifying functional} of the trader population for prices, a realization in the sense of "
     r"Kalman (1963) and Ho and Kalman (1966). It determines everything prices can reveal, and noiseless prices "
     r"determine it.",
     r"is a \emph{minimal identifying functional} of the trader population for prices (prices depend on the "
     r"population only through it, and noiseless price responses determine it), a realization in the sense of Kalman "
     r"(1963) and Ho and Kalman (1966).", 'R1-008 term defined; C-38'),
    (r"\textbf{The inventory economy.} Consider an infinite-horizon discrete-time market:",
     r"\textbf{The inventory economy.} Consider an infinite-horizon discrete-time market (from here on $Y_t$ is "
     r"customer flow and $H_t$ dealer inventory, not the history $\mathcal{H}_t$ of "
     r"Section~\ref{sec:sufficiency}):", 'R1-006 reused symbols'),
    (r"with memory rates $r_i = 1 - \eta_i \in (0, 1)$ and merged weights $w_i = q_i \eta_i$.",
     r"with memory rates $r_i = 1 - \eta_i \in (0, 1)$ and merged weights $w_i = q_i \eta_i$ (so "
     r"$u_{i,t+1} = q_i y_{i,t}$, the flow of Section~\ref{sec:model}).", 'R1-001 link to the inventory economy'),
    (r"the low-impact root $\kappa_- \approx A \sigma_F^2 / (1 - \bar{a})$ is the equilibrium price of inventory "
     r"risk.",
     r"the low-impact root $\kappa_- = \{(1 - \bar a) - \sqrt{\Lambda_0}\}/(2A\sigma_\xi^2)$ (about "
     r"$A \sigma_F^2 / (1 - \bar{a})$ when $A\sigma_F\sigma_\xi$ is small beside $1 - \bar a$) is the equilibrium "
     r"price of inventory risk.", 'R1-009 exact low-impact root'),
    (r"Every sample-complexity lower bound we derive below therefore holds \emph{a fortiori} under unobserved "
     r"fundamentals (while Corollary~\ref{S-cor:unknown_primitives} shows that unknown primitives do not alter the "
     r"upper-bound rate under active probes).",
     r"Corollary~\ref{S-cor:unknown_primitives} shows that unknown primitives do not alter the upper-bound rate "
     r"under active probes.", 'C-23 a fortiori stated in Section 3'),
    (r" For the uniform cut in equilibrium, Theorem~\ref{n:exactrate}(i) shows that prices alone suffice at the same "
     r"rate up to logarithms, with a large information loss in the calibration.", "",
     'R6-017 and C-23 sentence printed four lines earlier'),
    (r"Write $F(D) = D - 1 + \kappa_-(D)S_M(D)$, the left side of~\eqref{eq:Fcut} below at $\theta = 1$,",
     r"Write $F(D) = D - 1 + \kappa_-(D)S_M(D)$ (a root function, not the fundamental $F_t$), the left side "
     r"of~\eqref{eq:Fcut} below at $\theta = 1$,", 'R1-006 F reused'),
    (r"the largest root disappears in a fold at the critical scale $\lambda_{\mathrm{crit}}$ of "
     r"Theorem~\ref{S-thm:fragility}, while the conditional price variance stays below $2\sigma_F^2$ and the "
     r"effective budget below one.",
     r"the largest root disappears in a fold at the critical scale of Theorem~\ref{S-thm:fragility}, while the "
     r"conditional price variance stays below $2\sigma_F^2$ and the effective budget "
     r"(Theorem~\ref{n:thm_eqreduced}(i)) below one.", 'R1-010 effective budget; R1-011 symbol used once'),
    (r"both $D = 0.80$ and $D = 0.862$ are equilibria of its Gauss economy. We assume the market sits on the largest "
     r"root, the \emph{principal equilibrium}: the one reached continuously from the low-impact no-feedback "
     r"equilibrium as feedback is scaled up (we make no dynamic stability claim for the other roots, whose reversed "
     r"comparative statics the correspondence principle associates with instability under adjustment dynamics not "
     r"modeled here (Samuelson, 1947; Echenique, 2002); and we set aside the high-impact dealer roots); "
     r"Theorem~\ref{n:eqcut} shows that comparative statics reverse on a root below it. For $K \ge 2$ with "
     r"$\max_i r_i > D_{\min}$, further inter-pole branches may exist on $(D_{\min}, \max_i r_i)$, while long-run "
     r"dealer entry may unfold the fixed-$A$ cliff into a smooth schedule (a conjecture; "
     r"Section~\ref{S-sec:mixed_sign}).",
     r"both $D = 0.80$ and $D = 0.862$ are equilibria of its Gauss economy (the first of the hard pair of "
     r"Section~\ref{sec:barrier}). We assume the market sits on the largest root, the \emph{principal equilibrium}: "
     r"the one reached continuously from the low-impact no-feedback equilibrium as feedback is scaled up. We make no "
     r"dynamic stability claim for the other roots; the correspondence principle associates their reversed "
     r"comparative statics with instability under adjustment dynamics not modeled here (Samuelson, 1947; Echenique, "
     r"2002). We set aside the high-impact dealer roots. Theorem~\ref{n:eqcut} shows that comparative statics reverse "
     r"on a root below the principal one. Long-run dealer entry may unfold the fixed-$A$ cliff into a smooth schedule "
     r"(a conjecture; Section~\ref{S-sec:mixed_sign}).", 'R6-032 selection in plain sentences; R1-011; C-25'),
    (r"and rescaled merged weights $\tilde{w}_i = w_i (D - \bar{a})/(D - r_i)$ (with $v_t = \xi_t$, "
     r"$\varepsilon_t \equiv 0$).",
     r"and rescaled merged weights $\tilde{w}_i = w_i (D - \bar{a})/(D - r_i)$ (with $v_t = \xi_t$, "
     r"$\varepsilon_t \equiv 0$). Its budget~\eqref{eq:budget}, $S^* = a^* + \kappa^* \sum_i \tilde w_i/(1 - r_i)$, "
     r"is the \emph{effective budget}.", 'R1-010 effective budget defined'),
    (r"the $r_i$ remain transmission zeros of the equilibrium price response (beside the structural zero at $0$), and "
     r"none cancels.",
     r"the $r_i$ are zeros of the transfer function from flow shocks to the pricing error (its transmission zeros, "
     r"beside the structural zero at $0$), and none cancels.", 'R1-012 transmission zeros'),
    (r"given the dealer primitives prices identify $D = 1 + \bar a - \phi_0$, where $\phi_0$ is the first coefficient "
     r"of the record's autoregressive form (Section~\ref{S-sec:eqcut}), $a^* = \bar a/D$ and "
     r"$\kappa^* = \kappa_-(D)/D$. Thus $M$ remains the exact identifying functional of equilibrium prices.",
     r"given the dealer primitives the pricing-error record identifies $D = 1 + \bar a - \phi_0$, where $\phi_0$ is "
     r"the first coefficient of its autoregressive form $x_t = \sum_{j \ge 0}\phi_j x_{t-1-j} + \kappa^*\xi_t$ "
     r"(Section~\ref{S-sec:eqcut}), $a^* = \bar a/D$ and $\kappa^* = \kappa_-(D)/D$. Thus $M$ remains the minimal "
     r"identifying functional of equilibrium prices.", 'R1-013 autoregressive form; R1-008 one term'),
    (r"\item[(iv)] \emph{The lower bound is preserved (an existence statement).} Given $(a^*, \kappa^*)$, the center",
     r"\item[(iv)] \emph{The lower bound is preserved (an existence statement).} For every $K \ge 2$ and small "
     r"$\Delta\eta$: given $(a^*, \kappa^*)$, the center", 'R1-014 quantifiers'),
    (r"and form a pair requiring $N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$ reset experiments to distinguish.",
     r"and form a pair requiring $N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$ reset experiments to distinguish, with "
     r"$c > 0$ free of $\Delta\eta$.", 'R1-014 constant'),
    (r"Part~(iv) uses the reset experiments of Section~\ref{sec:cost}, a benchmark for what data can reveal rather "
     r"than a description of a running market. The finite-record bound",
     r"The finite-record bound", 'C-16 reset benchmark stated in Section 3'),
    (r"Dealers know the feedback rules, hence $S_M$; we do not derive the equilibrium when dealers must estimate "
     r"them, nor",
     r"We do not derive the equilibrium when dealers must estimate the feedback rules, nor",
     'C-26 hypothesis printed in Theorem 5.1'),
    (r" Dealers anticipate predictable feedback trades in their quotes; this leaves $r_i$ untouched and re-weights "
     r"group $i$ by $(D - \bar{a})/(D - r_i)$, which rises with $r_i$.", "", 'C-26 re-weighting printed twice'),
]

# ---------------------------------------------------------------------------------------------------------------
# Section 6
# ---------------------------------------------------------------------------------------------------------------
_SIM62_HEAD = "We simulate a two-group economy from one stationary record ($a = 0.1$, $\\kappa = 1$, $r_c = 0.45$,"
_SIM62_TAIL = "it does not test the asymptotic exponent $-3$, which is $-(2K-1)$ at $K = 2$.\n\n"


def _move_sim62(t):
    """R2-006 and C-02: the simulation after Theorem 6.2 illustrates the estimator and tests no rate; it goes to the
    supplement, after the Chebyshev note of Section S7, and the main text keeps one sentence."""
    i = t.find(_SIM62_HEAD)
    j = t.find(_SIM62_TAIL, i)
    if i < 0 or j < 0 or t.count(_SIM62_HEAD) != 1:
        raise SystemExit('panel15_1206 [main R2-006]: the simulation paragraph of Section 6.2 was not found')
    para = t[i:j + len(_SIM62_TAIL)].rstrip('\n')
    keep = (r"A simulation of a two-group economy (Section~\ref{S-app:proofs}) shows no trend of the tap error in the "
            r"spacing; it illustrates the estimator and does not test the rate $T^{-1/2}$, which its fitted slope "
            r"($-0.42$) does not reach." "\n\n")
    STATS['main R2-006 simulation moved'] = 1
    return t[:i] + keep + t[j + len(_SIM62_TAIL):], para


COST = [
    (r"Telling them apart with both errors below $1/4$ takes $T \ge c (\Delta\eta)^{-(4K-2)}$ passive observations.",
     r"Telling them apart with both errors at most $1/4$ takes $T \ge c (\Delta\eta)^{-(4K-2)}$ passive "
     r"observations.", 'R2-012 one threshold, 6.1(i)'),
    (r"Telling them apart needs $N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$ experiments.",
     r"Telling them apart with both errors at most $1/4$ needs $N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$ "
     r"experiments.", 'R2-012 threshold, 6.1(ii)'),
    (r"For two groups ($K=2$), halving the memory spread multiplies the required data by $2^6 = 64$;",
     r"In part~(i) $\sigma^2$ is the variance of the news; in parts~(ii)--(iii), and for reset and tap records "
     r"below, it is the variance of the observation noise. For two groups ($K=2$), halving $\Delta\eta$ multiplies "
     r"the required data by $2^6 = 64$;", 'R2-011 two uses of sigma; R6-018'),
    (r"recovers every memory offset and weight to accuracy $\epsilon \in (0, \epsilon_0]$",
     r"recovers every rescaled offset $s_i$ and weight to accuracy $\epsilon \in (0, \epsilon_0]$",
     'R2-003 rescaled offsets'),
    (r"$w_{\min} > 0$, and spacing $\Delta\eta \le \Delta\eta_0$.",
     r"$w_{\min} > 0$, and half-width $\Delta\eta \le \Delta\eta_0$.", 'R6-018 half-width, Theorem 6.2'),
    (r"Positivity bounds the spectral density away from zero and infinity uniformly in the population, so the tap "
     r"error does not depend on the spacing.",
     r"Positivity bounds the spectral density away from zero and infinity uniformly in the population, so the tap "
     r"error does not depend on the spacing. The estimate $\hat S$ uses $a$ but not $\kappa$ (the least-squares "
     r"coefficients are $\kappa\hat k$); $\kappa$ enters the constants and the tap estimates $\hat k$ only.",
     'R2-013 what impact is needed for'),
    (r"a common feedback budget $S = 1 - \epsilon$. The passive Kullback--Leibler (KL) divergence per observation "
     r"then remains bounded by $C(\Delta\eta)^{4K-2}$ uniformly in $0 < \epsilon \le \epsilon_0$ while the common "
     r"persistence $a(\epsilon)$ stays positive,",
     r"a common feedback budget $S = 1 - \varsigma$. The passive Kullback--Leibler divergence per observation then "
     r"remains bounded by $C(\Delta\eta)^{4K-2}$ uniformly in $0 < \varsigma \le \varsigma_0$ while the common "
     r"persistence $a(\varsigma)$ stays positive,", 'R2-011 margin symbol; R6-016 KL'),
    (r" (ratios of the rounded entries in the last two columns of Table~\ref{S-tab:years})", "", 'C-37'),
    (r"Total feedback weight costs at most an extra logarithm and is not parametric "
     r"(Proposition~\ref{S-prop:parametric}), and individual group weights",
     r"Total feedback activity $\sum_i q_i$, the feedback part of the budget, costs at most an extra logarithm and is "
     r"not parametric (Theorem~\ref{S-thm:questions}(i) and Proposition~\ref{S-prop:parametric}), and individual "
     r"group weights", 'R6-001 activity, not weight; R6-002 pointers'),
    (r"The aggregate is cheap and composition is expensive. One price record estimates the feedback budget",
     r"The aggregate is cheap and composition is expensive. One pricing-error record estimates the feedback budget",
     'R6-019 pricing-error record'),
]

# ---------------------------------------------------------------------------------------------------------------
# Section 7
# ---------------------------------------------------------------------------------------------------------------
SUPERVISION = [
    (r"No instrument in force does exactly this, and a common instrument to which desks respond differently is a cut "
     r"whose targets are unknown (Proposition~\ref{T-prop:lucas}). When desks'",
     r"No instrument in force does exactly this. When desks'", 'C-14 one citation in the paragraph'),
    (r"so the rate is a lower bound; Theorem~\ref{S-thm:discvalue} and Proposition~\ref{S-n:relabel} value them.",
     r"so the rate is a lower bound; Theorem~\ref{S-thm:discvalue} and Proposition~\ref{S-n:relabel} give the value "
     r"of tags.", 'R6-024 antecedent'),
    (r"made inside a single experiment; it is a summary, and its parts carry their sources.",
     r"made inside a single experiment; it is a summary, and Section~\ref{S-app:headline} proves parts~(i)--(iii) "
     r"and names their sources.", 'R6-009 sources'),
    (r"Without tags, for convex prudential loss and continuous, convex, label-symmetric cost, uniform scaling is "
     r"minimax over labelings.",
     r"Without tags, for convex prudential loss and continuous, convex, label-symmetric cost, uniform scaling is "
     r"minimax over labelings (Theorem~\ref{S-n:minimax}; this statement does not use the record).",
     'R6-010 minimax clause and its source'),
    (r"Sections~\ref{sec:targeted}--\ref{sec:pilots} develop the separation, and Section~\ref{sec:strategic} asks how "
     r"far tags survive strategic traders.",
     r"Sections~\ref{sec:targeted}--\ref{sec:pilots} develop the separation, Section~\ref{sec:strategic} asks how far "
     r"tags survive strategic traders, and Section~\ref{sec:realinstruments} treats charges, taxes and caps.",
     'R6-035 roadmap'),
    (r"under which the omitted tail beyond lag $L$ is at most $W\bar r^L/(1-\bar r)$. Reset records then estimate $S$ "
     r"to accuracy $\epsilon$ from $O(\sigma^2\kappa^{-2}\epsilon^{-2}\log(1/\epsilon)\log(1/\beta))$ experiments "
     r"(Theorem~\ref{n:separation}(iii)), and one passive record at rate $O(\epsilon^{-2}\log^2(1/\epsilon))$ "
     r"(Theorem~\ref{n:separation}(i)).",
     r"under which the omitted tail of the budget beyond lag $L$ is at most $\rho_L$ of "
     r"Theorem~\ref{n:passiveupper}; Theorem~\ref{n:separation}(i) and~(iii) give the rates.",
     'R6-013 tail bound; R2-002 and C-19 rates printed once'),
    (r"If, for $M_A$, $\partial_D F \ge \nu > 0$ on an interval $[D_\theta - \delta_1, 1]$,",
     r"If, for $M_A$, $\partial_D F(\cdot\,; \theta) \ge \nu > 0$ on an interval $[D_\theta - \delta_1, 1]$,",
     'R2-005 theta in the slope bound, (iii)'),
    (r"and $\partial_D F \ge \nu$ on an interval $[D_\theta - \delta_1, 1]$ with $D_\theta - \delta_1 \ge "
     r"\max(D_{\min}, \bar r) + \mu$. The record's first",
     r"and $\partial_D F(\cdot\,; \theta) \ge \nu$ on an interval $[D_\theta - \delta_1, 1]$ with "
     r"$D_\theta - \delta_1 \ge \max(D_{\min}, \bar r) + \mu$. The record's first",
     'R2-005 theta in the slope bound, (iv)'),
    (r"Theorem~\ref{n:eqcut} holds the dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2)$ fixed, so it "
     r"compares stationary equilibria at fixed dealer primitives, a horizon shorter than dealer entry; the transition "
     r"after a cut is not modeled. Dealer entry over longer horizons is in Section~\ref{S-sec:mixed_sign}.",
     r"Theorem~\ref{n:eqcut} compares stationary equilibria at fixed dealer primitives, a horizon shorter than "
     r"dealer entry (Section~\ref{S-sec:mixed_sign}); the transition after a cut is not modeled.", 'C-31'),
    (r"($\bar a = 0.4$, $A = 0.18824$, $\sigma_F^2 = 1$, $\sigma_\xi^2 = 0.25$, Gauss economy), a $50\%$ cut",
     r"($\bar a = 0.4$, $A = 0.18824$, $\sigma_F^2 = 1$, $\sigma_\xi^2 = 0.25$; Gauss economy with $K = 2$ and "
     r"$r_c = 0.6$), a $50\%$ cut", 'R1-016 population of the example'),
    (r"and two groups at $0$ (the limit $\eta_i = 1$) and $0.93$ share every pre-cut equilibrium object "
     r"($D = 0.953$, $S^* = 0.687$).",
     r"and two groups at $0$ (the limit $\eta_i = 1$) and $0.93$ share every pre-cut equilibrium object "
     r"($D = 0.953$, $S^* = 0.687$; weights in Section~\ref{S-sec:eqcut}).", 'R2-007 weights of the second example'),
    (r" Part~(iv) is the cost: the post-cut budget needs the Stieltjes transform $S_M(z)$ at $z < 1$, which a record "
     r"reveals at a polynomial rather than parametric rate.", "", 'R2-014 and C-11 printed in Theorem 7.3(iv)'),
    (r"$95\%$ intervals $[-0.51, -0.41]$, $[-0.42, -0.32]$, $[-0.45, -0.32]$ from a bootstrap over records and  "
     r"$[-0.62, -0.30]$, $[-0.52, -0.23]$, $[-0.43, -0.36]$ from least squares): consistent",
     r"$95\%$ intervals $[-0.51, -0.41]$, $[-0.42, -0.32]$, $[-0.45, -0.32]$ from a bootstrap over records; "
     r"Section~\ref{S-sec:eqcut} gives the least-squares intervals): consistent", 'C-11 one set of intervals'),
    (r" The minimax exponent $h(D_\theta)/2$ ($0.46$ to $0.47$) concerns populations that grow with $T$ and is no "
     r"benchmark for a fixed two-group population. The error does not grow as spacing shrinks.", "",
     'C-11 benchmark printed in Table 2; R2-008 sentence with no printed number'),
    (r"which Lean shows can all hold together for one group (Table~\ref{S-tab:claims}; none for~(iii)).",
     r"which Lean shows can all hold together for one group (Table~\ref{S-tab:claims}); for~(iii) there is no such "
     r"formal witness.", 'R6-031'),
    (r"so the exponent of Theorem~\ref{n:eqcut}(iv) is $\gamma(\bar r + \mu)$.",
     r"so the $\gamma$ of Theorem~\ref{n:eqcut}(iv) is $\gamma(\bar r + \mu)$.", 'R2-004 factor one half'),
    (r"Keep the setting of Theorem~\ref{n:eqcut}(iv), with $0<\beta<1$ in place of $\beta \in (0, 1/2)$,",
     r"Keep the setting of Theorem~\ref{n:eqcut}(iv), with the record started at date $0$ and $0<\beta<1$ in place of "
     r"$\beta \in (0, 1/2)$,", 'R6-012 index range'),
    (r"for some $\kappa_p > 0$, $F(x; 1) \ge \kappa_p(x - D)$ on $[D, 1]$ (its pre-cut principal root is simple),",
     r"for some constant $\kappa_p > 0$ (not an impact), $F(y; 1) \ge \kappa_p(y - D)$ for $y \in [D, 1]$ (its "
     r"pre-cut principal root is simple),", 'R6-014 constant and dummy variable'),
    (r" The rate survives; the constants do not (Section~\ref{sec:returnsvserrors}).",
     r" Section~\ref{sec:returnsvserrors} compares the constants.", 'C-18 sentence printed in Section 7.5'),
    (r"Returns carry $2{,}900$ to $20{,}400$ times less Fisher information about the truncated series "
     r"$\sum_{j<L}\phi_j z^{-(j+1)}$ that enters $S_M$.",
     r"Returns carry $2{,}900$ to $20{,}400$ times less Fisher information about the truncated series "
     r"$\sum_{j<L}\phi_j z^{-(j+1)}$ that enters $S_M$ (lag depths $L \in \{8, 13, 20\}$ and $z \in \{D_\theta, "
     r"0.75\}$; $5{,}500$ to $20{,}400$ at $D_\theta$, and the gap grows with $L$, "
     r"Section~\ref{S-sec:exactrate}).", 'R2-009 and R3-017 Fisher range'),
    (r" & Pricing errors $x_t$ (as defined) & Returns $\Delta p_t$ (as defined)\\",
     r" & Pricing errors $x_t$ & Returns $\Delta p_t$\\", 'R6-022 header'),
    (r"Fisher information, depths 8, 13, 20 &", r"Fisher information, lag depths $L = 8$, $13$, $20$ &",
     'R2-009 depths are lag depths'),
    (r"The realization and the returns estimator's depth rule (an oracle choice) are in "
     r"Section~\ref{S-sec:exactrate}.",
     r"The returns estimator's depth rule (an oracle choice) is in Section~\ref{S-sec:exactrate}.",
     'R6-004 where the realization is'),
    (r" The realization is a numerical example (Section~\ref{S-sec:eqcut}); the size of the penalty grows with "
     r"$\sigma_F/\sigma_e = 4.6$ (the standard deviations of fundamental news and of the pricing-error innovation), "
     r"a free choice of its primitives.", "", 'C-18 note sentence printed in Section 7.5'),
    (r"\textbf{Setting for Theorem~\ref{n:pilot}.} Fix known $(a, \kappa)$, a memory bound $\bar r < 1$ and total "
     r"merged weight at most $\bar W$,",
     r"\textbf{Setting for Theorem~\ref{n:pilot}.} Fix known $(a, \kappa)$, a positive population ($w_i \ge 0$), a "
     r"memory bound $\bar r < 1$ and total merged weight at most $\bar W$,", 'R3-001 positive population'),
    (r"each recording kernel taps with independent $N(0, \sigma^2)$ noise (or, by Theorem~\ref{n:passiveupper}, one "
     r"passive record in each regime).",
     r"each recording kernel taps with independent $N(0, \sigma^2)$ noise (taps, not the impulse responses of "
     r"Theorem~\ref{n:separation}: hence $\kappa^2$ below against $\kappa^{-2}$ there, and the hard pairs' tap gap is "
     r"of the same order as their response gap) or, by Theorem~\ref{n:passiveupper}, one passive record in each "
     r"regime.", 'R2-001 and R3-002 tap records'),
    (r"The analogy is loose: that pilot varied a market rule across stocks",
     r"The analogy is loose: those pilots varied a market rule across stocks", 'R5-007 two pilots'),
    (r"Without tags the uniform cut is minimax, at every record length, because labels are exchangeable;",
     r"Without tags and at fixed impact and persistence the uniform cut is minimax, at every record length, because "
     r"labels are exchangeable;", 'R3-009 fixed impact'),
    (r"so for a convex prudential loss and a convex, label-symmetric cost, averaging any policy",
     r"so for a convex prudential loss and a continuous, convex, label-symmetric cost, averaging any policy",
     'R3-009 one list of cost conditions'),
    (r"Verified class tags remove the spacing penalty for class weights, though not for memory rates "
     r"(Theorem~\ref{S-thm:discvalue}), and each tag lowers the exponent by four while two groups stay untagged "
     r"(Theorem~\ref{S-thm:partial}).",
     r"Each tag lowers the exponent by four while two groups stay untagged (Theorem~\ref{S-thm:partial}).", 'C-32'),
    (r"False labels carry no fine, and routing is invisible in the tags; an owner-linked audit trail prevents "
     r"routing. Let $V_C(c_{\mathrm{R}})$",
     r"False labels carry no fine, and routing is invisible in the tags; an owner-linked audit trail prevents "
     r"routing. Welfare is $n_{\mathcal{H}}$ and $n_{\mathcal{B}}$ times the retained activity of each class, less "
     r"the resources spent on routing. Let $V_C(c_{\mathrm{R}})$", 'R3-003 welfare'),
    (r"The game concerns detectability only; crowding toward a longer memory raises the group's activity, and so the "
     r"budget. In~(iii) the supervisor values detection only; one that also values each unit of deterred distance "
     r"$\delta_0 - \delta^*$ at $v_c$ monitors",
     r"Crowding (a smaller $\delta$) is how the group hides. The game concerns detectability only; crowding toward a "
     r"longer memory raises the group's activity, and so the budget. In~(iii) the supervisor chooses the test's "
     r"level $\alpha$, its \emph{monitoring level} ($\alpha = 0$ is no monitoring), at a cost, and is paid per unit "
     r"of power above size, so it values detection only; one that also values the distortion it deters, at $v_c$ per "
     r"unit of the distance $\delta_0 - \delta^*$ the group gives up, monitors",
     'R3-004 monitoring level; R3-005 deterred distance'),
    (r"the supervisor's information $J^* = cN(\delta^*)^n$ falls like $N^{-2/(n-2)}$ ($N^{-1}$ in the benchmark) and "
     r"detection falls to $\alpha$.",
     r"the supervisor's information $J^* = cN(\delta^*)^n$ is at most of order $N^{-2/(n-2)}$ ($N^{-1}$ in the "
     r"benchmark; of that exact order for the one-sided Gaussian test, "
     r"Proposition~\ref{S-prop:endogenous_supervisor}(i)) and detection falls to $\alpha$.",
     'R3-006 upper bound and exact order'),
    (r"Let $V^* > 0$ be the value of an owner-linked record.",
     r"Let $V^* > 0$ be the value of an owner-linked record: the welfare gain from knowing whether the group is "
     r"present (Theorem~\ref{S-n:recordvalue}).", 'R3-004 value of a record'),
    (r"$\tau$ is a proportional tax, $\nu$ a quadratic charge and $c$ a turnover cap "
     r"(Section~\ref{S-app:instruments}); $\mathcal{T}$ is local to this subsection",
     r"$\tau$ is a proportional tax, $\nu$ a quadratic charge and $c$ a turnover cap "
     r"(Section~\ref{S-app:instruments}); $\mathcal{T}$, $\nu$ and $c$ are local to this subsection",
     'R6-014 local symbols'),
    (r"In the reset model of Theorem~\ref{n:cost}, under a common reference law, there are moment-matched pairs",
     r"In the reset model of Theorem~\ref{n:cost}, with the same noise law in both populations, there are "
     r"moment-matched pairs", 'R3-007 common reference law'),
    (r"telling them apart with both error probabilities below $1/4$ takes $N \ge c_* \sigma^2 "
     r"(\Delta\eta)^{-(4K-2)}$ records.",
     r"telling them apart with both error probabilities at most $1/4$ takes $N \ge c_* \sigma^2 "
     r"(\Delta\eta)^{-(4K-2)}$ records.", 'R2-012 threshold, 7.8(ii)'),
]

# ---------------------------------------------------------------------------------------------------------------
# Section 8.1, Section 8.3 and the takeaway (outside the scope of the Taiwan claims)
# ---------------------------------------------------------------------------------------------------------------
STAKES = [
    (r"Feedback is then $40\%$ to $70\%$ of the budget, against about $0.2\%$ in Taiwan "
     r"(Section~\ref{sec:taiwan}).",
     r"Feedback is then $40\%$ to $70\%$ of the budget, a contribution of $0.2$ to $0.69$, against about $0.002$ to "
     r"$0.003$ in Taiwan (Section~\ref{sec:taiwan}).", 'R4-005 contributions compared'),
    (r"a uniform cut that removes the same $53\%$ of activity as the missing halt leaves",
     r"a uniform cut that removes the same $53\%$ of activity as the halt that misses leaves", 'R6-030'),
    (r" Nearness to instability thus accounts for about three quarters of the reduction, in logarithms, in this "
     r"construction. The record stays far beyond any daily sample. In variance the cost of the miss is moderate in "
     r"this construction (at most $19\%$). Budget and feedback share rise together along the table, which cannot "
     r"separate them; Taiwan's feedback share is $0.2\%$.",
     r" The split between the two steps depends on their order, and the first also nearly doubles impact, so we do "
     r"not attribute the reduction to either. The record stays far beyond any daily sample. Budget and feedback "
     r"share rise together along the table, which cannot separate them.",
     'R4-002 path-dependent attribution removed; C-40; C-44'),
    (r"the no-action and uniform-cut columns are for the first economy.",
     r"the no-action and uniform-cut columns are for the first economy (economy~0 in "
     r"Figure~\ref{fig:intervention}), in which the halt misses.",
     'R6-020 which economy'),
]

EVIDENCE = [
    (r"Class positions pin down persistence that prices leave open in all $20$ CFTC markets of two samples ($8$ and "
     r"$12$), but the registered tests of which class is more persistent are mixed: of the four CFTC tests two pass "
     r"(the trend-following prediction holds in $11$ of $12$ markets, the less persistent one in $6$ of $8$) and two "
     r"fail ($4$ of $8$; $3$ of $12$), as do the tests that flows pin persistence ($3$ of $8$) and of a second "
     r"memory root ($2$ of $8$), and $6$ of the $11$ registered Binance tests fail ($1$ more is not supported). Of "
     r"the $21$ recorded class-report outcomes, $9$ pass, and of the $19$ registered ones, $8$ pass; $2$ of the "
     r"$19$,",
     r"Class positions pin down persistence that prices leave open in all $20$ CFTC markets of two samples ($8$ and "
     r"$12$), in two tests that both pass, but the four registered tests of which class is more persistent are mixed (two "
     r"pass, two fail), and two tests on flows, not positions, fail: whether flows pin down persistence ($3$ of $8$ "
     r"markets) and a second memory root ($2$ of $8$). So $4$ of the $8$ CFTC tests pass; of the $11$ registered "
     r"Binance tests $4$ pass, $6$ fail and $1$ is not supported, and of $2$ exploratory Binance checks $1$ passes. "
     r"Of the $21$ recorded class-report outcomes, $9$ pass, and of the $19$ registered ones, $8$ pass; $2$ of the "
     r"$19$,", 'R4-015 tally that can be rebuilt; R6-029; C-21'),
    (r"According to the staff report, the decline began with an automated program that sold",
     r"According to the staff report, the rapid decline followed an automated program that sold",
     'R5-006 the market was already falling'),
    (r"while the uniform cut meets it (the ceiling is placed between the post-halt budgets, so the halt's outcome is "
     r"uncertain by construction). In daily",
     r"while the uniform cut meets it. In daily", 'C-24 clause printed in the same sentence'),
    (r"(about $2 \times 10^5$ to $3 \times 10^7$ across specifications and runs; $1.8 \times 10^5$ to "
     r"$3.3 \times 10^7$ in a parameter bootstrap), which is the gap the separation is about. In the 2010 and 2014 "
     r"episodes the size of the move was visible in prices, and the composition took account-level records.",
     r"(about $2 \times 10^5$ to $3 \times 10^7$ across the specifications and runs of "
     r"Section~\ref{S-app:barrier} and Table~\ref{S-tab:p1m_sensitivity}; $1.8 \times 10^5$ to $3.3 \times 10^7$ in "
     r"a parameter bootstrap; the whole tagged panel itself carries only $0.22$ nats), which is the gap the "
     r"separation is about.",
     'R4-001 range with its source; R4-017; C-04 sentence printed 13 lines above'),
]

# ---------------------------------------------------------------------------------------------------------------
# Section 8.2 (inside the scope of verify_taiwan_numbers.py; the claims file is updated with it)
# ---------------------------------------------------------------------------------------------------------------
TAIWAN = [
    (r"(the dealers' proprietary-account series, $\hat w = +0.00295$, $95\%$ interval $[-0.00031, 0.00677]$, which "
     r"contains zero)",
     r"(for the dealers' proprietary-account series alone, $\hat w = +0.00295$, with a $95\%$ interval "
     r"$[-0.00031, 0.00677]$ that contains zero)", 'R6-027'),
    (r"the data reject the common impact (see the qualifications below).}",
     r"the data reject the common impact, and least squares is inconsistent for the rules under the serial "
     r"correlation found post hoc (first and fourth qualifications below).}", 'R4-008 Table 4 caption'),
    (r" It is a plug-in value at the point estimates under the common impact that the data reject. A post hoc "
     r"bootstrap",
     r" Both rates hold the impact and the non-feedback law fixed. The tagged record is prices and the three class "
     r"flows, and its comparator gives all classes one memory with free weights, so its rate measures a difference "
     r"in the rules' feedback terms and can be small although Table~\ref{tab:taiwan} estimates the flow "
     r"persistences tightly. A post hoc bootstrap",
     'R4-003 what the tag rate measures; C-43'),
    (r"that takes at least $2.7 \times 10^9$ years of prices for one stock ($9.1 \times 10^6$ years for 300 "
     r"independent stocks; with the bootstrap interval of the price rate, $5 \times 10^8$ to $6 \times 10^{11}$ "
     r"years for one stock), against $5{,}700$ years of tags ($19$ years for 300 stocks).",
     r"that takes at least $2.7 \times 10^9$ years of prices for one stock, against $5{,}700$ years of tags.",
     'R4-004 and C-22 conversions that assume independent stocks'),
    (r" ($0.31$ when the rate is applied to the $242{,}234$ tagged rows, those with a complete filtered history for "
     r"all three classes, rather than to all stock-days)", "", 'C-22 second row count'),
    (r" (on the panel of Table~\ref{tab:taiwan}; Table~\ref{S-tab:p1m_sensitivity} reports the re-extracted panel)",
     "", 'C-33 panels are named in the protocol paragraph'),
    (r" ($4.8 \times 10^{5}$ in that table's re-extracted baseline)", "", 'C-33 re-extracted baseline'),
    (r"\item \emph{Targeted halt.} With tags, halting foreign feedback lowers the budget by $0.0014$",
     r"\item \emph{Targeted halt.} Under the rules of Table~\ref{tab:taiwan}, halting foreign feedback lowers the "
     r"budget by $0.0014$", 'R4-007 conditional on the rules'),
    (r"while a uniform cut removes $0.0016$ to $0.0018$.",
     r"while removing all feedback takes off $0.0016$ to $0.0018$.", 'R4-006 which cut'),
    (r"and the range widens to $[0, 0.028]$, the cap on each class's contribution.",
     r"and the range widens to $[0, 0.028]$, the cap the search puts on each class's contribution "
     r"($1 - \sum_j \hat a_j$, the room below one that the price persistence leaves).", 'R4-006 the cap'),
    (r"Third, the calendar-year conversions assume cross-stock independence, and dealers' negative $w_D$,",
     r"Third, the whole-panel nats assume cross-stock independence, which the intervals of Table~\ref{tab:taiwan} "
     r"speak against (they are roughly $6$ to $27$ times as wide as independent sampling of an autoregressive "
     r"coefficient would give), and dealers' negative $w_D$,",
     'R4-004 dependence across stocks'),
    (r"and the foreign contribution $0.0012$ at the impact of Table~\ref{tab:taiwan}.",
     r"and the foreign contribution $0.0012$ at the impact of Table~\ref{tab:taiwan}; the information ratio and its "
     r"interval were not recomputed under these errors.", 'R4-008 ratio not recomputed'),
    (r"The calibration protocol was written on 21~November 2026, after the holdout readout of 8~November; the "
     r"equal-impact Wald test and the decoupled-memory check are not registered. Table~\ref{tab:taiwan} and the "
     r"plug-in ratio use that run's panel",
     r"Table~\ref{tab:taiwan} and the plug-in ratio follow a protocol fixed before their run but written on "
     r"21~November 2026, after the holdout readout of 8~November and after the 2013--2016 files were first "
     r"downloaded; it is not a registration, and the equal-impact Wald test and the decoupled-memory check are "
     r"outside it. Table~\ref{tab:taiwan} and the plug-in ratio use the panel of the protocol's run",
     'R4-009 status of Table 4'),
    (r"The registered premise has same-day flows ($d = 0$), the calibration $d = 1$, and the forecast design fits "
     r"either.",
     r"The registered premise has same-day flows (a lag $d = 0$ of the flow response), the calibration $d = 1$, and "
     r"the forecast design fits either.", 'R6-016 d defined'),
    (r"Our registered 2019--2023 out-of-sample holdout (its protocol committed to the authors' repository, whose "
     r"history is available on request, after the holdout period had ended and before its data were requested, with "
     r"four protocol amendments (A1--A4) and one readout amendment (R1): R1, made after the outcome was known, moved "
     r"the test out of the abstract; A4 changed the reading of an index-row label after the holdout files were in "
     r"hand and before the statistic was computed; and A3 altered the pre-specified check; "
     r"Section~\ref{S-sec:p1t}) asks whether the price deviation improves out-of-sample forecasts of a class's own "
     r"tagged flow beyond the flow's two lags.",
     r"Our registered 2019--2023 out-of-sample holdout asks whether the price deviation improves out-of-sample "
     r"forecasts of a class's own tagged flow beyond the flow's two lags; the primary class is Foreign (foreign "
     r"investors and foreign dealers; $284$ stocks qualify). Its protocol was committed to the authors' repository, whose history is available on "
     r"request, after the holdout period had ended and before its data were requested, with four protocol "
     r"amendments (A1--A4) and one readout amendment (R1): R1, made after the outcome was known, moved the test out "
     r"of the abstract; A4 changed the reading of an index-row label after the holdout files were in hand and before "
     r"the statistic was computed; and A3 altered the pre-specified check before the holdout data were requested "
     r"(Section~\ref{S-sec:p1t}). Coefficients are fitted per stock on the $1{,}000$ trading days before the "
     r"holdout and held fixed, and intervals come from a stationary bootstrap over dates. The verdict is supportive "
     r"if the one-sided bootstrap $p$ is below $0.05$ and the $95\%$ interval lies above zero; the smallest effect "
     r"of interest is $0.0035$.", 'R6-033 question first; R4-010 and R4-011 terms of the registered test'),
    (r"and does not improve those of dealers' own flow ($\bar R^2_{\mathrm{OOS}} = -0.0025$).",
     r"and does not improve those of dealers' own flow ($\bar R^2_{\mathrm{OOS}} = -0.0025$, "
     r"$[-0.0055, 0.0008]$).", 'R4-011 dealer interval'),
    (r"Two other registered outcomes are uninformative about the calibration: the per-stock foreign persistence "
     r"estimates lie outside $(-1, 1)$ for $286$ of $293$ stocks (median $2.54$, interquartile range "
     r"$[-5.54, 6.69]$), as they do in the fit period (median $1.32$), which points to weak per-stock instruments "
     r"rather than to an out-of-sample failure, and the registered quantitative prediction shows no agreement, with "
     r"few usable stocks (Table~\ref{S-tab:p1t_all}). By calendar year",
     r"Two other registered outcomes, the per-stock persistence estimates and the registered quantitative "
     r"prediction, are uninformative about the calibration (Table~\ref{S-tab:p1t_all} gives them). By calendar year",
     'R4-014 unlabelled post hoc reading removed; C-07'),
    (r" Figure~\ref{S-fig:twse_sensitivity}A also shows two post hoc analyses, which are not registered. In the "
     r"words fixed before the holdout was opened:",
     r" In the words fixed before the holdout was opened:", 'C-07 figure pointer'),
    (r"but its pre-specified diagnostic attributes the gain to reverse causality.''" "\n\n"
     r"A post hoc reading, not part of the registered text: by the registered rule the check itself is inconclusive "
     r"(Table~\ref{S-tab:p1t_all}), since its interval contains both zero and the smallest effect of interest, and "
     r"at the power computed next it can neither confirm nor exclude feedback of the estimated size; its mean is "
     r"negative while $67.6\%$ of stocks have a positive value (median $0.0118$). A post hoc simulation,",
     r"but its pre-specified diagnostic attributes the gain to reverse causality.''" "\n\n"
     r"A post hoc reading, not part of the registered text, finds that the check cannot carry ``attributes'': by the "
     r"registered rule the check itself is inconclusive (Table~\ref{S-tab:p1t_all}), since its interval contains "
     r"both zero and the smallest effect of interest, and at the power computed next it can neither confirm nor "
     r"exclude feedback of the estimated size. A post hoc simulation,",
     'R4-013 which reading stands; C-01 per-stock detail is in Table S9'),
    (r"Against foreign feedback of the estimated size, their expected values are $0.0038$ and $-0.0011$. At the "
     r"realized standard errors ($0.011$ and $0.012$), their power was therefore about $10\%$ and $4\%$.",
     r"Against foreign feedback of the estimated size, their expected values are $0.0038$ and $-0.0011$ (the same "
     r"with $4$ and with $200$ simulated panels). At the realized standard errors ($0.011$ and $0.012$), their "
     r"one-sided $5\%$ power was therefore about $10\%$ and $4\%$.", 'R4-012 test level and panels'),
    (r"In the same simulation ($4$ panels per value; $3.0$ with $200$ panels) feedback $2.9$ times the estimate "
     r"reproduces the observed gain. The check's expected value levels off near $0.017$, just above the upper end of "
     r"its $95\%$ interval ($0.0165$) and below its $80\%$-power level ($0.031$) up to $10$ times the estimate, so "
     r"it has less than $80\%$ power against feedback up to $10$ times the estimate and does not separate reverse "
     r"causality from feedback on the level of $x$, though its observed upper bound lies below the expected value "
     r"for feedback above about $8.4$ times it; the simulated loop also lacks the same-day impact that the check "
     r"targets.",
     r"In the same simulation feedback $2.9$ times the estimate ($3.0$ with $200$ panels per value instead of $4$) "
     r"reproduces the observed gain. The check has less than $80\%$ power against feedback up to $10$ times the "
     r"estimate, so it does not separate reverse causality from feedback on the level of $x$ "
     r"(Section~\ref{S-sec:p1t} gives its expected values; the simulated loop also lacks the same-day impact that "
     r"the check targets).", 'R6-028; C-01 detail is in Section S18'),
]

# ---------------------------------------------------------------------------------------------------------------
# Section 9 and the Declarations
# ---------------------------------------------------------------------------------------------------------------
CLOSING = [
    (r" For a passive record, approaching instability lowers that cost by at most a bounded factor. Crossing the "
     r"line takes", r" Crossing the line takes", 'C-06 bounded factor printed three times'),
    (r"and, in partial equilibrium, a small charge on desks with common, known preferences; not for a halt, nor for "
     r"exit taxes and binding caps to accuracy of order $\Delta\eta$ (Theorem~\ref{n:instruments}); we do not rank it "
     r"against inaction or a halt under a welfare criterion; a common instrument to which desks respond differently "
     r"is not such a cut, and its effect is learned only under it (Proposition~\ref{T-prop:lucas}).",
     r"and, in partial equilibrium, a small charge on desks with common, known preferences. They do not for a halt, "
     r"nor, in the reset benchmark, for exit taxes and binding caps to accuracy of order $\Delta\eta$ "
     r"(Theorem~\ref{n:instruments}). We do not rank the uniform cut against inaction or a halt under a welfare "
     r"criterion, and a common instrument to which desks respond differently is not such a cut "
     r"(Proposition~\ref{T-prop:lucas}).", 'R6-034 sentence split; R3-007 reset benchmark; C-14'),
    (r"so the default needs the principal equilibrium and the low-impact dealer root",
     r"so the cut's direction needs the principal equilibrium and the low-impact dealer root",
     'R3-022 the default, first use'),
    (r"so the default rests on that assumption.", r"so that conclusion rests on that assumption.",
     'R3-022 the default, second use'),
    (r"Theorem~\ref{S-n:paradox} fixes the test; with an optimizing supervisor paid for detection only, high stakes "
     r"give Stackelberg collapse (no monitoring) under commitment and randomized auditing in the simultaneous game "
     r"(Proposition~\ref{S-prop:endogenous_supervisor}; one that values deterrence monitors, "
     r"Proposition~\ref{T-prop:deterrence}).",
     r"Theorem~\ref{S-n:paradox} fixes the test; Theorem~\ref{n:crowding}(iii) lets the supervisor choose it "
     r"(Stackelberg collapse, no monitoring, under commitment when it is paid for detection only).",
     'R3-021 and C-06 optimizing supervisor stated once, in Theorem 7.7(iii)'),
    (r"passive capital is price-inelastic, and there is one asset and one venue; Theorem~\ref{n:suff} needs none of "
     r"this, and",
     r"passive capital is price-inelastic, and there is one asset and one venue; apart from the last, "
     r"Theorem~\ref{n:suff} needs none of this, and", 'R1-015 and R3-023 one asset and one venue'),
    (r"Section~\ref{S-sec:scope} also reports tests on Binance public futures data",
     r"Section~\ref{S-sec:prespec_summary} and Table~\ref{T-tab:prespec} also report tests on Binance public futures "
     r"data", 'R4-016 one pointer for the class-report tests'),
    (r"Checks by AI tools are not independent review.\par\medskip",
     r"Checks by AI tools are not independent review. Lean~4 checks certify the formal statements listed in "
     r"Table~\ref{S-tab:claims}, not their correspondence with the prose, empirical validity, or novelty."
     r"\par\medskip", 'R6-039 sentence moved to the research declaration'),
    (r"take full responsibility for the content of the publication. Lean~4 checks certify the formal statements "
     r"listed in Table~\ref{S-tab:claims}, not their correspondence with the prose, empirical validity, or novelty.",
     r"take full responsibility for the content of the publication.", 'R6-039 sentence moved'),
]

# ---------------------------------------------------------------------------------------------------------------
# Further cuts of sentences printed elsewhere (R6 Part B), which hold the main text at 40 pages
# ---------------------------------------------------------------------------------------------------------------
TRIM = [
    (r" In Theorem~\ref{n:pilot}, part~(i) is the lower bound of Proposition~\ref{n:target}(ii)--(iii), part~(ii) a "
     r"near-parametric estimate of a tap sum, and part~(iii) follows from Theorem~\ref{n:cost}(iii); part~(iv), the "
     r"correction in the dealer equilibrium, does not.", "", 'C-09 sources named in Theorem 7.5'),
    (r" The budget here is an effective-persistence statistic; whether the distance to the fold is learnable is "
     r"open. The cut's effect depends", r" The cut's effect depends", 'C-17 stated under Which ceiling'),
    (r"is the natural case when the fundamental is itself measured, as for a fund against its net asset value or a "
     r"futures contract against spot.",
     r"is the natural case when the fundamental is itself measured.", 'C-34 examples printed in Remark 5.2'),
    (r" (one group: read off its first two taps)", "", 'C-41'),
    (r" (applying it needs a record that tells feedback flow from other flow)", "", 'C-06 stated in Section 7.1'),
    (r"with sub-minute dynamics outside the model (Section~\ref{sec:model}), and illustrate only that prices show "
     r"size, not identity.",
     r"with sub-minute dynamics outside the model (Section~\ref{sec:model}).", 'C-04 clause printed twice'),
]

SUPP_SIM_ANCHOR = (r"The factor $\beta^{-1}$ in the record length comes from Chebyshev's inequality")


def main_text(t):
    t = _apply(t, INTRO, 'main')
    t = _apply(t, MODEL, 'main')
    t, sim = _move_sim62(t)
    t = _apply(t, COST, 'main')
    t = _apply(t, SUPERVISION, 'main')
    t = _apply(t, STAKES, 'main')
    t = _apply(t, TAIWAN, 'main')
    t = _apply(t, EVIDENCE, 'main')
    t = _apply(t, CLOSING, 'main')
    t = _apply(t, TRIM, 'main')
    return t, sim


def supplement(t, sim):
    """The simulation paragraph taken out of Main Section 6.2 goes before the Chebyshev note of the supplement, with
    its reference to the main theorem rewritten for the supplement's label prefix."""
    c = t.count(SUPP_SIM_ANCHOR)
    if c != 1:
        raise SystemExit(f'panel15_1206 [supp simulation]: expected 1 anchor, found {c}')
    para = sim.replace(r"Theorem~\ref{n:passiveupper}", r"Main Theorem~\ref{M-n:passiveupper}")
    para = ("\\paragraph{A simulation of the passive estimator (moved from Main Section~\\ref{M-sec:passive}).} "
            + para + "\n\n")
    i = t.find(SUPP_SIM_ANCHOR)
    k = t.rfind("\n\n", 0, i) + 2
    STATS['supp simulation received'] = 1
    return t[:k] + para + t[k:]


def apply(main, supp, tech):
    main, sim = main_text(main)
    supp = supplement(supp, sim)
    return main, supp, tech
