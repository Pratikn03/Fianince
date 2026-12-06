"""Seventh revision pass: the findings of the blind panel's sixth round (6 December 2026).

Seven AI review passes (not independent review) read Paper1_SSRN.pdf, the Technical Appendix and the Lean files of
commit 52e4d945 line by line; the reports are in the git-ignored BLIND_PANEL_REVIEW_ROUND6.md. Applied by
master_1204.apply after panel6_1205.apply and before signoff_1204.apply. Every replacement is counted. Text inside
sections that modules generate (and that plan tests compare with the module) is edited in the module
(thm74_audit_1204, master_1204, instruments_1204).
"""
STATS = {}


def _r(t, old, new, who, n=1):
    c = t.count(old)
    if c != n:
        raise SystemExit(f'panel7_1206 [{who}]: expected {n} of {old[:100]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t.replace(old, new)


def _apply(t, edits, doc):
    for e in edits:
        old, new, who = e[:3]
        t = _r(t, old, new, f'{doc} {who}', e[3] if len(e) > 3 else 1)
    return t


# ------------------------------------------------------------------------------ R3: Lean register --------------------
LAW_OLD = r"Thm.~\ref{M-n:exactrate} & for finite populations"
LAW_NEW = r"Thm.~\ref{M-n:exactrate} & from the stationary Gaussian law of the record, for finite populations"
HYP_OLD = r"& harmonic measure defined by the Dirichlet problem; (ii): memory rates not all equal to $\bar r$,"
HYP_NEW = r"& (ii): memory rates not all equal to $\bar r$ and not all $0$,"
PAPER_OLD = r"& populations that are not finitely supported; the paper's two-stage estimator in~(iii);"
PAPER_NEW = (r"& the step from the equilibrium recursion to the stationary Gaussian law of the record; populations that are "
             r"not finitely supported; the paper's two-stage estimator in~(iii);")
DIRICHLET_OLD = r"$h$ equals the harmonic measure (Dirichlet problem) on $(\bar r,1)$, and"
DIRICHLET_NEW = (r"$h$ equals the harmonic measure, defined by the Dirichlet problem, whose solution Lean shows exists and "
                 r"is unique, on $(\bar r,1)$, and")

MAIN_R3 = [
    # R3-001, R3-002 (R6-009, R6-010): the verification note
    (r"Lean~4 proves the 32 declarations cited for it, and six supporting ones, from Lean's three standard axioms",
     r"Lean~4 proves the 32 declarations cited for it and four supporting theorems, and the two estimators it defines "
     r"elaborate, from Lean's three standard axioms", 'R3-002'),
    (r"Section~\ref{T-app:thm74audit} lists the differences and the two steps proved on paper only "
     r"(Section~\ref{S-sec:exactrate}), which the Lean proof does not use.",
     r"Section~\ref{T-app:thm74audit} lists the differences and every step argued on paper only, including the step "
     r"from the recursion to the Gaussian law of the record, where the Lean statements start.", 'R3-001'),
]

LAW73_OLD = r"& (iii): the derivative bound, which Lean takes as a hypothesis;"
LAW73_NEW = (r"& (iii): the derivative bound, which Lean takes as a hypothesis; (iv): the step from the recursion to the "
             r"stationary Gaussian law of the record;")

SUPP_R3 = [
    (LAW_OLD, LAW_NEW, 'R3-001 law'),
    (LAW73_OLD, LAW73_NEW, 'R7-001 7.3'),
    (HYP_OLD, HYP_NEW, 'R3-010'),
    (PAPER_OLD, PAPER_NEW, 'R3-001 on paper'),
    (DIRICHLET_OLD, DIRICHLET_NEW, 'R3-010 Lean column'),
    # R3-011
    (r"\caption{Claims register (declaration names are in Table~\ref{T-tab:claims_full}):",
     r"\caption{Claims register (declaration names are in Table~\ref{T-tab:claims_full}, and for Main "
     r"Theorem~\ref{M-n:instruments} in Table~\ref{T-tab:newlean}):", 'R3-011 caption'),
    # R3-012
    (r"Thm.~\ref{M-n:instruments} (Prop.\ \ref{thm:instruments}) & the desk's optimum under a tax, a charge and a cap; "
     r"the incidence under a charge and a longer revision cycle; (i): the error of the estimated reduction, given bounds "
     r"on the sampling errors of the taps and of the fitted incidence; (ii)--(iii), every $K \ge 2$:",
     r"Thm.~\ref{M-n:instruments} (Prop.\ \ref{thm:instruments}) & the desk's optimum under a tax, a charge and a cap; "
     r"the incidence under a charge and a longer revision cycle; (i): the error of the estimated reduction, given bounds "
     r"on the sampling errors of the taps and of the fitted incidence; Theorem~\ref{M-n:instruments}(ii)--(iii) "
     r"(Proposition~\ref{thm:instruments}(iii)--(iv)), every $K \ge 2$:", 'R3-012'),
]

TECH_R3 = [
    (LAW_OLD, LAW_NEW, 'R3-001 law'),
    (LAW73_OLD, LAW73_NEW, 'R7-001 7.3'),
    (HYP_OLD, HYP_NEW, 'R3-010'),
    (PAPER_OLD, PAPER_NEW, 'R3-001 on paper'),
    # R3-013 (R6-013): what Lean checks about the sniping shares, and the conjecture itself
    (r"the residual sniping share on entering it is $\min(1, \Delta_{\mathrm{lat}}/\tau_{\mathrm{jitter}})$ and rises as "
     r"the window runs (Lean checks only that these shares lie in $[0, 1]$).",
     r"the residual sniping share on entering it is $\min(1, \Delta_{\mathrm{lat}}/\tau_{\mathrm{jitter}})$ and rises as "
     r"the window runs.", 'R3-013 statement'),
    (r"\end{enumerate}" "\n" r"\end{conjecture}" "\n"
     r"The deterministic call-auction, permutation-invariance, order-splitting, kernel-convolution, clearing-price "
     r"monotonicity, and sniping-fraction claims are formalized in Lean~4; the statements about stochastic clock "
     r"distributions are argued informally and not proved.",
     r"  \item[(iii)] \emph{The conjecture.} With batch durations drawn from either clock and order books that evolve "
     r"in continuous time within each batch, the record of batch clearing prices depends on the trader population "
     r"only through the kernel $k_m = \sum_i w_i r_i^m$, as in Main Theorem~\ref{M-n:suff}, for every population whose "
     r"orders clear on the uncongested branch." "\n"
     r"\end{enumerate}" "\n" r"\end{conjecture}" "\n"
     r"The deterministic call-auction, permutation-invariance, order-splitting, kernel-convolution and clearing-price "
     r"monotonicity claims of~(i) and~(ii) are formalized in Lean~4, and Lean checks that a sniping share "
     r"$\Delta_{\mathrm{lat}}/W$ lies in $[0, 1]$ and decreases strictly in the window length $W$. The probabilities "
     r"under the exponential and uniform clocks in~(ii) are elementary and argued informally; part~(iii) is open.",
     'R3-013 R6-013'),
    (r"Parts~(i) and~(ii) below hold for a fixed batch on a fixed clearing branch, and their algebra is machine-checked "
     r"(Table~\ref{tab:newlean}). The conjecture is that kernel sufficiency survives the stochastic batch clocks and "
     r"continuous-time book dynamics, which we do not model.",
     r"Parts~(i) and~(ii) below hold for a fixed batch on a fixed clearing branch, and their algebra is machine-checked "
     r"(Table~\ref{tab:newlean}). Part~(iii) is the conjecture: that kernel sufficiency survives the stochastic batch "
     r"clocks and continuous-time book dynamics, which we do not model.", 'R6-013 lead'),
]

# ------------------------------------------------------------------------------ R6: economics and policy -------------
MAIN_R6 = [
    # R6-001: the variance cost tracks nearness to instability along the table, not the share alone
    (r"In variance the cost of the miss is moderate in this construction (at most $19\%$). It grows with the share of "
     r"feedback in the budget, so the stakes are small in Taiwan and larger where feedback is high.",
     r"In variance the cost of the miss is moderate in this construction (at most $19\%$). Budget and feedback share "
     r"rise together along the table, which does not separate their effects; in Taiwan feedback is about $0.2\%$ of "
     r"the budget.", 'R6-001'),
    # R6-002, R6-018: the first policy conclusion
    (r"First, for an idealized instrument that scales every feedback group's flow by a known factor, with rules fixed "
     r"and dealers and non-feedback flow spared, before any instrument is applied and without class records, prices "
     r"certify compliance with a ceiling only for an instrument whose incidence across memories is known, such as this "
     r"cut or a small charge on desks with common, known preferences, and not for a halt;",
     r"First, before any instrument is applied and without class records, prices certify compliance with a ceiling "
     r"only for instruments whose incidence across memories is known and smooth: the idealized uniform cut (every "
     r"feedback group's flow scaled by a known factor, rules fixed, dealers and non-feedback flow spared) and, in "
     r"partial equilibrium, a small charge on desks with common, known preferences; not a halt;", 'R6-002 R6-018'),
    # R6-003
    (r"Without tags the cut is minimax over labelings, for groups that stay in the venue.",
     r"Without tags and at fixed impact and persistence, the cut is minimax over labelings, for groups that stay in "
     r"the venue.", 'R6-003'),
    # R6-004
    (r"the argument applies unchanged to an extended-valued convex loss such as a hard ceiling.",
     r"the argument applies unchanged to a convex loss with values in $(-\infty, +\infty]$, such as a hard ceiling "
     r"(Section~\ref{S-app:minimaxsec}).", 'R6-004'),
    # R6-005
    (r"and for classes of nearly equal memory prices and tags together need not settle it "
     r"(Proposition~\ref{T-prop:hetimpact}).",
     r"and for classes of equal memory prices and tags together do not settle it "
     r"(Proposition~\ref{T-prop:hetimpact}(v)).", 'R6-005'),
    # R6-006
    (r"Halt of one class & class weights and memories &",
     r"Halt of one class, fixed impact & class weights and memories &", 'R6-006'),
    # R6-007
    (r"evaluating it to an accuracy of order $\Delta\eta$ can then take $(\Delta\eta)^{-(4K-2)}$ observations "
     r"(Theorem~\ref{n:instruments}).",
     r"evaluating it to an accuracy of order $\Delta\eta$ can then take $(\Delta\eta)^{-(4K-2)}$ reset records "
     r"(Theorem~\ref{n:instruments}).", 'R6-007 intro'),
    (r"accuracy of order $\Delta\eta$ can cost $(\Delta\eta)^{-(4K-2)}$ observations (Theorem~\ref{n:instruments}).",
     r"accuracy of order $\Delta\eta$ can cost $(\Delta\eta)^{-(4K-2)}$ reset records (Theorem~\ref{n:instruments}).",
     'R6-007 conclusion'),
    # R6-014
    (r"with an expected fine $\pi_F$ ($\pi$ in Section~\ref{T-app:enforcement}) it tends to "
     r"$V_A\min\{1, \pi_F/b_{\mathcal{H}}\}$",
     r"with an expected fine $\pi$ (Section~\ref{T-app:enforcement}) it tends to $V_A\min\{1, \pi/b_{\mathcal{H}}\}$",
     'R6-014'),
    # R6-015
    (r"recovering it is the disaggregation problem (Celov et al., 2010)",
     r"recovering it is the disaggregation problem (Robinson, 1978; Celov et al., 2010)", 'R6-015'),
    # R6-017
    (r"Inspection games (Tsebelis, 1989; Avenhaus et al., 2002) and the enforcement of insider-trading rules against "
     r"traders who shape their trades around detection (DeMarzo et al., 1998) and size-dependent penalties in a Kyle "
     r"market (Carr\'e et al., 2022) are the closest models of monitoring, and strategic classification (Hardt et al., "
     r"2016) is close to crowding (Section~\ref{S-sec:scope}) (in Theorem~\ref{n:crowding} the supervisor sees prices "
     r"only, and evasion moves memory, not size), and deterrence by fines goes back to Becker (1968).",
     r"Inspection games (Tsebelis, 1989; Avenhaus et al., 2002), the enforcement of insider-trading rules against "
     r"traders who shape their trades around detection (DeMarzo et al., 1998) and size-dependent penalties in a Kyle "
     r"market (Carr\'e et al., 2022) are the closest models of monitoring; there evasion changes trade size, while in "
     r"Theorem~\ref{n:crowding} it moves memory and the supervisor sees prices only. Strategic classification (Hardt "
     r"et al., 2016) is close to crowding (Section~\ref{S-sec:scope}); deterrence by fines goes back to Becker (1968).",
     'R6-017'),
]

MAIN_REFS_R7 = [
    r"\item Robinson, P.M., 1978. Statistical inference for a random coefficient autoregressive model. \emph{Scandinavian "
    r"Journal of Statistics} 5, 163--168.",
]

SUPP_R6 = [
    # R6-004: the extended-valued loss
    (r"The proof (Section~\ref{app:proofs}; formalized in Table~\ref{T-tab:newlean}) specializes the finite-group "
     r"Hunt--Stein theorem",
     r"Part~(i) holds, with the same proof, for a convex $\ell$ with values in $(-\infty, +\infty]$, such as a hard "
     r"ceiling ($\ell = 0$ up to $\bar s$ and $+\infty$ above): Jensen's inequality for a finite average holds for such "
     r"$\ell$, since the right side is $+\infty$ unless every term is finite (this case is argued on paper; Lean covers "
     r"real-valued $\ell$). The proof (Section~\ref{app:proofs}; formalized in Table~\ref{T-tab:newlean}) specializes "
     r"the finite-group Hunt--Stein theorem", 'R6-004'),
    # R6-008
    (r"is $3{,}000$ to $20{,}000$ times smaller than from pricing errors",
     r"is $2{,}900$ to $20{,}400$ times smaller than from pricing errors", 'R6-008'),
    # R6-012
    (r"Dealer impact adjusts linearly, from $\kappa_{i,0}$ to $\kappa_{i,\mathrm{post}} = \kappa_{i,0} - d_{\kappa,i} "
     r"K_{i,S}$, as in Main Theorem~\ref{M-n:thm_inventory}(iv).",
     r"Dealer impact is assumed to adjust linearly, from $\kappa_{i,0}$ to $\kappa_{i,\mathrm{post}} = \kappa_{i,0} - "
     r"d_{\kappa,i} K_{i,S}$, with persistence $a_i$ held fixed. This is a reduced-form assumption that the first-order "
     r"response of Main Theorem~\ref{M-n:thm_inventory}(iv) motivates but does not imply: that response is linear in the "
     r"whole kernel sum, not the short-lag sum, and it also moves the dealer root and so the effective persistence "
     r"(Main Theorem~\ref{M-n:pilot}(iv) treats that response).", 'R6-012'),
    # R6-016
    (r"is not severed by synthetic offshore total-return swaps ($c_{\mathrm{TRS}}$) or multi-desk netting",
     r"is not severed by synthetic offshore total-return swaps or multi-desk netting (an informal remark outside the "
     r"model)", 'R6-016'),
]

# ------------------------------------------------------------------------------ R5: empirics and simulations ---------
MAIN_R5 = [
    # R5-002
    (r"(two hypotheses; most of its points use Gaussian draws with the real noise's covariance, not the real noise)",
     r"(two hypotheses; some of its points use Gaussian draws with the real noise's covariance, not the real noise, "
     r"Section~\ref{S-sec:injection})", 'R5-002'),
    # R5-005
    (r"The check replaces $x_t$ by its residual from a fit-period regression on $x_{t-1}$ and lagged reported flows.",
     r"The check replaces $x_t$ by its residual from a fit-period regression on a constant, $x_{t-1}$ and the reported "
     r"class flows of days $t$ and $t - 1$ (as amended by A3).", 'R5-005'),
    # R5-006
    (r"With the primitives of the realization of Section~\ref{S-sec:eqcut} ($\bar a = 0.4$,",
     r"With the primitives of the realization of Section~\ref{S-sec:eqcut} with $\Delta\eta = 0.1$ ($\bar a = 0.4$,",
     'R5-006'),
    # R5-007
    (r"whose penalty scales with $\sigma_F/\sigma_e$, a free choice of its primitives.",
     r"whose penalty grows with $\sigma_F/\sigma_e$ ($\sigma_e^2$ the pricing error's innovation variance), a free "
     r"choice of its primitives.", 'R5-007 R7-014'),
    # R5-010
    (r"($270{,}060$ stock-days), the bootstrap and Table~\ref{S-tab:p1m_sensitivity}",
     r"($270{,}060$ stock-days), the parameter bootstrap of the information ratio and "
     r"Table~\ref{S-tab:p1m_sensitivity}", 'R5-010'),
    # R5-018
    (r"while Prony's method on pre-restriction taps alone has an error that grows",
     r"while Prony's method on the $4{,}000$ pre-restriction taps alone, given the true center and spacing, has an "
     r"error that grows", 'R5-018'),
    # R5-020
    (r"The observed gain is about eleven times the value the calibrated loop implies,",
     r"The observed gain is about eleven times the value the calibrated loop implies (measured from zero),", 'R5-020'),
]

SUPP_R5 = [
    # R5-003
    (r"The $p = 1.000$ printed for 2023 is the executor's output; under the definition above it should lie inside "
     r"$(0, 1)$, and we have not traced the difference.",
     r"The executor sets $p = 1$ whenever $\bar R^2_{\mathrm{OOS}} \le 0$, as for 2023.", 'R5-003'),
    # R5-012
    (r"The universe is the 300 four-digit stocks with the highest turnover over that period,",
     r"The universe is the 300 four-digit stocks with the highest mean daily traded value over that period (the "
     r"registered turnover rank),", 'R5-012'),
    # R5-014
    (r"about $6{,}000$ and $4{,}200$ windows in all", r"about $6{,}000$ and $4{,}300$ windows in all", 'R5-014'),
    # R5-017
    (r"pre-specified reverse-causality check not supportive; read together, no evidence of feedback beyond reverse "
     r"causality (Section~\ref{sec:p1t}).",
     r"pre-specified reverse-causality check not supportive; read together, no evidence of feedback beyond reverse "
     r"causality (the check is inconclusive by the registered rule and had about $4\%$ power at the calibrated "
     r"feedback; Section~\ref{sec:p1t}).", 'R5-017'),
    # R5-019
    (r"is about ten times the one the sizing study implied for $20$ effectively independent stocks (about $0.001$)",
     r"is about twelve times the one the sizing study implied for $20$ effectively independent stocks (about "
     r"$0.0009$)", 'R5-019'),
]

TECH_R5 = [
    # R5-011, R7-003
    (r"registered verdict supportive ($p < 10^{-4}$)", r"registered verdict supportive ($p \le 10^{-4}$)", 'R5-011'),
    # R5-017
    (r"reverse-causality check not supportive (Table~\ref{S-tab:p1t_all})",
     r"reverse-causality check not supportive, inconclusive by the registered rule, power about $4\%$ "
     r"(Table~\ref{S-tab:p1t_all})", 'R5-017 T3'),
]

# ------------------------------------------------------------------------------ R7: presentation ---------------------
MAIN_R7 = [
    # R7-006
    (r"\ref{n:eqcut}(i)--(ii) and~\ref{n:pilot}). The other p",
     r"\ref{n:eqcut}(i)--(ii) and~\ref{n:pilot}, whose rate in part~(iv) Section~\ref{S-sec:eqcut} proves). The other p",
     'R7-006'),
    # R7-013
    (r"(at a fixed weight its activity $w/(1 - r)$ rises if the neighbor's memory is longer)",
     r"(at a fixed weight its activity, weight over one minus memory, rises if the neighbor's memory is longer)",
     'R7-013'),
    # R7-015
    (r"Write $F(D) = D - 1 + \kappa_-(D)S_M(D)$, the left side of~\eqref{eq:Fcut} below at $\theta = 1$.",
     r"Write $F(D) = D - 1 + \kappa_-(D)S_M(D)$, the left side of~\eqref{eq:Fcut} below at $\theta = 1$, with "
     r"$\kappa_-(D)$ the impact of Theorem~\ref{n:thm_inventory}(ii) at $D$ (Section~\ref{sec:eqcutsec}).", 'R7-015'),
]

SUPP_R7 = [
    (r"Theorems~\ref{M-n:passiveupper}, \ref{M-n:separation} and~\ref{M-n:pilot} & proved in Section~\ref{app:headline} \\",
     r"Theorems~\ref{M-n:passiveupper}, \ref{M-n:separation} and~\ref{M-n:pilot} & proved in Sections~\ref{app:headline} "
     r"and~\ref{sec:eqcut} (rate in~(iv) of~\ref{M-n:pilot}) \\", 'R7-006 S1'),
    # R7-007, R7-008
    (r"\paragraph{Proposition~\ref{prop:anylinear}.} The proof is given after the statement in the main text.",
     r"\paragraph{Proposition~\ref{prop:anylinear}.} The proof follows its statement in Section~\ref{sec:suff}.",
     'R7-007'),
    (r"The proofs of the other main-text results and extended derivations appear in the Online Supplement "
     r"(Section~\ref{app:proofs});",
     r"The proofs of the other main-text results and extended derivations appear in Section~\ref{app:proofs} and in "
     r"the sections listed in Table~\ref{tab:mainmap};", 'R7-008'),
    # R7-017
    (r"while the public response difference starts at order $(\Delta\eta)^3$.",
     r"while the public response difference starts at order $\Delta^3$.", 'R7-017'),
    # R7-018
    (r"\emph{Benchmark.} Here $\Delta=0.12$,", r"\emph{Benchmark.} Here $\Lambda_0=0.12$,", 'R7-018'),
    # R7-019
    (r"and feedback share $\kappa \sum_i q_i$ of about $0.3$", r"and feedback $\kappa \sum_i q_i$ of about $0.3$",
     'R7-019'),
    # R7-024
    (r"class centring and spacing known", r"class centering and spacing known", 'R7-024'),
    (r"Centring at $r_c$ is", r"Centering at $r_c$ is", 'R7-024b'),
]

TECH_R7 = [
    (r"class centring and spacing known", r"class centering and spacing known", 'R7-024'),
    # R7-025
    (r"\emph{SIAM Journal on Scientific Computing} 35, A652--A674.",
     r"\emph{SIAM Journal on Scientific Computing} 35(2), A652--A674.", 'R7-025'),
]

# ------------------------------------------------------------------------------ page budget (40 pages) --------------
MAIN_FIT = [
    (r"This paper asks where the line between the two falls, and what it costs a supervisor to cross it.",
     r"This paper asks where the line between the two falls and what crossing it costs.", 'fit 1'),
    (r"(Theorems~\ref{n:thm_inventory} and~\ref{n:thm_eqreduced}, the halt-decision barrier at fixed impact; at the "
     r"principal equilibrium, Proposition~\ref{S-prop:principalbarrier}, proved on paper).",
     r"(Theorems~\ref{n:thm_inventory} and~\ref{n:thm_eqreduced}; at the principal equilibrium, "
     r"Proposition~\ref{S-prop:principalbarrier}, on paper); the halt-decision barrier is at fixed impact.",
     'fit 2 R1-004'),
    (r"Panel~B is a reset benchmark, not a live market policy.}", r"Panel~B is a reset benchmark, not a market policy.}",
     'fit 3'),
    (r"Table~\ref{S-tab:notation} (Online Supplement) lists the notation.",
     r"Table~\ref{S-tab:notation} lists the notation.", 'fit 4'),
    (r"even when anonymous aggregate order flow is added to the public record.",
     r"even when anonymous aggregate flow joins the public record.", 'fit 5'),
    (r"the barrier is invisible to anyone who only forecasts prices.", r"the barrier is invisible to a price forecaster.",
     'fit 6'),
    (r"The error does not grow as the spacing shrinks.", r"The error does not grow as spacing shrinks.", 'fit 7'),
    (r"support targeted supervision to the extent that those links hold.",
     r"support targeted supervision as far as those links hold.", 'fit 8'),
    (r"Theorem~\ref{n:pilot} states the prediction such a test would check.",
     r"Theorem~\ref{n:pilot} states what such a test would check.", 'fit 9'),
]

# ------------------------------------------------------------------------------ R1, R2 and R4: proofs and registers --
MAIN_R1 = [
    # R2-008: the paper's estimator uses nu (Section S17, stage 2)
    (r"the dealer primitives and the class bounds $\mu$, $\delta_1$, $W_{\min}$,",
     r"the dealer primitives and the class bounds $\mu$, $\nu$, $\delta_1$, $W_{\min}$,", 'R2-008'),
    # R1-001
    (r"When $S \ge 1$ the loop~\eqref{eq:baseline} has no stationary solution;",
     r"When $S \ge 1$ the loop~\eqref{eq:baseline} has no causal stationary solution;", 'R1-001'),
    # R1-018, R2-009: the smallness condition of Theorem 7.3(iii) is the one its proof uses
    (r"for $\Delta\eta$ small enough that $M_B$ keeps a post-cut root in $[D_\theta - \delta_1, 1]$,",
     r"for $\Delta\eta$ below a threshold that depends only on these constants (Section~\ref{S-sec:eqcut}),",
     'R1-018'),
]

SUPP_R1 = [
    (r"the statement assumes $\Delta\eta$ small enough that $2e/\nu \le \delta_1$, so that $M_B$ keeps a post-cut root "
     r"in $J$.",
     r"the statement assumes $\Delta\eta$ small enough that $2e/\nu \le \delta_1$ and $\varepsilon_S \le s_0/2$; since "
     r"$e \le \varepsilon_S/(2A\sigma_\xi^2)$ and $\varepsilon_S$ is a constant times $(\Delta\eta)^{2K-1}$, this is a "
     r"threshold on $\Delta\eta$ that depends only on the listed constants.", 'R1-018 proof'),
    # R1-011
    (r"At the threshold the spectral radius is between $0.79$ and $0.93$; it approaches $1$ only at the end of the "
     r"curve where $D\to\max_ir_i$ and $A\to0$.",
     r"At the threshold the spectral radius is between $0.79$ and $0.93$.", 'R1-011'),
]

TECH_R4 = [
    # R4-001: Theorem S9.1(ii) under the loss hypothesis is on paper
    (r"label averaging, Jensen, worst case, strict dominance and uniqueness (\texttt{minimax\_\allowbreak{}uniform\_"
     r"\allowbreak{}strict}, \texttt{minimax\_\allowbreak{}unique}, \texttt{p1\_\allowbreak{}minimax\_\allowbreak{}"
     r"compact\_\allowbreak{}existence}, \texttt{p1\_\allowbreak{}minimax\_\allowbreak{}strict\_\allowbreak{}loss\_"
     r"\allowbreak{}dominance}) & --- & none beyond the model\\",
     r"label averaging, Jensen, worst case; strict dominance and uniqueness for a strictly convex cost "
     r"(\texttt{minimax\_\allowbreak{}uniform\_\allowbreak{}strict}, \texttt{minimax\_\allowbreak{}unique}, "
     r"\texttt{p1\_\allowbreak{}minimax\_\allowbreak{}compact\_\allowbreak{}existence}); a midpoint inequality for a "
     r"loss strictly convex on the whole line (\texttt{p1\_\allowbreak{}minimax\_\allowbreak{}strict\_\allowbreak{}"
     r"loss\_\allowbreak{}dominance}) & --- & (ii) under the hypothesis on the loss; exchangeable-prior integration\\",
     'R4-001 T5'),
    (r"& none (compact existence and strict-loss dominance are machine-checked:",
     r"& (ii) under the hypothesis on the loss (compact existence and a strict-loss midpoint lemma are machine-checked:",
     'R4-001 T4'),
    # R4-002
    (r"(ii), Lemma~\ref{lem:everyK}(iii): \texttt{p1\_\allowbreak{}largest\_\allowbreak{}weight\_\allowbreak{}not\_"
     r"\allowbreak{}constant} and the separation",
     r"(ii): the counting step of Lemma~\ref{lem:everyK}(iii), given parts~(i) and~(ii) of the lemma and the finiteness "
     r"of the level sets (\texttt{p1\_\allowbreak{}largest\_\allowbreak{}weight\_\allowbreak{}not\_\allowbreak{}"
     r"constant}), and the separation", 'R4-002'),
    # R4-003, R2-001
    (r"& none used by the Lean proof (the duality equality and Lemma~B at non-real points are steps of the paper's own "
     r"argument; the Brownian-motion description of $h$ is a remark)\\",
     r"& the step from the recursion to the stationary Gaussian law of the record; populations that are not finitely "
     r"supported; in~(i) the target at $\theta = 0$; in~(ii) total variation to $M_0$ and the weight band of the "
     r"alternatives; the paper's two-stage estimator in~(iii); the duality equality and Lemma~B at non-real points, "
     r"which the Lean proof does not use (Section~\ref{app:thm74audit})\\", 'R4-003 R2-001'),
]


def _add_main_refs(t, refs):
    import panel6_1205
    return panel6_1205._add_main_refs(t, refs)


def main_text(t):
    t = _apply(_apply(_apply(_apply(t, MAIN_R3, 'main'), MAIN_R6, 'main'), MAIN_R5, 'main'), MAIN_R7, 'main')
    t = _apply(_apply(t, MAIN_R1, 'main'), MAIN_FIT, 'main')
    return _add_main_refs(t, MAIN_REFS_R7)


def supplement(t):
    t = _apply(_apply(t, SUPP_R3, 'supp'), SUPP_R6, 'supp')
    return _apply(_apply(_apply(t, SUPP_R5, 'supp'), SUPP_R7, 'supp'), SUPP_R1, 'supp')


def technical(t):
    return _apply(_apply(_apply(_apply(t, TECH_R3, 'tech'), TECH_R5, 'tech'), TECH_R7, 'tech'), TECH_R4, 'tech')


def apply(main, supp, tech):
    return main_text(main), supplement(supp), technical(tech)
