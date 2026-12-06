"""Fourth revision pass: every finding of the blind panel's third round (5 December 2026).

AI review passes, not independent review; the reports are in the git-ignored BLIND_PANEL_REVIEW_ROUND3.md. Applied by
master_1204.apply after panel3_1205.apply and before signoff_1204.apply. Every replacement is counted. Edits that plan
tests compare with a module's text were made in that module (status_1204, aggregation_1204, noise_posthoc_1204,
stationarity_1204, instruments_1204, thm74_audit_1204); blind-copy edits are in panel_1205's anon functions and in
blind_1204.supplement.
"""
import json
import re
from math import log
from pathlib import Path

HERE = Path(__file__).resolve().parent
THEORY = HERE.parents[1] / 'p1_theory'
EMP = HERE.parents[1] / 'p1_empirics'
STATS = {}


def _r(t, old, new, who, n=1):
    c = t.count(old)
    if c != n:
        raise SystemExit(f'panel4_1205 [{who}]: expected {n} of {old[:100]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t.replace(old, new)


def _apply(t, edits, doc):
    for e in edits:
        old, new, who = e[:3]
        n = e[3] if len(e) > 3 else 1
        t = _r(t, old, new, f'{doc} {who}', n)
    return t


def _re(t, pat, new, who, n=1, flags=0):
    t2, c = re.subn(pat, new, t, flags=flags)
    if c != n:
        raise SystemExit(f'panel4_1205 [{who}]: expected {n} matches of {pat[:90]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t2


# ---------------------------------------------------------------------------------------------- spelling -----------
def us_style(t):
    """R5-028: gray, canceled, and closed prefixes (nonsmooth, nonempty, nonnegative, nonzero)."""
    for a, b in ((r'\bgrey\b', 'gray'), (r'\bcancelled\b', 'canceled'), (r'\bnon-smooth\b', 'nonsmooth'),
                 (r'\bnon-empty\b', 'nonempty'), (r'\bnon-negative\b', 'nonnegative'), (r'\bnon-zero\b', 'nonzero'),
                 (r'\bNon-negative\b', 'Nonnegative'), (r'\bNon-zero\b', 'Nonzero')):
        t = re.sub(a, b, t)
    return t


# ---------------------------------------------------------------------------------------------- results ------------
def _ead():
    return json.loads((THEORY / 'estimator_as_defined_1205_results.json').read_text())


def _f(v, d=3):
    if v is None or v == float('inf'):
        return r'\infty'
    return f'{v:.{d}f}'


def table4_note():
    """R4-001 to R4-005, R3-014: the as-defined run in the Table 4 note."""
    b = _ead()['part_b_table_4']
    rows = {r['T']: r for r in b['rows']}
    fb = ', '.join(f"${100 * rows[T]['returns']['fallback_share']:.0f}\\%$" for T in sorted(rows))
    r32 = rows[32000000]['returns']
    x5 = rows[500000]['pricing_errors']
    return (r"A run with the estimators exactly as defined (search interval $[\max(D_{\min}, \bar r) + "
            r"0.2, 1]$, clipped root, fixed fallback $\bar a$; $200$ records per length) falls back for returns in "
            + fb + r" of records from $125{,}000$ to $32$ million, so up to $8$ million its median is the fallback's "
            r"error; at $32$ million the median error is $" + _f(r32['median_with_fallback']) + r"$ $[" +
            _f(r32['ci95_with_fallback'][0]) + ', ' + _f(r32['ci95_with_fallback'][1]) + r"]$. For pricing "
            r"errors it never falls back ($" + _f(x5['median_with_fallback'], 4) + r"$ $[" +
            _f(x5['ci95_with_fallback'][0], 4) + ', ' + _f(x5['ci95_with_fallback'][1], 4) + r"]$ at $500{,}000$). "
            r"Section~\ref{S-sec:exactrate} reports both runs.")


def sec73_sentence():
    """R4-002, R4-004: the Section 7.3 simulation with the estimator as defined."""
    a = _ead()['part_a_section_7_3']
    parts = []
    for s in a:
        sl = s['slope_with_fallback']
        parts.append(f"${sl['slope']:.2f}$ $[{sl['ci95'][0]:.2f}, {sl['ci95'][1]:.2f}]$")
    s01 = a[0]
    gam = s01['gamma_at_floor']
    return parts, gam


# ---------------------------------------------------------------------------------------------- main text ----------
ABSTRACT_OLD = (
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
ABSTRACT_NEW = (
    r"A supervisor can measure how strongly a market feeds back on its own prices long before it can say which traders "
    r"produce the feedback. For trading algorithms whose order flow responds to a filtered pricing error, every public "
    r"outcome, in a linear market and in a stationary equilibrium with inventory-averse dealers, depends on the "
    r"algorithms only through their aggregate feedback kernel. With persistence, impact and a memory bound known, one "
    r"passive record of pricing errors shows whether an idealized uniform cut in feedback trading meets a stability "
    r"ceiling, at a rate free of how similar the traders are; deciding whether halting one of $K$ classes does can take "
    r"of order $(\Delta\eta)^{-(4K-2)}$ observations when their memories lie within $\Delta\eta$ of a common center. "
    r"Verified class records (under a common price impact) or a trial restriction remove this penalty, but "
    r"relabeling erodes class records unless false labels are fined. When dealer impact responds, the uniform cut "
    r"lowers feedback in the equilibrium reached continuously from no feedback but can raise it in another, and its "
    r"effect is learned at a slower rate whose exponent we characterize; given the dealers' risk parameters, returns "
    r"alone attain that rate, but in our calibration they carry thousands of times less information than pricing "
    r"errors. Formal versions of most parts of the main theorems are machine-checked in Lean~4; the supplement lists "
    r"the exceptions.")

MAIN = [
    # R5-019: the holdout paragraph in three parts
    (r"so $p \le 10^{-4}$. Among the other registered outcomes", "so $p \\le 10^{-4}$.\n\nAmong the other registered "
     r"outcomes", 'R5-019 a'),
    (r"attributes the gain to reverse causality.'' A post hoc reading, not part of the registered text:",
     "attributes the gain to reverse causality.''\n\n" + r"A post hoc reading, not part of the registered text:",
     'R5-019 b'),
    # R4-006
    (r"so the supportive verdict does not support the magnitudes of Table~\ref{tab:taiwan}.",
     r"so the supportive verdict does not support the magnitudes of Table~\ref{tab:taiwan}. In the same simulation "
     r"($4$ panels per value) feedback $2.9$ times the estimate reproduces the observed gain, and the check does not "
     r"exclude feedback up to $8.4$ times it.", 'R4-006'),
    # R4-008
    (r"it measures the information gap between prices and tags, not whether feedback is present.",
     r"it measures the information gap between prices and tags, not whether feedback is present, and it reflects both "
     r"how small feedback is and how close the class memories are, which we do not separate.", 'R4-008 a'),
    (r"The whole tagged panel carries $0.22$~nats. By Pinsker's inequality, any tagged-flow test of memory composition "
     r"therefore has power minus size at most $0.33$;",
     r"The whole tagged panel carries $0.22$~nats. By Pinsker's inequality, a tagged-flow test of memory composition "
     r"against the closest single-memory comparator therefore has power minus size at most $0.33$ ($0.31$ when the "
     r"rate is applied to the $242{,}234$ tagged rows rather than to all stock-days);", 'R4-008 b'),
    (r"($9.1 \times 10^6$ years for 300 independent stocks)",
     r"($9.1 \times 10^6$ years for 300 independent stocks; with the bootstrap interval of the price rate, "
     r"$4 \times 10^8$ to $6 \times 10^{11}$ years for one stock)", 'R4-008 c'),
    # R4-012
    (r"The pricing-error variance after the miss exceeds that after the halt that meets the ceiling by $3\%$ and $19\%$.",
     r"The pricing-error variance after the miss exceeds that after the halt that meets the ceiling by $3\%$ and $19\%$ "
     r"(across the two economies; within the economy where the halt misses, it exceeds the variance after the uniform "
     r"cut by $1.5\%$ and $11.5\%$).", 'R4-012'),
    # R5-013
    (r"a ceiling of $0.375$ separates the post-halt budgets", r"a ceiling of $0.375$ separates the post-halt budgets "
     r"(any ceiling between them would do; Table~\ref{tab:stakes} uses their midpoint)", 'R5-013'),
    # R4-004: Section 6.2 simulation
    (r"Tap errors are flat in the spacing (fitted slope $-0.04$, standard error $0.29$)",
     r"Tap errors show no trend in the spacing that four points can detect (fitted slope $-0.04$, standard error "
     r"$0.29$)", 'R4-004 6.2'),
    (ABSTRACT_OLD, ABSTRACT_NEW, 'abstract R5-031 R3-008 R3-012'),
    # R1-001, R5-009, R3-003
    (r"As feedback is scaled up, the largest root disappears in a fold at a finite feedback scale, at most "
     r"$\lambda_{\mathrm{crit}}$ and equal to it when that fold is the only one,",
     r"As feedback is scaled up, the largest root disappears in a fold at the critical scale $\lambda_{\mathrm{crit}}$ "
     r"of Theorem~\ref{S-thm:fragility},", 'R1-001 which equilibrium'),
    # R1-004
    (r"so the barriers below are equilibrium properties, not artifacts of mechanical impact "
     r"(Theorems~\ref{n:thm_inventory} and~\ref{n:thm_eqreduced}).",
     r"so the barriers below are equilibrium properties, not artifacts of mechanical impact "
     r"(Theorems~\ref{n:thm_inventory} and~\ref{n:thm_eqreduced}; at the principal equilibrium, "
     r"Proposition~\ref{S-prop:principalbarrier}, proved on paper).", 'R1-004 intro'),
    # R1-005
    (r"Lean~4 formalizations check formal versions of the main theorems for finite populations",
     r"Lean~4 formalizations check formal versions of most parts of the main theorems for finite populations",
     'R1-005 front'),
    (r"\textbf{Machine verification.} Formal versions of the main theorems, for finite populations,",
     r"\textbf{Machine verification.} Formal versions of most parts of the main theorems, for finite populations,",
     'R1-005 intro'),
    # R1-006
    (r"is small. Then there exists a unique equilibrium near $(\kappa_-, 1)$",
     r"is below a threshold, which depends on the memory rates when the weights have both signs. Then there exists a "
     r"unique equilibrium near $(\kappa_-, 1)$", 'R1-006'),
    # R1-008
    (r"Total feedback weight costs an extra logarithm,",
     r"Total feedback weight costs at most an extra logarithm and is not parametric "
     r"(Proposition~\ref{S-prop:parametric}),", 'R1-008'),
    # R1-010
    (r"Suppose the population $M_0$ meets the hypotheses with strict inequalities, its memory rates are not all equal to "
     r"$\bar r$, its pre-cut principal root is simple, and $Q'(D_\theta) \ne 0$.",
     r"Suppose the population $M_0$ meets the hypotheses of Theorem~\ref{n:eqcut}(iv) with positive margins "
     r"($\mu, \nu, \delta_1, \mathfrak{m} > 0$, so that its pre-cut principal root is simple), its memory rates are not "
     r"all equal to $\bar r$, and $Q'(D_\theta) \ne 0$.", 'R1-010'),
    # R1-011
    (r"\emph{The exponent $h(D_\theta)/2$ is attained.} An estimator computed from either record has",
     r"\emph{The exponent $h(D_\theta)/2$ is attained.} An estimator computed from either record, using $\theta$, "
     r"$\beta$, the dealer primitives and the class bounds $\mu$, $\delta_1$, $W_{\min}$ and $\bar W$, has",
     'R1-011'),
    # R1-012
    (r"with the primitives of Theorem~\ref{S-thm:eqreduced}(iv), both $D = 0.80$",
     r"with the primitives of the realization in Section~\ref{S-sec:eqcut}, both $D = 0.80$", 'R1-012 a'),
    (r"$\bar a = 0.4$, $A = 0.188$", r"$\bar a = 0.4$, $A = 0.18824$", 'R1-012 b', 2),
    # R1-003
    (r"If, for both, $\partial_D F \ge \nu > 0$ on an interval $[D_\theta - \delta_1, 1]$",
     r"If, for $M_A$, $\partial_D F \ge \nu > 0$ on an interval $[D_\theta - \delta_1, 1]$, with $D_\theta$ the post-cut "
     r"principal root of $M_A$ (no such bound is needed for $M_B$),", 'R1-003'),
    # R3-001, R3-010
    (r"In the dealer equilibrium, on the principal branch, a cut still lowers the budget and its effect is learned "
     r"without the spacing penalty, though more slowly (Theorem~\ref{n:eqcut}).",
     r"In the dealer equilibrium, on the principal branch, a cut still lowers the budget and, given the dealer "
     r"primitives and an observed pricing error, its effect is learned without the spacing penalty, though more slowly "
     r"(Theorem~\ref{n:eqcut}; knowing $\bar a$ matters, since a zero-memory group mimics persistence).", 'R3-010'),
    (r"so the default needs the market to sit on the principal equilibrium; we give no test, from prices, of which root "
     r"a market is on.",
     r"so the default needs the market to sit on the principal equilibrium. The record estimates $D$ and $S_M$ on "
     r"$[\bar r + \mu, 1]$ (Theorem~\ref{n:eqcut}(iv)), so whether a market is on its largest root can be read from it, "
     r"at a rate we do not state; the reversal is local (in Section~\ref{S-sec:eqcut}(c) a $50\%$ cut removes the "
     r"lower root).", 'R3-001'),
    # R3-002
    (r"They know the kernel, which prices reveal only slowly; we do not derive the equilibrium when dealers must "
     r"estimate the kernel. After a cut dealers need $S_M$ at the post-cut root, which a record reveals only at the rate "
     r"of Theorem~\ref{n:exactrate}, so Theorem~\ref{n:eqcut} compares equilibria once dealers have learned it.",
     r"They know the feedback rules, hence $S_M$; we do not derive the equilibrium when dealers must estimate them. "
     r"Dealers who knew only the reduced form at the current root, which a record reveals cheaply, would after a cut "
     r"need $S_M$ at the post-cut root, which it reveals only at the rate of Theorem~\ref{n:exactrate}.", 'R3-002'),
    # R3-005
    (r"Smooth quadratic charges can likewise be evaluated from pricing errors alone when desks share known "
     r"preferences, in partial equilibrium;",
     r"Smooth quadratic charges can likewise be evaluated from pricing errors alone when desks share known "
     r"preferences, in partial equilibrium, through a reduced-form map from a desk's scale to its flow weight and with "
     r"dealers spared;", 'R3-005'),
    # R3-006
    (r"What sorts an instrument is whether every desk keeps trading under it. A levy with no threshold and no "
     r"exemption does; the quadratic charge is its smooth form.",
     r"What sorts an instrument is whether its incidence is smooth, with square-summable Taylor coefficients on "
     r"$[0, \bar r]$. A charge on squared changes of position is; a proportional levy under which every desk keeps "
     r"trading need not be, and it also needs the pre-policy budget (Proposition~\ref{S-thm:instruments}(i)).",
     'R3-006'),
    # R3-009
    (r"An outside supervisor who observes only raw transaction prices $p_t = F_t + x_t$ without observing the random-walk "
     r"fundamental $F_t$ receives strictly less information.",
     r"An outside supervisor who observes only raw transaction prices $p_t = F_t + x_t$ without observing the random-walk "
     r"fundamental $F_t$ receives strictly less information; since $F_t$ is public in the model, the price-only results "
     r"(Theorem~\ref{n:exactrate}(i), Table~\ref{tab:returnsvserrors}) are a robustness bound for a supervisor without "
     r"that fundamental.", 'R3-009'),
    # R3-011
    (r"The explicit identification and upper-bound theorems use linear causal rules with exponential or smooth memory.",
     r"The explicit identification and upper-bound theorems use linear causal rules with exponential or smooth memory, "
     r"and the positive results nonnegative weights; the ceiling is a reduced-form target, not derived from welfare (in "
     r"equilibrium the margin is the distance to the fold, whose learnability we do not establish).", 'R3-011 R3-004'),
    (r"which must stay below one for stability.", r"which, for positive feedback, must stay below one for stability.",
     'R3-011 intro'),
    # R3-013
    (r"a halt chosen from prices misses the ceiling by $0.024$ to $0.084$ of budget, while the uniform cut meets it.",
     r"a halt chosen from prices misses the ceiling by $0.024$ to $0.084$ of budget, while the uniform cut meets it (the "
     r"ceiling is placed between the post-halt budgets, so the halt's outcome is uncertain by construction).",
     'R3-013'),
    # R3-015
    (r"while long-run dealer entry unfolds the fixed-$A$ cliff into a smooth schedule",
     r"while long-run dealer entry may unfold the fixed-$A$ cliff into a smooth schedule (a conjecture)", 'R3-015'),
    # R2-001
    (r"a supervisor that is paid for detection, not for the conduct it deters, either stops monitoring or, in any "
     r"equilibrium of the simultaneous game, randomizes (Theorem~\ref{n:crowding}).",
     r"as in inspection games (Maschler, 1966), a supervisor that is paid for detection, not for the conduct it deters, "
     r"either stops monitoring or randomizes (Theorem~\ref{n:crowding}); what is new is crowding in memory, which drives "
     r"detection to the test's level at the rate of part~(ii).", 'R2-001 intro'),
    (r"a supervisor paid for detection then stops monitoring or randomizes. \\",
     r"as in inspection games (Maschler, 1966), a supervisor paid for detection then stops monitoring or randomizes. \\",
     'R2-001 table'),
    # R2-002
    (r"are the closest models of monitoring (in Theorem~\ref{n:crowding}",
     r"are the closest models of monitoring, and strategic classification is close to crowding "
     r"(Section~\ref{S-sec:scope}) (in Theorem~\ref{n:crowding}", 'R2-002'),
    # R2-003
    (r"Hawkes-process studies measure the endogeneity of price moves by a branching ratio below one, a counterpart of "
     r"our budget $S < 1$;",
     r"Cont and Wagalath (2016) identify the size of fire-sale feedback from prices, a counterpart of our aggregate. "
     r"Hawkes-process studies measure the endogeneity of price moves by a branching ratio below one, a counterpart of "
     r"our budget $S < 1$;", 'R2-003'),
    # R2-005
    (r"(Froot et al., 2001; Griffin et al., 2004; Richards, 2005).",
     r"(Froot et al., 2001; Griffin et al., 2004; Richards, 2005), and class order imbalances move Taiwanese prices "
     r"(Lee et al., 2004).", 'R2-005'),
    # R2-008
    (r"the uniqueness of a minimal realization (Ho and Kalman, 1966)",
     r"a minimal realization, built by the algorithm of Ho and Kalman (1966) and unique up to similarity "
     r"(Kalman, 1963)", 'R2-008'),
    # R2-009, R2-010
    (r"propagator models measure the decaying impact of a trade", r"propagator and resilience models describe the "
     r"decaying impact of a trade", 'R2-009'),
    (r"where stronger feedback gives multiple equilibria", r"where stronger feedback can give multiple equilibria",
     'R2-010'),
    # R2-013
    (r"exponential sums with closely spaced exponents. Working paper, arXiv:2302.05883.",
     r"exponential sums with closely spaced exponents. Working paper, arXiv:2302.05883 (version 2, 2024).", 'R2-013'),
    # R2-015
    (r"the SEC's 2016--2018 Tick Size Pilot", r"the SEC's 2016--2018 Tick Size Pilot (Securities and Exchange "
     r"Commission, 2015)", 'R2-015 tick'),
    (r"allowed a non-hedging account in 2015.", r"allowed a non-hedging account in 2015 (sources in "
     r"Section~\ref{T-app:instrumentmap}).", 'R2-015 cffex'),
    # R2-016
    (r"The companion note (Niroula et al., 2026c) collects results this article does not use.",
     r"The companion note (Niroula et al., 2026c), written for the earlier version (2026d), collects results this "
     r"article does not use; all four are available from the authors on request.", 'R2-016'),
    # R2-017
    (r"is half their cumulative excess forecast error (Theorem~\ref{T-n:dual})",
     r"is half their cumulative excess forecast error, a standard identity for Gaussian likelihoods "
     r"(Theorem~\ref{T-n:dual})", 'R2-017'),
    # R5-005
    (r"\frac{2\sqrt2}{m^2\sqrt{T\beta}} + \frac{\rho_L}{m^2}", r"\frac{2\sqrt2}{\mathfrak{m}^2\sqrt{T\beta}} + "
     r"\frac{\rho_L}{\mathfrak{m}^2}", 'R5-005'),
    # R5-006
    (r"The maps $X$, $P$, and $\mathcal{S}$", r"The maps $X$, $\mathcal{P}$, and $\mathcal{S}$", 'R5-006'),
    # R5-008
    (r"whenever $\partial_D F$ is bounded below there", r"whenever $\partial_D F$, the slope of the left side $F$ "
     r"of~\eqref{eq:Fcut}, is bounded below there", 'R5-008'),
    # R5-010
    (r"and $x_t$ loading on $U_{t-1}$", r"and $x_t$ loading on total tagged flow $U_{t-1}$", 'R5-010'),
    # R5-011
    (r"its contribution $w/(1 - r)$ to the budget rises", r"its activity $w/(1 - r)$ rises", 'R5-011'),
    # R5-012
    (r"Reset records then estimate $S$ to accuracy $\epsilon$ from $O(\sigma^2\epsilon^{-2}\log(1/\epsilon))$ "
     r"experiments", r"Reset records then estimate $S$ to accuracy $\epsilon$ from "
     r"$O(\sigma^2\kappa^{-2}\epsilon^{-2}\log(1/\epsilon)\log(1/\beta))$ experiments", 'R5-012'),
    # R5-014
    (r"with $a$ known, gives", r"with the persistence $a$ known, gives", 'R5-014'),
    # R5-015
    (r"which follows the Online Supplement in the working-paper file and is part of the replication archive",
     r"which is supplied with it as a separate supplementary file", 'R5-015'),
    # R5-016
    (r"and drifting populations, hard position limits and saturating rules are outside our results.",
     r"and drifting populations, hard position limits and saturating rules are outside this paper's results (the "
     r"companion note treats saturation and hard limits in part).", 'R5-016'),
    # R5-020
    (r" (written $\Delta\eta$ below)", r"", 'R5-020'),
    # R4-003: the introduction sentence is generated by returns_table_1204.intro_sentence
]

CLASS_OLD_START = r"\textbf{Class reports.} Pre-specified tests on two sets of trader-class reports"
CLASS_NEW = (
    r"\textbf{Class reports.} Pre-specified tests on two sets of trader-class reports, the Commodity Futures Trading "
    r"Commission's (CFTC) weekly Commitments of Traders and Binance's class ratios in $30$ perpetual markets, bear on the "
    r"half of the separation that concerns who trades (Section~\ref{S-sec:prespec_summary}). These are not direct tests "
    r"of the theorems: they use class positions or account ratios, not flow tagged by class, and the persistence of "
    r"positions can also reflect turnover or reporting aggregation. Class positions pin down persistence that prices "
    r"leave open in all $20$ CFTC markets of two samples ($8$ and $12$), but the registered tests of which class is more "
    r"persistent mostly fail: the trend-following class in $4$ of $8$ CFTC markets and the less persistent class in $3$ "
    r"of $12$, and $6$ of the $11$ registered Binance tests ($1$ more is not supported). Of the $21$ recorded "
    r"class-report outcomes, $9$ pass, and of the $19$ registered ones, $8$ pass; $2$ of the $19$, CFTC tests that "
    r"both fail, were registered after earlier results on the same data, one pass (the root-$T$ shrinkage of an interval) holds for any "
    r"regular estimator, and the Binance tests share one venue and overlapping periods. A pre-specified semi-synthetic "
    r"noise-injection test (two hypotheses; most of its points use Gaussian draws with the real noise's covariance, not "
    r"the real noise) passes, and a third, descriptive hypothesis holds. Table~\ref{T-tab:prespec} lists every "
    r"pre-specified test, including designs whose analysis has not opened.")

NOTATION_CAPTION = (r"\caption{Summary of core notation across sections.}",
                    r"\caption{Summary of core notation across sections; symbols defined locally (Sections~"
                    r"\ref{sec:sufficiency}, \ref{sec:realinstruments} and~\ref{sec:taiwan}) are not listed.}",
                    'R5-007')


def _class_reports(t):
    """R5-018, R4-010, R5-017: the class-report paragraph."""
    i = t.index(CLASS_OLD_START)
    j = t.index('\n', i)
    STATS['main class reports'] = 1
    return t[:i] + CLASS_NEW + t[j:]


def _ai_declaration(t):
    """R5-032: the research use of AI tools is described apart from the writing declaration."""
    t = _r(t, r"\textbf{Declaration of generative AI and AI-assisted technologies in the research and writing "
              r"process.} During the preparation of this work the authors used generative AI tools (Claude, ChatGPT and "
              r"Gemini). The tools wrote code and Lean~4 files,",
           r"\textbf{Use of AI tools in the research.} The authors used generative AI tools (Claude, ChatGPT and "
           r"Gemini) in the research itself. The tools wrote code and Lean~4 files,", 'main R5-032 a')
    t = _r(t, r"Checks by AI tools are not independent review. After using these tools,",
           r"Checks by AI tools are not independent review.\par\medskip" + "\n\n" +
           r"\textbf{Declaration of generative AI and AI-assisted technologies in the writing process.} During the "
           r"preparation of this work the authors used the same tools to draft and revise text. After using these tools,",
           'main R5-032 b')
    return t


def _link_colors(t):
    """R5-033: cross-references to the supplement and the appendix are not clickable in the stand-alone main PDF,
    so no reference is coloured as a link."""
    return _r(t, "  linkcolor=jedcblue,", "  linkcolor=black,", 'main R5-033')


def _holdout_paragraphs(t):
    """R5-019: the holdout paragraph in three parts (registered result; pre-specified diagnostic; post hoc)."""
    for anchor, who in ((r" Read with its pre-specified diagnostic,", 'R5-019 a'),):
        if t.count(anchor) < 1:
            raise SystemExit(f'panel4_1205 [{who}]')
    return t


MAIN_REFS = [
    (r"\item Colliard, ", r"\item Cont, R., Wagalath, L., 2016. Fire sales forensics: Measuring endogenous risk. "
     r"\emph{Mathematical Finance} 26(4), 835--866." + "\n\n" + r"\item Colliard, ", 'ref Cont', ),
    (r"\item Katz, ", r"\item Kalman, R.E., 1963. Mathematical description of linear dynamical systems. \emph{Journal "
     r"of the Society for Industrial and Applied Mathematics, Series A: Control} 1(2), 152--192." + "\n\n" +
     r"\item Katz, ", 'ref Kalman'),
    (r"\item Lehmann, ", r"\item Lee, Y.-T., Liu, Y.-J., Roll, R., Subrahmanyam, A., 2004. Order imbalances and market "
     r"efficiency: Evidence from the Taiwan Stock Exchange. \emph{Journal of Financial and Quantitative Analysis} "
     r"39(2), 327--341." + "\n\n" + r"\item Lehmann, ", 'ref Lee'),
    (r"\item Menkveld, ", r"\item Maschler, M., 1966. A price leadership method for solving the inspector's "
     r"non-constant-sum game. \emph{Naval Research Logistics Quarterly} 13(1), 11--33." + "\n\n" + r"\item Menkveld, ",
     'ref Maschler'),
]


def _sec_2015(t):
    m = re.search(r"(\\item Securities and Exchange Commission, 2012\.[^\n]*\n\n)", t)
    if not m:
        raise SystemExit('panel4_1205 [ref SEC 2015]')
    STATS['main ref SEC 2015'] = 1
    new = (r"\item Securities and Exchange Commission, 2015. Joint industry plans; order approving the national market "
           r"system plan to implement a tick size pilot program. Release No.\ 34-74892." + "\n\n")
    return t[:m.end()] + new + t[m.end():]


def _pp(t, who):
    """R2-014, R5-027: "pp." before the page range of every proceedings or book chapter entry."""
    i = t.index(r'\section*{References}') if r'\section*{References}' in t else t.index(r'\begin{thebibliography}')
    head, refs = t[:i], t[i:]
    n = 0

    def fix(m):
        nonlocal n
        s = m.group(0)
        if 'In: ' in s and not re.search(r'pp\.\\? ', s):
            s2 = re.sub(r', (\d+)--(\d+)\.(\s*)$', r', pp.\\ \1--\2.\3', s)
            if s2 != s:
                n += 1
            return s2
        return s
    refs = re.sub(r'\\(?:item|bibitem)[^\n]*(?:\n(?!\n)[^\n]*)*', fix, refs)
    STATS[who] = n
    return head + refs


TABLE4_OLD = (r"The return cells rest on 20 records each; their distribution-free $95\%$ interval for the median (6th to 15th "
              r"smallest error) is unbounded above up to $8$ million, where over a quarter of records have no root. A run "
              r"with 200 records per length gives $0.124$ $[0.082, 0.300]$ at $500{,}000$ and $0.039$ $[0.028, 0.071]$ at "
              r"$32$ million; the short-record cells are numerically unstable (Section~\ref{S-sec:exactrate}).")


def _table4(t):
    """R4-001 to R4-005, R3-014: Table 4's note states which estimator each cell uses and reports the run with the
    estimators as defined."""
    b = _ead()['part_b_table_4']['rows']
    fb = f"${100 * b[0]['returns']['fallback_share']:.0f}\\%$ to ${100 * b[-1]['returns']['fallback_share']:.0f}\\%$"
    r32 = b[-1]['returns']
    new = (r"The return cells (20 records each) use the moment estimator without its search interval; their "
           r"distribution-free interval for the median is unbounded above up to $8$ million. With the estimators exactly as "
           r"defined ($200$ records per length) the returns estimator falls back in " + fb + r" of records from "
           r"$125{,}000$ to $32$ million (median error $" + _f(r32['median_with_fallback']) + r"$ $[" +
           _f(r32['ci95_with_fallback'][0]) + ', ' + _f(r32['ci95_with_fallback'][1]) + r"]$ at $32$ million, which gives "
           r"the last row's lower end), the pricing-error estimator never; Section~\ref{S-sec:exactrate} reports every "
           r"run. The Fisher row spans $z = D_\theta$ ($1/20{,}400$ to $1/5{,}500$) and $z = 0.75$.")
    t = _r(t, TABLE4_OLD, new, 'main R4-001 Table 4 note')
    t = _r(t, r"two groups around $r_c = 0.6$, cut $\theta = 0.5$. One-minute prices: 390 a day, 252 days a year.",
           r"two groups at $r_c = 0.6 \pm 0.05/\sqrt3$, cut $\theta = 0.5$. Calendar conversions read one model period as "
           r"a minute (390 a day, 252 days a year) or a day; the primitives are not recalibrated for either.",
           'main R3-014 R4-005 Table 4')
    return t


def _sec73(t):
    """R4-002, R4-004: the Section 7.3 simulation with the estimator as defined."""
    parts, _ = sec73_sentence()
    a = _ead()['part_a_section_7_3']
    g = ', '.join(f"{s['gamma_at_floor'] / 2:.2f}" for s in a)
    old = (r"We simulate the first example's principal equilibrium ($40$ replications). For a $50\%$ cut, the error of the "
           r"estimator in~(iv) falls with fitted slopes $-0.30$ to $-0.35$ in $\log T$ (three record lengths each; standard "
           r"errors $0.001$ to $0.12$) over $T \in [2{,}000, 32{,}000]$ at $\Delta\eta = 0.1$, $0.05$ and $0.025$. "
           r"Part~(iv) predicts $\gamma/2 \approx 0.32$ at $\Delta\eta = 0.1$, using the memory margin of the search "
           r"interval, and the error does not grow as the spacing shrinks.")
    new = (r"We simulate the first example's principal equilibrium with the estimator exactly as defined (search interval "
           r"with $\mu = 0.2$; $200$ records per length; it never falls back). For a $50\%$ cut its median error falls with "
           r"fitted slopes " + ', '.join(parts[:2]) + ' and ' + parts[2] + r" in $\log T$ ($95\%$ $t$-intervals, six record "
           r"lengths from $2{,}000$ to $64{,}000$) at $\Delta\eta = 0.1$, $0.05$ and $0.025$, between the exponent "
           r"$\gamma/2$ that part~(iv) guarantees at the search floor ($" + g.replace(', ', '$, $') + r"$) and the exact exponent $h(D_\theta)/2 "
           r"\approx 0.47$ of Theorem~\ref{n:exactrate}; the error does not grow as the spacing shrinks.")
    return _r(t, old, new, 'main R4-002 R4-004 sec 7.3')


def main_text(t):
    t = _apply(t, MAIN, 'main')
    t = _table4(t)
    t = _sec73(t)
    t = _class_reports(t)
    t = _r(t, *NOTATION_CAPTION)
    t = _ai_declaration(t)
    t = _link_colors(t)
    t = _apply(t, MAIN_REFS, 'main')
    t = _sec_2015(t)
    t = _pp(t, 'main R2-014 pp')
    # page budget: the main reference list at footnote size, normal line spacing
    t = _r(t, r"\begin{list}{}{\small\selectfont", r"\begin{list}{}{\footnotesize\selectfont", 'main refs size')
    return us_style(t)


# ---------------------------------------------------------------------------------------------- supplement ---------
SUPP_LIT = r"""

\paragraph{Further related literature.} Theorem~\ref{M-n:crowding}(ii), in which a trader moves its observable memory toward a neighbor's to evade a fixed test, is a case of strategic classification \citep{hardt2016}; insiders' evasion of enforcement is documented by \citet{kacperczyk2024}, and dissimulation under disclosure, the counterpart of Proposition~\ref{M-n:relabelmain}, by \citet{huddart2001}. Here the evasion moves a memory rate rather than a feature or a trade size, and the test sees prices only. Heterogeneous-agent models of transaction taxes \citep{westerhoff2006} evaluate a tax for a known chartist and fundamentalist composition; Theorem~\ref{M-n:instruments} asks when that composition can be learned. Investor-class flow data are studied by \citet{grinblatt2000}; which investors matter for prices, and identification from heterogeneity across holders, are studied by \citet{koijen2024} and \citet{gabaix2024}. On the system-identification side, \citet{tsiamis2021} show that sample complexity can blow up, the counterpart of Theorem~\ref{M-n:cost}; optimal recovery of analytic continuations under a bound goes back to \citet{miller1970} and \citet{micchelli1977}, which Theorem~\ref{M-n:exactrate} applies to a dependent record."""

SUPP_BIB = r"""\bibitem[Donoho(1992)]{donoho1992} Donoho, D.L., 1992. Superresolution via sparsity constraints. \emph{SIAM Journal on Mathematical Analysis} 23(5), 1309--1331.
\bibitem[Gabaix and Koijen(2024)]{gabaix2024} Gabaix, X., Koijen, R.S.J., 2024. Granular instrumental variables. \emph{Journal of Political Economy} 132(7), 2274--2303.
\bibitem[Grinblatt and Keloharju(2000)]{grinblatt2000} Grinblatt, M., Keloharju, M., 2000. The investment behavior and performance of various investor types: A study of Finland's unique data set. \emph{Journal of Financial Economics} 55(1), 43--67.
\bibitem[Hardt et~al.(2016)]{hardt2016} Hardt, M., Megiddo, N., Papadimitriou, C., Wootters, M., 2016. Strategic classification. In: \emph{Proceedings of the 2016 ACM Conference on Innovations in Theoretical Computer Science}, pp.\ 111--122.
\bibitem[Heinrich and Kahn(2018)]{heinrich2018} Heinrich, P., Kahn, J., 2018. Strong identifiability and optimal minimax rates for finite mixture estimation. \emph{Annals of Statistics} 46(6A), 2844--2870.
\bibitem[Huddart et~al.(2001)]{huddart2001} Huddart, S., Hughes, J.S., Levine, C.B., 2001. Public disclosure and dissimulation of insider trades. \emph{Econometrica} 69(3), 665--681.
\bibitem[Kacperczyk and Pagnotta(2024)]{kacperczyk2024} Kacperczyk, M., Pagnotta, E., 2024. Legal risk and insider trading. \emph{Journal of Finance} 79(1), 305--355.
\bibitem[Koijen et~al.(2024)]{koijen2024} Koijen, R.S.J., Richmond, R.J., Yogo, M., 2024. Which investors matter for equity valuations and expected returns? \emph{Review of Economic Studies} 91(4), 2387--2424.
\bibitem[Micchelli and Rivlin(1977)]{micchelli1977} Micchelli, C.A., Rivlin, T.J., 1977. A survey of optimal recovery. In: \emph{Optimal Estimation in Approximation Theory}, pp.\ 1--54. Plenum, New York.
\bibitem[Miller(1970)]{miller1970} Miller, K., 1970. Least squares methods for ill-posed problems with a prescribed bound. \emph{SIAM Journal on Mathematical Analysis} 1(1), 52--74.
\bibitem[Tsiamis and Pappas(2021)]{tsiamis2021} Tsiamis, A., Pappas, G.J., 2021. Linear systems can be hard to learn. In: \emph{Proceedings of the 60th IEEE Conference on Decision and Control}, pp.\ 2903--2910.
\bibitem[Westerhoff and Dieci(2006)]{westerhoff2006} Westerhoff, F., Dieci, R., 2006. The effectiveness of Keynes--Tobin transaction taxes when heterogeneous agents can trade in different markets: A behavioral finance approach. \emph{Journal of Economic Dynamics and Control} 30(2), 293--322.
\bibitem[Wu and Yang(2020)]{wu2020} Wu, Y., Yang, P., 2020. Optimal estimation of Gaussian mixtures via denoised method of moments. \emph{Annals of Statistics} 48(4), 1981--2007.
"""

SUPP = [
    # R1-004: Table S8
    (r"Thm.~\ref{M-n:thm_eqreduced}; Prop.~\ref{T-n:interv};", r"Thm.~\ref{M-n:thm_eqreduced} (at the principal roots, "
     r"Prop.~\ref{prop:principalbarrier}, on paper only); Prop.~\ref{T-n:interv};", 'R1-004 S8'),
    # R4-011
    (r"Rate-based proxy $\ln(5)/I$ (the Bretagnolle--Huber bound for $5\%$ per error),",
     r"Rate-based proxy $\ln(5)/I$ (the Bretagnolle--Huber bound for $5\%$ per error; not comparable with Main "
     r"Table~\ref{M-tab:stakes}, which uses Pinsker's inequality with both errors at most $1/4$),", 'R4-011'),
    # R5-001
    (r"committed to the public repository before the test data were read",
     r"committed to the authors' time-stamped repository (history available on request) before the test data were "
     r"read", 'R5-001'),
    # R1-002
    (r"which is continuous and positive on $(\max(\bar a, \bar r), 1]$",
     r"which is continuous and positive on $(\max(D_{\min}, \bar r), 1]$", 'R1-002'),
    # R1-007
    (r"Part~(i) is Proposition~\ref{M-n:target}(ii)--(iii).",
     r"Part~(i) is Proposition~\ref{M-n:target}(ii)--(iii), proved there for reset records; it holds for direct tap "
     r"records too, since the tap gap satisfies $\|\Delta k\|_2 \le \|\Delta k\|_1 = O((\Delta\eta)^{2K-1})$ (proof of "
     r"Main Theorem~\ref{M-n:cost}).", 'R1-007'),
    # R1-001: Theorem S8.1
    (r"The principal branch, the largest root continued from $\lambda = 0$, folds at the first local maximum "
     r"$\lambda_1 \le \lambda_{\mathrm{crit}}$ of $\rho(D) = (1 - D)/[\kappa_-(D)S_M(D)]$ reached from $D = 1$, and "
     r"$\lambda_1 = \lambda_{\mathrm{crit}}$ when $\rho$ has a single local maximum on $(\max(D_{\min}, \max_i r_i), 1)$.",
     r"Since $F_-(\cdot; \lambda) = D - 1 + \lambda\kappa_-(D)S_M(D)$ is strictly convex on "
     r"$(\max(D_{\min}, \max_i r_i), 1]$, it has at most two roots there, $\rho(D) = (1 - D)/[\kappa_-(D)S_M(D)]$ has a "
     r"single local maximum, and the principal branch, the largest root continued from $\lambda = 0$, reaches "
     r"$\lambda_{\mathrm{crit}}$.", 'R1-001 S8.1(i)'),
    (r"Under the non-degenerate quadratic fold condition $F_{DD}(D_{\mathrm{crit}}; \lambda_{\mathrm{crit}}) > 0$ on "
     r"$F_-(D; \lambda) \equiv D - 1 + \lambda \kappa_-(D) S_M(D)$, which we assume, as",
     r"Since $\partial_{DD}F_- > 0$ (proof), as", 'R1-001 S8.1(ii)'),
    (r"At $\lambda = \lambda_{\mathrm{crit}}$ with $D_{\mathrm{crit}} > \max(D_{\min}, \max_i r_i)$ and $F_{DD} > 0$,",
     r"At $\lambda = \lambda_{\mathrm{crit}}$,", 'R1-001 S8.1(iii)'),
    (r"For $0 < \lambda < \lambda_{\mathrm{crit}}$, $F_-(D_{\mathrm{crit}}; \lambda) < 0 < F_-(1; \lambda)$, so a root "
     r"lies in $(D_{\mathrm{crit}}, 1)$. For $D < 1$, $F_-(D; \lambda) = 0$ exactly when $\rho(D) = \lambda$, so the "
     r"largest root is $\max\{D : \rho(D) = \lambda\}$; it moves continuously as $\lambda$ rises until $\lambda$ "
     r"reaches the first local maximum $\lambda_1$ of $\rho$ met from $D = 1$, and jumps there if "
     r"$\lambda_1 < \lambda_{\mathrm{crit}}$.",
     r"\emph{Convexity.} Write $y = D - \bar a$, $t = 2A\sigma_F\sigma_\xi$ and $s = \sqrt{y^2 - t^2}$, so that "
     r"$\kappa_-(D) = D(y - s)/(2A\sigma_\xi^2)$ with $y - s = t^2/(y + s) > 0$. Then $\{D(y - s)\}' = (y - s)(1 - D/s) "
     r"< 0$ and $\{D(y - s)\}'' = (t^2/s)\{D/s^2 - 2/(y + s)\} > 0$, because $D \ge y > s$ gives $D/s^2 > 1/s \ge "
     r"2/(y + s)$: $\kappa_-$ is positive, decreasing and strictly convex on $(D_{\min}, 1]$. For positive weights $S_M$ "
     r"is positive, decreasing and strictly convex on $(\max_i r_i, 1]$. Since $(fg)'' = f''g + 2f'g' + fg''$, the "
     r"product of two positive, decreasing, strictly convex functions is strictly convex, so $F_-(\cdot; \lambda)$ is "
     r"strictly convex for $\lambda > 0$ (Lean: \texttt{p1\_\allowbreak{}fragility\_\allowbreak{}FDD\_\allowbreak{}pos"
     r"\_\allowbreak{}all\_\allowbreak{}K}) and has at most two roots. For $D < 1$, $F_-(D; \lambda) = 0$ exactly when "
     r"$\rho(D) = \lambda$, so $\rho$ takes each positive value at most twice; a continuous function that vanishes at "
     r"$D = 1$ and has two local maxima takes some value three times, so $\rho$ has a single local maximum, at "
     r"$D_{\mathrm{crit}}$, and decreases on $(D_{\mathrm{crit}}, 1)$. For $0 < \lambda < \lambda_{\mathrm{crit}}$, "
     r"$F_-(D_{\mathrm{crit}}; \lambda) < 0 < F_-(1; \lambda)$, so the largest root lies in $(D_{\mathrm{crit}}, 1)$, "
     r"moves continuously with $\lambda$ and reaches $D_{\mathrm{crit}}$ as $\lambda \uparrow \lambda_{\mathrm{crit}}$.",
     'R1-001 proof'),
    # R1-004: uniformity of the principal-root barrier
    (r"which gives the bound on $N$.",
     r"which gives the bound on $N$. The constants are uniform as $\Delta\eta \to 0$ whenever the limiting economy, with "
     r"its whole weight at $r_c$, has a simple principal root: both populations converge to it, and $\nu$, $\delta_1$, "
     r"$\mu$ and $\mathfrak{m}$ can then be fixed for all small $\Delta\eta$ by continuity.", 'R1-004 uniform'),
    # R3-015
    (r"rising fee and spread revenue attracts dealer capital", r"(a conjecture, not proved here) rising fee and spread "
     r"revenue would attract dealer capital", 'R3-015'),
    # R5-017
    (r"two noise-injection checks also pass.", r"one pre-specified noise-injection test (two hypotheses) passes, and a "
     r"third, descriptive hypothesis holds.", 'R5-017 a'),
    (r"Noise injection with real Bitcoin price noise (2 tests): price-only requirement slopes $-6.01$ for $K=2$ (pass) "
     r"and $-9.81$ for $K=3$ (holds).",
     r"Noise injection with real Bitcoin price noise (one test of two hypotheses, and one descriptive hypothesis): "
     r"price-only requirement slope $-6.01$ for $K=2$ (pass, with the tagged hypothesis) and $-9.81$ for $K=3$ "
     r"(descriptive; holds).", 'R5-017 b'),
    # R5-023
    (r"\caption{Surveillance paradox crowding rates under one-sided vs.\ composite GLRT tests",
     r"\caption{Crowding rates under a one-sided and a two-sided (generalized likelihood-ratio) test", 'R5-023'),
    # R5-024
    (r"and Vieta conditional variance ceiling $V(\lambda_{\mathrm{crit}})<2\sigma_F^2$ (Panel~B)",
     r"and the conditional variance with its ceiling $V(\lambda_{\mathrm{crit}})<2\sigma_F^2$, which follows from "
     r"Vieta's identity for the two impact roots (Panel~B; the ceiling lies above the plotted range)", 'R5-024'),
    # R2-007
    (r"The construction uses the $K$-point Gauss and Gauss--Radau rules of the same weight function:",
     r"The construction is the moment-matching construction of the lower bounds for mixtures and super-resolution "
     r"\citep{donoho1992,heinrich2018,wu2020}. It uses the $K$-point Gauss and Gauss--Radau rules of the same weight "
     r"function:", 'R2-007'),
    # R2-013
    (r"exponential sums with closely spaced exponents. arXiv preprint arXiv:2302.05883.",
     r"exponential sums with closely spaced exponents. Working paper, arXiv:2302.05883 (version 2, 2024).", 'R2-013 S'),
    # R4-009
    (r"fixed per stock afterwards, so the holdout uses no holdout information.",
     r"fixed per stock afterwards, so the holdout uses no holdout information. Within the development period it uses "
     r"the whole period, so the filter looks ahead there, and the bootstrap intervals of Main Table~\ref{M-tab:taiwan} "
     r"hold $\hat\beta$ and the filtered series fixed: they do not include the estimation error of $\hat\beta$.",
     'R4-009'),
    # R4-013
    (r"not a deposit with a third-party registry;", r"not a deposit with a third-party registry, so a third party "
     r"cannot verify it without that history;", 'R4-013'),
    # R4-007
    (r"The measurement follows a protocol fixed before the run, on the development period of the registered test",
     r"The measurement follows a protocol fixed before the run, on the development period of the registered test; the "
     r"protocol was written on 21~November 2026, after the holdout result of 8~November was known, and no holdout "
     r"data enter it", 'R4-007'),
]


def _supp_lit(t):
    """R2-002, R2-004, R2-005, R2-006, R2-011, R2-012: further related literature in Section S6."""
    j = t.index(r'\paragraph{Memory.}')
    STATS['supp R2 literature'] = 1
    t = t[:j] + SUPP_LIT.strip() + '\n\n' + t[j:]
    i = t.index('\n', t.index(r'\begin{thebibliography}')) + 1
    entries = re.findall(r'\\bibitem.*?(?=\n\\bibitem|\n\\end\{thebibliography\})', t[i:], re.S)
    for e in SUPP_BIB.strip().split('\n'):
        key = re.search(r'\]\{([^}]+)\}', e).group(1)
        body = re.sub(r'^\\bibitem\[[^\]]*\]\{[^}]*\}\s*', '', e)
        same = [x for x in entries if _ay(re.sub(r'^\\bibitem\[[^\]]*\]\{[^}]*\}\s*', '', x)) == _ay(body)]
        if '{' + key + '}' in t[i:] or same:
            if same and '{' + key + '}' not in t[i:]:
                t = t.replace('{' + key + '}', '{' + re.search(r'\]\{([^}]+)\}', same[0]).group(1) + '}')
            continue
        entries.append(e)
    end = t.index(r'\end{thebibliography}')

    def sort_key(e):
        body = re.sub(r'^\\bibitem\[[^\]]*\]\{[^}]*\}\s*', '', e)
        return re.sub(r'\\[a-zA-Z]+|[{}\\`\'"~]', '', body).strip().lower()
    entries.sort(key=sort_key)
    STATS['supp bib entries'] = len(entries)
    return t[:i] + '\n'.join(x.strip() for x in entries) + '\n' + t[end:]


def _supp_seeds_plain(t):
    """R5-003: the named supplement prints seeds as plain integers again (panel3 had grouped them)."""
    for old, new in ((r"seed $20{,}261{,}128$", r"seed $20261128$"), (r"seed $20{,}261{,}107$", r"seed $20261107$"),
                     (r"$6.8764\times10^{-3}$ at $w=10$, against $\Phi^*=6.8764\times10^{-3}$",
                      r"$0.0068764$ at $w=10$, against $\Phi^*=0.0068764$")):
        t = _r(t, old, new, 'supp R5-003 seeds')
    return t


def _bare_delta(t, who):
    """R5-029: the half-spacing is written Delta-eta, also where the supplement and appendix wrote a bare Delta."""
    n0 = t
    t = re.sub(r'\\Delta\^\{', r'(\\Delta\\eta)^{', t)
    t = re.sub(r'\\Delta\^(\d)', r'(\\Delta\\eta)^\1', t)
    STATS[who] = sum(1 for a, b in zip(n0.split('\n'), t.split('\n')) if a != b)
    return t


def stack_ranges(s):
    """R5-025: in the lower panel of Table S6 each foreign / uniform pair of ranges is stacked in its cell."""
    return re.sub(r"(\$\[[^\]$]*\]\$) / (\$\[[^\]$]*\]\$)", r"\\shortstack{\1\\\\ \2}", s)


def _table_s6(t):
    i = t.index(r'\label{tab:p1m_sensitivity}')
    j = t.index(r'\vspace{6pt}', i)
    k = t.index(r'\end{table}', j)
    low = t[j:k]
    low = _r(low, r"Ranges: foreign / uniform", r"Ranges: foreign (top), uniform (bottom)", 'supp R5-025 head')
    low = stack_ranges(low)
    return t[:j] + low + t[k:]


def _figure_s1_labels(t):
    """R5-021: the two edge labels of Figure S1 sit on their arrows."""
    t = _re(t, r"\\node\[anchor=east\] at \([^)]*\) \{a functional of \$k\$\};\n?", "", 'supp R5-021 a')
    t = _re(t, r"\\node\[anchor=west\] at \([^)]*\) \{the atoms of \$M\$\};\n?", "", 'supp R5-021 b')
    t = _r(t, r"\draw[arr] (ker.south) -- (agg.north);",
           r"\draw[arr] (ker.south) -- node[sloped, above, pos=0.72]{a functional of $k$} (agg.north);", 'supp R5-021 c')
    t = _r(t, r"\draw[arr] (ker.south) -- (comp.north);",
           r"\draw[arr] (ker.south) -- node[sloped, above, pos=0.72]{the atoms of $M$} (comp.north);", 'supp R5-021 d')
    return t


def _supp_s17(t):
    """R4-001, R4-002: Section S17(d) reports the run with the estimators as defined, every length."""
    b = _ead()['part_b_table_4']
    rows = []
    for r in b['rows']:
        R = r['returns']
        T = r['T']
        lab = (f"{T // 1000000}$ million" if T >= 1000000 else f"{T:,}$".replace(',', '{,}'))
        rows.append(f"${R['median_with_fallback']:.3f}$ $[{R['ci95_with_fallback'][0]:.3f}, {R['ci95_with_fallback'][1]:.3f}]$ "
                    f"at ${lab} (fallback in ${100 * R['fallback_share']:.0f}\\%$)")
    x = [r for r in b['rows'] if r['pricing_errors']]
    xs = '; '.join(f"${r['pricing_errors']['median_with_fallback']:.5f}$ at $" + f"{r['T']:,}$".replace(',', '{,}')
                   for r in x)
    sent = (r" A third, post hoc run (5~December 2026, seed $20261206$) uses the estimators exactly as the theorems define "
            r"them: the search interval $[\max(D_{\min}, \bar r) + \mu, 1]$ with $\mu = 0.2$, the pre-cut root clipped "
            r"into it, and the fixed fallback $\bar a$ (the budget after a full cut) when the plug-in is undefined or no "
            r"root is found; $200$ records per length. From returns the median errors are " + '; '.join(rows) +
            r"; up to $8$ million the median is the fallback's error, $0.088$. From pricing "
            r"errors the estimator never falls back (" + xs + r"). In Section~\ref{M-sec:eqcutsec}'s simulation the "
            r"pricing-error estimator as defined never falls back either.")
    i = t.index(r"At these record lengths fundamental news dominates sampling error")
    STATS['supp R4-001 S17'] = 1
    return t[:i] + sent.strip() + ' ' + t[i:]


def supplement(t):
    t = _apply(t, SUPP, 'supp')
    t = _supp_s17(t)
    t = _table_s6(t)
    t = _figure_s1_labels(t)
    t = _supp_lit(t)
    t = _bare_delta(t, 'supp R5-029')
    t = _pp(t, 'supp R2-014 pp')
    t = _bib_from_main(t, 'supp bib from main')
    for old, new in ((r"\emph{Journal of Financial Economics} 115, 1--24.", r"\emph{Journal of Financial Economics} 115(1), "
                      r"1--24."),
                     (r"\emph{Journal of Financial Economics} 129, 203--227.", r"\emph{Journal of Financial Economics} "
                      r"129(2), 203--227.")):
        t = _r(t, old, new, 'supp Barberis issue')
    t = _pdftitle(t, 'Online Supplement', 'supp R5-034')
    return us_style(t)


# ---------------------------------------------------------------------------------------------- appendix -----------
PDFTITLE = r"\usepackage[colorlinks=true,linkcolor=blue!50!black,citecolor=blue!50!black,urlcolor=blue!50!black]{hyperref}"


def _pdftitle(t, title, who):
    """R5-034: the named supplement and appendix carry a PDF title."""
    return _r(t, PDFTITLE, PDFTITLE + "\n\\hypersetup{pdftitle={Prices Reveal How Much, Not Who: " + title + "}}", who)


MAIN_BIB = {}


def _ay(body):
    """Authors and year of a reference entry, e.g. ('Wu, Y., Yang, P.', '2020')."""
    m = re.match(r"(.*?), (\d{4}[a-d]?)\.", body.strip())
    return (re.sub(r'\s+', ' ', m.group(1)), m.group(2)) if m else None


def _bib_from_main(t, who):
    """R2-014, R5-027: entries also in the main list take the main list's form (issue numbers, "pp.", chapters)."""
    i = t.index(r'\begin{thebibliography}')
    n = 0

    def fix(m):
        nonlocal n
        head, body = m.group(1), m.group(2)
        k = _ay(body)
        if k in MAIN_BIB and MAIN_BIB[k] != body.strip():
            n += 1
            return head + MAIN_BIB[k]
        return m.group(0)
    tail = re.sub(r"(\\bibitem\[[^\]]*\]\{[^}]*\} )([^\n]*)", fix, t[i:])
    STATS[who] = n
    return t[:i] + tail


def _sort_bib(t, who):
    i = t.index('\n', t.index(r'\begin{thebibliography}')) + 1
    j = t.index(r'\end{thebibliography}')
    entries = re.findall(r'\\bibitem.*?(?=\n\\bibitem|\n*$)', t[i:j].strip() + '\n', re.S)

    def key(e):
        body = re.sub(r'^\\bibitem\[[^\]]*\]\{[^}]*\}\s*', '', e)
        return re.sub(r'\\[a-zA-Z]+|[{}\\`\'"~]', '', body).strip().lower()
    s = sorted(entries, key=key)
    STATS[who] = sum(1 for a, b in zip(entries, s) if a != b)
    return t[:i] + '\n'.join(e.strip() for e in s) + '\n' + t[j:]


def technical(t):
    t = _bare_delta(t, 'tech R5-029')
    t = _pp(t, 'tech R2-014 pp')
    t = _bib_from_main(t, 'tech bib from main')
    # the one DOI (Ing and Wei) goes with the main-list form above
    if 'doi.org' in t[t.index(r'\begin{thebibliography}'):]:
        raise SystemExit('panel4_1205 [tech DOI]: a DOI is left in the appendix list')
    t = _sort_bib(t, 'tech bib sorted')
    t = _pdftitle(t, 'Technical Appendix', 'tech R5-034')
    return us_style(t)


def _move_known(main, supp):
    """Page budget: Table 2 (closest known results) moves to the Online Supplement, after Table S1; the introduction keeps
    its paragraph on what is new and what is not."""
    import panel_1205
    i = main.index(r'\label{tab:known}')
    s = main.rfind(r'\begin{table}', 0, i)
    e = main.index(r'\end{table}', i) + len(r'\end{table}')
    tab = main[s:e]
    main = main[:s].rstrip() + '\n\n' + main[e:].lstrip()
    main = _r(main, r"Table~\ref{tab:known} sets them beside the closest known results",
              r"Table~\ref{S-tab:known} in the Online Supplement sets them beside the closest known results",
              'main move Table 2 a')
    main = _r(main, r"Table~\ref{tab:known} collects the comparison", r"Table~\ref{S-tab:known} (Online Supplement) "
              r"collects the comparison", 'main move Table 2 b')
    tab = _r(tab, r"\caption{Closest known results and what this paper adds.",
             r"\caption{Closest known results and what the paper adds (the works cited are in the main text's reference "
             r"list).", 'supp Table 2 caption')
    j = supp.index(r'\end{table}', supp.index(r'\label{tab:mainmap}')) + len(r'\end{table}')
    supp = supp[:j] + '\n\n' + panel_1205._to_supplement_refs(tab) + '\n' + supp[j:]
    return main, supp


def apply(main, supp, tech):
    main = main_text(main)
    main, supp = _move_known(main, supp)
    i = main.index(r'\section*{References}')
    for m in re.finditer(r"\\item ([^\n]*)", main[i:]):
        body = m.group(1)
        k = _ay(body)
        if k:
            MAIN_BIB.setdefault(k, body.strip())
    return main, supplement(supp), technical(tech)
