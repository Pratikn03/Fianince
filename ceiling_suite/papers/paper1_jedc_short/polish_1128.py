"""Final editorial pass (28 November 2026, evening), applied after revision_1128b.

1. Errors: the garbled clause in the conclusion.
2. Internal project codes (spec P1T, P1M, P7S, ledger codes E1-E26, amendment labels, repository paths) replaced by
   descriptions.
3. Tool language: file names (scripts, results files, Lean files, Lean declaration names) removed from the prose of the
   main text and of the supplement outside its verification sections; the scripts are listed instead in one
   reproducibility table in the verification section. The numbers each check produced stay in the text.
4. Over-explained passages tightened: the title-page paragraph, two introduction paragraphs, the Taiwan
   qualifications, several long sentences. The registered wording quoted from the Taiwan readout is unchanged.
   Statements that the closure modules of 28 November now machine-check are no longer described as on paper.
Every replacement asserts that its target occurs exactly once.
"""
import re

import revision_1128b as R

rep = R.rep


# ============================================================================ main text ==========================

TITLE_OLD = (r"\noindent\textbf{Online Supplement and Replication:} References of the form ``Supplement Theorem~S4.1'' are to the Online Supplement, which states every result in full; the full working paper (Niroula et al., 2026d) collects further results on the feedback model. Technical lemmas, extended proofs and numerical checks are in the Online Supplement. Lean~4 formalizations check the deterministic steps and several finite-sample probability bounds; asymptotic steps are proved on paper. Supplement Table~\ref{S-tab:claims} records, for every main-text result, whether it is proved in Lean from Mathlib, proved in Lean under stated hypotheses, or proved on paper only. Replication files are available from the authors on request. Extensions to breach cascades, strategic insiders, and nonlinear or learning traders appear in a companion note (Niroula et al., 2026c).")
TITLE_NEW = (r"\noindent\textbf{Online Supplement:} Results numbered S1, S2, \ldots{} are in the Online Supplement, which contains all proofs. Lean~4 formalizations check the deterministic steps and several finite-sample probability bounds; asymptotic steps are proved on paper (Supplement Table~\ref{S-tab:claims}). Extensions to breach cascades, strategic insiders and nonlinear or learning traders are in a companion note (Niroula et al., 2026c); further results on the feedback model are in the full working paper (Niroula et al., 2026d). Replication files are available from the authors on request.")

MAIN_RESULT_OLD = r"""\textbf{The main result.} Theorem~\ref{n:separation} is a supervisory separation stated inside one experiment. In one passive record of pricing errors, given persistence, impact and a memory bound, whether a uniform feedback cut meets a stability ceiling depends on the population only through the aggregate budget, which the record estimates at a near-parametric rate however close the traders' memories are (Theorem~\ref{n:passiveupper}); whether a targeted restriction meets the same ceiling can require of order $(\Delta\eta)^{-(4K-2)}$ observations of the same record (Proposition~\ref{n:target}). The same separation holds for reset probes, where verified class tags also remove the spacing penalty for class weights (Theorem~\ref{n:disc}), and without tags the uniform cut is minimax over labelings (Theorem~\ref{n:minimax}). Theorem~\ref{n:eqcut} takes the uniform cut into the dealer equilibrium, where the cut moves impact and persistence. The post-cut budget then depends on the population through the Stieltjes transform of the merged measure at the new dealer root, so the fixed-impact formula is wrong in size and, on a lower equilibrium branch, in sign. On the principal branch a cut lowers the budget, populations that prices cannot tell apart end within $(\Delta\eta)^{2K-1}$ of each other, and one passive record estimates the post-cut budget at a polynomial rate that does not depend on the spacing. A pilot of a targeted restriction removes the penalty after the fact: the pilot record identifies the post-restriction budget directly, and the change in the price response identifies the removed groups' kernel, exactly when impact is fixed and after a correction fixed by the two dealer roots in equilibrium (Theorem~\ref{n:pilot})."""
MAIN_RESULT_NEW = r"""\textbf{The main result.} Theorem~\ref{n:separation} separates the two kinds of policy within one passive record of pricing errors. Given persistence, impact and a memory bound, whether a uniform feedback cut meets a stability ceiling depends on the population only through the aggregate budget, which the record estimates at a near-parametric rate however close the traders' memories are (Theorem~\ref{n:passiveupper}). Whether a targeted restriction meets the same ceiling can require of order $(\Delta\eta)^{-(4K-2)}$ observations of the same record (Proposition~\ref{n:target}). With reset probes the same separation holds, and verified class tags remove the spacing penalty for class weights (Theorem~\ref{n:disc}); without tags the uniform cut is minimax over labelings (Theorem~\ref{n:minimax}). In the dealer equilibrium a cut also moves impact and persistence, so the fixed-impact formula is wrong in size and, on a lower equilibrium branch, in sign. On the principal branch the cut still lowers the budget, and one passive record estimates its effect at a rate that does not depend on the spacing (Theorem~\ref{n:eqcut}). A pilot of a targeted restriction removes the penalty after the fact: the pilot record identifies the post-restriction budget directly (Theorem~\ref{n:pilot})."""

SUPPORT_OLD = r"""\textbf{Supporting results.} Theorem~\ref{n:cost} proves the barrier for passive observation and for active impulse probes. It extends to smooth causal rule families and is matched by Prony and minimum-distance recovery (Supplement Theorems~\ref{S-n:univ} and~\ref{S-n:shape}), and it does not vanish as the market approaches instability (Supplement Proposition~\ref{S-prop:nearcrit}; Figure~\ref{fig:near-instability}). Market-wide linear functionals of the merged measure, such as discounted feedback or single-lag taps, are estimated at the parametric rate $\sigma^2\epsilon^{-2}$ whatever the spacing (Theorem~\ref{n:questions} and Corollary~\ref{n:sep}). In a Gaussian feedback market, the Kullback--Leibler divergence between two candidate populations equals half the cumulative excess forecast MSE divided by the innovation variance (Theorem~\ref{n:dual}): composition does not matter for forecasting prices, only for attributing them. Smooth quadratic trading charges can be evaluated from passive pricing-error records, while proportional taxes, exit thresholds and binding turnover caps cannot (Supplement Proposition~\ref{S-thm:instruments}), and with verified partial tags, policies uniform within each tagged group are minimax (Supplement Theorem~\ref{S-n:minimaxtags})."""
SUPPORT_NEW = r"""\textbf{Supporting results.} Theorem~\ref{n:cost} proves the barrier for passive observation and for impulse probes. It extends to smooth causal rule families, is attained by Prony and minimum-distance recovery (Supplement Theorems~\ref{S-n:univ} and~\ref{S-n:shape}), and does not vanish as the market approaches instability (Supplement Proposition~\ref{S-prop:nearcrit}; Figure~\ref{fig:near-instability}). Market-wide linear functionals of the merged measure, such as discounted feedback, are estimated at the parametric rate $\sigma^2\epsilon^{-2}$ whatever the spacing (Theorem~\ref{n:questions} and Corollary~\ref{n:sep}). Composition does not matter for forecasting prices, only for attributing them: the divergence between two candidate populations is half the cumulative excess forecast error relative to the innovation variance (Theorem~\ref{n:dual}). Smooth quadratic trading charges can be evaluated from passive records, unlike proportional taxes and binding caps (Supplement Proposition~\ref{S-thm:instruments}), and with verified partial tags, policies uniform within each tagged group are minimax (Supplement Theorem~\ref{S-n:minimaxtags})."""

SENTENCES_MAIN = [
    (r"The exponent $4K-2$ does not rely on exponential memory or linear rules: for any family of causal rules smooth in a type parameter, with $2K-1$ bounded derivatives, two $K$-type populations within $\Delta$ give flow gaps of order $\Delta^{2K-1}$ and need of order $\sigma^2\Delta^{-(4K-2)}$ observations to tell apart, and for linear rules satisfying a local derivative rank condition (exponential and power-law memory among them) minimum-distance recovery attains that order (Supplement Theorems~\ref{S-n:univ} and~\ref{S-n:shape}).",
     r"The exponent $4K-2$ does not rely on exponential memory or linear rules. For any family of causal rules smooth in a type parameter, with $2K-1$ bounded derivatives, two $K$-type populations within $\Delta$ give flow gaps of order $\Delta^{2K-1}$ and need of order $\sigma^2\Delta^{-(4K-2)}$ observations to tell apart. For linear rules satisfying a local derivative rank condition, exponential and power-law memory among them, minimum-distance recovery attains that order (Supplement Theorems~\ref{S-n:univ} and~\ref{S-n:shape})."),
    (r"Furthermore, composition is unnecessary for forecasting the pricing error $x_t$ itself: with known parameters, the price record and the class-flow record yield the exact same optimal forecast, and for an unknown stable population, at each fixed parameter under the conditions of the forecasting result a fitted autoregression of order $L_T = \lceil c \log T \rceil$ attains the oracle risk up to $O(\sigma^2 \log T / T)$ (Ing and Wei, 2005), while a Bayesian $\mathrm{AR}(L)$ achieves expected cumulative log-loss per observation $O(\log^2(T+1)/T)$ under fixed uniform stability and memory bounds (Supplement Theorems~\ref{S-n:irr} and~\ref{S-n:uniformlog}).",
     r"Composition is also unnecessary for forecasting the pricing error $x_t$ itself. With known parameters, the price record and the class-flow record yield the same optimal forecast. For an unknown stable population, a fitted autoregression of order $L_T = \lceil c \log T \rceil$ attains the oracle risk up to $O(\sigma^2 \log T / T)$ at each fixed parameter (Ing and Wei, 2005), and a Bayesian $\mathrm{AR}(L)$ achieves expected cumulative log-loss per observation $O(\log^2(T+1)/T)$ under uniform stability and memory bounds (Supplement Theorems~\ref{S-n:irr} and~\ref{S-n:uniformlog})."),
    (r"Because a zero-memory group is observationally equivalent to baseline persistence (Supplement Theorem~\ref{S-thm:merged}(i)), calibrating a uniform cut requires known $(a,\kappa)$ and a memory bound $\bar r<1$, under which the omitted tail beyond lag $L$ is at most $W\bar r^L/(1-\bar r)$; summing the impulse response of reset records at logarithmic depth estimates $S$ to accuracy $\epsilon$ in $O(\sigma^2\epsilon^{-2}\log(1/\epsilon))$ experiments (Theorem~\ref{n:separation}(iii)); one passive pricing-error record suffices at rate $O(\epsilon^{-2}\log^2(1/\epsilon))$ (Theorem~\ref{n:separation}(i)).",
     r"Because a zero-memory group is observationally equivalent to baseline persistence (Supplement Theorem~\ref{S-thm:merged}(i)), calibrating a uniform cut requires known $(a,\kappa)$ and a memory bound $\bar r<1$, under which the omitted tail beyond lag $L$ is at most $W\bar r^L/(1-\bar r)$. Summing the impulse response of reset records at logarithmic depth then estimates $S$ to accuracy $\epsilon$ in $O(\sigma^2\epsilon^{-2}\log(1/\epsilon))$ experiments (Theorem~\ref{n:separation}(iii)), and one passive pricing-error record suffices at rate $O(\epsilon^{-2}\log^2(1/\epsilon))$ (Theorem~\ref{n:separation}(i))."),
    (r"Market structure shapes these daily series: TWSE had reduced its periodic call-auction interval in four steps from 25 to 5 seconds between 2010 and 2014 (Twu and Wang, 2018), expanded day trading in 2014, widened daily price limits ($\pm 7\%\to\pm 10\%$, June~2015), publishes daily post-close institutional summaries permitting next-day copycatting outside Theorem~\ref{n:suff}, and shifted to continuous matching on 23~March~2020.",
     r"Market structure shapes these daily series. TWSE reduced its periodic call-auction interval in four steps from 25 to 5 seconds between 2010 and 2014 (Twu and Wang, 2018), expanded day trading in 2014, widened daily price limits from $\pm 7\%$ to $\pm 10\%$ in June~2015, and shifted to continuous matching on 23~March~2020. It also publishes daily post-close institutional summaries, which permit next-day copycatting outside Theorem~\ref{n:suff}."),
    (r"In the Gaussian shift experiment with $\alpha = 0.05$, $k = 1$, $\delta_0 = 0.2$, $L = 1$ and $c = 1$ (replication archive), the bound",
     r"In the Gaussian shift experiment with $\alpha = 0.05$, $k = 1$, $\delta_0 = 0.2$, $L = 1$ and $c = 1$, the bound"),
    (r"surveillance invites crowding that no longer record undoes", r"surveillance invites crowding that a longer record does not undo"),
    (r"Second, the registered 2019--2023 out-of-sample holdout (spec P1T; Supplement Section~\ref{S-sec:p1t}) asks",
     r"The registered 2019--2023 out-of-sample holdout (Supplement Section~\ref{S-sec:p1t}) asks"),
]


def taiwan_qualifications():
    e = R._ei('block20')
    c = e['ci']
    le, fd = R._spec('limit_excluded'), R._spec('first_differenced')
    rp_le = R._rng('limit_excluded', 'P_panel')
    rp_fd = R._rng('first_differenced', 'P_panel')
    g, iv = R.g, R.iv
    s = (r"\paragraph{Qualifications.} First, the data reject the common impact that Table~\ref{tab:taiwan} assumes. Class-specific impacts are $"
         + g(c['kappa_Foreign']['est']) + r"$ $" + iv(c['kappa_Foreign']['ci95']) + r"$ (foreign), $" + g(c['kappa_Trust']['est']) + r"$ $"
         + iv(c['kappa_Trust']['ci95']) + r"$ (trusts) and $" + g(c['kappa_Dealers']['est']) + r"$ $" + iv(c['kappa_Dealers']['ci95'])
         + r"$ (dealers), and the Wald test of equal impacts has $p = " + g(e['p_chi2'], 1) + r"$ (bootstrap $p = " + f"{e['p_bootstrap']:.3f}"
         + r"$, the smallest $" + f"{e['B_used']}" + r"$ resamples allow; Supplement Section~\ref{S-app:barrier}). With these impacts the foreign and trust contributions are both about $"
         + g(c['H_Foreign_class_impact']['est']) + r"$ ($" + iv(c['H_Foreign_class_impact']['ci95']) + r"$ and $" + iv(c['H_Trust_class_impact']['ci95'])
         + r"$), so the ranking in Table~\ref{tab:taiwan} rests on the rejected restriction; the total, $" + g(c['U_class_impact']['est']) + r"$ $"
         + iv(c['U_class_impact']['ci95']) + r"$, stays small. Decoupling feedback from flow persistence (a free ten-day distributed lag of $x$) gives a foreign contribution of $0.0013$ $[0.0011, 0.0015]$. "
         + r"Second, item~3 grants the price-only supervisor the persistences, the impact and the non-feedback law, all estimated with the tags; separating feedback worth $0.0017$ from a budget of $0.97$ with prices alone is the problem Proposition~\ref{n:target} assumes away. "
         + r"Third, the information gap survives the specifications under which the responses change sign (footnote~\ref{fn:persist}; Supplement Table~\ref{S-tab:p1m_sensitivity}; development data, not registered). Per stock-day, tags carry $"
         + g(R._ratio('limit_excluded')) + r"$ times the information of prices with price-limit days excluded and $" + g(R._ratio('first_differenced'))
         + r"$ times under first differencing ($" + g(R._ratio('baseline')) + r"$ in the baseline). With limit days excluded, the price-consistent foreign contribution ranges over $"
         + iv([rp_le['H_Foreign']['min'], rp_le['H_Foreign']['max']]) + r"$, against $" + iv([rp_le['U']['min'], rp_le['U']['max']])
         + r"$ for the uniform cut. Under first differencing, however, the foreign contribution is negative, $" + g(fd['effects']['H'][0]) + r"$ $"
         + iv(fd['bootstrap']['ci']['H_Foreign']['ci95']) + r"$, and " + ("no composition with nonnegative weights matches the record" if rp_fd.get('empty') else "the nonnegative class still matches the record")
         + r", so the sign of a foreign halt's effect does not survive the specification. A longer bootstrap block (mean 60) leaves the intervals nearly unchanged. "
         + r"Fourth, the calendar-year conversions assume cross-stock independence, and dealers' negative $w_D$ lies outside the positive class, although the Whittle rates, Pinsker's inequality and relabeling invariance still apply.")
    return s


HOLDOUT_OPEN_OLD = r"Two further caveats concern the data. First, daily institutional flows exhibit small lagged price impact ($\kappa = 0.0038$), contributing $0.0017$ to an overall persistence budget of $0.97$ at this daily frequency; thus Table~\ref{tab:taiwan} illustrates the \emph{relative} identification gap between uniform and targeted interventions rather than claiming that daily institutional flows destabilize Taiwanese equities. "
HOLDOUT_OPEN_NEW = r"\paragraph{Scale and the registered holdout.} At daily frequency the lagged price impact is small ($\kappa = 0.0038$) and feedback contributes $0.0017$ to a budget of $0.97$, so Table~\ref{tab:taiwan} illustrates the \emph{relative} identification gap between uniform and targeted interventions; it does not claim that daily institutional flows destabilize Taiwanese equities. "

CLOSE_OLD = r"Positive feedback in foreign flows is documented across markets (Froot et al., 2001; Griffin et al., 2004; Richards, 2005), while Wu and Wang (2020) measure turnover rather than signed trader-type feedback. Accordingly, these figures serve as an illustrative calibration of the relative identification gap between uniform and targeted cuts rather than a causal test of daily feedback destabilization; evaluating a high-feedback venue would require separate evidence on whether shares $\kappa\sum_i q_i$ are economically larger (as in the Section~\ref{sec:cost} and Supplement Section~\ref{S-app:revisiondecision} parameterizations underlying Figures~\ref{fig:near-instability} and~\ref{fig:intervention}), where the same $(\Delta\eta)^{-(4K-2)}$ barrier carries direct prudential weight."
CLOSE_NEW = r"Positive feedback in foreign flows is documented across markets (Froot et al., 2001; Griffin et al., 2004; Richards, 2005); Wu and Wang (2020) measure turnover rather than signed trader-type feedback. These figures calibrate the relative identification gap; they are not a causal test of feedback destabilization. Where feedback shares $\kappa\sum_i q_i$ are economically larger, as in Table~\ref{tab:stakes}, the same $(\Delta\eta)^{-(4K-2)}$ barrier carries direct prudential weight."


def main_text(t):
    t = rep(t, TITLE_OLD, TITLE_NEW)
    t = rep(t, MAIN_RESULT_OLD, MAIN_RESULT_NEW)
    t = rep(t, SUPPORT_OLD, SUPPORT_NEW)
    for a, b in SENTENCES_MAIN:
        t = rep(t, a, b)
    a = t.index("Four qualifications apply. First, the tagged intervals")
    b = t.index("relabeling invariance still apply).", a) + len("relabeling invariance still apply).")
    t = t[:a] + taiwan_qualifications() + t[b:]
    t = rep(t, HOLDOUT_OPEN_OLD, HOLDOUT_OPEN_NEW)
    t = rep(t, CLOSE_OLD, CLOSE_NEW)
    t = t.replace('; replication archive)', ')').replace(' (replication archive)', '')
    for bad in ('spec P1T', 'replication archive)', 'no longer record'):
        assert bad not in t, bad
    return t


# ============================================================================ supplement =========================

SUPP_REPS = [
    # internal codes
    (r"(spec P1T, holdout 2019--2023; Section~\ref{sec:p1t} documents", r"(holdout 2019--2023; Section~\ref{sec:p1t} documents"),
    (r"is registered on Binance perpetual futures (spec P7S, amendment A1).", r"is registered on Binance perpetual futures, with one amendment."),
    (r"The measurement follows \nolinkurl{P1M_measurement_protocol.md}, fixed before the run, on the P1T development period", r"The measurement follows a protocol fixed before the run, on the development period of the registered test"),
    (r"after the P1T exclusions.", r"after the registered test's exclusions."),
    (r"with P1M's price equation and date bootstrap.", r"with the price equation and date bootstrap above."),
    (r"The ranges are computed from the estimates with the P1M-A1 search, unchanged (\nolinkurl{p1_dev_ranges.py}, output \nolinkurl{results/p1_dev_ranges_results.json}); the box is P1M's,", r"The ranges are computed from the estimates with the search used for the baseline, unchanged; the box is the baseline's,"),
    (r"with \nolinkurl{ceiling_suite/p1_empirics/p1_dev_checks.py} (SHA-256 \texttt{", r"\iffalse{"),
    # registered test: descriptions instead of file names
    (r"Every file named here is in the public replication archive, with SHA-256 values in \nolinkurl{ceiling_suite/p1_empirics/P1T_SHA256SUMS}.", r"Every file of the protocol, the run and its output is in the authors' replication archive with its SHA-256 value."),
    (r"The specification \nolinkurl{P1T_taiwan_spec.md} was approved", r"The specification was approved"),
    (r"Each period is opened once, and its unlock counter is kept in \nolinkurl{P1T_unlocks.json}.", r"Each period is opened once, and an unlock counter records each opening."),
    (r"Every registered outcome of the Taiwan holdout (spec P1T, 2019--2023), from the single run's output file \nolinkurl{results/p1t_holdout_results_full_A4.json}.", r"Every registered outcome of the Taiwan holdout (2019--2023), from the single run's output."),
    # every pre-specified test: descriptive names instead of ledger codes
    (r"from the project's empirical ledger (\nolinkurl{ceiling_suite/p1_empirics/EMPIRICAL_LEDGER.md}).", r"from the authors' record of every pre-specified test."),
    (r"E1--E5, E17--E19 & CFTC Commitments of Traders, 8 and 12 markets & before data (E1--E3, E17--E19); after earlier results (E4, E5) &", r"CFTC positions (8 tests) & CFTC Commitments of Traders, 8 and 12 markets & before data (6 tests); after earlier results (2 tests) &"),
    (r"E6--E7 & real BTC noise, synthetic groups &", r"Noise injection (2 tests) & real BTC noise, synthetic groups &"),
    (r"E8--E16, E20--E23 & Binance class ratios, 30 markets &", r"Binance class ratios (13 tests) & Binance class ratios, 30 markets &"),
    (r"E24, P1T & TWSE tagged flows, holdout 2019--2023 &", r"Taiwan holdout & TWSE tagged flows, holdout 2019--2023 &"),
    (r"E25, P7S & Binance perpetuals, 5-minute &", r"Binance perpetuals & Binance perpetuals, 5-minute &"),
    (r"P1F & Binance futures metrics &", r"Binance futures metrics & Binance futures metrics &"),
    (r"H1, H2 & Hyperliquid trades with wallet addresses &", r"Hyperliquid wallets (2 tests) & Hyperliquid trades with wallet addresses &"),
    (r"P1KS & Korea short-sale ban, Naver data &", r"Korea short-sale ban & Korea short-sale ban, Naver data &"),
    (r"E26, P1M & TWSE tagged flows, 2013--2016 &", r"Taiwan calibration & TWSE tagged flows, 2013--2016 &"),
    (r"primary supportive; pre-specified reverse-causality check not supportive; reading B (Table~\ref{tab:p1t_all})", r"primary supportive; pre-specified reverse-causality check not supportive; read together, no evidence of feedback beyond reverse causality (Table~\ref{tab:p1t_all})"),
    # paths
    (r" (in \nolinkurl{research_extension/paper1_publication_revision/})", r""),
    (r"\emph{Several groups.} \nolinkurl{equilibrium/e4_fragility_K.py} scans $D$ for three populations", r"\emph{Several groups.} A scan over $D$ covers three populations"),
    (r"The script \nolinkurl{equilibrium/e4_reduced_form.py} runs three checks.", r"Three numerical checks:"),
    (r"The script \nolinkurl{equilibrium/e4_inventory.py} solves the system", r"We solve the system"),
    (r"\item \nolinkurl{equilibrium/e2_rents.py}, with $T=10$", r"\item Rents, with $T=10$"),
    (r"\item \nolinkurl{equilibrium/e3_halt.py}, with the market of \nolinkurl{e1_demo.py}, $c=0.6$", r"\item Halts, with $c=0.6$"),
    (r"Run on 28 November 2026 in Colab on the 2013--2016 development data only", r"Run on 28 November 2026 on the 2013--2016 development data only"),
    (r"The closed forms are also checked by \nolinkurl{t6/t6_check.py}: on 400 random economies", r"The closed forms are also checked numerically: on 400 random economies"),
    (r"\nolinkurl{paradox/paradox_check.py} solves the group's problem", r"Solving the group's problem numerically"),
    (r"The script \nolinkurl{instrument_incidence.py} compares the formula with numerical optimization.", r"A numerical optimization checks the formula."),
    # stale "on paper" statements (now machine-checked by the closure modules; Table S7)
    (r"The unbounded-horizon moment statement and the passage from pathwise equality to equal equilibria are on paper.", r"The unbounded-horizon moment statement and the passage from pathwise equality to equal equilibria are machine-checked as well (Table~\ref{tab:claims}); uniqueness under a continuous filtration is proved on paper."),
    (r"The lower half of (iv), part (ii) and the converse of the proposition rest on Sion's minimax theorem, duality for best uniform approximation and weak compactness in $\ell^2$, and are proved on paper.", r"For finite populations the minimax exchange in (iv), the Gaussian coverage in (ii) and the $\ell^2$ converse are machine-checked as well (Table~\ref{tab:claims}); the exchange over infinite sets of measures rests on Sion's minimax theorem and is proved on paper."),
    (r"Part (iii) is proved on paper. For part (iv),", r"Part (iii), the invariance in the Stieltjes transform, is machine-checked (\texttt{p1\_inventory\_stieltjes\_invariance}). For part (iv),"),
    (r"The version that is uniform over all small group measures, in the norm of the statement, is proved on paper.", r"A version uniform over small group measures, given bounds on $\kappa_-$ and its first two derivatives near $D=1$, is machine-checked too (\texttt{p1\_inventory\_small\_feedback\_uniform})."),
    (r"For the Gauss and Gauss--Radau rules themselves, Lean checks the case $K=3$ (positive weights, matched moments and the fifth-moment gap).", r"For the Gauss and Gauss--Radau rules themselves, Lean constructs both rules for every $K\ge2$ (positive weights, matched moments and the gap at order $2K-1$) and proves the bound for them (\texttt{p1\_gauss\_radau\_general\_K\_exists}, \texttt{p1\_thm\_kcohort\_gauss\_radau\_every\_K})."),
    (r"The matching lower order $\|h^A-h^B\|_2\gtrsim(\Delta\eta)^{2K-1}$ is proved on paper.", r"The matching lower order $\|h^A-h^B\|_2\gtrsim(\Delta\eta)^{2K-1}$ is machine-checked as well (\texttt{p1\_kcohort\_response\_l2\_lower\_bound})."),
    (r"For general $K$, the exactness of the two quadrature rules, a classical property, enters the check as the moment hypothesis.", r"For general $K$, Lean constructs the two rules and proves the bound for them (\texttt{p1\_thm\_passive\_cost\_gauss\_radau\_every\_K})."),
]

SUPP_REPS += [
    (r"\paragraph{Checks.} \nolinkurl{t6/t6_check.py} also verifies", r"\paragraph{Checks.} A numerical check also verifies"),
    (r"The deterministic steps of these results are machine-checked in nineteen Lean~4 files, \nolinkurl{PublicationRevision.lean} to \nolinkurl{PublicationRevision19.lean}, which build against the same pinned Mathlib with only Lean's three standard axioms.",
     r"The deterministic steps of these results are machine-checked in Lean~4 against the same pinned Mathlib, with only Lean's three standard axioms."),
    (r" The source is \nolinkurl{validation/high_precision_information.py} in the repository.", r""),
    (r" Source: \nolinkurl{validation/forecast_check.py}.", r""),
    (r"\nolinkurl{p1m_core.py} is checked on simulated markets (\nolinkurl{test_p1m_core.py}: parameter recovery, the Whittle rate against the exact finite-record divergence, zero rate at relabelings, the data-processing inequality between the tagged and price records) and the notebook end to end on simulated exchange files (\nolinkurl{test_p1m_notebook.py}).",
     r"The estimation code is checked on simulated markets (parameter recovery, the Whittle rate against the exact finite-record divergence, zero rate at relabelings, the data-processing inequality between the tagged and price records) and end to end on simulated exchange files."),
    (r"The price equation's $\kappa$ equals P1M's.", r"The price equation's $\kappa$ is the baseline's."),
    (r"The deterministic bound in \nolinkurl{PublicationRevision14.lean} shows", r"The machine-checked deterministic bound shows"),
]

SUPP_REPS += [
    (r"is in the replication archive (\nolinkurl{ceiling_suite/papers/paper1_jedc_short/lean_mapping_table.tex})", r"is in the replication files"),
]

SUPP_REPS += [
    (r"\label{tab:prespec}" + "\n" + r"\resizebox{\textwidth}{!}{\begin{tabular}{@{}p{0.2\textwidth}p{0.24\textwidth}p{0.17\textwidth}p{0.39\textwidth}@{}}",
     r"\label{tab:prespec}" + "\n" + r"\resizebox{\textwidth}{!}{\begin{tabular}{@{}>{\raggedright\arraybackslash}p{0.2\textwidth}>{\raggedright\arraybackslash}p{0.22\textwidth}>{\raggedright\arraybackslash}p{0.19\textwidth}>{\raggedright\arraybackslash}p{0.39\textwidth}@{}}"),
]

DECLS = {}

TOOL_ITEM = re.compile(
    r"(?:repository script |output |results in |result files? |the script |in )?"
    r"(?:\\texttt\{[^{}]*\}|\\nolinkurl\{[^{}]*\})"
    r"(?:\s*(?:in|and)\s*(?:\\texttt\{[^{}]*\}|\\nolinkurl\{[^{}]*\}))*")
SCRIPT = re.compile(r"\\nolinkurl\{([^{}]*\.(?:py|ipynb))\}")


def _clean_paren(inner):
    """Drop tool items from a parenthetical; return the cleaned content ('' if nothing else is left)."""
    parts = re.split(r'(;\s*|,\s*(?=\\texttt|\\nolinkurl|repository script|output |results in )|\s+and\s+(?=\\texttt|\\nolinkurl))', inner)
    keep = []
    for p in parts:
        if re.fullmatch(r';\s*|,\s*|\s+and\s+', p or ''):
            keep.append(p)
            continue
        q = TOOL_ITEM.sub('', p).strip()
        q = re.sub(r'^(?:and|in|;|,)\s*|\s*(?:and|in|;|,)$', '', q).strip()
        keep.append(q)
    s = ''.join(keep)
    s = re.sub(r'(\s*[;,]\s*)+', lambda m: m.group(0).strip()[0] + ' ', s)
    s = re.sub(r'^\s*[;,]\s*|\s*[;,]\s*$', '', s).strip()
    if s in ('', 'and', 'in') or re.fullmatch(r'[\s;,]*', s):
        return ''
    return s


def _tool_free(t, regions, scripts, section_of):
    out, last = [], 0
    pat = re.compile(r"\s?\(((?:[^()]|\([^()]*\))*?)\)")
    for m in pat.finditer(t):
        if not any(a <= m.start() < b for a, b in regions):
            continue
        inner = m.group(1)
        if not re.search(r"\\texttt\{|\\nolinkurl\{|repository script", inner):
            continue
        if re.search(r"\\texttt\{(?:DealerOwn)\}|commit \\texttt", inner):
            continue
        for s in SCRIPT.findall(inner):
            scripts.setdefault(section_of(m.start()), set()).add(s.split('/')[-1])
        for d in re.findall(r"\\texttt\{([^{}]*\\_[^{}]*)\}|\\nolinkurl\{([A-Za-z][\w']*_[\w']*)\}", inner):
            name = (d[0] or d[1]).replace('\\_', '_')
            if re.fullmatch(r"[A-Za-z][\w']*", name):
                DECLS.setdefault(section_of(m.start()), []).append(name) if name not in DECLS.get(section_of(m.start()), []) else None
        new = _clean_paren(inner)
        lead = m.group(0)[0] if m.group(0)[0].isspace() else ''
        out.append(t[last:m.start()])
        out.append((lead + '(' + new + ')') if new else '')
        last = m.end()
    out.append(t[last:])
    return ''.join(out)


MC_BLOCK_START = r"\paragraph{Machine check.} \nolinkurl{Paper1EquilibriumInvariance.lean} proves the following:"
MC_BLOCK_NEW = (r"\paragraph{Machine check.} Lean~4 proves part (i), both directions of part (ii) on a finite horizon, the pathwise "
                r"statement of part (iii) for arbitrary causal insider, dealer and signal rules, and part (iv) (Table~\ref{tab:claims}).")


def _scripts_by_section(t):
    a = t.index(r'\section{Machine checks in detail}')
    b = t.index(r'\section{Derived incidence of price and quantity instruments}')
    n1 = t.index(r'\label{tab:newlean}')
    n0 = t.rfind(r'\begin{longtable}', 0, n1)
    n2 = t.index(r'\end{longtable}', n1)
    heads = [(m.start(), m.group(1)) for m in re.finditer(r'\\section\{([^{}]*)\}', t)]
    out = {}
    for m in SCRIPT.finditer(t):
        i = m.start()
        if n0 <= i < n2 or a <= i < b:
            continue
        sec = ''
        for s, h in heads:
            if s <= i:
                sec = h
        out.setdefault(sec, set()).add(m.group(1).split('/')[-1])
    return out


def supplement(t):
    DECLS.clear()
    SCRIPTS0 = _scripts_by_section(t)
    i = t.index(MC_BLOCK_START)
    j = t.index(r"\end{itemize}", i) + len(r"\end{itemize}")
    assert t.count(MC_BLOCK_START) == 1
    t = t[:i] + MC_BLOCK_NEW + t[j:]
    for a, b in SUPP_REPS:
        if a.startswith(r"with \nolinkurl{ceiling_suite/p1_empirics/p1_dev_checks.py}"):
            i = t.index(a)
            j = t.index(r"\ldots) and \nolinkurl{p1m_core.py} unchanged; output \nolinkurl{results/p1_dev_checks_results.json}.", i)
            j += len(r"\ldots) and \nolinkurl{p1m_core.py} unchanged; output \nolinkurl{results/p1_dev_checks_results.json}.")
            t = t[:i] + r"with the estimation code of the baseline unchanged." + t[j:]
            continue
        t = rep(t, a, b)
    # result-file sentences
    for s in (r"The result files are \nolinkurl{equilibrium/e4_reduced_form_results.json} and \nolinkurl{equilibrium/e4_fragility_K_results.json}.",
              r"The results file is \nolinkurl{equilibrium/e4_inventory_results.json}.",
              r"The result files are \nolinkurl{e2_rents_results.json} and \nolinkurl{e3_halt_results.json}. "):
        t = rep(t, s, '')
    # "Checks." paragraphs that name Lean files: say what is checked, not where
    t = re.sub(r"The Lean~4 file \\nolinkurl\{[^{}]*\.lean\} checks", "Lean~4 checks", t)
    t = re.sub(r"\\nolinkurl\{(?:PublicationRevision\d*|Paper1\w*)\.lean\} (checks|proves)", r"Lean~4 \1", t)
    t = re.sub(r"\\nolinkurl\{[\w/]*\.py\} (checks|computes|verifies)", r"A numerical check \1", t)
    t = re.sub(r"\\nolinkurl\{t6/general_check\.py\} checks", "A numerical check verifies", t)
    # prose regions: everything except the verification sections and Table S2
    a = t.index(r'\section{Machine checks in detail}')
    b = t.index(r'\section{Derived incidence of price and quantity instruments}')
    n1 = t.index(r'\label{tab:newlean}')
    n0 = t.rfind(r'\begin{longtable}', 0, n1)
    n2 = t.index(r'\end{longtable}', n1)
    p1 = t.index(r'\section{The registered Taiwan test')
    regions = [(0, n0), (n2, a), (b, len(t))]
    heads = [(m.start(), m.group(1)) for m in re.finditer(r'\\section\{([^{}]*)\}', t)]

    def section_of(i):
        name = ''
        for s, h in heads:
            if s <= i:
                name = h
        return name
    scripts = {}
    t = _tool_free(t, regions, scripts, section_of)
    for k, v in SCRIPTS0.items():
        scripts.setdefault(k, set()).update(v)
    # reproducibility table in the verification section
    rows = '\n'.join(r"\raggedright " + sec.replace('&', r'\&') + r" & \raggedright " + ', '.join(r"\nolinkurl{" + s + "}" for s in sorted(v)) + r"\tabularnewline"
                     for sec, v in sorted(scripts.items(), key=lambda kv: t.find(r'\section{' + kv[0] + '}')))
    table = (r"\paragraph{Numerical checks.} The numerical checks reported in this supplement are produced by the scripts below, which are in the authors' replication archive with their output files."
             + "\n\n{\\footnotesize\n\\begin{longtable}{>{\\raggedright\\arraybackslash}p{0.42\\textwidth}>{\\raggedright\\arraybackslash}p{0.5\\textwidth}}\n"
             + r"\caption{Scripts behind the numerical checks, by section.}\label{tab:scripts}\\" + "\n\\toprule\nSection & Scripts\\\\\n\\midrule\n\\endfirsthead\n\\toprule\nSection & Scripts\\\\\n\\midrule\n\\endhead\n"
             + rows + "\n\\bottomrule\n\\end{longtable}\n}\n")
    def _tt(n):
        return r"\texttt{" + n.replace('_', r'\_\allowbreak{}') + "}"
    drows = '\n'.join(r"\raggedright " + sec.replace('&', r'\&') + r" & \raggedright " + ', '.join(_tt(n) for n in v) + r"\tabularnewline"
                      for sec, v in sorted(DECLS.items(), key=lambda kv: t.find(r'\section{' + kv[0] + '}')))
    table += (r"\paragraph{Lean declarations.} Where the text says that a step is machine-checked, the declarations are those listed below for its section; Table~\ref{tab:claims} gives the status of every main-text result."
              + "\n\n{\\footnotesize\n\\begin{longtable}{>{\\raggedright\\arraybackslash}p{0.3\\textwidth}>{\\raggedright\\arraybackslash}p{0.62\\textwidth}}\n"
              + r"\caption{Lean declarations behind the machine-checked steps, by section.}\label{tab:decls}\\" + "\n\\toprule\nSection & Declarations\\\\\n\\midrule\n\\endfirsthead\n\\toprule\nSection & Declarations\\\\\n\\midrule\n\\endhead\n"
              + drows + "\n\\bottomrule\n\\end{longtable}\n}\n")
    anchor = r'\section{Machine checks in detail}\label{app:mc}' + '\n'
    t = rep(t, anchor, anchor + '\n' + table + '\n')
    # leftovers that must be gone from the prose regions
    a = t.index(r'\section{Machine checks in detail}')
    b = t.index(r'\section{Derived incidence of price and quantity instruments}')
    n1 = t.index(r'\label{tab:newlean}')
    n0 = t.rfind(r'\begin{longtable}', 0, n1)
    n2 = t.index(r'\end{longtable}', n1)
    prose = t[:n0] + t[n2:a] + t[b:]
    left = re.findall(r"\\nolinkurl\{[^{}]*\.(?:py|json|lean|md|ipynb)\}|P1T\b|P1M|P7S|repository script|research_extension|ceiling_suite", prose)
    assert not left, ('tool references left in prose', left[:20])
    return t
