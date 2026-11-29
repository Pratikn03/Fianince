"""Language pass of 29 November 2026 (runs after restructure_1128).

Main text: plain-language abstract; long sentences split; caveats stated once;
active voice where it reads better; the Taiwan forecast statistic is always
written D-hat_OOS outside the registered quotes, with a note on the letter;
the KL rate in Table 3 is written I, not D; overclaims toned down; the
randomized-interruption clause and its supplement references removed; the
bibliography pruned to what the text cites.

Supplement: the two discussion-only policy subsections removed; the CAT news
trimmed; plain part titles for the fragility theorem; revision notes removed;
the opening mapping sentence replaced by a table; missing reference entries
added from the main bibliography.

The registered Taiwan quotes are untouched (P1T readout rule 5.2).
"""
import re

import final_cut_1127 as F

rep = F.rep

# --------------------------------------------------------------------------------------------
# Main text
# --------------------------------------------------------------------------------------------

ABSTRACT_NEW = (
    r"Prices reveal how much feedback trading a market carries but not who carries it, so market-wide limits can be "
    r"calibrated from prices while targeted ones need trader records. We study markets in which trading algorithms with "
    r"different memories trade on a common public pricing signal. In a linear market and in a stationary equilibrium with "
    r"inventory-averse dealers, every public outcome depends on the trader population only through one aggregate object, "
    r"its feedback kernel. With price impact and persistence known, one record of pricing errors tells a supervisor whether "
    r"a uniform cut in feedback trading keeps the market below a stability ceiling, however similar the traders are. "
    r"Telling whether halting one class of traders does the same can take a record that grows without bound as the "
    r"classes' memories approach each other: of order $(\Delta\eta)^{-(4K-2)}$ observations for $K$ classes whose memory "
    r"rates lie within $\Delta\eta$. Verified records of each class's trades, or a pilot of the restriction, remove this "
    r"penalty. When dealers' impact responds to the cut, the cut still lowers feedback on the principal equilibrium, and its "
    r"size is still learned from prices, though more slowly. Tags have limits: traders can route orders through other "
    r"labels, and against a fixed untagged test they gain by making their memories alike. Class-tagged flows from the "
    r"Taiwan Stock Exchange illustrate the magnitudes.")

MAIN_REPS = [
    (r"the second lag tap differs by order $\Delta^2$ with $\Delta = 0.01$,",
     r"the second lag tap differs by order $\Delta^2$, where $\Delta = 0.01$ is the half-spacing of the memories (written $\Delta\eta$ below),"),
    # ---------------- introduction
    (r"Equilibrium prices follow the same closed-loop recursion with unchanged memory rates (Theorems~\ref{n:thm_inventory} and~\ref{n:thm_eqreduced}), so the identification barriers below are equilibrium properties, not artifacts of mechanical price impact; Theorem~\ref{n:eqcut} takes the uniform cut into the same equilibrium.",
     r"Equilibrium prices follow the same closed-loop recursion with unchanged memory rates (Theorems~\ref{n:thm_inventory} and~\ref{n:thm_eqreduced}), so the identification barriers below are equilibrium properties, not artifacts of mechanical price impact. Theorem~\ref{n:eqcut} takes the uniform cut into the same equilibrium."),
    (r"With reset probes the same separation holds, and verified class tags remove the spacing penalty for class weights (Supplement Theorem~\ref{S-thm:discvalue}); without tags the uniform cut is minimax over labelings (Supplement Theorem~\ref{S-n:minimax}).",
     r"The same separation holds with reset probes, and verified class tags remove the spacing penalty for class weights (Supplement Theorem~\ref{S-thm:discvalue}). Without tags, the uniform cut is minimax over labelings (Supplement Theorem~\ref{S-n:minimax})."),
    (r"This is the group's best response to a fixed test, not an equilibrium with an optimizing supervisor; a two-sided test, whose power rises with the divergence rather than its square root, slows the crowding.",
     r"A two-sided test, whose power rises with the divergence rather than its square root, slows the crowding."),
    (r"Its closest relatives are single-path estimation of the distribution of autoregressive coefficients from autocovariances (Leipus et al., 2006; Celov et al., 2010) and non-asymptotic identification of linear systems from one trajectory (Simchowitz et al., 2018; Oymak and Ozay, 2019; Sarkar et al., 2021); what the feedback market adds is that the autoregressive coefficients are the kernel taps and that positivity bounds the spectrum uniformly in the population, so the tap error does not depend on the spacing.",
     r"Its closest relatives estimate the distribution of autoregressive coefficients from one path (Leipus et al., 2006; Celov et al., 2010) or identify linear systems from one trajectory (Simchowitz et al., 2018; Oymak and Ozay, 2019; Sarkar et al., 2021). The feedback market adds two facts: the autoregressive coefficients are the kernel taps, and positivity bounds the spectrum uniformly in the population, so the tap error does not depend on the spacing."),
    (r"What we add is the informational price of that structure in a feedback market and its equilibrium form: kernel sufficiency survives inventory-equilibrium pricing, in which dealer anticipation over-weights slow memories; in that equilibrium the reduced form a market-wide cut needs is more than the aggregate budget, yet it is still learned without the spacing penalty (Theorem~\ref{n:eqcut}); uniform rules are minimax over labelings; and tags have strategic limits, both from relabeling and from crowding.",
     r"What we add is the informational price of that structure in a feedback market, and its equilibrium form. Kernel sufficiency survives inventory-equilibrium pricing, in which dealer anticipation over-weights slow memories. In that equilibrium a market-wide cut needs more than the aggregate budget, yet what it needs is still learned without the spacing penalty (Theorem~\ref{n:eqcut}). Uniform rules are minimax over labelings, and tags have strategic limits, from relabeling and from crowding."),
    (r"The exercise is an illustration, not a test: the persistence it displays is largely produced by the detrending filter, the tags identify class contributions only under the restriction that feedback memory equals flow persistence, and a registered out-of-sample test of the feedback premise does not separate feedback from prices revealing past flow.",
     r"The exercise is an illustration, not a test. The persistence it displays is largely produced by the detrending filter, and the tags identify class contributions only if feedback memory equals flow persistence. A registered out-of-sample test of the feedback premise does not separate feedback from prices revealing past flow."),
    # ---------------- related literature
    (r"(Boswijk et al., 2007; Franke and Westerhoff, 2012; Lux and Zwinkels, 2018): whereas Brock and Hommes model fitness-driven predictor switching and Heinrich and Kahn study i.i.d.\ mixture sampling, we hold rules and masses fixed so composition enters through the moments of a single measure observed via a closed-loop feedback recursion. Our results establish precisely which features of a trader population are recoverable from prices and at what statistical cost.",
     r"(Boswijk et al., 2007; Franke and Westerhoff, 2012; Lux and Zwinkels, 2018). Brock and Hommes model fitness-driven switching between predictors, and Heinrich and Kahn study i.i.d.\ mixture samples. We instead hold rules and masses fixed, so composition enters through the moments of a single measure seen through a closed-loop feedback recursion. Our results say which features of a trader population prices reveal, and at what statistical cost."),
    (r"(De Long et al., 1990; Cutler et al., 1990; Sentana and Wadhwani, 1992), and simulation-based estimation",
     r"(De Long et al., 1990; Cutler et al., 1990; Sentana and Wadhwani, 1992). Simulation-based estimation"),
    (r"In regulatory policy, Budish et al.\ (2015) analyze continuous-book cancellation and batch auctions, while Colliard and Hoffmann (2017) document volume, liquidity, and composition responses to a transaction tax (complementing our fixed-memory scheduled-holding benchmark in Supplement Proposition~\ref{S-thm:instruments}), Kirilenko et al.\ (2017) use",
     r"In regulatory policy, Budish et al.\ (2015) analyze continuous-book cancellation and batch auctions. Colliard and Hoffmann (2017) document volume, liquidity, and composition responses to a transaction tax, which complements our benchmark for scheduled holdings (Supplement Proposition~\ref{S-thm:instruments}). Kirilenko et al.\ (2017) use"),
    (r"Our disclosure game---building on costly state falsification (Lacker and Weinberg, 1989; Crocker and Morgan, 1998)---provides a formal rationale for that architecture:",
     r"Our disclosure game builds on costly state falsification (Lacker and Weinberg, 1989; Crocker and Morgan, 1998) and gives one reason for that architecture:"),
    # ---------------- Section 2
    (r"In theoretical Sections~\ref{sec:model}--\ref{sec:supervision}, let $p_t$ and $F_t$ denote dollar prices and fundamental value per share, and $x_t = p_t - F_t$ the dollar pricing error per share (making CARA-normal linear demand exact across long and short positions; empirical log-price proxies $\log P_t$ are reserved for Section~\ref{sec:taiwan}).",
     r"In the theory of Sections~\ref{sec:model}--\ref{sec:supervision}, $p_t$ and $F_t$ are the dollar price and fundamental value per share, and $x_t = p_t - F_t$ is the dollar pricing error per share. Dollar units make CARA-normal linear demand exact for long and short positions; Section~\ref{sec:taiwan} uses log prices $\log P_t$."),
    (r"With contrarian groups ($q_i < 0$), $S < 1$ rules out a unit root at $\omega = 0$, $\sup_\omega |L(e^{i\omega})| < 1$ for $L(e^{i\omega}) = e^{-i\omega}(a + \kappa \sum_{m \ge 0} k_m e^{-i\omega m})$ gives a sufficient small-gain test, and necessary and sufficient Schur stability holds by the Nyquist criterion for $L(e^{i\omega})$ around $+1$ (all roots of $1 - z(a + \kappa \sum_{m\ge 0} k_m z^m) = 0$ outside $|z| \le 1$, Supplement Section~\ref{S-sec:mixed_sign}).",
     r"With contrarian groups ($q_i < 0$), $S < 1$ only rules out a unit root at $\omega = 0$. Then $\sup_\omega |L(e^{i\omega})| < 1$, for $L(e^{i\omega}) = e^{-i\omega}(a + \kappa \sum_{m \ge 0} k_m e^{-i\omega m})$, is a sufficient small-gain test, and the Nyquist criterion for $L(e^{i\omega})$ around $+1$ gives the exact condition: all roots of $1 - z(a + \kappa \sum_{m\ge 0} k_m z^m) = 0$ lie outside $|z| \le 1$ (Supplement Section~\ref{S-sec:mixed_sign})."),
    (r"$\Delta, \Delta\eta$ & Spread (half-width) of trader type parameters or memory rates around center $r_c$ \\",
     r"$\Delta\eta$, $\Delta$ & Half-width of the interval of memory rates around center $r_c$; examples and figures write $\Delta$, as does Section~\ref{sec:cost} for a type parameter \\"),
    (r"Reset probing is strictly an information-theoretic benchmark---not a proposed regulatory policy, as unscheduled exploratory order injection on live venues is constrained by anti-manipulation and anti-spoofing statutes (15 U.S.C.\ \S\,78i; MAR Art.\ 12)---demonstrating that even an idealized probing observer cannot escape the $\Delta^{-(4K-2)}$ barrier.",
     r"Reset probing is an information-theoretic benchmark: it shows that even an idealized observer who can probe the market cannot escape the $(\Delta\eta)^{-(4K-2)}$ barrier. It is not a proposed policy, since anti-manipulation and anti-spoofing law restricts exploratory orders on live venues (15 U.S.C.\ \S\,78i; MAR Art.\ 12)."),
    (r"Finally, mechanical impact in~\eqref{eq:baseline} describes limit-order-book mechanics or inventory-averse dealers (Section~\ref{sec:equilibrium}); by contrast, a risk-neutral market maker who knows the aggregate flow rule would net out predictable feedback flow, so prices would reveal \emph{less}, not more, about the population (no result here uses this; Niroula et al., 2026c, Proposition~C2.1(iv), states it formally).",
     r"Finally, the mechanical impact in~\eqref{eq:baseline} describes limit-order-book mechanics or inventory-averse dealers (Section~\ref{sec:equilibrium}). A risk-neutral market maker who knew the aggregate flow rule would instead net out predictable feedback flow, so prices would reveal \emph{less} about the population, not more (Niroula et al., 2026c, Proposition~C2.1(iv))."),
    # ---------------- Section 3
    (r"To establish sufficiency in full generality, embed the feedback population in a strategic market.",
     r"We first embed the feedback population in a strategic market."),
    (r"Its economic force lies in the object it isolates: a single population-level sequence $k$ settles every equilibrium concept simultaneously.",
     r"What matters is the object it isolates: one population-level sequence, $k$, settles every equilibrium concept at once."),
    # ---------------- Section 4
    (r"We now derive both in equilibrium from competitive, risk-averse dealers who take the overnight carry share $\bar{a} \in [0, 1)$ as given (passive capital absorbs $(1-\bar{a})H_{t-1}$ at the start of date $t$ while generation-$t$ dealers hold $H_t$ into $t+1$, with spreads or convex trading fees ruling out round-trip manipulation, Huberman and Stanzl, 2004; Supplement Section~\ref{S-sec:mixed_sign}), proving that kernel sufficiency and the $(\Delta\eta)^{-(4K-2)}$ identification barrier hold in equilibrium.",
     r"We now derive both in equilibrium from competitive, risk-averse dealers who take the overnight carry share $\bar{a} \in [0, 1)$ as given,\footnote{Passive capital absorbs $(1-\bar{a})H_{t-1}$ at the start of date $t$, generation-$t$ dealers hold $H_t$ into $t+1$, and spreads or convex trading fees rule out round-trip manipulation (Huberman and Stanzl, 2004; Supplement Section~\ref{S-sec:mixed_sign}).} and we show that kernel sufficiency and the $(\Delta\eta)^{-(4K-2)}$ identification barrier hold in equilibrium."),
    # ---------------- Section 5
    (r"\item[(i)] \emph{Passive price observation.} When prices are observed passively as the stationary output of~\eqref{eq:baseline} driven by i.i.d.\ Gaussian news $\varepsilon_t \sim N(0, \sigma^2)$, there exist two $K$-group economies with rates in $r_c + \Delta\eta[-1,1]$ and positive weights whose merged measures match all moments of order $0, \dots, 2K-2$, and whose Kullback--Leibler divergence per observation is of exact order $(\Delta\eta)^{4K-2}$.",
     r"\item[(i)] \emph{Passive price observation.} Let prices be observed passively as the stationary output of~\eqref{eq:baseline} driven by i.i.d.\ Gaussian news $\varepsilon_t \sim N(0, \sigma^2)$. There exist two $K$-group economies, with rates in $r_c + \Delta\eta[-1,1]$ and positive weights, whose merged measures match all moments of order $0, \dots, 2K-2$ and whose Kullback--Leibler divergence per observation is of exact order $(\Delta\eta)^{4K-2}$."),
    (r"Prony's method applied to the first $2K$ kernel values reconstructed from impulse responses through $h_{2K}$ attains fixed positive accuracy at fixed confidence with $O(\sigma^2(\Delta\eta)^{-(4K-2)})$ reset experiments, matching the lower bound on parameter families containing the hard pair.",
     r"apply Prony's method to the first $2K$ kernel values, reconstructed from impulse responses through $h_{2K}$. It attains fixed positive accuracy at fixed confidence with $O(\sigma^2(\Delta\eta)^{-(4K-2)})$ reset experiments, which matches the lower bound on parameter families containing the hard pair."),
    (r"Supplement Section~\ref{S-app:proofs} gives the argument. Supplement Theorems~\ref{S-prop:passive}, \ref{S-thm:kcohort} and~\ref{S-prop:esprit} give further details.",
     r"The proof is in Supplement Section~\ref{S-app:proofs}, with details in Supplement Theorems~\ref{S-prop:passive}, \ref{S-thm:kcohort} and~\ref{S-prop:esprit}."),
    (r"A global quadratic bound on the location KL of a news law can give the same lower-bound order in a sequential Gaussian-style comparison with common observed initialization and a uniform moment bound. The constant then uses that global bound.",
     r"For non-Gaussian news, a global quadratic bound on the news law's location divergence gives the same lower-bound order, provided the initial state is common and observed and a uniform moment bound holds; the constant then involves that quadratic bound."),
    (r"The first step is the classical long autoregression (Berk, 1974); what the feedback market adds is that the autoregressive coefficients are the kernel taps, that positivity bounds the spectral density away from zero and infinity uniformly in the population, and that the tap error therefore does not depend on the spacing. In a simulation of a two-group economy from one stationary record ($a = 0.1$, $\kappa = 1$, $r_c = 0.45$, total weight $0.2$, memory offsets $\pm 0.5\,\Delta\eta$, $30$ lags, $40$ replications), tap errors are flat in the spacing (fitted slope $-0.04$) and fall like $T^{-0.42}$, and weight errors have fitted slopes",
     r"The first step is the classical long autoregression (Berk, 1974). Because positivity bounds the spectral density away from zero and infinity uniformly in the population, the tap error does not depend on the spacing. We simulate a two-group economy from one stationary record ($a = 0.1$, $\kappa = 1$, $r_c = 0.45$, total weight $0.2$, memory offsets $\pm 0.5\,\Delta\eta$, $30$ lags, $40$ replications). Tap errors are flat in the spacing (fitted slope $-0.04$) and fall like $T^{-0.42}$; weight errors have fitted slopes"),
    (r"Table~\ref{tab:years} translates these lower bounds into illustrative calendar years of daily price data.",
     r"Table~\ref{tab:years} converts these lower bounds into calendar years of daily price data."),
    (r"Computed from the closed-form spectra; the code is in the replication archive.}",
     r"Computed from the closed-form spectra.}"),
    (r"\caption{Illustrative calendar years of daily price data required at $5\%$ per error,",
     r"\caption{Calendar years of daily price data required at $5\%$ per error,"),
    (r"Rate-based proxy $\ln(5)/D$ (the Bretagnolle--Huber bound for $5\%$ per error), where $D$ is the stationary Gaussian KL rate",
     r"Rate-based proxy $\ln(5)/I$ (the Bretagnolle--Huber bound for $5\%$ per error), where $I$ is the stationary Gaussian KL rate"),
    # ---------------- Section 6 (supervision)
    (r"A uniform cut scales every group's feedback weight by the same factor $\theta$; it idealizes market-wide measures whose incidence does not depend on who trades, and Supplement Proposition~\ref{S-thm:instruments} shows which real charges keep that property (smooth incidence across memories) and which lose it. A class halt is different: a supervisor who halts a class must be able to identify its accounts when it acts, and a supervisor who can do that can also record their flows. The price-only benchmark answers what such records are worth before the halt; Supplement Theorem~\ref{S-thm:discvalue} and Supplement Proposition~\ref{S-n:relabel} value them. Because fair-access statutes (U.S.\ Exchange Act \S\,6(b)(5); MiFID~II Art.\ 53(1)/18(3)) and prime-broker omnibus accounts bar arbitrary participant-specific halts, selective class halts serve here as an analytical benchmark; in continuous venues, predictable ceilings also invite circuit-breaker magnet runs (Subrahmanyam, 1994), favoring stress-thresholded randomized volatility interruptions with jittered clocks (Supplement Sections~\ref{S-sec:jittered_auctions}--\ref{S-sec:margin_scaling}).",
     r"A uniform cut scales every group's feedback weight by the same factor $\theta$. It idealizes market-wide measures whose incidence does not depend on who trades; Supplement Proposition~\ref{S-thm:instruments} shows which real charges keep that property (smooth incidence across memories) and which lose it. A class halt is different. A supervisor who halts a class must be able to identify its accounts when it acts, and a supervisor who can do that can also record their flows. The price-only benchmark asks what such records are worth before the halt; Supplement Theorem~\ref{S-thm:discvalue} and Supplement Proposition~\ref{S-n:relabel} value them. Fair-access statutes (U.S.\ Exchange Act \S\,6(b)(5); MiFID~II Art.\ 53(1)/18(3)) and prime-broker omnibus accounts bar arbitrary participant-specific halts, so selective class halts serve here as an analytical benchmark. In continuous venues, predictable ceilings also invite circuit-breaker magnet runs (Subrahmanyam, 1994)."),
    (r"the restriction meets $\bar s$ in one economy and breaches it in the other; deciding which, with both error probabilities at most $1/4$, requires $T \ge c\,(\Delta\eta)^{-(4K-2)}$, and on the compact classes of Theorem~\ref{n:cost}(iii) a record of that length up to a logarithm suffices.",
     r"the restriction meets $\bar s$ in one economy and breaches it in the other. Deciding which, with both error probabilities at most $1/4$, requires $T \ge c\,(\Delta\eta)^{-(4K-2)}$; on the compact classes of Theorem~\ref{n:cost}(iii), a record of that length up to a logarithm suffices."),
    (r"then over the families of Supplement Theorem~\ref{S-thm:discvalue} recovering class weights to a fixed accuracy below half the weight gap of the hard pair requires a number of experiments that does not grow as $\Delta\eta \to 0$; recovering memory rates to accuracy $c_0 \Delta\eta$ still requires order $(\Delta\eta)^{-2}$.",
     r"then over the families of Supplement Theorem~\ref{S-thm:discvalue} the number of experiments needed to recover class weights to a fixed accuracy below half the weight gap of the hard pair does not grow as $\Delta\eta \to 0$. Recovering memory rates to accuracy $c_0 \Delta\eta$ still requires order $(\Delta\eta)^{-2}$."),
    (r"For the post-policy calculation in Proposition~\ref{n:target}, hold dealers,",
     r"For the post-policy calculation in Proposition~\ref{n:target}, we hold dealers,"),
    (r"halting the largest group satisfies the ceiling in one economy and breaches it in the other; deciding between them from $N$ reset records with both errors at most $1/4$ requires $N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$ under the reset contract of Theorem~\ref{n:cost}, and from one passive record requires $T \ge c (\Delta\eta)^{-(4K-2)}$.",
     r"halting the largest group satisfies the ceiling in one economy and breaches it in the other. Deciding between them from $N$ reset records with both errors at most $1/4$ requires $N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$ under the reset contract of Theorem~\ref{n:cost}; from one passive record it requires $T \ge c (\Delta\eta)^{-(4K-2)}$."),
    (r"whose merged measures match moments $0, \dots, 2K-2$, such that the restriction removes at least $\kappa W/K^2$ of the budget in one economy and nothing in the other, where $W$ is the total merged weight. Over a nonempty interval of ceilings $\bar{s}$, the restriction satisfies the ceiling in one economy and breaches it in the other; deciding between them from $N$ reset records with both errors at most $1/4$ requires $N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$, and from one passive record requires $T \ge c (\Delta\eta)^{-(4K-2)}$.",
     r"whose merged measures match moments $0, \dots, 2K-2$. In one economy the restriction removes at least $\kappa W/K^2$ of the budget, where $W$ is the total merged weight; in the other it removes nothing. Over a nonempty interval of ceilings $\bar{s}$, the restriction satisfies the ceiling in one economy and breaches it in the other. Deciding between them from $N$ reset records with both errors at most $1/4$ requires $N \ge c \sigma^2 (\Delta\eta)^{-(4K-2)}$; from one passive record it requires $T \ge c (\Delta\eta)^{-(4K-2)}$."),
    (r"a $50\%$ cut takes the effective budget from $0.650$ to $0.487$ on the principal equilibrium ($D = 0.862$, $\partial_D F = 0.29$), where the fixed-impact formula predicts $0.557$; on the lower root ($D = 0.80$, $\partial_D F = -0.41$) it raises the budget from $0.755$ to $0.913$.",
     r"a $50\%$ cut takes the effective budget from $0.650$ to $0.487$ on the principal equilibrium ($D = 0.862$, $\partial_D F = 0.29$); the fixed-impact formula predicts $0.557$. On the lower root ($D = 0.80$, $\partial_D F = -0.41$) the same cut raises the budget from $0.755$ to $0.913$."),
    (r"share every pre-cut equilibrium object ($D = 0.953$, $S^* = 0.687$) and end at $0.638$ and $0.629$ after a $50\%$ cut,",
     r"share every pre-cut equilibrium object ($D = 0.953$, $S^* = 0.687$). After a $50\%$ cut they end at $0.638$ and $0.629$,"),
    (r"at $\Delta\eta = 0.1$, $0.05$ and $0.025$, against $\gamma/2 \approx 0.32$ at $\Delta\eta = 0.1$ (with $\mu$ the margin of the pre-cut root above the largest memory), and does not grow as the spacing shrinks.",
     r"at $\Delta\eta = 0.1$, $0.05$ and $0.025$, compared with $\gamma/2 \approx 0.32$ from part~(iv) at $\Delta\eta = 0.1$ (with $\mu$ the margin of the pre-cut root above the largest memory). The error does not grow as the spacing shrinks."),
    (r"A targeted restriction that cannot be evaluated in advance from prices can be evaluated after a pilot, from prices alone, so phased or temporary restrictions are informative in a way that forecasts are not; randomized market-structure pilots",
     r"A targeted restriction that cannot be evaluated in advance from prices can be evaluated after a pilot, from prices alone. Phased or temporary restrictions are therefore informative in a way that forecasts are not. Randomized market-structure pilots"),
    (r"In a simulation of two groups at $0.5 \mp \Delta\eta$ (weights $0.09$ and $0.11$, $4{,}000$ reset records per regime, tap noise $0.01$, $400$ replications), the pilot's weight error is flat in the spacing (fitted slope $0.02$ over $\Delta\eta \in [0.01, 0.2]$), while Prony on pre-restriction taps alone has error growing with slope $-2.8$",
     r"We simulate two groups at $0.5 \mp \Delta\eta$ (weights $0.09$ and $0.11$, $4{,}000$ reset records per regime, tap noise $0.01$, $400$ replications). The pilot's weight error is flat in the spacing (fitted slope $0.02$ over $\Delta\eta \in [0.01, 0.2]$), while Prony on pre-restriction taps alone has an error that grows with slope $-2.8$"),
    (r"Figure~\ref{fig:intervention} illustrates this contrast in a two-class economy and an illustrative measurement experiment:",
     r"Figure~\ref{fig:intervention} shows this contrast in a two-class economy and a stylized measurement experiment:"),
    (r"Panel~B fixes $\Delta = 0.05$ and compares exact likelihood-ratio error probabilities across $N$ independent repetitions (30 impulse-response coordinates vs.\ one verified class report, both with Gaussian measurement standard deviation $0.01$): achieving $5\%$ error requires roughly $2.03 \times 10^6$ public-response repetitions versus $2$ class reports (in Panel~A, the two uniform-scaling curves coincide to $O(\Delta^3)$; Panel~B is an illustrative reset benchmark rather than a live market policy).}",
     r"Panel~B fixes $\Delta = 0.05$ and compares exact likelihood-ratio error probabilities across $N$ independent repetitions of two experiments, $30$ impulse-response coordinates or one verified class report, both with Gaussian measurement standard deviation $0.01$. Reaching $5\%$ error takes roughly $2.03 \times 10^6$ public-response repetitions but only $2$ class reports. In Panel~A the two uniform-scaling curves coincide to $O(\Delta^3)$. Panel~B is a reset benchmark, not a live market policy.}"),
    (r"a high-stakes group crowds as the record grows, so the supervisor's information falls like $N^{-1}$ and detection falls toward the false-alarm rate (Supplement Theorem~\ref{S-n:paradox}); this is the group's best response to a fixed test, not an equilibrium with an optimizing supervisor.",
     r"a high-stakes group crowds as the record grows. The supervisor's information then falls like $N^{-1}$, and detection falls toward the false-alarm rate (Supplement Theorem~\ref{S-n:paradox}). This is the group's best response to a fixed test, not an equilibrium with an optimizing supervisor."),
    # ---------------- Taiwan
    (r"To illustrate the magnitude of the identification barrier in an actual exchange dataset, we examine the decision problem in Theorems~\ref{n:cost} and~\ref{S-n:dual} using daily class-tagged net buying from the Taiwan Stock Exchange (TWSE) across three reported institutional classes---foreign investors, investment trusts, and dealers---over 2013--2016 ($300$ stocks, $270{,}060$ stock-days).",
     r"To gauge the barrier in an actual exchange dataset, we take the decision problem of Theorems~\ref{n:cost} and~\ref{S-n:dual} to daily class-tagged net buying on the Taiwan Stock Exchange (TWSE). The data cover three reported institutional classes (foreign investors, investment trusts and dealers) over 2013--2016, for $300$ stocks and $270{,}060$ stock-days."),
    (r"In addition, aggregate dealers ($w_D = -0.022$) combine warrant hedging with proprietary dealer accounts (\texttt{DealerOwn}, $\hat w = +0.00295$), while unconstrained distributed lags show",
     r"In addition, aggregate dealers ($w_D = -0.022$) combine warrant hedging with proprietary dealer accounts (\texttt{DealerOwn}, $\hat w = +0.00295$). Unconstrained distributed lags show"),
    (r"Rows marked ``registered'' are the registered holdout (pooled $0.0426$, annual subsamples, pre-specified reverse-causality check $-0.0065$); rows marked ``post hoc'' were run after the holdout was opened and are not registered (limit and post-halt days masked, $0.0410$; split at the 23~March~2020 switch to continuous matching, which coincided with the COVID-19 sell-off, $0.0319$ and $0.0421$).",
     r"Rows marked ``registered'' are the registered holdout: pooled $0.0426$, annual subsamples, and the pre-specified reverse-causality check $-0.0065$. Rows marked ``post hoc'' were run after the holdout was opened and are not registered: limit and post-halt days masked ($0.0410$), and a split at the 23~March~2020 switch to continuous matching, which coincided with the COVID-19 sell-off ($0.0319$ and $0.0421$)."),
    (r"Granting a price-only supervisor full knowledge of the impact function $\kappa$ and the law of non-feedback order flow (so only class composition is unknown) yields three quantitative contrasts (Supplement Section~\ref{S-app:barrier}, which specifies the search).",
     r"We grant a price-only supervisor full knowledge of the impact function $\kappa$ and of the law of non-feedback order flow, so only class composition is unknown. This yields three quantitative contrasts (Supplement Section~\ref{S-app:barrier} specifies the search)."),
    (r"needs $1.125$~nats by the same inequality: $2.7 \times 10^9$ years of prices for one stock ($9.1 \times 10^6$ years for 300 independent stocks) at the panel's $245.5$ trading days a year, against",
     r"needs $1.125$~nats by the same inequality. At the panel's $245.5$ trading days a year, that is $2.7 \times 10^9$ years of prices for one stock ($9.1 \times 10^6$ years for 300 independent stocks), against"),
    (r"(the Bretagnolle--Huber bound $\ln 5/D$ at $252$ days)", r"(the Bretagnolle--Huber bound $\ln 5/I$ at $252$ days)"),
    (r"imply contributions of foreign feedback from $0$ to $0.0018$, against a uniform cut between $0.0016$ and $0.0018$ on the same class, so prices",
     r"imply foreign contributions from $0$ to $0.0018$. A uniform cut on the same class removes between $0.0016$ and $0.0018$, so prices"),
    (r"which fills the cap on each class's contribution; allowing weights of either sign",
     r"which fills the cap on each class's contribution. Allowing weights of either sign"),
    (r" Third, the information gap survives the specifications",
     "\n\n" + r"\paragraph{Specification sensitivity.} The information gap survives the specifications"),
    (r" Fourth, the calendar-year conversions assume", r" Finally, the calendar-year conversions assume"),
    (r"$\hat D_{\mathrm{OOS}}$ is the mean across stocks of the proportional MSE reduction.",
     r"$\hat D_{\mathrm{OOS}}$ is the mean across stocks of the proportional MSE reduction. (The letter follows the registration and is unrelated to the dealer root $D$ of Section~\ref{sec:equilibrium}; the quoted text writes $D$ for $\hat D_{\mathrm{OOS}}$.)"),
    (r"no centred bootstrap resample out of $9{,}999$ reached $D$,", r"no centred bootstrap resample out of $9{,}999$ reached the observed $\hat D_{\mathrm{OOS}}$,"),
    (r"($D = -0.0493$, $[-0.0950, -0.0114]$) and does not improve those of dealers' own flow ($D = -0.0025$), so the trust response in Table~\ref{tab:taiwan} has no out-of-sample support; and the per-stock",
     r"($\hat D_{\mathrm{OOS}} = -0.0493$, $[-0.0950, -0.0114]$) and does not improve those of dealers' own flow ($\hat D_{\mathrm{OOS}} = -0.0025$), so the trust response in Table~\ref{tab:taiwan} has no out-of-sample support. The per-stock"),
    (r"applies the registered statistic and check: against foreign feedback of the estimated size their expected values",
     r"applies the registered statistic and check. Against foreign feedback of the estimated size, their expected values"),
    (r" These figures calibrate the relative identification gap; they are not a causal test of feedback destabilization.", ""),
    (r"at $\Delta\eta = 0.1$, $0.05$ and $0.025$, compared with $\gamma/2 \approx 0.32$ from part~(iv) at $\Delta\eta = 0.1$ (with $\mu$ the margin of the pre-cut root above the largest memory). The error does not grow as the spacing shrinks.",
     r"at $\Delta\eta = 0.1$, $0.05$ and $0.025$. Part~(iv) predicts $\gamma/2 \approx 0.32$ at $\Delta\eta = 0.1$, with $\mu$ the margin of the pre-cut root above the largest memory, and the error does not grow as the spacing shrinks."),
    (r"beyond the flow's two lags; $\hat D_{\mathrm{OOS}}$ is the mean across stocks",
     r"beyond the flow's two lags. Its statistic $\hat D_{\mathrm{OOS}}$ is the mean across stocks"),
    (r"and analyzed by Stein (2009); pre-trade anonymity in limit-order markets,",
     r"and analyzed by Stein (2009). Pre-trade anonymity in limit-order markets,"),
    # ---------------- conclusion
    (r"Under mechanical price impact and in an inventory-dealer equilibrium, the pricing-error response identifies the aggregate kernel under the observation conditions of Sections~\ref{sec:equilibrium} and~\ref{sec:cost}, while separating closely spaced trader classes costs of order $\Delta^{-(4K-2)}$ observations, and approaching instability lowers that cost by at most a bounded factor.",
     r"Under mechanical price impact and in an inventory-dealer equilibrium, the pricing-error response identifies the aggregate kernel under the observation conditions of Sections~\ref{sec:equilibrium} and~\ref{sec:cost}. Separating closely spaced trader classes, by contrast, costs of order $(\Delta\eta)^{-(4K-2)}$ observations, and approaching instability lowers that cost by at most a bounded factor."),
    (r"though more slowly (Theorem~\ref{n:eqcut}); on a lower branch a uniform cut raises the budget,",
     r"though more slowly (Theorem~\ref{n:eqcut}). On a lower branch a uniform cut raises the budget,"),
    (r"and it relies on asymptotic rate proxies, so pure causal feedback and cross-stock independence remain open, and discrete time abstracts",
     r"and it relies on asymptotic rate proxies; pure causal feedback and cross-stock independence remain open. Discrete time abstracts"),
]


def _bib_bounds_main(t):
    a = t.index(r"\section*{References}")
    return a, t.index(r"\end{list}", a)


ITEM = re.compile(r"^\\item (.+?), ((?:1[89]|20)\d\d[a-z]?)\. ")


def _first_surname(authors):
    return authors.split(',')[0].strip()


def prune_main_bib(t):
    a, b = _bib_bounds_main(t)
    body = t[:a]
    out, dropped = [], []
    for line in t[a:b].split('\n'):
        m = ITEM.match(line)
        if m:
            sur, y = _first_surname(m.group(1)), m.group(2)
            if not re.search(re.escape(sur) + r"[\s\S]{0,80}?" + re.escape(y), body):
                dropped.append((sur, y))
                continue
        out.append(line)
    MAIN_DROPPED[:] = dropped
    return t[:a] + '\n'.join(out) + t[b:]


MAIN_DROPPED = []
FULL_MAIN = ['']


def main_text(t):
    i = t.index(r"\begin{abstract}") + len(r"\begin{abstract}")
    j = t.index(r"\end{abstract}")
    t = t[:i] + "\n\\noindent\n" + ABSTRACT_NEW + "\n" + t[j:]
    t = rep(t, r"the oracle forecast risk up to $O(\sigma^2\log T/T)$ (Supplement Theorems",
            r"the oracle forecast risk up to $O(\sigma^2\log T/T)$ (Ing and Wei, 2005; Supplement Theorems")
    for old, new in MAIN_REPS:
        t = rep(t, old, new)
    FULL_MAIN[0] = t
    t = prune_main_bib(t)
    for s in ("jittered", "margin_scaling", "no result here uses this"):
        assert s not in t, s
    return t


# --------------------------------------------------------------------------------------------
# Supplement
# --------------------------------------------------------------------------------------------

MAPPING_NEW = (
    r"Table~\ref{tab:mainmap} lists where the main text's results are stated in full and where the results it cites from "
    r"this supplement are proved; Table~\ref{tab:claims} records what is proved where, and Section~\ref{sec:p1t} documents "
    r"the registered Taiwan test." + "\n\n"
    r"\begin{table}[!htbp]\centering\small" + "\n"
    r"\caption{Where the results are. Upper panel: main-text results and their full statements here. Lower panel: results of this supplement that the main text cites, and their proofs.}\label{tab:mainmap}" + "\n"
    r"\begin{tabular}{@{}ll@{}}\toprule" + "\n"
    r"Main text & This supplement \\ \midrule" + "\n"
    r"Theorem~\ref{M-n:suff} & Theorem~\ref{thm:eqinv} and Proposition~\ref{prop:anylinear} \\" + "\n"
    r"Theorem~\ref{M-n:ident} & Theorem~\ref{thm:merged}(i) \\" + "\n"
    r"Theorems~\ref{M-n:thm_inventory} and~\ref{M-n:thm_eqreduced} & Theorems~\ref{thm:inventory} and~\ref{thm:eqreduced} \\" + "\n"
    r"Theorem~\ref{M-n:cost} & Theorems~\ref{thm:kcohort}, \ref{prop:esprit} and~\ref{prop:passive} \\" + "\n"
    r"Proposition~\ref{M-n:target} & Propositions~\ref{prop:target}(i) and~\ref{prop:targetK} \\" + "\n"
    r"Theorem~\ref{M-n:eqcut} & proved in Main Appendix~\ref{M-app:proofs} and Section~\ref{sec:eqcut} \\" + "\n"
    r"Theorems~\ref{M-n:passiveupper}, \ref{M-n:separation} and~\ref{M-n:pilot} & proved in Main Appendix~\ref{M-app:proofs} \\ \midrule" + "\n"
    r"Result of this supplement & Proof \\ \midrule" + "\n"
    r"Theorem~\ref{thm:fragility} & Section~\ref{app:proofs} \\" + "\n"
    r"Corollary~\ref{cor:posthaltflip}; dealer-entry unfolding & Section~\ref{sec:mixed_sign} \\" + "\n"
    r"Proposition~\ref{n:relabel} & Section~\ref{app:relabel} \\" + "\n"
    r"Theorem~\ref{n:paradox} and Proposition~\ref{prop:endogenous_supervisor} & Section~\ref{app:paradox} \\" + "\n"
    r"Theorem~\ref{thm:mpv} & Section~\ref{sec:mpv_supp} \\" + "\n"
    r"Proposition~\ref{thm:instruments} & Sections~\ref{app:proofs}, \ref{app:instruments} and~\ref{app:passiveincidence} \\" + "\n"
    r"\bottomrule\end{tabular}\end{table}")

CAT_OLD_START = r"In practice, the Consolidated Audit Trail shows both the governance costs $F_A$ and what owner-level linkage needs."
CAT_OLD_END = r"(Frankel and Kartik, 2022; Perez-Richet and Skreta, 2022)."
CAT_NEW = (r"In practice, the Consolidated Audit Trail is the relevant case: its governance costs play the role of $F_A$, and it can "
           r"tell whether trading in several accounts belongs to the same customer, which is the linkage the model needs "
           r"(Section~\ref{app:relabel}). Firm-assigned labels, by contrast, remain gameable (Frankel and Kartik, 2022; "
           r"Perez-Richet and Skreta, 2022).")

SUPP_REPS = [
    (r"Sections~S1--S7 state every result in full", r"Sections~\ref{sec:model}--\ref{sec:scope} state every result in full"),
    (r"Corollary~\ref{cor:unknown_primitives} in the supplement shows", r"Corollary~\ref{cor:unknown_primitives} shows"),
    (r"\emph{Principal critical threshold and saddle-node exit.}", r"\emph{A finite threshold.}"),
    (r"\emph{Liquidity collapse and square-root fragility.}", r"\emph{Collapse near the threshold.}"),
    (r"\emph{Finite threshold variance and diverging sensitivities.}", r"\emph{Finite variance at the threshold.}"),
    (r"Conjecture~\ref{thm:batch_restoration} \& Sec.~\ref{sec:kyle_hostoll}--\ref{sec:margin_scaling} &",
     r"Conjecture~\ref{thm:batch_restoration} \& Sec.~\ref{sec:kyle_hostoll} &"),
    (r", raising net $S$ (Section~\ref{sec:margin_scaling}).", r", raising net $S$."),
    (r"; the SEC's 2023 CAT funding order was vacated in \emph{American Securities Association v.\ SEC}, No.~23-13396 (11th Cir.\ July 25, 2025).)", r".)"),
    (r"Continuous-book latency preemption and message cancellation thus break additive linear kernel aggregation unless paired with discrete call clearing or asymmetric resting-quote protection (such as speed bumps delaying aggressive takes relative to passive cancels, combined with MiFID~II RTS~9 convex order-to-trade ratio tariffs and minimum resting times that exempt bona fide passive quoting).",
     r"Racing and cancellation in a continuous book therefore break the additive aggregation of kernels. Discrete call auctions restore it (Conjecture~\ref{thm:batch_restoration} below), and rules that protect resting quotes, such as speed bumps that delay aggressive orders relative to cancellations, may do so as well."),
]

MOVED_NOTE = re.compile(r"\\noindent (?:The next results? (?:was|were)|This result was|Theorems~\\ref\{n:univ\} and~\\ref\{n:shape\} were) "
                        r"moved from the main text \(Section~\\ref\{M-[^}]+\}\)\.(\n| )")

# ---- references
CITE = re.compile(r"((?:[A-Z][a-z]+\s)?(?:van |de |Le )?[A-Z][A-Za-z\-']+(?:\s(?:et~?\s?al\.\\?|and\s(?:van |de |Le )?[A-Z][A-Za-z\-']+))?)"
                  r"(?:,[\s~]|[\s~]\()((?:1[89]|20)\d\d[a-z]?)")


def _textcites(body):
    out = set()
    for m in CITE.finditer(body):
        first = re.split(r"\s(?:et|and)\s?", m.group(1))[0].split()[-1]
        out.add((first, m.group(2)))
    return out


def _main_items(main_tex):
    a, b = _bib_bounds_main(main_tex)
    items = {}
    for line in main_tex[a:b].split('\n'):
        m = ITEM.match(line)
        if m:
            authors = m.group(1)
            sur = _first_surname(authors).split()[-1]
            items[(sur, m.group(2))] = line
    return items


def _to_bibitem(line, used):
    m = ITEM.match(line)
    authors, y = m.group(1), m.group(2)
    toks = [x.strip() for x in authors.split(',')]
    surnames = [x for x in toks if not (x.endswith('.') and len(x) <= 7)]
    if len(surnames) == 1:
        lab = surnames[0]
    elif len(surnames) == 2:
        lab = surnames[0] + " and " + surnames[1]
    else:
        lab = surnames[0] + r" et~al."
    key = re.sub(r"[^a-z]", "", surnames[0].lower()) + y
    while key in used:
        key += "x"
    used.add(key)
    rest = line[m.end():]
    return r"\bibitem[" + lab + "(" + y + ")]{" + key + "} " + authors + " (" + y + "). " + rest


def add_supp_bib(doc, main_tex):
    a = doc.index(r"\begin{thebibliography}")
    b = doc.index(r"\end{thebibliography}", a)
    body, bib = doc[:a], doc[a:b]
    items = _main_items(FULL_MAIN[0] or main_tex)
    used = set(re.findall(r"\\bibitem\[[^\]]*\]\{([^}]+)\}", bib))
    new = []
    for first, y in sorted(_textcites(body)):
        if re.search(re.escape(first) + r"[\s\S]{0,200}?" + y, bib):
            continue
        if (first, y) in items:
            new.append(_to_bibitem(items[(first, y)], used))
    head_end = bib.index(r"\bibitem")
    head, entries = bib[:head_end], bib[head_end:]
    parts = [p.strip() for p in re.split(r"\n(?=\\bibitem)", entries) if p.strip()]
    parts += new
    parts.sort(key=lambda p: re.sub(r"[^a-z ]", "", re.sub(r"^\\bibitem\[[^\]]*\]\{[^}]+\}\s*", "", p).lower()))
    SUPP_ADDED[:] = new
    return doc[:a] + head + "\n\n".join(parts) + "\n" + doc[b:]


SUPP_ADDED = []


def supplement(doc, main_tex):
    # the mapping sentence -> table
    a = doc.index("The main text's results correspond to them as follows:")
    b = doc.index("\n", a)
    doc = doc[:a] + MAPPING_NEW + doc[b:]
    # discussion-only policy subsections
    a = doc.index(r"\subsection{Randomized hazard volatility interruptions and cross-venue coordination}\label{sec:jittered_auctions}")
    k = doc.index(r"\label{sec:margin_scaling}")
    b = min(i for i in (doc.find(r"\subsection{", k), doc.find(r"\section{", k)) if i > 0)
    doc = doc[:a] + doc[b:]
    # CAT news
    a = doc.index(CAT_OLD_START)
    b = doc.index(CAT_OLD_END, a) + len(CAT_OLD_END)
    doc = doc[:a] + CAT_NEW + doc[b:]
    for old, new in SUPP_REPS:
        doc = rep(doc, old, new)
    doc = MOVED_NOTE.sub(lambda m: "" if m.group(1) == "\n" else r"\noindent ", doc)
    doc = add_supp_bib(doc, main_tex)
    for s in ("jittered_auctions", "margin_scaling", "moved from the main text", "American Securities Association"):
        assert s not in doc, s
    return doc
