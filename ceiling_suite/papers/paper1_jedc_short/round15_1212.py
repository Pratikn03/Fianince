r"""Blind panel, round 15 (12 December 2026): the last pass on the named and anonymous sources.

Applied by build_short.py right after decision_revision.apply, to each source in the order main, supplement, appendix.

1. Exact replacements (MAIN, SUPP, TECH; finding, old, new, times). A count that differs stops the build.
2. The main text keeps a one-page summary of the market evidence (Section 8.2, Table tab:taiwan). The text of the former
   Sections 8.3 and 8.4 moves, with the round's fixes, to Supplement Section sec:evidence (the last one). References change
   prefix on the way (to_supplement; its inverse, from_supplement, lets the checks read the moved text as before).
3. The result on the value of a record is Proposition 7.9 of Section 7; Table 7 (scope of the Lean files) is in the
   supplement.

main_for_checks() returns the main text with the moved text in its old place, for checks written for the old layout.
"""

import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
EVIDENCE_START = '% evidence moved from the main text (round 15): start'
EVIDENCE_END = '% evidence moved from the main text (round 15): end'
_MOVED = {}
STATS = {}


def sub(s, old, new, who, n=1):
    if s.count(old) != n:
        raise SystemExit(f'round15_1212 [{who}]: expected {n} of {old[:90]!r}, found {s.count(old)}')
    STATS[who] = STATS.get(who, 0) + n
    return s.replace(old, new)


def between(s, a, b, who):
    if s.count(a) != 1:
        raise SystemExit(f'round15_1212 [{who}]: expected 1 of {a[:90]!r}, found {s.count(a)}')
    i = s.index(a)
    return i, s.index(b, i + len(a))


_KIND = r'(?:(Theorems?|Propositions?|Tables?|Sections?|Figures?|Corollary|Corollaries|footnote)~)?'


def to_supplement(t):
    """Main-text LaTeX as supplement LaTeX: S- references lose the prefix, references to the main text get it."""
    t = t.replace('Supplement Table~', 'Table~').replace('Supplement Section~', 'Section~')

    def f(m):
        kind, cmd, lab = m.groups()
        pre = f'{kind}~' if kind else ''
        if lab.startswith('S-'):
            return f'{pre}\\{cmd}{{{lab[2:]}}}'
        if lab.startswith('T-'):
            return m.group(0)
        return ('Main ' if kind else '') + f'{pre}\\{cmd}{{M-{lab}}}'
    return re.sub(_KIND + r'\\(ref|eqref)\{([^}]*)\}', f, t)


def from_supplement(t):
    """Inverse of to_supplement."""
    def f(m):
        main, kind, cmd, lab = m.groups()
        pre = f'{kind}~' if kind else ''
        if lab.startswith('M-'):
            return f'{pre}\\{cmd}{{{lab[2:]}}}'
        if lab.startswith('T-'):
            return m.group(0)
        return (main or '') + f'{pre}\\{cmd}{{S-{lab}}}'
    return re.sub(r'(Main )?' + _KIND + r'\\(ref|eqref)\{([^}]*)\}', f, t)


# --------------------------------------------------------------------------------------------------- main text ---
ABSTRACT_OLD = (r"Verified records can change the preferred action when removing feedback has different costs across classes. "
                r"We derive the largest fee justified by the resulting reduction in decision loss and give a case in which even "
                r"perfect information has zero value.")
ABSTRACT_NEW = (r"The results cover order flow that follows a filtered pricing error with a positive sign, not rules that "
                r"target holdings. At a common impact, verified records of each class remove this cost; they have decision value "
                r"only when they can change the preferred action.")

SIGN = r"""\textbf{When feedback is positive.} Where $F_t$ is public, the natural trade on the pricing error is arbitrage, which the model places in the persistence $a$. Positive weights describe the other side: traders who expect a deviation from the benchmark to persist or grow. Boswijk et al.\ (2007) estimate a model in which the fundamental is known to every agent and agents differ only in how long they expect prices to deviate from it; on annual U.S. stock prices one of their two regimes is a trend-following one that extrapolates the deviation. Their agents choose holdings. We assume in addition that the flow, and not the holding, follows the filtered signal, and that the groups' weights have one sign after arbitrage is netted out in $a$. The paper has no dataset that joins a measured fundamental to class-tagged flows, so it offers no test of either assumption; in the Taiwan data of Section~\ref{sec:taiwan}, where the benchmark is a filtered price, the sign is not stable. With weights of both signs the budget no longer decides stability, and a uniform cut can even destabilize (Sections~\ref{S-sec:mixed_sign} and~\ref{T-app:hetimpact})."""

IDEA_COST = r"""\textbf{Idea of the proof.} An observer of one economy sees the kernel $k_m = \int r^m\,dM(r)$ and nothing else, so two populations are hard to tell apart when their merged measures share many moments. On the window $r_c + \Delta\eta[-1, 1]$, the $K$-point Gauss--Legendre and Gauss--Radau rules are two positive measures with $K$ atoms each that agree on every polynomial of degree at most $2K - 2$. Expand $r^m$ around $r_c$: all terms up to order $2K - 2$ cancel in the difference of the two kernels, which leaves a gap of order $(\Delta\eta)^{2K-1}$. The closed loop is a fixed stable filter of the kernel, so the impulse responses and the one-step predictors differ by the same order. For Gaussian news the divergence per observation is half the squared difference of the predictors over the news variance, hence of order $(\Delta\eta)^{4K-2}$, and Pinsker's inequality turns it into the lower bounds of~(i) and~(ii). For~(iii), the first $2K$ kernel values determine the $K$ rates and weights through Prony's equations. In the rescaled offsets $s_i$ that system has a Jacobian bounded away from zero on the compact class, and undoing the scaling multiplies an error in the kernel by at most $(\Delta\eta)^{-(2K-1)}$, which is the same exponent."""

IDEA_CUT = r"""\textbf{Idea of the proof.} The dealers' first-order condition makes impact a function of the root, $\kappa = \kappa_-(D)$, so the whole post-cut equilibrium is one equation in $D$, \eqref{eq:Fcut}, in which the population enters only through $S_M(D)$. Solving that equation for $\theta\kappa_-(D)$ and inserting it in the budget gives~(i): $\theta$ cancels. For~(ii), $1 - \bar a/D$ and $1/S_M(D)$ both rise in $D$, so the budget falls in $D$; and lowering $\theta$ lowers $F$ at every $D$, so its largest root moves up; at a root where $F$ slopes down the same shift moves the root the other way. For~(iii), matching the moments through order $2K - 2$ leaves a difference of order $(\Delta\eta)^{2K-1}$ in $S_M$ and its derivative on the interval; the slope bound $\nu$ turns that into a difference of the same order in the root, and~(i) into one in the budget. For~(iv), a long autoregression gives $\hat\phi$ at near-parametric accuracy, and $\phi_0$ gives the pre-cut root. The post-cut budget needs $S_M$ at $D_\theta < 1$, a power series in $1/D_\theta$ whose coefficients are the kernel values. Cutting the series at $L$ leaves a bias of order $(\bar r/D_\theta)^L$ and inflates the estimation error by $D_\theta^{-L}$; balancing the two gives the exponent $\gamma/2$."""

IDEA_RATE = r"""\textbf{Idea of the proof.} Estimating $S_M$ at $z = D_\theta$ from kernel values is an extrapolation. The record gives the function $G(w) = \int (w - r)^{-1}\,dM(r)$ on the unit circle up to noise of order $T^{-1/2}$, and the question is how well that fixes $G$ at a point $z$ inside the disk, given that $G$ is analytic off the slit $[0, \bar r]$ and has bounded total weight. The two-constants theorem answers it: a function of size $\delta$ on the circle and size one near the slit has size about $\delta^{h(z)}$ at $z$. For~(ii) we take a signed measure $\chi$ that nearly attains this bound, remove its mass and first moment so that the pre-cut root and the primitive weight stay put, and add and subtract it from $M_0$; the two records are then statistically close while the post-cut budgets differ by order $T^{-h(D_\theta)/2}$ up to logarithms. For~(iii) the dual problem supplies the estimator: a polynomial that approximates $1/(z - r)$ on $[0, \bar r]$ with the best trade-off between approximation error and coefficient size. Its coefficients weight the estimated kernel values, and a truncation pilot first locates $z$ near the root. For~(i), the fundamental's increments are independent over time, so at nonzero lags the autocovariances of returns are second differences of those of the pricing error; summing them twice recovers the latter."""

FEE = r"""\subsection{What a verified record is worth}\label{sec:fee}

A record has value for a decision only if it can change the preferred action. The calculation is the standard Bayes value of an experiment (Blackwell, 1953); we write it for the ceiling problem because it shows when the separation above matters. The letters of this subsection are local.

A supervisor can apply a common throttle $\mathsf U$ or a halt $\mathsf H$ of one designated class, whose accounts are known. There are two possible markets, $i \in \{0, 1\}$, with equal prior probability. Let $\ell_i(\cdot)$ be the loss from an action in market $i$: the opportunity cost of the feedback it removes plus a penalty if the budget stays above the ceiling. Suppose the throttle is better in market~0 and the halt in market~1, with $b_0 = \ell_0(\mathsf H) - \ell_0(\mathsf U) > 0$ and $b_1 = \ell_1(\mathsf U) - \ell_1(\mathsf H) > 0$. The supervisor has a price record $\mathcal E_P$ and can buy a verified record $\mathcal E_V$ at a fee $\psi \ge 0$ that covers access, verification and delay. For a record $\mathcal E$ with densities $f_0, f_1$ in the two markets, put
\[
  \mathcal R(\mathcal E) = \tfrac12\int\min\{b_0 f_0,\ b_1 f_1\}, \qquad \underline b = \min(b_0, b_1).
\]

\begin{proposition}[Value of a record under a ceiling]\label{n:fee}
In this setting $\mathcal R(\mathcal E)$ is the least expected excess loss with record $\mathcal E$. Buying $\mathcal E_V$ lowers expected loss if and only if $\psi < \mathcal R(\mathcal E_P) - \mathcal R(\mathcal E_V)$. A sufficient condition is $\psi + \mathcal R(\mathcal E_V) < \tfrac12\underline b\,(1 - \mathrm{TV})$, with $\mathrm{TV}$ the total variation distance of the two price laws, and no fee of $\underline b/2$ or more is worth paying. If instead exactly one of $b_0 > 0$ and $b_1 > 0$ fails, one action is at least as good in both markets and every record is worth zero.
\end{proposition}
\begin{proof}
Subtract the smaller loss in each market. A rule that takes $\mathsf H$ in market~0 loses $b_0$, one that takes $\mathsf U$ in market~1 loses $b_1$, and choosing pointwise the smaller of $b_0f_0$ and $b_1f_1$ is optimal; randomizing averages rules and cannot do better. Since $\int\min(f_0, f_1) = 1 - \mathrm{TV}$, $\mathcal R(\mathcal E_P) \ge \tfrac12\underline b(1 - \mathrm{TV})$, and ignoring the record gives $\mathcal R \le \underline b/2$. The last case follows from the definitions.
\end{proof}

When every unit of feedback costs the same and the uniform cut can be set exactly at the ceiling in both markets, no halt that complies removes less than the cut, and records are worth nothing (Corollary~\ref{T-cor:robustuniform}). Records matter when the halted class is cheap to stop. In market~1 of Figure~\ref{fig:intervention} the halt beats an exactly calibrated cut if the class's unit cost is below $0.81$ of the feedback-weighted average, and the throttle to one third used there if it is below $0.86$.

\paragraph{How the fee falls as prices accumulate.} Take the two markets of Figure~\ref{fig:intervention}, the throttle to one third, a breach penalty of $0.10$, and unit costs $1$ and $0.40$ for the classes in order of memory (illustrative values). The losses from $(\mathsf U, \mathsf H)$ are $(0.0913, 0.1425)$ in market~0 and $(0.0717, 0.0621)$ in market~1. Always choosing the throttle has expected excess loss $0.0048$, and two verified reports of a class's contribution lower it to $0.0008$, so against no record the break-even fee is $0.0040$. A short price record does not change this: after two price responses, and still after $10^5$, the best rule takes the throttle almost whatever it sees. The fee that breaks even falls to $0.0016$ after $10^6$ responses and to $0.0002$ after the $2.03 \times 10^6$ of Figure~\ref{fig:intervention}, and it is zero from about $2.34 \times 10^6$ on. By Theorem~\ref{n:cost} that length grows as $(\Delta\eta)^{-(4K-2)}$, so verified records pay for themselves exactly where composition is expensive to learn from prices. The example takes the class assignment as credible; Section~\ref{T-app:enforcement} studies the incentive to change it."""

ROADMAP = r"""\textbf{Empirical scope and roadmap.} The paper is theoretical, and no dataset in it contains the theory's object: a pricing error against a measured fundamental, together with the flows of identified classes. Section~\ref{sec:magnitudes} illustrates magnitudes with a constructed example in which feedback is large (Table~\ref{tab:stakes}) and summarizes what market data show (Section~\ref{sec:taiwan}; Section~\ref{S-sec:evidence} of the Online Supplement gives the exercises in full). In daily class-tagged flows on the Taiwan Stock Exchange (300 stocks, 2013--2016) feedback of the model's form is small (at the baseline, feedback contributes $0.0017$ to a budget of $0.97$) and its sign is not stable across specifications. The tagged record carries about $200$ times the information of prices when both are judged against one alternative without feedback, about $90$ times with class-specific impacts, and far more or somewhat more under other comparisons. The exercise is an illustration, not a test. Section~\ref{sec:fee} prices a verified record (Proposition~\ref{n:fee}). Proofs are in Section~\ref{S-app:proofs} of the Online Supplement; Table~\ref{S-tab:mainmap} lists where each result is proved."""

SUMMARY = r"""\subsection{What market data show}\label{sec:taiwan}

No dataset here contains a pricing error against a measured fundamental together with the flows of identified classes. The exercises below illustrate magnitudes and do not test the theorems; Section~\ref{S-sec:evidence} gives each in full. Here and in the supplement, ``registered'' means that a specification was committed to the authors' public repository before the test data were read. It is not a deposit with a third-party registry: the commit history shows the order of the commits, and their dates are set by the committer.

\paragraph{Daily flows in Taiwan.} We fit the trading rules of~\eqref{eq:baseline} to the daily net buying of three reported classes on the Taiwan Stock Exchange over 2013--2016, for $300$ stocks (Table~\ref{tab:taiwan}). The pricing error is replaced by the log price, adjusted for the index, minus its trailing 60-day mean.@@FN@@ The fit is an in-sample calibration and is not registered.

@@TABLE@@

\emph{Feedback of the model's form is small and its sign is not stable.} At the baseline it contributes $0.0017$ to a budget of $0.97$. In first differences the foreign contribution is $-0.0063$ $[-0.0090, -0.0041]$. The data reject the common impact that Table~\ref{tab:taiwan} assumes ($p = 0.001$), and with class-specific impacts the sign of the dealers' contribution is not determined. On simulated panels in which flows move prices and never respond to them, the same procedure returns a foreign response of $0.10$, against $0.24$ in the data.

\emph{Tagged flows are more informative than prices, by a factor that depends on the question.} That they are more informative is true by construction, since the tagged record contains the prices. Against one alternative without feedback the ratio of information per stock-day is $216$ $[157, 296]$, and $87$ $[65, 115]$ with class-specific impacts; with rules that leave three lags free it is $506$ $[335, 746]$ and $388$ $[280, 533]$. If each record is compared with its own closest population that has a single memory, the ratio is $4.7 \times 10^{5}$ at the baseline, $9.5 \times 10^{4}$ with class-specific impacts and $2.2 \times 10^{3}$ when the errors of the rules follow a second-order autoregression, a form that the data also reject. The ratio is not evidence of feedback: simulated panels in which flows never respond to prices give about $390$ against the alternative without feedback and about $10^{6}$ when each record has its own alternative. Nor is the information in the tagged panel large in every specification: about whether the classes share one memory it carries $0.22$ nats at the baseline and about $45$ under autoregressive errors.

\emph{The registered holdout does not settle the direction of cause.} On 2019--2023 data the price deviation improved forecasts of foreign flow, the registered criterion, and not those of investment-trust or dealer flow. By the wording fixed before the data were opened, the test ``does not provide evidence of feedback beyond prices revealing past flow''. Its power against feedback of the estimated size was about $10\%$.

\paragraph{Other evidence.}\label{sec:beyond} Of $19$ registered tests on public position reports in futures and cryptocurrency markets, $8$ pass ($8$ of the $17$ that were registered before any result on their data). In the two supervisory episodes of the introduction the size of the move was visible in prices, and its composition took account-level records.\phantomsection\label{sec:gmx_natural_exp} An unregistered description of a leverage-cap increase on an on-chain venue finds the use of the new leverage concentrated in a few large addresses; more than half of that volume came from addresses that had used high leverage before (Section~\ref{T-app:gmx_natural_exp}).

\paragraph{Economic takeaway.} In the two-class construction of Table~\ref{tab:stakes}, where feedback is a large share of the budget, a halt chosen from prices misses the ceiling by $0.024$ to $0.084$ of budget, while the uniform cut meets it. The market data do not show feedback of that size. They illustrate the ranking of records, which holds by construction, and how much the measured gap depends on the comparison, the impacts and the error specification.
"""

LEAN_SHORT = r"""\section{Machine-checked verification}\label{sec:lean_verification}

Lean~4 checks formal versions of most parts of the principal results for finite populations; every checked statement about a passive record starts from the stationary Gaussian law of that record. Table~\ref{S-tab:lean_scope} gives the scope by result, and Table~\ref{S-tab:claims} and Sections~\ref{T-app:claims_full} and~\ref{T-app:thm74audit} give the declarations, the hypotheses that the Lean statements add, and the steps proved on paper only. The files build against Lean~4.34.1 and a pinned Mathlib: a core project (1,454 named declarations in 156 modules) and standalone revision modules. Every cited declaration depends only on \texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound}, and the revision modules contain no \texttt{sorry} or added \texttt{axiom} (Section~\ref{S-app:verification} describes the audits). Three kinds of step rest on paper proofs throughout: the step from the equilibrium recursion to the law of the record, populations that are not finitely supported, and the two-stage estimator of Theorem~\ref{n:exactrate}(iii), in whose place Lean checks another estimator. A machine check confirms a formal statement, not that it matches the printed one, which is established by reading; it does not bear on empirical validity or novelty, and checks run with AI tools are not independent review.
"""

CHECKING = r"""Material added or changed on and after 12~December 2026 was drafted with an AI tool and is still being checked by the authors: in the main text the abstract, the opening and closing sections, the paragraphs on the sign of feedback and on the ideas of the proofs, Proposition~\ref{n:fee}, the guard conditions of Theorem~\ref{n:separation}(ii) and Section~\ref{sec:taiwan}; in the Online Supplement Section~\ref{S-sec:evidence}, Table~\ref{S-tab:commonpair} with the text on it, and the changes to Lemma~\ref{S-lem:nongauss}, Theorem~\ref{S-n:minimax} and Proposition~\ref{S-prop:tagged}; and in the Technical Appendix Section~\ref{T-app:primitives} and the checks of that date."""

# (finding, old, new[, times[, 'named' if only the named copy has the text]])
MAIN = [
    ('R5-2', ABSTRACT_OLD, ABSTRACT_NEW),
    ('R6-1', r"Replication files are available from the authors on request.",
     r"Replication files are in the authors' public repository (Data availability).", 1, 'named'),
    ('R5-2', r"Which action meets a prudential ceiling, and when should the exchange pay for class records before acting?",
     r"Which action meets a prudential ceiling, and what must it know before it acts?"),
    ('R5-2', r"An exit tax or a binding cap, unlike a smooth charge, again needs composition (Theorem~\ref{n:instruments}).",
     r"An exit tax or a binding cap, unlike a smooth charge, again needs composition (Theorem~\ref{n:instruments}). A verified record is worth its fee only when it can change the preferred action, and the fee worth paying falls as prices accumulate (Proposition~\ref{n:fee})."),
    ('R6-10', r"Table~\ref{tab:returnsvserrors} simulates the truncation estimators only.}\label{tab:summary}",
     r"Table~\ref{tab:returnsvserrors} simulates the truncation estimators only. Section~\ref{sec:eqcutsec} defines $\gamma$, $h$, $D_\theta$, $\bar r$ and $\mu$.}\label{tab:summary}"),
    ('R1-3', r"effect parametric via pilot", r"effect near-parametric via pilot"),
    ('R6-4', r"& verified tag stops crowding (Thm.~\ref{n:crowding}(v)) \\",
     r"& verified tag stops crowding (Thm.~\ref{n:crowding}(v)) \\" + '\n'
     r"Paying for a record & preferred action in each market & the fee worth paying falls to zero as the record lengthens (Prop.~\ref{n:fee}) & worth zero when one action is best in both markets (Prop.~\ref{n:fee}) \\"),
    ('R6-10', r"$\Delta\eta=0.05$, $\sigma=0.01$, not calendar days)",
     r"$\Delta\eta=0.05$, noise standard deviation $0.01$, not calendar days)"),
    ('R5-8', r"Celov et al., 2010).", r"Celov et al., 2010) and whose moments can be estimated from the aggregate autoregression alone (Jondeau and Pelgrin, 2014).", 1),
    ('R5-7', r"(Sargent, 1976; Beraja, 2023; Auclert et al., 2024) and sufficient statistics (Marschak, 1953; Chetty, 2009; Heckman, 2010)",
     r"(Sargent, 1976; Beraja, 2023) and sufficient statistics for counterfactuals (Marschak, 1953; Chetty, 2009; Heckman, 2010; McKay and Wolf, 2023; Auclert et al., 2024)"),
    ('R5-9', r"Cartea et al.\ (2025) predict orders more accurately than without them and cluster trading behavior.",
     r"Cartea et al.\ (2025, Table~10) predict orders more accurately than without them, and they cluster trading behavior."),
    ('R5-2', r"Theorem~\ref{n:fee} then measures the economic value of resolving the decision using an explicit loss. The binary decision calculation itself uses the classical Bayes rule.",
     r"Proposition~\ref{n:fee} then uses the classical Bayes value of an experiment to say when a record is worth its fee."),
    ('R5-4', "\n\n" + r"Define the \emph{merged measure}", "\n\n" + SIGN + "\n\n" + r"Define the \emph{merged measure}"),
    ('R5-11', "\n" + r"\section{What composition costs}",
     "\n" + r"Noh (2026) finds a related pattern in a continuous-time Kyle model with price-responsive traders: a unique equilibrium when feedback is weak and possibly several when it is strong. Our equilibrium has no informed flow, and impact comes from the dealers' inventory risk." + "\n\n" + r"\section{What composition costs}"),
    ('R5-6', r"The hard pair places $K$-point Gauss--Legendre and Gauss--Radau quadrature weights on $r_c + \Delta\eta[-1,1]$, matching moments through $2K-2$ (Section~\ref{S-app:proofs}; Theorems~\ref{S-prop:passive}, \ref{S-thm:kcohort}, \ref{S-prop:esprit}).",
     IDEA_COST + r" Section~\ref{S-app:proofs} gives the proofs (Theorems~\ref{S-prop:passive}, \ref{S-thm:kcohort}, \ref{S-prop:esprit})." + "\n\n"),
    ('R1-2', r"The barrier is not relaxed near instability: as $S \uparrow 1$ the passive KL divergence stays bounded by $C(\Delta\eta)^{4K-2}$ (Proposition~\ref{S-prop:nearcrit}).",
     r"The barrier is not relaxed near instability: for the hard pair with one economy's weights rescaled by $1 + O((\Delta\eta)^{2K-1})$, so that the two budgets coincide, the passive KL rate stays bounded by $C(\Delta\eta)^{4K-2}$ as $S \uparrow 1$ (Proposition~\ref{S-prop:nearcrit}). Without the rescaling the budgets differ by order $(\Delta\eta)^{2K-1}$, and as the margin closes prices reveal that difference, not the composition."),
    ('R1-2', r"not relieved by criticality or by probing (except through probe energy).",
     r"not relieved by criticality in a budget-matched pair or by probing (except through probe energy)."),
    ('R6-10', r"while the \emph{ceiling margin} $|S_{\mathrm{post}} - \bar s|$ controls",
     r"while the \emph{ceiling margin} $|S_{\mathrm{post}} - \bar s|$, the distance between the budget after the restriction and the ceiling, controls"),
    ('R6-10', r"for a cutoff require $\min_i|r_i-r_{\rm cut}|\ge\nu\Delta\eta$, and in either decision require $|S_{\rm post}-\bar s|\ge\mu$, with fixed $\nu,\mu>0$.",
     r"for a cutoff $r_{\rm cut}$ (Proposition~\ref{n:target}(iii)) require $\min_i|r_i-r_{\rm cut}|\ge\nu_{\rm c}\Delta\eta$, and in either decision require $|S_{\rm post}-\bar s|\ge\mu_{\rm s}$, with fixed $\nu_{\rm c},\mu_{\rm s}>0$."),
    ('R1-1', r"while two populations that share the pre-cut $(D, S^*) = (0.953, 0.687)$ end at budgets $0.638$ and $0.629$, reductions that differ by $16\%$.",
     r"while in a second example with other dealer primitives (check~(c) of Section~\ref{S-sec:eqcut}) two populations that share the pre-cut $(D, S^*) = (0.953, 0.687)$ end at budgets $0.638$ and $0.629$, reductions that differ by $16\%$ of the larger."),
    ('R5-6', r"Section~\ref{S-app:headline} proves~(i)--(ii); Section~\ref{S-sec:eqcut} proves~(iii)--(iv)",
     '\n\n' + IDEA_CUT + r" Section~\ref{S-app:headline} proves~(i)--(ii); Section~\ref{S-sec:eqcut} proves~(iii)--(iv)"),
    ('R5-12', r"Part~(ii) allows the number of groups to grow across sample sizes.",
     r"Theorem~\ref{n:exactrate}(ii) allows the number of groups to grow across sample sizes."),
    ('R5-10', r"At fixed impact, this separation requires a credible measure of mispricing and a bound on persistence.",
     r"At fixed impact, this separation requires a credible measure of mispricing, known persistence and a bound on memory rates; with only an interval for persistence the supervisor obtains an interval for the post-cut budget and may have to abstain."),
    ('R5-2', r"Large information gains from verified flows justify paying for them only when the preferred action can change and the reduction in expected loss exceeds the fee. The empirical exercises show why those conditions need separate evidence. Neither a predictive gain nor a large ratio of fitted information rates establishes a welfare gain from a class halt.",
     r"Verified flows are worth a fee only when the preferred action can change. Neither a predictive gain nor a large ratio of fitted information rates establishes a welfare gain from a class halt."),
    ('R5-5', r"the daily Taiwan calibration is an illustration, not a test (its common impact is rejected, the sign of the foreign response depends on the specification, and its registered holdout, by its registered reading, does not show feedback beyond prices revealing past flow); and the on-chain study of Section~\ref{sec:gmx_natural_exp} is exploratory (an unregistered description of address-level leverage take-up on a venue whose cohort flows respond negatively to its contract-computed impact term; it tests no theorem).",
     r"and the market exercises of Section~\ref{sec:taiwan} are illustrations on data that do not contain the theory's object."),
    ('R5-5', r"as do the other steps listed in Table~\ref{tab:lean_scope}, Table~\ref{S-tab:claims}",
     r"as do the other steps listed in Table~\ref{S-tab:lean_scope}, Table~\ref{S-tab:claims}"),
    ('R6-2', r"Each author's approval of the final version is to be recorded before submission.",
     r"Each author's approval of the final version, and the validation checks credited above, are to be recorded before submission.", 1, 'named'),
    ('R6-1', r"These are unpublished working papers, available on request, and none is under consideration",
     r"These are unpublished working papers, posted in the authors' public repository, and none is under consideration", 1, 'named'),
    ('R6-1', r"and all code and Lean~4 files, and is available from the authors on request.",
     r"and all code and Lean~4 files. It is in the authors' public repository, with the dated history of the registered protocols; a deposit with a persistent identifier is to follow.", 1, 'named'),
    ('R5-5', r"Section~\ref{sec:gmx_natural_exp} additionally uses", r"Section~\ref{T-app:gmx_natural_exp} uses"),
    ('R6-3', r"The material added on 12~December 2026 (Section~\ref{T-app:primitives}, Table~\ref{S-tab:commonpair} with the text on it, and the checks of that date in the Online Supplement and the Technical Appendix) was drafted with an AI tool and is still being checked by the authors.",
     CHECKING),
]

# replacements in the text that moves to the supplement (main-text references; applied before the move)
MOVED = [
    ('R3-9', r"The protocol chose which markets were raised, when, and to what cap, and addresses trade across markets,",
     r"The protocol chose which markets were raised, when, and to what level (contract transactions of those dates; the limits are those of its web interface), and addresses trade across markets,"),
    ('R3-9', r"use leverage above $55\times$ in the raised markets, which exceeds the old cap.", r"use leverage above $55\times$ in the raised markets, more than the interface offered before."),
    ('R3-5', r"those that had used at least $35\times$ account for $95.2\%$ of the later volume above $55\times$;",
     r"those that had used at least $35\times$ (a threshold chosen during the study; $93\%$ to $98\%$ for thresholds of $25$ to $45\times$) account for $95.2\%$ of the later volume above $55\times$, against $55.8\%$ of all their later increase volume; part of this is by construction, since only addresses already near the old limit were bound by it;"),
    ('R3-1', r"account for $40.6\%$ of all such volume, against $25.8\%$ of total volume in the raised markets.",
     r"account for $40.6\%$ of all such volume (five addresses supply $70\%$ of it), against $27.1\%$ of all increase volume in the raised markets."),
    ('R3-1', r"Among addresses with a record before the first change, the take-up of the new leverage room is thus concentrated in those that their own records single out in advance; the volume from addresses without such a record could not be anticipated this way.",
     r"The take-up of the new leverage room is thus that of a few large addresses, many of which their own records single out in advance."),
    ('R3-2', r"had no analyzed data as of 4~December~2026, the date of the status column of Table~\ref{T-tab:prespec}",
     r"had no analyzed data as of 12~December~2026"),
    ('R6-1', r"here and elsewhere in the paper, ``registered'' means a specification committed to the authors' time-stamped repository (history available on request) before the test data were read; it is not a deposit with a third-party registry, so a third party cannot verify it without that history.",
     r"``registered'' has the meaning given in Section~\ref{sec:taiwan}."),
    ('R2-5', r"rejects stationarity of $x_t$ for $33\%$ of the stocks (Section~\ref{T-app:stationarity}).",
     r"rejects stationarity of $x_t$ for $33\%$ of the stocks (Section~\ref{T-app:stationarity}), but random walks put through the same filter, whose filtered series is stationary by construction, give $32\%$ to $37\%$, so these rejections do not point to a unit root in $x_t$."),
    ('R2-5', r"Because the detrending filter alone induces most of the fitted price persistence and stationarity tests reject for a substantial share of stocks (footnote~\ref{fn:persist}), Table~\ref{tab:taiwan} should be read",
     r"Because the detrending filter alone induces most of the fitted price persistence (footnote~\ref{fn:persist}), Table~\ref{tab:taiwan} should be read"),
    ('R2-6', r"natural-log units) about class composition, and one stock-day",
     r"natural-log units) about whether the classes share one feedback memory (the divergence from the estimated economy to the closest one in which they do), and one stock-day"),
    ('R2-4', r"not whether feedback is present, and it reflects",
     r"not whether feedback is present (on simulated panels without feedback in which flows move prices, the same pipeline returns a separate-alternative ratio of about $10^{6}$ and a ratio of about $390$ against the no-feedback alternative; post hoc, Section~\ref{T-app:stationarity}), and it reflects"),
    ('R2-3', r"rule errors, which address the serial correlation of the fourth qualification below, it is",
     r"rule errors, one parametric model of the serial correlation of the fourth qualification below, it is"),
    ('R2-9', r"if stocks are independent and the asymptotic rate holds per observation.",
     r"if stocks are independent and the asymptotic rate holds per observation; flow shocks are correlated across stocks, and the panel divergence can then be larger or smaller, so the bounds that follow are conditional on independence."),
    ('R2-3', r"of the fourth qualification below, it is $2.2 \times 10^{3}$ $[1.1 \times 10^{3}, 7.3 \times 10^{5}]$; with class-specific impacts it is $9.5 \times 10^{4}$ $[4.3 \times 10^{4}, 9.2 \times 10^{5}]$.",
     r"of the fourth qualification below that the same data reject (Section~\ref{S-app:barrier}), it is $2.2 \times 10^{3}$ $[1.1 \times 10^{3}, 2.7 \times 10^{6}]$; with class-specific impacts it is $9.5 \times 10^{4}$ $[4.2 \times 10^{4}, 6.2 \times 10^{5}]$ ($999$ resamples each)."),
    ('R2-8', r"the baseline ratio is $216$ $[161, 300]$ if that alternative has no feedback, $5.4 \times 10^{3}$ $[8.2 \times 10^{2}, 7.4 \times 10^{5}]$ if",
     r"the baseline ratio is $216$ $[157, 296]$ if that alternative has no feedback, $5.4 \times 10^{3}$ $[8.6 \times 10^{2}, 6.8 \times 10^{5}]$ if"),
    ('R2-1', r"the bound for tags runs from $0.22$ to $0.95$.",
     r"the bound for tags runs from $0.22$ to $0.95$. These figures hold under white-noise rule errors. Under AR(2) rule errors (post hoc) the tag rate is $1.6 \times 10^{-4}$ nats per stock-day and the price rate $7.7 \times 10^{-8}$: the tagged panel then carries about $45$ nats ($95\%$ interval $[0.23, 56]$; $0.55$ to $47$ over the eight combinations of minima), so the bound for tags is vacuous at the lowest sum of squares, and for prices it is $0.10$. Neither figure is the tags' information about a class's contribution, which Table~\ref{tab:taiwan} gives directly under its restrictions."),
]

TO_SUPP_LIST = ('Brain, D.', 'Froot, K.A.', 'Griffin, J.M.', 'Lee, Y.-T.', 'Politis, D.N.', 'Richards, A.')
NEW_MAIN_ITEMS = (
    r"Jondeau, E., Pelgrin, F., 2014. Estimating aggregate autoregressive processes when only macro data are available. \emph{Economics Letters} 124(3), 341--347.",
    r"McKay, A., Wolf, C.K., 2023. What can time-series regressions tell us about policy counterfactuals? \emph{Econometrica} 91(5), 1695--1725.",
)

FEE_ROW_SUPP = r"""Prop.~\ref{M-n:fee} & three inequalities on real numbers: the floor $\tfrac12\underline b(1-t)\le\tfrac12(b_0u+b_1v)$ for a rule with error probabilities $u$ and $v$; $\psi+\mathcal R(\mathcal E_V)$ below that loss when $\psi<\tfrac12\underline b(1-t)-\mathcal R(\mathcal E_V)$; $\tfrac12\underline b\le\psi+\mathcal R(\mathcal E_V)$ when $\psi\ge\tfrac12\underline b$ & $b_0,b_1,u,v\ge0$; the testing bound $u+v\ge1-t$, with a number $t$ in place of $\mathrm{TV}$ (the floor with the total variation is proved in the row of Corollary~\ref{T-n:decisionloss}); $\mathcal R(\mathcal E_V)\ge0$ & that $\mathcal R(\mathcal E)$ is the least expected excess loss; the equivalence with $\psi<\mathcal R(\mathcal E_P)-\mathcal R(\mathcal E_V)$; $\mathcal R\le\underline b/2$; the case of one action at least as good in both markets; the numbers of the example\\"""
FEE_ROW_TECH = r"""Prop.~\ref{M-n:fee} & three inequalities on real numbers: the floor $\tfrac12\underline b(1-t)\le\tfrac12(b_0u+b_1v)$ for a rule with error probabilities $u$ and $v$ (\texttt{price\_\allowbreak{}floor}); $\psi+\mathcal R(\mathcal E_V)<\tfrac12(b_0u+b_1v)$ when $\psi<\tfrac12\underline b(1-t)-\mathcal R(\mathcal E_V)$ (\texttt{buy\_\allowbreak{}signal}); $\tfrac12\underline b\le\psi+\mathcal R(\mathcal E_V)$ when $\psi\ge\tfrac12\underline b$ (\texttt{no\_\allowbreak{}purchase}) (\nolinkurl{Paper1Decision.lean}) & $b_0,b_1,u,v\ge0$; the testing bound $u+v\ge1-t$, with a number $t$ in place of $\mathrm{TV}$ (for every measurable randomized rule and $t$ the total variation, \texttt{decision\_\allowbreak{}loss\_\allowbreak{}chain} of Corollary~\ref{n:decisionloss} proves the floor); $\mathcal R(\mathcal E_V)\ge0$ & that $\mathcal R(\mathcal E)$ is the least expected excess loss; the equivalence with $\psi<\mathcal R(\mathcal E_P)-\mathcal R(\mathcal E_V)$; $\mathcal R\le\underline b/2$; the case of one action at least as good in both markets; the numbers of the example\\"""
NEWLEAN_ROWS = r"""Prop.~\ref{prop:primitives}(i) & the interval step: if $l\le S\le h$, $p\le a\le q$ and $0\le\theta\le1$, then $\theta l+(1-\theta)p\le\theta S+(1-\theta)a\le\theta h+(1-\theta)q$ (\texttt{budget\_band}, \nolinkurl{Paper1Decision.lean}) & the budget formula; that the record is compatible with $a\in[0,a']$ and no other $a$, the bound on $a'$, and that the compatible budgets fill the interval; that a band for $(S,a)$ covers; parts~(ii) and~(iii)\\
Prop.~\ref{S-prop:tagged}, rule using only observed data (Section~\ref{S-app:proofs}) & the determinant step: for real $\widehat D$, $\bar D_T$ and $\lambda_\eta M_T$ with $|\widehat D-\bar D_T|\le2\lambda_\eta M_T$ and $|\widehat D|\ge6\lambda_\eta M_T$, $|\bar D_T|\ge4\lambda_\eta M_T$ and $|\bar D_T|\ge|\widehat D|-2\lambda_\eta M_T$ (\texttt{determinant\_guard}, \nolinkurl{Paper1Decision.lean}) & that the event $|\widehat D-\bar D_T|\le2\lambda_\eta M_T$ and the four noise bounds hold together with probability at least $1-\eta$; the bounds with $|\widehat A_j|+\lambda_\eta$ and $2$ in place of $|A_j|$ and $1+r_i$; the joint error bound $\eta$\\"""
DECISION_FILE = r"""The file \nolinkurl{Paper1Decision.lean} checks five inequalities on real numbers: three used for Main Proposition~\ref{M-n:fee} (Table~\ref{tab:claims_full}), the interval step of Proposition~\ref{prop:primitives}(i), and the determinant step of the rule stated in the paragraph ``A rule using only observed data'' of Section~\ref{S-app:proofs} for Proposition~\ref{S-prop:tagged} (both in Table~\ref{tab:newlean})."""

SCRIPT_ROWS = (
    r"\raggedright Main Section~\ref{M-sec:fee}; Section~\ref{app:primitives} & \raggedright \nolinkurl{decision_revision/check_revision.py}, \nolinkurl{decision_revision/fee_curve.py}, \nolinkurl{extensions_check_1212.py}\tabularnewline" "\n"
    r"\raggedright Taiwan checks of 12~December 2026 & \raggedright \nolinkurl{p1_dev_robustness_1212.py}, \nolinkurl{p1_dev_robustness_r15_1212.py}\tabularnewline" "\n"
    r"\raggedright GMX checks of 12~December 2026 & \raggedright \nolinkurl{gmx_robustness_1212.py}, \nolinkurl{gmx_round15_1212.py}\tabularnewline" "\n")

SUPP = [
    ('R6-4', r"Theorem~\ref{M-n:instruments} & Proposition~\ref{thm:instruments}; proofs in Sections~\ref{app:proofs}, \ref{app:instruments} and~\ref{app:passiveincidence} \\",
     r"Theorem~\ref{M-n:instruments} & Proposition~\ref{thm:instruments}; proofs in Sections~\ref{app:proofs}, \ref{app:instruments} and~\ref{app:passiveincidence} \\" + '\n'
     r"Proposition~\ref{M-n:fee} & proved in the main text; markets of Section~\ref{app:revisiondecision} \\"),
    ('R1-1', r"(c) The example after Main Theorem~\ref{M-n:eqcut}: one group at $0.7$",
     r"(c) The second example after Main Theorem~\ref{M-n:eqcut}, with dealer primitives $\bar a = 0.6$, $A = 0.2$, $\sigma_F^2 = 1$, $\sigma_\xi^2 = 0.25$ (not those of the realization above): one group at $0.7$"),
    ('R1-7', r"a weaker test only strengthens the crowding.",
     r"a more powerful test meets the same condition, so the bound still holds, while a test whose power rises more slowly near zero, such as the two-sided one, crowds the group less ($\delta^*$ of order $N^{-1/(n-1)}$)."),
    ('R6-10', r"With a stability margin $1-S\ge m>0$", r"With a stability margin $1-S\ge \mathfrak{m}>0$"),
    ('R6-12', r"The results also appear in the first author's thesis (in preparation); the proofs below are complete.",
     r"The results also appear in a research monograph by the first author (working draft); the proofs below are complete.", 1, 'named'),
    ('R6-12', r"(an independent reproduction confirmed $0.0$ max median diff in $1{,}901.17\text{ s}$ and $124.63\text{ MiB}$ peak memory)",
     r"(a rerun of the frozen code and seed reproduced every median exactly)"),
    ('R2-6', r"The two rates use separately fitted single-memory comparators.",
     r"The two rates use separately fitted single-memory comparators. The tag rate is $\tfrac12\E[d_t^\top\Omega^{-1}d_t]$ per stock-day, where $\Omega$ is the covariance of the three rule residuals and $d_{c,t} = w_c x_{t-1} - W_c(1 - r_cL)(1 - RL)^{-1}x_{t-1}$ is the difference between the two economies' conditional mean flows of class $c$, with $L$ the lag operator; given the flows, the price equation is the same in both. Both rates are divergences from the estimated economy to the alternative."),
    ('R6-7', r"\hypersetup{pdftitle={When Can Prices Guide Trading Restrictions?: Online Supplement}}",
     r"\hypersetup{pdftitle={When Can Prices Guide Trading Restrictions?: Online Supplement}, pdfauthor={Pratik Niroula, Prashant Niroula, Sujan Khatiwada}}", 1, 'named'),
    ('R2-2', r"tags carry about $5 \times 10^5$ times the information of prices per stock-day at the baseline when each record has its own closest alternative, and far less against one common alternative (Main Section~\ref{M-sec:taiwan})",
     r"feedback of this form is small, and tags carry about $200$ times the information of prices per stock-day against one alternative without feedback and more when each record has its own closest alternative (Main Section~\ref{M-sec:taiwan})"),
    ('R6-11', r"Table~\ref{tab:mainmap} ", r"Figure~\ref{fig:overview} shows the paper in one picture. Table~\ref{tab:mainmap} "),
    ('CI', r"Partial fraction decomposition of $G(z)/z = S_M(z)$ uniquely identifies its poles $r_i \in (0,1)$ and nonzero merged weights $w_i$, uniquely recovering $M = \sum_i w_i \delta_{r_i}$",
     r"The partial fraction decomposition of $G(z)/z = S_M(z)$ is unique. It gives the poles $r_i \in (0,1)$ and the nonzero merged weights $w_i$, and with them $M = \sum_i w_i \delta_{r_i}$"),
    # availability: the repository is public
    ('R6-1', r"The registration is a time-stamped commit to the authors' repository, whose history is available on request, not a deposit with a third-party registry, so a third party cannot verify it without that history;",
     r"The registration is a commit to the authors' public repository, not a deposit with a third-party registry: the commit history shows the order of the commits, and their dates are set by the committer;", 1, 'named'),
    ('R6-1', r"the authors' time-stamped repository (history available on request)", r"the authors' public repository", 1, 'named'),
    ('R6-1', r"an optional listing in the replication archive (available from the authors on request)", r"an optional listing in the replication archive"),
    # Taiwan intervals with 999 resamples, and the test of the AR(2) form (p1_dev_robustness_r15_1212.py)
    ('R2-8', r"are $95\%$ percentile intervals from $199$ stationary date-block resamples (mean block 20), with parameters re-estimated and alternatives re-optimized in each resample and the tagged record's moments held at the full sample. Not registered.",
     r"are $95\%$ percentile intervals from $999$ stationary date-block resamples (mean block 20), with parameters re-estimated and alternatives re-optimized in each resample and the tagged record's moments held at the full sample. Upper ends come from resamples in which the price rate is close to zero and are imprecise: a $95\%$ Monte Carlo band for the first one is $[2.4 \times 10^{7}, 4.8 \times 10^{7}]$. Not registered."),
    ('R2-8', r"$4.8 \times 10^{5}$ $[1.8 \times 10^{5}, 4.8 \times 10^{7}]$ & $9.5 \times 10^{4}$ $[4.3 \times 10^{4}, 9.2 \times 10^{5}]$\\",
     r"$4.8 \times 10^{5}$ $[1.8 \times 10^{5}, 2.8 \times 10^{7}]$ & $9.5 \times 10^{4}$ $[4.2 \times 10^{4}, 6.2 \times 10^{5}]$\\"),
    ('R2-8', r"$5.1 \times 10^{5}$ $[2.1 \times 10^{5}, 4.8 \times 10^{7}]$ & $1.0 \times 10^{5}$ $[4.7 \times 10^{4}, 9.5 \times 10^{5}]$\\",
     r"$5.1 \times 10^{5}$ $[2.1 \times 10^{5}, 2.9 \times 10^{7}]$ & $1.0 \times 10^{5}$ $[4.5 \times 10^{4}, 6.6 \times 10^{5}]$\\"),
    ('R2-8', r"$1.6 \times 10^{5}$ $[6.8 \times 10^{4}, 6.5 \times 10^{7}]$ & $3.0 \times 10^{4}$ $[1.4 \times 10^{4}, 2.8 \times 10^{5}]$\\",
     r"$1.6 \times 10^{5}$ $[6.6 \times 10^{4}, 1.6 \times 10^{7}]$ & $3.0 \times 10^{4}$ $[1.4 \times 10^{4}, 2.0 \times 10^{5}]$\\"),
    ('R2-8', r"$1.0 \times 10^{5}$ $[4.6 \times 10^{4}, 3.1 \times 10^{7}]$ & $1.7 \times 10^{4}$ $[7.9 \times 10^{3}, 1.7 \times 10^{5}]$\\",
     r"$1.0 \times 10^{5}$ $[4.5 \times 10^{4}, 8.2 \times 10^{6}]$ & $1.7 \times 10^{4}$ $[7.9 \times 10^{3}, 1.1 \times 10^{5}]$\\"),
    ('R2-8', r"$5.4 \times 10^{3}$ $[8.2 \times 10^{2}, 7.4 \times 10^{5}]$ & $2.2 \times 10^{3}$ $[1.2 \times 10^{3}, 1.6 \times 10^{4}]$\\",
     r"$5.4 \times 10^{3}$ $[8.6 \times 10^{2}, 6.8 \times 10^{5}]$ & $2.2 \times 10^{3}$ $[1.1 \times 10^{3}, 1.5 \times 10^{4}]$\\"),
    ('R2-8', r"Common, no feedback & $216$ $[161, 300]$ & $87$ $[65, 119]$\\", r"Common, no feedback & $216$ $[157, 296]$ & $87$ $[65, 115]$\\"),
    ('R2-8', r"\nolinkurl{p1_dev_robustness_1212.py}; design fixed in the script before the run). The published ratio",
     r"\nolinkurl{p1_dev_robustness_1212.py}; design fixed in the script before the run; intervals from \nolinkurl{p1_dev_robustness_r15_1212.py}). The published ratio"),
    ('R2-3', r"$[0.69, 0.72]$ for foreign flow, $[-0.17, -0.07] \cup [0.60, 0.66]$ for trusts and $[-0.49, 0.01] \cup [0.67, 0.80]$ for dealers, and the global minimum moves to the other mode in $0\%$, $24\%$ and $36\%$ of $199$ resamples. Given the AR(2) form,",
     r"$[0.68, 0.72]$ for foreign flow, $[-0.17, -0.07] \cup [0.60, 0.66]$ for trusts and $[-0.50, 0.03] \cup [0.66, 0.80]$ for dealers, and the global minimum moves to the other mode in $0\%$, $25\%$ and $35\%$ of $999$ resamples. The AR(2) form is itself rejected. It imposes two restrictions on the regression of flow on three lags of flow and three of $x$; the sum of squares is $0.8257$, $0.8072$ and $0.8202$ of the total with them and $0.8185$, $0.8003$ and $0.8172$ without (foreign, trusts, dealers), and the date-block bootstrap with the restrictions imposed by recentering gives $p = 0.001$ for each class, the floor with $999$ resamples. The AR(2) fit lowers the largest residual autocorrelation over lags one to five from $0.11$, $0.06$ and $0.24$ in absolute value to $0.04$, $0.03$ and $0.04$, but a Breusch--Godfrey test with five lags still rejects no autocorrelation ($p = 0.001$, $0.001$ and $0.002$), as it does for the unrestricted regression. The AR(2) results are therefore a sensitivity check and not a correction. With the unrestricted rules the classes have no single memory, so the ratio with separate alternatives has no exact counterpart; against no feedback the ratio is $506$ $[335, 746]$ under a common impact and $388$ $[280, 533]$ with class-specific impacts. Given the AR(2) form,"),
    ('R2-12', r"the block-length and aggregated-period rows are separate sensitivity runs whose resample counts and stock universes ($285$ stocks) differ; their resample counts are not printed here, so the bound",
     r"the block-length rows change only the mean block of the primary statistic and use its $284$ stocks, and the aggregated-period rows have their own entry rule ($80\%$ of the evaluation blocks usable; amendment A2) and use $285$; the resample counts of the block-length rows are not printed here, so the bound"),
    ('R6-11', r"Computed from the closed-form spectra.}", r"Computed from the closed-form spectra; Table~\ref{tab:years} converts the rates into years of daily data.}"),
    ('R2-13', r"and between $87$ and $1.2 \times 10^{5}$ with class-specific impacts.",
     r"and between $87$ and $1.2 \times 10^{5}$ with class-specific impacts. Over the other least-squares runs (dealers' own account, same-day timing, one price lag and the two half-samples) it is between $116$ and $247$ under a common impact and between $78$ and $97$ with class-specific impacts."),
    ('R2-13', r"where the value also depends on how the finite record starts.",
     r"where the value also depends on how the finite record starts; under AR(2) rule errors the corresponding minima are $49$ $[34, 69]$ and $33$ $[24, 44]$."),
    ('R3-11', r"9 pass (8 of the 19 registered);", r"9 pass (8 of the 19 registered, all among the 17 registered before any result on their data);"),
    ('R6-11', r"University of Chicago Press, pp.\ 25--117.", r"University of Chicago Press, Chicago, pp.~25--117."),
    ('R5-11', r"\addlinespace" + '\n' + r"Class records have strategic limits",
     r"\addlinespace" + '\n' + r"Dealers' equilibrium: unique near the no-feedback one when feedback is weak, at most two roots and a fold when it is strong (Theorems~\ref{M-n:thm_inventory}, \ref{thm:fragility}) & In a continuous-time Kyle model with momentum and contrarian traders, a unique equilibrium under weak feedback and possibly several under strong feedback (Noh, 2026). & Impact comes from dealers' inventory risk, with no informed flow; the equilibrium reduces to one equation in the dealer root, through which a policy acts.\\" + '\n'
     r"\addlinespace" + '\n' + r"Class records have strategic limits"),
]

TECH = [
    ('R1-1', r"the one-group economy of Section~\ref{S-sec:eqcut} and $0.4866$ in its Gauss economy",
     r"the one-group economy of Section~\ref{S-sec:eqcut}, check~(c) ($\bar a = 0.6$, $A = 0.2$), and $0.4866$ in the Gauss economy of that section"),
    ('R1-6', r"and it is strictly increasing in each. Moreover $\bar a \le \bar a_{\max} = a'(1 - \phi_0)/(1 - a')$.",
     r"and it is strictly increasing in each over the pairs that the law does not rule out: $\varrho > 1$ and $\max\{0, \max_i r_i - (1 - \phi_0)\} < \bar a \le \bar a_{\max} = a'(1 - \phi_0)/(1 - a')$, where the lower limit keeps $D = 1 - \phi_0 + \bar a$ above every memory rate."),
    ('R2-8', r"of $[1.1 \times 10^3, 7.3 \times 10^5]$ ($199$ resamples, each at its own global minimum), and $1.9 \times 10^5$ $[7.6 \times 10^2, 3.4 \times 10^6]$ with class-specific impacts. Against a common alternative without feedback the two are $378$ $[127, 818]$ and $85$ $[50, 115]$.",
     r"of $[1.1 \times 10^3, 2.7 \times 10^6]$ ($999$ resamples, each at its own global minimum; \nolinkurl{p1_dev_robustness_r15_1212.py}), and $1.9 \times 10^5$ $[7.3 \times 10^2, 4.7 \times 10^6]$ with class-specific impacts. Against a common alternative without feedback the two are $378$ $[127, 938]$ and $85$ $[50, 120]$. The data reject the AR(2) form as well (Section~\ref{S-app:barrier}), so these figures are a sensitivity check."),
    ('R4-3', r"The accompanying Lean additions address scalar risk comparisons, interval propagation and the determinant guard.", DECISION_FILE),
    ('R4-3', r"Proved on paper only; the script is \nolinkurl{extensions_check_1212.py}.", r"Proved on paper, except the interval step of part~(i) (Table~\ref{tab:newlean}); the script is \nolinkurl{extensions_check_1212.py}."),
    ('R6-1', r"the authors' time-stamped repository (history available on request)", r"the authors' public repository", 1, 'named'),
    ('R3-9', r"only wallets already near the old cap are bound by it", r"only wallets already near the old limit were bound by it"),
    ('R3-9', r"moved trades from the old cap to higher leverage", r"moved trades from the old limit to higher leverage"),
    ('R3-9', r"We read the shares above the old cap as", r"We read the shares above the old limit as"),
    ('layout', r"\section{Claims register with Lean declaration names}", r"\clearpage" + '\n' + r"\section{Claims register with Lean declaration names}"),
    # GMX v2 (gmx_round15_1212.py; contract events in exploratory_dex_shock/data/gmx_parameter_events.json)
    ('R3-9', r"The list of market addresses and the schedule of caps (dates and new caps) are written into the scripts; the archive holds no on-chain query that derives them.",
     r"The schedule was written into the scripts by hand. It agrees with two Arbitrum transactions that changed the contract's minimum collateral factor (29~May, 14:10:40~UTC, block $216{,}272{,}343$: four markets from $1\%$ to $0.5\%$; 7~June, 13:12:14~UTC, block $219{,}359{,}444$: ten markets from $1\%$ to $0.5\%$, $0.667\%$ or $0.833\%$); \texttt{AAVE}, \texttt{NEAR} and \texttt{OP} stayed at $1\%$. The event records are archived (\nolinkurl{gmx_parameter_events.json}); a governance proposal of 21~May and its vote preceded the first change. The protocol's web interface offered half of the leverage this factor implies, so the caps in this appendix are limits of the interface: the contract itself allowed up to about $100\times$ before the change and $200\times$, $150\times$ or $120\times$ after it. The times in the scripts ($14{:}12$ and $13{:}23$) are the minutes of the first increases above $75\times$ after each change and enter only the record counts of the checks below."),
    ('R3-9', r"the outcome exceeds the cap in force before the change, so the flat pre-period is mechanical.",
     r"the interface did not offer this leverage before the change, so the flat pre-period is not evidence of parallel trends."),
    ('R3-9', r"because the share is close to zero before the change by rule, neither",
     r"because the share is close to zero before the change (the interface did not offer such leverage), neither"),
    ('R3-9', r"For the $>55\times$ share the unchanged markets contribute zero by rule, so",
     r"For the $>55\times$ share the unchanged markets contribute almost zero, since their interface limit stayed at $50\times$, so"),
    ('R3-9', r"Leverage above $55\times$ exceeds the cap in force before a market's change, so",
     r"Leverage above $55\times$ exceeds the interface limit in force before a market's change, so"),
    ('R3-9', r"The old cap does not strictly exclude recorded leverage above it: of $37{,}361$ position increases made under a $50\times$ cap, $282$ exceed $50\times$ and $43$, by ten addresses, exceed $55\times$; the stored fields do not show why.",
     r"The $50\times$ limit was the interface's, and the contract allowed more: of $37{,}361$ position increases made under it, $282$ exceed $50\times$ and $43$, by ten addresses, exceed $55\times$. After the change $221$ increases exceed the new interface limit by more than $2\%$, $59$ of them in \texttt{ARB} (up to $99.75\times$ against $75\times$, $57$ by one address); none exceeds the contract maximum. Of all increases, $35$ with recorded leverage outside $[0.1, 150]$ are dropped."),
    ('R3-9', r"the archive holds no source for the schedule or for why three markets were left at $50\times$, and the choice",
     r"we found no source for why three markets were left at $50\times$ (the proposal for the first wave cites the depth of the reference markets for Bitcoin and Ether), and the choice"),
    ('R3-9', r"The pooled coefficient for the absolute basis is null with and without the volatility controls",
     r"The transaction of 7~June also changed price-impact parameters in the four Bitcoin and Ether pools, \texttt{SOL} and \texttt{LINK}, so coefficients for the basis, which on GMX is that impact term, do not isolate the leverage change. Nor did everything else stay fixed in the three unchanged markets: the price-impact factor of \texttt{OP} changed on 20~May, and the open-interest term of the collateral rule changed in \texttt{NEAR} and \texttt{OP} on 7~June, so ``unchanged'' refers to the leverage limit. In the five-market first stage the pooled coefficient for the absolute basis was $+5.56\text{ bps}$ with a day-resampled interval of $[3.1, 7.9]$ and a failed split check; it did not survive the extension, one measure of how little the day-resampled intervals secure. With $17$ markets the pooled coefficient for the absolute basis is null with and without the volatility controls"),
    ('R3-4', r"and $+1.95\text{ pp}$ ($p<0.002$) for liquidation share.",
     r"and $+1.95\text{ pp}$ ($p<0.002$) for liquidation share. Clustered by market, the standard error of the first coefficient is $1.95\text{ pp}$, and a wild cluster bootstrap by market gives $p = 0.017$ for volume and $p = 0.057$ for $|\text{net signed flow}|$ ($p < 0.001$ for the share above $55\times$, $p_{95}$, mean leverage and liquidations; no by-market value was computed for the share above $75\times$). With equal weight per market the volume and flow contrasts of the $14$ raised markets have permutation $p = 0.059$ and $p = 0.28$."),
    ('R3-4', r"a permutation gives $p=0.019$ and $p=0.0015$, a wild bootstrap by market $p=0.13$ for both.",
     r"a permutation gives $p=0.019$ and $p=0.0015$ (the smallest value that $680$ permutations allow), a wild bootstrap by market $p=0.13$ for both and $0.08$ for maximum leverage."),
    ('R3-13', r"$p=0.084$ for volume and $p=0.050$ for liquidations.", r"$p=0.084$ for volume, $p=0.054$ for $|\text{net signed flow}|$ and $p=0.050$ for liquidations."),
    ('R3-13', r"($+0.597$, $t = +2.6$); we report it for completeness.",
     r"($+0.597$, $t = +2.6$) and on $5$-minute bars ($+0.290$, $t = +2.3$), and has an absolute $t$ below $1.9$ in the other six fits at these frequencies; at $1$-hour bars it is negative for \texttt{BTC} before the change ($-2.08$, $t = -2.4$) and has an absolute $t$ below $1.5$ in the other three. We report it for completeness."),
    ('R3-1', r"The $407$ addresses with no position increase in any of the $17$ markets during $W_0$ account for $40.6\%$; the data begin on 10~May, so their earlier activity is unobserved. Such addresses supply $25.8\%$ of all post-change volume in the raised markets",
     r"Addresses with no position increase in any of the $17$ markets during $W_0$ account for $40.6\%$: $407$ of the $3{,}727$ such addresses that increase a position in a raised market after its change do so above $55\times$. The data begin on 10~May, so their earlier activity is unobserved. These shares are those of a few large addresses: five of the $407$ supply $70.3\%$ of that volume, and the ten largest addresses of any kind supply $62.9\%$ of all volume above $55\times$. Without those ten, $H$ wallets supply $56.4\%$ and new addresses $36.0\%$, and $H$ supplies $88.1\%$ among addresses with a $W_0$ record; without the five largest new addresses the share of new addresses is $16.9\%$. Addresses without a $W_0$ increase supply $27.1\%$ of post-change increase volume in the raised markets, and $25.8\%$ of the volume of all records there"),
    ('R3-1', r"$407$ addresses with no increase in $W_0$; address turnover, not a measure of relabeling",
     r"$407$ addresses above $55\times$ with no increase in $W_0$, five of which supply $70\%$ of their volume; not a measure of relabeling"),
    ('R3-10', r"Address records are informative here because no rule depended on them; by that proposition their value would erode if one did.",
     r"No rule depended on address records in this episode, so the study is silent on what such records would be worth if one did."),
    ('R3-7', r"and the change in mean leverage with $R^2 = 0.548$.",
     r"and the change in mean leverage with $R^2 = 0.548$. Adding the market's $W_0$ share of cohort $H$ does not improve these fits ($0.975$ and $0.452$; for the later share above $55\times$, $0.392$ against $0.394$ for the dosage alone, and $0.408$ with the share of addresses at $45\times$ or more), and the market-level features lower them ($0.972$, $0.455$ and $0.331$)."),
    ('R3-6', r"The paired experiment is in \nolinkurl{paired.py}. In the GMX replication, prediction scores for identical design rows within a fitted fold are computed once per distinct row. This prevents numerical noise from ranking tied observations. The market-only control consequently has within-market area $0.5$ when both outcomes occur. Pooled ranks can still reflect composition. Leverage prediction does not identify a feedback kernel or the effect of changing a leverage limit.",
     r"The paired experiment is \nolinkurl{validation/paper1/decision_revision/paired.py} with its output \nolinkurl{paired.txt}."),
    ('R3-6', r"and cannot rank two wallets in the same market.", r"and cannot rank two wallets in the same market; its AUROC of $0.551$ falls to $0.517$ in the $14$ raised markets alone and to $0.476$ when each market is held out in turn. Scores of pairs with identical predictors are computed once per fold, so rounding does not rank ties. Within one market and fold the market-level model gives every pair the same score; pooled over the folds its within-market AUROC is $0.458$, below one half only because the score changes across folds, and it is $0.5$ when a whole market is held out. Predicting leverage identifies neither a feedback kernel nor the effect of a leverage limit."),
    ('R3-2', r"The study leaves the registered tests of Table~\ref{tab:prespec} untouched, including the on-chain illustration that was not run and the two prospective windows that have not opened.",
     r"The study uses no data of any test in Table~\ref{tab:prespec}. As of 12~December 2026 the two registered prospective designs have no computed statistic (their opening counters stand at zero), and the unregistered dYdX illustration was not run."),
    ('R3-2', r"The Status column was added on 4~December 2026,",
     r"The Status column was added on 4~December 2026 and is current as of 12~December 2026: the first date on which the Hyperliquid tests may be opened, 10~December, has passed, and they have not been opened;"),
    ('R6-11', r"\paragraph{What the study does not show.}", r"Table~\ref{tab:gmx_natural_exp} summarizes the study." + '\n\n' + r"\paragraph{What the study does not show.}"),
]


def _apply(s, edits, anon, where):
    for e in edits:
        who, old, new = e[:3]
        n = e[3] if len(e) > 3 else 1
        if len(e) > 4 and anon:
            continue
        s = sub(s, old, new, f'{where} {who}', n)
    return s


def _row_after(s, head, row, who):
    """Insert a table row after the (single-line) row that starts with head."""
    i = s.index(head)
    j = s.index('\\\\\n', i) + 3
    STATS[who] = STATS.get(who, 0) + 1
    return s[:j] + row + '\n' + s[j:]


def _key(item):
    t = re.sub(r'\\[`\'"^~=.vcHuk]\{?([A-Za-z])\}?', r'\1', item)
    return re.sub(r'[^a-z ]', '', re.split(r'[,.]', t)[0].lower())


def _main_items(s):
    """Move the works cited only in the moved text to the supplement's list; add the two new ones."""
    i = s.index(r'\section*{References}')
    a = s.index(r'\item ', i)
    b = s.index(r'\end{list}', a)
    items = [x.strip() for x in s[a:b].split(r'\item ') if x.strip()]
    out = [x for x in items if x.startswith(TO_SUPP_LIST)]
    if len(out) != len(TO_SUPP_LIST):
        raise SystemExit(f'round15_1212 [references]: moved {len(out)} of {len(TO_SUPP_LIST)}')
    items = [x for x in items if x not in out]
    for new in NEW_MAIN_ITEMS:
        k = next((j for j, x in enumerate(items) if _key(x) > _key(new)), len(items))
        items.insert(k, new)
    return s[:a] + '\n\n'.join(r'\item ' + x for x in items) + '\n\n' + s[b:], out


def _main(s, anon):
    s = _apply(s, MAIN, anon, 'main')
    s = _apply(s, MOVED, anon, 'moved')
    # the value of a record: Section 7.9
    i = s.index(r'\textbf{Verification note.}')
    j = s.index('\n', i)
    s = s[:j] + '\n\n' + IDEA_RATE + s[j:]
    i, j = between(s, r'\subsection{When is a class record worth its fee?}\label{sec:fee}', r'\subsection{What is at stake', 'fee')
    s = s[:i] + s[j:]
    s = sub(s, r'\section{Magnitudes}\label{sec:magnitudes}', FEE + '\n\n' + r'\section{Magnitudes}\label{sec:magnitudes}', 'fee')
    i, j = between(s, r'\paragraph{Reading the empirical comparisons.}', r'\subsection{Taiwan Stock Exchange', 'reading')
    s = s[:i] + s[j:]
    # the market evidence
    i, j = between(s, r'\subsection{Taiwan Stock Exchange tagged flows', r'\section{Machine-checked verification}', 'evidence')
    ev = s[i:j]
    ti, tj = between(ev, 'To gauge the barrier in an actual exchange dataset', r'\subsection{Class reports and supervisory episodes}', 'Taiwan')
    taiwan = ev[ti:tj].strip()
    bi, bj = between(ev, r'\textbf{Class reports.}', r'\paragraph{Economic takeaway.}', 'class reports')
    beyond = ev[bi:bj].strip()
    status = ev[ev.index(r'\paragraph{Evidence status.}'):].strip()
    fi, fj = between(taiwan, r'\footnote{\label{fn:persist}', '\n', 'footnote')
    note = taiwan[fi:fj].rstrip()
    taiwan = taiwan[:fi] + r' Footnote~\ref{fn:persist} of the main text discusses the filter.' + taiwan[fj:]
    xi, xj = between(taiwan, r'\begin{table}[!htbp]', r'\end{table}', 'table')
    table = taiwan[xi:xj + len(r'\end{table}')]
    taiwan = taiwan[:xi] + taiwan[xj + len(r'\end{table}'):].lstrip()
    table = sub(table, '(first and fourth qualifications below)', r'(first and fourth qualifications in Section~\ref{S-sec:evidence_taiwan})', 'table')
    status = sub(status, r'\label{sec:gmx_natural_exp}', '', 'label')
    s = s[:i] + SUMMARY.replace('@@FN@@', note).replace('@@TABLE@@', table) + '\n' + s[j:]
    # Section 9: the table of scope goes to the supplement
    i, j = between(s, r'\section{Machine-checked verification}\label{sec:lean_verification}', r'\section{Scope and conclusion}', 'Lean')
    old = s[i:j]
    xi, xj = between(old, r'\begin{table}[!t]', r'\end{table}', 'scope table')
    scope = old[xi:xj + len(r'\end{table}')]
    audit = old[old.index(r'An audit file fails to compile'):old.index(r'\begin{table}[!t]')].strip()
    open_steps = old[old.index(r'\paragraph{What is not machine-checked.}'):].strip()
    s = s[:i] + LEAN_SHORT + '\n' + s[j:]
    i, j = between(s, r'\textbf{Empirical scope and roadmap.}', '\n', 'roadmap')
    s = s[:i] + ROADMAP + s[j:]
    s, moved_refs = _main_items(s)
    _MOVED[anon] = {'taiwan': taiwan, 'beyond': beyond, 'status': status, 'scope': scope, 'audit': audit, 'open': open_steps,
                    'refs': moved_refs}
    return s


def _bibitem(item):
    name = re.split(r',', item)[0]
    year = re.search(r'\b(?:19|20)\d\d\b', item).group(0)
    many = len(re.findall(r', [A-Z][^,]*?\.(?:-?[A-Z]\.)*', item[:item.index(year)]))
    second = re.match(r"[^,]*, (?:[A-Z]\.-?)+, ([A-Z][A-Za-z']+), (?:[A-Z]\.-?)+, (?:19|20)\d\d", item)
    label = name if many == 1 else f'{name} and {second.group(1)}' if second else f'{name} et~al.'
    return rf'\bibitem[{label}({year})]{{{_key(item).replace(" ", "")}{year}}} {item}'


def _supplement(s, anon):
    s = _apply(s, SUPP, anon, 'supplement')
    s = _row_after(s, r'Cor.~\ref{T-n:decisionloss} &', FEE_ROW_SUPP, 'claims row')
    m = _MOVED[anon]
    text = (
        r'\section{The market evidence in full}\label{sec:evidence}' + '\n\n'
        r'Main Section~\ref{M-sec:taiwan} summarizes the exercises of this section. None of them tests a theorem, and no dataset in '
        r'them contains a pricing error against a measured fundamental together with the flows of identified classes. The '
        r'estimates are in Main Table~\ref{M-tab:taiwan}.' + '\n\n' + EVIDENCE_START + '\n'
        r'\subsection{Taiwan Stock Exchange tagged flows: calibration and information ratio}\label{sec:evidence_taiwan}' + '\n\n'
        + to_supplement(m['taiwan']) + '\n\n'
        r'\subsection{Class reports and supervisory episodes}\label{sec:evidence_beyond}' + '\n\n' + to_supplement(m['beyond'])
        + '\n\n% status\n' + to_supplement(m['status']) + '\n' + EVIDENCE_END + '\n\n')
    s = sub(s, r'\pdfbookmark[1]{References}{supprefs}', text + r'\pdfbookmark[1]{References}{supprefs}', 'evidence')
    i = s.index(r'\begin{thebibliography}')
    a, b = s.index(r'\bibitem', i), s.index(r'\end{thebibliography}', i)
    items = [x.strip() for x in re.split(r'(?=\\bibitem)', s[a:b]) if x.strip()]
    poly = ("Polyanskiy, Y., Wu, Y., 2021. Dualizing Le Cam's method for functional estimation, with applications to estimating "
            "the unseens. Working paper, arXiv:1902.05616.")
    body = [x[x.index('} ') + 2:] for x in items]
    for new in m['refs'] + [poly]:
        k = next((j for j, x in enumerate(body) if _key(x) > _key(new)), len(body))
        body.insert(k, new)
        items.insert(k, _bibitem(new) if new is not poly else r'\bibitem[Polyanskiy and Wu(2021)]{polyanskiy2021} ' + new)
    s = s[:a] + '\n'.join(items) + '\n' + s[b:]
    # scope of the Lean files: before the claims register
    head = r'\section{Machine-checked declarations}\label{app:verification}'
    scope = to_supplement(m['scope']).replace(r'\begin{table}[!t]', r'\begin{table}[!htbp]')
    row = r'Main Thm.~\ref{M-n:instruments} &' if r'Main Thm.~\ref{M-n:instruments} &' in scope else r'Thm.~\ref{M-n:instruments} &'
    scope = sub(scope, row, r'Prop.~\ref{M-n:fee} & Three inequalities on real numbers used in its proof & The proposition itself; the testing bound is a hypothesis of the Lean inequalities\\' + '\n' + row, 'scope row')

    def own(t):
        return to_supplement(t).replace(r'Main Table~\ref{M-tab:lean_scope}', r'Table~\ref{tab:lean_scope}')
    s = sub(s, head, head + '\n\n' + scope + '\n\n' + own(m['audit']) + '\n\n' + own(m['open']) + '\n', 'scope')
    return s


def apply(stem):
    path = HERE / (stem + '.tex')
    s = path.read_text()
    anon = stem.endswith('_anon')
    if 'JEDC_main' in stem:
        s = _main(s, anon)
    elif 'supplement' in stem:
        s = _supplement(s, anon)
    elif 'Technical' in stem:
        s = _apply(s, TECH, anon, 'appendix')
        k = s.index(r'\label{tab:claims_full}')
        s = s[:k] + _row_after(s[k:], r'Cor.~\ref{n:decisionloss} &', FEE_ROW_TECH, 'claims row')
        k = s.index(r'\label{tab:newlean}')
        e = s.index(r'\bottomrule', k)
        s = s[:e] + NEWLEAN_ROWS + '\n' + s[e:]
        e = s.index(r'\bottomrule', s.index(r'\label{tab:scripts}'))
        s = s[:e] + SCRIPT_ROWS + s[e:]
    path.write_text(s)


def evidence(supp):
    """The moved text in main-text form: (Taiwan and class reports, status and on-chain description)."""
    t = supp[supp.index(EVIDENCE_START) + len(EVIDENCE_START):supp.index(EVIDENCE_END)]
    a, b = t.split('\n% status\n')
    return from_supplement(a), from_supplement(b)


def main_for_checks(anon=False):
    """The main text with the moved text in its old place (round 15), for checks written for the old layout."""
    tail = '_anon' if anon else ''
    s = (HERE / f'Paper1_JEDC_main{tail}.tex').read_text()
    supp = (HERE / f'Paper1_JEDC_online_supplement{tail}.tex').read_text()
    a, b = evidence(supp)
    import plan16_1212
    if plan16_1212.STRATEGY_START in supp:  # main Sections 7.7 and 7.8 until 12 December 2026
        s = plan16_1212.with_moved(s, supp)
    i = s.index(r'\paragraph{Economic takeaway.}', s.index(r'\label{sec:taiwan}'))
    j = s.index(r'\section{Machine-checked verification}')
    return s[:i] + a + '\n\n' + s[i:j] + b + '\n\n' + s[j:]


def evidence_text():
    """The moved text of the named supplement in main-text form, as one string that ends with EVIDENCE_END."""
    return '\n\n'.join(evidence((HERE / 'Paper1_JEDC_online_supplement.tex').read_text())) + '\n' + EVIDENCE_END
