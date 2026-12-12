"""Final Paper 1 pass after construction of named and anonymous source files."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
TITLE = 'When Can Prices Guide Trading Restrictions?'
OLD = 'Prices Reveal How Much, Not Who'


def once(s, x, y):
    if s.count(x) != 1:
        raise ValueError(f'Expected one occurrence of {x[:80]!r}, found {s.count(x)}')
    return s.replace(x, y)


def paragraph(s, prefix, replacement):
    i = s.index(prefix)
    return once(s, s[i:s.index('\n', i)], replacement)


ABSTRACT = r"""Can a supervisor evaluate a market-wide restriction from the same history that leaves a targeted halt unresolved? In a market where algorithmic orders respond to filtered pricing errors, prices reflect an aggregate response kernel. Distinct populations can produce nearly identical price histories yet fall on opposite sides of a prudential ceiling after a halt. With known persistence, impact and a memory bound, a stationary pricing-error record evaluates a uniform cut at a rate independent of group spacing. Evaluating a targeted halt can require order $(\Delta\eta)^{-(4K-2)}$ observations for $K$ groups clustered within half-width $\Delta\eta$. Verified records can change the preferred action when removing feedback has different costs across classes. We derive the largest fee justified by the resulting reduction in decision loss and give a case in which even perfect information has zero value. When competitive dealers reprice inventory, the effect of a cut depends on the equilibrium branch. On the principal branch with known dealer primitives, raw prices suffice asymptotically, although the finite-sample penalty can be large. In one numerical example raw returns carry thousands of times less information than pricing errors about the relevant lag series."""

DECISION = r"""\subsection{When is a class record worth its fee?}\label{sec:fee}
An exchange chooses between a common throttle $U$ and a halt $H$ of a designated class. The exchange can implement either instruction. In Figure~\ref{fig:intervention} the higher-memory class also has the largest activity in both states. Its identity is supplied to the exchange in advance. Without this mapping, permuting the account names leaves the price experiment unchanged and can change the effect of halting a named account. Even exact knowledge of the merged kernel cannot supply that mapping.

Let $g_{ij}=\kappa q_{ij}$ be the feedback of class $j$ in market $i$, let $c_j$ be its opportunity cost per unit removed, and let $z_j(A)$ be the fraction removed by action $A$. For example, the lost liquidity service of a desk can make its $c_j$ high. With a breach penalty $B$, define
\[
 L_i(A)=\sum_j c_j g_{ij} z_j(A)+B\,\mathbf{1}\{S_i-\sum_j g_{ij}z_j(A)>\bar s\}.
\]
This is a supervisory loss in a fixed-impact model. It excludes transfers and general equilibrium welfare effects. Consider two available records: a price experiment $P$ and a verified experiment $V$. The fee $F\ge0$ is the incremental cost of the latter, including access, verification and delay. If both records are available together, use their joint law for $V$. The comparison concerns supplied records. Generating them by trading would require a separate cost calculation.

\begin{theorem}[Net value of disclosure under a ceiling]\label{n:fee}
Suppose the two markets have equal prior probability, $b=L_0(H)-L_0(U)>0$ and $c=L_1(U)-L_1(H)>0$. For record $E$, let $f_{iE}$ denote its density in market $i$ relative to any common dominating measure. Define
\[
 R_E=\tfrac12\int\min\{b f_{0E},c f_{1E}\},\qquad m=\min(b,c).
\]
Acquiring $V$ strictly reduces expected loss exactly when $F<R_P-R_V$. A sufficient condition is
\[
 F+R_V<\tfrac m2(1-\mathrm{TV}(P_0,P_1)).
\]
A fee at least $m/2$ rules out strict improvement. If one action weakly minimizes loss in both states, the gross value of information is zero.
\end{theorem}
\begin{proof}
Subtract the statewise minimum loss. The two conditional contributions to integrated regret, before the prior factor, are $b f_{0E}$ for $H$ and $c f_{1E}$ for $U$. Pointwise minimization gives $R_E$, including at ties. Randomization forms a convex combination. The integral of the smaller density is $1-\mathrm{TV}$, giving the lower bound. Ignoring the record and choosing the better constant action gives the upper bound $m/2$. Add the fee once. A common optimal action incurs no regret under either experiment.
\end{proof}

\paragraph{What drives the switch.}
Under mandatory compliance, equal costs per unit and an available uniform cut calibrated exactly to the ceiling, no compliant halt can remove less than $S_i-\bar s$ (Corollary~\ref{T-cor:robustuniform}). This gives a zero-value case when that cut is known and feasible in both markets, for example when both have the same total feedback. For heterogeneous costs in market~1, the compliant halt beats an exactly calibrated cut if $c_H/\bar c<(S_1-\bar s)/g_{1H}$, where $\bar c$ is the feedback-weighted mean cost. With the Figure~\ref{fig:intervention} inputs the threshold is $0.8096$. For its fixed throttle retaining one third, the corresponding threshold is $0.8620$. The two policies use different amounts of information.

\paragraph{An illustrative purchase decision.}
Use the fixed one-third throttle, $B=0.10$, and unit costs $1$ and $0.40$ in increasing memory order. These costs are illustrative. The $(U,H)$ losses are $(0.09133,0.14245)$ and $(0.07168,0.06207)$. Take two independent observations of each candidate signal in the Gaussian design of Supplement Section~\ref{S-app:revisiondecision}, comparing the two price responses with two class reports. If $d>0$ is the joint standardized separation, the whitened projection has means $\mp d/2$ and unit variance. The log likelihood ratio is $d$ times the projection, so the cutoff is $t=\log(b/c)/d$ and
\[
 R_E=\tfrac12\{b\Phi(-t-d/2)+c\Phi(t-d/2)\}.
\]
Price and class regrets are $0.004807$ and $0.000790$. An extra fee of $0.002$ pays, whereas $0.005$ exceeds the break-even fee of $0.004017$. With both unit costs equal to one and the same breach penalty, the uniform action wins in both markets. The value depends on the opportunity costs and the action set, even with the same statistical experiment. The example assumes a credible class assignment. Section~\ref{T-app:enforcement} studies incentives to change it."""

BAND = r"""\paragraph{When persistence is uncertain.}
Suppose simultaneous intervals $[S_L,S_U]$ and $[a_L,a_U]$ cover the budget and persistence with probability at least $1-\alpha$. With fixed impact the post-cut interval is
\[
 [\,\theta S_L+(1-\theta)a_L,\ \theta S_U+(1-\theta)a_U\,].
\]
Both coefficients are nonnegative, so certify compliance if its upper end is at most $\bar s$, declare a breach if its lower end exceeds $\bar s$, and abstain otherwise. The probability of an incorrect declaration is at most $\alpha$, even for a data-dependent $\theta\in[0,1]$, since the same event covers every cut. One may combine Theorem~\ref{n:passiveupper}(i) with an external persistence interval by adding the two error probabilities. This requires a valid estimate of $S$ under the available primitives. At the population level, allowing a zero-memory trader leaves an interval even with unlimited data (Proposition~\ref{T-prop:primitives}). In equilibrium use the branch-specific bounds there, since the affine formula holds only at fixed impact."""

LITERATURE = r"""\paragraph{Which step is economic?}
Batenkov, Goldman and Yomdin (2021, Theorem~2.10) quantify the amplification of amplitude errors for clustered sources in band-limited Fourier observations. Polyanskiy and Wu (2021, Theorem~1) relate estimation of affine functionals to a statistical modulus in a convex experiment. Grabovsky and Hovsepyan (2020, Theorem~2.1) obtain a power law for continuation in an annulus. Here one observes a dependent record generated by the traders and the dealer. The policy changes the point at which the response must be evaluated. Theorems~\ref{n:separation} and~\ref{n:exactrate} tie the information available in that record to a ceiling decision and to a moving equilibrium root. Theorem~\ref{n:fee} then measures the economic value of resolving the decision using an explicit loss. The binary decision calculation itself uses the classical Bayes rule."""


def main(s):
    s = paragraph(s, 'A supervisor can measure how strongly', ABSTRACT)
    s = paragraph(s, 'A market supervisor can often measure', r"""An exchange suspects that algorithmic trading amplifies price movements. It can reduce every desk's feedback or stop a designated class. Which action meets a prudential ceiling, and when should the exchange pay for class records before acting? A history of pricing errors, measured against an observed fundamental such as net asset value, may answer the first question for a uniform cut even when the effect of a halt is unresolved. At fixed impact with known persistence a scalar budget suffices. When dealers reprice inventory the supervisor needs the shape of the aggregate response. A targeted action also requires an operational link between rules and accounts.""")
    s = once(s, r'\section{Model and notation}', LITERATURE + '\n\n' + r'\section{Model and notation}')
    s = once(s, 'The passive lower bounds hold for non-Gaussian news whose location KL divergence is quadratically bounded', 'For zero initial filters the hard-pair lower bound also holds for independent, identically distributed news with quadratically bounded location divergence')
    i = s.index('Composition is also invisible to price forecasting')
    s = paragraph(s, s[i:i+40], r"""Good average predictions are compatible with poor identification of the action. With common initial information and Gaussian news, divergence equals half the cumulative excess squared forecast error divided by innovation variance. The autoregressive benchmarks have separate pointwise and uniform log-loss guarantees under their respective initializations (Ing and Wei, 2005, and Theorems~\ref{T-n:dual}, \ref{T-n:irr} and~\ref{T-n:uniformlog}).""")
    s = once(s, ', and irrelevant to forecasting.', '.')
    s = once(s, r'with memories bounded away from a cutoff in $O(\Delta\eta)$ which covers', r'for a cutoff require $\min_i|r_i-r_{\rm cut}|\ge\nu\Delta\eta$, and in either decision require $|S_{\rm post}-\bar s|\ge\mu$, with fixed $\nu,\mu>0$. For sufficiently small margins these conditions cover')
    s = once(s, r'\subsection{The uniform cut in equilibrium}', BAND + '\n\n' + r'\subsection{The uniform cut in equilibrium}')
    s = once(s, r'Suppose the population $M_0$ meets', r'Suppose the finitely supported population $M_0$ meets')
    s = once(s, 'populations that are not finitely supported, the two-stage estimator,', 'the two-stage estimator,')
    s = once(s, 'Prices suffice in the limit (Theorem', r'Part~(ii) allows the number of groups to grow across sample sizes. It makes no lower-bound claim for a nonatomic base population. Prices suffice in the limit (Theorem')
    s = once(s, '(i)), but not in practice.', '(i)). Finite records can be much less informative.')
    s = once(s, 'Telling the two economies apart from a passive record requires', 'The asymptotic information scale for separating the two economies from a passive record ranges from')
    s = paragraph(s, r'$T = 1/(2I)$, with $I$ the asymptotic', r"""The last column is an asymptotic information scale $1/(2I)$ for directional divergence rate $I$. For both errors at most $1/4$, Pinsker's inequality requires finite-record divergence at least $1/2$. Convergence to $I$ alone gives no exact sample threshold. Proposition~\ref{T-prop:nearcritn} gives a separate finite bound.}""")
    s = once(s, r'Observations needed, $T$', r'Scale, $1/(2I)$')
    s = once(s, r'\subsection{What is at stake when feedback is large}', DECISION + '\n\n' + r'\subsection{What is at stake when feedback is large}')
    s = once(s, r'\subsection{Taiwan Stock Exchange tagged flows:', r"""\paragraph{Reading the empirical comparisons.}
The price and tag information minima below use different alternatives. With the same no-feedback alternative, the ratio is $216$ under common impact and $87$ with class-specific impacts (Supplement Table~\ref{S-tab:commonpair}). These comparisons ask about detecting feedback. The larger ratio below asks how well a common memory can mimic several memories. The data reject common impact, so the ranking by class is illustrative. The separate forecasting exercise leaves the underlying direction of causation unresolved.

\subsection{Taiwan Stock Exchange tagged flows:""")
    s = paragraph(s, r'\noindent Prices tell a supervisor how strongly', r"""\noindent A supervisor can learn the effect of a common restriction while a targeted decision remains unresolved. At fixed impact, this separation requires a credible measure of mispricing and a bound on persistence. In the dealer equilibrium, repricing moves the root that determines the cut's effect. The principal branch and the alternative branches can give opposite policy advice. Large information gains from verified flows justify paying for them only when the preferred action can change and the reduction in expected loss exceeds the fee. The empirical exercises show why those conditions need separate evidence. Neither a predictive gain nor a large ratio of fitted information rates establishes a welfare gain from a class halt.""")
    return s


def supplement(s):
    # Keep the first word clear of the summation glyph on the next line.
    s = once(s, r"(Theorem~\ref{thm:merged}). Since $r_i\ge\varepsilon", r"(Theorem~\ref{thm:merged}).\linebreak Since $r_i\ge\varepsilon")
    s = once(s, r'\centering\footnotesize'+'\n'+r'\caption{Closest known', r'\singlespacing\centering\footnotesize'+'\n'+r'\caption{Closest known')
    start = s.index(r'\begin{tabular}', s.index(r'\caption{Closest known'))
    header = s[start:s.index(r'\midrule', start) + len(r'\midrule')]
    split = s.index(r'\addlinespace' + '\nWith equilibrium impact,', start)
    s = (s[:split] + r'''\bottomrule
\end{tabular}
\end{table}

\begin{table}[!htbp]
\singlespacing\centering\footnotesize
\textbf{Table~\ref{tab:known} (continued)}\par\medskip
''' + header + s[split+len(r'\addlinespace'):])
    s = once(s, r'Gaussian innovations, the least favorable case: for any news law whose location divergence is quadratically bounded the passive orders are unchanged', r'Gaussian innovations. For independent news with quadratically bounded location divergence, the hard-pair lower bound extends to records started from zero')
    s = once(s, r'so every passive lower bound proved here for Gaussian news from such records holds for $f$ with the constant multiplied by $2\sigma^2C_f$', r'so if Gaussian divergence is at most $T I_*$ and a test requires divergence at least $d>0$, it requires $T\ge d/(2\sigma^2 C_f I_*)$ under $f$ for $I_*>0$')
    s = once(s, 'a fixed linear function of $x_1,', 'a fixed affine function of $x_1,')
    s = once(s, 'a quadratic form in the past,', 'a quadratic polynomial in the past,')
    s = once(s, 'for records from a common observed initial state it is obtained as follows (on paper).', r'for the extension take $x_0=0$ and all filters initially zero. A nonzero initial filter adds a population-dependent decaying term to the predictor, which moment matching alone need not cancel. We make no stationary non-Gaussian claim. With a stability margin $1-S\ge m>0$ and nonnegative feedback and persistence, the causal inverse has coefficient sum at most $1/m$ by the geometric series. Thus every zero-start variance is bounded by $\sigma^2/m^2$.')
    s = once(s, r'conditionally on the price path $x_0,\dots,x_T$', r'conditionally on the full stationary path $(x_s)_{s\in\mathbb Z}$ including the history determining the initial flow')
    s = once(s, 'For (c), fix the price path', 'For (c), fix the complete price path')
    k = s.index('\n',s.index('For (c), fix the complete'))
    s = s[:k] + r"""

\paragraph{A rule using only observed data.}
Compute $\widehat A_j$ and $\widehat D$ by replacing the lagged flow in $A_j$ and $\bar D_T$ with its reported value. On the same simultaneous event, $|\widehat A_j-A_j|\le\lambda_\eta$ and $|\widehat D-\bar D_T|\le2\lambda_\eta M_T$. Release only if $\widehat D\ne0$ and $|\widehat D|\ge6\lambda_\eta M_T$. Then $|\bar D_T|\ge|\widehat D|-2\lambda_\eta M_T>0$ and $|\bar D_T|\ge4\lambda_\eta M_T$. Use the first lower bound as the denominator in \eqref{eq:ivfinite}, replace $|A_j|$ by $|\widehat A_j|+\lambda_\eta$ and $1+r_i$ by $2$. Thus the probability of releasing an interval that misses either parameter is at most $\eta$, also after averaging over histories. This is a joint error bound. Conditioning on release can raise the error probability. The rule needs a valid reporting-noise variance bound.""" + s[k:]
    s = paragraph(s, '  Labels do not enter prices', r"""  Labels do not enter prices (Main Theorem~\ref{M-n:suff}). Symmetrizing any schedule weakly reduces both worst-permutation and average loss. A uniform schedule has identical loss under every permutation. Hence minimizing that common loss over the scalar retention $t\in[0,1]$ yields both a minimax policy and a Bayes policy under the uniform permutation prior. Symmetrization alone does not select $t$.""")
    s = once(s, 'strictly dominates every non-uniform policy', 'strictly reduces worst and average loss relative to each corresponding non-uniform policy')
    s = once(s, r'inner supremum is $B\sup_{[0, \bar r]}|g - p_c|$', r'inner supremum is $B\sup_{[0, \bar r]}|g - p_c|+\delta\|c\|_2$')
    s = once(s, 'on this collar, so the lengths', r'on this collar. The constants may be fixed before choosing $z\in K$ since $K$ is compact, its inner annular radius exceeds $R$, and its distance from the slit is positive. Thus $s/\min_K t$ is bounded strictly below one for all sufficiently large $n$, and the lengths')
    return s


EXTRA = r"""\paragraph{A matched comparison near a decision threshold.}
In a separate exploratory calculation we use the same four widths and sample sizes as above. We discard $2{,}000$ initial draws per record and compare three estimators on each of $800$ retained records. Write $S_{12}$ for the coefficient sum. The first two methods use this same estimate, substituting the true or fitted $a$ in the post-cut formula. The third uses both fitted parameters and the implied group budget. For each record we consider two hypothetical ceilings, $0.02$ below and above the true post-cut budget. We first classify every record, then defer if the estimate is within $0.02$ of the ceiling.
\begin{center}\small
\begin{tabular}{@{}lrrrrrrr@{}}
\toprule
& &\multicolumn{3}{c}{Lower ceiling}&\multicolumn{3}{c}{Higher ceiling}\\
\cmidrule(lr){3-5}\cmidrule(l){6-8}
Method & Large error & Wrong & Defer & Released wrong & Wrong & Defer & Released wrong\\
\midrule
$S_{12}$, true $a$ & 0 & 0 & 454 & 0 & 0 & 346 & 0\\
$S_{12}$, fitted $a$ &299 &265 &397 &131 &34 &272 &0\\
Joint fit &398 &109 &282 &26 &289 &299 &193\\
\bottomrule
\end{tabular}
\end{center}
Each entry counts records out of $800$. Large error means absolute budget error above $0.02$. Wrong counts mistakes before deferral. Released wrong counts errors among all draws that survive the screen, with the same denominator of $800$. With the coefficient sum held fixed, estimating persistence alone raises the count of large errors from zero to $299$. The joint fit makes more mistakes on the higher ceiling. The screen trades errors for deferrals, with no nominal confidence guarantee. These ceilings are chosen using simulation truth to stress the rule. They are unavailable to an actual supervisor.

\paragraph{A certificate for a computed principal root.}
For a given intervention let $F$ be the continuous equilibrium equation on its admissible domain, oriented to increase at the largest root. Suppose an event of probability at least $1-\alpha$ guarantees $\|\widehat F-F\|_\infty\le e$ on that domain, including every admissible point above a proposed bracket $[l,u]$. Require $\widehat F(l)<-e$, $\widehat F(u)>e$, $\widehat F>e$ everywhere above $u$, and a certified lower bound $F'\ge m>0$ throughout the bracket. Assume the whole bracket is admissible. The endpoint signs imply existence, the derivative implies uniqueness there, and the tail condition excludes any larger root. A numerical solution $\widehat D\in[l,u]$ with $|\widehat F(\widehat D)|\le\tau$ therefore satisfies
\[
 |\widehat D-D_*|\le(e+\tau)/m,\qquad
 |\widehat B(\widehat D)-B(D_*)|\le e_B+L(e+\tau)/m ,
\]
where $B$ is the true post-cut budget, $L$ bounds its Lipschitz constant there and $\|\widehat B-B\|_\infty\le e_B$ on the same event. The first inequality follows by the mean value theorem and the second by adding and subtracting $B(\widehat D)$. Add failure probabilities if the bands are separate. For data-selected actions require simultaneous bands over those actions. Defer if a certificate fails or the interval straddles the ceiling. Pointwise checks on a grid alone do not certify the tail. This argument is conditional on the bands and becomes uninformative at a fold.

\paragraph{Reproduction and verification scope.}
The paired experiment is in \nolinkurl{paired.py}. In the GMX replication, prediction scores for identical design rows within a fitted fold are computed once per distinct row. This prevents numerical noise from ranking tied observations. The market-only control consequently has within-market area $0.5$ when both outcomes occur. Pooled ranks can still reflect composition. Leverage prediction does not identify a feedback kernel or the effect of changing a leverage limit. The accompanying Lean additions address scalar risk comparisons, interval propagation and the determinant guard. The likelihood integration, branch certificate, numerical implementation and empirical assumptions require separate checks.

"""


def apply(stem):
    path = HERE / (stem + '.tex')
    s = path.read_text()
    if 'JEDC_main' in stem:
        s = main(s)
    elif 'supplement' in stem:
        s = supplement(s)
    elif 'Technical' in stem:
        marker = r'\pdfbookmark[1]{References}{techrefs}'
        s = once(s, marker, EXTRA + marker)
    s = s.replace(OLD + r':\\[4pt]' + '\n' + r'  Trading Algorithms and the Limits\\[4pt]' + '\n  of Price-Based Supervision', r'When Can Prices Guide\\[4pt]Trading Restrictions?')
    for sep in (r':\\ ', ': '):
        s = s.replace(OLD + sep + 'Trading Algorithms and the Limits of Price-Based Supervision', TITLE)
    for fmt in (r'\small ', r'\small\scshape '):
        s = s.replace(fmt+OLD+'}', fmt+'Trading Restrictions}')
    path.write_text(s.replace(OLD, TITLE))
