"""Stages 2 and 4 of the master revision plan (29 November 2026), main text.

Stage 2: abstract on the three pillars (no Taiwan caveats); a summary-of-results table in Section 1;
"What is new" about 30% shorter; the relabeling proposition and the crowding / endogenous-supervisor /
record-choice results stated formally in Section 6 (proofs stay in the supplement, where the full
statements are); a remark on the confidence factor in Theorem 5.2.
Stage 4: what the upper bounds assume (observed x_t, known primitives) and how a basis proxy enters;
mispricing versus raw-return feedback squared with the desks of Lemma S1.1; the timescale of additive
aggregation; Theorem 6.3 as a short-run statement.
Every restated result says where it is proved; nothing new is claimed as proved.
"""
import final_cut_1127 as F

rep = F.rep

ABSTRACT = (
    r"Prices reveal how much feedback trading a market carries but not who carries it. In a linear market, and in a "
    r"stationary equilibrium with inventory-averse dealers, every public outcome depends on the population of trading "
    r"algorithms only through one aggregate, its feedback kernel. This yields a supervisory separation. One passive record "
    r"of pricing errors tells a supervisor whether a uniform cut in feedback trading keeps the market below a stability "
    r"ceiling, at a rate that does not depend on how similar the traders are; when dealer impact responds, the cut lowers "
    r"feedback on the principal equilibrium and can raise it on a lower one. Whether halting one class does the same can "
    r"take of order $(\Delta\eta)^{-(4K-2)}$ observations for $K$ classes whose memories lie within $\Delta\eta$, even near "
    r"instability. Verified class records remove this penalty before a halt, and a pilot removes it after. Tags have "
    r"strategic limits: relabeling erodes their value, and untagged surveillance provokes crowding that drives the "
    r"supervisor's information to zero, which favors owner-linked audit trails.")

SUMMARY_TABLE = r"""
\begin{table}[t]
\centering\small
\caption{Summary of the main results. Rates are numbers of observations for fixed accuracy and confidence, for $K$ groups whose memory rates lie within $\Delta\eta$.}\label{tab:summary}
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{2.9cm}>{\raggedright\arraybackslash}p{2.6cm}>{\raggedright\arraybackslash}p{4.0cm}>{\raggedright\arraybackslash}p{4.3cm}@{}}
\toprule
Policy or question & Identifying object & One passive price record & Class tags or a pilot \\
\midrule
Uniform cut, fixed impact & budget $S$ & near-parametric, free of the spacing (Theorems~\ref{n:passiveupper}(i), \ref{n:separation}(i)) & not needed \\
Uniform cut, dealer equilibrium & pre-cut reduced form & $(\log T)\,T^{-\gamma/2}$, free of the spacing (Theorem~\ref{n:eqcut}(iv)) & not needed \\
Halt of one class & class weights and memories & $(\Delta\eta)^{-(4K-2)}$ (Theorem~\ref{n:separation}(ii), Proposition~\ref{n:target}) & weights free of the spacing with verified tags (Theorem~\ref{n:separation}(iv)); the effect, near-parametric from a pilot (Theorem~\ref{n:pilot}(ii)) \\
Composition & merged measure $M$ & $(\Delta\eta)^{-(4K-2)}$ (Theorem~\ref{n:cost}) & memories still $(\Delta\eta)^{-2}$ with tags (Theorem~\ref{n:separation}(iv)) \\
Tags under relabeling & owner linkage & --- & tag value $\to 0$ as the routing cost $\gamma \to 0$ (Proposition~\ref{n:relabelmain}) \\
Untagged surveillance & --- & information $\to 0$ as the record grows, under crowding (Theorem~\ref{n:crowding}) & a verified tag stops crowding (Theorem~\ref{n:crowding}(v)) \\
\bottomrule
\end{tabular}
\end{table}
"""

WHATSNEW_OLD_START = r"\textbf{What is new, and what is not.}"
WHATSNEW_NEW = (
    r"\textbf{What is new, and what is not.} The rate $\Delta^{-(4K-2)}$ is the known minimax rate for finite mixtures with "
    r"near-colliding components (Heinrich and Kahn, 2018; Wu and Yang, 2020) and for super-resolution of point sources "
    r"(Batenkov et al., 2021), and the modulus characterization of linear functionals builds on Donoho (1994); we do not "
    r"claim those results. Three statistical results adapt known tools to the closed loop. Theorem~\ref{n:passiveupper} "
    r"feeds a long autoregression (Berk, 1974) into Prony's method, as single-path estimates of autoregressive-coefficient "
    r"distributions (Leipus et al., 2006; Celov et al., 2010) and single-trajectory system identification (Simchowitz et "
    r"al., 2018; Oymak and Ozay, 2019; Sarkar et al., 2021) do; here the autoregressive coefficients are the kernel taps, "
    r"and their error does not depend on the spacing. Proposition~\ref{S-prop:nearcrit} is a near-unit-root statement in "
    r"the spirit of Chan and Wei (1988) and Sims et al.\ (1990). Theorem~\ref{n:pilot} is a corollary of "
    r"Theorem~\ref{n:cost}(iii). That market-wide policies need only a reduced-form aggregate while targeted ones need "
    r"structure is Marschak's maxim (Marschak, 1953; Chetty, 2009). What we add is the informational price of that "
    r"structure in a feedback market and its equilibrium form: kernel sufficiency survives inventory-equilibrium pricing; "
    r"there a market-wide cut needs more than the aggregate budget but is still learned without the spacing penalty "
    r"(Theorem~\ref{n:eqcut}); and tags have strategic limits.")

LIMITS_OLD_TAIL = (r"A longer price record therefore does not substitute for an owner-linked one: against a group that best-responds to a "
                   r"one-sided test, the price record's value is at most of order $N^{-1/2}$, and at most of order $N^{-1/6}$ against a "
                   r"two-sided test (Theorem~\ref{S-n:recordvalue}).")
LIMITS_NEW_TAIL = (r"If the supervisor also chooses how hard to monitor, committing to a level makes monitoring unprofitable, and "
                   r"without commitment monitoring must be randomized. A longer price record therefore does not substitute for an "
                   r"owner-linked one: its value stays below that of the owner-linked record at every length "
                   r"(Theorem~\ref{n:crowding}).")

STRATEGIC_OLD_START = r"Tags act on strategic traders, and two responses limit them."
STRATEGIC_OLD_END = r"(Theorem~\ref{S-n:recordvalue})."
STRATEGIC_NEW = r"""Tags act on strategic traders, and two responses limit them. The first is relabeling. Proposition~\ref{n:relabelmain} restates parts of Proposition~\ref{S-n:relabel}, which also gives the optimal policies in closed form.

\begin{proposition}[Disclosure when labels can be gamed]\label{n:relabelmain}
In one supervisory cycle a share $\chi \in (0, 1)$ of feedback activity belongs to a harmful class $\mathcal{H}$ and $1 - \chi$ to a benign class $\mathcal{B}$, with net social values $n_{\mathcal{H}} < 0 < n_{\mathcal{B}}$ per retained unit and a private gain $b_{\mathcal{H}} > 0$ per retained unit for $\mathcal{H}$ traders. Without tags the supervisor chooses a uniform retention $\theta \in [0, 1]$. With class tags it sets retentions $\theta_{\mathcal{H}} \le \theta_{\mathcal{B}}$ by label, and $\mathcal{H}$ traders may route a share $z \in [0, 1]$ of their activity through $\mathcal{B}$ accounts at cost $\gamma z^2/2$ ($\gamma > 0$); an owner-linked audit trail prevents routing. Let $V_C(\gamma)$ be the welfare gain of class tags over the uniform cut and $V_A = (1 - \chi) n_{\mathcal{B}} - \max\{0, \chi n_{\mathcal{H}} + (1 - \chi) n_{\mathcal{B}}\}$ that of the audit trail, before fixed costs.
\begin{enumerate}
  \item[(i)] \emph{Hiding.} $\mathcal{H}$ traders route $z^* = \min\{1, b_{\mathcal{H}}(\theta_{\mathcal{B}} - \theta_{\mathcal{H}})/\gamma\}$, and at the optimal policy the hiding share lies strictly in $(0, 1)$.
  \item[(ii)] \emph{Tag value.} $V_C$ is continuous and strictly increasing in $\gamma$, with $V_C(\gamma) \to 0$ as $\gamma \to 0$, $V_C(\gamma) \to V_A$ as $\gamma \to \infty$, and $V_C(\gamma) < V_A$ for every $\gamma > 0$.
  \item[(iii)] \emph{Record choice.} With fixed costs $F_C \le F_A$, the audit trail strictly dominates class tags exactly when $F_A - F_C < V_A - V_C(\gamma)$; at zero incremental cost it dominates for every finite $\gamma > 0$.
\end{enumerate}
\end{proposition}

The second response is crowding. Theorem~\ref{n:crowding} collects Theorems~\ref{S-n:paradox} and~\ref{S-n:recordvalue} and Proposition~\ref{S-prop:endogenous_supervisor}, where the constants and the full hypotheses are stated and proved.

\begin{theorem}[Crowding against untagged surveillance]\label{n:crowding}
An untagged group chooses the distance $\delta \in [0, \delta_0]$ between its memory rate and its neighbor's at distortion cost $k(\delta_0 - \delta)^2$. From $N$ observations the supervisor tests, at level $\alpha \in (0, 1/2)$, the null that the two groups merge; a rejection costs the group $L > 0$. The divergence from the economy at distance $\delta$ to the closest null economy is $J = cN\delta^n$ with $c > 0$ and $n > 2$ ($n = 4$ in the benchmark), and the test's power depends on the alternative only through $J$.
\begin{enumerate}
  \item[(i)] \emph{Hiding is never complete.} The group's optimal distance $\delta^*$ is positive.
  \item[(ii)] \emph{A good test forces crowding.} If power exceeds $\alpha$ by at least $\beta \min\{\sqrt{J}, \sqrt{\bar J}\}$ and the stakes are high ($L\beta\sqrt{\bar J} > k\delta_0^2$), then $(\delta^*)^{n-2} \le 4k^2\delta_0^2/(L^2\beta^2 cN)$ for every $N$. For large $N$ the supervisor's information $J^* = cN(\delta^*)^n$ falls like $N^{-2/(n-2)}$ ($N^{-1}$ in the benchmark) and detection falls to $\alpha$. A two-sided test, whose power rises linearly in $J$, slows crowding to $\delta^* \asymp N^{-1/(n-1)}$.
  \item[(iii)] \emph{An optimizing supervisor.} If the supervisor chooses its monitoring level at a positive cost and commits to it first, then under high stakes its net payoff from monitoring is negative for large $N$ and it does not monitor. If it moves at the same time as the group and detection is worth more than its cost, no pure-strategy equilibrium exists for large $N$, and monitoring is randomized.
  \item[(iv)] \emph{Price records do not substitute for owner-linked ones.} Against the test of~(ii), the gain of any policy based on $N$ price observations stays strictly below the value $V^*$ of an owner-linked record at every $N$, and is at most of order $N^{-1/2}$ in the benchmark ($N^{-1/6}$ against a two-sided test). An owner-linked record that costs less than $V^*$ is strictly better once $N$ is large.
  \item[(v)] \emph{Tags.} Under a verified class tag whose inquiry probability does not depend on $\delta$, the group does not crowd: $\delta^* = \delta_0$.
\end{enumerate}
\end{theorem}

Part~(ii) is the group's best response to a fixed test, not an equilibrium with an optimizing supervisor; part~(iii) lets the supervisor optimize. The payoffs in both games rest on the inventory equilibrium and on a Kalman-filtering desk (Lemma~\ref{S-lem:payoffs})."""

STAGE4_REPS = [
    # timescale of the model
    (r"Dollar units make CARA-normal linear demand exact for long and short positions; Section~\ref{sec:taiwan} uses log prices $\log P_t$.",
     r"Dollar units make CARA-normal linear demand exact for long and short positions; Section~\ref{sec:taiwan} uses log prices $\log P_t$. A period is long enough for orders to aggregate additively: minutes to days, the horizon of batch rebalancing and of daily institutional flows. At the sub-millisecond horizon of a continuous book, racing and cancellation break additive aggregation (Section~\ref{S-sec:latency_batch})."),
    # what the upper bounds assume
    (r"The positive results, identification and the upper bounds, assume that the pricing error is observed.",
     r"The positive results, identification and the upper bounds, assume that the pricing error is observed: Theorems~\ref{n:passiveupper}, \ref{n:separation}(i) and~\ref{n:eqcut}(iv) use a record of $x_t$ itself, not of $p_t$, and take $(a, \kappa)$, or in Theorem~\ref{n:eqcut} the dealer primitives, as known. A supervisor who sees only raw returns $\Delta p_t = \Delta F_t + \Delta x_t$ needs an observable proxy for $x_t$, such as an exchange-traded fund's deviation from its net asset value or a futures--spot basis, or a state-space model with known fundamental variance; we do not prove the upper bounds for that case. If the dealer primitives are estimated, Theorem~\ref{n:eqcut}(iv) holds given them, and its error must be combined with theirs; we do not state the combined rate."),
    # mispricing vs raw returns, squared with Lemma S1.1
    (r"still applies when the observed innovations are Gaussian.",
     r"still applies when the observed innovations are Gaussian. The desks of Lemma~\ref{S-lem:micro} extrapolate because they cannot separate trend from noise in the signal they track; conditioning on $x_t$ is the natural case when the fundamental is itself measured, as for a fund against its net asset value or a futures contract against spot. We do not prove the equilibrium comparative statics of Theorem~\ref{n:eqcut} for raw-return feedback."),
    # Theorem 5.2 confidence factor
    (r"\end{theorem}" + "\n\n" + r"With Theorem~\ref{n:cost}(i), part~(ii) gives the passive sample requirement",
     r"\end{theorem}" + "\n\n" + r"The factor $\beta^{-1}$ in the record length comes from Chebyshev's inequality, which keeps the proof elementary; Gaussian concentration for quadratic forms (Hanson--Wright) would replace it by a power of $\log(1/\beta)$. With Theorem~\ref{n:cost}(i), part~(ii) gives the passive sample requirement"),
    # Theorem 6.3 is short-run
    (r"We prove~(i) and~(ii) in Appendix~\ref{app:proofs} and~(iii) and~(iv) in Section~\ref{S-sec:eqcut}.",
     r"Theorem~\ref{n:eqcut} holds the dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2)$ fixed, so it describes the short run of an intervention, intraday or in a crisis, while dealer capital and carry are sticky; dealer entry over longer horizons is in Section~\ref{S-sec:mixed_sign}. We prove~(i) and~(ii) in Appendix~\ref{app:proofs} and~(iii) and~(iv) in Section~\ref{S-sec:eqcut}."),
]


def main_text(t):
    i = t.index(r"\begin{abstract}") + len(r"\begin{abstract}")
    j = t.index(r"\end{abstract}")
    t = t[:i] + "\n\\noindent\n" + ABSTRACT + "\n" + t[j:]
    # What is new
    a = t.index(WHATSNEW_OLD_START)
    b = t.index(r"\textbf{Empirical illustration.}", a)
    t = t[:a] + WHATSNEW_NEW + "\n\n" + SUMMARY_TABLE.strip() + "\n\n" + t[b:]
    t = rep(t, LIMITS_OLD_TAIL, LIMITS_NEW_TAIL)
    t = rep(t, r"class tags lose all value as $\gamma \to 0$ (Proposition~\ref{S-n:relabel}).",
            r"class tags lose all value as $\gamma \to 0$ (Proposition~\ref{n:relabelmain}).")
    t = rep(t, r"detection collapses toward the false-alarm rate (Theorem~\ref{S-n:paradox}).",
            r"detection collapses toward the false-alarm rate (Theorem~\ref{n:crowding}).")
    # strategic subsection
    a = t.index(STRATEGIC_OLD_START)
    b = t.index(STRATEGIC_OLD_END, a)
    b = t.index("\n", b)
    t = t[:a] + STRATEGIC_NEW + t[b:]
    for old, new in STAGE4_REPS:
        t = rep(t, old, new)
    t = rep(t, r"summarizes the strategic limits of tags,", r"states the strategic limits of tags,")
    return t
