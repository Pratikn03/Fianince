"""Flagship pass of 29 November 2026 (runs last on the main text).

- new title (applied to every document by `retitle`);
- abstract and introduction rebuilt around three numbered contributions, an overview figure
  ("the paper in one picture") and the results table;
- related literature becomes Section 2, with five themed subsections;
- the core becomes three questions: what prices reveal (Sections 4-5), what composition costs
  (Section 6), what supervisors need (Section 7), each opening with its question and closing with an
  economic takeaway; a Magnitudes section (stakes table and Taiwan) follows.
Only text is moved or condensed; no result is added or changed, and every restated claim keeps its
qualifiers and its reference.
"""
import final_cut_1127 as F
import language_1129 as L

rep = F.rep

OLD_TITLE_ONE = "Observationally Equivalent Algorithms: What Prices Reveal About Trader Populations, and What Supervisors Need"
NEW_TITLE_ONE = "Prices Reveal How Much, Not Who: Trading Algorithms and the Limits of Price-Based Supervision"
OLD_SHORT = "Observationally Equivalent Algorithms"
NEW_SHORT = "Prices Reveal How Much, Not Who"


def retitle(t):
    t = t.replace(OLD_TITLE_ONE, NEW_TITLE_ONE)
    t = t.replace("Observationally Equivalent Algorithms:\\\\[4pt]\n  What Prices Reveal About Trader Populations,\\\\[4pt]\n  and What Supervisors Need",
                  "Prices Reveal How Much, Not Who:\\\\[4pt]\n  Trading Algorithms and the Limits\\\\[4pt]\n  of Price-Based Supervision")
    t = t.replace("Observationally Equivalent Algorithms:\\\\ What Prices Reveal About Trader Populations,\\\\ and What Supervisors Need",
                  "Prices Reveal How Much, Not Who:\\\\ Trading Algorithms and the Limits of Price-Based Supervision")
    t = t.replace(OLD_SHORT, NEW_SHORT)
    return t


ABSTRACT = (
    r"A supervisor can measure how strongly a market feeds back on its own prices long before it can say which traders "
    r"produce the feedback. We show where that line falls and what it costs to cross it. In a linear market, and in a "
    r"stationary equilibrium with inventory-averse dealers, every public outcome depends on the population of trading "
    r"algorithms only through one aggregate, its feedback kernel. One passive record of pricing errors therefore tells a "
    r"supervisor whether a uniform cut in feedback trading keeps the market below a stability ceiling, at a rate that does "
    r"not depend on how similar the traders are. Deciding whether halting one class does the same can take of order "
    r"$(\Delta\eta)^{-(4K-2)}$ observations for $K$ classes whose memories lie within $\Delta\eta$, even near instability. "
    r"Verified class records remove this penalty before a halt, and a pilot removes it after. When dealer impact responds, "
    r"the uniform cut still lowers feedback on the principal equilibrium but can raise it on a lower one. Class records "
    r"have strategic limits: relabeling erodes them, and untagged surveillance provokes crowding, which favors audit trails "
    r"that link accounts to owners.")

CONTRIBUTIONS = r"""\textbf{Three contributions.} The paper answers three questions in turn.
\begin{enumerate}
  \item \emph{What prices reveal} (Sections~\ref{sec:sufficiency} and~\ref{sec:equilibrium}). With a common public signal and fixed causal rules, the trader population enters every public outcome (prices, total order flow, insider trades and profits, dealer inventories) only through its aggregate flow map. For linear rules this map is the \emph{feedback kernel}, the moment sequence of the population's merged memory-rate measure (Theorem~\ref{n:suff}), and noiseless prices recover it (Theorem~\ref{n:ident}). The result survives an inventory-dealer equilibrium in which competitive, risk-averse dealers set impact and carry inventory: equilibrium prices follow the same closed loop with unchanged memory rates, so the barriers below are equilibrium properties, not artifacts of mechanical impact (Theorems~\ref{n:thm_inventory} and~\ref{n:thm_eqreduced}).
  \item \emph{What composition costs} (Section~\ref{sec:cost}). The aggregate is cheap to learn and composition is not. One passive record of pricing errors estimates the feedback budget at a near-parametric rate however similar the traders are (Theorem~\ref{n:passiveupper}). Telling two $K$-group populations apart can take of order $(\Delta\eta)^{-(4K-2)}$ observations, whether prices are observed passively or probed, and approaching instability lowers that cost by at most a bounded factor (Theorem~\ref{n:cost}, Proposition~\ref{S-prop:nearcrit}). The barrier extends to smooth nonlinear rule families (Theorem~\ref{T-n:univ}), while market-wide questions such as discounted feedback are answered at the parametric rate whatever the spacing (Theorem~\ref{T-thm:questions}).
  \item \emph{What supervisors need} (Section~\ref{sec:supervision}). Within one record of pricing errors, whether a uniform cut meets a stability ceiling is learned from prices, while whether a targeted halt does can take $(\Delta\eta)^{-(4K-2)}$ observations (Theorem~\ref{n:separation}, Proposition~\ref{n:target}). Verified class records remove the penalty before a halt, and a pilot removes it after (Theorems~\ref{n:separation}(iv) and~\ref{n:pilot}); without tags the uniform cut is minimax over labelings (Theorem~\ref{S-n:minimax}). In the dealer equilibrium a cut also moves impact and persistence: on the principal branch it still lowers the budget and is still learned without the spacing penalty, and on a lower branch it raises the budget (Theorem~\ref{n:eqcut}). Class records have strategic limits. If restricted traders can route activity through other labels at convex cost $\gamma$, tags lose all value as $\gamma \to 0$ (Proposition~\ref{n:relabelmain}). Against a fixed untagged test, a high-stakes algorithm crowds toward its neighbor and drives the supervisor's information to zero, and a supervisor that optimizes either stops monitoring or randomizes (Theorem~\ref{n:crowding}). Records that link accounts to beneficial owners keep their value to the extent that they make relabeling visible, which the model takes as a property of the audit trail, not as a result.
\end{enumerate}

\textbf{Implications for supervision.} The separation sorts the supervisory toolkit. Market-wide measures whose incidence does not depend on who trades and varies smoothly across memories, such as a small quadratic trading charge, can be calibrated from the price record a supervisor already has; proportional taxes and binding caps cannot (Proposition~\ref{T-thm:instruments}). Measures that single out a class of algorithms need records that attribute flow to classes before the fact, or a phased pilot that reveals the effect after it. And because labels can be gamed and untagged tests invite crowding, the records worth building are those that link accounts to owners. Figure~\ref{fig:overview} summarizes the argument, and Table~\ref{tab:summary} the results."""

OVERVIEW_FIGURE = r"""\begin{figure}[t]
\centering
\begin{tikzpicture}[
  font=\footnotesize,
  box/.style={draw, rounded corners=2pt, align=center, inner sep=4pt, text width=#1,
              execute at begin node={\hyphenpenalty=10000\exhyphenpenalty=10000}},
  hi/.style={box=#1, fill=black!7},
  arr/.style={-{Stealth[length=2.2mm]}, semithick},
  band/.style={align=left, text width=2.0cm, font=\footnotesize,
               execute at begin node={\hyphenpenalty=10000\exhyphenpenalty=10000}}
]
% band labels
\node[band] at (-1.15, 0)    {\textbf{What prices reveal}\\ Sections~\ref{sec:sufficiency}--\ref{sec:equilibrium}};
\node[band] at (-1.15, -2.6) {\textbf{What composition costs}\\ Section~\ref{sec:cost}};
\node[band] at (-1.15, -5.85){\textbf{What supervisors need}\\ Section~\ref{sec:supervision}};
\node[band] at (-1.15, -8.8) {\textbf{Magnitudes}\\ Section~\ref{sec:magnitudes}};
% what prices reveal
\node[box=3.3cm] (pop) at (1.95, 0) {Trader population: $K$ classes of algorithms with memories $r_i$ and weights $w_i$};
\node[hi=3.3cm] (ker) at (7.1, 0) {Feedback kernel $k$: moments of the merged measure $M$ (Thm.~\ref{n:suff})};
\node[box=3.3cm] (px) at (11.95, 0) {Prices, order flow and dealer inventories (equilibrium: Thm.~\ref{n:thm_eqreduced})};
\draw[arr] (pop) -- node[above]{aggregate} (ker);
\draw[arr] (ker) -- node[above]{impact} (px);
\draw[arr] (px.north) -- (px.north |- 0,1.4) -- node[above]{algorithms trade on past pricing errors} (pop.north |- 0,1.4) -- (pop.north);
% what composition costs
\node[box=5.8cm] (agg) at (3.5, -2.6) {\textbf{The aggregate} (the budget $S$) is learned from one price record at a near-parametric rate, whatever the spacing (Thm.~\ref{n:passiveupper})};
\node[box=5.8cm] (comp) at (10.7, -2.6) {\textbf{Composition} (who carries the feedback) takes of order $(\Delta\eta)^{-(4K-2)}$ observations, passive or probed, even near instability (Thm.~\ref{n:cost})};
\draw[arr] (ker.south) -- (agg.north);
\node[anchor=east] at (4.9, -1.2) {a functional of $k$};
\draw[arr] (ker.south) -- (comp.north);
\node[anchor=west] at (9.3, -1.2) {the atoms of $M$};
% what supervisors need
\node[hi=5.8cm] (uni) at (3.5, -4.8) {\textbf{Uniform cut}: calibrated from prices (Thm.~\ref{n:separation}(i)); in dealer equilibrium it lowers feedback on the principal branch (Thm.~\ref{n:eqcut})};
\node[hi=5.8cm] (tar) at (10.7, -4.8) {\textbf{Targeted halt}: needs verified class records before the halt (Thm.~\ref{n:separation}(iv)) or a pilot after it (Thm.~\ref{n:pilot})};
\node[box=5.8cm] (ins) at (3.5, -6.9) {\textbf{Real instruments}: smooth trading charges can be evaluated from prices; proportional taxes and binding caps cannot (Prop.~\ref{T-thm:instruments})};
\node[box=5.8cm] (lim) at (10.7, -6.9) {\textbf{Limits of tags}: relabeling erodes them (Prop.~\ref{n:relabelmain}) and untagged tests invite crowding (Thm.~\ref{n:crowding}), hence audit trails that link accounts to owners};
\draw[arr] (agg) -- (uni);
\draw[arr] (comp) -- (tar);
\draw[arr] (uni) -- (ins);
\draw[arr] (tar) -- (lim);
% magnitudes
\node[box=13.0cm] (mag) at (7.1, -8.8) {When feedback is large, a halt chosen from prices misses the ceiling by $0.024$ to $0.084$ of budget (Table~\ref{tab:stakes}); in daily Taiwan data tags carry about $5 \times 10^5$ times the information of prices per stock-day (Section~\ref{sec:taiwan})};
\draw[arr, dashed] (ins.south) -- (ins.south |- mag.north);
\draw[arr, dashed] (lim.south) -- (lim.south |- mag.north);
\end{tikzpicture}
\caption{The paper in one picture. Prices depend on the trader population only through the feedback kernel (Sections~\ref{sec:sufficiency}--\ref{sec:equilibrium}). The aggregate of the kernel is cheap to learn from prices and composition is not (Section~\ref{sec:cost}). Hence a uniform cut can be calibrated from prices, a targeted halt needs class records or a pilot, and class records have strategic limits (Section~\ref{sec:supervision}). Section~\ref{sec:magnitudes} gauges magnitudes.}
\label{fig:overview}
\end{figure}"""

WHATSNEW = (
    r"\textbf{What is new, and what is not.} The rate $\Delta^{-(4K-2)}$ is the known minimax rate for mixtures with "
    r"near-colliding components and for super-resolution, the modulus characterization of linear functionals builds on "
    r"Donoho (1994), and our estimators adapt classical tools to the closed loop (Section~\ref{sec:lit_tools}); we do not "
    r"claim those results. That market-wide policies need only a reduced-form aggregate while targeted ones need structure "
    r"is Marschak's maxim (Marschak, 1953; Chetty, 2009). What we add is the informational price of that structure in a "
    r"feedback market and its equilibrium form: kernel sufficiency survives inventory-equilibrium pricing; there a "
    r"market-wide cut needs more than the aggregate budget but is still learned without the spacing penalty "
    r"(Theorem~\ref{n:eqcut}); and tags have strategic limits.")

ROADMAP = (
    r"\textbf{Roadmap.} Section~\ref{sec:literature} reviews related work and Section~\ref{sec:model} presents the model. "
    r"Sections~\ref{sec:sufficiency} and~\ref{sec:equilibrium} establish what prices reveal, with mechanical and with "
    r"equilibrium impact. Section~\ref{sec:cost} prices composition, Section~\ref{sec:supervision} derives what "
    r"supervisors need, and Section~\ref{sec:magnitudes} gauges magnitudes. Section~\ref{sec:conclusion} discusses scope "
    r"and concludes. Each of Sections~\ref{sec:sufficiency}--\ref{sec:magnitudes} opens with its question and closes with "
    r"its economic takeaway. Appendix~\ref{app:proofs} proves the headline results (Theorems~\ref{n:suff}, "
    r"\ref{thm:what-id}, \ref{n:passiveupper}, \ref{n:separation}, \ref{n:eqcut} and~\ref{n:pilot}); the other proofs are "
    r"in Section~\ref{S-app:proofs}.")

TOOLS_TEXT = (
    r"Heinrich and Kahn (2018) and Wu and Yang (2020) give the minimax rate for finite mixtures with near-colliding "
    r"components, and Batenkov et al.\ (2021) the analogous rate for super-resolution of point sources; the "
    r"$\Delta^{-(4K-2)}$ rate of Theorem~\ref{n:cost} is that rate for a closed-loop time series. The modulus "
    r"characterization of linear functionals builds on Donoho (1994). Theorem~\ref{n:passiveupper} feeds a long "
    r"autoregression (Berk, 1974) into Prony's method, as single-path estimates of autoregressive-coefficient distributions "
    r"(Leipus et al., 2006; Celov et al., 2010) and single-trajectory system identification (Simchowitz et al., 2018; Oymak "
    r"and Ozay, 2019; Sarkar et al., 2021) do; here the autoregressive coefficients are the kernel taps, and their error "
    r"does not depend on the spacing. Proposition~\ref{S-prop:nearcrit} is a near-unit-root statement in the spirit of Chan "
    r"and Wei (1988) and Sims et al.\ (1990), and Theorem~\ref{n:pilot} is a corollary of Theorem~\ref{n:cost}(iii).")

AGG_CLOSE = (r" Relative to this work, our aggregate is a closed-loop object: the population's flow moves the prices it "
             r"responds to, and the question is what that loop reveals about the population.")

Q = {
    "suff": r"\noindent\emph{The question.} Which features of a population of trading algorithms can prices reveal at all? We answer in two steps, sufficiency and then identification.",
    "eq": r"\noindent\emph{The question.} Is sufficiency an artifact of taking price impact and persistence as given?",
    "cost": r"\noindent\emph{The question.} How much data does it take to learn who carries the feedback when traders are similar, and how much to learn the aggregate?",
    "sup": r"\noindent\emph{The question.} Which policies can a supervisor evaluate from the price record it has, and what does it need for the others?",
    "mag": r"\noindent\emph{The question.} How large are these effects?",
}

TAKE = {
    "suff": r"\paragraph{Economic takeaway.} Two populations with the same kernel are indistinguishable in every public outcome, whatever the insider and the dealer do, and prices pin down the kernel. A supervisor who sees only prices can therefore learn at most the kernel, and any policy whose effect depends on more than the kernel needs data that prices do not contain.",
    "eq": r"\paragraph{Economic takeaway.} No. When competitive, risk-averse dealers set impact and carry inventory, prices still depend on the population only through the merged measure, memory rates pass through unchanged, and the identification barrier of Section~\ref{sec:cost} holds in equilibrium. Dealer anticipation re-weights the population toward slow memories but does not make composition any easier to learn.",
    "cost": r"\paragraph{Economic takeaway.} The aggregate is cheap and composition is expensive. One price record estimates the feedback budget at a near-parametric rate however similar the traders are, while separating $K$ similar classes costs of order $(\Delta\eta)^{-(4K-2)}$ observations; active probing does not help, and nearness to instability lowers the cost by at most a bounded factor. Because composition does not matter for forecasting, the barrier is invisible to anyone who only forecasts prices.",
    "sup": r"\paragraph{Economic takeaway.} Prices suffice for rules that treat all feedback alike: a uniform cut can be calibrated from one price record, with mechanical impact and, on the principal branch, in equilibrium. Rules that single out a class need records that attribute flow to classes before the fact, or a pilot after it. Those records are worth less when labels can be gamed, and surveillance without them is self-defeating against strategic traders. What keeps its value is a record that links accounts to owners, to the extent that it makes relabeling visible.",
    "mag": r"\paragraph{Economic takeaway.} When feedback is a large share of the budget, a halt chosen from prices misses the ceiling by $0.024$ to $0.084$ of budget in Table~\ref{tab:stakes}, while the uniform cut meets it. In daily Taiwan data feedback is small, but tags carry about $5 \times 10^5$ times the information of prices about composition per stock-day, which is the gap the separation is about.",
}


def _between(t, a, b):
    i = t.index(a)
    j = t.index(b, i)
    return i, j


def _intro(t):
    # contributions, implications and the overview figure replace the four overview paragraphs
    i, j = _between(t, r"\textbf{The model.}", r"\textbf{What is new, and what is not.}")
    t = t[:i] + CONTRIBUTIONS + "\n\n" + OVERVIEW_FIGURE + "\n\n" + t[j:]
    i, j = _between(t, r"\textbf{What is new, and what is not.}", r"\begin{table}[t]")
    t = t[:i] + WHATSNEW + "\n\n" + t[j:]
    # related literature out of the introduction, into Section 2
    i, j = _between(t, r"\subsection{Related literature}", r"\section{Model and Notation}\label{sec:model}")
    lit = t[i:j]
    agg_a = lit.index(r"\textbf{Aggregation and observational equivalence.}")
    mic_a = lit.index(r"\textbf{Microstructure, trader identity, and algorithmic supervision.}")
    road_a = lit.index(r"\textbf{Roadmap.}")
    p1 = lit[agg_a:mic_a].strip()
    p2 = lit[mic_a:road_a].strip()
    p1 = p1.replace(r"\textbf{Aggregation and observational equivalence.} ", "", 1)
    p2 = p2.replace(r"\textbf{Microstructure, trader identity, and algorithmic supervision.} ", "", 1)
    k1 = p1.index(" A large literature studies heterogeneous")
    k2 = p1.index(" Our decision-theoretic framing connects")
    agg, het, dec = p1[:k1], p1[k1 + 1:k2], p1[k2 + 1:]
    k3 = p2.index(" Our disclosure game builds")
    micro, disc = p2[:k3], p2[k3 + 1:]
    section2 = (
        r"\section{Related Literature}\label{sec:literature}" + "\n\n" +
        r"\subsection{Aggregation and observational equivalence}\label{sec:lit_agg}" + "\n\n" + agg + AGG_CLOSE + "\n\n" +
        r"\subsection{Heterogeneous traders and the identification of trader types}\label{sec:lit_het}" + "\n\n" + het + "\n\n" +
        r"\subsection{Statistical tools: mixtures, super-resolution and system identification}\label{sec:lit_tools}" + "\n\n" + TOOLS_TEXT + " " + dec + "\n\n" +
        r"\subsection{Microstructure, trader identity and supervision}\label{sec:lit_micro}" + "\n\n" + micro + "\n\n" +
        r"\subsection{Disclosure, manipulation and the design of audit trails}\label{sec:lit_disc}" + "\n\n" + disc + "\n\n")
    t = t[:i] + ROADMAP + "\n\n" + section2 + t[j:]
    return t


def _core(t):
    # Section 4
    t = rep(t, r"\section{Kernel Sufficiency and Identification}\label{sec:sufficiency}" + "\n\n",
            r"\section{What Prices Reveal: Kernel Sufficiency and Identification}\label{sec:sufficiency}" + "\n\n" + Q["suff"] + "\n\n")
    t = rep(t, r"\section{Sufficiency and Identification in Inventory Equilibrium}\label{sec:equilibrium}" + "\n\n",
            TAKE["suff"] + "\n\n" + r"\section{What Prices Reveal in Equilibrium}\label{sec:equilibrium}" + "\n\n" + Q["eq"] + "\n\n")
    # Section 5 -> 6
    t = rep(t, r"\section{The Sample-Complexity Price of Composition}\label{sec:cost}" + "\n\n",
            TAKE["eq"] + "\n\n" + r"\section{What Composition Costs}\label{sec:cost}" + "\n\n" + Q["cost"] + "\n\n")
    t = rep(t, "\n\n" + r"\begin{theorem}[The cost of composition]\label{n:cost}",
            "\n\n" + r"\subsection{The barrier}\label{sec:barrier}" + "\n\n" + r"\begin{theorem}[The cost of composition]\label{n:cost}")
    t = rep(t, r"\textbf{One passive pricing-error record attains the rates.} ",
            r"\subsection{One passive record attains the rates}\label{sec:passive}" + "\n\n")
    t = rep(t, r"\textbf{The barrier does not lift near instability.} ",
            r"\subsection{The barrier does not lift near instability}\label{sec:nearinst}" + "\n\n")
    t = rep(t, r"\textbf{Which questions prices answer cheaply.} ",
            r"\subsection{Which questions prices answer cheaply}\label{sec:cheap}" + "\n\n")
    # Section 6 -> 7 and the new Section 8
    head = r"\section{What Supervisors Need: Uniform Cuts, Targeted Halts, and Pilots}\label{sec:supervision}"
    s7, conc = _between(t, head, r"\section{Scope and Conclusion}")
    R = t[s7:conc]
    anchors = [head,
               r"\textbf{Instruments and information.}",
               r"\subsection{The supervisory separation}\label{sec:separation}",
               r"\subsection{Market-wide versus targeted interventions}",
               r"\textbf{The uniform cut in equilibrium.}",
               r"\textbf{A pilot learns what prediction cannot.}",
               r"\textbf{Price and quantity instruments.}",
               r"A halt can also fail in equilibrium for a different reason:",
               r"Figure~\ref{fig:intervention} shows this contrast",
               r"\subsection{Minimax policy and the strategic limits of tags}\label{sec:strategic}",
               r"\subsection{Illustrative empirical calibration: Taiwan Stock Exchange tagged flows}\label{sec:taiwan}"]
    pos = [R.index(a) for a in anchors]
    assert pos == sorted(pos), pos
    pos.append(len(R))
    blk = [R[pos[n]:pos[n + 1]] for n in range(len(anchors))]
    (h0, A, B, C, D, E, Fb, G, H, I, J) = blk
    A = A.replace(r"\textbf{Instruments and information.} ", "", 1)
    Fb = Fb.replace(r"\textbf{Price and quantity instruments.} The same logic sorts real instruments by the shape of their incidence across memories.",
                    r"\textbf{Real instruments.} Real instruments sort the same way, by the shape of their incidence across memories.", 1)
    B = rep(B, r"In the rest of the section we prove the parts and ask how far tags survive traders who respond to them: relabeling erodes tags (Proposition~\ref{S-n:relabel}) and untagged tests invite crowding (Theorem~\ref{S-n:paradox}).",
            r"Sections~\ref{sec:targeted}--\ref{sec:pilots} develop the parts, and Section~\ref{sec:strategic} asks how far tags survive traders who respond to them.")
    C = C.replace(r"\subsection{Market-wide versus targeted interventions}", r"\subsection{Targeted halts}\label{sec:targeted}", 1)
    D = D.replace(r"\textbf{The uniform cut in equilibrium.} ", r"\subsection{The uniform cut in equilibrium}\label{sec:eqcutsec}" + "\n\n", 1)
    E = E.replace(r"\textbf{A pilot learns what prediction cannot.} ", r"\subsection{Pilots}\label{sec:pilots}" + "\n\n", 1)
    H = H.replace(r"Figure~\ref{fig:intervention} shows this contrast in a two-class economy",
                  r"Figure~\ref{fig:intervention} shows the contrast of Section~\ref{sec:targeted} in a two-class economy", 1)
    J = J.replace(r"\subsection{Illustrative empirical calibration: Taiwan Stock Exchange tagged flows}\label{sec:taiwan}",
                  r"\subsection{Taiwan Stock Exchange tagged flows: an illustration}\label{sec:taiwan}", 1)
    new = (r"\section{What Supervisors Need}\label{sec:supervision}" + "\n\n" + Q["sup"] + "\n\n" +
           r"\subsection{Policies and the information they need}\label{sec:instruments}" + "\n\n" + A.strip() + "\n\n" + Fb.strip() + "\n\n" +
           B + C.rstrip() + "\n\n" + G.strip() + "\n\n" + D + E + I.rstrip() + "\n\n" + TAKE["sup"] + "\n\n" +
           r"\section{Magnitudes}\label{sec:magnitudes}" + "\n\n" + Q["mag"] + "\n\n" +
           r"\subsection{What is at stake when feedback is large}\label{sec:stakes}" + "\n\n" + H + J.rstrip() + "\n\n" +
           TAKE["mag"] + "\n\n")
    t = t[:s7] + new + t[conc:]
    # Section 6 closes with its takeaway, just before Section 7
    t = rep(t, r"\section{What Supervisors Need}\label{sec:supervision}",
            TAKE["cost"] + "\n\n" + r"\section{What Supervisors Need}\label{sec:supervision}")
    return t


def main_text(t):
    t = rep(t, r"\usepackage{xcolor}", r"\usepackage{xcolor}" + "\n" + r"\usepackage{tikz}" + "\n" + r"\usetikzlibrary{arrows.meta}")
    i = t.index(r"\begin{abstract}") + len(r"\begin{abstract}")
    j = t.index(r"\end{abstract}")
    t = t[:i] + "\n\\noindent\n" + ABSTRACT + "\n" + t[j:]
    t = _intro(t)
    t = _core(t)
    t = t.replace(r"\hat{D}_{\mathrm{OOS}}", r"\bar R^2_{\mathrm{OOS}}")
    t = L.prune_main_bib(t)
    t = retitle(t)
    return t
