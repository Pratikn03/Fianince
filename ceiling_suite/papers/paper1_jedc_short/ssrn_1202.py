"""Pass of 2 December 2026: the SSRN working-paper front (abstract, introduction, verification paragraph, figures).

Applied to the main text after lean_closure_1202.main_text, and to the registers after lean_closure_1202.registers.
Nothing here changes a theorem. The abstract and the introduction now name the exact-rate result (Theorem n:exactrate)
and the machine verification; the two-economy figure moves to the introduction; a figure for Theorem n:exactrate is
added (ceiling_suite/p1_theory/make_exactrate_figure.py, which plots the elliptic formula and stored outputs of
exact_rate_check.py); one sentence positions the harmonic-measure exponent against analytic continuation (the
two-constants theorem, Nevanlinna 1970, and Demanet and Townsend 2019, checked against the publisher's page on
2 December 2026).

The wording follows an independent claim check of 2 December (leanbuild/fresh/ssrn_check_1202.md): the minimax rate
is stated with its conditions (near a regular population, number of groups unrestricted, up to logarithms), the slit
is [0, r-bar], the near-instability bound is stated for passive records only, the Fisher-information ratio is scoped,
the verification paragraph excepts Theorem 7.7's testing inputs, and Table S7 gains rows for Proposition 7.6 and
Theorem 7.7.

REV50: Revision 50 restates Theorem 7.4 in Lean with h the harmonic measure (Dirichlet definition).

AUTHORS_CHECKED_1129: results added from 29 November 2026 (Theorem n:exactrate, Section S18 and the statements revised
on 1-3 December, among them those revised to match the Lean formalization) stay marked as unconfirmed while this is
False: the AI declaration says so, as the 28 November flag did. Set to True on 3 December 2026.
"""
import re

REV50 = True  # Revision 50 compiled against the fresh chain; 9 declarations, standard axioms only (2 Dec 2026)
AUTHORS_CHECKED_1129 = True  # confirmed by the first author for all three authors, 3 Dec 2026; again after Lean Revisions 62-67;
# carried to the final edit (final_1203d.py) on the first author's instruction of 3 Dec 2026 ("auto sign-off")
# and to Lean Revisions 68-73 (lean_1203e.py) on the first author's instruction of 3 Dec 2026 ("make again handoff of
# signoff true"); the statements that pass changed are listed in pdf_delivered/HANDOFF_20261203.md, section 3


def _rep(t, old, new, count=1):
    n = t.count(old)
    if n != count:
        raise SystemExit(f'ssrn_1202: expected {count} occurrence(s), found {n}: {old[:100]!r}')
    return t.replace(old, new)


# ------------------------------------------------------------------------------------------------------ abstract ---

ABSTRACT_OLD_START = r'A supervisor can measure how strongly a market feeds back on its own prices long before it can say which traders produce the feedback.'

ABSTRACT = (
    r"A supervisor can measure how strongly a market feeds back on its own prices long before it can say which traders "
    r"produce the feedback. We show where that line falls and what it costs to cross it. In a linear market, and in a "
    r"stationary equilibrium with inventory-averse dealers, every public outcome depends on the population of trading "
    r"algorithms only through one aggregate, its feedback kernel. With persistence, impact and a bound on memory known, "
    r"one passive record of pricing errors tells a supervisor whether a uniform cut in feedback trading keeps the market "
    r"below a stability ceiling, at a rate that does not depend on how similar the traders are. Deciding from such a "
    r"record whether halting one class does the same can take of order $(\Delta\eta)^{-(4K-2)}$ observations for $K$ "
    r"classes whose memories lie within $\Delta\eta$, even near instability. Verified class records remove this penalty "
    r"before a halt, and a pilot removes it after. When dealer impact responds, the uniform cut still lowers feedback in "
    r"the principal equilibrium, the one reached continuously from a market without feedback, but can raise it in "
    r"another. Its effect is learned more slowly: near any regular population, with the number of trader groups "
    r"unrestricted, no estimator beats an error of $T^{-h/2}$ up to logarithms, and an estimator that uses prices alone "
    r"attains it. Here $h \in (0, 1)$ is the harmonic measure of the unit circle, seen from the post-cut equilibrium root, in "
    r"the unit disk with the segment $[0, \bar r]$ of admissible memory rates removed. Class records have strategic "
    r"limits: relabeling erodes them, and untagged surveillance provokes crowding, which favors audit trails that link "
    r"accounts to owners. Formal versions of the main theorems, for finite populations, are machine-checked in Lean~4.")


def abstract(t):
    a = t.index(r'\begin{abstract}')
    b = t.index(r'\end{abstract}', a)
    if ABSTRACT_OLD_START not in t[a:b]:
        raise SystemExit('ssrn_1202: abstract has changed upstream')
    return t[:a] + '\\begin{abstract}\n\\noindent\n' + ABSTRACT + '\n' + t[b:]


SCOPE_NOTE = (r"Lean~4 formalizations check formal versions of the main theorems for finite populations, probability bounds "
              r"included except the testing inputs of Theorem~\ref{n:crowding}; Table~\ref{S-tab:claims} lists what each "
              r"formal statement assumes and what is proved on paper only.")


def front_matter(t):
    t = _rep(t, r'''{\normalsize November 2026}''', r'''{\normalsize December 2026}''')
    t = _rep(t, r'''Lean~4 formalizations check the deterministic steps, several finite-sample probability bounds and some asymptotic statements; the remaining asymptotic steps are proved on paper (Table~\ref{S-tab:claims}).''',
             SCOPE_NOTE)
    return t


# -------------------------------------------------------------------------------------------------- introduction ---

INTERVENTION_INTRO = (
    r"Figure~\ref{fig:intervention} shows what is at stake. In two economies that prices can barely tell apart, halting "
    r"the largest class meets a stability ceiling in one and misses it in the other, while a uniform cut meets it in both "
    r"(Panel~A). In an idealized experiment that restarts the market from rest and records its response, one verified "
    r"report of a class's flow tells the two economies apart with $5\%$ error after $2$ repetitions, while $30$ noisy "
    r"coordinates of the market's price response need about $2 \times 10^6$ repetitions (Panel~B).")


def opening(t):
    t = _rep(t, r'''If a policy scales every trader group's feedback by the same factor, the aggregate response is all the supervisor needs to evaluate it.''',
             r'''If a policy scales every trader group's feedback by the same factor, the supervisor needs only the market's aggregate response to its own past prices, which prices reveal: with fixed price impact, a single number, the feedback budget (persistence plus total feedback, which must stay below one for stability); with equilibrium impact, more of the aggregate response than that number.''')
    t = _rep(t, r'''Suppose each trades on an exponentially weighted average of past pricing errors, one with memory rate''',
             r'''Suppose each trades on an exponentially weighted average of past pricing errors (deviations of price from fundamental value), one with memory rate''')
    return t


def move_intervention_figure(t):
    m = re.search(r'\\begin\{figure\}\[!htbp\]\n  \\centering\n  \\includegraphics\[width=\.87\\linewidth\]\{fig_intervention_revision\.pdf\}.*?\\label\{fig:intervention\}\n\\end\{figure\}\n', t, re.S)
    if not m:
        raise SystemExit('ssrn_1202: intervention figure not found')
    block = m.group(0).replace(r'\begin{figure}[!htbp]', r'\begin{figure}[!b]', 1)
    t = t[:m.start()] + t[m.end():].lstrip('\n')
    anchor = r'''A uniform cut does not care about this blending. A targeted halt does.'''
    return _rep(t, anchor, anchor + ' ' + INTERVENTION_INTRO + '\n\n' + block.rstrip('\n'))


ITEM3_EQCUT = r''' In the dealer equilibrium a cut also moves impact and persistence: on the principal branch it still lowers the budget and is still learned without the spacing penalty, and on a lower branch it raises the budget (Theorem~\ref{n:eqcut}). We find the local minimax exponent $h/2$ for the post-cut budget under the conditions of the theorem. Here $h$ is a harmonic measure that quantifies the effect of extrapolating from the record's frequencies to the post-cut root. The exponent is attained even when the supervisor sees only prices (Theorem~\ref{n:exactrate}).'''

ITEM4 = (
    r"  \item \emph{How fast a market-wide cut can be learned} (Section~\ref{sec:eqcutsec}). In the dealer equilibrium a "
    r"cut also moves impact and persistence: on the principal branch it still lowers the budget and is still learned "
    r"without the spacing penalty, while at a lower root a small cut leaves the market with a higher budget "
    r"(Theorem~\ref{n:eqcut}). Learning its effect costs more than learning the budget. A stationary record reveals the "
    r"population's response only at the record's frequencies, which are points on the unit circle of the complex plane; "
    r"the cut's effect depends on the population's Stieltjes transform at one real point inside the unit disk, the "
    r"post-cut equilibrium root, which lies between the circle and the memory bound $\bar r$. Learning it is a problem of "
    r"analytic continuation from the circle inward. Near any regular population, with the number of trader groups "
    r"unrestricted, no estimator beats an error of $T^{-h/2}$ up to logarithms, and an estimator that uses prices alone "
    r"attains it. Here $h$ is the harmonic measure of the unit circle at the post-cut root in the disk slit along "
    r"$[0, \bar r]$: the probability that a planar Brownian motion started there reaches the circle before it hits the "
    r"segment (Theorem~\ref{n:exactrate}, Figure~\ref{fig:exactrate}). In the worst case, truncating the record attains "
    r"only a strictly smaller exponent. Prices alone suffice in principle, but in our calibration returns carry "
    r"$3{,}000$ to $20{,}000$ times less Fisher information than pricing errors about the quantity the estimator needs "
    r"at truncation lags $8$ to $20$, and more at longer lags." "\n")


def contributions(t):
    t = _rep(t, r'''\textbf{Three contributions.} The paper answers three questions in turn.''',
             r'''\textbf{Four contributions.} The paper answers four questions in turn.''')
    t = _rep(t, r'''whether prices are observed passively or probed, and approaching instability lowers that cost by at most a bounded factor (Theorem~\ref{n:cost}, Proposition~\ref{S-prop:nearcrit}).''',
             r'''in a market with a fixed stability margin, whether prices are observed passively or probed (Theorem~\ref{n:cost}); for a passive record, approaching instability lowers that cost by at most a bounded factor (Proposition~\ref{S-prop:nearcrit}).''')
    t = _rep(t, ITEM3_EQCUT, '')
    end_item3 = r'''which the model takes as a property of the audit trail, not as a result.
\end{enumerate}'''
    t = _rep(t, end_item3, end_item3.replace(r'\end{enumerate}', ITEM4 + r'\end{enumerate}'))
    t = _rep(t, r'''Market-wide measures whose incidence does not depend on who trades and varies smoothly across memories, such as a small quadratic trading charge,''',
             r'''Market-wide measures that apply one rule to every trader, with an effect that changes smoothly with a trader's memory, such as a small quadratic trading charge,''')
    return t


WHAT_IS_NEW_END = r'''there a market-wide cut needs more than the aggregate budget but is still learned without the spacing penalty (Theorem~\ref{n:eqcut}); and tags have strategic limits.'''

POSITIONING = (
    r" That stability exponents of analytic continuation are harmonic measures is classical: it is the two-constants "
    r"theorem (Nevanlinna, 1970), and Demanet and Townsend (2019) give sharp rates for extrapolating an analytic function "
    r"from perturbed equispaced samples on an interval. What we add is that, for a market-wide cut in equilibrium, the "
    r"error exponent is $h/2$, with $h$ the harmonic measure of the unit circle at the post-cut root in the disk slit "
    r"along $[0, \bar r]$: locally no estimator beats it, up to logarithms, and one that uses prices alone attains it "
    r"(Theorem~\ref{n:exactrate}).")

VERIFICATION = (
    r"\textbf{Machine verification.} Formal versions of the main theorems, for finite populations, are machine-checked "
    r"in Lean~4 against Mathlib with only its standard axioms. Except for Theorem~\ref{n:crowding}, whose testing inputs "
    r"are hypotheses of the formal statements, they include the probability bounds and not only the deterministic steps. "
    r"Table~\ref{S-tab:claims} lists for each result what Lean proves, under which hypotheses, and what is proved on "
    r"paper only (Section~\ref{S-app:verification}). Formalizing the proofs led us to restate "
    r"Theorem~\ref{n:passiveupper} with the constants Lean proves, and showed that a randomized-monitoring equilibrium in "
    r"Theorem~\ref{n:crowding} needs a condition on monitoring costs: without it, existence can fail when the cost jumps "
    r"at the smallest monitoring level. A machine check certifies a formal statement, not its correspondence with the "
    r"prose.")


def what_is_new(t):
    return _rep(t, WHAT_IS_NEW_END, WHAT_IS_NEW_END + POSITIONING + '\n\n' + VERIFICATION)


def summary_table(t):
    t = _rep(t, r'''Rates are numbers of observations for fixed accuracy and confidence, for $K$ groups whose memory rates lie within $\Delta\eta$.''',
             r'''Rates are numbers of observations for fixed accuracy and confidence, for $K$ groups whose memory rates lie within $\Delta\eta$; the dealer-equilibrium row gives instead the exponent of the error in the record length $T$, with $h$ and $\gamma$ as in Section~\ref{sec:eqcutsec}.''')
    return _rep(t, r'''exponent exactly $h(D_\theta)/2$ up to logarithms''',
                r'''exponent $h(D_\theta)/2$, locally optimal up to logarithms over populations with any number of groups''')


def overview(t):
    # the uniform-cut box gains a line, so the two rows below move down by 0.25
    for a, b in [('(ins) at (3.5, -6.9)', '(ins) at (3.5, -7.15)'), ('(lim) at (10.7, -6.9)', '(lim) at (10.7, -7.15)'),
                 ('(mag) at (7.1, -8.8)', '(mag) at (7.1, -9.05)'), ('at (-1.15, -8.8)', 'at (-1.15, -9.05)'),
                 ('at (-1.15, -5.85)', 'at (-1.15, -5.95)')]:
        t = _rep(t, a, b)
    t = _rep(t, r'''in dealer equilibrium it lowers feedback on the principal branch (Thm.~\ref{n:eqcut})};''',
             r'''in dealer equilibrium it lowers feedback on the principal branch (Thm.~\ref{n:eqcut}), learned at rate $T^{-h/2}$, locally optimal up to logs (Thm.~\ref{n:exactrate})};''')
    t = _rep(t, r'''observations, passive or probed, even near instability (Thm.~\ref{n:cost})''',
             r'''observations, passive or probed (Thm.~\ref{n:cost}), and from a passive record even near instability''')
    return _rep(t, r'''Section~\ref{sec:magnitudes} gauges magnitudes.}''',
                r'''Section~\ref{sec:magnitudes} gauges magnitudes. $h$ is the harmonic-measure exponent of Theorem~\ref{n:exactrate}.}''')


# ----------------------------------------------------------------------------------------------------- the body ---

def near_instability(t):
    t = _rep(t, r'''active probing does not help, and nearness to instability lowers the cost by at most a bounded factor.''',
             r'''at a fixed stability margin active probing does not help, and for a passive record nearness to instability lowers the cost by at most a bounded factor.''')
    return _rep(t, r'''observations, and approaching instability lowers that cost by at most a bounded factor.''',
                r'''observations, and for a passive record approaching instability lowers that cost by at most a bounded factor.''')


EXACTRATE_LEAN_OLD = r'''and parts~(ii) and~(iii) are machine-checked from the Gaussian law of either record, with $h$ given by the elliptic formula of Section~\ref{S-sec:exactrate}; (iii) is checked for a grid version of the estimator, and for the price record with the innovation variance in a known band. Lean also proves that on $(\bar r,1)$ the elliptic formula equals the harmonic measure of the unit circle in the slit disk, with harmonic measure defined as the unique bounded harmonic function on the slit disk with boundary limit $1$ at every point of the circle and $0$ at every point of the slit (existence and uniqueness are machine-checked).'''

EXACTRATE_LEAN_NEW = r'''and parts~(ii) and~(iii) are machine-checked from the Gaussian law of either record with $h$ the harmonic measure, defined as the unique bounded harmonic function on the slit disk with boundary limit $1$ at every point of the circle and $0$ at every point of the slit; Lean proves that this function exists, is unique, and equals, on $(\bar r,1)$, the elliptic formula of Section~\ref{S-sec:exactrate}. Part~(iii) is checked for a grid version of the estimator, and for the price record with the innovation variance in a known band.'''

FIG_EXACTRATE = r'''

\begin{figure}[!htbp]
  \centering
  \includegraphics[width=\linewidth]{fig_exactrate.pdf}
  \caption{The exponent of Theorem~\ref{n:exactrate}. Panel~A: $h(z)$, the harmonic measure of the unit circle at $z$ in the slit disk $\{|w| < 1\} \setminus [0, \bar r]$, from the elliptic formula of Section~\ref{S-sec:exactrate}, and the truncation exponent $\gamma(z) = \log(z/\bar r)/\log(1/\bar r)$, for $\bar r = 0.5$ and $0.7$; circles are walk-on-spheres estimates of $h$ at $\bar r = 0.7$ ($2 \times 10^5$ paths each). Panel~B: at $\bar r = 0.7$, the modulus of a discretized convex program, which governs the optimal worst-case error, and the worst-case error of truncation at its best depth, against the noise level $\delta$ of the record, which is of order $T^{-1/2}$; their log-log slopes are $h$ and $\gamma$, so the errors fall as $T^{-h/2}$ and $T^{-\gamma/2}$.}
  \label{fig:exactrate}
\end{figure}'''


def exactrate(t):
    if REV50:
        t = _rep(t, EXACTRATE_LEAN_OLD, EXACTRATE_LEAN_NEW)
    t = _rep(t, r'''and $(0.83, 0.89)$ at $z = 0.94$;''',
             r'''and $(0.83, 0.89)$ at $z = 0.94$ (Figure~\ref{fig:exactrate}A);''')
    t = _rep(t, r'''A discretized convex program illustrates the modulus that governs the rate.''',
             r'''A discretized convex program illustrates the modulus that governs the rate (Figure~\ref{fig:exactrate}B).''')
    anchor = r'''For a fixed number of groups at fixed spacing the model is finite-dimensional, and Theorem~\ref{n:cost} prices the spacing.'''
    return _rep(t, anchor, anchor + FIG_EXACTRATE)


def declarations(t):
    if AUTHORS_CHECKED_1129:
        return t
    anchor = r'''and take full responsibility for the content of the publication.'''
    return _rep(t, anchor, anchor + r''' Results added from 29 November 2026 (Theorem~\ref{n:exactrate}, Section~\ref{S-sec:exactrate}, and the statements revised on 1--2 December 2026 to match the Lean formalization) are still being checked by the authors.''')


DEMANET = r'''\item Demanet, L., Townsend, A., 2019. Stable extrapolation of analytic functions. \emph{Foundations of Computational Mathematics} 19(2), 297--331.'''
NEVANLINNA = r'''\item Nevanlinna, R., 1970. \emph{Analytic Functions}. Springer, Berlin.'''


def references(t):
    t = _rep(t, r'''\item Donoho, D.L., 1994.''', DEMANET + '\n\n' + r'''\item Donoho, D.L., 1994.''')
    return _rep(t, r'''\item Niroula, P., Alkhushayni, S.''', NEVANLINNA + '\n\n' + r'''\item Niroula, P., Alkhushayni, S.''')


def main_text(t):
    t = abstract(t)
    t = front_matter(t)
    t = opening(t)
    t = move_intervention_figure(t)
    t = contributions(t)
    t = what_is_new(t)
    t = summary_table(t)
    t = overview(t)
    t = near_instability(t)
    t = exactrate(t)
    t = declarations(t)
    t = references(t)
    return t


# ---------------------------------------------------------------------------------------------------- registers ---

def _tt(name):
    return '\\texttt{' + name.replace('_', '\\_\\allowbreak{}') + '}'


HARMONIC_NAMES = ['main_theorem_7_4_ii_harmonic', 'price_record_exact_rate_harmonic', 'error_record_exact_rate_harmonic',
                  'lemmaB_upper_modulus_harmonic']

SUPP_74_OLD = r'''Thm.~\ref{M-n:exactrate} & for finite populations, (i) from prices at rate $(\log T)^4T^{-\gamma(\bar r+\mu)/2}$, (ii) and (iii) from either record, (iii) for a grid version of the estimator;'''
SUPP_74_NEW = r'''Thm.~\ref{M-n:exactrate} & for finite populations, (i) from prices at rate $(\log T)^4T^{-\gamma(\bar r+\mu)/2}$, (ii) and (iii) from either record with $h$ the harmonic measure, (iii) for a grid version of the estimator;'''

# Table S7 rows: name the main-text results (Proposition 7.6, Theorem 7.7) that the supplement versions check, and add
# the row for Theorem 7.7(iii) and (v), which Table S3 already lists under Proposition prop:endogenous_supervisor.
S7_RELABEL_OLD = r'''Prop.~\ref{n:relabel} & best response, welfare under tags, label gap & --- & none beyond the model'''
S7_RELABEL_NEW = r'''Prop.~\ref{M-n:relabelmain} (Prop.~\ref{n:relabel}) & best response, welfare under tags, label gap, many classes, general primitives & --- & none beyond the model'''
S7_PARADOX_OLD = r'''Thm.~\ref{n:paradox} & distortion comparisons and the bounds on the optimal spacing & Pinsker; the power envelope & those inputs'''
S7_PARADOX_NEW = (r'''Thm.~\ref{M-n:crowding}(i)--(ii) (Thm.~\ref{n:paradox}) & distortion comparisons and the bounds on the optimal spacing & Pinsker; unbiasedness; the power envelope & those inputs\\''' + '\n'
                  + r'''Thm.~\ref{M-n:crowding} (iii), (v) (Prop. \ref{prop:endogenous_supervisor}) & commitment collapse (final inequality); no pure equilibrium; every finitely supported equilibrium randomizes; existence if $C(\alpha_{\min}) \le C(\alpha)$; a counterexample with a cost jump at $\alpha_{\min}$; unique minimizer under high stakes; tag decoupling & $\bar\alpha < 1/2$; two normal tests; finite-support mixing & Neyman--Pearson; the power envelope; infinite-support equilibria''')
S7_RECORD_OLD = r'''Thm.~\ref{n:recordvalue} & value of information on finite records; crowding divergence; record choice; the two-sided crowding and value bounds & finite records; Pinsker's inequality & the integral form of (i)'''
S7_RECORD_NEW = r'''Thm.~\ref{M-n:crowding} (iv) (Thm.~\ref{n:recordvalue}) & value of information on finite records; crowding divergence; record choice; the two-sided crowding and value bounds & finite records; Pinsker's inequality & the integral form of Thm.~\ref{n:recordvalue}(i); the crowding bound of Thm.~\ref{n:paradox}(ii)'''

# Table S3 rows that predate later revisions: their "on paper only" cells concern the older declarations of the row;
# the results themselves are now machine-checked as Table S7 records (Tech. App. Table T-tab:claims_full names them).
S3_STALE = [
    (r'''& Gaussian coverage, total variation, Pinsker's inequality, the minimax exchange, the converse in (ii)\\''',
     r'''& topological Sion minimax over infinite weak*-compact Radon measure spaces (Table~\ref{tab:claims})\\'''),
    (r'''& exactness of the quasi-orthogonal rule, the three-term recurrence of the Legendre polynomials, finiteness of weight level sets\\''',
     r'''& quasi-orthogonal exactness, Legendre recurrence, finite level sets (this construction); the proposition, by another construction: none\\'''),
    (r'''& sampling rates, the two-point lower bound\\''',
     r'''& stationary-record mixing CLT (Prop.~\ref{prop:tagged}; Table~\ref{tab:claims})\\'''),
    (r'''\nolinkurl{Paper1ChoiceTargetK.lean}) & the Gaussian testing bound\\''',
     r'''\nolinkurl{Paper1ChoiceTargetK.lean}) & the Gaussian testing bound for these declarations; the proposition: none\\'''),
]


def registers(doc, tech):
    """build_short, after lean_closure_1202.registers: Revision 50 rows and the Table S7 rows for 7.6 and 7.7."""
    if REV50:
        anchor = 'Lemma~B for real $K$ (' + _tt('lemmaB_upper_modulus_unconditional') + ');'
        tech = _rep(tech, anchor, anchor + ' (ii), (iii) and Lemma~B restated with $h$ the harmonic measure ('
                    + ', '.join(_tt(n) for n in HARMONIC_NAMES) + ');')
        doc = _rep(doc, SUPP_74_OLD, SUPP_74_NEW)
    doc = _rep(doc, S7_RELABEL_OLD, S7_RELABEL_NEW)
    doc = _rep(doc, S7_PARADOX_OLD, S7_PARADOX_NEW)
    doc = _rep(doc, S7_RECORD_OLD, S7_RECORD_NEW)
    for a, b in S3_STALE:
        doc = _rep(doc, a, b)
    return doc, tech
