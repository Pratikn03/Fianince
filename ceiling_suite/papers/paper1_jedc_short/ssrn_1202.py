"""Pass of 2 December 2026: the SSRN working-paper front (abstract, introduction, verification paragraph, figures).

Applied to the main text after lean_closure_1202.main_text. Nothing here changes a theorem: the abstract and the
introduction now name the exact-rate result (Theorem n:exactrate) and the machine verification, the two-economy figure
moves to the introduction, a figure for Theorem n:exactrate is added (ceiling_suite/p1_theory/make_exactrate_figure.py,
which plots the elliptic formula and stored outputs of exact_rate_check.py), and one sentence positions the
harmonic-measure exponent against the analytic-continuation literature (Demanet and Townsend, 2019, checked against the
publisher's page on 2 December 2026).

REV50: Revision 50 restates Theorem 7.4 in Lean with h the harmonic measure (Dirichlet definition). The wording that
says so is used only when REV50 is True, which is set after Revision 50 has compiled and passed the axiom audit.

AUTHORS_CHECKED_1129: results added from 29 November 2026 (Theorem n:exactrate, Section S18 and the statements revised
on 1-2 December to match the Lean formalization) have not been confirmed by the authors. While this is False the AI
declaration says so, as the 28 November flag did.
"""
import re

REV50 = True  # Revision 50 compiled against the fresh chain; 9 declarations, standard axioms only (2 Dec 2026)
AUTHORS_CHECKED_1129 = False


def _rep(t, old, new, count=1):
    n = t.count(old)
    if n != count:
        raise SystemExit(f'ssrn_1202: expected {count} occurrence(s), found {n}: {old[:100]!r}')
    return t.replace(old, new)


ABSTRACT_OLD_START = r'A supervisor can measure how strongly a market feeds back on its own prices long before it can say which traders produce the feedback.'

ABSTRACT = (
    r"A supervisor can measure how strongly a market feeds back on its own prices long before it can say which traders "
    r"produce the feedback. We show where that line falls and what it costs to cross it. In a linear market, and in a "
    r"stationary equilibrium with inventory-averse dealers, every public outcome depends on the population of trading "
    r"algorithms only through one aggregate, its feedback kernel. One passive record of pricing errors therefore tells a "
    r"supervisor whether a uniform cut in feedback trading keeps the market below a stability ceiling, at a rate that does "
    r"not depend on how similar the traders are. Deciding whether halting one class does the same can take of order "
    r"$(\Delta\eta)^{-(4K-2)}$ observations for $K$ classes whose memories lie within $\Delta\eta$, even near instability. "
    r"Verified class records remove this penalty before a halt, and a pilot removes it after. When dealer impact responds, "
    r"the uniform cut still lowers feedback on the principal equilibrium but can raise it on a lower one, and we find how "
    r"fast its effect can be learned: the locally minimax error falls as $T^{-h/2}$ up to logarithms, where $h$ is the "
    r"harmonic measure of the unit circle at the post-cut root in the unit disk slit along the range of memory rates, and "
    r"a record of prices alone attains it. Class records have strategic limits: relabeling erodes them, and untagged "
    r"surveillance provokes crowding, which favors audit trails that link accounts to owners. The main theorems are "
    r"machine-checked in Lean~4 for finite populations.")


def abstract(t):
    a = t.index(r'\begin{abstract}')
    b = t.index(r'\end{abstract}', a)
    body = t[a:b]
    if ABSTRACT_OLD_START not in body:
        raise SystemExit('ssrn_1202: abstract has changed upstream')
    return t[:a] + '\\begin{abstract}\n\\noindent\n' + ABSTRACT + '\n' + t[b:]


def front_matter(t):
    t = _rep(t, r'''{\normalsize November 2026}''', r'''{\normalsize December 2026}''')
    t = _rep(t, r'''Lean~4 formalizations check the deterministic steps, several finite-sample probability bounds and some asymptotic statements; the remaining asymptotic steps are proved on paper (Table~\ref{S-tab:claims}).''',
             r'''Lean~4 formalizations check the main theorems for finite populations, probability bounds included; Table~\ref{S-tab:claims} lists what each formal statement assumes and what is proved on paper only.''')
    return t


INTERVENTION_INTRO = (
    r"Figure~\ref{fig:intervention} shows what is at stake. In two economies that prices can barely tell apart, halting "
    r"the largest class meets a stability ceiling in one and misses it in the other, while a uniform cut meets it in both "
    r"(Panel~A). In a reset benchmark, a verified class report settles in $2$ repetitions what the public response needs "
    r"about $2 \times 10^6$ repetitions to settle (Panel~B).")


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
    r"without the spacing penalty, and on a lower branch it raises the budget (Theorem~\ref{n:eqcut}). Its effect is not "
    r"a cheap question. A stationary record measures the population on the unit circle, at the record's frequencies, "
    r"while the cut asks about it at the post-cut root, inside the disk, between the circle and the memory rates. The "
    r"locally minimax error falls as $T^{-h/2}$ up to logarithms, where $h$ is the harmonic measure of the unit circle at "
    r"the post-cut root in the disk slit along $[0, \bar r]$: the probability that a planar Brownian motion started there "
    r"reaches the circle before the memories (Theorem~\ref{n:exactrate}, Figure~\ref{fig:exactrate}). Truncating the "
    r"record pays a strictly smaller exponent. The optimal rate is attained even when the supervisor sees only prices, "
    r"although in our calibration returns carry $3{,}000$ to $20{,}000$ times less information than pricing errors." "\n")


def contributions(t):
    t = _rep(t, r'''\textbf{Three contributions.} The paper answers three questions in turn.''',
             r'''\textbf{Four contributions.} The paper answers four questions in turn.''')
    t = _rep(t, ITEM3_EQCUT, '')
    end_item3 = r'''which the model takes as a property of the audit trail, not as a result.
\end{enumerate}'''
    t = _rep(t, end_item3, end_item3.replace(r'\end{enumerate}', ITEM4 + r'\end{enumerate}'))
    return t


WHAT_IS_NEW_END = r'''there a market-wide cut needs more than the aggregate budget but is still learned without the spacing penalty (Theorem~\ref{n:eqcut}); and tags have strategic limits.'''

POSITIONING = (
    r" That stability exponents of analytic continuation are harmonic measures is classical: it is the two-constants "
    r"theorem, and Demanet and Townsend (2019) give sharp rates for extrapolating an analytic function from perturbed "
    r"samples on an interval. What we add is that the harmonic measure of the disk slit along the traders' memory rates "
    r"is exactly how fast a market-wide cut can be learned in equilibrium, with matching lower and upper bounds, and from "
    r"prices alone (Theorem~\ref{n:exactrate}).")

VERIFICATION = (
    r"\textbf{Machine verification.} The main theorems are formalized in Lean~4 for finite populations and checked "
    r"against Mathlib with only its standard axioms. The formal statements include the probability bounds, not only their "
    r"deterministic steps, and Table~\ref{S-tab:claims} lists for each result what Lean proves, under which hypotheses, "
    r"and what is proved on paper only (Section~\ref{S-app:verification}). Writing the proofs out formally corrected "
    r"statements of an earlier draft, among them the constants of Theorem~\ref{n:passiveupper} and the existence of a "
    r"randomized-monitoring equilibrium in Theorem~\ref{n:crowding}, which holds under a condition on monitoring costs "
    r"and, by a machine-checked counterexample, can fail without it. A machine check certifies a formal statement, not its "
    r"correspondence with the prose.")


def what_is_new(t):
    return _rep(t, WHAT_IS_NEW_END, WHAT_IS_NEW_END + POSITIONING + '\n\n' + VERIFICATION)


EXACTRATE_LEAN_OLD = r'''and parts~(ii) and~(iii) are machine-checked from the Gaussian law of either record, with $h$ given by the elliptic formula of Section~\ref{S-sec:exactrate}; (iii) is checked for a grid version of the estimator, and for the price record with the innovation variance in a known band. Lean also proves that on $(\bar r,1)$ the elliptic formula equals the harmonic measure of the unit circle in the slit disk, with harmonic measure defined as the unique bounded harmonic function on the slit disk with boundary limit $1$ at every point of the circle and $0$ at every point of the slit (existence and uniqueness are machine-checked).'''

EXACTRATE_LEAN_NEW = r'''and parts~(ii) and~(iii) are machine-checked from the Gaussian law of either record with $h$ the harmonic measure, defined as the unique bounded harmonic function on the slit disk with boundary limit $1$ at every point of the circle and $0$ at every point of the slit; Lean proves that this function exists, is unique, and equals the elliptic formula of Section~\ref{S-sec:exactrate}. Part~(iii) is checked for a grid version of the estimator, and for the price record with the innovation variance in a known band.'''

FIG_EXACTRATE = r'''

\begin{figure}[!htbp]
  \centering
  \includegraphics[width=\linewidth]{fig_exactrate.pdf}
  \caption{The exponent of Theorem~\ref{n:exactrate}. Panel~A: $h(z)$, the harmonic measure of the unit circle at $z$ in the slit disk $\{|w| < 1\} \setminus [0, \bar r]$, from the elliptic formula of Section~\ref{S-sec:exactrate}, and the truncation exponent $\gamma(z) = \log(z/\bar r)/\log(1/\bar r)$, for $\bar r = 0.5$ and $0.7$; circles are walk-on-spheres estimates of $h$ ($2 \times 10^5$ paths each). Panel~B: at $\bar r = 0.7$, the worst-case error of the discretized convex program (optimal) and of truncation against the noise level $\delta$ of the record, which is of order $T^{-1/2}$; the fitted slopes match $h$ and $\gamma$, so the errors fall as $T^{-h/2}$ and $T^{-\gamma/2}$.}
  \label{fig:exactrate}
\end{figure}'''


def exactrate(t):
    if REV50:
        t = _rep(t, EXACTRATE_LEAN_OLD, EXACTRATE_LEAN_NEW)
    t = _rep(t, r'''in the realization above ($\bar r = 0.63$, $D_\theta = 0.953$) it is $(0.90, 0.93)$.''',
             r'''in the realization above ($\bar r = 0.63$, $D_\theta = 0.953$) it is $(0.90, 0.93)$ (Figure~\ref{fig:exactrate}A).''')
    t = _rep(t, r'''A discretized convex program illustrates the modulus that governs the rate.''',
             r'''A discretized convex program illustrates the modulus that governs the rate (Figure~\ref{fig:exactrate}B).''')
    anchor = r'''For a fixed number of groups at fixed spacing the model is finite-dimensional, and Theorem~\ref{n:cost} prices the spacing.'''
    return _rep(t, anchor, anchor + FIG_EXACTRATE)


def declarations(t):
    if AUTHORS_CHECKED_1129:
        return t
    anchor = r'''and take full responsibility for the content of the publication.'''
    return _rep(t, anchor, anchor + r''' Results added from 29 November 2026 (Theorem~\ref{n:exactrate}, Section~\ref{S-sec:exactrate}, and the statements revised on 1--2 December 2026 to match the Lean formalization) are still being checked by the authors.''')


def _tt(name):
    return '\\texttt{' + name.replace('_', '\\_\\allowbreak{}') + '}'


HARMONIC_NAMES = ['main_theorem_7_4_ii_harmonic', 'price_record_exact_rate_harmonic', 'error_record_exact_rate_harmonic',
                  'lemmaB_upper_modulus_harmonic']

SUPP_74_OLD = r'''Thm.~\ref{M-n:exactrate} & for finite populations, (i) from prices at rate $(\log T)^4T^{-\gamma(\bar r+\mu)/2}$, (ii) and (iii) from either record, (iii) for a grid version of the estimator;'''
SUPP_74_NEW = r'''Thm.~\ref{M-n:exactrate} & for finite populations, (i) from prices at rate $(\log T)^4T^{-\gamma(\bar r+\mu)/2}$, (ii) and (iii) from either record with $h$ the harmonic measure, (iii) for a grid version of the estimator;'''


def registers(doc, tech):
    """Revision 50 rows (build_short, after lean_closure_1202.registers): Theorem 7.4 with h the harmonic measure."""
    if not REV50:
        return doc, tech
    anchor = 'Lemma~B for real $K$ (' + _tt('lemmaB_upper_modulus_unconditional') + ');'
    tech = _rep(tech, anchor, anchor + ' (ii), (iii) and Lemma~B restated with $h$ the harmonic measure ('
                + ', '.join(_tt(n) for n in HARMONIC_NAMES) + ');')
    doc = _rep(doc, SUPP_74_OLD, SUPP_74_NEW)
    return doc, tech


DEMANET = r'''\item Demanet, L., Townsend, A., 2019. Stable extrapolation of analytic functions. \emph{Foundations of Computational Mathematics} 19(2), 297--331.'''


def references(t):
    anchor = r'''\item Donoho, D.L., 1994.'''
    return _rep(t, anchor, DEMANET + '\n\n' + anchor)


def overview(t):
    # the uniform-cut box gains a line, so the two rows below move down by 0.25
    for a, b in [('(ins) at (3.5, -6.9)', '(ins) at (3.5, -7.15)'), ('(lim) at (10.7, -6.9)', '(lim) at (10.7, -7.15)'),
                 ('(mag) at (7.1, -8.8)', '(mag) at (7.1, -9.05)'), ('at (-1.15, -8.8)', 'at (-1.15, -9.05)'),
                 ('at (-1.15, -5.85)', 'at (-1.15, -5.95)')]:
        t = _rep(t, a, b)
    return _rep(t, r'''in dealer equilibrium it lowers feedback on the principal branch (Thm.~\ref{n:eqcut})};''',
                r'''in dealer equilibrium it lowers feedback on the principal branch (Thm.~\ref{n:eqcut}), learned at the exact rate $T^{-h/2}$ (Thm.~\ref{n:exactrate})};''')


def main_text(t):
    t = abstract(t)
    t = overview(t)
    t = front_matter(t)
    t = move_intervention_figure(t)
    t = contributions(t)
    t = what_is_new(t)
    t = exactrate(t)
    t = declarations(t)
    t = references(t)
    return t
