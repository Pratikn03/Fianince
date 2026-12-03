"""Pass of 3 December 2026 (fourth): final edit for the SSRN posting (applied in build_short.py after lit_1203b).

The first author asked for a last pass on three points: no false theorem, the paper's question as the core, and
novelty. No theorem statement, proof or number changes in this pass. What changes:

1. The question as the core. The abstract said "Three results follow" while the introduction answers four questions.
   The abstract now states the question and gives four answers in the introduction's order, with the same claims and
   no new ones. The conclusion opens by restating the question and says what crossing the line takes.

2. Novelty. A second literature check (3 December 2026; every entry below was confirmed on Crossref or arXiv) found
   work the paper did not cite that bears on what it claims as new:
   - sharp worst-case power laws for analytic continuation (Grabovsky and Hovsepyan 2020, 2021; Brown and Grabovsky
     2024), next to which Theorem n:exactrate has to be placed; Grabovsky (2022) on reconstructing Stieltjes functions;
   - equilibrium models with price-responsive traders that take the population as given (Noh 2026; Leclere and
     Rosenbaum 2026);
   - recovering trading activity from public data with models trained on tagged data (Ibikunle et al. 2024);
     classifying algorithms from order records (Yang et al. 2015); Germany's algorithm-tagging rule (Coombs 2016).
   The introduction now says that the power law is known and that the paper adds the reduction of an equilibrium
   policy question to that problem and its statistical rate. A new table (tab:known) sets each main result beside the
   closest known results; its caption says that the paper claims only the last column. The supplement gets a short
   paragraph that states the modulus of Section S18 as a continuation problem (Parseval) and names the difference.

3. Page caps. These additions add pages. The first author's instruction for this posting was that SSRN has no page
   limit and that no result is to be cut, so the caps in test_jedc_audit_runner.py (checks 37 and 38) are raised
   there, with a dated comment.

Every edit is anchored on existing text; a missing or repeated anchor stops the build.
"""
STATS = {}


def _rep(t, old, new, who):
    n = t.count(old)
    if n != 1:
        raise SystemExit(f'final_1203d [{who}]: expected 1 occurrence, found {n}: {old[:100]!r}')
    STATS[who] = 1
    return t.replace(old, new)


# ---------------------------------------------------------------- abstract: the question and four answers
ABS_A_OLD = (r'''We show where that line falls and what crossing it costs. In a linear market, and in a stationary '''
             r'''equilibrium with inventory-averse dealers, every public outcome depends on the trading algorithms only '''
             r'''through one aggregate, their feedback kernel. Three results follow. First, with persistence, impact and a '''
             r'''memory bound known, one passive record of pricing errors shows whether a uniform cut in feedback trading '''
             r'''meets a stability ceiling, at a rate that does not depend on how similar the traders are. Second, deciding '''
             r'''from that record whether halting one class does the same can take of order''')
ABS_A_NEW = (r'''We ask where that line falls and what it costs to cross it, and give four answers. First, in a linear '''
             r'''market, and in a stationary equilibrium with inventory-averse dealers, every public outcome depends on the '''
             r'''trading algorithms only through one aggregate, their feedback kernel. Second, the aggregate is cheap to '''
             r'''learn and its composition is not. With persistence, impact and a memory bound known, one passive record of '''
             r'''pricing errors shows whether a uniform cut in feedback trading meets a stability ceiling, at a rate that '''
             r'''does not depend on how similar the traders are. Deciding from that record whether halting one class does '''
             r'''the same can take of order''')
ABS_B_OLD = (r'''even near instability. Verified class records remove this penalty for the classes' weights, and a pilot of '''
             r'''the halt removes it after the fact. Third, when dealer impact responds, the uniform cut still lowers '''
             r'''feedback in the principal equilibrium but can raise it in another, and its effect is learned at a slower '''
             r'''rate whose exponent we characterize. Relabeling erodes class records and untagged surveillance can provoke '''
             r'''crowding, which favors audit trails that link accounts to owners. Formal versions''')
ABS_B_NEW = (r'''even near instability. Third, a supervisor can cross the line with verified class records, which remove '''
             r'''this penalty for the classes' weights, or with a pilot of the halt, which removes it after the fact. But '''
             r'''relabeling erodes class records and untagged surveillance can provoke crowding, which favors audit trails '''
             r'''that link accounts to owners. Fourth, when dealer impact responds, the uniform cut still lowers feedback '''
             r'''in the principal equilibrium but can raise it in another, and its effect is learned at a slower rate '''
             r'''whose exponent we characterize. Formal versions''')

# ---------------------------------------------------------------- introduction
TABLES_OLD = r'''Figure~\ref{fig:overview} summarizes the argument, and Table~\ref{tab:summary} the results.'''
TABLES_NEW = (r'''Figure~\ref{fig:overview} summarizes the argument, and Table~\ref{tab:summary} the results; '''
              r'''Table~\ref{tab:known} sets them beside the closest known results.''')

NEW_OLD = (r'''Demanet and Townsend (2019) give sharp rates for extrapolating an analytic function from perturbed '''
           r'''equispaced samples on an interval. What we add is that, for a market-wide cut in equilibrium, the error '''
           r'''exponent is $h/2$,''')
NEW_NEW = (r'''Demanet and Townsend (2019) give sharp rates for extrapolating an analytic function from perturbed '''
           r'''equispaced samples on an interval. Sharp power laws for the worst case are known too. Grabovsky and '''
           r'''Hovsepyan (2020, 2021) derive optimal exponents for continuing analytic functions that are bounded in a '''
           r'''Hilbert-space norm and small on a curve. Brown and Grabovsky (2024) do so for extrapolating completely '''
           r'''monotone functions, which are transforms of positive measures, as the Stieltjes transform of a positive '''
           r'''population is. We do not claim the power law. What we add is the reduction of a policy question in an '''
           r'''equilibrium market to such a problem, and its statistical answer: for a market-wide cut in equilibrium, '''
           r'''the error exponent in the record length is $h/2$,''')

# ---------------------------------------------------------------- related literature
FEEDBACK_OLD = r'''Sentana and Wadhwani, 1992).'''
FEEDBACK_NEW = (r'''Sentana and Wadhwani, 1992). Noh (2026) puts momentum and contrarian traders who respond to prices into '''
                r'''a continuous-time Kyle model, and Lecl\`ere and Rosenbaum (2026) study a mean-field equilibrium in which '''
                r'''price impact depends on aggregate positions, not on who holds them. Both take the population as given. '''
                r'''We ask what the price record reveals about it.''')

TYPES_OLD = r'''Our lower bounds say when that cannot succeed at any feasible record length.'''
TYPES_NEW = (r'''Our lower bounds say when that cannot succeed at any feasible record length. Ibikunle et al.\ (2024) train '''
             r'''such a map on proprietary exchange data that identify high-frequency traders, in line with the value we '''
             r'''assign to tags.''')

TOOLS_OLD = r'''The modulus characterization of linear functionals builds on Donoho (1994).'''
TOOLS_NEW = (r'''The modulus characterization of linear functionals builds on Donoho (1994). For Theorem~\ref{n:exactrate} '''
             r'''the modulus is a worst-case analytic continuation problem of the kind Grabovsky and Hovsepyan (2020, 2021) '''
             r'''solve, with the total variation of the population in place of a Hilbert-space bound '''
             r'''(Section~\ref{S-sec:exactrate}). Grabovsky (2022) reconstructs Stieltjes functions from approximate values '''
             r'''at measured frequencies.''')

ALGOS_OLD = r'''and Menkveld (2016) surveys high-frequency trading.'''
ALGOS_NEW = (r'''and Menkveld (2016) surveys high-frequency trading. Yang et al.\ (2015) classify trading algorithms from '''
             r'''the limit orders each trader submits.''')

CAT_OLD = r'''across venues (Securities and Exchange Commission, 2012).'''
CAT_NEW = (r'''across venues (Securities and Exchange Commission, 2012). Germany's High-Frequency Trading Act requires '''
           r'''algorithmically generated orders to be tagged with the algorithm that produced them (Coombs, 2016), a class '''
           r'''record in the sense of Section~\ref{sec:supervision}.''')

_COLS = (r'''@{}>{\raggedright\arraybackslash}p{2.9cm}>{\raggedright\arraybackslash}p{5.7cm}'''
         r'''>{\raggedright\arraybackslash}p{6.9cm}@{}''')
KNOWN_TABLE = r'''

Table~\ref{tab:known} collects the comparison.

\begin{table}[!htbp]
\centering\small
\caption{Closest known results and what this paper adds. The middle column lists results we do not claim; our claims are in the last column.}\label{tab:known}
\begin{tabular}{''' + _COLS + r'''}
\toprule
Result & Closest known results & What this paper adds \\
\midrule
Prices depend on the traders only through the feedback kernel (Theorems~\ref{n:suff}, \ref{n:ident}, \ref{n:thm_inventory}, \ref{n:thm_eqreduced}) & Aggregate dynamics depend on a distribution of micro coefficients (Granger, 1980; Zaffaroni, 2004). Observational equivalence and sufficient statistics for policy (Sargent, 1976; Chetty, 2009). & The aggregate is a closed-loop object. It is sufficient for every public outcome under arbitrary causal strategies of the insider and the dealer, and noiseless prices identify it. Sufficiency and the cost of composition both hold when dealers set impact in equilibrium. \\
\addlinespace
The aggregate is cheap to learn; composition can cost $(\Delta\eta)^{-(4K-2)}$ observations (Theorems~\ref{n:cost}, \ref{n:passiveupper}) & That rate is the minimax rate for mixtures with near-colliding components (Heinrich and Kahn, 2018; Wu and Yang, 2020) and for super-resolution of point sources (Batenkov et al., 2021; Liu and Ammari, 2023). & The same rate for one closed-loop price record, observed passively or probed, at a fixed stability margin. Approaching instability lowers the cost of a passive record by at most a bounded factor, and the budget is learned at a near-parametric rate whatever the spacing. \\
\addlinespace
A uniform cut is evaluated from prices; a targeted halt needs class records or a pilot (Theorems~\ref{n:separation}, \ref{n:pilot}; Proposition~\ref{n:target}) & Market-wide policies need a reduced-form aggregate and targeted ones need structure (Marschak, 1953; Chetty, 2009). Decisions under ambiguity (Manski, 2000). & The price of that structure in observations: what one price record can decide, what verified class records and a pilot remove, and that without tags the uniform cut is minimax over labelings. \\
\addlinespace
With equilibrium impact, the cut's effect is learned at exponent $h/2$ and no faster (Theorems~\ref{n:eqcut}, \ref{n:exactrate}) & Stability exponents of analytic continuation are harmonic measures (Nevanlinna, 1970). Sharp worst-case power laws (Grabovsky and Hovsepyan, 2020, 2021; Brown and Grabovsky, 2024). Extrapolation from samples and its conditioning (Demanet and Townsend, 2019; Trefethen, 2020). & The reduction of an equilibrium policy question to continuation from the unit circle to the post-cut root, and its statistical rate: a lower bound over populations in the record length, and an estimator from prices that attains it up to logarithms. \\
\addlinespace
Class records have strategic limits (Proposition~\ref{n:relabelmain}, Theorem~\ref{n:crowding}) & Costly state falsification (Lacker and Weinberg, 1989; Crocker and Morgan, 1998). Manipulation muddles the signals a principal relies on (Frankel and Kartik, 2019, 2022; Perez-Richet and Skreta, 2022). & Tags lose all value as the cost of relabeling falls to zero. Against a fixed untagged test, a high-stakes algorithm crowds toward its neighbor's memory and drives the test's information to zero, under the growth condition of Theorem~\ref{n:crowding}; a supervisor that optimizes then stops monitoring or randomizes. \\
\bottomrule
\end{tabular}
\end{table}'''
DISC_OLD = r'''Perez-Richet and Skreta, 2022).''' + '\n\n' + r'''\section{Model and Notation}'''
DISC_NEW = r'''Perez-Richet and Skreta, 2022).''' + KNOWN_TABLE + '\n\n' + r'''\section{Model and Notation}'''

# ---------------------------------------------------------------- conclusion: the question, answered
CONC_OLD = (r'''Prices tell a supervisor how much feedback a market carries, not who carries it. Under mechanical price '''
            r'''impact''')
CONC_NEW = (r'''We asked where the line falls between what a supervisor can read from prices and what it cannot, and what '''
            r'''it costs to cross it. The line runs between the aggregate and its composition. Prices tell a supervisor '''
            r'''how much feedback a market carries, not who carries it. Under mechanical price impact''')
CROSS_OLD = '\n\n' + r'''We draw three policy conclusions.'''
CROSS_NEW = (r''' Crossing the line takes verified class records or a pilot of the restriction, and each has limits.'''
             + '\n\n' + r'''We draw three policy conclusions.''')

# ---------------------------------------------------------------- references (main text), each placed before an existing item
REFS = (
    (r'\item Budish, E., Cramton, P., Shim, J., 2015.',
     r'\item Brown, H.J., Grabovsky, Y., 2024. On feasibility of extrapolation of completely monotone functions. '
     r'\emph{SIAM Journal on Mathematical Analysis} 56(6), 7713--7747.'),
    (r'\item Crocker, K.J., Morgan, J., 1998.',
     r'\item Coombs, N., 2016. What is an algorithm? Financial regulation in the era of high-frequency trading. '
     r'\emph{Economy and Society} 45(2), 278--302.'),
    (r'\item Granger, C.W.J., 1980.',
     r'\item Grabovsky, Y., 2022. Reconstructing Stieltjes functions from their approximate values: A search for a needle '
     r'in a haystack. \emph{SIAM Journal on Applied Mathematics} 82(4), 1135--1166.' + '\n\n'
     r'\item Grabovsky, Y., Hovsepyan, N., 2020. Explicit power laws in analytic continuation problems via reproducing '
     r'kernel Hilbert spaces. \emph{Inverse Problems} 36(3), 035001.' + '\n\n'
     r'\item Grabovsky, Y., Hovsepyan, N., 2021. Optimal error estimates for analytic continuation in the upper '
     r'half-plane. \emph{Communications on Pure and Applied Mathematics} 74(1), 140--171.'),
    (r'\item Ing, C.-K., Wei, C.-Z., 2005.',
     r'\item Ibikunle, G., Moews, B., Muravyev, D., Rzayev, K., 2024. Data-driven measures of high-frequency trading. '
     r'Working paper, arXiv:2405.08101.'),
    (r'\item Leipus, R., Oppenheim, G., Philippe, A., Viano, M.-C., 2006.',
     r'\item Lecl\`ere, J., Rosenbaum, M., 2026. Mean-field equilibrium of heterogeneous agents under market impact. '
     r'Working paper, arXiv:2609.03115.'),
    (r'\item Oymak, S., Ozay, N., 2019.',
     r'\item Noh, E., 2026. A continuous-time Kyle model with price-responsive traders. Working paper, arXiv:2601.09872.'),
    (r'\item Zaffaroni, P., 2004.',
     r'\item Yang, S.Y., Qiao, Q., Beling, P.A., Scherer, W.T., Kirilenko, A.A., 2015. Gaussian process-based algorithmic '
     r'trading strategy identification. \emph{Quantitative Finance} 15(10), 1683--1703.'),
)

# ---------------------------------------------------------------- supplement: the modulus as a continuation problem
SUPP_OLD = r'''These factors tend to one.''' + '\n\n' + r'''\paragraph{Lemma A (lower bound on the modulus).}'''
SUPP_NEW = (r'''These factors tend to one.''' + '\n\n'
            r'''\paragraph{Relation to known power laws.} On the unit circle $G_\nu(w) = \sum_{t \ge 0} k_t(\nu)w^{-(t+1)}$, '''
            r'''so by Parseval's identity $\|k(\nu)\|_2$ is the $L^2$ norm of $G_\nu$ on the circle with respect to '''
            r'''normalized arc length. Thus $\omega_z$ asks how large a function analytic off the slit can be at $z$ when it '''
            r'''is small in $L^2$ on the unit circle and bounded globally. \citet{grabovsky2020,grabovsky2021} solve '''
            r'''problems of this kind under Hilbert-space bounds and find sharp power laws. Here the global bound is the '''
            r'''total variation of the representing measure, under which $G_\nu$ need not be bounded near the slit. '''
            r'''Lemmas~A and~B below show that for real $z \in (\bar r, 1)$ the exponent is the harmonic measure $h(z)$, up '''
            r'''to logarithms.''' + '\n\n' + r'''\paragraph{Lemma A (lower bound on the modulus).}''')
SUPP_BIB_OLD = r'''\bibitem[Hinich(1982)]{hinich1982}'''
SUPP_BIB_NEW = (r'''\bibitem[Grabovsky and Hovsepyan(2020)]{grabovsky2020} Grabovsky, Y., and N. Hovsepyan (2020). Explicit '''
                r'''power laws in analytic continuation problems via reproducing kernel Hilbert spaces. \emph{Inverse '''
                r'''Problems} 36(3), 035001.''' + '\n'
                r'''\bibitem[Grabovsky and Hovsepyan(2021)]{grabovsky2021} Grabovsky, Y., and N. Hovsepyan (2021). Optimal '''
                r'''error estimates for analytic continuation in the upper half-plane. \emph{Communications on Pure and '''
                r'''Applied Mathematics} 74(1), 140--171.''' + '\n'
                r'''\bibitem[Hinich(1982)]{hinich1982}''')


def apply(main, supp):
    main = _rep(main, ABS_A_OLD, ABS_A_NEW, 'abstract_question')
    main = _rep(main, ABS_B_OLD, ABS_B_NEW, 'abstract_four_answers')
    main = _rep(main, TABLES_OLD, TABLES_NEW, 'intro_table_pointer')
    main = _rep(main, NEW_OLD, NEW_NEW, 'intro_power_laws')
    main = _rep(main, FEEDBACK_OLD, FEEDBACK_NEW, 'lit_price_responsive')
    main = _rep(main, TYPES_OLD, TYPES_NEW, 'lit_trained_on_tags')
    main = _rep(main, TOOLS_OLD, TOOLS_NEW, 'lit_continuation')
    main = _rep(main, ALGOS_OLD, ALGOS_NEW, 'lit_classify_algorithms')
    main = _rep(main, CAT_OLD, CAT_NEW, 'lit_algorithm_tagging')
    main = _rep(main, DISC_OLD, DISC_NEW, 'table_known')
    main = _rep(main, CONC_OLD, CONC_NEW, 'conclusion_question')
    main = _rep(main, CROSS_OLD, CROSS_NEW, 'conclusion_crossing')
    for i, (anchor, item) in enumerate(REFS):
        main = _rep(main, anchor, item + '\n\n' + anchor, f'ref_{i}')
    supp = _rep(supp, SUPP_OLD, SUPP_NEW, 'supp_relation')
    supp = _rep(supp, SUPP_BIB_OLD, SUPP_BIB_NEW, 'supp_bib')
    return main, supp
