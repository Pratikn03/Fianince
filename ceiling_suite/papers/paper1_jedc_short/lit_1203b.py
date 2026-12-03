"""Pass of 3 December 2026 (second): literature check and a clearer abstract (applied in build_short.py after
improve_1203.apply, on the final main text).

A screen of 961 papers (four searches: algorithmic trading and stability; identifying trader types and mixture rates;
trader identity, anonymity and audit trails; AI trading agents) was compared with the reference list. Four works the
paper did not cite bear on its claims and are added, each with a sentence that says how it relates:
- Balcau et al. (2024): recovering trader types from public data;
- Zhai (2026): wallet identities on a decentralized exchange improve return forecasts. This lies outside the paper's
  common-public-signal benchmark, and the text says so;
- Dou et al. (2025) and Paulin et al. (2019): learning algorithms and flash-crash contagion with known algorithms.
The abstract keeps its claims and is reordered into three numbered results; one clause is dropped (attainment of the
slower rate), which the introduction and Theorem n:exactrate state. One duplicated sentence of the introduction goes.
Every edit is anchored on existing text; a missing anchor stops the build.
"""
STATS = {}


def _rep(t, old, new, who):
    n = t.count(old)
    if n != 1:
        raise SystemExit(f'lit_1203b [{who}]: expected 1 occurrence, found {n}: {old[:100]!r}')
    STATS[who] = 1
    return t.replace(old, new)


ABS_OLD_A = (r'''In a linear market, and in a stationary equilibrium with inventory-averse dealers, every public outcome depends on '''
             r'''the trading algorithms only through one aggregate, their feedback kernel. With persistence, impact and a memory '''
             r'''bound known, one passive record of pricing errors shows whether a uniform cut in feedback trading meets a '''
             r'''stability ceiling, at a rate free of how similar the traders are. Deciding from that record whether halting one '''
             r'''class does the same can take of order''')
ABS_NEW_A = (r'''In a linear market, and in a stationary equilibrium with inventory-averse dealers, every public outcome depends on '''
             r'''the trading algorithms only through one aggregate, their feedback kernel. Three results follow. First, with '''
             r'''persistence, impact and a memory bound known, one passive record of pricing errors shows whether a uniform cut '''
             r'''in feedback trading meets a stability ceiling, at a rate that does not depend on how similar the traders are. '''
             r'''Second, deciding from that record whether halting one class does the same can take of order''')
ABS_OLD_B = (r'''When dealer impact responds, the uniform cut still lowers feedback in the principal equilibrium but can raise it '''
             r'''in another, and its effect is learned at a slower rate whose exponent we characterize; an estimator that uses the '''
             r'''price record, with the dealer primitives known, attains it.''')
ABS_NEW_B = (r'''Third, when dealer impact responds, the uniform cut still lowers feedback in the principal equilibrium but can '''
             r'''raise it in another, and its effect is learned at a slower rate whose exponent we characterize.''')

DUP_OLD = (r'''The modulus characterization of linear functionals builds on Donoho (1994), and our estimators adapt classical '''
           r'''tools to the closed loop (Section~\ref{sec:lit_tools}). We do not claim those results.''')
DUP_NEW = r'''Our estimators adapt classical tools to the closed loop (Section~\ref{sec:lit_tools}). We do not claim those results.'''

HET_OLD = r'''faces the same identification question in nonlinear models.'''
HET_NEW = (r'''faces the same identification question in nonlinear models. Machine-learning work tries to recover the mix of '''
           r'''trader types from public prices and volume (Balcau et al., 2024). Our lower bounds say when that cannot succeed at '''
           r'''any feasible record length.''')

MICRO_OLD = r'''Sanders et al.\ (2009), by contrast, document weak predictive content of large-trader positions in agricultural futures.'''
MICRO_NEW = (r'''Sanders et al.\ (2009), by contrast, document weak predictive content of large-trader positions in agricultural '''
             r'''futures. On a decentralized exchange that publishes wallet addresses, Zhai (2026) finds that wallet histories '''
             r'''improve short-horizon return forecasts beyond anonymous order-book data. That is informed order flow, which lies '''
             r'''outside the common-public-signal benchmark of the next sentence.''')

ALGO_OLD = r'''and Stein (2009) analyzes it.'''
ALGO_NEW = (r'''and Stein (2009) analyzes it. Dou et al.\ (2025) and Paulin et al.\ (2019) study collusion and flash-crash '''
            r'''contagion among algorithms known to the modeller; we ask what a supervisor can learn about them.''')

REFS = (  # (the existing item the new one is placed before, the new item)
    (r'\item Batenkov, D., Goldman, G., Yomdin, Y., 2021.',
     r'\item Balcau, A.-B., S\'anchez-Betancourt, L., Sarkadi, S., Ventre, C., 2024. Detecting collective liquidity taking '
     r'distributions. In: \emph{Proceedings of the 5th ACM International Conference on AI in Finance}, 504--512.'),
    (r'\item Easley, D., Kiefer, N.M., O',
     r'\item Dou, W.W., Goldstein, I., Ji, Y., 2025. AI-powered trading, algorithmic collusion, and price efficiency. NBER '
     r'Working Paper 34054.'),
    (r'\item Perez-Richet, E., Skreta, V., 202',
     r'\item Paulin, J., Calinescu, A., Wooldridge, M., 2019. Understanding flash crash contagion and systemic risk: A '
     r'micro--macro agent-based approach. \emph{Journal of Economic Dynamics and Control} 100, 200--229.'),
)
ZHAI = (r'\item Zhai, D., 2026. Public trader identity: Adverse selection and return predictability. Working paper, '
        r'arXiv:2608.04373.')


def main_text(t):
    t = _rep(t, ABS_OLD_A, ABS_NEW_A, 'abstract_first_second')
    t = _rep(t, ABS_OLD_B, ABS_NEW_B, 'abstract_third')
    t = _rep(t, DUP_OLD, DUP_NEW, 'duplicate_sentence')
    t = _rep(t, HET_OLD, HET_NEW, 'lit_types')
    t = _rep(t, MICRO_OLD, MICRO_NEW, 'lit_identity')
    t = _rep(t, ALGO_OLD, ALGO_NEW, 'lit_algorithms')
    for i, (anchor, item) in enumerate(REFS):
        t = _rep(t, anchor, item + '\n\n' + anchor, f'ref_{i}')
    a = t.index(r'\item Zaffaroni, P., 2004.')
    b = t.index('\n', a)
    t = t[:b] + '\n\n' + ZHAI + t[b:]
    STATS['ref_zhai'] = 1
    return t
