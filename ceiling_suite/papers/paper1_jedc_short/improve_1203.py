"""Pass of 3 December 2026: notation and the fixes confirmed by the 3 December review (applied in build_short.py
after cut_1202c.split, so it sees the final main text, Online Supplement and Technical Appendix).

Notation. One symbol, one meaning, in the main text and wherever the supplement and appendix restate or prove the
same results:
- gamma keeps one meaning, the truncation exponent of Theorems n:eqcut and n:exactrate. The routing (relabeling) cost
  becomes c_R, and the separation of rescaled memory offsets becomes vartheta.
- h keeps one meaning, the harmonic measure. The equilibrium reweighting h(r), h_D becomes Upsilon_D, and the impulse
  response h_t becomes upsilon_t (the history h_t of Theorem n:univ is left as it is: it lives in its own section).
- A keeps one meaning, CARA risk aversion. The constants of Theorem n:passiveupper(i) become sans-serif A, B.
- In the crowding results the distortion cost k becomes c_d (k is the kernel) and the power slope beta becomes
  varpi (beta is a confidence level).
Every replacement is counted; a count that differs from the expected one stops the build.
"""
import re

STATS = {}
REPORT = False  # set True to print counts instead of asserting them


def _span(text, start, end, who):
    if text.count(start) != 1:
        raise SystemExit(f'improve_1203 [{who}]: start anchor not unique ({text.count(start)}): {start[:90]!r}')
    a = text.index(start)
    b = text.index(end, a + len(start)) + len(end)
    return a, b


def _sub(text, pattern, repl, n, who, start=None, end=None, literal=True):
    """Replace `pattern` by `repl` inside text[start-anchor:end-anchor] (or everywhere), expecting n replacements."""
    a, b = (0, len(text)) if start is None else _span(text, start, end, who)
    seg = text[a:b]
    literal = literal and not callable(repl)
    pat = re.escape(pattern) if literal else pattern
    new, k = re.subn(pat, (lambda m: repl) if literal else repl, seg)
    STATS[who] = STATS.get(who, 0) + k
    if REPORT:
        print(f'  {who}: {k} x {pattern[:60]!r}')
    elif n is not None and k != n:
        raise SystemExit(f'improve_1203 [{who}]: expected {n} replacement(s), found {k}: {pattern[:90]!r}')
    return text[:a] + new + text[b:]


# ---------------------------------------------------------------------------------------------- notation ---
CR = r'c_{\mathrm{R}}'


def _cr(m):
    s = m.string
    return (' ' if m.start() > 0 and s[m.start() - 1].isalpha() else '') + CR
SEP = r'\vartheta'
UPS = r'\Upsilon'
CD = r'c_{\mathrm{d}}'
PW = r'\varpi'

# impulse-response h (not the harmonic measure h(z), not the reweighting h_D, not B_h, C_h, D_h)
IMPULSE = r'((?<![A-Za-z\\_{])|(?<=[^\\A-Za-z]a)|(?<=k_m)|(?<=\{a)|(?<=\$a))h(?=_[0-9tsjLX]|_\{[^D]|\^[ABGR])'
IMPULSE_BARE = [(r'$h$ is the equilibrium response', r'$\upsilon$ is the equilibrium response'),
                (r'that $h$ is bounded', r'that $\upsilon$ is bounded'), (r'\|h\|_1', r'\|\upsilon\|_1'),
                (r'\Delta h=', r'\Delta \upsilon='), (r'Given $h$', r'Given $\upsilon$'),
                (r'estimate $h$', r'estimate $\upsilon$'), (r'plug-in $h$', r'plug-in $\upsilon$'),
                (r'$h = \kappa B', r'$\upsilon = \kappa B'), (r'r_i;h)', r'r_i;\upsilon)'),
                (r"\|h-h'\|", r"\|\upsilon-\upsilon'\|"), (r'|\Delta h|', r'|\Delta \upsilon|')]


def _impulse(text, who, n, start=None, end=None):
    text = _sub(text, IMPULSE, r'\\upsilon', n, who, start, end, literal=False)
    for s, new in IMPULSE_BARE:
        a, b = (0, len(text)) if start is None else _span(text, start, end, who)
        seg = text[a:b]
        k = seg.count(s)
        STATS[who + ' bare'] = STATS.get(who + ' bare', 0) + k
        text = text[:a] + seg.replace(s, new) + text[b:]
    return text


def notation(main, supp, tech):
    # 1. routing (relabeling) cost: gamma -> c_R ------------------------------------------------------------
    supp = _sub(supp, r'\gamma_{\mathrm{TRS}}', r'c_{\mathrm{TRS}}', 1, 'cR TRS')
    tech = _sub(tech, r'\gamma_{\mathrm{TRS}}', r'c_{\mathrm{TRS}}', 1, 'cR TRS')
    main = _sub(main, r'convex cost $\gamma$, tags lose all value as $\gamma \to 0$',
                rf'convex cost ${CR}$, tags lose all value as ${CR} \to 0$', 1, 'cR main intro')
    main = _sub(main, r'as the routing cost $\gamma \to 0$', rf'as the routing cost ${CR} \to 0$', 1, 'cR main table')
    main = _sub(main, r'\theta_{\mathcal{H}}, \gamma, \alpha_{\mathcal{H}}$', rf'\theta_{{\mathcal{{H}}}}, {CR}, \alpha_{{\mathcal{{H}}}}$',
                1, 'cR main notation')
    main = _sub(main, r'relabeling cost $\gamma$', rf'relabeling cost ${CR}$', 1, 'cR main notation')
    main = _sub(main, r'(?<=[A-Za-z])\\gamma(?![A-Za-z])|\\gamma(?![A-Za-z])', _cr, None, 'cR main relabel block',
                r'\textbf{Setting for Proposition~\ref{n:relabelmain}.}', r'\end{proposition}')
    supp = _sub(supp, r'(?<=[A-Za-z])\\gamma(?![A-Za-z])|\\gamma(?![A-Za-z])', _cr, None, 'cR supp relabel proof',
                r'\begin{proof}[Proof of Proposition~\ref{n:relabel}]', r'\end{proof}')
    supp = _sub(supp, r'(?<=[A-Za-z])\\gamma(?![A-Za-z])|\\gamma(?![A-Za-z])', _cr, None, 'cR supp relabel statement',
                r'\begin{proposition}[Disclosure when labels can be gamed]\label{n:relabel}', r'\end{proposition}')
    supp = _sub(supp, r'(?<=[A-Za-z])\\gamma(?![A-Za-z])|\\gamma(?![A-Za-z])', _cr, None, 'cR supp relabel consequences',
                r'The proof (Section~\ref{app:proofs}) yields three economic consequences.', '\n\n')
    tech = _sub(tech, r'(?<=[A-Za-z])\\gamma(?![A-Za-z])|\\gamma(?![A-Za-z])', _cr, None, 'cR tech relabel section',
                r'\section{The disclosure game with relabeling}', r'\paragraph{Many classes.}')
    # 2. separation of rescaled offsets: gamma -> vartheta ---------------------------------------------------
    main = _sub(main, r'compact class of $\gamma$-separated', rf'compact class of ${SEP}$-separated', 1, 'sep main')
    main = _sub(main, r'with $s$ $\gamma$-separated', rf'with $s$ ${SEP}$-separated', 1, 'sep main')
    supp = _sub(supp, r'\min_{i\ne j}|s_i-s_j|\ge\gamma>0', rf'\min_{{i\ne j}}|s_i-s_j|\ge{SEP}>0', 1, 'sep supp')
    supp = _sub(supp, r'(K,\mathcal S,\gamma,\omega_{\min}', rf'(K,\mathcal S,{SEP},\omega_{{\min}}', 2, 'sep supp')
    supp = _sub(supp, r'compact set of $\gamma$-separated', rf'compact set of ${SEP}$-separated', 1, 'sep supp')
    supp = _sub(supp, r'\gamma', SEP, None, 'sep supp esprit proof', r'On ordered, $\gamma$-separated nodes', r'\end{proof}')
    supp = _sub(supp, r's_{i+1} - s_i \ge \gamma', rf's_{{i+1}} - s_i \ge {SEP}', 1, 'sep supp shape')
    supp = _sub(supp, r'with $\gamma > 0$ and $0 < \omega_{\min}', rf'with ${SEP} > 0$ and $0 < \omega_{{\min}}', 1, 'sep supp shape')
    supp = _sub(supp, r's_{i+1}-s_i\ge\gamma', rf's_{{i+1}}-s_i\ge{SEP}', 1, 'sep supp shape proof')
    # 3. equilibrium reweighting: h(r), h_D -> Upsilon_D ------------------------------------------------------
    main = _sub(main, r'$\tilde{M} = h M$, where $h(r) = (D - \bar{a})/(D - r)$',
                rf'$\tilde{{M}} = {UPS}_D M$, where ${UPS}_D(r) = (D - \bar{{a}})/(D - r)$', 1, 'ups main')
    supp = _sub(supp, r'$\tilde M=h\,M$, where $h(r)=(D-\bar a)/(D-r)$',
                rf'$\tilde M={UPS}_D\,M$, where ${UPS}_D(r)=(D-\bar a)/(D-r)$', 1, 'ups supp')
    for doc in ('main', 'supp'):
        txt = main if doc == 'main' else supp
        txt = _sub(txt, r'(?<![A-Za-z\\])h_(D\b|\{D)', UPS.replace('\\', '\\\\') + r'_\1', None, f'ups {doc} h_D', literal=False)
        txt = _sub(txt, r'h_{0.8}', UPS + r'_{0.8}', None, f'ups {doc} h_0.8')
        if doc == 'main':
            main = txt
        else:
            supp = txt
    # 4. impulse response: h_t -> upsilon_t (regions without the harmonic measure or the history h_t) ----------
    main = _impulse(main, 'imp main thm cost', None, r'\begin{theorem}[The cost of composition]', r'\end{theorem}')
    main = _impulse(main, 'imp main proofs', None, r'\section{Proofs of Main Economic Results}', r'\end{document}')
    supp = _impulse(supp, 'imp supp front', None, r'\section{Model and motivating examples}', r'\section{Smooth-family lower bounds}')
    supp = _impulse(supp, 'imp supp shape proof', None, r'\emph{The response map.}', r'\section{Intervention loss')
    supp = _impulse(supp, 'imp supp eqcut', None, r'\section{The uniform cut and the pilot in equilibrium}', r'\section{The exact rate')
    supp = _sub(supp, r'unit-impulse response $(h_0, \dots, h_L)$', r'unit-impulse response $(\upsilon_0, \dots, \upsilon_L)$', 1, 'imp supp shape stmt')
    tech = _sub(tech, r'h_{2K}$, with $h^A_{2K}-h^B_{2K}', r'\upsilon_{2K}$, with $\upsilon^A_{2K}-\upsilon^B_{2K}', 1, 'imp tech')
    tech = _sub(tech, r"price response $h_t$ to a unit trade", r"price response $\upsilon_t$ to a unit trade", 1, 'imp tech')
    main = _sub(main, r'impulse-response coefficient ("tap") $\upsilon_{2K}$', r'impulse-response coefficient $\upsilon_{2K}$', 1, 'tap quote')
    supp = _sub(supp, r'$M = h^{-1} \tilde{M}$', rf'$M = {UPS}_D^{{-1}} \tilde{{M}}$', 1, 'ups supp inverse')
    supp = _sub(supp, r'(?<![A-Za-z\\])h\((?=\\nu|\\zeta|z\)|\\hat z)', r'\\upsilon(', 10, 'imp supp response map',
                r'\emph{The response map.}', r'\section{Intervention loss', literal=False)
    # 4b. autocovariance in the proof of Theorem n:passiveupper: gamma(u) -> R_x(u)
    main = _sub(main, r'\gamma(', r'R_x(', 4, 'Rx main proof', r'\section{Proofs of Main Economic Results}', r'\end{document}')
    # 5. return-autocovariance lag index in Theorem n:exactrate: c_h -> c_u -----------------------------------
    main = _sub(main, r"\hat c_h = -\sum_{i = h+1}^{L'} (i - h)\hat d_i", r"\hat c_u = -\sum_{i = u+1}^{L'} (i - u)\hat d_i", 1, 'cu main')
    main = _sub(main, r'$(\hat c_h)$', r'$(\hat c_u)$', 1, 'cu main')
    main = _sub(main, r'and $\hat c_h$ undoes', r'and $\hat c_u$ undoes', 1, 'cu main')
    supp = _sub(supp, r'$|c_h|\le C\rho^h$', r'$|c_u|\le C\rho^u$', 1, 'cu supp')
    supp = _sub(supp, r"c_h+\sum_{i=h+1}^{L'}(i-h)d_i=(L'-h+1)c_{L'}-(L'-h)c_{L'+1}", r"c_u+\sum_{i=u+1}^{L'}(i-u)d_i=(L'-u+1)c_{L'}-(L'-u)c_{L'+1}", 1, 'cu supp')
    supp = _sub(supp, r'E_c=\max_{0\le h\le L}|\hat c_h-c_h|', r'E_c=\max_{0\le u\le L}|\hat c_u-c_u|', 1, 'cu supp')
    # 6. constants of Theorem n:passiveupper(i): A, B -> sans-serif ---------------------------------------------
    main = _sub(main, r'$A = 8\kappa\bar W/\{(1 - \bar r)m^2\}$ and $B = \kappa\bar W/(1 - \bar r)$. With $L \ge (2/\ell)\log\{2(2A/\ell + B)/\epsilon\}$',
                r'$\mathsf A = 8\kappa\bar W/\{(1 - \bar r)m^2\}$ and $\mathsf B = \kappa\bar W/(1 - \bar r)$. With $L \ge (2/\ell)\log\{2(2\mathsf A/\ell + \mathsf B)/\epsilon\}$',
                1, 'AB main')
    main = _sub(main, r'= (AL + B)\bar r^L', r'= (\mathsf A L + \mathsf B)\bar r^L', 1, 'AB main proof')
    # 7. crowding: distortion cost k -> c_d, power slope beta -> varpi -----------------------------------------
    KPAT = r'(?<![A-Za-z\\_^{])k(?=(\^[24])?\s*(\\delta|\(\\delta|\\bigl|\\\{|\\delta_0))'
    BPAT = r'\\beta(?=(_2|\s*\\min|\^[24]|\s*\\sqrt\{\\bar|\s*L|\s*=\s*\\sqrt\{2\}\\phi))'
    blocks = [('main', r'\textbf{Setting for Theorem~\ref{n:crowding}.}', r'\end{theorem}'),
              ('supp', r'\begin{proof}[Proof of Theorem~\ref{n:recordvalue}]', r'\end{proof}'),
              ('supp', r'\begin{proof}[Proof of Theorem~\ref{n:paradox}]', r'\end{proof}'),
              ('supp', r'\begin{theorem}[The surveillance paradox]\label{n:paradox}', r'\label{n:recordvalue}'),
              ('supp', r'\label{n:recordvalue}', r'\end{theorem}'),
              ('supp', r'\begin{proposition}[Surveillance and hiding]', r'\section{Do the rates survive real market noise?}')]
    for doc, s, e in blocks:
        txt = main if doc == 'main' else supp
        txt = _sub(txt, KPAT, CD.replace('\\', '\\\\'), None, f'cd {doc} {s[:40]}', s, e, literal=False)
        txt = _sub(txt, BPAT, PW.replace('\\', '\\\\'), None, f'pw {doc} {s[:40]}', s, e, literal=False)
        txt = _sub(txt, r'k_g(', r'c_{\mathrm{d},g}(', None, f'cdg {doc} {s[:40]}', s, e)
        if doc == 'main':
            main = txt
        else:
            supp = txt
    return main, supp, tech


# ------------------------------------------------------------------------------- fixes confirmed on 3 Dec ---
NEW_REFS = [
    r"\item Chen, J., 1995. Optimal rate of convergence for finite mixture models. \emph{Annals of Statistics} 23(1), 221--233.",
    r"\item Easley, D., Kiefer, N.M., O'Hara, M., Paperman, J.B., 1996. Liquidity, information, and infrequently traded stocks. \emph{Journal of Finance} 51(4), 1405--1436.",
    r"\item Hasbrouck, J., 1991. Measuring the information content of stock trades. \emph{Journal of Finance} 46(1), 179--207.",
    r"\item Kukacka, J., Barunik, J., 2017. Estimation of financial agent-based models with simulated maximum likelihood. \emph{Journal of Economic Dynamics and Control} 85, 21--45.",
    r"\item Kyle, A.S., 1985. Continuous auctions and insider trading. \emph{Econometrica} 53(6), 1315--1335.",
    r"\item Liu, P., Ammari, H., 2023. Super-resolution of positive near-colliding point sources. \emph{Information and Inference: A Journal of the IMA} 12(4), 3087--3111.",
    r"\item Moitra, A., 2015. Super-resolution, extremal functions and the condition number of Vandermonde matrices. In: \emph{Proceedings of the 47th Annual ACM Symposium on Theory of Computing}, 821--830.",
    r"\item Nguyen, X., 2013. Convergence of latent mixing measures in finite and infinite mixture models. \emph{Annals of Statistics} 41(1), 370--400.",
    r"\item Trefethen, L.N., 2020. Quantifying the ill-conditioning of analytic continuation. \emph{BIT Numerical Mathematics} 60(4), 901--915.",
]
ORPHAN_REF = r"\item Wu, C.-H., Wang, T.-Y., 2020."


def _references(main):
    a = main.index(r'\section*{References}')
    b = main.index(r'\end{', a)
    body = main[a:b]
    if ORPHAN_REF in body:
        i = body.index(ORPHAN_REF)
        j = body.find('\n\\item ', i + 1)
        body = body[:i] + (body[j + 1:] if j >= 0 else body[body.index('\n', i) + 1:])
        STATS['orphan ref removed'] = 1
    for ref in NEW_REFS:
        key = ref[6:].lower()
        items = [m.start() for m in re.finditer(r'^\\item ', body, flags=re.M)]
        pos = next((p for p in items if body[p + 6:].lower() > key), None)
        if pos is None:
            raise SystemExit(f'improve_1203: no place for {ref[:40]}')
        body = body[:pos] + ref + '\n\n' + body[pos:]
        STATS['refs added'] = STATS.get('refs added', 0) + 1
    return main[:a] + body + main[b:]


ABSTRACT_NEW = (
    r"A supervisor can measure how strongly a market feeds back on its own prices long before it can say which traders "
    r"produce the feedback. We show where that line falls and what crossing it costs. In a linear market, and in a "
    r"stationary equilibrium with inventory-averse dealers, every public outcome depends on the trading algorithms only "
    r"through one aggregate, their feedback kernel. With persistence, impact and a memory bound known, one passive record "
    r"of pricing errors shows whether a uniform cut in feedback trading meets a stability ceiling, at a rate free of how "
    r"similar the traders are. Deciding from that record whether halting one class does the same can take of order "
    r"$(\Delta\eta)^{-(4K-2)}$ observations for $K$ classes whose memories lie within $\Delta\eta$, even near "
    r"instability. Verified class records remove this penalty for the classes' weights, and a pilot of the halt removes "
    r"it after the fact. When dealer impact responds, the uniform cut still lowers feedback in the principal equilibrium "
    r"but can raise it in another, and its effect is learned at a slower rate whose exponent we characterize; an "
    r"estimator that uses the price record, with the dealer primitives known, attains it. Relabeling erodes class records "
    r"and untagged surveillance can provoke crowding, which favors audit trails that link accounts to owners. Formal "
    r"versions of the main theorems, for finite populations, are machine-checked in Lean~4.")


def fixes(main, supp, tech, authors_checked):
    S = _sub
    # abstract (under 250 words; tags cover weights; the rate needs the dealer primitives)
    a = main.index(r'\begin{abstract}')
    a = main.index(r'\noindent', a) + len(r'\noindent') + 1
    b = main.index(r'\end{abstract}', a)
    main = main[:a] + ABSTRACT_NEW + '\n' + main[b:]
    # introduction
    main = S(main, r'Verified class records (tags) remove the penalty before a halt, and a pilot removes it after (Theorems~\ref{n:separation}(iv) and~\ref{n:pilot}).',
             r'Verified class records (tags) remove the penalty for class weights before a halt, though memory rates still cost $(\Delta\eta)^{-2}$ (Theorem~\ref{n:separation}(iv)), and a pilot removes it after the halt (Theorem~\ref{n:pilot}).', 1, 'W3 intro')
    main = S(main, r"drives the supervisor's information to zero. A supervisor that optimizes",
             r"drives the supervisor's information to zero, provided the test's information grows faster than the square of the distance between memories, as we assume. When stakes are high and the record is long, a supervisor that optimizes", 1, 'T2 m3 intro')
    main = S(main, r'An estimator that uses prices alone attains this rate.',
             r'An estimator that uses the price record, with the dealer primitives and the memory bound known, attains this rate.', 1, 'W4 intro')
    main = S(main, r'Prices alone suffice in principle.', r'Given those primitives, prices alone suffice in principle.', 1, 'W4 intro')
    main = S(main, r'A small quadratic trading charge is an example; proportional taxes and binding caps cannot be calibrated this way (Proposition~\ref{S-thm:instruments}).',
             r'A small quadratic trading charge is an example. A tax that drives desks to exit, or a binding cap, puts a kink in the incidence, and evaluating it to an accuracy of order $\Delta\eta$ can then take $(\Delta\eta)^{-(4K-2)}$ observations (Proposition~\ref{S-thm:instruments}).', 1, 'T1 intro')
    main = S(main, r'smooth trading charges can be evaluated from prices; proportional taxes and binding caps cannot (Prop.~\ref{S-thm:instruments})',
             r'smooth trading charges can be evaluated from prices; exit-inducing taxes and binding caps cannot, to accuracy of order $\Delta\eta$ (Prop.~\ref{S-thm:instruments})', 1, 'T1 figure')
    main = S(main, r'When feedback is large, a halt chosen from prices misses the ceiling by $0.024$ to $0.084$ of budget (Table~\ref{tab:stakes}); in daily Taiwan data tags carry about $5 \times 10^5$ times the information of prices per stock-day (Section~\ref{sec:taiwan})',
             r'In a two-class construction with large feedback, a halt chosen from prices can miss the ceiling by $0.024$ to $0.084$ of budget (Table~\ref{tab:stakes}); in daily Taiwan development data, under a common impact that the data reject, tags carry about $5 \times 10^5$ times the information of prices per stock-day (Section~\ref{sec:taiwan})', 1, 'E5 E7 figure')
    main = S(main, r'Locally no estimator beats it, up to logarithms, and one that uses prices alone attains it (Theorem~\ref{n:exactrate}).',
             r'Locally no estimator beats it, up to logarithms, and one that uses the price record, given the dealer primitives and the memory bound, attains it (Theorem~\ref{n:exactrate}).', 1, 'W4 new')
    main = S(main, r'it is the two-constants theorem (Nevanlinna, 1970).',
             r'it is the two-constants theorem (Nevanlinna, 1970). In an annulus it is Hadamard' + "'" + r's three-circles theorem, whose exponent is our truncation exponent $\gamma$ (Section~\ref{sec:eqcutsec}); Trefethen (2020) quantifies this ill-conditioning of analytic continuation.', 1, 'J2 new')
    main = S(main, r'Scripts check every number of the Taiwan evidence (Section~\ref{sec:taiwan}) against the saved result files and every fact of the supervisory episodes (Section~\ref{sec:beyond}) against the official documents, and ball arithmetic certifies the values quoted in the numerical checks of Theorems~\ref{n:eqcut} and~\ref{n:exactrate}.',
             r'Scripts check every number of the Taiwan evidence (Section~\ref{sec:taiwan}) against the saved result files or the registered protocols, and check that the figures quoted for the supervisory episodes (Section~\ref{sec:beyond}) appear in the official documents cited; ball arithmetic certifies the roots and budgets in the examples after Theorem~\ref{n:eqcut} and the values of $h$ and $\gamma$ tabulated in Section~\ref{S-sec:exactrate}.', 1, 'W6 verification')
    main = S(main, r'pre-cut reduced form, or prices alone &', r'pre-cut reduced form, or the price record (primitives known) &', 1, 'W4 table')
    # literature
    main = S(main, r'(Boswijk et al., 2007; Franke and Westerhoff, 2012; Lux and Zwinkels, 2018).',
             r'(Boswijk et al., 2007; Franke and Westerhoff, 2012; Lux and Zwinkels, 2018), and Kukacka and Barunik (2017) estimate such models by simulated maximum likelihood.', 1, 'J7 lit')
    main = S(main, r'Heinrich and Kahn (2018) and Wu and Yang (2020) give the minimax rate for finite mixtures with near-colliding components, and Batenkov et al.\ (2021) the analogous rate for super-resolution of point sources.',
             r'Slow rates for finite mixtures go back to Chen (1995) and Nguyen (2013). Heinrich and Kahn (2018) and Wu and Yang (2020) give the minimax rate for finite mixtures with near-colliding components, Batenkov et al.\ (2021) the analogous rate for super-resolution of point sources, and Liu and Ammari (2023) the rates for positive sources.', 1, 'J7 lit')
    main = S(main, r'feeds a long autoregression (Berk, 1974) into Prony' + "'" + r's method.',
             r'feeds a long autoregression (Berk, 1974) into Prony' + "'" + r's method, whose conditioning Moitra (2015) analyzes.', 1, 'J7 lit')
    main = S(main, r'(Frino et al., 2010; Linnainmaa and Saar, 2012).',
             r'(Frino et al., 2010; Linnainmaa and Saar, 2012), and classic models identify the composition of informed and uninformed trading from order flow (Hasbrouck, 1991; Easley et al., 1996).', 1, 'J7 lit')
    # model and sufficiency
    main = S(main, r'At the sub-millisecond horizon of a continuous book, racing and cancellation break additive aggregation (Section~\ref{T-sec:latency_batch}).',
             r'At the sub-millisecond horizon of a continuous book, racing and cancellation break additive aggregation.', 1, 'W5 model')
    main = S(main, r'We first embed the feedback population in a strategic market.',
             r'We first embed the feedback population in a strategic market with an insider, noise traders and a dealer, as in Kyle (1985).', 1, 'J3 Kyle')
    main = S(main, r'so sufficiency extends, via the aggregate flow map, to arbitrary nonlinear or profit-switching populations (Section~\ref{S-sec:suff}).',
             r'so for arbitrary nonlinear or profit-switching populations the aggregate flow map is the sufficient object, though no kernel represents it.', 1, 'T m13')
    main = S(main, r'two inventory equilibria with identical primitives $(A, \sigma_F^2, \sigma_\xi^2, \bar{a})$ that differ only in their feedback-trader composition form a pair requiring',
             r'there exist two inventory equilibria with identical primitives $(A, \sigma_F^2, \sigma_\xi^2, \bar{a})$ that differ only in their feedback-trader composition and form a pair requiring', 1, 'T m5')
    main = S(main, r'With the primitives of the realization in Section~\ref{S-sec:eqcut}, both equilibrium roots satisfy part~(iv).',
             r'With the primitives of the realization in Section~\ref{S-sec:eqcut}, both equilibrium roots satisfy part~(iv) numerically; the proof covers a root common to the two economies, and at the principal root their roots differ slightly.', 1, 'T m5')
    # cost section
    main = S(main, r'Telling them apart takes of order $\sigma^2\Delta^{-(4K-2)}$ observations.',
             r'Telling them apart takes of order $\Delta^{-(4K-2)}$ passive observations.', 1, 'T m11')
    # supervision
    main = S(main, r'A small quadratic trading charge reduces the budget through a smooth function of memory, so its effect can be estimated from a passive pricing-error record. A proportional tax can break that smoothness even when no desk exits. A tax that drives desks to exit, or a binding turnover cap, puts a kink in the incidence, so evaluating it inherits the $(\Delta\eta)^{-(4K-2)}$ lower bound (Proposition~\ref{S-thm:instruments}).',
             r'A small quadratic trading charge reduces the budget through a smooth function of memory, so its effect can be estimated from a passive pricing-error record. A proportional tax can make the coefficients of its incidence fail square-summability even when no desk exits, but so does the budget itself, which Theorem~\ref{n:passiveupper}(i) learns at a near-parametric rate; this alone does not make the tax hard to evaluate. A tax that drives desks to exit, or a binding turnover cap, puts a kink in the incidence: populations that prices cannot tell apart can then have budget reductions that differ by order $\Delta\eta$, so evaluating the instrument to that accuracy inherits the $(\Delta\eta)^{-(4K-2)}$ lower bound (Proposition~\ref{S-thm:instruments}).', 1, 'T1 supervision')
    main = S(main, r'Theorem~\ref{n:thm_inventory}(i) then makes the post-cut equilibria the roots of',
             r'Theorem~\ref{n:thm_inventory}(i) then makes the post-cut low-impact equilibria (impact $\kappa_-(D)$) the roots of', 1, 'T m4')
    main = S(main, r'The test' + "'" + r's power depends on the alternative only through $J$.',
             r'The test' + "'" + r's power depends on the alternative only through $J$; in~(ii), $\varpi$ and $\bar J$ are positive constants of its power envelope ($\varpi = \sqrt2\,\phi(z_\alpha)$ and $\bar J = z_\alpha^2/2$ for a one-sided Gaussian test). The form of $J$ is an assumption. For a symmetric pair against the single group at their mean, Theorem~\ref{S-prop:passive}(i) gives divergence of order $\delta^4$, which bounds the divergence to the closest null from above; the matching lower bound is not proved.', 1, 'T2 W7 crowding')
    main = S(main, r'and surveillance without them is self-defeating against strategic traders.',
             r'and surveillance without them can be self-defeating against strategic traders.', 1, 'T2 takeaway')
    # magnitudes
    main = S(main, r'Feedback is then $40\%$ to $70\%$ of the budget, against $0.2\%$ in Taiwan (Section~\ref{sec:taiwan}).',
             r'Feedback is then $40\%$ to $70\%$ of the budget, against about $0.2\%$ in Taiwan, where most of the budget is persistence that the detrending filter creates (Section~\ref{sec:taiwan}).', 1, 'E4 stakes')
    main = S(main, r'Approaching instability shortens the record by a factor of about $15$, a bounded gain (Proposition~\ref{S-prop:nearcrit}), and leaves it far beyond any daily sample.',
             r'Raising the budget by scaling impact shortens the record by a factor of about $15$, mostly because feedback' + "'" + r's share of the budget rises; nearness to instability alone gains a factor of $1.35$ to $2.3$ (Table~\ref{tab:years}). The record stays far beyond any daily sample.', 1, 'T m10 stakes')
    main = S(main, r'we take the decision problem of Theorems~\ref{n:cost} and~\ref{T-n:dual} to daily class-tagged',
             r'we take the decision problem of Theorem~\ref{n:cost} to daily class-tagged', 1, 'W5 taiwan')
    main = S(main, r"the range widens to $[0, 0.028]$, the cap on each class's contribution.",
             r"the range widens to $[0, 0.028]$, the cap on each class's contribution. The cap, not the record, sets this upper end; with the tighter cap $2\max_c|\hat H_c|$ the range is $[0, 0.0027]$.", 1, 'E4 range')
    main = S(main, r'feedback contributes $0.0017$ to a budget of $0.97$.',
             r'feedback contributes $0.0017$ to a budget of $0.97$, most of which is persistence that the detrending filter creates (footnote~\ref{fn:persist}).', 1, 'E4 scale')
    main = S(main, r"its pre-specified diagnostic attributes the gain to reverse causality.''",
             r"its pre-specified diagnostic attributes the gain to reverse causality.'' A post hoc reading, not part of the registered text: by the registered rule the check itself is inconclusive (Table~\ref{S-tab:p1t_all}), since its interval contains both zero and the smallest effect of interest, and at the power computed next it can neither confirm nor exclude feedback of the estimated size.", 1, 'E6 holdout')
    main = S(main, r'The trust response in Table~\ref{tab:taiwan} therefore has no out-of-sample support.',
             r'The trust response in Table~\ref{tab:taiwan} therefore has no out-of-sample support. Two other registered outcomes are adverse to the calibration: the per-stock foreign persistence estimates are mostly above one, outside the stationary range, and the registered quantitative prediction shows no agreement, with few usable stocks (Table~\ref{S-tab:p1t_all}).', 1, 'E9 holdout')
    main = S(main, r'Other predictions fail as often as they pass: of $23$ recorded outcomes, $11$ pass, and all are reported.',
             r'Of the $21$ recorded class-report outcomes, $9$ pass, and all are reported. Two of them, a return-forecast check (fail) and a state-tracking check (pass), were exploratory and not registered; of the $19$ registered ones, $8$ pass. One registered pass, the root-$T$ shrinkage of an interval, holds for any regular estimator, and the Binance counts come from one venue and overlapping periods, so they are not independent replications. Two semi-synthetic noise-injection checks also pass.', 1, 'E1 E2 E8 scorecard')
    main = S(main, r'\paragraph{Economic takeaway.} When feedback is a large share of the budget, a halt chosen from prices misses the ceiling by $0.024$ to $0.084$ of budget in Table~\ref{tab:stakes}, while the uniform cut meets it. In daily Taiwan data feedback is small, but tags carry about $5 \times 10^5$ times the information of prices about composition per stock-day, which is the gap the separation is about.',
             r'\paragraph{Economic takeaway.} In the two-class construction of Table~\ref{tab:stakes}, where feedback is a large share of the budget and the ceiling lies between the two post-halt budgets, a halt chosen from prices misses the ceiling by $0.024$ to $0.084$ of budget, while the uniform cut meets it. In daily Taiwan development data feedback is small, and, under the common impact that the data reject, tags carry about $5 \times 10^5$ times the information of prices about composition per stock-day ($10^5$ to $10^7$ across specifications), which is the gap the separation is about.', 1, 'E5 E7 takeaway')
    # conclusion
    main = S(main, r'Separating closely spaced trader classes, by contrast, costs of order', r'Separating closely spaced trader classes, by contrast, can cost of order', 1, 'W m10')
    main = S(main, r'On a lower branch a uniform cut raises the budget, so the default needs the market to sit on the principal equilibrium. Smooth quadratic charges can likewise be evaluated from pricing errors alone, unlike proportional taxes and binding caps (Proposition~\ref{S-thm:instruments}).',
             r'Near a lower root where $\partial_D F < 0$, a small uniform cut raises the budget, so the default needs the market to sit on the principal equilibrium. Smooth quadratic charges can likewise be evaluated from pricing errors alone; for taxes that drive desks out and for binding caps, accuracy of order $\Delta\eta$ can cost $(\Delta\eta)^{-(4K-2)}$ observations (Proposition~\ref{S-thm:instruments}).', 1, 'T1 m1 conclusion')
    main = S(main, r'Third, tags are fragile when traders respond to them. Routing orders across labels erodes them, and untagged surveillance invites crowding that a longer record does not undo (Theorems~\ref{S-n:paradox} and~\ref{S-n:recordvalue}).',
             r'Third, class records have strategic limits: routing orders across labels erodes their value (Proposition~\ref{n:relabelmain}), and, when the test' + "'" + r's information grows faster than quadratically in the distance between memories, surveillance without them invites crowding that a longer record does not undo (Theorem~\ref{n:crowding}).', 1, 'W m2 T2 conclusion')
    # declarations
    main = S(main, r'During the preparation of this work the authors used generative AI tools (Claude, ChatGPT and Gemini) to assist with code, Lean~4 formalization and language editing.',
             r'During the preparation of this work the authors used generative AI tools (Claude, ChatGPT and Gemini). The tools wrote code and Lean~4 files, drafted and revised theorem statements, proofs and text, and compared formal with prose statements; Theorem~\ref{n:exactrate} and its proof were first drafted with an AI tool. Checks by AI tools are not independent review.', 1, 'W2 AI declaration')
    if not authors_checked:
        main = S(main, r'All authors approved the final manuscript.',
                 r'Author approval of the final manuscript is pending: the material listed in the AI declaration below as still being checked has not yet been confirmed by the authors.', 1, 'W1 approval')
        main = S(main, r'Results added from 29 November 2026 (Theorem~\ref{n:exactrate}, Section~\ref{S-sec:exactrate}, and the statements revised on 1--2 December 2026 to match the Lean formalization) are still being checked by the authors.',
                 r'Material added or revised from 29 November 2026 is still being checked by the authors, including Theorem~\ref{n:exactrate}, Figure~\ref{fig:exactrate} and Section~\ref{S-sec:exactrate}, Section~\ref{sec:beyond}, and the statements revised on 1--3 December 2026, among them those revised to match the Lean formalization.', 1, 'W2 still checked')
        supp = S(supp, r'the authors reviewed the output (Main Declarations).',
                 r'the authors are reviewing the output; what they have not yet checked is listed in the Main Declarations.', 1, 'W1 supp')
    main = _references(main)
    # supplement and technical appendix
    supp = S(supp, r'(commit \texttt{})', r'(commit \texttt{a52ceea})', 1, 'E3 commit')
    supp = S(supp, r'(Main Appendix~\ref{M-app:proofs}), whereas', r'(as in the proof of Proposition~\ref{prop:endogenous_supervisor}(i)), whereas', 1, 'W7 pointer')
    supp = S(supp, r'Binance class ratios (13 tests): 5 pass, 7 fail and 1 is not supported (11 of 23 recorded outcomes pass).',
             r'Binance class ratios (11 registered tests and 2 exploratory checks): of the registered tests 4 pass, 6 fail and 1 is not supported; of the exploratory checks, run on data already opened, one passes (state tracking, explained by the persistence of the target) and one fails (return forecasts). Of the 21 class-report outcomes 9 pass, 8 of the 19 registered.', 1, 'E1 supp')
    supp = S(supp, r'quoted values of $h$ and $\gamma$ certified by ball arithmetic', r'values of $h$ and $\gamma$ tabulated in Section~\ref{sec:exactrate} certified by ball arithmetic', 1, 'W6 supp register')
    tech = S(tech, r'Binance class ratios (13 tests) & Binance class ratios, 30 markets & before data (from 24 October 2026) & 5 pass, 7 fail, 1 not supported (scorecard: 11 of 23 recorded outcomes pass)',
             r'Binance class ratios (11 registered tests; 2 exploratory checks) & Binance class ratios, 30 markets & registered tests before data (from 24 October 2026); exploratory checks on data already opened & registered: 4 pass, 6 fail, 1 not supported; exploratory: 1 pass, 1 fail (scorecard: 9 of 21 class-report outcomes pass, 8 of 19 registered)', 1, 'E1 tech')
    tech = S(tech, r'quoted values of $h$ and $\gamma$ certified by ball arithmetic', r'values of $h$ and $\gamma$ tabulated in Section~\ref{S-sec:exactrate} certified by ball arithmetic', 1, 'W6 tech register')
    return main, supp, tech


def anon_supplement(text):
    """The anonymous copy names no commit of the authors' repository."""
    return _sub(text, r'(commit \texttt{a52ceea})', r'(commit identifier withheld for review)', 1, 'E3 anon')


# ---------------------------------------------------------------------------------------------------------------
# Lean scope (Lean auditor findings 1-5, 7-9, confirmed against the Lean sources). The claims register said three
# results were "checked in full" while a step of each was on paper. Revisions 58 and 60 now prove Theorem 4.2 and
# Proposition 7.6 as stated, so they stay in the list. Revision 59 proves the stability clause of Theorem 5.1 except
# for signed weights that are small only in the norm of part (iv); that theorem moves to a row that says so.

def _tt(name):
    return r'\texttt{' + name.replace('_', r'\_\allowbreak{}') + '}'


def lean_scope(main, supp, tech):
    who = 'lean_scope'
    # Supplement register. Theorem 4.2 and Proposition 7.6 stay in the "checked in full" list: Revisions 58 and 60 state
    # and prove them whole. Theorem 5.1 leaves the list, with a row that names the one step still on paper (Revision 59
    # proves the stability clause for positive populations and for signed weights of small total variation).
    supp = _sub(supp, r"Thm.~\ref{M-n:ident}; Thm.~\ref{M-n:thm_inventory}; ", r"Thm.~\ref{M-n:ident}; ", 1, who)
    rows = (r"Thm.~\ref{M-n:thm_inventory} & first-order conditions in both directions, innovation, benchmark, "
            r"Stieltjes invariance in~(iii), uniform small-feedback expansion in~(iv); Schur stability for positive "
            r"weights with rates below $D$, and for signed weights of small total variation & --- & stability in~(iv) "
            r"for signed weights that are small only in the norm of that part\\" + '\n')
    supp = _sub(supp, r"Thm.~\ref{thm:fragility} & discriminant positivity", rows + r"Thm.~\ref{thm:fragility} & discriminant positivity", 1, who)
    supp = _sub(supp, r"(1,454 named declarations; the axiom audit is in the replication archive)",
                r"(1,454 named declarations; the axiom audit is in the replication archive) and to the standalone revision "
                r"files compiled beside it, each with its own axiom receipt", 1, who)
    supp = _sub(supp, r"(iii) from prices: innovation variance in a known band",
                r"(i), and (iii) from prices: innovation variance in a known band", 1, who)

    # Technical Appendix register: the same results, with declaration names.
    tech = _sub(tech, r"p1\_\allowbreak{}kalman\_\allowbreak{}state\_\allowbreak{}first\_\allowbreak{}minimal\_\allowbreak{}dimension}) & --- & ---\\",
                r"p1\_\allowbreak{}kalman\_\allowbreak{}state\_\allowbreak{}first\_\allowbreak{}minimal\_\allowbreak{}dimension}); "
                r"identical probe responses if and only if identical flow maps (" + _tt('p1_general_identification_iff')
                + r"), and equilibrium flows agree at every horizon if and only if the merged measures coincide ("
                + _tt('p1_eq_unbounded_horizon_merged') + r"); the theorem as one statement, for the price path that "
                r"model~\eqref{M-eq:baseline} produces from each probe sequence (" + _tt('thm_4_2_what_prices_identify')
                + r") & --- & ---\\", 1, who)
    tech = _sub(tech, r"first-order conditions, innovation, benchmark,",
                r"first-order conditions, sufficient and necessary (" + _tt('p1_inventory_necessity')
                + r"), innovation, benchmark,", 1, who)
    tech = _sub(tech, r"p1\_\allowbreak{}inventory\_\allowbreak{}small\_\allowbreak{}feedback\_\allowbreak{}uniform}) & --- & ---\\",
                r"p1\_\allowbreak{}inventory\_\allowbreak{}small\_\allowbreak{}feedback\_\allowbreak{}uniform}); Schur "
                r"stability of the state dynamics for positive weights with rates below $D$ ("
                + _tt('inventory_equilibrium_schur_stable') + r", from " + _tt('p1_eq_stability_K')
                + r") and for signed weights of small total variation (" + _tt('inventory_schur_stable_of_abs')
                + r") & --- & stability in~(iv) for signed weights that are small only in the norm of that part "
                r"(continuity of eigenvalues)\\", 1, who)
    tech = _sub(tech, r"\texttt{tag\_\allowbreak{}welfare\_\allowbreak{}identity}) & --- & none beyond the model\\",
                r"\texttt{tag\_\allowbreak{}welfare\_\allowbreak{}identity}); the game, its value $V_C$ and the whole "
                r"proposition (" + ', '.join(_tt(n) for n in (
                    'tag_welfare_isGreatest', 'hiding_share_interior_of_optimal', 'tagValue_continuousOn',
                    'tagValue_strictMonoOn', 'tagValue_tendsto_zero', 'tagValue_tendsto_audit', 'tagValue_lt_audit',
                    'audit_dominates_iff', 'cutoff_existsUnique'))
                + r") & --- & none beyond the model\\", 1, who)
    tech = _sub(tech, r"\texttt{lipschitz\_transfer}) & none beyond the stated model\\",
                r"\texttt{lipschitz\_transfer}); the optimal policy, $V_C$ and its continuity, monotonicity and limits "
                r"(Revision~60, \texttt{tag\_welfare\_isGreatest} and the results listed in "
                r"Table~\ref{tab:claims_full}) & none beyond the stated model\\", 1, who)
    tech = _sub(tech, r"(1,454 named declarations; axiom audit in \nolinkurl{formal_verification_receipt.json})",
                r"(1,454 named declarations; axiom audit in \nolinkurl{formal_verification_receipt.json}) and to the "
                r"standalone revision files compiled beside it, each with its own axiom receipt", 1, who)

    # Main text: hypotheses the Lean statements use and the theorems did not state.
    main = _sub(main, r"Parts~(i)--(iii) are machine-checked for finite populations, (iii) with a bound on the $(2K-1)$th "
                r"derivative of $g(r)/(z - r)$ as a hypothesis.",
                r"Parts~(i)--(iii) are machine-checked for finite populations, except the example in~(i), which is "
                r"numerical; (iii) takes a bound on the $(2K-1)$th derivative of $g(r)/(z - r)$ and $\Delta\eta$ small "
                r"as hypotheses.", 1, who)
    main = _sub(main, r"Then, with probability at least $1 - 3\beta$, the estimate",
                r"Then, for $T$ large enough, with probability at least $1 - 3\beta$, the estimate", 1, who)
    main = _sub(main, r"Here $C$ depends only on $(\beta, m, \mu, \nu, \delta_1, \bar r, W_{\min}, \bar W)$ and the dealer primitives,",
                r"Here $C$ and the threshold for $T$ depend only on $(\beta, m, \mu, \nu, \delta_1, \bar r, W_{\min}, \bar W)$, "
                r"the cut $\theta$ and the dealer primitives,", 1, who)
    main = _sub(main, r"Part~(iii) is checked for a grid version of the estimator, and for the price record with the "
                r"innovation variance in a known band.",
                r"Part~(iii) is checked for a grid version of the estimator; the checks from prices, in~(i) and~(iii), "
                r"take the innovation variance in a known band.", 1, who)
    return main, supp, tech


def apply(main, supp, tech):
    import ssrn_1202
    main, supp, tech = fixes(main, supp, tech, ssrn_1202.AUTHORS_CHECKED_1129)
    main, supp, tech = notation(main, supp, tech)
    main, supp, tech = lean_scope(main, supp, tech)
    return main, supp, tech
