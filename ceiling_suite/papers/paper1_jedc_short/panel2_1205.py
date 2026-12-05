"""Revision pass of 5 December 2026, second round of the blind panel (AI review passes, not independent review).

Applied by master_1204.apply after panel_1205 and before signoff_1204. Each replacement names the round-2 defect it
answers (R2-nnn literature, R3-nnn economics, R4-nnn econometrics, R5-nnn editing). Every replacement is counted.
Every new number in the verified Taiwan section has a claim in taiwan_numbers_1202.json. The reports are kept outside
the public repository (BLIND_PANEL_REVIEW_ROUND2.md is git-ignored).
"""

STATS = {}


def _sub(text, old, new, who, count=1):
    n = text.count(old)
    if n != count:
        raise SystemExit(f'panel2_1205 [{who}]: expected {count} of {old[:80]!r}, found {n}')
    STATS[who] = STATS.get(who, 0) + 1
    return text.replace(old, new)


def _apply(text, pairs, doc):
    for item in pairs:
        old, new, who = item[:3]
        text = _sub(text, old, new, f'{doc} {who}', item[3] if len(item) > 3 else 1)
    return text


MAIN = [
    # R2-001: identification is classical once the loop is inverted
    (r"and noiseless prices identify it despite the loop.",
     r"and, with persistence and impact known, noiseless prices identify it: the loop inverts, and identification is "
     r"Lewbel's (1994) result with the uniqueness of a minimal realization (Ho and Kalman, 1966).", 'R2-001 Table 2'),
    # R2-002: the reversal is at a root whose stability is not established
    (r"in the principal equilibrium but can raise it in another,",
     r"in the principal equilibrium but can raise it at a lower root, whose stability we do not establish,",
     'R2-002 abstract'),
    (r"(we make no dynamic stability claim for the other roots, and set aside the high-impact dealer roots)",
     r"(we make no dynamic stability claim for the other roots, whose reversed comparative statics the "
     r"correspondence principle associates with instability under adjustment dynamics not modeled here "
     r"(Samuelson, 1947; Echenique, 2002); and we set aside the high-impact dealer roots)", 'R2-002 sec 5'),
    # R2-003
    (r"Theorem~\ref{n:passiveupper} feeds a long autoregression (Berk, 1974) into a Prony-type method;",
     r"Theorem~\ref{n:passiveupper} feeds a long autoregression (Berk, 1974; nonasymptotic bounds in Goldenshluger and "
     r"Zeevi, 2001) into a Prony-type method, with constants uniform in the number and spacing of groups;",
     'R2-003 sec 2.3'),
    # R2-004: the paper is a theory paper; where the barrier binds is open
    (r"The exercise is an illustration, not a test.",
     r"The exercise is an illustration, not a test: the contribution is theoretical, feedback is about $0.2\%$ of the "
     r"budget in the one market we measure, and where the barrier binds is open and needs account-level data from a "
     r"high-feedback market.", 'R2-004 intro'),
    # R2-006: the Hawkes papers, described as they are
    (r"Hawkes-process studies measure the endogeneity of price moves by a branching ratio below one (Filimonov and "
     r"Sornette, 2012; Hardiman et al., 2013), a counterpart of our budget $S < 1$, and find it hard to pin down near "
     r"criticality;",
     r"Hawkes-process studies measure the endogeneity of price moves by a branching ratio below one, a counterpart of "
     r"our budget $S < 1$; they disagree on whether markets sit near criticality (Filimonov and Sornette, 2012; "
     r"Hardiman et al., 2013), and the ratio is hard to calibrate there (Filimonov and Sornette, 2015);",
     'R2-006 sec 2.2'),
    # R2-007
    (r"Inspection games (Avenhaus et al., 2002)", r"Inspection games (Tsebelis, 1989; Avenhaus et al., 2002)",
     'R2-007', 2),
    # R2-010
    (r"Brogaard et al.\ (2014) use Nasdaq", r"Hendershott et al.\ (2011) and Hasbrouck and Saar (2013) measure "
     r"algorithmic activity from public message data, which lies outside our price-only benchmark. Brogaard et al.\ "
     r"(2014) use Nasdaq", 'R2-010 sec 2.4'),
    # R2-012
    (r"in the spirit of Chan and Wei (1988)", r"in the spirit of Chan and Wei (1987)", 'R2-012 sec 2.3'),
    # R2-013: the route to the rate
    (r"What we add is the reduction of a policy question in an equilibrium market to such a "
     r"problem and its statistical answer:",
     r"What we add is the reduction of a policy question in an equilibrium market to such a problem and its "
     r"statistical answer, by Donoho's (1994) modulus route applied to a dependent record:", 'R2-013 what is new'),
    # R3-001: what the uniform cut falls on
    (r"It idealizes market-wide measures whose incidence does not depend on who trades; no instrument in force does "
     r"exactly this,",
     r"It idealizes market-wide measures that fall alike on feedback flow, whoever trades it, and spare dealers and "
     r"non-feedback flow: scaling every account alike would change only units and leave the equilibrium unchanged, "
     r"and cutting dealers' capacity moves the market toward the fold of Theorem~\ref{S-thm:fragility}. No instrument "
     r"in force does exactly this,", 'R3-001 sec 7.1'),
    (r"First, for an idealized instrument that scales every group's flow by a known factor with rules fixed,",
     r"First, for an idealized instrument that scales every feedback group's flow by a known factor, with rules fixed "
     r"and dealers and non-feedback flow spared,", 'R3-001 sec 9'),
    # R3-002
    (r"A small quadratic trading charge is an example when desks share known preference parameters;",
     r"A small quadratic trading charge is an example when desks share known preference parameters, in partial "
     r"equilibrium (Section~\ref{sec:realinstruments});", 'R3-002 intro'),
    (r"Smooth quadratic charges can likewise be evaluated from pricing errors alone when desks share known "
     r"preferences;",
     r"Smooth quadratic charges can likewise be evaluated from pricing errors alone when desks share known "
     r"preferences, in partial equilibrium;", 'R3-002 sec 9'),
    # R3-003 with R2-011
    (r"which depends on the population only through $S_M$ (we do not state the rate of its plug-in estimate).",
     r"which depends on the population only through $S_M$ (we do not state the rate of its plug-in estimate); the "
     r"fold is a liquidity spiral in the sense of Brunnermeier and Pedersen (2009). The ceiling is a reduced-form "
     r"prudential target, not derived from a welfare criterion: with mechanical impact it bounds the loop's distance "
     r"from instability, and in equilibrium the distance to the fold is the relevant margin.", 'R3-003 sec 7.4'),
    # R3-005
    (r"arbitrageurs who trade against it have negative weights.",
     r"arbitrageurs who trade against it have negative weights. Positive-feedback groups buy above the fundamental and "
     r"are not shown to profit; their rules are assumed, not derived (De Long et al., 1990).", 'R3-005 sec 3'),
    # R3-009
    (r"Prices recorded how violent the feedback was, not who produced it.",
     r"Prices recorded the size and speed of the move, not who produced it.", 'R3-009 sec 8.3'),
    (r"In both episodes the aggregate was visible in prices, and the composition took",
     r"In both episodes the size of the move was visible in prices, and the composition took", 'R3-009 sec 8.3'),
    (r"In the 2010 and 2014 episodes the aggregate was visible in prices", r"In the 2010 and 2014 episodes the size "
     r"of the move was visible in prices", 'R3-009 takeaway'),
    # R4-003
    (r"while from raw returns our calibration needs more than $4 \times 10^8$ observations",
     r"while from raw returns an extrapolation from $20$ simulated records suggests of order $10^8$ to $10^9$ "
     r"observations", 'R4-003 intro'),
    # R4-005
    (r"each fit uses three or four points.", r"each fit uses three or four points (one or two residual degrees of "
     r"freedom).", 'R4-005 sec 6.2'),
    # R4-006 (numbers checked by verify_taiwan_numbers.py)
    (r"the per-stock foreign persistence estimates are mostly above one, outside the stationary range,",
     r"the per-stock foreign persistence estimates lie outside $(-1, 1)$ for $286$ of $293$ stocks (median $2.54$, "
     r"interquartile range $[-5.54, 6.69]$),", 'R4-006 sec 8.2'),
    # R4-007
    (r"shows no agreement, with few usable stocks (Table~\ref{S-tab:p1t_all}).",
     r"shows no agreement, with few usable stocks (Table~\ref{S-tab:p1t_all}). By calendar year the gain meets the "
     r"registered criterion in 2019, 2020 and 2021, and not in 2022 ($0.0141$) or 2023 ($-0.0158$).", 'R4-007 sec 8.2'),
    # R4-008 with R5-005
    (r"($10^5$ to $10^7$ across specifications)",
     r"(about $2 \times 10^5$ to $3 \times 10^7$ across specifications and runs; $1.7 \times 10^5$ to $4.1 \times 10^7$ "
     r"in a parameter bootstrap)", 'R4-008 R5-005', 2),
    # R4-009
    (r"($199$ date-block resamples, record moments held fixed)",
     r"($199$ date-block resamples; the record's moments are held fixed, so the interval is conditional on the "
     r"realized record)", 'R4-009 sec 8.2'),
    # R4-010
    (r"and dealers' negative $w_D$ lies outside the positive class.",
     r"and dealers' negative $w_D$, like the foreign distributed-lag kernel with its negative first lag, lies outside "
     r"the positive class.", 'R4-010 sec 8.2'),
    # R4-017
    (r"(300 stocks, 270,060 stock-days;", r"(300 stocks; 270,060 stock-days in the price equation and 271,260 in the "
     r"rule equations;", 'R4-017 Table 6'),
    # R5-002: the repository, without a link (the authors' rule); its history is available on request
    (r"(registered by a commit to the authors' public repository, not with a third-party registry;",
     r"(self-registered by a time-stamped commit to the authors' repository, whose history is available on request, "
     r"not with a third-party registry;", 'R5-002 intro'),
    (r"(its protocol committed to the authors' public repository after the holdout period had ended",
     r"(its protocol committed to the authors' repository, whose history is available on request, after the holdout "
     r"period had ended", 'R5-002 sec 8.2'),
    # R5-006
    (r"thirty-two million returns do not", r"$32$ million returns do not", 'R5-006'),
    # R5-007
    (r"proves the headline results (Theorems~\ref{n:suff}, \ref{thm:what-id}, \ref{n:passiveupper}, "
     r"\ref{n:separation}, \ref{n:eqcut} and~\ref{n:pilot}).",
     r"proves the headline results (Theorems~\ref{n:suff}, \ref{thm:what-id}, \ref{n:passiveupper}, "
     r"\ref{n:separation}(i)--(iii), \ref{n:eqcut}(i)--(ii) and~\ref{n:pilot}).", 'R5-007 roadmap'),
    # R5-008
    (r"Formalizing the proofs led us to restate Theorem~\ref{n:passiveupper} with the constants Lean proves and to add "
     r"a cost condition to Theorem~\ref{n:crowding}(iii).",
     r"Theorem~\ref{n:passiveupper} states the constants Lean proves, and Theorem~\ref{n:crowding}(iii) carries the "
     r"cost condition the formal proof needs.", 'R5-008'),
    # R5-021 (and page budget): the footnote no longer repeats the bullet
    (r"\footnote{Passive capital absorbs $(1-\bar{a})H_{t-1}$ at the start of date $t$, generation-$t$ dealers hold "
     r"$H_t$ into $t+1$, and spreads or convex trading fees rule out round-trip manipulation (Huberman and Stanzl, "
     r"2004; Section~\ref{S-sec:mixed_sign}).}",
     r"\footnote{Spreads or convex trading fees rule out round-trip manipulation (Huberman and Stanzl, 2004; "
     r"Section~\ref{S-sec:mixed_sign}).}", 'R5-021'),
    # R1-009 (round 2): the deterrence result needs the high stakes of part (ii)
    (r"one that also values the distortion it deters, at $v_c$ per unit, monitors under commitment for large $N$",
     r"one that also values the distortion it deters, at $v_c$ per unit, monitors under commitment and high stakes "
     r"for large $N$", 'R1-009 Thm 7.7'),
    # R1-005 (round 2)
    (r"each tagged group lowers the exponent by four (Theorem~\ref{S-thm:partial}).",
     r"while at least two groups stay untagged, each tagged group lowers the exponent by four "
     r"(Theorem~\ref{S-thm:partial}).", 'R1-005 sec 7.7'),
    # R1-013 (round 2)
    (r"\emph{Composition.} Consider the compact class of Theorem~\ref{n:cost}(iii): rates",
     r"\emph{Composition.} Consider the compact class of Theorem~\ref{n:cost}(iii), with $r_c$ and $\Delta\eta$ known: "
     r"rates", 'R1-013 Thm 6.2(ii)'),
    # R5-026
    (r"and nor has the response of", r"and neither has the response of", 'R5-026'),
    (r"with an estimated kernel the equilibrium results are not shown.",
     r"we do not derive the equilibrium when dealers must estimate the kernel.", 'R5-026'),
]

MAIN_REFS = [
    ('Hasbrouck, J.', r"Hasbrouck, J., Saar, G., 2013. Low-latency trading. \emph{Journal of Financial Markets} "
                      r"16(4), 646--679.", 'after'),
    ('Hendershott, T., Menkveld', r"Hendershott, T., Jones, C.M., Menkveld, A.J., 2011. Does algorithmic trading improve "
                     r"liquidity? \emph{Journal of Finance} 66(1), 1--33.", 'before'),
    ('Ho, T.', r"Ho, B.L., Kalman, R.E., 1966. Effective construction of linear state-variable models from "
               r"input/output functions. \emph{Regelungstechnik} 14, 545--548.", 'before'),
    ('Easley, D.', r"Echenique, F., 2002. Comparative statics by adaptive dynamics and the correspondence principle. "
                   r"\emph{Econometrica} 70(2), 833--844.", 'after'),
    ('Grabovsky, Y., 2022', r"Goldenshluger, A., Zeevi, A., 2001. Nonasymptotic bounds for autoregressive time "
                            r"series modeling. \emph{Annals of Statistics} 29(2), 417--444.", 'before'),
    ('Sanders, D.R.', r"Samuelson, P.A., 1947. \emph{Foundations of Economic Analysis}. Harvard University Press, "
                      r"Cambridge, MA.", 'before'),
    ('Twu, M.', r"Tsebelis, G., 1989. The abuse of probability in political analysis: The Robinson Crusoe fallacy. "
                r"\emph{American Political Science Review} 83(1), 77--91.", 'before'),
    ('Brown, H.J.', r"Brunnermeier, M.K., Pedersen, L.H., 2009. Market liquidity and funding liquidity. "
                    r"\emph{Review of Financial Studies} 22(6), 2201--2238.", 'after'),
]


def _refs(t):
    old = (r"\item Chan, N.H., Wei, C.Z., 1988. Limiting distributions of least squares estimates of unstable "
           r"autoregressive processes. \emph{Annals of Statistics} 16(1), 367--401.")
    new = (r"\item Chan, N.H., Wei, C.Z., 1987. Asymptotic inference for nearly nonstationary AR(1) processes. "
           r"\emph{Annals of Statistics} 15(3), 1050--1063.")
    t = _sub(t, old, new, 'ref R2-012')
    fil = r"\item Filimonov, V., Sornette, D., 2012."
    i = t.index(fil)
    j = t.index('\n\n', i)
    t = t[:j] + "\n\n" + (r"\item Filimonov, V., Sornette, D., 2015. Apparent criticality and calibration issues in the "
                          r"Hawkes self-excited point process model: Application to high-frequency financial data. "
                          r"\emph{Quantitative Finance} 15(8), 1293--1314.") + t[j:]
    for anchor, entry, where in MAIN_REFS:
        a = t.index('\\item ' + anchor)
        if where == 'before':
            t = t[:a] + '\\item ' + entry + '\n\n' + t[a:]
        else:
            b = t.index('\n\n', a)
            t = t[:b] + '\n\n\\item ' + entry + t[b:]
        STATS['ref ' + anchor] = 1
    return t


SUPP = [
    # R4-001: the exact code of the run of 21 November is archived
    (r"The run that produced Main Table~\ref{M-tab:taiwan} on 21~November 2026 recorded code hashes that differ from "
     r"those of the archived files; the archived code re-extracts the panel and gives the baseline of "
     r"Table~\ref{tab:p1m_sensitivity}.",
     r"The run that produced Main Table~\ref{M-tab:taiwan} on 21~November 2026 used earlier versions of the two "
     r"scripts, archived beside them under the hashes that run recorded; the later code re-extracts the panel and "
     r"gives the baseline of Table~\ref{tab:p1m_sensitivity}.", 'R4-001 S15'),
    # R5-002
    (r"The registration is a commit to the authors' own public repository, not a deposit",
     r"The registration is a time-stamped commit to the authors' repository, whose history is available on request, "
     r"not a deposit", 'R5-002 S18'),
    # R4-014
    (r"divide by $417$ ($288$ five-minute bars a day over $365$ days, against $252$ trading days).",
     r"divide by $417$ ($288$ five-minute bars a day over $365$ days, against $252$ trading days) in a market open "
     r"around the clock, and by $78$ for a session of six and a half hours.", 'R4-014 Table S'),
]

TECH_BIB = [
    (r"\bibitem[Lucas(1976)]", r"\bibitem[Kakutani(1944)]{kakutani1944} Kakutani, S., 1944. Two-dimensional Brownian "
                               r"motion and harmonic functions. \emph{Proceedings of the Imperial Academy} 20(10), "
                               r"706--714."),
    (r"\bibitem[Dawid(1984)]", r"\bibitem[Colliard and Hoffmann(2017)]{colliard2017} Colliard, J.-E., Hoffmann, P., "
                               r"2017. Financial transaction taxes, market composition, and liquidity. \emph{Journal "
                               r"of Finance} 72(6), 2685--2716."),
]


def _split_row(t):
    """R5-003: the Table T5 row of Theorem 7.4 is split into three rows, so that no row is taller than a page."""
    head = r"Thm.~\ref{M-n:exactrate} & for finite populations: (i) from prices"
    i = t.index(head)
    j = t.index('\\\\\n', i)
    row = t[i:j]
    cells = row.split(' & ')
    if len(cells) != 4:
        raise SystemExit('panel2_1205 [R5-003]: row not recognised')
    proved = cells[1]
    a = proved.index('; (ii), (iii) and Lemma~B restated')
    b = proved.index('; geometric inversion and remainder')
    p1, p2, p3 = proved[:a], proved[a + 2:b], proved[b + 2:]
    new = (cells[0] + ' & ' + p1 + ' & ' + cells[2] + ' & ' + cells[3] + '\\\\\n'
           + r"Thm.~\ref{M-n:exactrate} (cont.) & " + p2 + r" & --- & ---\\" + '\n'
           + r"Thm.~\ref{M-n:exactrate} (cont.) & " + p3 + r" & --- & ---")
    STATS['R5-003 split'] = 1
    return t[:i] + new + t[j:]


def move_appendix(main, supp):
    """Page budget after the round-2 additions (and R5-019: no squeezed type to fit 40 pages): the proofs of the
    headline results move from Main Appendix A to the end of Supplement Section S7, which already holds the other
    proofs. The proofs themselves are unchanged; only their cross-references are rewritten for the supplement."""
    import panel_1205
    a = main.index('\\appendix')
    b = main.index('\\section*{References}')
    block = main[a:b]
    h = '\\section{Proofs of Main Economic Results}\\label{app:proofs}'
    i = block.index(h)
    body = block[i + len(h):].strip('\n')
    body = body.replace('This appendix proves the headline results.', 'This subsection proves the headline results.')
    body = panel_1205._to_supplement_refs(body)
    main = main[:a] + main[b:]
    main = _sub(main, 'Appendix~\\ref{app:proofs}', 'Section~\\ref{S-app:headline}', 'move appendix main', 3)
    end = supp.index('\\section{Equilibrium: further results and proofs}')
    supp = (supp[:end] + '\\subsection{Proofs of the headline results of the main text}\\label{app:headline}\n\n'
            + body + '\n\n' + supp[end:])
    supp = _sub(supp, 'Main Appendix~\\ref{M-app:proofs}', 'Section~\\ref{app:headline}', 'move appendix supp', 3)
    STATS['move appendix'] = len(body)
    return main, supp


def apply(main, supp, tech):
    main = _refs(_apply(main, MAIN, 'main'))
    supp = _apply(supp, SUPP, 'supp')
    main, supp = move_appendix(main, supp)
    # R5-019: with the proofs in the supplement, the references are set at the size of the text notes, unsqueezed
    main = _sub(main, r"\begin{list}{}{\footnotesize\linespread{0.89}\selectfont", r"\begin{list}{}{\small\selectfont",
                'R5-019 references')
    tech = _split_row(tech)
    for anchor, entry in TECH_BIB:
        tech = _sub(tech, anchor, entry + '\n' + anchor, 'tech bib R5-035')
    return main, supp, tech
