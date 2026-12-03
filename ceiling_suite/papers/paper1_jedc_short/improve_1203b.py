"""Second pass of 3 December 2026 (applied in build_short.py after improve_1203.apply): the notation clashes and the
minor findings that the first pass left open.

Notation. One symbol, one meaning:
- m keeps one meaning, the index of the kernel k_m and of moments. The stability margin becomes fraktur m, the number
  of tagged groups becomes K_tag, the net value of uniform retention in the relabeling game becomes n-bar (it is the
  population average of n_H and n_B), and a local derivative bound in the proof of Theorem n:exactrate becomes nu_0.
- L keeps one meaning, the number of lags. The cost of a rejection in the crowding results becomes calligraphic L.
- In the Taiwan composition table the minimum spacing of memories becomes Delta_min (gamma is the truncation
  exponent). The number check (taiwan_numbers_supp_1202.json) quotes the new text.
- Places the first pass missed: the distortion cost k and power slope beta in three sentences of the supplement and
  three rows of the Technical Appendix, and the constants A, B in one line of the proof of Theorem n:passiveupper.
Every replacement is counted; a count that differs from the expected one stops the build.

Minor findings (text only; no result changes): see `minors`.
"""
import re

import improve_1203 as base

_sub = base._sub

MARGIN = r'\mathfrak{m}'
LCOST = r'\mathcal{L}'
NBAR = r'\bar{n}'
KTAG = r'K_{\mathrm{tag}}'
DMIN = r'\Delta_{\min}'
BARE_M = r'(?<![A-Za-z\\_^{])m(?![A-Za-z_])'
BARE_L = r'(?<![A-Za-z\\])L(?![A-Za-z])'


def _rx(s):
    """A replacement string for re.sub that inserts `s` literally."""
    return s.replace('\\', '\\\\')


def notation2(main, supp, tech):
    # 1. stability margin: m -> fraktur m -------------------------------------------------------------------
    mg = _rx(MARGIN)
    main = _sub(main, r'1 - m(?![A-Za-z_])', '1 - ' + mg, 9, 'margin main 1-m', literal=False)
    main = _sub(main, r'(?<![A-Za-z\\_^{])m\^(?=[24{])', mg + '^', 25, 'margin main powers', literal=False)
    main = _sub(main, r'a margin $m \in (0, 1)$', rf'a margin ${MARGIN} \in (0, 1)$', 1, 'margin main')
    main = _sub(main, r'for a fixed margin $m$', rf'for a fixed margin ${MARGIN}$', 1, 'margin main')
    main = _sub(main, r'(\kappa, m, \bar r, \bar W)', rf'(\kappa, {MARGIN}, \bar r, \bar W)', 2, 'margin main')
    main = _sub(main, r'(a, \kappa, m, \bar r, \bar W)', rf'(a, \kappa, {MARGIN}, \bar r, \bar W)', 1, 'margin main')
    main = _sub(main, r'(\beta, m, \mu, \nu,', rf'(\beta, {MARGIN}, \mu, \nu,', 1, 'margin main')
    main = _sub(main, r'$m \le |A(e^{i\omega})| \le 2$', rf'${MARGIN} \le |A(e^{{i\omega}})| \le 2$', 1, 'margin main')
    main = _sub(main, r'[\kappa, \kappa/m]', rf'[\kappa, \kappa/{MARGIN}]', 1, 'margin main')
    supp = _sub(supp, r'with sum at most $1 - m$; it applies', rf'with sum at most $1 - {MARGIN}$; it applies', 1, 'margin supp')
    supp = _sub(supp, r'$T \ge 128L^2/(m^4\beta)$, $E_\phi', rf'$T \ge 128L^2/({MARGIN}^4\beta)$, $E_\phi', 1, 'margin supp')
    supp = _sub(supp, r'8\sqrt L\{2\sqrt2/(m^2\sqrt{T\beta}) + \rho_L/m^2\}$ with',
                rf'8\sqrt L\{{2\sqrt2/({MARGIN}^2\sqrt{{T\beta}}) + \rho_L/{MARGIN}^2\}}$ with', 1, 'margin supp')
    supp = _sub(supp, r'$\sum_j\phi_j\le1-m$', rf'$\sum_j\phi_j\le1-{MARGIN}$', 1, 'margin supp')
    supp = _sub(supp, r'$\Phi(R_0)\le1-m/2$', rf'$\Phi(R_0)\le1-{MARGIN}/2$', 1, 'margin supp')
    supp = _sub(supp, r'$2R_0^{-j}/m$', rf'$2R_0^{{-j}}/{MARGIN}$', 1, 'margin supp')
    tech = _sub(tech, r'the symbol satisfies $m \le |A(z)| \le 2$', rf'the symbol satisfies ${MARGIN} \le |A(z)| \le 2$', 1, 'margin tech')

    # 2. number of tagged groups: m -> K_tag ---------------------------------------------------------------------
    main = _sub(main, r'and tagging $m$ of $K$ groups lowers the exponent by four per tag',
                r'and each tagged group lowers the exponent by four', 1, 'tags main')
    supp = _sub(supp, r"let the flows of $m$ of the $K$ groups be recorded (tagged), and write $K'=K-m$",
                rf"let the flows of ${KTAG}$ of the $K$ groups be recorded (tagged), and write $K'=K-{KTAG}$", 1, 'tags supp')
    supp = _sub(supp, r"$\eta=e_k+m(e_w+W_t\,2K'\,e_r)$", rf"$\eta=e_k+{KTAG}(e_w+W_t\,2K'\,e_r)$", 1, 'tags supp')
    supp = _sub(supp, r'tagging $m$ of $K$ groups lowers the composition exponent by $4$ per tag (to $4(K-m)-2$)',
                rf'tagging ${KTAG}$ of $K$ groups lowers the composition exponent by $4$ per tag (to $4(K-{KTAG})-2$)', 1, 'tags supp')

    # 3. net value of uniform retention in the relabeling game: m -> n-bar ------------------------------------------
    nb = _rx(NBAR)
    supp = _sub(supp, BARE_M, nb, 7, 'nbar supp statement',
                r'\begin{proposition}[Disclosure when labels can be gamed]\label{n:relabel}', r'\end{proposition}', literal=False)
    supp = _sub(supp, BARE_M, nb, 1, 'nbar supp consequences',
                r'The proof (Section~\ref{app:proofs}) yields three economic consequences.', '\n\n', literal=False)
    supp = _sub(supp, BARE_M, nb, 10, 'nbar supp proof',
                r'\begin{proof}[Proof of Proposition~\ref{n:relabel}]', r'\end{proof}', literal=False)
    tech = _sub(tech, BARE_M, nb, 9, 'nbar tech relabel section',
                r'\section{The disclosure game with relabeling}', r'\paragraph{Many classes.}', literal=False)

    # 4. a derivative lower bound in the proofs of Theorem n:exactrate: m -> nu_0 --------------------------------------
    supp = _sub(supp, r'derivative bounded below by $m>0$ on $W_T$', r'derivative bounded below by $\nu_0>0$ on $W_T$', 1, 'nu0 supp')
    supp = _sub(supp, r'At $D_\theta\pm 2C\epsilon_T/m$,', r'At $D_\theta\pm 2C\epsilon_T/\nu_0$,', 1, 'nu0 supp')
    supp = _sub(supp, r'distance at most $C\epsilon_T/m$ by', r'distance at most $C\epsilon_T/\nu_0$ by', 1, 'nu0 supp')
    supp = _sub(supp, r"give $F_s'\ge m>0$ and", r"give $F_s'\ge \nu_0>0$ and", 1, 'nu0 supp')
    supp = _sub(supp, r'$z_0\pm 2C_F B/m$ the signs', r'$z_0\pm 2C_F B/\nu_0$ the signs', 1, 'nu0 supp')
    supp = _sub(supp, r'lies within $2C_F B/m$ of $z_0$', r'lies within $2C_F B/\nu_0$ of $z_0$', 1, 'nu0 supp')

    # 5. cost of a rejection in the crowding results: L -> calligraphic L; leftovers of k -> c_d, beta -> varpi ----------
    lc = _rx(LCOST)
    supp = _sub(supp, r'moving away from it costs $k(\delta_0-\delta)^2$',
                rf'moving away from it costs ${base.CD}(\delta_0-\delta)^2$', 1, 'cd supp leftover')
    supp = _sub(supp, r'$\alpha = 0.05$, $k = 1$, $\delta_0 = 0.2$, $L = 1$ and $c = 1$',
                rf'$\alpha = 0.05$, ${base.CD} = 1$, $\delta_0 = 0.2$, ${LCOST} = 1$ and $c = 1$', 1, 'cd supp leftover')
    supp = _sub(supp, r'with $k=\delta_0=c=1$, $L=50$', rf'with ${base.CD}=\delta_0=c=1$, $L=50$', 1, 'cd supp leftover')
    supp = _sub(supp, r'\alpha+k_g\limsup_N', r'\alpha+c_{\mathrm{d},g}\limsup_N', 1, 'cd supp leftover')
    supp = _sub(supp, r'$L\beta\sqrt{cN(\delta^*)^', rf'$L{base.PW}\sqrt{{cN(\delta^*)^', 1, 'pw supp leftover')
    blocks = [('main', r'\textbf{Setting for Theorem~\ref{n:crowding}.}', r'\end{theorem}', 3),
              ('supp', r'\begin{proof}[Proof of Theorem~\ref{n:recordvalue}]', r'\end{proof}', 8),
              ('supp', r'\begin{proof}[Proof of Theorem~\ref{n:paradox}]', r'\end{proof}', 6),
              ('supp', r'\begin{theorem}[The surveillance paradox]\label{n:paradox}', r'\label{n:recordvalue}', 6),
              ('supp', r'\label{n:recordvalue}', r'\end{theorem}', 7),
              ('supp', r'\subsection{A surveillance and hiding game}', r'\section{Do the rates survive real market noise?}', 24)]
    for doc, s, e, n in blocks:
        txt = main if doc == 'main' else supp
        txt = _sub(txt, BARE_L, lc, n, f'Lcost {doc} {s[:40]}', s, e, literal=False)
        if doc == 'main':
            main = txt
        else:
            supp = txt
    tech = _sub(tech, r'exact $4/(n \beta L)$ FOC crowding envelope', rf'exact $4/(n {base.PW} {LCOST})$ FOC crowding envelope', 1, 'Lcost tech')
    tech = _sub(tech, r'$(\delta^*)^{n-1} \le 2k\delta_0/(L\beta_2 cN)$',
                rf'$(\delta^*)^{{n-1}} \le 2{base.CD}\delta_0/({LCOST}{base.PW}_2 cN)$', 1, 'Lcost tech')
    tech = _sub(tech, r'$(\delta^*)^{n-1}\le2k\delta_0/(L\beta_2cN)$',
                rf'$(\delta^*)^{{n-1}}\le2{base.CD}\delta_0/({LCOST}{base.PW}_2cN)$', 1, 'Lcost tech')

    # 6. Taiwan composition table: minimum spacing of memories gamma -> Delta_min ---------------------------------------
    supp = _sub(supp, r'and memories separated by at least $\gamma$---yields', rf'and memories separated by at least ${DMIN}$---yields', 1, 'dmin supp')
    supp = _sub(supp, r'$0.001755$ at $\gamma=0.02$)', rf'$0.001755$ at ${DMIN}=0.02$)', 1, 'dmin supp')
    supp = _sub(supp, r'Class & $\gamma$ & box $\bar h$', rf'Class & ${DMIN}$ & box $\bar h$', 1, 'dmin supp')
    supp = _sub(supp, r'($A = \gamma / N$)', r'($A = A_1 / N$ for per-dealer risk aversion $A_1$)', 1, 'A1 supp')

    # 7. constants of Theorem n:passiveupper(i), one line of the proof the first pass missed --------------------------------
    main = _sub(main, r'Since $\rho_L = B\bar r^L$ and $8L\rho_L/' + MARGIN + r'^2 = AL\bar r^L$',
                r'Since $\rho_L = \mathsf B\bar r^L$ and $8L\rho_L/' + MARGIN + r'^2 = \mathsf A L\bar r^L$', 1, 'AB main proof 2')
    return main, supp, tech


CLARK_WEST = (r"\bibitem[Clark and West(2007)]{clarkwest2007} Clark, T.~E., and K.~D. West (2007). Approximately normal "
              r"tests for equal predictive accuracy in nested models. \emph{Journal of Econometrics} 138(1), 291--311." + "\n\n")


def minors(main, supp, tech):
    """Minor findings of the 3 December review that the first pass left open. Text only: no result changes, and no
    registered quotation is touched."""
    who = 'minors'
    # --- theory ---------------------------------------------------------------------------------------------------
    # Theorem n:pilot(iii): which accuracy each sentence means.
    main = _sub(main, r"The exponent $4K - 2$ thus falls to $\max\{4K_R - 2, 4K_{\bar R} - 2\}$, where $K_R$ and "
                r"$K_{\bar R}$ count the removed and retained groups.",
                r"The exponent $4K - 2$ thus falls to $\max\{4K_R - 2, 4K_{\bar R} - 2\}$, for accuracy in rescaled "
                r"offsets, where $K_R$ and $K_{\bar R}$ count the removed and retained groups.", 1, who)
    main = _sub(main, r"weights and memories are recovered to accuracy $\epsilon$ from $O(\sigma^2 \epsilon^{-2} w_{\min}^{-2})$",
                r"weights and memories are recovered to absolute accuracy $\epsilon$ from $O(\sigma^2 \epsilon^{-2} w_{\min}^{-2})$", 1, who)
    # Theorem n:pilot(iv): the record length the rate refers to, and the relation of the proof sketch to the stated bound.
    main = _sub(main, r"The rate is therefore $(\log T)^{3/2}T^{-\gamma/2}$, that of",
                r"With both records of length at least $T$, the rate is therefore $(\log T)^{3/2}T^{-\gamma/2}$, that of", 1, who)
    supp = _sub(supp, r"so Step~2 gives error $C(\log T')T'^{-\gamma/2}$ for a pilot record of length $T'$.",
                r"so Step~2 gives error $C(\log T')T'^{-\gamma/2}$ for a pilot record of length $T'$. The main text claims "
                r"only the weaker bound $(\log T)^{3/2}T^{-\gamma/2}$, with both records of length at least $T$, which is "
                r"the machine-checked one.", 1, who)
    # Second example after Theorem n:eqcut: where its primitives are given, and the group with memory zero.
    main = _sub(main, r"With the primitives of Section~\ref{S-sec:mixed_sign} ($\bar a = 0.6$, $A = 0.2$), one group at memory "
                r"$0.7$ and two groups at $0$ and $0.93$",
                r"With the primitives of Section~\ref{S-app:eqinv} ($\bar a = 0.6$, $A = 0.2$), one group at memory "
                r"$0.7$ and two groups at $0$ (the limit $\eta_i = 1$) and $0.93$", 1, who)
    # Theorem S-thm:discvalue(ii): the accuracy must also separate the hard pair.
    supp = _sub(supp, r"smaller than the radius of a ball contained in the class of rescaled nodes (so that no fixed guess "
                r"meets the target),",
                r"smaller than the radius of a ball contained in the class of rescaled nodes (so that no fixed guess "
                r"meets the target) and than half the largest distance between corresponding rescaled nodes of the Gauss "
                r"and Gauss--Radau economies (so that recovering the rates decides between them),", 1, who)
    # The simulation after Theorem n:passiveupper writes Delta-eta for the full spacing.
    main = _sub(main, r"memory offsets $\pm 0.5\,\Delta\eta$, $30$ lags",
                r"memory offsets $\pm 0.5\,\Delta\eta$, so that $\Delta\eta$ is here the full spacing, $30$ lags", 1, who)
    # Proof of Theorem n:eqcut(i): the post-cut equilibrium is stable.
    main = _sub(main, r"the displayed formula; $\theta$ cancels.",
                r"the displayed formula; $\theta$ cancels. Since $S_M(1)/S_M(D) > 0$, $S^* < 1$, so every post-cut root "
                r"has Schur-stable dynamics.", 1, who)
    # Theorem n:crowding(iv): the comparison is against a best response to a fixed test.
    main = _sub(main, r"Against the test of~(ii), the gain of any policy based on $N$ price observations",
                r"Against the test of~(ii) and the group's best response to it, the gain of any policy based on $N$ "
                r"price observations", 1, who)

    # --- empirical ------------------------------------------------------------------------------------------------
    # p-values: a resampling p-value cannot be below 1/(B+1).
    main = _sub(main, r"reached the observed $\bar R^2_{\mathrm{OOS}}$, so $p < 10^{-4}$.",
                r"reached the observed $\bar R^2_{\mathrm{OOS}}$, so $p \le 10^{-4}$.", 1, who)
    supp = _sub(supp, r"reached $\bar R^2_{\mathrm{OOS}}$ ($p < 10^{-4}$).",
                r"reached $\bar R^2_{\mathrm{OOS}}$ ($p \le 10^{-4}$; for the diagnostics, out of $1{,}999$, "
                r"$p \le 5 \times 10^{-4}$).", 1, who)
    main = _sub(main, r"(Wald $p = 2 \times 10^{-49}$;",
                r"(Wald test, centred bootstrap $p = 0.001$, the floor with $999$ resamples;", 1, who)
    # Block length: the number, not "nearly unchanged".
    main = _sub(main, r"A longer bootstrap block leaves the intervals nearly unchanged.",
                r"A longer bootstrap block changes no sign (widths by at most $27\%$).", 1, who)
    # Which panel the baseline ratio comes from.
    main = _sub(main, r"($4.8 \times 10^{5}$ in the baseline)", r"($4.8 \times 10^{5}$ in that table's re-extracted baseline)", 1, who)
    # The searched class includes the boundary of the class the lower bounds cover.
    main = _sub(main, r"On the class the lower bounds cover (nonnegative weights,",
                r"On the closure of the class the lower bounds cover (nonnegative weights,", 1, who)
    # The Pinsker count is a lower bound.
    main = _sub(main, r"that takes $2.7 \times 10^9$ years of prices", r"that takes at least $2.7 \times 10^9$ years of prices", 1, who)
    # The registered statistic is scaled by the flow's fit-period variance.
    main = _sub(main, r"the mean across stocks of the proportional reduction in out-of-sample MSE,",
                r"the mean across stocks of the reduction in out-of-sample MSE scaled by the flow's fit-period variance,", 1, who)
    supp = _sub(supp, r"is the mean across stocks of the proportional out-of-sample MSE reduction;",
                r"is the mean across stocks of the out-of-sample MSE reduction, scaled by the flow's fit-period variance;", 1, who)
    # Nested forecast comparison: what a small negative value means.
    supp = _sub(supp, r"The Holm family is the two S1 classes.}",
                r"The Holm family is the two S1 classes. The two forecasting models are nested, so "
                r"$\bar R^2_{\mathrm{OOS}}$ is expected to be slightly negative when the price deviation has no predictive "
                r"content, because the larger model also carries the noise of its extra coefficients \citep{clarkwest2007}. "
                r"A small negative value, such as the dealers', is therefore weak evidence against predictability. The "
                r"verdicts are the registered ones and are not adjusted for this.}", 1, who)
    supp = _sub(supp, r"\bibitem[Donoho(1994)]{donoho1994}", CLARK_WEST + r"\bibitem[Donoho(1994)]{donoho1994}", 1, who)
    # The Hyperliquid opening rule in full.
    rule = (r"opens at the first run on or after 10 December 2026 with at least 20 evaluable coins, and on 31 January "
            r"2027 in any case (void with fewer than 20 then)")
    main = _sub(main, r"their analysis opens no earlier than 10 December 2026.", r"their analysis " + rule + ".", 1, who)
    supp = _sub(supp, r"collecting; the analysis opens no earlier than 10 December 2026.", r"collecting; the analysis " + rule + ".", 1, who)
    tech = _sub(tech, r"collecting; analysis opens no earlier than 10 December 2026\\", r"collecting; analysis " + rule + r"\\", 1, who)
    # The Binance stress test has two amendments.
    supp = _sub(supp, r"is registered on Binance perpetual futures, with one amendment.",
                r"is registered on Binance perpetual futures, with two amendments (A1, to the executor, before any data "
                r"were read; A2, a descriptive split for the replication).", 1, who)
    # An interpretation stated as a fact.
    supp = _sub(supp, r"reflecting day-1 parent-order slicing reversal followed by positive multi-day persistence.",
                r"consistent with (but not shown to be) a day-1 reversal from parent-order slicing followed by positive "
                r"multi-day persistence.", 1, who)
    return main, supp, tech


MAPPING_ROW = (
    r"""Revisions 58--60 & Theorem~4.2 as one statement, for the price path that model~(1) produces from each probe """
    r"""sequence (58); Schur stability of the inventory equilibrium of Theorem~5.1, for positive weights with rates """
    r"""below $D$ and for signed weights of small total variation (59); Proposition~7.6 and """
    r"""Proposition~\ref{n:relabel}: the game, its value $V_C$, the optimal policy, the hiding share and the record """
    r"""choice (60) (\nolinkurl{PublicationRevision58.lean}--\nolinkurl{PublicationRevision60.lean}, each with a """
    r"""correspondence note) & stability in Theorem~5.1(iv) for signed weights that are small only in the norm of """
    r"""that part\\""")


def mapping_table():
    """One more row of the archive table lean_mapping_table.tex (rewritten on every build by the earlier passes)."""
    from pathlib import Path
    p = Path(__file__).with_name('lean_mapping_table.tex')
    t = p.read_text()
    end = '\\bottomrule\n\\end{longtable}'
    if 'Revisions 58--60' in t or t.count(end) != 1:
        raise SystemExit('improve_1203b [mapping_table]: unexpected state of lean_mapping_table.tex')
    p.write_text(t.replace(end, MAPPING_ROW + '\n' + end))


def fit(main):
    """Wording only, so that the main text keeps to its 37 pages after the passes of 3 December: each edit shortens a
    paragraph whose last line held one or two words. No statement changes."""
    who = 'fit'
    main = _sub(main, r"need about $2 \times 10^6$ repetitions.", r"need about $2 \times 10^6$.", 1, who)
    main = _sub(main, r"which is why the stakes are small in Taiwan and larger in a high-feedback venue.",
                r"so the stakes are small in Taiwan and larger where feedback is high.", 1, who)
    main = _sub(main, r"A uniform cut does not care about this blending. A targeted halt does.",
                r"A uniform cut ignores this blending. A targeted halt cannot.", 1, who)
    return main


def apply(main, supp, tech):
    main, supp, tech = notation2(main, supp, tech)
    main, supp, tech = minors(main, supp, tech)
    main = fit(main)
    mapping_table()
    return main, supp, tech
