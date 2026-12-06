"""Fix 7 of the master plan of 4 December 2026: charges, taxes and caps in the main text, and where the price-only
benchmark is a supervisor's actual position.

What this file writes:

  main text    a new last subsection of Section 7 with Theorem n:instruments, which restates parts (i), (iii) and
               (iv) of Supplement Proposition thm:instruments for daily revisions (h = 1), and a paragraph that maps
               the stylized policies to instruments in force and names the venues without verified tags; a sentence
               on those venues in the introduction; pointers in Section 7.1, the overview figure and the conclusion.
               The theorem is placed last in Section 7 so that Theorems 7.1 to 7.7 keep their numbers.
  supplement   a pointer after the proposition, the claims-register row for the new theorem, and a formal-coverage
               paragraph that agrees with the claims register (the old one listed as proved on paper two steps that
               Lean checks: the desk's optimum and the kink lower bound).
  appendix     Section app:instrumentmap with the full mapping table and its sources.

Nothing here is a new result. The statement is no stronger than the proposition it restates. Every institutional
fact was checked against the source named beside it in tex_section() on 4 December 2026.
"""

# ---------------------------------------------------------------------------------------------- main text, 7.1
OLD_71 = (r"Real instruments sort like uniform cuts or targeted halts according to the shape of their incidence "
          r"across memories (Proposition~\ref{S-thm:instruments}). A small quadratic trading charge reduces the "
          r"budget through a smooth function of memory, so its effect can be estimated from a passive pricing-error "
          r"record. A proportional tax can make the coefficients of its incidence fail square-summability even when "
          r"no desk exits, but so does the budget itself, which Theorem~\ref{n:passiveupper}(i) learns at a "
          r"near-parametric rate; this alone does not make the tax hard to evaluate. A tax that drives desks to "
          r"exit, or a binding turnover cap, puts a kink in the incidence: populations that prices cannot tell apart "
          r"can then have budget reductions that differ by order $\Delta\eta$, so evaluating the instrument to that "
          r"accuracy inherits the $(\Delta\eta)^{-(4K-2)}$ lower bound (Proposition~\ref{S-thm:instruments}).")
NEW_71 = (r"Real instruments sort like uniform cuts or targeted halts according to the shape of their incidence "
          r"across memories; Section~\ref{sec:realinstruments} states the result and maps the stylized policies to "
          r"instruments in force.")

# ------------------------------------------------------------------------------------ main text, new subsection
ANCHOR_TAKEAWAY = r"\paragraph{Economic takeaway.} Prices suffice for rules that treat all feedback alike"

SUBSECTION = r"""\subsection{Charges, taxes and caps}\label{sec:realinstruments}

Regulators tax trades, charge for them or cap them, and each desk then chooses how much to trade. A desk with memory $r$ picks its scale $q \ge 0$ to maximize $(\beta V - \tau T)q - \tfrac12(bV + \nu D)q^2$ subject to $qT \le c$. Here $V$ and $D$ are the variances of its signal and of the signal's one-period change, $T = \sqrt{2D/\pi}$, $\tau$ is a proportional tax, $\nu$ a quadratic charge and $c$ a turnover cap (Section~\ref{S-app:instruments}). If desks of memory $r$ move from scale $q^0(r)$ to $q^1(r)$, the budget falls, at fixed $(a, \kappa)$, by $\kappa \int g\,dM$, where $g(r) = (1 - q^1(r)/q^0(r))/(1 - r)$ is the instrument's \emph{incidence}.

\begin{theorem}[Charges, taxes and caps]\label{n:instruments}
Hold $(V, D, a, \kappa)$ at their pre-policy values, under the conditions of Proposition~\ref{S-thm:instruments}.
\begin{enumerate}
  \item[(i)] \emph{Smooth charge.} For a small enough quadratic charge $\nu > 0$ alone, the Taylor coefficients of $g$ are square-summable, and one passive pricing-error record of length $n$, with $a$ known, gives the budget reduction with error $O_P(n^{-1/2})$, without probes and without knowing $\kappa$.
  \item[(ii)] \emph{Exit.} If $\beta V - \tau T$ changes sign transversally at an interior memory, $g$ has a kink there. In the reset model of Theorem~\ref{n:cost}, under a common reference law, there are moment-matched pairs of $K$-group populations near the kink, one with exit and one with every group active, whose budget reductions differ by order $\Delta\eta$; telling them apart with both error probabilities below $1/4$ takes $N \ge c_* \sigma^2 (\Delta\eta)^{-(4K-2)}$ records.
  \item[(iii)] \emph{Cap.} A cap that starts to bind transversally at an interior memory puts a kink of the same order in $g$, and the bound of~(ii) holds for estimating the reduction and for deciding whether the cap binds.
\end{enumerate}
\end{theorem}

This is Proposition~\ref{S-thm:instruments}(i), (iii) and~(iv), proved in Section~\ref{S-app:instruments}. Lean checks the desk's optimum and, for a polynomial incidence with a kink, the bound of~(ii)--(iii); the sampling rate in~(i) is proved on paper (Table~\ref{S-tab:claims}).

\paragraph{Institutional mapping.} What sorts an instrument is whether every desk keeps trading under it. A levy with no threshold and no exemption does; the quadratic charge is its smooth form. A tax under which some traders withdraw is the exit case: after France's tax of 2012, holdings shifted from short-term to long-term investors (Colliard and Hoffmann, 2017). A threshold is a cap, such as the ten new index-futures positions a day that the China Financial Futures Exchange allowed a non-hedging account in 2015. Table~\ref{T-tab:instrumentmap} maps every policy of this section. The price-only benchmark is a supervisor's actual position wherever flow cannot be tied to verified owners: on decentralized exchanges, where an owner can replace an address at no cost; in fragmented off-exchange pools; behind cross-border omnibus accounts; and across sub-accounts that one owner relabels (Proposition~\ref{n:relabelmain}).

"""

# --------------------------------------------------------------------------------- main text, other mentions
OLD_INTRO = (r"A tax that drives desks to exit, or a binding cap, puts a kink in the incidence, and evaluating it to "
             r"an accuracy of order $\Delta\eta$ can then take $(\Delta\eta)^{-(4K-2)}$ observations "
             r"(Proposition~\ref{S-thm:instruments}).")
NEW_INTRO = (r"A tax that drives desks to exit, or a binding cap, puts a kink in the incidence, and evaluating it to "
             r"an accuracy of order $\Delta\eta$ can then take $(\Delta\eta)^{-(4K-2)}$ observations "
             r"(Theorem~\ref{n:instruments}). Prices are all a supervisor has where flow cannot be tied to "
             r"verified owners: decentralized exchanges with pseudonymous addresses, fragmented off-exchange pools, "
             r"cross-border omnibus accounts and relabeled sub-accounts (Section~\ref{sec:realinstruments}).")

OLD_FIGURE = r"binding caps cannot, to accuracy of order $\Delta\eta$ (Prop.~\ref{S-thm:instruments})};"
NEW_FIGURE = r"binding caps cannot, to accuracy of order $\Delta\eta$ (Thm.~\ref{n:instruments})};"

OLD_CONCLUSION = (r"accuracy of order $\Delta\eta$ can cost $(\Delta\eta)^{-(4K-2)}$ observations "
                  r"(Proposition~\ref{S-thm:instruments}).")
NEW_CONCLUSION = (r"accuracy of order $\Delta\eta$ can cost $(\Delta\eta)^{-(4K-2)}$ observations "
                  r"(Theorem~\ref{n:instruments}).")

# ------------------------------------------------------------------------------------------------ supplement
OLD_LOCATION = (r"Proposition~\ref{thm:instruments} & Sections~\ref{app:proofs}, \ref{app:instruments} "
                r"and~\ref{app:passiveincidence} \\")
NEW_LOCATION = (r"Theorem~\ref{M-n:instruments} (Proposition~\ref{thm:instruments}) & Sections~\ref{app:proofs}, "
                r"\ref{app:instruments} and~\ref{app:passiveincidence} \\")

OLD_PARTIAL = r"Proposition~\ref{thm:instruments} is a partial-equilibrium statement: it holds"
NEW_PARTIAL = (r"Main-text Theorem~\ref{M-n:instruments} restates parts~(i), (iii) and~(iv) for daily revisions "
               r"($h = 1$, so that $A_h = 1$ and $\rho$ plays no role). "
               r"Proposition~\ref{thm:instruments} is a partial-equilibrium statement: it holds")

CLAIMS_ANCHOR = r"Sec.~\ref{M-sec:taiwan} & halt effect of a geometric rule"
CLAIMS_ROW = (r"Thm.~\ref{M-n:instruments} (Prop.\ \ref{thm:instruments}) & the desk's optimum under a tax, a charge "
              r"and a cap; the incidence under a charge and a longer revision cycle; (i): the error of the estimated "
              r"reduction, given bounds on the sampling errors of the taps and of the fitted incidence; "
              r"(ii)--(iii), every $K \ge 2$: a Gauss and Gauss--Radau pair with budget reductions "
              r"$c_{\mathrm{gap}}\,\Delta\eta$ apart, $c_{\mathrm{gap}} > 0$, and the lower bound on $N$ for any "
              r"test with both error probabilities at most $1/4$, from the Gaussian law of the reset records & "
              r"(i): the sampling-error bounds; (ii)--(iii): the incidence is a polynomial of degree at most $2K-2$ "
              r"plus a kink of nonzero slope & (i): square-summability and the rate $O_P(n^{-1/2})$; "
              r"(ii)--(iii): the reduction of a general kinked incidence to that form, and that "
              r"$c_{\mathrm{gap}}$ does not depend on $\Delta\eta$\\" + "\n")

OLD_COVERAGE = (r"""\paragraph{Formal coverage.}
\path{CurrentProofs/Paper1InstrumentIncidence.lean} checks five rational identities:
the payoff difference after substitution of the interior first-order relation,
cross-multiplied quadratic attenuation, the finite geometric sum, the truncated quadratic-cost Taylor identity, and
cancellation of a common affine contribution in the kink budget calculation.
The real optimizer, infinite-series and analytic arguments, endpoint construction,
equilibrium claims, and statistical conclusions are proved on paper.""")
NEW_COVERAGE = (r"""\paragraph{Formal coverage.}
Lean checks four steps; Table~\ref{T-tab:newlean} names the declarations. First, the desk's optimum: no scale in $[0, c/T_h]$ earns more than the displayed $q^*$. Second, the incidence under a quadratic charge and a longer revision cycle, as an identity. Third, for~(i), the error of the estimated reduction given bounds on the sampling errors of the taps and of the fitted incidence, with the truncation tail. Fourth, for~(iii) and~(iv), for every $K \ge 2$ and an incidence equal to a polynomial of degree at most $2K-2$ plus a kink of nonzero slope: a Gauss and Gauss--Radau pair with the kink between the lowest Radau node and the lowest Gauss node, budget reductions exactly $c_{\mathrm{gap}}\,\Delta\eta$ apart for a $c_{\mathrm{gap}} > 0$, and, from the Gaussian law of the reset records, $\sigma^2 \le N C^2 (\Delta\eta)^{4K-2}$ for any test with both error probabilities at most $1/4$. \path{CurrentProofs/Paper1InstrumentIncidence.lean} also checks five rational identities: the payoff difference after substitution of the interior first-order relation, cross-multiplied quadratic attenuation, the finite geometric sum, the truncated quadratic-cost Taylor identity, and cancellation of a common affine contribution in the kink budget calculation.
On paper only: square-summability of the Taylor coefficients and the sampling rates of~(i); the reduction of a general kinked incidence to the polynomial-plus-kink form, with its $O((\Delta\eta)^2)$ remainder; that $c_{\mathrm{gap}}$ does not depend on $\Delta\eta$ (in the Lean proof it is $\kappa W |\Delta g'| w_0 (s+1)$ with $w_0$ and $s$ fixed by $K$, but the checked statement says only that it is positive); and the equilibrium claims of this section.""")

# ---------------------------------------------------------------------------------- technical appendix, register
OLD_FULL_ROW = r"Section~\ref{S-app:passiveincidence} (Proposition~\ref{S-thm:instruments}) & Fourier first-moment"
NEW_FULL_ROW = (r"Section~\ref{S-app:passiveincidence} (Theorem~\ref{M-n:instruments}; "
                r"Proposition~\ref{S-thm:instruments}) & Fourier first-moment")

POLICIES = ('Uniform cut', 'Quadratic charge', 'Flat levy, every desk active', 'Tax with exit', 'Turnover cap',
            'Longer revision cycle', 'Class halt', 'Pilot', 'Class tags')
UNTAGGED = ('decentralized exchanges', 'off-exchange pools', 'omnibus accounts', 'sub-accounts')


def tex_section():
    rows = [
        (POLICIES[0], r"every group's weight is scaled by $\theta$",
         r"no instrument in force scales every feedback group's flow alike; the initial margin that Regulation~T "
         r"(12~CFR~220) requires on securities bought on credit binds only on accounts at their limit, so it is a "
         r"cap (row ``Turnover cap''), not a uniform cut",
         r"one price record (Main Theorems~\ref{M-n:separation}(i), \ref{M-n:eqcut}, \ref{M-n:exactrate})"),
        (POLICIES[1], r"charge $\nu$ on squared changes of position; no tax, no cap",
         r"no instrument in force has exactly this form; it is the smooth form of a levy with no threshold and no "
         r"exemption (next row)",
         r"one passive record, error $O_P(n^{-1/2})$ (Main Theorem~\ref{M-n:instruments}(i))"),
        (POLICIES[2], r"proportional tax $\tau$ under which every desk still trades",
         r"the fee on all sales of securities under Section~31 of the U.S.\ Exchange Act (15~U.S.C.~78ee; "
         r"17~CFR~240.31), paid by the exchanges and passed on to their members",
         r"the pre-policy budget, which prices give (Main Theorem~\ref{M-n:passiveupper}(i)); shown for white-noise "
         r"reference prices (Section~\ref{S-app:instruments})"),
        (POLICIES[3], r"$\beta V - \tau T$ changes sign at an interior memory",
         r"transaction taxes under which some traders withdraw: France, 2012, after which holdings shifted from "
         r"short-term to long-term investors and moderate aggregate effects masked large adjustments by individual "
         r"agents (Colliard and Hoffmann, 2017); Italy, 2013, with a levy on orders changed or canceled within "
         r"half a second",
         r"composition near the threshold: $N \ge c_*\sigma^2(\Delta\eta)^{-(4K-2)}$ "
         r"(Main Theorem~\ref{M-n:instruments}(ii))"),
        (POLICIES[4], r"per-desk cap $c$ on expected turnover",
         r"a daily cap per account: in August and September 2015 the China Financial Futures Exchange capped the "
         r"new index-futures positions of a non-hedging account at ten a day and treated more as abnormal trading",
         r"whether the cap binds, and for whom: the same bound (Main Theorem~\ref{M-n:instruments}(iii))"),
        (POLICIES[5], r"positions revised every $h$ periods",
         r"nearest in force, periodic call auctions in place of continuous trading \citep{budish2015}",
         r"as for the quadratic charge, plus the pre-policy budget unless $\rho = 1$ "
         r"(Proposition~\ref{S-thm:instruments}(ii))"),
        (POLICIES[6], r"the groups in a set $R$ are removed",
         r"restrictions with exemptions by class of account: federal speculative position limits, which exempt "
         r"bona fide hedging (17~CFR~150); restrictions on short sales that exempt market making (Regulation~(EU) "
         r"No~236/2012, Arts.~17 and~20). Fair-access rules bar arbitrary halts of single participants "
         r"(Main Section~\ref{M-sec:instruments}), so the full halt is a benchmark",
         r"verified class records before the halt, or a pilot after it (Main Theorems~\ref{M-n:separation}(ii) and~(iv), "
         r"\ref{M-n:pilot}; Main Proposition~\ref{M-n:target})"),
        (POLICIES[7], r"the restriction is in force on part of the market, or for a time",
         r"the SEC's Tick Size Pilot of 2016--2018, which varied a rule across stocks and not across trader "
         r"classes: a loose analogy (Main Section~\ref{M-sec:pilots})",
         r"price records before and during the pilot (Main Theorem~\ref{M-n:pilot})"),
        (POLICIES[8], r"flows attributed to classes",
         r"the Taiwan Stock Exchange's daily flows by class of institution (Main Section~\ref{M-sec:taiwan}); "
         r"the Consolidated Audit Trail (SEC Rule~613); flags on algorithmic orders (Directive 2014/65/EU, "
         r"Art.~48(10); Germany's High-Frequency Trading Act); order records that name the algorithm responsible for "
         r"the investment decision (Commission Delegated Regulation (EU) 2017/580); large-trader identifiers that "
         r"brokers record (SEC Rule~13h-1)",
         r"their value: Theorem~\ref{S-thm:discvalue}; their limits: Main Proposition~\ref{M-n:relabelmain}, "
         r"Main Theorem~\ref{M-n:crowding}"),
    ]
    body = "\n".join(rf"{a} & {b} & {c} & {d}\\" + ("\n" + r"\addlinespace[2pt]" if i < len(rows) - 1 else "")
                     for i, (a, b, c, d) in enumerate(rows))
    col = r">{\raggedright\arraybackslash}p"
    return rf"""\section{{Institutional mapping of the stylized policies}}\label{{app:instrumentmap}}

Main Section~\ref{{M-sec:supervision}} studies stylized policies. Table~\ref{{tab:instrumentmap}} sets each beside the nearest instrument in force and the record a supervisor needs to evaluate it. The table is a reading guide, not a result. Where the match is loose the table says so, and one stylized policy, the quadratic charge, has no exact counterpart. The table omits rules that act on resting orders, such as limits on the ratio of unexecuted orders to transactions (Directive 2014/65/EU, Art.~48(6); Commission Delegated Regulation (EU) 2017/566): they need a model of limit-order execution, which this paper does not have (Section~\ref{{S-app:instruments}}).

{{\footnotesize\setlength{{\tabcolsep}}{{4pt}}
\begin{{longtable}}{{@{{}}{col}{{0.13\textwidth}}{col}{{0.19\textwidth}}{col}{{0.37\textwidth}}{col}{{0.25\textwidth}}@{{}}}}
\caption{{The stylized policies of Main Section~\ref{{M-sec:supervision}}, the nearest instruments in force, and what a supervisor needs to evaluate each}}\label{{tab:instrumentmap}}\\
\toprule
Stylized policy & In the model & Instrument in force & What the supervisor needs\\
\midrule
\endfirsthead
\toprule
Stylized policy & In the model & Instrument in force & What the supervisor needs\\
\midrule
\endhead
{body}
\bottomrule
\end{{longtable}}
}}

\noindent\emph{{Sources.}} The legal instruments are cited in the table by their official numbers. Section~31: Securities and Exchange Commission, `Section~31 transaction fees: basic information for firms'. The 2015 cap: Zhu, L., and W.~Han, `China relaxes curbs on stock-index futures trading', \emph{{Caixin Global}}, 17~February 2017, which reports the cap of ten new positions a day imposed in August and September 2015 and its doubling in 2017. France: Colliard, J.-E., and P.~Hoffmann (2017), Financial transaction taxes, market composition, and liquidity, \emph{{Journal of Finance}} 72(6), 2685--2716. Germany: Coombs, N. (2016), What is an algorithm? Financial regulation in the era of high-frequency trading, \emph{{Economy and Society}} 45(2), 278--302. The Consolidated Audit Trail: Securities and Exchange Commission, Release No.~34-67457, 18~July 2012. All were read on 4~December 2026. The large-trader rule: Securities and Exchange Commission, Release No.~34-64976, 2011; order records: Commission Delegated Regulation (EU) 2017/580; both were read on 5~December 2026.

\paragraph{{Where the price-only benchmark is a supervisor's position.}} The benchmark of a supervisor who sees prices but not who trades is not only a device for valuing tags. It describes four settings.

\emph{{Decentralized exchanges.}} Every trade is public and carries an address. An address is not an owner: one owner can hold any number of addresses and open another at no cost. Flow by address is a class tag with a routing cost near zero, and by Main Proposition~\ref{{M-n:relabelmain}}(ii) the value of such a tag goes to zero with that cost.

\emph{{Fragmented off-exchange pools.}} A trader who splits orders across venues appears in no one venue's records as one trader. Attributing the flow takes records consolidated across venues, which is what the Consolidated Audit Trail was adopted to supply.

\emph{{Cross-border omnibus accounts.}} An intermediary that trades for many clients through one account shows the host market's supervisor one account. The Northbound investor identification model of Stock Connect, introduced in 2018, answers this: each broker assigns every client a number that travels with the client's orders, and the clients' identities go to the mainland exchanges (Hong Kong Exchanges and Clearing, `Northbound Investor ID Model').

\emph{{Relabeled sub-accounts.}} Where tags exist, an owner can split flow across sub-accounts or legal entities so that each falls in another class or under a threshold. Main Proposition~\ref{{M-n:relabelmain}} prices this response, and an owner-linked audit trail removes it.

In the first three settings class composition has to be inferred from prices, at the cost given in Main Section~\ref{{M-sec:cost}}. In the fourth it is read from tags whose value depends on what relabeling costs.

"""
