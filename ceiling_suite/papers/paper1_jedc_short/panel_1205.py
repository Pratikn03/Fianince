"""Revision pass of 5 December 2026: the defects found by the five-reviewer blind panel, round 1.

The panel was five AI review passes (Claude), each reading the compiled PDFs cold; it is not independent review. Its
reports are kept outside the public repository (BLIND_PANEL_REVIEW_ROUND1.md is git-ignored). Each replacement below
names the defects it answers (R1-nnn mathematics, R2-nnn literature, R3-nnn economics, R4-nnn econometrics, R5-nnn
editing). Every replacement is counted; a wrong count stops the build.

What this pass does not do, and why (also in REVISION_LOG.md):
  - It does not remove the statement that the authors have not yet approved the material of 4 December
    (signoff_1204.py): only the authors can lift it.
  - It does not print the address of the authors' repository (the paper carries no repository link).
  - It adds no new empirical result: every number it prints is already in a saved result file, and the two that
    are new to the main text (the record lengths of Table 6) come from the corrected stakes_table.py.

Applied by master_1204.apply after fix12_status and before signoff_1204. Anonymous-copy fixes: anon_main and
anon_supplement, applied by build_short.py before blind_1204.
"""

STATS = {}


def _sub(text, old, new, who, count=1):
    n = text.count(old)
    if n != count:
        raise SystemExit(f'panel_1205 [{who}]: expected {count} of {old[:80]!r}, found {n}')
    STATS[who] = STATS.get(who, 0) + 1
    return text.replace(old, new)


def _apply(text, pairs, doc):
    for item in pairs:
        old, new, who = item[:3]
        count = item[3] if len(item) > 3 else 1
        text = _sub(text, old, new, f'{doc} {who}', count)
    return text


def _ref_before(text, anchor, entry, who):
    """Insert a reference-list entry before the entry that starts with `anchor`."""
    return _sub(text, '\\item ' + anchor, '\\item ' + entry + '\n\n\\item ' + anchor, f'ref {who}')


# ------------------------------------------------------------------------------------------------ main text ----

MAIN = [
    # abstract
    (r"But relabeling erodes class records and untagged surveillance can provoke crowding, which favors audit trails "
     r"that link accounts to owners.",
     r"But relabeling erodes class records unless false labels are fined, and untagged surveillance can provoke "
     r"crowding; records that make relabeling visible, such as audit trails that link accounts to owners, keep their "
     r"value.", 'R3-006 R2-005 R5-022 abstract'),
    (r"for $K$ classes whose memories lie within $\Delta\eta$, even near instability.",
     r"for $K$ classes whose memories lie within $\Delta\eta$ of a common center, even near instability.",
     'R5-024 abstract'),
    (r"Returns alone attain that rate, but in our calibration they carry thousands of times less information than "
     r"pricing errors.",
     r"Given the dealer primitives and a memory bound, returns alone attain that rate up to logarithms, but in our "
     r"calibration they carry thousands of times less information than pricing errors.", 'R5-020 abstract'),
    ("are machine-checked in Lean~4.\n\\end{abstract}",
     "are machine-checked in Lean~4; the supplement lists where the formal statements differ from the printed "
     "ones.\n\\end{abstract}", 'R5-023 abstract'),

    # introduction, contribution 3
    (r"Verified class records (tags) remove the penalty for class weights before a halt, though memory rates still cost "
     r"$(\Delta\eta)^{-2}$ (Theorem~\ref{n:separation}(iv)), and a pilot removes it after the halt",
     r"Verified class records (tags) remove the penalty for class weights before a halt, and for the halt's effect "
     r"when all classes share one price impact, though memory rates still cost $(\Delta\eta)^{-2}$ "
     r"(Theorem~\ref{n:separation}(iv); class-specific impacts: Proposition~\ref{T-prop:hetimpact}), and a pilot "
     r"removes it after the halt", 'R3-005 intro'),
    (r"convex cost $c_{\mathrm{R}}$, tags lose all value as $c_{\mathrm{R}} \to 0$ (Proposition~\ref{n:relabelmain}).",
     r"convex cost $c_{\mathrm{R}}$ and false labels go unpunished, tags lose all value as $c_{\mathrm{R}} \to 0$ "
     r"(Proposition~\ref{n:relabelmain}); an expected fine at least the private gain from routing restores the value "
     r"of an audit trail (Proposition~\ref{T-prop:auditfine}).", 'R3-006 intro'),
    (r"When stakes are high and the record is long, a supervisor that optimizes either stops monitoring",
     r"When stakes are high and the record is long, a supervisor that is paid for detection, not for the conduct it "
     r"deters, either stops monitoring", 'R3-007 intro'),
    (r"Records that link accounts to beneficial owners keep their value",
     r"Records that link accounts to customers keep their value", 'R2-022 intro'),

    # contribution 4, shortened (page budget) and corrected (R5-025)
    (r"In the dealer equilibrium a cut also moves impact and persistence. On the principal branch, reached continuously "
     r"from zero feedback, the cut still lowers the budget and is still learned without the spacing penalty. At a lower "
     r"equilibrium root, a small cut leaves the market with a higher budget (Theorem~\ref{n:eqcut}). Learning its "
     r"effect costs more than learning the budget. A stationary record reveals the population's response only at the "
     r"record's frequencies, on the unit circle of the complex plane. The cut's effect depends on the population's "
     r"Stieltjes transform, the sum of $1/(D - r)$ over memory rates $r$ weighted by the merged measure, at one real "
     r"point $D$ inside the unit disk. That point, the post-cut equilibrium root, lies between the circle and the "
     r"memory bound $\bar r$. Learning the effect means extrapolating from the circle inward (analytic continuation). "
     r"Near any regular population, with the number of trader groups unrestricted, no estimator beats an error of "
     r"$T^{-h/2}$ in the record length $T$, up to logarithms. An estimator that uses the price record, with the dealer "
     r"primitives and the memory bound known, attains this rate. Here $h$ is the harmonic measure of the unit circle at "
     r"the post-cut root in the disk slit along $[0, \bar r]$. It is the probability that a planar Brownian motion "
     r"started there reaches the circle before it hits the segment (Theorem~\ref{n:exactrate}, "
     r"Figure~\ref{fig:exactrate}). In the worst case, truncating the record attains only a strictly smaller exponent. "
     r"Given those primitives, prices alone suffice in principle. " + __import__('returns_table_1204').intro_sentence(),
     r"In the dealer equilibrium a cut also moves impact and persistence. On the principal branch, reached continuously "
     r"from zero feedback, the cut still lowers the budget and is still learned without the spacing penalty; at a lower "
     r"equilibrium root, a small cut leaves the market with a higher budget (Theorem~\ref{n:eqcut}). The cut's effect "
     r"depends on the population's Stieltjes transform at the post-cut root $D$, a real point inside the unit disk, "
     r"while a stationary record reveals the population only on the unit circle, so learning the effect is analytic "
     r"continuation. Near any regular population, with the number of groups unrestricted, no estimator beats an error "
     r"of $T^{-h/2}$ in the record length $T$, up to logarithms, and an estimator that uses the price record, with the "
     r"dealer primitives and the memory bound known, attains it; $h$ is the harmonic measure of the unit circle at $D$ "
     r"in the disk slit along $[0, \bar r]$ (Theorem~\ref{n:exactrate}, Figure~\ref{fig:exactrate}). Truncating the "
     r"record attains only a smaller exponent. " + __import__('returns_table_1204').intro_sentence(),
     'R5-025 page budget contribution 4'),

    # implications for supervision
    (r"can be calibrated from the price record a supervisor already has. A small quadratic trading charge is an "
     r"example.",
     r"can in principle be calibrated from prices: from a pricing-error record when persistence, impact and a memory "
     r"bound are known, while from raw returns our calibration needs more than $4 \times 10^8$ observations "
     r"(Table~\ref{tab:returnsvserrors}). A small quadratic trading charge is an example when desks share known "
     r"preference parameters; if those differ unobservably, the charge's effect is identified only from a record made "
     r"under it (Proposition~\ref{T-prop:lucas}).", 'R4-003 R3-004 intro'),
    (r"Prices are all a supervisor has where flow cannot be tied to verified owners: decentralized exchanges with "
     r"pseudonymous addresses, fragmented off-exchange pools, cross-border omnibus accounts and relabeled sub-accounts "
     r"(Section~\ref{sec:realinstruments}).",
     r"The price-only benchmark is the position of a supervisor with no record of flow by owner, as behind "
     r"cross-border omnibus accounts or in off-exchange pools that no consolidated trail covers; on decentralized "
     r"exchanges every trade carries an address that its owner can replace cheaply, as one owner can relabel "
     r"sub-accounts, the case of tags with a low relabeling cost (Section~\ref{sec:realinstruments}).",
     'R2-006 intro'),

    # what is new (shortened for the page budget; R2-011)
    (r"We do not claim those results. That market-wide policies need only a reduced-form aggregate while targeted ones "
     r"need structure is Marschak's maxim (Marschak, 1953; Chetty, 2009). What we add is the informational price of "
     r"that structure in a feedback market and its equilibrium form. Kernel sufficiency survives inventory-equilibrium "
     r"pricing. There, a market-wide cut needs more than the aggregate budget but is still learned without the spacing "
     r"penalty (Theorem~\ref{n:eqcut}). And tags have strategic limits. That stability exponents of analytic "
     r"continuation are harmonic measures is classical: it is the two-constants theorem (Nevanlinna, 1970). In an "
     r"annulus it is Hadamard's three-circles theorem, whose exponent is our truncation exponent $\gamma$ "
     r"(Section~\ref{sec:eqcutsec}); Trefethen (2020) quantifies this ill-conditioning of analytic continuation. "
     r"Demanet and Townsend (2019) give sharp rates for extrapolating an analytic function from perturbed equispaced "
     r"samples on an interval. Sharp power laws for the worst case are known too. Grabovsky and Hovsepyan (2020, 2021) "
     r"derive optimal exponents for continuing analytic functions that are bounded in a Hilbert-space norm and small on "
     r"a curve. Brown and Grabovsky (2024) do so for extrapolating completely monotone functions, which are transforms "
     r"of positive measures, as the Stieltjes transform of a positive population is. We do not claim the power law. "
     r"What we add is the reduction of a policy question in an equilibrium market to such a problem, and its "
     r"statistical answer: for a market-wide cut in equilibrium, the error exponent in the record length is $h/2$, with "
     r"$h$ the harmonic measure of the unit circle at the post-cut root in the disk slit along $[0, \bar r]$. Locally no "
     r"estimator beats it, up to logarithms, and one that uses the price record, given the dealer primitives and the "
     r"memory bound, attains it (Theorem~\ref{n:exactrate}).",
     r"We do not claim those results. That market-wide policies need only a reduced-form aggregate while targeted ones "
     r"need structure is our application of Marschak's maxim (Marschak, 1953; Heckman, 2010; Chetty, 2009). What we add "
     r"is the informational price of that structure in a feedback market and its equilibrium form: kernel sufficiency "
     r"survives inventory-equilibrium pricing, where a market-wide cut needs more than the budget but is still learned "
     r"without the spacing penalty (Theorem~\ref{n:eqcut}), and tags have strategic limits. That stability exponents of "
     r"analytic continuation are harmonic measures is classical (the two-constants theorem; Nevanlinna, 1970); in an "
     r"annulus it is Hadamard's three-circles theorem, whose exponent is our truncation exponent $\gamma$. Trefethen "
     r"(2020) quantifies the ill-conditioning of analytic continuation, Demanet and Townsend (2019) give sharp rates for "
     r"extrapolation from equispaced samples, Grabovsky and Hovsepyan (2020, 2021) derive optimal exponents for "
     r"continuing functions bounded in a Hilbert-space norm, and Brown and Grabovsky (2024) do so for completely "
     r"monotone functions, transforms of positive measures as the Stieltjes transform of a positive population is. We "
     r"do not claim the power law. What we add is the reduction of a policy question in an equilibrium market to such a "
     r"problem and its statistical answer: the error exponent in the record length is $h/2$; locally no estimator beats "
     r"it, up to logarithms, and one that uses the price record, given the dealer primitives and the memory bound, "
     r"attains it (Theorem~\ref{n:exactrate}).", 'R2-011 page budget what is new'),

    # machine verification (R5-032; page budget)
    (r"Scripts check every number of the Taiwan calibration (Section~\ref{sec:taiwan}) against the saved result files "
     r"or the registered protocols, and check that the figures quoted for the supervisory episodes "
     r"(Section~\ref{sec:beyond}) appear in the official documents cited; ball arithmetic certifies the roots and "
     r"budgets in the examples after Theorem~\ref{n:eqcut} and the values of $h$ and $\gamma$ tabulated in "
     r"Section~\ref{S-sec:exactrate}. ",
     r"Scripts in the replication archive check the paper's numbers against the saved results and the cited "
     r"documents, and ball arithmetic certifies the roots and the values of $h$ and $\gamma$ "
     r"(Section~\ref{S-sec:exactrate}). ", 'R5-032 machine verification'),

    # Table 1
    (r"for $K$ groups whose memory rates lie within $\Delta\eta$;",
     r"for $K$ groups whose memory rates lie within $\Delta\eta$ of a common center;", 'R5-024 Table 1 caption'),
    (r"weights free of the spacing with verified tags (Theorem~\ref{n:separation}(iv)); the effect, near-parametric "
     r"from a pilot (Theorem~\ref{n:pilot}(ii))",
     r"weights free of the spacing with verified tags (Theorem~\ref{n:separation}(iv)), and the effect too under a "
     r"common impact; the effect, near-parametric from a pilot (Theorem~\ref{n:pilot}(ii))", 'R3-005 Table 1'),
    (r"tag value $\to 0$ as the routing cost $c_{\mathrm{R}} \to 0$ (Proposition~\ref{n:relabelmain})",
     r"without fines, tag value $\to 0$ as the routing cost $c_{\mathrm{R}} \to 0$ (Proposition~\ref{n:relabelmain}); "
     r"with an expected fine $\pi$ it tends to $V_A\min\{1, \pi/b_{\mathcal{H}}\}$ (Proposition~\ref{T-prop:auditfine})",
     'R3-006 Table 1'),

    # empirical calibration paragraph of the introduction
    (r"Per stock-day, tagged flows carry about $5 \times 10^5$ times the information of prices about class "
     r"composition, and that ratio is what the calibration is for.",
     r"Per stock-day, tagged flows carry about $5 \times 10^5$ times the information of prices about class "
     r"composition, a plug-in value at point estimates under a common impact that the data reject ($10^5$ to $10^7$ "
     r"across specifications); that ratio is what the calibration is for.", 'R4-002 intro'),
    (r"A registered out-of-sample test of the feedback premise does not separate",
     r"A pre-specified out-of-sample test of the feedback premise (registered by a commit to the authors' public "
     r"repository, not with a third-party registry; Section~\ref{S-sec:p1t}) does not separate", 'R5-007 R4-010 intro'),
    (r"the 2010 flash crash and the 2014 Treasury flash rally", r"the 2010 Flash Crash and the 2014 Treasury flash rally",
     'R5-048 intro'),
    (r"The other proofs are in Section~\ref{S-app:proofs}.",
     r"The other proofs are in the Online Supplement (Section~\ref{S-app:proofs} and the sections that "
     r"Table~\ref{S-tab:mainmap} lists) and the Technical Appendix.", 'R5-026 R5-018 roadmap'),

    # Section 2.1
    (r"Recovering the cross-sectional distribution is the disaggregation problem (Celov et al., 2010).",
     r"Lewbel (1994) shows that the cross-sectional distribution of geometric-lag coefficients is identified from "
     r"aggregate dynamics; recovering it is the disaggregation problem (Celov et al., 2010).", 'R2-001 sec 2.1'),
    (r"Our aggregate, by contrast, is a closed-loop object: the population's flow moves the prices it responds to. We "
     r"ask what that loop reveals about the population.",
     r"Our aggregate, by contrast, is a closed-loop object: the population's flow moves the prices it responds to. With "
     r"persistence and impact known the loop reduces to an autoregression of infinite order "
     r"(Section~\ref{sec:passive}), the setting of closed-loop identification (Forssell and Ljung, 1999). We ask what "
     r"the loop reveals about the population and at what cost. Lucas (1976) warns that rules estimated before a policy "
     r"need not hold under it; Proposition~\ref{T-prop:lucas} treats rules that respond to policy.",
     'R2-009 R2-010 sec 2.1'),

    # Section 2.2
    (r"Brock and Hommes model fitness-driven switching between predictors, and Heinrich and Kahn study i.i.d.\ mixture "
     r"samples.",
     r"Brock and Hommes (1998) model fitness-driven switching between predictors.", 'R2-016 R5-041 sec 2.2'),
    (r"(De Long et al., 1990; Cutler et al., 1990; Sentana and Wadhwani, 1992).",
     r"(De Long et al., 1990; Cutler et al., 1990; Sentana and Wadhwani, 1992). Grossman (1988) and Gennotte and "
     r"Leland (1990) argue that prices do not reveal how much dynamic hedging is present unless it is observed; with a "
     r"known flow rule and impact and a stationary record we find that the aggregate is revealed and its composition "
     r"is not. Hawkes-process studies measure the endogeneity of price moves by a branching ratio below one "
     r"(Filimonov and Sornette, 2012; Hardiman et al., 2013), a counterpart of our budget $S < 1$, and find it hard to "
     r"pin down near criticality; propagator models measure the decaying impact of a trade (Bouchaud et al., 2004; "
     r"Obizhaeva and Wang, 2013), our persistence $a$.", 'R2-003 R2-002 sec 2.2'),
    (r"puts momentum and contrarian traders who respond to prices into a continuous-time Kyle model, and",
     r"puts momentum and contrarian traders who respond to prices into a continuous-time Kyle model, where stronger "
     r"feedback gives multiple equilibria, as in Theorem~\ref{S-thm:fragility}, and", 'R2-018 sec 2.2'),
    (r"Our lower bounds say when that cannot succeed at any feasible record length. Ibikunle et al.\ (2024) train such "
     r"a map on proprietary exchange data that identify high-frequency traders, in line with the value we assign to "
     r"tags.",
     r"Our lower bounds say when that cannot succeed from prices at any feasible record length. Ibikunle et al.\ "
     r"(2024) train such a map on exchange data that identify high-frequency traders and predict their activity from "
     r"public variables: a class with a distinct footprint in a richer public record can be found where our worst case, "
     r"classes of nearly equal memory seen through prices, says it cannot.", 'R2-017 sec 2.2'),
    (r"give the rate at which identification weakens near a collision.",
     r"give the rate at which identification weakens near a collision, a case of weak identification in the sense of "
     r"Andrews and Cheng (2012).", 'R2-019 sec 2.2'),

    # Section 2.3
    (r"into Prony's method, whose conditioning Moitra (2015) analyzes.",
     r"into a Prony-type method; Moitra (2015) analyzes the conditioning of the related matrix pencil method for nodes "
     r"on the unit circle.", 'R2-014 sec 2.3'),
    (r"Theorem~\ref{n:pilot} is a corollary of Theorem~\ref{n:cost}(iii). Our decision-theoretic framing connects "
     r"Blackwell (1953) and Le Cam (1964) with data-driven control (van Waarde et al., 2020) and aggregate forecasting "
     r"(L\"utkepohl, 1987; Hendry and Hubrich, 2011).",
     r"Theorem~\ref{n:pilot}(i)--(iii) follow from Theorem~\ref{n:cost}(iii); part~(iv), the correction in the dealer "
     r"equilibrium, does not. Our comparison of records follows Blackwell (1953) and Le Cam (1964); asking which "
     r"policies a record decides is the analogue of data informativity in data-driven control (van Waarde et al., "
     r"2020), and our forecasting result (Theorem~\ref{T-n:uniformlog}) relates to aggregate forecasting "
     r"(L\"utkepohl, 1987; Hendry and Hubrich, 2011).", 'R2-025 R2-015 sec 2.3'),

    # Section 2.4
    (r", and classic models identify the composition of informed and uninformed trading from order flow (Hasbrouck, "
     r"1991; Easley et al., 1996).",
     r". Hasbrouck (1991) measures the information content of trades from their price impact, and Easley et al.\ "
     r"(1996) estimate the probability of informed trading from order flow.", 'R2-012 sec 2.4'),
    (r"That is informed order flow, which lies outside the common-public-signal benchmark of the next sentence.",
     r"That is informed order flow, outside our benchmark of a common public signal.", 'R5-042 sec 2.4'),
    (r"Dou et al.\ (2025) and Paulin et al.\ (2019) study collusion and flash-crash contagion among algorithms known to "
     r"the modeller;",
     r"Calvano et al.\ (2020) and Dou et al.\ (2025) study collusion, and Paulin et al.\ (2019) flash-crash contagion, "
     r"among algorithms known to the modeler;", 'R2-020 R5-047 sec 2.4'),
    (r"In regulatory policy, Budish et al.\ (2015) analyze continuous-book cancellation and batch auctions.",
     r"In regulatory policy, Budish et al.\ (2015) analyze latency races to snipe stale quotes in the continuous limit "
     r"order book and propose frequent batch auctions.", 'R2-013 sec 2.4'),
    (r"which complements our benchmark for scheduled holdings (Proposition~\ref{S-thm:instruments}).",
     r"which complements our benchmark for taxes with exit (Theorem~\ref{n:instruments}(ii)).", 'R5-042 sec 2.4'),
    (r"and Menkveld (2016) surveys high-frequency trading.",
     r"and Menkveld (2016) surveys high-frequency trading. Brogaard et al.\ (2014) use Nasdaq data that flag the trades "
     r"of high-frequency traders, and Koijen and Yogo (2019) use investor-level holdings to identify demand that prices "
     r"alone do not; both are class records in our sense.", 'R2-020 sec 2.4'),
    (r"SEC Rule~613 established the Consolidated Audit Trail (CAT) to link orders to customer identities across venues "
     r"(Securities and Exchange Commission, 2012).",
     r"SEC Rule~613 required the self-regulatory organizations to create the Consolidated Audit Trail (CAT), which "
     r"links orders to customers across venues (Securities and Exchange Commission, 2012). In the European Union, "
     r"transaction reports under Article~26 of Regulation (EU) No~600/2014 identify the client and the person or "
     r"algorithm responsible for the investment decision.", 'R2-023 R5-RW1 sec 2.4'),

    # Section 2.5
    (r"It gives one reason for the CAT's architecture: market-wide remedies require only prices, targeted restrictions "
     r"require class records, and cheap relabeling favors owner-linked audit trails.",
     r"If an audit trail prevents relabeling and class tags do not, the trail is worth more "
     r"(Proposition~\ref{n:relabelmain}); the model takes that property of the trail as given and does not explain the "
     r"CAT's design. Inspection games (Avenhaus et al., 2002) and the enforcement of insider-trading rules against "
     r"traders who shape their trades around detection (DeMarzo et al., 1998) are the closest models of monitoring, "
     r"and deterrence by fines goes back to Becker (1968).", 'R2-005 R2-004 sec 2.5'),

    # Table 2
    (r"(Granger, 1980; Zaffaroni, 2004). Observational equivalence",
     r"(Granger, 1980; Zaffaroni, 2004); their distribution is identified from aggregate dynamics (Lewbel, 1994). "
     r"Observational equivalence", 'R2-001 Table 2'),
    (r"under arbitrary causal strategies of the insider and the dealer, and noiseless prices identify it. Sufficiency",
     r"under arbitrary causal strategies of the insider and the dealer, and noiseless prices identify it despite the "
     r"loop. Sufficiency", 'R2-001 Table 2'),
    (r"(Marschak, 1953; Chetty, 2009). Decisions under ambiguity (Manski, 2000).",
     r"(Marschak, 1953; Heckman, 2010; Chetty, 2009). Decisions under ambiguity (Manski, 2000). Invariant minimax "
     r"procedures (the Hunt--Stein theorem; Lehmann and Romano, 2005).", 'R2-024 R2-011 Table 2'),
    (r"(Frankel and Kartik, 2019, 2022; Perez-Richet and Skreta, 2022). & Tags lose all value as the cost of "
     r"relabeling falls to zero.",
     r"(Frankel and Kartik, 2019, 2022; Perez-Richet and Skreta, 2022). Inspection games (Avenhaus et al., 2002); "
     r"insider-trading enforcement (DeMarzo et al., 1998). & Without fines for false labels, tags lose all value as "
     r"the cost of relabeling falls to zero.", 'R2-004 R3-006 Table 2'),
    (r"under the growth condition of Theorem~\ref{n:crowding}; a supervisor that optimizes then stops monitoring or "
     r"randomizes.",
     r"under the growth condition of Theorem~\ref{n:crowding}, at a rate we give; a supervisor paid for detection then "
     r"stops monitoring or randomizes.", 'R2-004 R3-007 Table 2'),

    # Section 3
    (r"and one updating by $L_2$-regularized online gradient descent.",
     r"and one updating by $L_2$-regularized online gradient descent. The flow, not the holding, responds to the "
     r"signal; for desks that target holdings the kernel sums to zero and the budget below is not the stability "
     r"statistic.", 'R3-001 sec 3'),
    (r"(15 U.S.C.\ \S\,78i; MAR Art.\ 12)",
     r"(15 U.S.C.\ \S\,78i(a)(2); 7 U.S.C.\ \S\,6c(a)(5)(C); EU Market Abuse Regulation (MAR) Arts.\ 12 and~15)",
     'R5-RW2 R5-034 sec 3'),
    (r"Mechanical impact in~\eqref{eq:baseline} describes limit-order-book mechanics or inventory-averse dealers "
     r"(Section~\ref{sec:equilibrium}).",
     r"Mechanical impact in~\eqref{eq:baseline} is linear, common to all traders and transitory: a linear approximation "
     r"of order-book impact at a reference trade size, or the impact of inventory-averse dealers "
     r"(Section~\ref{sec:equilibrium}). The positive results are for positive populations that respond to an observed "
     r"mispricing; arbitrageurs who trade against it have negative weights.", 'R3-008 R3-010 sec 3'),
    (r"$u_d, U, \theta_c$ & Class $d$ feedback contribution ($u_d = \kappa q_d$), total feedback $U = \sum_d u_d$, "
     r"policy scale $\theta_c$ \\",
     r"$\bar r, W, \theta$ & Memory bound, total merged weight, scale of a uniform cut \\", 'R5-038 Table 3'),

    # Section 5
    (r"Consider stationary linear equilibria in which $x_t$ is linear in dealer inventory $H_t$ and next-period "
     r"feedback trades $\{u_{i,t+1}\}$.",
     r"Consider stationary linear equilibria in which $x_t$ is linear in dealer inventory $H_t$ and next-period "
     r"feedback trades $\{u_{i,t+1}\}$. Dealers know the feedback rules, hence $S_M$, and no order flow is informed.",
     'R3-009 R3-014 Thm 5.1'),
    (r"while inventory-induced mispricing $x_t$ is earned by risk-averse dealers.",
     r"while the inventory-induced mispricing $x_t$ is the compensation that risk-averse dealers earn for carrying "
     r"inventory.", 'R5-043 Remark 5.2'),
    (r"We call the largest root the \emph{principal equilibrium}. It is the one reached continuously from the "
     r"no-feedback equilibrium as feedback is scaled up, and Theorem~\ref{n:eqcut} shows",
     r"We assume the market sits on the largest root, the \emph{principal equilibrium}: the one reached continuously "
     r"from the no-feedback equilibrium as feedback is scaled up (we make no dynamic stability claim for the other "
     r"roots, and set aside the high-impact dealer roots); Theorem~\ref{n:eqcut} shows", 'R3-011 sec 5'),
    (r"the proof covers a root common to the two economies, and at the principal root their roots differ slightly.",
     r"the proof covers a root common to the two economies, which in that realization is the lower root; at the "
     r"principal root their roots differ slightly, and there the bound is supported numerically.", 'R3-012 sec 5'),
    (r"Economically, forward-looking dealers anticipate predictable feedback trades and incorporate them into current "
     r"quotes.",
     r"Economically, forward-looking dealers anticipate predictable feedback trades and incorporate them into current "
     r"quotes. They know the kernel, which prices reveal only slowly; with an estimated kernel the equilibrium results "
     r"are not shown.", 'R3-009 sec 5'),

    # Section 6.2 (R5-037)
    (r"with probability at least $1-2(L^2+L)e^{-\ell}$ for every $\ell\ge0$ (a new parameter). That version replaces "
     r"$2\sqrt2/\sqrt{T\beta}$ by $2(1+4\ell)/\sqrt T$ and the threshold by $8L(1+4\ell)\le \mathfrak{m}^2\sqrt T$. With "
     r"$\ell=\log\{2(L^2+L)/\beta\}$,",
     r"with probability at least $1-2(L^2+L)e^{-u}$ for every $u\ge0$. That version replaces $2\sqrt2/\sqrt{T\beta}$ by "
     r"$2(1+4u)/\sqrt T$ and the threshold by $8L(1+4u)\le \mathfrak{m}^2\sqrt T$. With $u=\log\{2(L^2+L)/\beta\}$,",
     'R5-037 sec 6.2'),

    # Section 7.1
    (r"A uniform cut scales every group's feedback weight by the same factor $\theta$. It idealizes market-wide "
     r"measures whose incidence does not depend on who trades.",
     r"A uniform cut scales every group's feedback weight by the same known factor $\theta$, with rules otherwise fixed. "
     r"It idealizes market-wide measures whose incidence does not depend on who trades; no instrument in force does "
     r"exactly this, and a common instrument to which desks respond differently is a cut whose targets are unknown "
     r"(Proposition~\ref{T-prop:lucas}).", 'R3-003 sec 7.1'),
    (r"Fair-access statutes (U.S.\ Exchange Act \S\,6(b)(5); MiFID~II Art.\ 53(1)/18(3)) and prime-broker omnibus "
     r"accounts bar arbitrary participant-specific halts,",
     r"Non-discrimination and access rules (U.S.\ Exchange Act \S\S\,6(b)(2), 6(b)(5) and~6(d); Markets in Financial "
     r"Instruments Directive (MiFID~II) Arts.\ 18(3) and~53(1)) and prime-broker omnibus accounts constrain "
     r"participant-specific halts,", 'R5-RW3 R5-034 sec 7.1'),

    # Section 7.2
    (r"Sections~\ref{sec:targeted}--\ref{sec:pilots} develop the separation,",
     r"Part~(iv) concerns weights. With one impact for all classes a class's contribution to the budget is that impact "
     r"times its weight, so tags also settle the halt; with class-specific impacts each contribution needs its own "
     r"impact, and for classes of nearly equal memory prices and tags together need not settle it "
     r"(Proposition~\ref{T-prop:hetimpact}). Sections~\ref{sec:targeted}--\ref{sec:pilots} develop the separation,",
     'R3-005 sec 7.2'),

    # Section 7.3 (R3-017; R5-015 the cutoff is r_cut)
    (r"so it lowers $S$ only when net feedback is positive;",
     r"so it lowers $S$ only when net feedback is positive, and it is guaranteed to preserve stability under the "
     r"small-gain condition of Section~\ref{sec:model}, which a cut cannot break;", 'R3-017 sec 7.3'),
    (r"cutoff $\hat r \in (0, 1)$", r"cutoff $r_{\mathrm{cut}} \in (0, 1)$", 'R5-015 Prop 7.2'),
    (r"$[\hat r - \Delta\eta, \hat r + 2\Delta\eta]$", r"$[r_{\mathrm{cut}} - \Delta\eta, r_{\mathrm{cut}} + 2\Delta\eta]$",
     'R5-015 Prop 7.2 and its proof', 2),
    (r"every group with memory below a cutoff $\hat r$,", r"every group with memory below a cutoff $r_{\mathrm{cut}}$,",
     'R5-015 Thm 7.5'),

    # Section 7.4 and Table 5
    (r"in the realization above ($\bar r = 0.63$, $D_\theta = 0.953$) it is $(0.90, 0.93)$.",
     r"in the realization of Table~\ref{tab:returnsvserrors} (memory bound $\bar r = 0.63$, post-cut root "
     r"$D_\theta = 0.953$) it is $(0.90, 0.93)$ at $D_\theta$, while the truncation bound of "
     r"Theorem~\ref{n:eqcut}(iv) uses the smaller $\gamma(\bar r + \mu)$.", 'R5-028 R4-011 sec 7.4'),
    (r"($50\%$ cut; $\gamma = 0.90$ and $h = 0.93$ at the post-cut root)",
     r"($50\%$ cut; $\gamma = 0.90$ and $h = 0.93$ at the post-cut root; the truncation bound of "
     r"Theorem~\ref{n:eqcut}(iv) has the smaller exponent $\gamma(\bar r + \mu)$)", 'R4-011 Table 5'),
    (r"extrapolated, $4.2 \times 10^{8}$ to $9.9 \times 10^{8}$",
     r"extrapolated, as an order of magnitude, $4.2 \times 10^{8}$ to $9.9 \times 10^{8}$", 'R4-012 Table 5'),
    (r"a fit with no admissible post-cut root counts as an infinite error.",
     r"a fit with no admissible post-cut root counts as an infinite error. The return cells rest on 20 records each and "
     r"carry no interval.", 'R4-012 Table 5'),

    # verification note (shortened; R5-031, R5-032, page budget). The counts sentence is kept word for word.
    (r"Lean~4 proves 29 declarations for it, each from the axioms \texttt{propext}, \texttt{Classical.choice} and "
     r"\texttt{Quot.sound} alone, with no \texttt{sorry} (Table~\ref{S-tab:claims}).",
     r"Lean~4 proves 29 declarations for it from Lean's three standard axioms (Table~\ref{S-tab:claims}).",
     'R5-032 verification note'),
    (r"The Lean statements are for finite populations with $\bar r>0$; from prices the declarations cited take the "
     r"innovation variance in a band, which two further declarations derive from its equilibrium value; in~(iii) they "
     r"use a one-stage grid estimator; and they define $h$ by its boundary-value problem, whose unique solution Lean shows to equal the "
     r"elliptic formula of Section~\ref{S-sec:exactrate} on $(\bar r,1)$. Kakutani's theorem is quoted and no proof "
     r"uses it. The Lean proof does not use two steps proved on paper only, the duality equality and Lemma~B at "
     r"non-real points.",
     r"Section~\ref{T-app:thm74audit} lists the differences and the two steps proved on paper only "
     r"(Section~\ref{S-sec:exactrate}), which the Lean proof does not use.", 'R5-031 verification note'),

    # pilots (R1-007; page budget)
    (r"With both records of length at least $T$, the rate is therefore",
     r"With both records of length at least $T$, and the hypotheses of Theorem~\ref{n:eqcut}(iv) at both roots, the "
     r"rate is therefore", 'R1-007 Thm 7.5(iv)'),
    (r"The analogy is loose: that pilot varied a market rule across stocks rather than removing trader classes within "
     r"a market. We simulate two groups at $0.5 \mp \Delta\eta$ (weights $0.09$ and $0.11$, $4{,}000$ reset records per "
     r"regime, tap noise $0.01$, $400$ replications). The pilot's weight error is flat in the spacing (fitted slope "
     r"$0.02$ over $\Delta\eta \in [0.01, 0.2]$). Prony's method on pre-restriction taps alone has an error that grows "
     r"with slope $-2.8$ until it saturates at the size of the weights.",
     r"The analogy is loose: that pilot varied a market rule across stocks rather than removing trader classes within "
     r"a market. Parts~(ii)--(iii) also need the retained groups to keep their rules during the pilot; if they take "
     r"over the removed class's trades, only part~(iv)'s reading of the post-restriction budget survives. We simulate "
     r"two groups at $0.5 \mp \Delta\eta$ (weights $0.09$ and $0.11$, $4{,}000$ reset records per regime, tap noise "
     r"$0.01$, $400$ replications): the pilot's weight error is flat in the spacing (fitted slope $0.02$ over "
     r"$\Delta\eta \in [0.01, 0.2]$), while Prony's method on pre-restriction taps alone has an error that grows with "
     r"slope $-2.8$ until it saturates.",
     'R3-018 page budget pilots'),

    # Section 7.7
    (r"An owner-linked audit trail prevents routing.",
     r"False labels carry no fine, and routing is invisible in the tags; an owner-linked audit trail prevents routing.",
     'R3-006 R3-020 Prop 7.6 setting'),
    (r"A rejection costs the group $\mathcal{L} > 0$.",
     r"A rejection costs the group $\mathcal{L} > 0$. In~(iii) the supervisor values detection only; if the conduct "
     r"deterred is itself harmful, crowding acts as deterrence, and what fails is supervisory learning, not "
     r"necessarily welfare.", 'R3-007 Thm 7.7 setting'),
    (r"A two-sided test, whose power rises linearly in $J$, slows crowding to $\delta^* \asymp N^{-1/(n-1)}$.",
     r"A two-sided test, whose power rises linearly in $J$, slows crowding: $\delta^* \lesssim N^{-1/(n-1)}$.",
     'R1-003 Thm 7.7(ii)'),
    (r"\emph{Price records do not substitute for owner-linked ones.} Against the test of~(ii) and the group's best "
     r"response to it, the gain of any policy based on $N$ price observations stays strictly below the value $V^*$ of "
     r"an owner-linked record at every $N$.",
     r"\emph{Price records do not substitute for owner-linked ones.} Let $V^* > 0$ be the value of an owner-linked "
     r"record. Against the test of~(ii) and the group's best response to it, the gain of any policy based on $N$ price "
     r"observations stays strictly below $V^*$ at every $N$.", 'R1-004 Thm 7.7(iv)'),

    # Section 7.8
    (r"A desk with memory $r$ picks its scale $q \ge 0$",
     r"A desk with memory $r$, belief parameter $\beta$ (its perceived expected return per unit of signal) and risk "
     r"parameter $b$ picks its scale $q \ge 0$", 'R5-016 sec 7.8'),
    (r"and $c$ a turnover cap (Section~\ref{S-app:instruments}).",
     r"and $c$ a turnover cap (Section~\ref{S-app:instruments}); $V$, $D$ and $T$ are local to this subsection. The "
     r"desk is taxed on the turnover of its exposure $qy_t$, while model~\eqref{eq:baseline} sends the flow $qy_t$ to "
     r"the market: the theorem maps the chosen scale into the model's weight as a reduced form and does not derive the "
     r"price recursion of a desk that trades the change of its exposure.", 'R5-016 R3-002 sec 7.8'),
    (r"The price-only benchmark is a supervisor's actual position wherever flow cannot be tied to verified owners: on "
     r"decentralized exchanges, where replacing an address costs nothing; in fragmented off-exchange pools; behind "
     r"cross-border omnibus accounts; and across sub-accounts that one owner relabels (Proposition~\ref{n:relabelmain}).",
     r"The price-only benchmark is a supervisor's position where no record ties flow to owners, as behind cross-border "
     r"omnibus accounts or in off-exchange pools that no consolidated audit trail covers. On decentralized exchanges every trade carries an address that its owner can replace at "
     r"little cost, and one owner can relabel sub-accounts: these are tags with a low relabeling cost "
     r"(Proposition~\ref{n:relabelmain}).", 'R2-006 sec 7.8'),
    (r"a uniform cut can be calibrated from one price record, with mechanical impact and, on the principal branch, in "
     r"equilibrium.",
     r"a uniform cut can in principle be calibrated from one pricing-error record, given persistence and impact (or "
     r"the dealer primitives) and a memory bound, with mechanical impact and, on the principal branch, in equilibrium; "
     r"from raw returns the records needed are far longer (Table~\ref{tab:returnsvserrors}).",
     'R3-016 R4-003 takeaway 7'),
    (r"surveillance without them can be self-defeating against strategic traders.",
     r"surveillance without them can become uninformative against strategic traders.", 'R3-007 takeaway 7'),

    # Section 8.1: the record lengths and the factor (now 23) come from the corrected stakes_table.py through
    # revision_1128b; the two passes that carried the old values verbatim (clarity_1202_edits.json, improve_1203.py)
    # were updated with them (R4-001).

    # Section 8.2 (only words: every number here is checked by verify_taiwan_numbers.py)
    (r"Estimates use stock fixed effects and stationary date-block bootstrap confidence intervals",
     r"In this section the subscript $c$ indexes the three tagged classes, so $r_c$ and $w_c$ are class persistences "
     r"and responses, not the center of Section~\ref{sec:cost}, and $u_c$ is a class's flow or budget contribution as "
     r"labeled. Estimates use stock fixed effects and stationary date-block bootstrap confidence intervals",
     'R5-014 R5-017 sec 8.2'),
    (r"(\texttt{DealerOwn}, $\hat w = +0.00295$)", r"(dealers' own account, \texttt{DealerOwn} in the exchange's data, "
     r"$\hat w = +0.00295$)", 'R5-033 sec 8.2'),
    (r"the slicing of parent orders by TWAP/VWAP algorithms ($\hat\beta_{F,1} = -1.235$;",
     r"the slicing of parent orders by time- or volume-weighted average price algorithms (first distributed-lag "
     r"coefficient of foreign flow $\hat\beta_{F,1} = -1.235$;", 'R5-033 sec 8.2'),
    (r"it measures the information gap between prices and tags, not whether feedback is present.",
     r"it measures the information gap between prices and tags, not whether feedback is present. It is a plug-in value "
     r"at the point estimates under the common impact that the data reject. A post hoc bootstrap over the estimated "
     r"parameters on the development data ($199$ date-block resamples, record moments held fixed) puts it between "
     r"$1.7 \times 10^{5}$ and $4.1 \times 10^{7}$ ($95\%$; $4.8 \times 10^{5}$ at the point estimates of the "
     r"archived code, Section~\ref{S-app:barrier}).",
     'R4-002 sec 8.2'),
    (r"with the tighter cap $2\max_c|\hat H_c|$ the range is",
     r"with the tighter cap of twice the largest tagged contribution in Table~\ref{tab:taiwan} the range is",
     'R5-030 sec 8.2'),
    (r"A longer bootstrap block changes no sign (widths by at most $27\%$).",
     r"A longer bootstrap block changes no sign and changes interval widths by at most $27\%$.", 'R5-044 sec 8.2'),
    (r"Our registered 2019--2023 out-of-sample holdout (Section~\ref{S-sec:p1t})",
     r"Our registered 2019--2023 out-of-sample holdout (its protocol committed to the authors' public repository after "
     r"the holdout period had ended and before its data were requested, with later amendments; "
     r"Section~\ref{S-sec:p1t})", 'R5-007 R4-010 sec 8.2'),
    (r"In the words fixed before the holdout was opened: ``$D = ",
     r"In the wording fixed for this outcome before the holdout was opened, with the numbers filled in afterwards: "
     r"``$D = ", 'R5-029 sec 8.2'),
    (r"The trust response in Table~\ref{tab:taiwan} therefore has no out-of-sample support.",
     r"The trust response in Table~\ref{tab:taiwan} therefore has no out-of-sample support, and nor has the response of "
     r"the aggregate dealer class of Table~\ref{tab:taiwan}, whose registered outcome is negative "
     r"(Table~\ref{S-tab:p1t_all}).", 'R4-007 sec 8.2'),
    (r"The holdout is underpowered against feedback of this size.",
     r"The holdout is underpowered against feedback of this size. The observed gain is about eleven times the value the "
     r"calibrated loop implies, so the supportive verdict does not support the magnitudes of Table~\ref{tab:taiwan}.",
     'R4-009 sec 8.2'),

    # Section 8.3
    (r"Class positions pin down persistence that prices leave open in $8$ of $8$ and $12$ of $12$ CFTC markets.",
     r"Class positions pin down persistence that prices leave open in all $20$ CFTC markets of two samples ($8$ and "
     r"$12$).", 'R5-046 sec 8.3'),
    (r"of the $19$ registered ones, $8$ pass.",
     r"of the $19$ registered ones, $8$ pass; $2$ of the $19$, CFTC tests that both fail, were registered after earlier "
     r"results on the same data.", 'R4-004 R5-008 sec 8.3'),
    (r"The decline began with an automated program", r"According to the staff report, the decline began with an "
     r"automated program", 'R5-RW4 sec 8.3'),
    (r"The SEC adopted the Consolidated Audit Trail two years later (Securities and Exchange Commission, 2012).",
     r"The futures audit trail already identified those accounts; for equities, the SEC adopted the rule that "
     r"mandated the Consolidated Audit Trail two years later (Securities and Exchange Commission, 2012).",
     'R2-021 sec 8.3'),
    (r"the composition took account-level records: the division the theorems formalize.",
     r"the composition took account-level records, a division that resembles the one the theorems formalize.",
     'R3-RW sec 8.3'),

    # Section 9
    (r"under the observation conditions of Sections~\ref{sec:equilibrium} and~\ref{sec:cost}.",
     r"under the observation conditions of Sections~\ref{sec:model}--\ref{sec:equilibrium}.", 'R5-027 sec 9'),
    (r"First, a market-wide cut is the natural default when targeting cannot be verified. Without tags it is minimax "
     r"over labelings.",
     r"First, for an idealized instrument that scales every group's flow by a known factor with rules fixed, a "
     r"market-wide cut is the natural default when targeting cannot be verified; a common instrument to which desks "
     r"respond differently is not such a cut, and its effect is learned only under it (Proposition~\ref{T-prop:lucas}). "
     r"Without tags the cut is minimax over labelings, for groups that stay in the venue.", 'R3-003 R3-021 sec 9'),
    (r"Smooth quadratic charges can likewise be evaluated from pricing errors alone;",
     r"Smooth quadratic charges can likewise be evaluated from pricing errors alone when desks share known "
     r"preferences;", 'R3-004 sec 9'),
    (r"verified flow tags remove the spacing penalty for weights, and a pilot",
     r"verified flow tags remove the spacing penalty for weights, and for the halt under a common impact, and a pilot",
     'R3-005 sec 9'),
    (r"routing orders across labels erodes their value (Proposition~\ref{n:relabelmain}),",
     r"routing orders across labels erodes their value unless false labels are fined (Proposition~\ref{n:relabelmain}; "
     r"Section~\ref{T-app:enforcement}),", 'R3-006 sec 9'),
    (r"Records linked to beneficial owners, such as the cross-venue customer linkage in consolidated audit trails,",
     r"Records linked to customers, such as the cross-venue customer linkage of the Consolidated Audit Trail,",
     'R2-022 R5-048 sec 9'),
    (r"Repeated reputation is left out.",
     r"A repeated version of the surveillance game, with a committed rule, is in Section~\ref{T-app:enforcement}; "
     r"reputation under incomplete information is left out.", 'R5-012 R3-019 sec 9'),
    (r"Discrete time abstracts from continuous-book cancellations and sub-millisecond races "
     r"(Sections~\ref{S-sec:scope} and~\ref{S-sec:natural_experiments}, Proposition~\ref{S-prop:natural_exp}).",
     r"Discrete time abstracts from continuous-book cancellations and sub-millisecond races "
     r"(Section~\ref{T-sec:latency_batch}, a conjecture). Impact is linear, common and transitory, flow responds to "
     r"the level of a filtered pricing error, dealers know the kernel, passive capital is price-inelastic, and there "
     r"is one asset and one venue; Theorem~\ref{n:suff} needs none of this, and Propositions~\ref{T-prop:lucas} "
     r"(Lucas, 1976) and~\ref{T-prop:hetimpact} relax two of these assumptions.", 'R5-010 R3-008 R3-001 R3-009 R3-013 R3-021 R2-010 sec 9'),

    # ---- page budget (R5-019): the main text must stay within 40 pages after the additions above ----
    (r"Third, a supervisor can cross the line with verified class records, which remove this penalty for the classes' "
     r"weights, or with a pilot of the halt, which removes it after the fact. But relabeling erodes class records "
     r"unless false labels are fined, and untagged surveillance can provoke crowding; records that make relabeling "
     r"visible, such as audit trails that link accounts to owners, keep their value.",
     r"Third, verified class records remove this penalty for the classes' weights, and a pilot of the halt removes it "
     r"after the fact; but relabeling erodes class records unless false labels are fined, and untagged surveillance "
     r"can provoke crowding.", 'page budget abstract'),
    (r"\textbf{Beyond exponential memory.} The exponent $4K-2$ does not rely on exponential memory or linear rules. For "
     r"any family of causal rules smooth in a type parameter, with $2K-1$ bounded derivatives, two $K$-type populations "
     r"within $\Delta$ give flow gaps of order $\Delta^{2K-1}$. Telling them apart takes of order $\Delta^{-(4K-2)}$ "
     r"passive observations. For linear rules satisfying a local derivative rank condition, exponential and power-law "
     r"memory among them, minimum-distance recovery attains that order (Theorems~\ref{S-n:univ} and~\ref{S-n:shape}).",
     r"\textbf{Beyond exponential memory.} The exponent $4K-2$ does not rely on exponential memory or linear rules: it "
     r"holds for causal rules smooth in a type parameter, and minimum-distance recovery attains it for linear rules "
     r"with power-law memory among others (Theorems~\ref{S-n:univ} and~\ref{S-n:shape}).", 'page budget sec 6.4'),
    (r"\textbf{Identification equals forecast loss.} In a Gaussian feedback market, the information a price record "
     r"carries about two candidate populations is half their cumulative excess forecast error relative to the "
     r"innovation variance (Theorem~\ref{T-n:dual}). Populations that forecast alike are therefore hard to tell apart. "
     r"Composition matters for attributing price moves to traders, not for forecasting them: a fitted autoregression "
     r"of logarithmic order attains the oracle forecast risk up to $O(\sigma^2\log T/T)$ (Ing and Wei, 2005; "
     r"Theorems~\ref{T-n:irr} and~\ref{T-n:uniformlog}).",
     r"\textbf{Identification equals forecast loss.} The information a Gaussian price record carries about two "
     r"populations is half their cumulative excess forecast error (Theorem~\ref{T-n:dual}), and a fitted "
     r"autoregression of logarithmic order attains the oracle forecast risk (Ing and Wei, 2005; "
     r"Theorems~\ref{T-n:irr} and~\ref{T-n:uniformlog}): composition matters for attributing price moves, not for "
     r"forecasting them.", 'page budget sec 6.4'),
    (r"This introduces a second exogenous innovation channel. It does not alter pathwise kernel sufficiency "
     r"(Theorem~\ref{n:suff}), which allows any public signal, and the lower bound of Theorem~\ref{S-n:univ}, which "
     r"allows any smooth causal rule of the observed history, still applies when the observed innovations are Gaussian.",
     r"Kernel sufficiency (Theorem~\ref{n:suff}) and the lower bound of Theorem~\ref{S-n:univ} still apply, the latter "
     r"with Gaussian observed innovations.", 'page budget Remark 5.3'),
    (r"\textbf{Which ceiling.} In equilibrium the binding stability limit as feedback grows is the fold of "
     r"Theorem~\ref{S-thm:fragility}: at the feedback scale $\lambda_{\mathrm{crit}}$, the principal equilibrium "
     r"disappears while $S^* < 1$. A ceiling stated in terms of $S^*$ must therefore sit below $S^*(\lambda_{\mathrm{crit}})$. "
     r"Both $\lambda_{\mathrm{crit}}$ and $S^*(\lambda_{\mathrm{crit}})$ depend on the population only through $S_M$ on "
     r"$[\max(D_{\min}, \bar r), 1]$ and the dealer primitives. The plug-in estimator of Theorem~\ref{n:eqcut}(iv) "
     r"therefore estimates them as well; we do not state that rate.",
     r"\textbf{Which ceiling.} In equilibrium the binding limit is the fold of Theorem~\ref{S-thm:fragility}, where the "
     r"principal equilibrium disappears while $S^* < 1$; a ceiling on $S^*$ must sit below its value there, which "
     r"depends on the population only through $S_M$ (we do not state the rate of its plug-in estimate).",
     'page budget sec 7.4'),
    (r"The exponent $h(D_\theta)$ is the share of $D_\theta$'s view that the circle occupies. The closer the post-cut "
     r"root lies to the memories, the more of the answer is carried by long memories that the record sees only in its "
     r"far tail, and the slower the rate. ",
     r"The closer the post-cut root lies to the memories, the slower the rate. ", 'page budget sec 7.4'),
    (r"Formalizing the proofs led us to restate Theorem~\ref{n:passiveupper} with the constants Lean proves. It also "
     r"showed that a randomized-monitoring equilibrium in Theorem~\ref{n:crowding} needs a condition on monitoring "
     r"costs: without it, existence can fail when the cost jumps at the smallest monitoring level. ",
     r"Formalizing the proofs led us to restate Theorem~\ref{n:passiveupper} with the constants Lean proves and to add "
     r"a cost condition to Theorem~\ref{n:crowding}(iii). ", 'page budget machine verification'),
    (r"The fundamental is a random walk whose increments are serially uncorrelated and independent of the pricing "
     r"error, so returns at lags $i \ge 1$ have the autocovariances of $\Delta x_t$, and $\hat c_u$ undoes the second "
     r"difference. Fundamental news drops out of the population lags and still contributes to the sampling variance of "
     r"$\hat c$. The double sum stays short because memories are bounded by $\bar r$ and the budget by "
     r"$1 - \mathfrak{m}$, which makes the pricing error's autocovariances decay geometrically. The rate survives; the "
     r"constants do not, and Section~\ref{sec:returnsvserrors} measures the difference.",
     r"Returns at lags $i \ge 1$ have the autocovariances of $\Delta x_t$, because the fundamental is a random walk "
     r"independent of the pricing error, and $\hat c_u$ undoes the second difference. The rate survives; the constants "
     r"do not (Section~\ref{sec:returnsvserrors}).", 'page budget sec 7.4'),
    (r"The contrast between~(i) and~(ii)--(iii) is the economic content. A targeted restriction that cannot be "
     r"evaluated in advance from prices can be evaluated after a pilot, from prices alone. Phased or temporary "
     r"restrictions are therefore informative in a way that forecasts are not. What a pilot cannot supply is the first "
     r"decision: the restriction is imposed once without the information. Part~(iv) shows what survives when the "
     r"restriction moves impact and persistence: the retained groups then enter the difference of effective taps "
     r"through $\Upsilon_D - \Upsilon_{D'}$. The decision-relevant post-restriction budget is read from the pilot "
     r"record alone, and the removed groups' composition after a correction that the two dealer roots fix.",
     r"The contrast between~(i) and~(ii)--(iii) is the economic content: a targeted restriction that cannot be "
     r"evaluated in advance from prices can be evaluated after a pilot, from prices alone, though the first decision "
     r"is taken without the information. When the restriction moves impact and persistence, the post-restriction "
     r"budget is still read from the pilot record alone (part~(iv)).", 'page budget sec 7.6'),
]


MAIN_MORE = [
    (r"Fix the dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2)$ with $\Lambda_0 > 0$ and a positive population "
     r"($w_i > 0$) with memory rates at most $\bar r < 1$.",
     r"Fix the dealer primitives $(\bar a, A, \sigma_F^2, \sigma_\xi^2)$ with $\Lambda_0 > 0$ and a positive population "
     r"($w_i > 0$) with memory rates at most $\bar r \in (0, 1)$.", 'R1-015 Thm 7.3'),
    (r"pre-cut root $D \ge \max(D_{\min},\bar r)+\mu$, and",
     r"pre-cut root $D \ge \max(D_{\min},\bar r)+\mu$ with $\bar r + \mu < 1$, and", 'R1-015 Thm 7.3(iv)'),
    (r"Part~(iv) is machine-checked end to end for finite populations, from the stationary Gaussian law of the record",
     r"Part~(iv) is machine-checked end to end for finite populations, from the stationary Gaussian law of the record, "
     r"for populations that meet its hypotheses (no Lean declaration exhibits one)", 'R1-021 sec 7.3'),
    (r"Reaching $5\%$ error takes roughly $2.03 \times 10^6$ public-response repetitions but only $2$ class reports.",
     r"Reaching $5\%$ error takes roughly $2.03 \times 10^6$ public-response repetitions but only $2$ class reports (the "
     r"response is to a unit flow impulse, so its first coordinate is $\kappa = 0.5$, and the class report has mean "
     r"$\kappa w_1$).", 'R4-020 Figure 1'),
    (r"across Baseline, Limit-Excluded ($\hat{\kappa}=0.00409$), and First-Differenced $\Delta x_t$",
     r"across the baseline, limit days excluded ($\hat{\kappa}=0.00409$), and first differences $\Delta x_t$",
     'R5-053 Figure 5 caption'),
    (r"Two of them, a return-forecast check (fail) and a state-tracking check (pass), were exploratory and not "
     r"registered;",
     r"The trend-following class fails in $4$ of $8$ CFTC markets and the less persistent class in $3$ of $12$; of the "
     r"$11$ registered Binance tests, $6$ fail and $1$ is not supported. Two outcomes, a return-forecast check (fail) "
     r"and a state-tracking check (pass), were exploratory and not registered;", 'R4-006 sec 8.3'),
    (r"\item Niroula, P., Niroula, P., Khatiwada, S., 2026c. After a breach, and beyond linear rules: Companion results "
     r"to ``Observationally equivalent algorithms''. Working paper.",
     r"\item Niroula, P., Niroula, P., Khatiwada, S., 2026c. After a breach, and beyond linear rules: Companion results "
     r"to ``Observationally equivalent algorithms''. Working paper, 13 November 2026.", 'R2-026 refs'),
]


SUPP = [
    (r"Let $p_t$ be the price, $p^*$ the fundamental value and $x_t=p_t-p^*$ the pricing error.",
     r"Let $p_t$ be the price, $F_t$ the fundamental value (written $p^*$ where it is held fixed, as in a reset "
     r"experiment) and $x_t=p_t-F_t$ the pricing error.", 'R5-021 S1'),
    (r"in particular $H(1)=\sum_jh_j=\kappa/(1-S)$", r"in particular $H(1)=\sum_j\upsilon_j=\kappa/(1-S)$", 'R5-060 S1'),
    (r"This section states the paper's main result.",
     r"This section states the sufficiency result of Main Section~\ref{M-sec:sufficiency}.", 'R2-008 S2'),
    (r"Of 23 recorded outcomes, 11 pass.",
     r"Of the 21 class-report outcomes, 9 pass (8 of the 19 registered); two noise-injection checks also pass.",
     'R5-009 R4-005 S6'),
    (r"near instability prices are strongly dependent, and extends to finite samples",
     r"near instability prices are strongly dependent, but the bound extends to finite samples", 'R5-061 S4'),
    (r"In those simulations, the costs of Section~\ref{sec:cost} hold",
     r"In simulations of saturating and learning rules reported in the companion note, the costs of "
     r"Section~\ref{sec:cost} hold", 'R5-062 S6'),
    (r"Reverse-causality check (\S7.1)", r"Reverse-causality check (protocol \S7.1)", 'R5-063 Table S5'),
    (r"Per-stock gains (\S7.2)", r"Per-stock gains (protocol \S7.2)", 'R5-063 Table S5'),
    (r"(\texttt{certify\_numerics\_1202.py})", r"(a script in the replication archive)", 'R5-066 S17', 2),
    (r"(Monte Carlo standard errors below $0.0004$)",
     r"(Monte Carlo standard errors below $0.0004$; for the statistic at $\lambda = 5$ it is $0.0013$)", 'R4-018 S18'),
    (r"and $K=2$ spacings below $0.25$ use", r"and $K=2$ spacings of $0.25$ and below use", 'R4-019 Table S2'),
    (r"with the estimation code of the baseline unchanged.",
     r"with the estimation code archived with this paper. The run that produced Main Table~\ref{M-tab:taiwan} on "
     r"21~November 2026 recorded code hashes that differ from those of the archived files; the archived code re-extracts "
     r"the panel and gives the baseline of Table~\ref{tab:p1m_sensitivity}.", 'R4-017 S15'),
    (r"computed with the executor's own functions,",
     r"computed with the functions of the archived executor (the version of 28~November 2026),", 'R4-017 S18'),
    (r"Of the 21 class-report outcomes 9 pass, 8 of the 19 registered.",
     r"Of the 21 class-report outcomes 9 pass, 8 of the 19 registered (2 of the 19, CFTC tests that both fail, were "
     r"registered after earlier results on the same data).", 'R4-004 S18.1'),
    (r"\le \min\{k\delta_0^2", r"\le \min\{c_{\mathrm{d}}\delta_0^2", 'R1-005 S9', 2),
    (r"($\delta_0, k > 0$)", r"($\delta_0 > 0$)", 'R1-005 S9.4'),
    (r"with ordered largest weights $q_{\max}^{(2)} < q_{\max}^{(1)}$ separated by order $W/K^2$",
     r"with ordered largest weights $q_{\max}^{(2)} < q_{\max}^{(1)}$ separated by order $W/K^2$ (as for the Gauss and "
     r"Gauss--Radau pair, Proposition~\ref{T-prop:maxweight})", 'R1-006 S8.5'),
    (r"$\tilde M_0 = h_DM_0$", r"$\tilde M_0 = \Upsilon_DM_0$", 'R1-009 S17'),
    (r"For $0\le h\le L'$, the finite second-difference identity", r"For $0\le u\le L'$, the finite second-difference "
     r"identity", 'R1-010 S17'),
    (r"and Lipschitz continuity of $\Phi$ gives",
     r"and Lipschitz continuity of the map $D \mapsto 1 - (1 - \bar a/D)S_M(1)/S_M(D)$ on the search interval (as in "
     r"part~(iii)) gives", 'R1-011 S16'),
    (r"For the moment-matched two-group economies $\theta_0,\theta_1$ defined below",
     r"For the moment-matched two-group economies $\theta_0,\theta_1$ defined above", 'R1-012 S4.4'),
    (r"$J=cN\delta^n$; integer $n\ge3$ at general $n$ & ---\\",
     r"$J=cN\delta^n$; integer $n\ge3$ at general $n$, with the strict bound and the record choice "
     r"(\texttt{recordvalue\_\allowbreak{}iii\_\allowbreak{}strict\_\allowbreak{}general}, "
     r"\texttt{recordvalue\_\allowbreak{}iii\_\allowbreak{}choice\_\allowbreak{}general}) & ---\\",
     'R1-020 Table S6'),
    (r"Proposition~\ref{n:relabel} & Section~\ref{T-app:relabel} \\",
     r"Proposition~\ref{n:relabel} & Section~\ref{app:proofs} (extensions: Section~\ref{T-app:relabel}) \\",
     'R5-011 Table S1'),
]


TECH = [
    (r"As $\Delta_{\mathrm{tick}}/\sigma \to 0$, independent reset impulses preserve the $(\Delta\eta)^{4K-2}$ lower "
     r"bound with Sheppard efficiency $1 - \Delta_{\mathrm{tick}}^2/(12\sigma^2) + O(\Delta_{\mathrm{tick}}^4/\sigma^4)$, "
     r"while passive $\mathrm{AR}(1)$ records incur double-quantization Whittle factor $1 - (1 - a^2)"
     r"\Delta_{\mathrm{tick}}^2/(6\sigma^2) + O(\Delta_{\mathrm{tick}}^4/\sigma^4)$ alongside Markov-chain conditioning "
     r"loss.",
     r"The data-processing step concerns rounding by the observer of an unrounded record; when the exchange's tick "
     r"clearing feeds back into the dynamics it is not covered.", 'R1-001 Thm T9.1(ii)'),
    (r"This preserves the $(\Delta\eta)^{4K-2}$ order on independent reset impulses, with the small-tick Sheppard and "
     r"Whittle factors of the statement; the zero of $1 - \Delta_{\mathrm{tick}}^2/(12\sigma^2)$ at "
     r"$\Delta_{\mathrm{tick}} = 2\sqrt{3}\,\sigma$ is an expansion artifact.",
     r"This preserves the $(\Delta\eta)^{4K-2}$ order on independent reset impulses. \emph{Remark, not proved here.} "
     r"For small ticks one expects a Sheppard factor $1 - \Delta_{\mathrm{tick}}^2/(12\sigma^2)$ on reset impulses and a "
     r"factor $1 - (1 - a^2)\Delta_{\mathrm{tick}}^2/(6\sigma^2)$, with a further conditioning loss, on passive "
     r"$\mathrm{AR}(1)$ records, each up to $O(\Delta_{\mathrm{tick}}^4/\sigma^4)$; we do not derive these expansions, "
     r"nor the case of closed-loop tick clearing.", 'R1-001 proof T9.1'),
    (r"under $\tau + U[0, \tau_{\mathrm{jitter}}]$ with $\Delta_{\mathrm{lat}} \le \tau$, unconditional arrival sniping "
     r"is bounded by $\Delta_{\mathrm{lat}}/(\tau + \tau_{\mathrm{jitter}})$,",
     r"under $\tau + U[0, \tau_{\mathrm{jitter}}]$ with $\Delta_{\mathrm{lat}} \le \tau$, the probability that a signal "
     r"arriving uniformly in the batch falls in its last $\Delta_{\mathrm{lat}}$ is at most $\Delta_{\mathrm{lat}}/\tau$,",
     'R1-002 Conj T7.1'),
    (r"stochastic clock distributions are proved on paper.",
     r"the statements about stochastic clock distributions are argued informally and not proved.", 'R1-002 T7'),
    (r"At the interior optima of Proposition~\ref{S-n:relabel}:",
     r"At the interior optima of Proposition~\ref{S-n:relabel}, write $a = \alpha_{\mathcal H}$ for the harm and "
     r"$s = s_{\mathcal B}$ for the benign surplus (in this corollary only; elsewhere $a$ is the persistence of "
     r"model~\eqref{M-eq:baseline}):", 'R1-013 Cor T4.1'),
    (r"On paper only: parts (i) and (ii) of Lemma~\ref{lem:everyK} (the weights are Christoffel numbers, and the "
     r"quasi-orthogonal rules are exact), part (i) of the proposition, and the Gaussian testing bound itself.",
     r"On paper only: part (i) of Lemma~\ref{lem:everyK} (the weights are Christoffel numbers), part (i) of the "
     r"proposition, and the Gaussian testing bound itself. Lean proves the exactness of the quasi-orthogonal rules "
     r"(\texttt{p1\_\allowbreak{}quasi\_\allowbreak{}orthog\_\allowbreak{}quadrature\_\allowbreak{}exact}), and it "
     r"proves the conclusion of Main Proposition~\ref{M-n:target}(ii) for every $K \ge 2$ "
     r"(\texttt{prop\_\allowbreak{}7\_\allowbreak{}2\_\allowbreak{}ii\_\allowbreak{}halt\_\allowbreak{}everyK}) through "
     r"a different pair of rules, the odd and even points of a M\"obius-transformed binomial grid "
     r"(\texttt{lemma\_\allowbreak{}everyK}), not through the pair of this proposition.", 'R1-018 R1-014 T1'),
    (r"Thm.~\ref{M-n:cost} & Rodrigues/Rolle Gauss",
     r"Thm.~\ref{M-n:cost} & (the window $[-1,1]$ and the matched moments of the pair are stated in "
     r"\texttt{thm61\_\allowbreak{}passive\_\allowbreak{}window} and "
     r"\texttt{thm61\_\allowbreak{}reset\_\allowbreak{}window}) Rodrigues/Rolle Gauss", 'R1-019 Table T5'),
    (r"(scorecard: 9 of 21 class-report outcomes pass, 8 of 19 registered)",
     r"(scorecard: 9 of 21 class-report outcomes pass, 8 of 19 registered; 2 of the 19 were registered after earlier "
     r"results on the same data)", 'R4-004 Table T3'),
]

TECH_BIB = [
    (r"\bibitem[Blackwell(1953)]", r"\bibitem[Becker(1968)]{becker1968} Becker, G.S. (1968). Crime and punishment: An "
                                   r"economic approach. \emph{Journal of Political Economy} 76(2), 169--217."),
    (r"\bibitem[Hale and Townsend(2013)]", r"\bibitem[Green and Porter(1984)]{greenporter1984} Green, E.J., and R.H. "
                                           r"Porter (1984). Noncooperative collusion under imperfect price information. "
                                           r"\emph{Econometrica} 52(1), 87--100."),
    (r"\bibitem[Szeg\H{o}(1975)]", r"\bibitem[Lucas(1976)]{lucas1976} Lucas, R.E. (1976). Econometric policy evaluation: "
                                   r"A critique. \emph{Carnegie-Rochester Conference Series on Public Policy} 1, 19--46."
                                   "\n" r"\bibitem[Politis and Romano(1994)]{politisromano1994} Politis, D.N., and J.P. "
                                   r"Romano (1994). The stationary bootstrap. \emph{Journal of the American Statistical "
                                   r"Association} 89(428), 1303--1313."),
]


def tech_text(t):
    import re
    t = _apply(t, TECH, 'tech')
    # the inline citations (R5-058) are shortened at their source (lucas_1204, enforcement_1204, noise_posthoc_1204)
    for anchor, entry in TECH_BIB:
        t = _sub(t, anchor, entry + "\n" + anchor, 'tech bib R5-058')
    return t


def supp_text(t):
    import re
    t = _apply(t, SUPP, 'supp')
    # R5-021: in Sections S2-S3 the total order flow is Y_t (as in the main text) and the memory state is tilde y
    end = t.index(r"chooses scale $q \ge 0$ on the normalized filter")
    head, tail = t[:end], t[end:]
    head, n = re.subn(r"(?<![\w{\\])y_t(?![\w])", "Y_t", head)
    STATS['supp R5-021 Y_t'] = n
    t = head + tail
    n = t.count("m_{i,")
    t = t.replace("m_{i,", r"\tilde y_{i,")
    STATS['supp R5-021 state'] = n
    # R5-070: supplement equations carry the S prefix like its sections, results, tables and figures
    t = _sub(t, "\\begin{document}", "\\renewcommand{\\theequation}{S\\arabic{equation}}\n\\begin{document}",
             'supp R5-070')
    return t


def _dedupe_proof_heads(t):
    """R5-064: a bold run-in heading followed at once by the same proof head."""
    import re
    t, n = re.subn(r"\\paragraph\{(Proof of [^\n]*?)\.\}\n(\\begin\{proof\}\[\1\])", r"\2", t)
    STATS['dedupe proof heads'] = n
    return t


# reference entries, each inserted before the entry that follows it alphabetically
MAIN_REFS = [
    ('Auclert, A.', r"Andrews, D.W.K., Cheng, X., 2012. Estimation and inference with weak, semi-strong, and strong "
                    r"identification. \emph{Econometrica} 80(5), 2153--2211."),
    ('Balcau, A.-B.', r"Avenhaus, R., von Stengel, B., Zamir, S., 2002. Inspection games. In: Aumann, R.J., Hart, S. "
                      r"(Eds.), \emph{Handbook of Game Theory with Economic Applications}, Vol.~3. Elsevier, "
                      r"Amsterdam, pp.~1947--1987."),
    ('Berk, K.N.', r"Becker, G.S., 1968. Crime and punishment: An economic approach. \emph{Journal of Political Economy} "
                   r"76(2), 169--217."),
    ('Brain, D.', r"Bouchaud, J.-P., Gefen, Y., Potters, M., Wyart, M., 2004. Fluctuations and response in financial "
                  r"markets: The subtle nature of `random' price changes. \emph{Quantitative Finance} 4(2), 176--190."),
    ('Brown, H.J.', r"Brogaard, J., Hendershott, T., Riordan, R., 2014. High-frequency trading and price discovery. "
                    r"\emph{Review of Financial Studies} 27(8), 2267--2306."),
    ('Celov, D.', r"Calvano, E., Calzolari, G., Denicol\`o, V., Pastorello, S., 2020. Artificial intelligence, "
                  r"algorithmic pricing, and collusion. \emph{American Economic Review} 110(10), 3267--3297."),
    ('Donoho, D.L.', r"DeMarzo, P.M., Fishman, M.J., Hagerty, K.M., 1998. The optimal enforcement of insider trading "
                     r"regulations. \emph{Journal of Political Economy} 106(3), 602--632."),
    ('Forni, M.', r"Filimonov, V., Sornette, D., 2012. Quantifying reflexivity in financial markets: Toward a prediction "
                  r"of flash crashes. \emph{Physical Review E} 85(5), 056108."),
    ('Foucault, T.', r"Forssell, U., Ljung, L., 1999. Closed-loop identification revisited. \emph{Automatica} 35(7), "
                     r"1215--1241."),
    ('Grabovsky, Y., 2022', r"Gennotte, G., Leland, H., 1990. Market liquidity, hedging, and crashes. \emph{American "
                            r"Economic Review} 80(5), 999--1021."),
    ('Grossman, S.J., Miller', r"Grossman, S.J., 1988. An analysis of the implications for stock and futures price "
                               r"volatility of program trading and dynamic hedging strategies. \emph{Journal of "
                               r"Business} 61(3), 275--298."),
    ('Hasbrouck, J.', r"Hardiman, S.J., Bercot, N., Bouchaud, J.-P., 2013. Critical reflexivity in financial markets: A "
                      r"Hawkes process analysis. \emph{European Physical Journal B} 86(10), "
                      r"doi:10.1140/epjb/e2013-40107-3."),
    ('Heinrich, P.', r"Heckman, J.J., 2010. Building bridges between structural and program evaluation approaches to "
                     r"evaluating policy. \emph{Journal of Economic Literature} 48(2), 356--398."),
    ('Koyck, L.M.', r"Koijen, R.S.J., Yogo, M., 2019. A demand system approach to asset pricing. \emph{Journal of "
                    r"Political Economy} 127(4), 1475--1515."),
    ('Leipus, R.', r"Lehmann, E.L., Romano, J.P., 2005. \emph{Testing Statistical Hypotheses}, 3rd ed. Springer, New "
                   r"York."),
    ('Linnainmaa, J.T.', r"Lewbel, A., 1994. Aggregation and simple dynamics. \emph{American Economic Review} 84(4), "
                         r"905--918."),
    ('Oymak, S.', r"Obizhaeva, A.A., Wang, J., 2013. Optimal trading strategy and supply/demand dynamics. \emph{Journal "
                  r"of Financial Markets} 16(1), 1--32."),
]


def _main_refs(t):
    # R5-056 / R2-026: Liu before Lutkepohl (Lucas goes between them)
    lut = r"\item L\"utkepohl, H., 1987. \emph{Forecasting Aggregated Vector ARMA Processes}. Lecture Notes in Economics and Mathematical Systems 284. Springer, Berlin."
    i = t.index(lut)
    j = t.index(r"\item Liu, P., Ammari, H., 2023.")
    k = t.index('\n', j)
    liu = t[j:k]
    if not (i < j and t[i + len(lut):j].strip() == ''):
        raise SystemExit('panel_1205 [refs]: Lutkepohl and Liu not adjacent')
    lucas = (r"\item Lucas, R.E., 1976. Econometric policy evaluation: A critique. \emph{Carnegie-Rochester Conference "
             r"Series on Public Policy} 1, 19--46.")
    t = t[:i] + liu + '\n\n' + lucas + '\n\n' + lut + t[k:]
    STATS['ref R5-056 order'] = 1
    for anchor, entry in MAIN_REFS:
        t = _ref_before(t, anchor, entry, anchor)
    return t


def main_text(t):
    t = _apply(t, MAIN, 'main')
    return _main_refs(t)


MOVE_START = "\\begin{figure}[!htbp]\n  \\centering\n  \\includegraphics[width=\\linewidth]{fig_barrier_admissible.pdf}"
MOVE_END_LABEL = r"\label{tab:years}"


def move_years(main, supp):
    """Page budget (R5-019): Figure 3 (near instability) and Table 4 (calendar years) move to the Online Supplement,
    after Proposition S4.5, which they illustrate; the main text points there."""
    a = main.index(MOVE_START)
    b = main.index(r"\end{table}", main.index(MOVE_END_LABEL)) + len(r"\end{table}")
    block = main[a:b]
    if block.count(r"\begin{figure}") != 1 or block.count(r"\begin{table}") != 1:
        raise SystemExit('panel_1205 [move]: block not recognised')
    main = main[:a] + main[b:].lstrip('\n')
    for old, new in ((r"Table~\ref{tab:years}", r"Table~\ref{S-tab:years}"),
                     (r"Figure~\ref{fig:near-instability}", r"Figure~\ref{S-fig:near-instability}")):
        n = main.count(old)
        if n < 1:
            raise SystemExit(f'panel_1205 [move]: no {old}')
        main = main.replace(old, new)
        STATS['move ' + old] = n
    supp = _sub(supp, r"Main Figure~\ref{M-fig:near-instability}", r"Figure~\ref{fig:near-instability}", 'move supp')
    i = supp.index(r"\end{proposition}", supp.index(r"\label{prop:nearcrit}")) + len(r"\end{proposition}")
    supp = supp[:i] + "\n\n" + block + "\n" + supp[i:]
    return main, supp


TAIL_START = r"The factor $\beta^{-1}$ in the record length comes from Chebyshev's inequality"


def move_tail(main, supp):
    """Page budget (R5-019): the sub-exponential version of Theorem 6.2 moves to Section S7; the main text keeps one
    sentence that points there."""
    a = main.index(TAIL_START)
    b = main.index('\n\n', a)
    para = main[a:b]
    if 'Parts (i) and (ii) as displayed keep' not in para:
        raise SystemExit('panel_1205 [tail]: paragraph not recognised')
    main = main[:a] + (r"The factor $\beta^{-1}$ in the record length comes from Chebyshev's inequality, which keeps "
                       r"the proof elementary; Section~\ref{S-app:proofs} states a machine-checked version with a "
                       r"logarithmic factor in its place.") + main[b:]
    moved = (para.replace(r"Theorem~\ref{n:separation}", r"Main Theorem~\ref{M-n:separation}")
                 .replace(r"the displayed bound", r"the bound of Main Theorem~\ref{M-n:passiveupper}"))
    i = supp.index(r"\noindent The proofs of main-text results other than")
    j = supp.index('\n\n', i)
    supp = supp[:j] + "\n\n" + r"\paragraph{A sub-exponential version of Main Theorem~\ref{M-n:passiveupper}.} " + moved + supp[j:]
    STATS['move tail'] = 1
    return main, supp


import re as _re


def _to_supplement_refs(block):
    """A block written for the main text, as the supplement must read it: main labels get M-, supplement labels lose
    their S- prefix, appendix labels keep T-."""
    def fix(m):
        cmd, lab = m.group(1), m.group(2)
        if lab.startswith('S-'):
            return cmd + '{' + lab[2:] + '}'
        if lab.startswith(('T-', 'M-')):
            return m.group(0)
        return cmd + '{M-' + lab + '}'
    return _re.sub(r'(\\ref|\\eqref)\{([^}]*)\}', fix, block)


def _cut_float(main, start, label, env):
    a = main.index(start)
    b = main.index('\\end{' + env + '}', main.index('\\label{' + label + '}', a)) + len('\\end{' + env + '}')
    return main[:a] + main[b:].lstrip('\n'), main[a:b]


def move_figures(main, supp):
    """Page budget (R5-019): the overview diagram (Figure 2) and the exponent figure of Theorem 7.4 (Figure 4) move to
    the Online Supplement; the main text points there. R5-052: in the diagram the label of the composition arrow no
    longer sits on the arrow, and the last box no longer overlaps the boxes above it."""
    main, ov = _cut_float(main, "\\begin{figure}[t]\n\\centering\n\\begin{tikzpicture}[", 'fig:overview', 'figure')
    main, ex = _cut_float(main, "\\begin{figure}[!htbp]\n  \\centering\n  \\includegraphics[width=\\linewidth]{fig_exactrate.pdf}",
                          'fig:exactrate', 'figure')
    ov = _sub(ov, r"\node[anchor=west] at (9.3, -1.2) {the atoms of $M$};",
              r"\node[anchor=west] at (9.9, -1.0) {the atoms of $M$};", 'R5-052 label')
    ov = _sub(ov, r"\node[band] at (-1.15, -9.05) {", r"\node[band] at (-1.15, -9.85) {", 'R5-052 band')
    ov = _sub(ov, r"(mag) at (7.1, -9.05)", r"(mag) at (7.1, -9.85)", 'R5-052 box')
    ov = ov.replace("\\begin{figure}[t]", "\\begin{figure}[!htbp]", 1)
    ov = _sub(ov, r"band/.style={align=left, text width=2.0cm,", r"band/.style={align=left, text width=2.3cm,",
              'supplement width')
    main = _sub(main, r"Figure~\ref{fig:overview} summarizes the argument",
                r"Figure~\ref{S-fig:overview} in the Online Supplement summarizes the argument", 'move overview')
    main = _sub(main, r"Figure~\ref{fig:exactrate}", r"Figure~\ref{S-fig:exactrate}", 'move exactrate', 3)
    supp = _sub(supp, "\\begin{document}", "\\usepackage{tikz}\n\\usetikzlibrary{arrows.meta}\n\\begin{document}",
                'move tikz')
    i = supp.index('\\end{table}', supp.index('\\label{tab:mainmap}')) + len('\\end{table}')
    supp = supp[:i] + '\n\n' + _to_supplement_refs(ov) + '\n' + supp[i:]
    j = supp.index('\n\n', supp.index('\\label{sec:exactrate}'))
    supp = supp[:j] + '\n\n' + _to_supplement_refs(ex) + '\n' + supp[j:]
    return main, supp


def apply(main, supp, tech):
    main = main_text(main)
    main = _apply(main, MAIN_MORE, 'main')
    main = _apply(main, MAIN_B3, 'main b3')
    main, supp = move_years(main, supp)
    main, supp = move_tail(main, supp)
    main, supp = move_figures(main, supp)
    supp = _dedupe_proof_heads(supp_text(supp))
    tech = _dedupe_proof_heads(tech_text(tech))
    main = _table1_space(_apply(main, MAIN_MINOR, 'main minor'))
    supp = _forecast_note(_apply(supp, SUPP_MINOR, 'supp minor'))
    supp = _bib_main_style(_apply(supp, SUPP_B3, 'supp b3'), 'supp')
    tech = _bib_main_style(tech, 'tech')
    main = _apply(main, MAIN_B4, 'main b4')
    supp = _apply(supp, SUPP_B4, 'supp b4')
    tech = _deterrence(tech)
    return main, supp, tech


# ---- second batch (minor items), 5 December 2026 ----
MAIN_MINOR = [
    (r"so the argument for Theorem~\ref{n:separation}(i) gives the rate.",
     r"so the argument for Theorem~\ref{n:separation}(iii) gives the rate.", 'R1-008 Appendix A'),
    (r"Dollar units make CARA-normal linear demand exact",
     r"Dollar units make normal linear demand with constant absolute risk aversion (CARA) exact", 'R5-034 sec 3'),
    (r"\emph{Market-wide scaling.} Scaling all feedback", r"\emph{Uniform cut.} Scaling all feedback", 'R5-049 Prop 7.2'),
    (r"while uniform scaling satisfies it in both economies", r"while the uniform cut satisfies it in both economies",
     'R5-049 Figure 1'),
    (r"In Panel~A the two uniform-scaling curves coincide", r"In Panel~A the two uniform-cut curves coincide",
     'R5-049 Figure 1'),
    (r"Within-stock $R^2$: price equation $0.95$;",
     r"Within-stock $R^2$: price equation $0.95$, about what the detrending filter gives a random walk;", 'R4-016 Table 7'),
    (r"\multicolumn{4}{@{}l}{\footnotesize Within-stock $R^2$", r"\multicolumn{4}{@{}p{0.97\linewidth}}{\footnotesize "
     r"Within-stock $R^2$", 'R4-016 Table 7 width'),
]

SUPP_MINOR = [
    (r"Calendar years of daily price data required at $5\%$ per error,",
     r"Calendar years of daily price data required for both error probabilities to be at most $5\%$,", 'R5-045 Table S'),
    (r"divide by $417$.", r"divide by $417$ ($288$ five-minute bars a day over $365$ days, against $252$ trading days).",
     'R5-045 Table S notes'),
    (r"The companion paper \citep{niroula2026c}", r"The companion note \citep{niroula2026c}", 'R5-049 S6'),
]


def _table1_space(t):
    """R5-054: thin space between the rows of Table 1."""
    a = t.index(r'\label{tab:summary}')
    b = t.index(r'\bottomrule', a)
    body = t[a:b]
    rows = body.count('\\\\\n')
    new = body.replace('\\\\\n', '\\\\\\addlinespace[2pt]\n')
    new = new.replace('\\\\\\addlinespace[2pt]\n\\midrule', '\\\\\n\\midrule')
    STATS['R5-054 Table 1 rows'] = rows
    t = t[:a] + new + t[b:]
    # the table may float to the next page rather than to the end of the document
    s = t.rindex('\\begin{table}[t]', 0, a)
    return t[:s] + '\\begin{table}[!tbp]' + t[s + len('\\begin{table}[t]'):]


def _forecast_note(s):
    """R4-014: the two populations' rows of the forecasting table agree to the printed digits."""
    i = s.index('close & 3000 & 0.005157 & 0.000271')
    j = s.index(r'\end{tabular}', i)
    k = s.index('\n', s.index(r'\end{center}', j))
    note = (" The two populations' rows agree to the printed digits; the saved values differ in the seventh decimal "
            "($5.1568 \\times 10^{-3}$ and $5.1574 \\times 10^{-3}$ at $3{,}000$ fit rows), with $48$ replications each.")
    STATS['R4-014 note'] = 1
    return s[:k] + note + s[k:]


# ---- third batch, 5 December 2026: the thirteen minor items left after round 1 ----
MAIN_B3 = [
    # R4-013 with R5-036: standard errors from slope_se_1205.py; the simulation is described in half-widths
    (r"memory offsets $\pm 0.5\,\Delta\eta$, so that $\Delta\eta$ is here the full spacing, $30$ lags, $40$ "
     r"replications). Tap errors are flat in the spacing (fitted slope $-0.04$) and fall like $T^{-0.42}$. Weight errors "
     r"have fitted slopes $-2.5$ in $\log\Delta\eta$ over $\Delta\eta \in [0.36, 0.70]$ and $-0.45$ in $\log T$.",
     r"memory offsets $\pm\Delta\eta$ with $\Delta\eta \in [0.18, 0.35]$, $30$ lags, $40$ replications). Tap errors are "
     r"flat in the spacing (fitted slope $-0.04$, standard error $0.29$) and fall like $T^{-0.42}$ (standard error "
     r"$0.01$). Weight errors have fitted slopes $-2.5$ ($0.4$) in $\log\Delta\eta$ and $-0.45$ ($0.05$) in $\log T$; "
     r"each fit uses three or four points.", 'R4-013 R5-036 sec 6.2'),
    (r"falls with fitted slopes $-0.30$ to $-0.35$ in $\log T$ over $T \in [2{,}000, 32{,}000]$",
     r"falls with fitted slopes $-0.30$ to $-0.35$ in $\log T$ (three record lengths each; standard errors $0.001$ to "
     r"$0.12$) over $T \in [2{,}000, 32{,}000]$", 'R4-013 sec 7.3'),
    # R5-035
    (r"Daily class-tagged institutional order flows from the Taiwan Stock Exchange (300 stocks, 2013--2016)",
     r"Daily class-tagged institutional order flows from the Taiwan Stock Exchange (300 stocks, 2013--2016: the "
     r"development data, apart from the 2019--2023 holdout)", 'R5-035 intro'),
    # R5-039
    (r"individual kernels $\kappa^{(j)}$, $f_t = \sum_j \sum_{m < t} \kappa_m^{(j)} s_{t-1-m} = \sum_{m < t} k_m "
     r"s_{t-1-m}$ with $k = \sum_j \kappa^{(j)}$",
     r"individual kernels $k^{(j)}$, $f_t = \sum_j \sum_{m < t} k_m^{(j)} s_{t-1-m} = \sum_{m < t} k_m s_{t-1-m}$ with "
     r"$k = \sum_j k^{(j)}$", 'R5-039 Appendix A'),
    (r"with $a^* = \bar a/\hat D$, $\kappa^* = \kappa_-(\hat D)/\hat D$",
     r"with $\hat a^* = \bar a/\hat D$, $\hat\kappa^* = \kappa_-(\hat D)/\hat D$", 'R5-039 estimator'),
    (r"\hat S_M(z) = \frac{\hat\phi_0 - a^* + (\hat D - z)\{\hat\Psi(z) - a^*/z\}}{\kappa^*(\hat D - \bar a)}",
     r"\hat S_M(z) = \frac{\hat\phi_0 - \hat a^* + (\hat D - z)\{\hat\Psi(z) - \hat a^*/z\}}{\hat\kappa^*(\hat D - \bar a)}",
     'R5-039 estimator display'),
    (r"An asset value $v$ is drawn", r"An asset value $\bar v$ is drawn", 'R5-039 sec 4'),
    (r"$(v, z)$", r"$(\bar v, z)$", 'R5-039 (v,z)', 3),
    (r"$X_t(v, \mathcal{H}_{t-1})$", r"$X_t(\bar v, \mathcal{H}_{t-1})$", 'R5-039 X_t', 2),
    (r"$\sum_{t \le T}(v - p_t) X_t$", r"$\sum_{t \le T}(\bar v - p_t) X_t$", 'R5-039 profit'),
    # R5-040
    (r"Under the uniform stability condition $a^* + \kappa^* W / (1 - r_c - \Delta\eta) < 1$ of Theorem~\ref{n:cost},",
     r"With the center $r_c$, the half-width $\Delta\eta$ and the total merged weight $W$ of Theorem~\ref{n:cost} below, "
     r"and under its uniform stability condition $a^* + \kappa^* W / (1 - r_c - \Delta\eta) < 1$,", 'R5-040 Thm 5.4(iv)'),
    (r"On any compact class of $\vartheta$-separated rescaled rates with weights bounded away from zero,",
     r"On any compact class of rescaled rates $s_i = (r_i - r_c)/\Delta\eta$ with pairwise gaps at least $\vartheta$ "
     r"($\vartheta$-separated) and weights bounded away from zero,", 'R5-040 Thm 6.1(iii)'),
    (r"and $\mu > 0$ as in part~(iv), let", r"and $\mu > 0$ as in part~(iv) of Theorem~\ref{n:eqcut} below, let",
     'R5-040 estimator'),
    (r"evaluates part~(i) there", r"evaluates Theorem~\ref{n:eqcut}(i) there", 'R5-040 estimator'),
    # R5-050: panel labels of the figure that moves to the supplement
    (r"Panel~(a): at a common persistence", r"Panel~A: at a common persistence", 'R5-050 Figure caption'),
    (r"Panel~(b): with a common persistence", r"Panel~B: with a common persistence", 'R5-050 Figure caption'),
    # R5-055: Table 7, one unit for the contribution column
    (r"Budget contribution $u_c = \kappa w_c / (1 - r_c)$",
     r"\shortstack{Budget contribution $u_c = \kappa w_c / (1 - r_c)$\\ (units of $10^{-4}$)}", 'R5-055 Table 7 header'),
    (r"$0.0014 \; [0.0012, 0.0016]$ \\", r"$14 \; [12, 16]$ \\", 'R5-055 Table 7 Foreign'),
    (r"$4.2 \times 10^{-4} \; [3.3 \times 10^{-4}, 5.3 \times 10^{-4}]$", r"$4.2 \; [3.3, 5.3]$", 'R5-055 Table 7 Trust'),
    (r"$-1.3 \times 10^{-4} \; [-1.8 \times 10^{-4}, -8.2 \times 10^{-5}]$", r"$-1.3 \; [-1.8, -0.82]$",
     'R5-055 Table 7 Dealers'),
    # R5-059: one running head
    (r"\fancyhead[L]{\small\scshape Niroula, Niroula, and Khatiwada}",
     r"\fancyhead[L]{\small\scshape Niroula, Niroula and Khatiwada}", 'R5-059 head'),
    # R5-071: no banner on the title page
    ("  {\\large\\scshape Working Paper\\par}\n  \\vspace{1.2em}\n", "", 'R5-071 banner'),
    # R5-068: affiliations with symbols, so text footnotes are numbered alike in the named and the blind copy
    ("\\thispagestyle{empty}\n\\begin{center}\n",
     "\\thispagestyle{empty}\n\\renewcommand{\\thefootnote}{\\fnsymbol{footnote}}\n\\begin{center}\n", 'R5-068 symbols'),
    ("\\end{abstract}\n", "\\end{abstract}\n\\setcounter{footnote}{0}\\renewcommand{\\thefootnote}{\\arabic{footnote}}\n",
     'R5-068 reset'),
]

SUPP_B3 = [
    (r"lowers the quadratic-cost budget RMSE monotonically from $0.01255$ ($n=512$) and $0.00768$ ($n=2{,}048$) to "
     r"$0.00458$ ($n=8{,}192$) and $0.00232$ ($n=32{,}768$)---a $1.97\times$ reduction across the final $4\times$ sample "
     r"increase matching the theoretical $n^{-1/2}$ rate",
     r"lowers the quadratic-cost budget RMSE monotonically from $0.01255$ ($n=512$) and $0.00768$ ($n=2{,}048$) to "
     r"$0.00458$ ($n=8{,}192$) and $0.00232$ ($n=32{,}768$): a fitted slope of $-0.41$ in $\log n$ over the whole range "
     r"and $-0.49$ on the last step, against the theoretical $-0.5$", 'R4-013 S21'),
    # R5-065: the table of free distributed lags gets a number and a caption
    ("\\begin{center}\\footnotesize\\setlength{\\tabcolsep}{4pt}\n\\begin{tabular}{lccccc}\\toprule\nRun & $H_{\\mathrm F}$",
     "\\begin{table}[!htbp]\\centering\\footnotesize\\setlength{\\tabcolsep}{4pt}\n\\caption{Class contributions "
     "$H_c=\\kappa\\sum_j\\beta_{c,j}$ under free distributed lags, development data (effects in units of $10^{-4}$, "
     "with $95\\%$ intervals).}\\label{tab:distlag}\n\\begin{tabular}{lccccc}\\toprule\nRun & $H_{\\mathrm F}$",
     'R5-065 open'),
    ("0.37, 0.40, 0.35\\\\\n\\bottomrule\\end{tabular}\n\\end{center}",
     "0.37, 0.40, 0.35\\\\\n\\bottomrule\\end{tabular}\n\\end{table}", 'R5-065 close'),
    # R5-069: Table S1 lists every main-text result stated in full here
    (r"Theorems~\ref{M-n:passiveupper}, \ref{M-n:separation} and~\ref{M-n:pilot} & proved in Main Appendix~\ref{M-app:proofs} \\ \midrule",
     r"Theorems~\ref{M-n:passiveupper}, \ref{M-n:separation} and~\ref{M-n:pilot} & proved in Main Appendix~\ref{M-app:proofs} \\"
     "\n" r"Theorem~\ref{M-n:exactrate} & Section~\ref{sec:exactrate} \\"
     "\n" r"Proposition~\ref{M-n:relabelmain} & Proposition~\ref{n:relabel} \\"
     "\n" r"Theorem~\ref{M-n:crowding} & Theorems~\ref{n:paradox} and~\ref{n:recordvalue}, Proposition~\ref{prop:endogenous_supervisor} \\"
     "\n" r"Theorem~\ref{M-n:instruments} & Proposition~\ref{thm:instruments}; proofs in Sections~\ref{app:proofs}, \ref{app:instruments} and~\ref{app:passiveincidence} \\ \midrule",
     'R5-069 Table S1 rows'),
    (r"Theorem~\ref{M-n:instruments} (Proposition~\ref{thm:instruments}) & Sections~\ref{app:proofs}, \ref{app:instruments} and~\ref{app:passiveincidence} \\"
     "\n", "", 'R5-069 Table S1 move'),
]


def _bib_main_style(t, who):
    """R5-057: the reference lists of the supplement and the appendix in the style of the main list
    (Surname, I., Surname, I., Year. Title. Journal ...), ordered by author and then year."""
    import re
    a = t.index('\\begin{thebibliography}')
    a = t.index('\n', a) + 1
    b = t.index('\\end{thebibliography}', a)
    items = [x for x in re.split(r'\n(?=\\bibitem)', t[a:b].strip('\n')) if x.strip()]
    init = re.compile(r"(?:[A-Z][a-z]?\.(?:[\s~]|-)?)+")
    out = []
    for it in items:
        m = re.match(r"(\\bibitem\[[^\]]*\]\{[^}]*\})\s+(.*?)\s+\((\d{4}[a-z]?)\)\.\s+(.*)$", it.strip(), re.S)
        if not m:
            raise SystemExit(f'panel_1205 [{who} bib]: entry not recognised: {it[:80]!r}')
        head, names, year, rest = m.groups()
        toks = [x.strip() for x in re.split(r",\s*(?:and\s+)?|\s+and\s+", names) if x.strip()]
        people = []
        for tok in toks:
            if init.fullmatch(tok) and people:
                people[-1][1] = tok
            else:
                mm = re.match(r"^((?:[A-Z][a-z]?\.(?:[\s~]|-)?)+)\s*(\S.*)$", tok)
                people.append([mm.group(2), mm.group(1)] if mm else [tok, ''])
        def clean(i):
            return re.sub(r"[\s~]+", "", i)
        auth = ', '.join(f"{s}, {clean(i)}" if i else s for s, i in people)
        rest = rest.replace(r"\emph{Econometrica} 53, 1315--1335", r"\emph{Econometrica} 53(6), 1315--1335")
        key = (re.sub(r"[^a-z ]", "", auth.lower()), year)
        out.append((key, f"{head} {auth}, {year}. {rest}"))
    out.sort(key=lambda x: x[0])
    STATS[f'{who} R5-057 entries'] = len(out)
    return t[:a] + '\n'.join(x[1] for x in out) + '\n' + t[b:]


# ---- fourth batch, 5 December 2026: the gaps closed with new proofs (Lean Revision 78) ----
MAIN_B4 = [
    # R1-017: parts (ii) and (iii) carry the hypothesis under which they are proved (and machine-checked)
    (r"\emph{Transmission zeros.} If $\bar{a} > 0$, the memory rates",
     r"\emph{Transmission zeros.} If $\bar{a} > 0$, $D > \max(\bar a, \max_i r_i)$, the memory rates", 'R1-017 Thm 5.4(ii)'),
    (r"\emph{Identification boundary.} The effective merged measure $\tilde{M} = \Upsilon_D M$, where "
     r"$\Upsilon_D(r) = (D - \bar{a})/(D - r)$ is positive whenever $D > \max_i r_i$, is in one-to-one correspondence "
     r"with the primitive merged measure $M$.",
     r"\emph{Identification boundary.} If $D > \max(\bar a, \max_i r_i)$, the effective merged measure "
     r"$\tilde{M} = \Upsilon_D M$, with $\Upsilon_D(r) = (D - \bar{a})/(D - r) > 0$, is in one-to-one correspondence "
     r"with the primitive merged measure $M$ among populations with memory rates below $D$.", 'R1-017 Thm 5.4(iii)'),
    # R3-007: the supervisor that values deterrence (Proposition T19.3, Lean deterrence_pays)
    (r"In~(iii) the supervisor values detection only; if the conduct deterred is itself harmful, crowding acts as "
     r"deterrence, and what fails is supervisory learning, not necessarily welfare.",
     r"In~(iii) the supervisor values detection only; one that also values the distortion it deters, at $v_c$ per "
     r"unit, monitors under commitment for large $N$ whenever $v_c\delta_0$ exceeds the cost of monitoring "
     r"(Proposition~\ref{T-prop:deterrence}).", 'R3-007 Thm 7.7 setting'),
    # R1-021
    (r"for populations that meet its hypotheses (no Lean declaration exhibits one)",
     r"for populations that meet its hypotheses, which Lean shows can all hold", 'R1-021 sec 7.3'),
]

SUPP_B4 = [
    (r"Thm.~\ref{M-n:eqcut} & (i)--(iii) for finite populations; (iv) end to end for finite populations, from the "
     r"stationary Gaussian law of the record &",
     r"Thm.~\ref{M-n:eqcut} & (i)--(iii) for finite populations; (iv) end to end for finite populations, from the "
     r"stationary Gaussian law of the record, and a population meeting every hypothesis of (iv) "
     r"(\texttt{thm73iv\_\allowbreak{}nonvacuous}) &", 'R1-021 Table S6'),
]

DETERRENCE = r"""
\paragraph{A supervisor that values deterrence.} Main Theorem~\ref{M-n:crowding}(iii) concerns a supervisor paid for detection only, which under commitment and high stakes stops monitoring once the record is long. A supervisor that also values the distortion it deters behaves differently.

\begin{proposition}[Committed monitoring when deterrence has value]\label{prop:deterrence}
In the setting of Main Theorem~\ref{M-n:crowding}, let the supervisor commit to a monitoring level of cost $C$ whose test meets the power envelope of part~(ii) under its high stakes, and let its payoff add $v_c(\delta_0 - \delta^*)$, with $v_c > 0$, to the nonnegative value of detection. If $C < v_c\delta_0$, there is $N_0$ such that for every record length $N \ge N_0$ its payoff from monitoring is positive, whatever optimal distance $\delta^*$ the group chooses. Not monitoring gives zero. Under commitment such a supervisor therefore monitors for large $N$.
\end{proposition}

\begin{proof}
Part~(ii) gives $(\delta^*)^{n-2} \le B/N$ with $B$ not depending on $N$. Let $\varepsilon = (v_c\delta_0 - C)/(2v_c) > 0$ and $N_0 = B/\varepsilon^{n-2} + 1$. If $N \ge N_0$ and $\delta^* \ge \varepsilon$, then $\varepsilon^{n-2} \le (\delta^*)^{n-2} \le B/N$, so $N \le B/\varepsilon^{n-2} < N_0$, a contradiction. Hence $\delta^* < \varepsilon$, and the payoff is at least $v_c(\delta_0 - \varepsilon) - C = (v_c\delta_0 - C)/2 > 0$. Without monitoring no rejection is possible, the group keeps its preferred distance $\delta_0$, and the payoff is zero.
\end{proof}

The proposition is machine-checked in Lean~4 (\texttt{deterrence\_\allowbreak{}pays}, Revision~78, from the crowding bound of part~(ii)). The value $v_c$ per unit of deterred distortion is a parameter of the supervisor's criterion, as the welfare weights of Lemma~\ref{S-lem:payoffs} are.
"""


def _deterrence(t):
    i = t.index('\\begin{thebibliography}')
    STATS['R3-007 Proposition T19.3'] = 1
    return t[:i] + DETERRENCE.lstrip('\n') + '\n' + t[i:]


# ------------------------------------------------------------------------------------------- double-blind copy ----

def _anon_refs_top_main(t):
    """R5-002 and R5-072: the blind reference list printed the "Anonymous" entries where the hidden surname sorts.
    Only the companion note is cited in the blind main text; it is printed first and the others go.
    Round 12 (panel14_1206) dropped the two earlier versions from the named list, so two entries arrive here:
    2026a (a different paper, cited only in the withheld paragraph) and 2026b (the companion note)."""
    import re
    entries = re.findall(r"\\item Anonymous, 2026[a-d]\. Working paper; details withheld for review\.\n*", t)
    if len(entries) != 2:
        raise SystemExit(f'panel_1205 [anon refs main]: {len(entries)} Anonymous entries')
    for e in entries:
        t = t.replace(e, '', 1)
    for x in ('2026a', '2026c', '2026d'):
        if 'Anonymous, ' + x in t or 'Anonymous (' + x in t:
            raise SystemExit(f'panel_1205 [anon refs main]: {x} is cited')
    # the companion note is 2026b in the named copies
    # blind panel round 3 (R5-004, R2-016): one anonymous entry, so no letter suffix
    if 'Anonymous, 2026b' not in t:
        raise SystemExit('panel_1205 [anon refs main]: the companion note is not cited')
    t = t.replace('Anonymous, 2026b', 'Anonymous, 2026').replace('Anonymous (2026b)', 'Anonymous (2026)')
    head = t.index('\\item ', t.index('\\section*{References}'))
    t = t[:head] + '\\item Anonymous, 2026. Working paper; details withheld for review.\n\n' + t[head:]
    STATS['anon refs main'] = 1
    return t


def _anon_refs_top_supp(t):
    import re
    items = re.findall(r"\\bibitem\[Anonymous\(2026[a-d]\)\]\{[^}]+\} Anonymous \(2026[a-d]\)\. Working paper; details "
                       r"withheld for review\.\n", t)
    if not items:
        raise SystemExit('panel_1205 [anon refs supp]: no Anonymous entry')
    for e in items:
        t = t.replace(e, '', 1)
    # same as the blind main text: the companion note (2026b in the named copies) carries no letter
    if len(items) != 1 or '(2026b)' not in items[0]:
        raise SystemExit(f'panel_1205 [anon refs supp]: expected the companion note alone, found {len(items)}')
    items = [e.replace('[Anonymous(2026b)]', '[Anonymous(2026)]').replace('} Anonymous (2026b). ', '} Anonymous, 2026. ')
             for e in items]
    t = t.replace('Anonymous(2026b)', 'Anonymous(2026)').replace('Anonymous (2026b)', 'Anonymous (2026)')
    i = t.index('\n', t.index('\\begin{thebibliography}')) + 1
    t = t[:i] + ''.join(sorted(items)) + t[i:]
    STATS['anon refs supp'] = len(items)
    return t


def anon_main(t):
    """Blind main text, after blind_1204.main_text."""
    t = _anon_refs_top_main(t)
    t = _sub(t, r"which is supplied as a separate file and is also bound after the supplement in the working-paper PDF",
             r"which follows the Online Supplement in this file", 'anon R5-001 note')  # wording of round 5 (R7-034)
    t = _sub(t, r"is available from the authors on request.", r"is available to the editor and referees on request.",
             'anon R5-006 data')
    t = _sub(t, r"Replication files are available from the authors on request.",
             r"Replication files are available to the editor and referees on request.", 'anon R5-030 title page')
    t = _sub(t, r"the authors' repository, whose history is available on request,",
             r"a repository whose location is withheld for review,", 'anon R5-031', 1)  # round 14: one sentence left
    return t


def anon_supplement(t):
    """Blind supplement, after blind_1204.supplement (R5-003, R5-004)."""
    import re
    t = _anon_refs_top_supp(t)
    t = _sub(t, r"The registration is a time-stamped commit to the authors' repository, whose history is available on "
                r"request, not a deposit",
             r"The registration is a time-stamped commit to a repository (location withheld for review), not a deposit",
             'anon R5-003')
    # blind panel round 3 (R5-001): the definition of "registered" in the blind copy
    t = _sub(t, r"the authors' time-stamped repository (history available on request)",
             r"a time-stamped repository (location withheld for review)", 'anon round 3 R5-001')
    # the clock times are removed by blind_1204.supplement, the last pass on the blind copy (R5-003)
    t = _sub(t, r"The results also appear in the first author's thesis (in preparation); the proofs below are complete.",
             r"The proofs below are complete.", 'anon R5-004')
    return t


def anon_technical(t):
    """R5-001: the blind file carries the Technical Appendix, made anonymous here from the text without the switch."""
    import re
    import anonymize_1129
    import blind_1204
    t = re.sub(r"pdfauthor=\{[^}]*\}", "pdfauthor={}", t)
    t = _sub(t, r"the authors' time-stamped repository (history available on request)",
             r"a time-stamped repository (location withheld for review)", 'anon round 3 R5-001 tech')
    t, n = re.subn(r"\\author\{.*?\}\}\s*\n", lambda m: "\\author{Anonymous}\n", t, count=1, flags=re.S)
    if n != 1:
        raise SystemExit('panel_1205 [anon tech]: author block not found')
    t = _sub(t, r"\fancyhead[L]{\small Niroula, Niroula and Khatiwada}", r"\fancyhead[L]{\small Anonymous}", 'anon tech head')
    t = _sub(t, r"{\normalsize Niroula, Niroula and Khatiwada, \paperdate}", r"{\normalsize Anonymous submission, \paperdate}",
             'anon tech title')
    t = anonymize_1129.SELF_CITE.sub("Anonymous, ", t).replace("Anonymous, , ", "Anonymous, ")
    t = re.sub(r"Anonymous,\s*\(", "Anonymous (", t)
    t = re.sub(r"\\texttt\{[0-9a-f]{7,40}\}", lambda m: blind_1204.REDACTED, t)
    # T14.1 scans the blind file for strings that look like commit identifiers: seeds get thousands separators (as in
    # the blind supplement) and the one DOI of the appendix list goes
    t = re.sub(r"(?<![\d{])(2026\d{4})(?!\d)", lambda m: m.group(1)[:2] + "{,}" + m.group(1)[2:5] + "{,}" + m.group(1)[5:], t)
    t = re.sub(r" \\href\{https://doi\.org/[^}]*\}\{doi:[^}]*\}\.", "", t)
    for n_ in anonymize_1129.NAMES:
        if n_ in t:
            raise SystemExit(f'panel_1205 [anon tech]: {n_} left')
    return blind_1204._check(blind_1204._switch_anon(blind_1204._keys(t), 'appendix'), 'appendix')
