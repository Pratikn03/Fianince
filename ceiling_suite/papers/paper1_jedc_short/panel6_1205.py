"""Sixth revision pass: the findings of the blind panel's fifth round (5 December 2026).

Seven AI review passes (not independent review) read Paper1_SSRN.pdf, the Technical Appendix and the Lean files of
commit 17d003d5 line by line; the reports are in the git-ignored BLIND_PANEL_REVIEW_ROUND5.md. Applied by
master_1204.apply after panel5_1205.apply and before signoff_1204.apply. Every replacement is counted. Text inside
sections that modules generate (and that plan tests compare with the module) is edited in the module.
"""
import re

STATS = {}


def _r(t, old, new, who, n=1):
    c = t.count(old)
    if c != n:
        raise SystemExit(f'panel6_1205 [{who}]: expected {n} of {old[:100]!r}, found {c}')
    STATS[who] = STATS.get(who, 0) + c
    return t.replace(old, new)


def _apply(t, edits, doc):
    for e in edits:
        old, new, who = e[:3]
        t = _r(t, old, new, f'{doc} {who}', e[3] if len(e) > 3 else 1)
    return t


def tt(name):
    return r'\texttt{' + name.replace('_', r'\_\allowbreak{}') + '}'


# --------------------------------------------------------------------------------- R6: economics and policy --------
MAIN_R6 = [
    # R6-001: what prices certify before an instrument is applied
    (r"a market-wide cut is the only instrument whose compliance with a ceiling can be certified from prices when "
     r"targeting cannot be verified;",
     r"before any instrument is applied and without class records, prices certify compliance with a ceiling only for "
     r"an instrument whose incidence across memories is known, such as this cut or a small charge on desks with "
     r"common, known preferences, and not for a halt;", 'R6-001'),
    # R6-002: the sorting holds when desks' preferences are common and known
    (r"Real instruments sort like uniform cuts or targeted halts according to the shape of their incidence across "
     r"memories;",
     r"When desks' belief and risk parameters are common and known, real instruments sort like uniform cuts or targeted "
     r"halts according to the shape of their incidence across memories; otherwise even a smooth charge's effect is "
     r"not identified before it is applied, from prices or from tags (Proposition~\ref{T-prop:lucas});", 'R6-002'),
    # R6-003: which decision the rate prices
    (r"Our price-only benchmark asks what tags are worth before the halt;",
     r"Our price-only benchmark asks what tags are worth before the halt. The rate of Proposition~\ref{n:target}(ii) "
     r"prices whether halting the most active latent group meets the ceiling; for a class defined by its accounts "
     r"prices carry no information at all (Theorem~\ref{S-n:minimax}), so the rate is a lower bound;", 'R6-003'),
    # R6-004, R6-006, R6-019: the abstract
    (r"shows whether an idealized uniform cut in feedback trading meets a stability ceiling",
     r"shows whether an idealized uniform cut in feedback trading meets a stability ceiling (at fixed impact)",
     'R6-006 abstract'),
    (r"Verified class records (under a common price impact) or a trial restriction remove this penalty,",
     r"Verified class records (under a common price impact) remove this penalty, and a trial restriction reveals its "
     r"effect after the fact,", 'R6-019'),
    (r"the uniform cut lowers feedback of algorithms that trade on an observed mispricing in the equilibrium reached "
     r"continuously from no feedback, which we assume and do not test, but can raise it in another,",
     r"the uniform cut lowers the effective feedback budget of algorithms that trade on an observed mispricing in the "
     r"equilibrium reached continuously from no feedback, which we assume and do not test, but can raise that budget "
     r"in another,", 'R6-004'),
    # R6-005: the stake of a kinked instrument
    (r"A kink at an interior memory brings the spacing barrier.",
     r"A kink at an interior memory brings the spacing barrier, which binds only when accuracy finer than a multiple of "
     r"the spacing is needed: the stake is of order $\Delta\eta$, unlike the fixed stake of a halt.", 'R6-005'),
    # R6-012: a tax can raise the budget
    (r"A tax under which some traders withdraw is the exit case.",
     r"A tax under which some traders withdraw is the exit case; if it drives out contrarians ($w_i < 0$) first it "
     r"raises the budget (Section~\ref{S-app:instruments}).", 'R6-012'),
    # R6-006 and R6-021 in the conclusion
    (r"In the dealer equilibrium, on the principal branch, a cut still lowers the budget",
     r"In the dealer equilibrium, on the principal branch, a cut still lowers the effective budget, a persistence "
     r"statistic rather than a stability margin,", 'R6-006 conclusion'),
    (r"dealers know the kernel,", r"dealers know the kernel (a supervisor that could obtain it from them would need "
     r"tags and pilots less),", 'R6-021'),
    # R6-007
    (r"We give no test of whether a market sits on its principal root, so the default rests on that assumption.",
     r"We do not develop the test of whether a market sits on its principal root that the estimators of Section~"
     r"\ref{sec:eqcutsec} suggest (through the sign of $\partial_D F$), so the default rests on that assumption.",
     'R6-007'),
    # R6-009: what the crowding game is about
    (r"A rejection costs the group $\mathcal{L} > 0$.",
     r"A rejection costs the group $\mathcal{L} > 0$. The game concerns detectability only; crowding toward a longer "
     r"memory raises the group's activity, and so the budget.", 'R6-009'),
    # R6-010
    (r"Intervention choice and the information value of class reports.",
     r"Intervention choice, and error probabilities with and without class reports.", 'R6-010 figure'),
    (r"that of the audit trail, before fixed costs.",
     r"that of the audit trail, before fixed costs. The uniform retention here is a different object from the ceiling "
     r"cut of Proposition~\ref{n:target}(i), and we do not compute the value of tags for the ceiling decision.",
     'R6-010 welfare'),
    # R6-011
    (r"$1.7 \times 10^5$ to $4.1 \times 10^7$ in a parameter bootstrap", r"$1.8 \times 10^5$ to $3.3 \times 10^7$ in a "
     r"parameter bootstrap", 'R6-011'),
    # R6-013: notation across the parts
    (r"$\mathcal{T}$ is local to this subsection", r"$\mathcal{T}$ is local to this subsection ($\Sigma_y$, "
     r"$\Sigma_\Delta$ and $\beta_{\mathrm{d}}$ are $V$, $D_h$ and $\beta$ of Section~\ref{S-app:instruments})",
     'R6-013 7.8'),
    (r"with an expected fine $\pi_F$ it tends to", r"with an expected fine $\pi_F$ ($\pi$ in Section~"
     r"\ref{T-app:enforcement}) it tends to", 'R6-013 Table 1'),
    # R6-014
    (r"the fold is a liquidity spiral in the sense of Brunnermeier and Pedersen (2009).",
     r"the fold, an inventory-risk saddle-node with no funding constraint, is analogous to a liquidity spiral "
     r"(Brunnermeier and Pedersen, 2009).", 'R6-014'),
    # R6-015
    (r"a division that resembles the one the theorems formalize.",
     r"a division that resembles the one the theorems formalize. Both are sub-minute events outside the model's horizon "
     r"(Section~\ref{sec:model}) and illustrate only that prices show size, not identity.", 'R6-015'),
    # R6-016
    (r"recovering it is the disaggregation problem (Celov et al., 2010).",
     r"recovering it is the disaggregation problem (Celov et al., 2010); in heterogeneous-agent models the lag length of "
     r"moving-average traders governs stability (Chiarella et al., 2006).", 'R6-016 lit'),
    (r"strategic classification is close to crowding", r"strategic classification (Hardt et al., 2016) is close to "
     r"crowding", 'R6-016 Hardt'),
    # R6-017
    (r"a class pilot would need an exemptive order like the Tick Size Pilot's.",
     r"a class pilot would need Commission approval of a plan or exemptive relief (the Tick Size Pilot was an approved "
     r"national market system plan).", 'R6-017'),
    # R6-020
    (r"Without tags the uniform cut is minimax.",
     r"Without tags the uniform cut is minimax, at every record length, because labels are exchangeable; the argument "
     r"applies unchanged to an extended-valued convex loss such as a hard ceiling.", 'R6-020'),
]

MAIN_REFS_R6 = [
    r"\item Chiarella, C., He, X.-Z., Hommes, C., 2006. A dynamic analysis of moving average rules. \emph{Journal of "
    r"Economic Dynamics and Control} 30(9--10), 1729--1753.",
    r"\item Hardt, M., Megiddo, N., Papadimitriou, C., Wootters, M., 2016. Strategic classification. In: "
    r"\emph{Proceedings of the 2016 ACM Conference on Innovations in Theoretical Computer Science}, pp.~111--122.",
]

SUPP_R6 = [
    # R6-004 (Figure S1), R6-002
    (r"in dealer equilibrium it lowers feedback on the principal branch",
     r"in dealer equilibrium it lowers the effective budget on the principal branch", 'R6-004 S1'),
    (r"\textbf{Real instruments}: smooth trading charges can be evaluated from prices;",
     r"\textbf{Real instruments}: with desks' preferences common and known, smooth trading charges can be evaluated "
     r"from prices;", 'R6-002 S1'),
    # R6-008
    (r"as in inspection games (Maschler, 1966), a supervisor paid for detection then",
     r"unlike the inspector-leadership game (Maschler, 1966), where commitment sustains deterrence, a supervisor paid "
     r"for detection only then", 'R6-008'),
]

TECH_R6 = [
    # R6-018: the cap's date is given by year only
    (r"in August and September 2015 the China Financial Futures Exchange capped", r"in 2015 the China Financial Futures "
     r"Exchange capped", 'R6-018 row'),
    (r"which reports the cap of ten new positions a day imposed in August and September 2015",
     r"which reports the cap of ten new positions a day imposed in 2015", 'R6-018 source'),
]


# ----------------------------------------------------------------------- R3: the Lean registers ------------------
ONPAPER74_OLD = (r"none used by the Lean proof (Section~\ref{sec:exactrate}); values of $h$ and $\gamma$ tabulated in "
                 r"Section~\ref{sec:exactrate} certified by ball arithmetic")
ONPAPER74_NEW = (r"populations that are not finitely supported; the paper's two-stage estimator in~(iii); in~(ii), total "
                 r"variation to $M_0$, the target at $\theta = 0$ and the weight band of the alternatives; Kakutani's "
                 r"theorem; the duality equality and Lemma~B at non-real points, which the Lean proof does not use "
                 r"(Section~\ref{sec:exactrate}); values of $h$ and $\gamma$ tabulated in Section~\ref{sec:exactrate} "
                 r"certified by ball arithmetic")
LEMMA_A_OLD = r"Lemma~A: a conformal-map certificate, supplied by \texttt{slitAnnulusCert\_\allowbreak{}exists}"
LEMMA_A_NEW = (r"Lemma~A: a conformal-map certificate, supplied by \texttt{slitAnnulusCert\_\allowbreak{}exists}, with "
               r"the elliptic formula for $h$ (equal to the harmonic measure, Table~\ref{T-tab:thm74audit}, row 20) and a "
               r"moment bound with a factor $2$ absorbed in $c$")

MAIN_R3 = [
    (r"Lean~4 proves 32 declarations for it from Lean's three standard axioms (Table~\ref{S-tab:claims}).",
     r"Lean~4 proves the 32 declarations cited for it, and six supporting ones, from Lean's three standard axioms "
     r"(Table~\ref{T-tab:claims_full} and Section~\ref{T-app:thm74audit}).", 'R3-018'),
    (r"Parts~(ii) and~(iii) pin the exponent down.",
     r"Parts~(ii) and~(iii) pin the exponent down (that the alternatives of~(ii) meet the weight band of~(iii) is "
     r"argued on paper).", 'R3-017'),
]

SUPP_R3 = [
    (r"and to the standalone revision files compiled beside it, each with its own axiom receipt;",
     r"and to the standalone revision files compiled beside it, whose axiom outputs are archived with them; the "
     r"elaborated statement and axioms of every cited declaration are recorded in the replication archive;",
     'R3-001 caption'),
    (r"every declaration cited here was elaborated again and depends only on the three standard axioms.",
     r"every declaration cited here was elaborated again and depends only on the three standard axioms (the record "
     r"of each, with its \texttt{\#print axioms} output, is in the replication archive).", 'R3-001 text'),
    (r"Prop.~\ref{T-n:interv}; Thm.~\ref{n:minimax}; Lemma~\ref{lem:payoffs}; Prop.~\ref{M-n:relabelmain} "
     r"(Prop.~\ref{n:relabel}).}",
     r"Prop.~\ref{T-n:interv}; Prop.~\ref{M-n:relabelmain} (Prop.~\ref{n:relabel}). Checked except for steps on "
     r"paper: Thm.~\ref{n:minimax} (in~(ii), strict dominance under a loss strictly convex on an interval, and the "
     r"exchangeable-prior integration) and Lemma~\ref{lem:payoffs} (that $P(r)$ is the stationary forecast-error "
     r"variance of the filter; Lean checks the formula's algebra). No non-vacuity witness is given for Main "
     r"Theorems~\ref{M-n:eqcut}(iii) and~\ref{M-n:pilot}(iv).}", 'R3-002 R3-003 R3-012'),
    (ONPAPER74_OLD, ONPAPER74_NEW, 'R3-009 S9'),
    (LEMMA_A_OLD, LEMMA_A_NEW, 'R3-016 S9'),
]

TECH_R3 = [
    (ONPAPER74_OLD.replace(r'\ref{sec:exactrate}', r'\ref{S-sec:exactrate}'),
     ONPAPER74_NEW.replace(r'\ref{sec:exactrate}', r'\ref{S-sec:exactrate}').replace(r'\ref{T-tab:thm74audit}',
                                                                                     r'\ref{tab:thm74audit}'),
     'R3-009 T5'),
    (r"Lemma~A: a conformal-map certificate (\texttt{slitAnnulusCert\_\allowbreak{}exists})",
     r"Lemma~A: a conformal-map certificate (\texttt{slitAnnulusCert\_\allowbreak{}exists}), with the elliptic formula "
     r"for $h$ (equal to the harmonic measure, Table~\ref{tab:thm74audit}, row 20) and a moment bound with a factor $2$ "
     r"absorbed in $c$", 'R3-016 T5'),
    # R3-015
    (r"\texttt{p1\_\allowbreak{}minimax\_\allowbreak{}strict\_\allowbreak{}loss\_\allowbreak{}dominance}) "
     r"(\nolinkurl{PublicationRevision18.lean}); exchangeable-prior integration",
     r"\texttt{p1\_\allowbreak{}minimax\_\allowbreak{}strict\_\allowbreak{}loss\_\allowbreak{}dominance}, "
     r"\texttt{Paper1\allowbreak{}Fragility\allowbreak{}And\allowbreak{}Design.lean}; the latter is a midpoint lemma for a loss strictly convex on the "
     r"whole line, not composed into strict dominance under the interval hypothesis of~(ii)); "
     r"exchangeable-prior integration", 'R3-015 R3-002'),
    # R3-014: every declaration by name
    (r"(\texttt{case\_*}, \texttt{pooling\_dominated})",
     r"(\texttt{case\_mnonneg\_inner}, \texttt{case\_mnonneg\_outer}, \texttt{case\_mneg\_inner}, "
     r"\texttt{case\_mneg\_outer}, \texttt{pooling\_dominated})", 'R3-014 cases'),
    (r"(\texttt{gap\_antitone\_gain} and four others)",
     r"(\texttt{gap\_antitone\_gain}, \texttt{hiding\_share\_antitone\_gain}, \texttt{hiding\_share\_monotone\_harm}, "
     r"\texttt{tag\_value\_antitone\_gain}, \texttt{tag\_value\_monotone\_harm})", 'R3-014 four'),
    (r"(\texttt{halt\_geometric} and twelve others)",
     r"(\texttt{halt\_geometric}, \texttt{budget\_of\_rules}, \texttt{halt\_effect}, \texttt{relabel\_kernel}, "
     r"\texttt{relabel\_halt}, \texttt{uniform\_cut\_kernel}, \texttt{uniform\_cut\_effect}, "
     r"\texttt{whittle\_integrand\_nonneg}, \texttt{whittle\_integrand\_pos}, \texttt{spectral\_ratio}, "
     r"\texttt{pinsker\_indistinguishable}, \texttt{pinsker\_record\_length}, \texttt{pooled\_length})",
     'R3-014 twelve'),
    # R3-013
    (r"Numbers beginning with S refer to the Online Supplement and numbers prefixed Main to the main text.",
     r"Numbers beginning with S refer to the Online Supplement and numbers prefixed Main to the main text. Section and "
     r"table numbers are separate: Table~\ref{tab:claims_full} is in Section~\ref{app:claims_full}, and "
     r"Table~\ref{tab:thm74audit} in Section~\ref{app:thm74audit}.", 'R3-013'),
]


# -------------------------------------------------------------- R1, R5, R7: proofs, empirics, presentation -----------
MAIN_R157 = [
    # R1-001, R1-017, R7-028
    (r"A root of the system in Theorem~\ref{n:thm_inventory}(i) needs $D \ge D_{\min}$, (for positive weights), and "
     r"equilibria lie in the admissible interval $(\max(D_{\min}, \max_i r_i), 1]$, which can hold two roots; the "
     r"principal root is the largest.",
     r"A root of the system in Theorem~\ref{n:thm_inventory}(i) needs $D \ge D_{\min}$ (for positive weights). Write "
     r"$F(D) = D - 1 + \kappa_-(D)S_M(D)$, the left side of~\eqref{eq:Fcut} below at $\theta = 1$. The principal "
     r"equilibrium is the largest root of $F$ in the admissible interval $(\max(D_{\min}, \max_i r_i), 1]$, which can "
     r"hold two roots. Between two memory rates above $D_{\min}$, $F$ has a further root at every feedback scale, which "
     r"can be Schur stable even when the admissible interval holds none (Section~\ref{S-app:eqinv}).", 'R1-001'),
    (r"The interval $(\max(D_{\min}, \max_i r_i), 1]$ can hold more than one root: with the primitives of the "
     r"realization in Section~\ref{S-sec:eqcut} ($\Delta\eta = 0.1$), both",
     r"With the primitives of the realization in Section~\ref{S-sec:eqcut} ($\Delta\eta = 0.1$), both", 'R7-028'),
    (r"in the dealer equilibrium this case does not arise, and fragility is a fold",
     r"in the dealer equilibrium this case does not arise, and the principal equilibrium is lost in a fold", 'R1-001 fold'),
    # R1-002
    (r"as in a realization of Section~\ref{S-sec:eqcut}; in the realization of that section with $\Delta\eta = 0.1$ "
     r"it is the lower root,",
     r"as in check~(f) of Section~\ref{S-sec:eqcut}; in its main realization ($\Delta\eta = 0.1$) it is the lower root,",
     'R1-002'),
    # R1-003, R7-005
    (r"and given the dealer primitives prices identify $D = 1 + \bar a - \phi_0$, $a^* = \bar a/D$ and "
     r"$\kappa^* = \kappa_-(D)/D$.",
     r"and, on the low-impact root, given the dealer primitives prices identify $D = 1 + \bar a - \phi_0$, where "
     r"$\phi_0$ is the first coefficient of the record's autoregressive form (Section~\ref{S-sec:eqcut}), "
     r"$a^* = \bar a/D$ and $\kappa^* = \kappa_-(D)/D$.", 'R1-003'),
    # R1-005
    (r"\emph{Minimax rate preservation.}", r"\emph{The lower bound is preserved.}", 'R1-005'),
    # R1-007
    (r"Positive feedback increases both equilibrium price impact $\kappa$ and unexpected shock impact $\kappa / D$.",
     r"To first order, and when $S_M(1) \ge c\epsilon$ (as for positive weights), positive feedback increases both "
     r"equilibrium price impact $\kappa$ and unexpected shock impact $\kappa / D$.", 'R1-007'),
    # R1-011
    (r"With the primitives of Theorem~\ref{S-thm:eqreduced}(iv) ($\bar a = 0.4$,",
     r"With the primitives of the realization of Section~\ref{S-sec:eqcut} ($\bar a = 0.4$,", 'R1-011'),
    # R1-016
    (r"the $r_i$ remain the exact transmission zeros of the equilibrium price response.",
     r"the $r_i$ remain transmission zeros of the equilibrium price response (beside the structural zero at $0$), and "
     r"none cancels.", 'R1-016'),
    # R5-001: a numerical example, not a calibration
    (r"but in our calibration they carry thousands of times less information than pricing errors.",
     r"but in our numerical example they carry thousands of times less information than pricing errors.", 'R5-001 abstract'),
    (r"the result from prices alone is therefore one of principle in this calibration.",
     r"the result from prices alone is therefore one of principle in this numerical example, whose penalty scales with "
     r"$\sigma_F/\sigma_e$, a free choice of its primitives.", 'R5-001 7.5'),
    (r"suggests of order $10^8$ to $10^9$ observations", r"suggests of order $10^8$ observations", 'R5-005 intro'),
    # R5-006, R5-007, R7-018: both kinds of interval, the oracle memory bound
    (r"For a $50\%$ cut its median error falls with fitted slopes $-0.46$ $[-0.51, -0.41]$, $-0.37$ $[-0.42, -0.32]$ "
     r"and $-0.39$ $[-0.45, -0.32]$ in $\log T$ ($95\%$ intervals from a bootstrap over records; six record lengths from "
     r"$2{,}000$ to $64{,}000$) at $\Delta\eta = 0.1$, $0.05$ and $0.025$: steeper than the exponent $\gamma(\bar r + "
     r"\mu)/2$ that part~(iv) guarantees ($0.32$, $0.30$, $0.29$) and below $1/2$. Only at $\Delta\eta = 0.1$ does the "
     r"interval contain $\gamma(D_\theta)/2$ ($0.44$ to $0.45$), the truncation exponent at the post-cut root; the "
     r"minimax exponent $h(D_\theta)/2$ ($0.46$ to $0.47$) concerns populations that grow with $T$ and is no benchmark "
     r"for a fixed two-group population.",
     r"For a $50\%$ cut its median error falls with fitted slopes $-0.46$, $-0.37$ and $-0.39$ in $\log T$ at "
     r"$\Delta\eta = 0.1$, $0.05$ and $0.025$ (six record lengths from $2{,}000$ to $64{,}000$; $95\%$ intervals "
     r"$[-0.51, -0.41]$, $[-0.42, -0.32]$, $[-0.45, -0.32]$ from a bootstrap over records and "
     r" $[-0.62, -0.30]$, $[-0.52, -0.23]$, $[-0.43, -0.36]$ from least squares): consistent with "
     r"exponents between $\gamma(\bar r + \mu)/2$, which part~(iv) guarantees ($0.32$, $0.30$, $0.29$), and $1/2$. The "
     r"memory bound $\bar r$ is the true largest memory, an oracle choice, and at $\Delta\eta = 0.1$ the search floor "
     r"lies $0.005$ below the pre-cut root. The minimax exponent $h(D_\theta)/2$ ($0.46$ to $0.47$) concerns "
     r"populations that grow with $T$ and is no benchmark for a fixed two-group population.", 'R5-006 R5-007'),
    # R5-010
    (r"so it cannot reliably exclude any level of feedback;",
     r"so it has less than $80\%$ power against feedback up to $10$ times the estimate, though its observed upper "
     r"bound lies below the expected value for feedback above about $8.4$ times it;", 'R5-010'),
    # R5-014, R5-015
    (r"With same-day timing ($d = 0$) feedback contributes",
     r"The registered premise has same-day flows ($d = 0$), the calibration $d = 1$, and the forecast design fits "
     r"either. With same-day timing, which also picks up the day's own price impact, feedback contributes",
     'R5-014 R5-015'),
    # R5-017, R7-021
    (r"tagged rows rather than to all stock-days)",
     r"tagged rows, those with a complete filtered history for all three classes, rather than to all stock-days)",
     'R5-017'),
    # R5-018
    (r"stock fixed effects with 95\% date-block bootstrap intervals, mean block 20).",
     r"stock fixed effects with 95\% date-block bootstrap intervals, mean block 20, conditional on the filter "
     r"coefficients, the filtered series and the stock means).", 'R5-018'),
    # R5-019
    (r"The sign of a foreign halt's effect does not survive:",
     r"The sign of a foreign halt's effect does not survive, and under first differencing even the uniform cut's range "
     r"straddles zero ($[-0.016, 0.0019]$):", 'R5-019'),
    # R5-020, R7-019, R7-036
    (r"it exceeds the variance after the uniform cut by $1.5\%$ and $11.5\%$, from unrounded variances)",
     r"it exceeds the variance after the uniform cut that meets the ceiling ($\theta = 0.349$) by $1.5\%$ and $11.5\%$, "
     r"from unrounded variances; a uniform cut that removes the same $53\%$ of activity as the missing halt leaves a "
     r"variance only $0.2\%$ and $1.2\%$ lower and misses the ceiling too, so most of the gap reflects how much is cut, "
     r"not which class)", 'R5-020'),
    # R7-012
    (r"($\varpi = \sqrt2\,\phi(z_\alpha)$ and $\bar J = z_\alpha^2/2$ for a one-sided Gaussian test)",
     r"($\varpi = \sqrt2\,\varphi(z_\alpha)$ and $\bar J = z_\alpha^2/2$ for a one-sided Gaussian test, with "
     r"$\varphi$ the standard normal density and $z_\alpha$ its upper $\alpha$-quantile)", 'R7-012'),
    # R7-016
    (r"divergence exponent ($n = 4$), divergence $J = cN\delta^n$ \\",
     r"divergence exponent ($n = 4$), divergence $J = cN\delta^n$ ($c > 0$ a constant, $N$ the record length) \\",
     'R7-016'),
    (r"\caption{Summary of core notation across sections; symbols defined locally",
     r"\caption{Frequently used notation; other symbols are defined where they appear. Calligraphic $\mathcal{H}$, "
     r"$\mathcal{P}$, $\mathcal{S}$ in Section~\ref{sec:sufficiency} are the history, pricing map and signal map, "
     r"distinct from $H_t$, $P_t$ and $S$; $F_t$ is the fundamental and $F(D; \theta)$ the root function "
     r"of~\eqref{eq:Fcut}; $\nu$ is a slope bound in Sections~\ref{sec:eqcutsec} and a charge in "
     r"Section~\ref{sec:realinstruments}. Symbols defined locally", 'R7-006 R7-007 R7-010'),
    # R7-017
    (r"The cut's effect depends on the population's Stieltjes transform at the post-cut root $D$,",
     r"The cut's effect depends on the population's Stieltjes transform $S_M$ (Section~\ref{sec:equilibrium}) at the "
     r"post-cut root $D_\theta$,", 'R7-017'),
    # R7-022
    (r"and two fail ($4$ of $8$; $3$ of $12$),",
     r"and two fail ($4$ of $8$; $3$ of $12$), as do the tests that flows pin persistence ($3$ of $8$) and of a second "
     r"memory root ($2$ of $8$),", 'R7-022'),
    # R7-023
    (r"with later amendments: one, made after the outcome was known, moved the test out of the abstract; one (A4)",
     r"with four protocol amendments (A1--A4) and one readout amendment (R1): R1, made after the outcome was known, "
     r"moved the test out of the abstract; A4", 'R7-023'),
    (r"computed; and one (A3) altered the pre-specified check;", r"computed; and A3 altered the pre-specified check;",
     'R7-023b'),
    # R7-029
    (r"is standard (Avenhaus et al., 2002) (Theorem~\ref{n:crowding});", r"is standard (Avenhaus et al., 2002; "
     r"Theorem~\ref{n:crowding});", 'R7-029a'),
    (r"at the rate of part~(ii).", r"at the rate of Theorem~\ref{n:crowding}(ii).", 'R7-029b'),
    (r"not artifacts of mechanical impact (the halt-decision barrier is proved at fixed impact) (Theorems~"
     r"\ref{n:thm_inventory} and~\ref{n:thm_eqreduced};",
     r"not artifacts of mechanical impact (Theorems~\ref{n:thm_inventory} and~\ref{n:thm_eqreduced}, the "
     r"halt-decision barrier at fixed impact;", 'R7-029c'),
    # R7-030
    (r"deciding whether halting one of $K$ classes does can take", r"deciding whether halting one of $K$ classes meets "
     r"it can take", 'R7-030'),
    # R7-043
    (r"Brock and Hommes (1998) model fitness-driven switching between predictors. We instead",
     r"We instead", 'R7-043a'),
    (r"and single-trajectory system identification (Simchowitz et al., 2018; Oymak and Ozay, 2019; Sarkar et al., "
     r"2021) do the same.",
     r"and single-trajectory system identification (Simchowitz et al., 2018; Oymak and Ozay, 2019; Sarkar et al., "
     r"2021) also estimate dynamics from one path.", 'R7-043b'),
    # R7-044
    (r"with the numbers filled in afterwards:", r"with the numbers filled in afterward:", 'R7-044'),
    # R7-031: one working-paper format
    (r"Working paper, Minnesota State University, Mankato, 2026", r"Working paper, Minnesota State University, Mankato",
     'R7-031'),
    # R7-034
    (r"which is supplied with it as a separate supplementary file.",
     r"which is supplied as a separate file and is also bound after the supplement in the working-paper PDF.",
     'R7-034 main'),
]

SUPP_R157 = [
    # R1-004
    (r"Choosing $\bar{a} = a^* D$, $\kappa = \kappa^* D$, any $\sigma_F^2, \sigma_\xi^2 > 0$,",
     r"Choosing $\bar{a} = a^* D$, $\kappa = \kappa^* D$, any $\sigma_F^2, \sigma_\xi^2 > 0$ with $\sigma_F > "
     r"\kappa^*\sigma_\xi$ (then $\kappa_+\kappa_- = (\sigma_F^2/\sigma_\xi^2)D^2$ and $\kappa^*D < D\sigma_F/\sigma_\xi$ "
     r"give $\kappa^*D = \kappa_-(D)$),", 'R1-004'),
    # R1-006
    (r"the state is reachable from the single shock, so its stationary law is nondegenerate and coefficients can be "
     r"matched.",
     r"the state is reachable from the single shock (a left eigenvector of the state matrix orthogonal to the input "
     r"vector $\kappa^*(1, \tilde w_1, \dots, \tilde w_K)$ would make some $r_i$ a common pole and zero of the price "
     r"response, which Theorem~\ref{thm:merged} excludes for distinct rates and nonzero weights), so its stationary law "
     r"is nondegenerate and coefficients can be matched.", 'R1-006'),
    # R1-001, R1-002: the two examples in the supplement
    (r"\item Every equilibrium on the threshold curve is stable.",
     r"\item Between two memory rates above $D_{\min}$ the equation has a root at every feedback scale. For $\bar a = "
     r"0.4$, $A = 0.1$, $\sigma_F^2 = 1$, $\sigma_\xi^2 = 0.25$ and groups at $0.55$ and $0.9$ with weight $0.02$ "
     r"each, $D = 0.567$ is an equilibrium with spectral radius $0.95$, while $(\max(D_{\min}, \max_i r_i), 1]$ "
     r"holds no root: the principal branch has folded."
     "\n" r"\item Every equilibrium on the threshold curve is stable.", 'R1-001 S8'),
    (r"$-0.35$, $-0.30$, $-0.34$ and is superseded.",
     r"$-0.35$, $-0.30$, $-0.34$ and is superseded. (f) A realization of Theorem~\ref{thm:eqreduced}(iv) whose shared "
     r"root is principal: $a^* = 0.05$, $\kappa^* = 0.1$, $\tilde W = 0.2$, $r_c = 0.6$, $\Delta\eta = 0.1$, "
     r"$\sigma_F^2 = 1$ and $\sigma_\xi^2 = 0.25$ give $D = 0.979$ in the Gauss and Gauss--Radau economies, with "
     r"$\partial_D F = 0.94$ in both; their other roots are $0.670$ and $0.650$.", 'R1-002 S16'),
    # R1-008
    (r"and for $\eta \le s_0/2$ the two budget functions differ on $J$ by at most $4\eta/s_0$.",
     r"and for $\varepsilon_S \le s_0/2$ the two budget functions differ on $J$ by at most $4\varepsilon_S/s_0$.",
     'R1-008a'),
    (r"\Bigr)\frac{2e}{\nu} + \frac{4\eta}{s_0},", r"\Bigr)\frac{2e}{\nu} + \frac{4\varepsilon_S}{s_0},", 'R1-008b'),
    (r"it gives $\eta = \sup_J |S_{M_A} - S_{M_B}| \le C(\Delta\eta)^{2K-1}$, $e = \sup_J |F_A - F_B| \le "
     r"\eta/(2A\sigma_\xi^2)$",
     r"it gives $\varepsilon_S = \sup_J |S_{M_A} - S_{M_B}| \le C(\Delta\eta)^{2K-1}$, $e = \sup_J |F_A - F_B| \le "
     r"\varepsilon_S/(2A\sigma_\xi^2)$", 'R1-008c'),
    # R1-009
    (r"Suppose that $\partial_D F_A \ge \nu > 0$ and $\partial_D F_B \ge \nu$ on $J = [D_A - \delta_1, 1]$",
     r"Suppose that $\partial_D F_A \ge \nu > 0$ on $J = [D_A - \delta_1, 1]$", 'R1-009'),
    # R1-010: the comparison whose bound is not defined is removed
    (r"\item The exact threshold $A^*$ lies below the bound $\Lambda_0 > 0$ of Theorem~\ref{thm:fragility} (the largest "
     r"$A$ with $D_{\min} < 1$) in all 15 cases, at 28\% to 86\% of it. For example, for two groups with "
     r"$S_M(1)=1.73$, $A^*=0.0084$ against a bound of $0.0293$.",
     r"\item The exact threshold $A^*$ is below $(1 - \bar a)/(2\sigma_F\sigma_\xi) = 0.4$, the largest $A$ with "
     r"$\Lambda_0 > 0$, in all 15 cases; for two groups at $0.5$ and $0.85$ with weight $0.2$ each ($S_M(1)=1.73$), "
     r"$A^*=0.0084$.", 'R1-010'),
    # R1-015, R7-027
    (r"update on a public price statistic $s_t=S_t(p_0,\ldots,p_t)$",
     r"update on a public statistic $s_t=S_t(p_0,\ldots,p_t;F_0,\ldots,F_t)$ of prices and exogenous public variables",
     'R1-015'),
    # R1-018
    (r"with $\eta=\gamma+\alpha H\in(0,1)$ and $q=\alpha H/\eta$.",
     r"with $\eta=\gamma+\alpha H$, in $(0,1)$ when $\gamma+\alpha H<1$, and $q=\alpha H/\eta$.", 'R1-018'),
    # R5-009
    (r"the widths of the intervals of Main Table~\ref{M-tab:taiwan} change by at most $27\%$",
     r"the widths of the re-extracted baseline intervals change by at most $27\%$", 'R5-009'),
    # R5-011
    (r"The Holm family is the two S1 classes.",
     r"The Holm family is the two S1 classes, a deviation from the registered specification, which named the three "
     r"secondary outcomes; a family of three can only raise the adjusted $p$-values, so no verdict changes.", 'R5-011'),
    # R5-012, R5-013: disclosed, not re-derived (the holdout files are not reopened)
    (r"Diagnostics use $B = 1{,}999$ resamples.}",
     r"Diagnostics use $B = 1{,}999$ resamples; the block-length and aggregated-period rows are separate sensitivity "
     r"runs whose resample counts and stock universes ($285$ stocks) differ. The $p = 1.000$ printed for 2023 is the "
     r"executor's output; under the definition above it should lie inside $(0, 1)$, and we have not traced the "
     r"difference.}", 'R5-012 R5-013'),
    # R5-016
    (r"Dealers' own account & $0.0018$", r"Dealers' own account$^{a}$ & $0.0018$", 'R5-016 mark'),
    (r"\bottomrule\end{tabular}" "\n" r"\end{center}" "\n\n" r"The estimation code is checked on simulated markets",
     r"\bottomrule\end{tabular}" "\n" r"\end{center}" "\n" r"{\footnotesize $^{a}$The dealers' own-account series "
     r"starts later: $150{,}580$ stock-days (median $502$ per stock) against $270{,}060$, with $\hat\kappa = 0.0050$ "
     r"against $0.0038$; this row sets the lower end of the main text's range across runs.}" "\n\n"
     r"The estimation code is checked on simulated markets", 'R5-016 note'),
    # R5-023
    (r"that are used nowhere else in this project;",
     r"that are used in no other registered test (three of them lie in the post hoc 90-day archive of Section~"
     r"\ref{T-app:noiseposthoc}, and runs 3 and 4 there reuse them);", 'R5-023'),
    # R5-026(a)
    (r"($46\%$ without a root), $0.124$ $[0.082, 0.300]$ at $500{,}000$ ($34\%$ without a root), $0.075$ $[0.050, "
     r"0.132]$ at $2$ million ($36\%$ without a root), $0.066$ $[0.049, 0.188]$ at $8$ million ($38\%$ without a "
     r"root), $0.039$ $[0.028, 0.071]$ at $32$ million ($34\%$ without a root, 100 records)",
     r"($45.5\%$ without a root), $0.124$ $[0.082, 0.300]$ at $500{,}000$ ($34.5\%$ without a root), $0.075$ $[0.050, "
     r"0.132]$ at $2$ million ($35.5\%$ without a root), $0.066$ $[0.049, 0.188]$ at $8$ million ($37.5\%$ without a "
     r"root), $0.039$ $[0.028, 0.071]$ at $32$ million ($34.0\%$ without a root, 100 records)", 'R5-026a'),
    # R5-026(c)
    (r"and holding stock means fixed across bootstrap draws introduces a small Nickell shift on $1-\hat a$, of order "
     r"$1/T$ with a median of $900$ days per stock,",
     r"and within-stock demeaning of a dynamic panel introduces a small Nickell shift on $1-\hat a$, of order $1/T$ "
     r"with a median of $900$ days per stock (the bootstrap, separately, holds the stock means fixed),", 'R5-026c'),
    # R7-024
    (r"$\bar a = 0.4$, $A = 0.188$, $\sigma_F^2 = 1$", r"$\bar a = 0.4$, $A = 0.18824$, $\sigma_F^2 = 1$", 'R7-024'),
    # R7-033
    (r"(Twu and Wang, 2018, in the main text)", r"(Twu and Wang, 2018)", 'R7-033a'),
    (r"(the works cited are in the main text's reference list)", r"(works not in this supplement's reference list are "
     r"in the main text's list)", 'R7-033b'),
    # R7-034
    (r"which follows this supplement in the working-paper file and is part of the replication archive;",
     r"which is supplied as a separate file, is also bound after this supplement in the working-paper PDF, and is part "
     r"of the replication archive;", 'R7-034 supp'),
    # R7-032
    (r"Tsybakov, A.B., 2009. \emph{Introduction to Nonparametric Estimation}. Springer.",
     r"Tsybakov, A.B., 2009. \emph{Introduction to Nonparametric Estimation}. Springer, New York.", 'R7-032a'),
    (r"A survey of optimal recovery. In: \emph{Optimal Estimation in Approximation Theory}, pp.\ 1--54. Plenum, New York.",
     r"A survey of optimal recovery. In: Micchelli, C.A., Rivlin, T.J. (Eds.), \emph{Optimal Estimation in "
     r"Approximation Theory}. Plenum, New York, pp.\ 1--54.", 'R7-032b'),
]

TECH_R157 = [
    # R7-023, R5-026(b)
    (r"7 November 2026 (four amendments, Section~\ref{S-sec:p1t})",
     r"7 November 2026 (four protocol amendments and one readout amendment, Section~\ref{S-sec:p1t})", 'R7-023 T3'),
]


# ------------------------------------------------------------------------- R4: the Technical Appendix -------------
TECH_R4 = [
    # page layout of Table T3 (R4-017, R7-038): the table and its note stay on the pages of its section
    (r"\begin{table}[!htbp]\centering\footnotesize" "\n" r"\caption{Every pre-specified test",
     r"\begin{table}[!htbp]\centering\scriptsize" "\n" r"\caption{\scriptsize Every pre-specified test", 'T3 size'),
    # R4-001: the rule Lean computes
    (r"uniform random tie-breaking at the margin (a variant of the batch auction of \citet{budish2015}, chosen here to "
     r"avoid pro-rata order-padding incentives)",
     r"pro-rata rationing at the margin, the rule Lean computes (\texttt{batchSideFill} gives each order its pro-rata "
     r"fill; the batch auction is that of \citet{budish2015})", 'R4-001'),
    # R4-002
    (r"residual sniping share is $\min(1, \Delta_{\mathrm{lat}}/\tau_{\mathrm{jitter}})$.",
     r"the residual sniping share on entering it is $\min(1, \Delta_{\mathrm{lat}}/\tau_{\mathrm{jitter}})$ and rises as "
     r"the window runs (Lean checks only that these shares lie in $[0, 1]$).", 'R4-002'),
    # R4-006, R4-007
    (r"the declarations are those listed below for its section;",
     r"the declarations listed below for its section are the main ones, and Tables~\ref{tab:claims_full} "
     r"and~\ref{tab:newlean} and the sections themselves name the rest;", 'R4-006'),
    (r"are produced by the scripts below,", r"are produced by the scripts below and by the scripts each later section "
     r"names,", 'R4-007'),
    # R4-008
    (r"The probabilistic steps are proved on paper; Table~\ref{tab:newlean} lists the machine-checked steps.",
     r"Tables~\ref{tab:newlean} and~\ref{tab:claims_full} list what is machine-checked, the probabilistic steps of "
     r"Theorem~\ref{n:dual} included.", 'R4-008'),
    # R4-009
    (r"weights from Lagrange polynomials (\texttt{weight\_\allowbreak{}from\_\allowbreak{}lagrange})",
     r"a finite-sum identity used for the weights (\texttt{weight\_\allowbreak{}from\_\allowbreak{}lagrange})",
     'R4-009'),
    # R4-010
    (r"Lean also checks both estimator statements for this pair,",
     r"Lean also checks both estimator statements for the binomial odd and even pair (not for the Gauss and "
     r"Gauss--Radau rules),", 'R4-010'),
    # R4-011
    (r"Under bounded shocks $\|v\|_\infty \le \bar{v}$, if the baseline trajectory",
     r"If, for almost every shock path with $\|v\|_\infty \le \bar{v}$, the baseline trajectory", 'R4-011'),
    # R4-013, R4-016
    (r"registered verdict supportive ($p = 0.000$),", r"registered verdict supportive ($p < 10^{-4}$: no centered "
     r"resample reached the statistic), which the status assigned afterward does not replace;", 'R4-013 R4-016'),
    # R4-015, R4-018
    (r"None is a direct test of a theorem in this paper;",
     r"None tests a theorem on market data (noise injection checks the theorems' rate with real noise; the Korea row is "
     r"a design study);", 'R4-015 R4-018'),
    # R4-022
    (r"\caption{Claims register: for every main-text result except Main Theorem~\ref{M-n:instruments} (whose "
     r"declarations are in Table~\ref{tab:newlean})",
     r"\caption{Claims register: for every main-text result except Main Theorem~\ref{M-n:instruments} (whose "
     r"declarations are in Table~\ref{tab:newlean}) and Main Proposition~\ref{M-n:relabelmain} and Theorem~"
     r"\ref{M-n:crowding} (covered by the rows of the supplement results they restate)", 'R4-022'),
    # R4-023
    (r"(\texttt{thm\_\allowbreak{}S15\_\allowbreak{}1}, \texttt{thm\_\allowbreak{}S15\_\allowbreak{}1\_\allowbreak{}"
     r"ennreal}, \texttt{klDiv\_\allowbreak{}newsLaw})",
     r"(\texttt{thm\_\allowbreak{}S15\_\allowbreak{}1}, \texttt{thm\_\allowbreak{}S15\_\allowbreak{}1\_\allowbreak{}"
     r"ennreal}, \texttt{klDiv\_\allowbreak{}newsLaw}; S15 in these names is an earlier draft's numbering)",
     'R4-023'),
    # R4-026
    (r"The Gaussian integral calculation in Section~\ref{app:incoming} proves the bound directly.",
     r"The Gaussian integral calculation in the proofs below proves the bound directly.", 'R4-026'),
    # R4-029
    (r"offshore total-return swaps $c_{\mathrm{TRS}}$ and net-zero multi-desk pods",
     r"offshore total-return swaps and net-zero multi-desk pods", 'R4-029'),
]

SUPP_R4 = [
    (r"See Supplement~\ref{T-app:mc}.", r"See Section~\ref{T-app:mc} of the Technical Appendix.", 'R4 R7-025'),
    (r"The proof is in Supplement~\ref{T-app:decisionfull}.", r"The proof is in Section~\ref{T-app:decisionfull} of the "
     r"Technical Appendix.", 'R4-028'),
]

MAIN_R4 = [
    # R7-020
    (r"imply foreign contributions from $0$ to $0.0018$,", r"imply foreign contributions from $0$ to $0.0018$ (on the "
     r"panel of Table~\ref{tab:taiwan}; Table~\ref{S-tab:p1m_sensitivity} reports the re-extracted panel),",
     'R7-020'),
]


# ------------------------------------------------------------------------- R2: Sections 6 and 7 ---------------------
MAIN_R2 = [
    (r"Smooth quadratic charges can likewise be evaluated from pricing errors alone when desks share known preferences, "
     r"in partial equilibrium, through a reduced-form map from a desk's scale to its flow weight and with dealers spared; "
     r"for taxes that drive desks out", r"For taxes that drive desks out", 'page conclusion charge (stated above)'),
    (r"\includegraphics[width=.87\linewidth]{fig_intervention_revision.pdf}",
     r"\includegraphics[width=.8\linewidth]{fig_intervention_revision.pdf}", 'page Figure 1'),
    (r"in different markets: a behavioral finance approach.", r"in different markets: A behavioral finance approach.",
     'R7-032 capital'),
    (r"$-1.3 \; [-1.8, -0.82]$", r"$-1.3 \; [-1.8, -0.8]$", 'R7-045'),
    # R2-001
    (r"then $|S^*_\theta(M_A) - S^*_\theta(M_B)| \le C (\Delta\eta)^{2K-1}$,",
     r"then, for $\Delta\eta$ small enough that $M_B$ keeps a post-cut root in $[D_\theta - \delta_1, 1]$, "
     r"$|S^*_\theta(M_A) - S^*_\theta(M_B)| \le C (\Delta\eta)^{2K-1}$,", 'R2-001'),
    # R2-002: the earlier explanation was wrong
    (r"shallower than $T^{-1/2}$ because the truncation bias $8\sqrt L\rho_L/\mathfrak{m}^2$ of Theorem~"
     r"\ref{n:passiveupper} is not negligible at the largest $T$ with memories up to $0.8$ and $30$ lags.",
     r"shallower than $T^{-1/2}$; we have not identified why (the truncation bias of the design is far smaller than "
     r"the bound $8\sqrt L\rho_L/\mathfrak{m}^2$ of Theorem~\ref{n:passiveupper}).", 'R2-002'),
    # R2-004
    (r"Under high stakes, if it moves at the same time as the group",
     r"In the Gaussian setting of Proposition~\ref{S-prop:endogenous_supervisor}, with its high-stakes condition, if it "
     r"moves at the same time as the group", 'R2-004'),
    # R2-009
    (r"Fix known $(a, \kappa)$, a memory bound $\bar r < 1$ and total merged weight at most $\bar W$.",
     r"Fix known $(a, \kappa)$, a memory bound $\bar r < 1$ and total merged weight at most $\bar W$, with budgets "
     r"at most $1 - \mathfrak{m}$ and Gaussian news in both regimes.", 'R2-009'),
    # R2-011
    (r"these bounds also keep the innovation variance of the price record,", r"these bounds also keep the innovation "
     r"variance of the pricing-error record,", 'R2-011'),
    # R2-014
    (r"At a fixed stability margin active probing does not help,", r"At a fixed stability margin active probing with "
     r"unit impulses does not help (it helps only through probe energy),", 'R2-014'),
    # R2-015
    (r"For halting the largest group, it covers the hard pair, at the midpoint ceiling,",
     r"For halting the largest group, it covers the hard pair of Proposition~\ref{n:target}(ii), at the midpoint "
     r"ceiling,", 'R2-015'),
]

SUPP_R2 = [
    # R2-001
    (r"for larger $\Delta\eta$ the claim holds with a larger $C$, since both budgets lie in $[0, 1]$.",
     r"the statement assumes $\Delta\eta$ small enough that $2e/\nu \le \delta_1$, so that $M_B$ keeps a post-cut root "
     r"in $J$.", 'R2-001 proof'),
    # R2-008
    (r"so Main Theorem~\ref{M-n:cost}(iii) applies to it with $K_R$ in place of $K$.",
     r"so identification carries over from Main Theorem~\ref{M-n:cost}(iii) with $K_R$ in place of $K$; because the "
     r"effective moments are estimated at rate $(\log T)^{3/2}T^{-\gamma/2}$, recovery needs $T$ of order "
     r"$(\Delta\eta)^{-(4K_R-2)/\gamma}$ up to logarithms.", 'R2-008'),
    # R2-012
    (r"The self-contained proof in Appendix~\ref{app:proofs} applies", r"The self-contained proof below applies",
     'R2-012'),
    # R2-003
    (r"The first two noiseless class-flow coordinates are",
     r"Two flow dates suffice for the upper bounds (the proof later in this section that uses every tap gives the "
     r"same order). The first two noiseless class-flow coordinates are", 'R2-003'),
]


TECH_LAST = [
    ("\n\\begin{document}", "\n\\renewcommand{\\topfraction}{0.85}\\renewcommand{\\textfraction}{0.1}\n\\begin{document}",
     'float fractions (Table T3 shares its page with the note)'),
    (r"(four protocol amendments and one readout amendment, Section~\ref{S-sec:p1t}) & Inconclusive / Underpowered & "
     r"registered verdict supportive ($p < 10^{-4}$: no centered resample reached the statistic), which the status "
     r"assigned afterward does not replace; labeled underpowered because its power against feedback of the calibrated "
     r"size is about $10\%$ (Main Section~\ref{M-sec:taiwan}); pre-specified reverse-causality check not supportive; "
     r"read together, no evidence of feedback beyond reverse causality (Table~\ref{S-tab:p1t_all})",
     r"(A1--A4 and readout amendment R1, Section~\ref{S-sec:p1t}) & Inconclusive / Underpowered & registered verdict "
     r"supportive ($p < 10^{-4}$), not replaced by the later status; power about $10\%$ at the calibrated feedback "
     r"(Main Section~\ref{M-sec:taiwan}); reverse-causality check not supportive (Table~\ref{S-tab:p1t_all})",
     'T3 Taiwan row'),
]


def _add_main_refs(t, refs):
    a = t.index(r'\section*{References}')
    i = t.index('\n', t.index(r'\begin{list}', a)) + 1
    j = t.index(r'\end{list}', i)
    items = [e.strip() for e in re.split(r'\n\s*\n', t[i:j].strip()) if e.strip()]
    for e in refs:
        if e in items:
            raise SystemExit('panel6_1205 [refs]: already listed: ' + e[:60])
        items.append(e)

    def key(e):
        k = re.sub(r'\\[a-zA-Z]+|[{}\\`\'"~]', '', e[len(r'\item'):]).strip().lower()
        m = re.match(r'niroula, p\.,.*?(\d{4}[a-z])\.', k)
        return 'niroula ' + m.group(1) if m else k  # R7-031: the companion papers in suffix order
    STATS['main refs added'] = len(refs)
    return t[:i] + '\n' + '\n\n'.join(sorted(items, key=key)) + '\n' + t[j:]



def _move_notation(main, supp):
    """Page budget (main text at most 40 pages): the notation table moves to the Online Supplement, after the table of
    known results."""
    import panel_1205
    i = main.index(r'\label{tab:notation}')
    s = main.rfind(r'\begin{table}', 0, i)
    e = main.index(r'\end{table}', i) + len(r'\end{table}')
    tab = main[s:e]
    main = main[:s].rstrip() + '\n\n' + main[e:].lstrip()
    n = main.count(r'Table~\ref{tab:notation}')
    main = main.replace(r'Table~\ref{tab:notation}', r'Table~\ref{S-tab:notation} (Online Supplement)')
    STATS['main move notation refs'] = n
    j = supp.index(r'\end{table}', supp.index(r'\label{tab:known}')) + len(r'\end{table}')
    supp = supp[:j] + '\n\n' + panel_1205._to_supplement_refs(tab) + '\n' + supp[j:]
    return main, supp


def _refs_small(t):
    """Page budget: the two-column reference list one size smaller."""
    t = _r(t, r'{\footnotesize\linespread{0.95}\selectfont', r'{\scriptsize\linespread{1.0}\selectfont',
           'main refs scriptsize')
    t = _r(t, '\\begin{multicols}{2}\n', '\\setlength{\\columnsep}{8pt}\\begin{multicols}{2}\n', 'main refs columns')
    return _r(t, r'\setlength{\leftmargin}{1.3em}\setlength{\itemindent}{-1.8em}',
              r'\setlength{\leftmargin}{0.9em}\setlength{\itemindent}{-0.9em}', 'main refs indent')


def main_text(t):
    t = _refs_small(t)
    t = _apply(_apply(_apply(_apply(t, MAIN_R6, 'main'), MAIN_R3, 'main'), MAIN_R157, 'main'), MAIN_R4, 'main')
    t = _apply(t, MAIN_R2, 'main')
    return _add_main_refs(t, MAIN_REFS_R6)


def supplement(t):
    t = _apply(_apply(_apply(_apply(t, SUPP_R6, 'supp'), SUPP_R3, 'supp'), SUPP_R157, 'supp'), SUPP_R4, 'supp')
    return _apply(t, SUPP_R2, 'supp')


def technical(t):
    t = _apply(_apply(_apply(_apply(t, TECH_R6, 'tech'), TECH_R3, 'tech'), TECH_R157, 'tech'), TECH_R4, 'tech')
    return _apply(t, TECH_LAST, 'tech')


def apply(main, supp, tech):
    main, supp, tech = main_text(main), supplement(supp), technical(tech)
    main, supp = _move_notation(main, supp)
    return main, supp, tech
