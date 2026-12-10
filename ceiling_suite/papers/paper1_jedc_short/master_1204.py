"""Master revision plan of 4 December 2026 (applied in build_short.py after lean_1203e.apply), one function per fix.
Every replacement is counted; a wrong count stops the build. The tests of each fix and their results are logged in
REVISION_LOG.md.

Fix 1  One date for all documents. The main text said December 2026; the Online Supplement, the Technical Appendix
       and the Lean companion said November 2026. The date is now the macro \\paperdate, defined once in
       paperdate.tex, which every document reads. Dates of events (registrations, downloads, earlier working papers)
       are not touched.
Fix 2  Paper1_SSRN.pdf is self-contained: the Technical Appendix is bound into it after the Online Supplement, with
       working links, so every result numbered T is in the posted file. The Lean listing is marked as optional.
Fix 3  Audit of Theorem 7.4 (first drafted with an AI tool). The 32 Lean declarations cited for it are compiled by
       PublicationRevisionTheorem74Audit.lean, which fails unless each depends only on the three standard axioms. A
       table in the Technical Appendix (thm74_audit_1204.py) matches every printed hypothesis and conclusion to its
       Lean counterpart and says where the two differ. A verification note follows the theorem, and the AI
       declaration states the scope of the audit.
Fix 4  The empirical sections are framed as a calibration centred on the information ratio of tags to prices (the
       primary run's 4.7e5 per stock-day, from the saved results), not as validation. The main text and the summary
       in the supplement no longer describe designs without analysed data; they point to the register of every
       pre-specified test in the Technical Appendix, which is unchanged. Removing rows of that register, or the
       registered holdout, is not done here: it needs the authors' decision (see REVISION_LOG.md).
Fix 5  The sample requirement without the Gaussian draw. The registered noise-injection table is a pre-specified test
       opened once and stays as printed. A post hoc analysis, labelled as such, resamples the noise exactly at every N
       (independent windows, moving blocks, Student-t GARCH paths) on the 90 days of one-minute Bitcoin prices held
       in the repository. Two runs, both reported: a new section and table in the Technical Appendix
       (noise_posthoc_1204.py, written from the saved results) and four sentences in the supplement. Run 3 repeats
       the analysis on the 21 days of the registered test, recovered from the authors' archive of the registered
       run and checked against the registered result; it is reported in the same section and table, with one more
       sentence in the supplement.
Fix 6  Observable returns against unobservable pricing errors. New subsection and table in Section 7 (rates, Fisher
       information, simulated errors, record needed for an error of 0.01), one sentence each in the abstract and the
       introduction, all written by returns_table_1204.py from a fresh run of raw_return_penalty.py. The
       supplement's simulation line (d) printed numbers saved before the root search was tightened; it now prints
       the current code's numbers.
Fix 7  Charges, taxes and caps. Supplement Proposition thm:instruments (i), (iii), (iv) is restated as the last
       theorem of Section 7 (so Theorems 7.1 to 7.7 keep their numbers), with the proof left in the supplement. An
       institutional-mapping paragraph in Section 7, a sentence in the introduction, and a full mapping table in a
       new Technical Appendix section name the instruments in force and the venues without verified tags. The
       claims register gets a row for the theorem; the supplement's formal-coverage paragraph now agrees with it.
       All text is in instruments_1204.py.
Fix 8  Trading rules that respond to policy (the Lucas critique). A new Technical Appendix section lets each class
       choose its scale under a charge or a tax, with class-specific risk and belief parameters that the supervisor
       does not observe. Proposition prop:lucas: existence, non-identification of the response from pre-policy
       prices and tags, the knife-edge on which a charge is a uniform cut, the rigid limit, and identification from
       a record made under the policy. Numbers from lucas_critique_check.py; Lean statements in
       PublicationRevision74.lean. Pointers in the supplement and in Section 7.8. All text is in lucas_1204.py.
Fix 9  Class-specific price impact. A new Technical Appendix section replaces the common impact by one impact per
       class, of either sign. Proposition prop:hetimpact: prices identify the impact-weighted kernel and not impacts
       and weights separately; a common impact gives back the main text; a uniform cut still needs only the budget;
       a halt of a class with negative contribution raises the budget; with tags, two classes of one memory have
       contributions that are not identified; stability with impacts of both signs. A calibration to the printed
       Taiwan estimates and a stress design, from heterogeneous_impact_check.py; Lean statements in
       PublicationRevision75.lean. Pointers in the supplement and in Section 8.2. All text is in hetimpact_1204.py.
Fix 10 Daily estimates and feedback inside the day. A new Technical Appendix section relates the daily Taiwan
       estimate to a loop that closes within the day. Proposition prop:aggregation: a bracket for the persistence of
       the minute economy, a bound on its impulse response, and a bound on the R^2 of every daily regression of the
       close on variables known at the previous close; a daily record therefore does not bound the budget inside
       the day. The exact population value of the daily estimator on a grid, the simulated panel of test T10.1 and
       a calibration at the fold of Supplement Theorem S8.1, from temporal_aggregation_check.py; Lean statements in
       PublicationRevision76.lean. Pointers in the supplement and in Section 8.2. All text is in aggregation_1204.py.
Fix 11 The trailing-mean filter and the sign of the foreign response. A new Technical Appendix section, post hoc and
       not registered, reports a placebo through the calibration's preprocessing and estimator, a simulation of what
       first-differencing does to a level response, and a reading of the saved development-period distributed-lag
       estimates (two horizons). The registered specification and every reported table are unchanged. The per-stock
       tests of the plan were run on 4 December 2026 on the development panel (2013-2016, fetched again; nothing
       later requested): the stationarity rule is met, the sign rule is not (stationarity_1204.py).
Fix 12 (with Fix 4, second instruction of 4 December 2026) No pre-specified row leaves Table T3: each of its nine
       rows gets a status (Completed; Inconclusive / Underpowered; Pending --- Not Yet Collected). Section 8.3
       calls the registered holdout underpowered against feedback of the estimated size; its table stays word
       for word. A post hoc on-chain illustration was considered and not run: what the public endpoints serve
       is recorded by ceiling_suite/p1_empirics/onchain_pilot_probe.py and stated after Table T3
       (status_1204.py).
Fix 13 Audits with fines, and repeated surveillance. A new Technical Appendix section extends Proposition 7.6 and
       Theorem 7.7(iii). Proposition prop:auditfine: with audits of routed activity and an expected fine per routed
       unit, truthful tagging is the unique best response exactly when the expected fine covers the private gain
       from the label gap; class tags attain the audit-trail value exactly when it covers the gain itself; below
       that the tag value has a closed form, is positive at every routing cost, and tends to the value of
       Proposition 7.6 as the fine vanishes. Proposition prop:repeated: under a committed rule that answers a
       record without a rejection with a restriction, the group separates exactly when delta_S a_T (B - L) >= L,
       the supervisor's value is then positive for large N, and the one-shot game is the limit as delta_S -> 0.
       Numbers from enforcement_check.py; Lean statements in PublicationRevision77.lean. Pointers in Section 7 and
       in the supplement. All text is in enforcement_1204.py.
Sign-off (signoff_1204.py) The authors have not yet checked the material of this plan, all of it written on
       4 December 2026. While signoff_1204.AUTHORS_CHECKED_1204 is False the main text says that approval of that
       material is pending and the AI declaration lists it. Applied last.
"""
from pathlib import Path

import improve_1203 as base
import aggregation_1204
import enforcement_1204
import stationarity_1204
import panel_1205
import panel2_1205
import panel3_1205
import panel4_1205
import panel5_1205
import panel6_1205
import panel7_1206
import panel8_1206
import panel9_1206
import panel10_1206
import panel11_1206
import panel12_1206
import panel13_1206
import panel14_1206
import panel15_1206
import signoff_1204
import status_1204
import hetimpact_1204
import instruments_1204
import lucas_1204
import noise_posthoc_1204
import returns_table_1204
import thm74_audit_1204

_sub = base._sub
HERE = Path(__file__).resolve().parent
PAPER_DATE = 'December 2026'
INPUT_DATE = r'\input{paperdate}' + '\n'


def fix1_dates(main, supp, tech):
    who = 'fix1'
    (HERE / 'paperdate.tex').write_text('% the one date of the paper, read by every document (master_1204.py, Fix 1)\n'
                                       r'\newcommand{\paperdate}{' + PAPER_DATE + '}\n')
    main = _sub(main, r"{\normalsize December 2026}", r"{\normalsize \paperdate}", 1, who)
    main = _sub(main, r"\begin{document}", INPUT_DATE + r"\begin{document}", 1, who)
    for name in ('supp', 'tech'):
        doc = supp if name == 'supp' else tech
        doc = _sub(doc, r"\date{November 2026}", INPUT_DATE + r"\date{\paperdate}", 1, who)
        doc = _sub(doc, r"{\normalsize Niroula, Niroula and Khatiwada, November 2026}",
                   r"{\normalsize Niroula, Niroula and Khatiwada, \paperdate}", 1, who)
        if name == 'supp':
            supp = doc
        else:
            tech = doc
    return main, supp, tech


def lean_companion(doc):
    """The Lean companion is assembled in build_short.main; it reads the same date."""
    who = 'fix1'
    doc = _sub(doc, r"\\[2pt] November 2026\end{center}", r"\\[2pt] \paperdate\end{center}", 1, who)
    return _sub(doc, r"\begin{document}", INPUT_DATE + r"\begin{document}", 1, who)


def fix2_self_contained(main, supp, tech):
    """Fix 2: the working-paper file Paper1_SSRN.pdf now contains the Technical Appendix after the Online Supplement
    (build_short.main joins the three PDFs and rewrites the links between them), so every result numbered T is in
    the posted file. The text says where the appendix is, and marks the Lean listing as optional archival material
    on which no argument depends."""
    who = 'fix2'
    main = _sub(main, r"numbers beginning with T refer to its Technical Appendix, part of the replication archive.",
                r"numbers beginning with T refer to its Technical Appendix, which follows the Online Supplement in "
                r"the working-paper file and is part of the replication archive.", 1, who)
    supp = _sub(supp, r"are in the Technical Appendix, part of the replication archive; its sections, results and "
                r"tables are numbered T1, T2, \ldots.",
                r"are in the Technical Appendix, which follows this supplement in the working-paper file and is part "
                r"of the replication archive; its sections, results and tables are numbered T1, T2, \ldots.", 1, who)
    supp = _sub(supp, r"are printed in the companion document \emph{Lean statements of the claims register}, "
                r"available with the replication files.",
                r"are printed in \emph{Lean statements of the claims register}, an optional listing in the "
                r"replication archive (available from the authors on request). No argument here depends on it: the "
                r"statements of the results, their proofs and the registers of what is machine-checked are in the "
                r"main text, this supplement and the Technical Appendix.", 1, who)
    tech = _sub(tech, r"\noindent This appendix is part of the replication archive. It collects",
                r"\noindent This appendix follows the Online Supplement in the working-paper file and is part of the "
                r"replication archive. It collects", 1, who)
    return main, supp, tech


OLD_NOTE_74 = (r"We prove Theorem~\ref{n:exactrate} in Section~\ref{S-sec:exactrate}. For finite populations, part~(i) "
               r"is machine-checked from the Gaussian law of the price record, with the rate "
               r"$(\log T)^4T^{-\gamma(\bar r+\mu)/2}$, and parts~(ii) and~(iii) from the Gaussian law of either "
               r"record. In these checks $h$ is defined by that boundary-value problem. Lean proves that this function "
               r"exists, is unique, and equals, on $(\bar r,1)$, the elliptic formula of "
               r"Section~\ref{S-sec:exactrate}. Part~(iii) is checked for a grid version of the estimator; the checks "
               r"from prices, in~(i) and~(iii), take the innovation variance in a known band. The Brownian-motion "
               r"description is Kakutani's theorem, which is quoted and not formalized; no proof here uses it. The "
               r"Lean proof does not use two steps of the argument in Section~\ref{S-sec:exactrate} that are proved "
               r"on paper only, the duality equality and Lemma~B at non-real points.")

NEW_NOTE_74 = (r"\textbf{Verification note.} Theorem~\ref{n:exactrate} is proved in Section~\ref{S-sec:exactrate}; it and "
               r"its proof were first drafted with an AI tool. Lean~4 proves 29 declarations for it, each from the "
               r"axioms \texttt{propext}, \texttt{Classical.choice} and \texttt{Quot.sound} alone, with no "
               r"\texttt{sorry} (Table~\ref{S-tab:claims}). Section~\ref{T-app:thm74audit} matches each of the 21 "
               r"hypotheses and conclusions of the printed statement to its Lean counterpart: 13 agree as stated, in "
               r"4 the Lean statement is wider, and 4 differ. The Lean statements are for finite populations with "
               r"$\bar r>0$; from prices the declarations cited take the innovation variance in a band, which two "
               r"further declarations derive from its equilibrium value; in~(iii) they use a one-stage grid estimator; and they define "
               r"$h$ by its boundary-value problem, whose unique solution Lean shows to equal the elliptic formula of "
               r"Section~\ref{S-sec:exactrate} on $(\bar r,1)$. Kakutani's theorem is quoted and no proof uses it. "
               r"The Lean proof does not use two steps proved on paper only, the duality equality and Lemma~B at "
               r"non-real points.")


def fix3_audit(main, supp, tech):
    """Fix 3: the audit of Theorem 7.4. The paragraph that reported its machine check moves to the place right after
    the theorem, as a verification note that states the result of the audit and every difference between the printed
    statement and the Lean statements. The AI declaration states the scope of the audit. The Technical Appendix gains
    the section with the hypothesis table."""
    who = 'fix3'
    c = thm74_audit_1204.counts()
    assert (len(thm74_audit_1204.ROWS), c['same'], c['wider']) == (21, 13, 4), c
    assert c['narrower'] + c['reading'] + c['other'] == 4, c
    assert len(thm74_audit_1204.audited_names()) == 36
    main = _sub(main, "\n\n" + OLD_NOTE_74, "", 1, who)
    anchor = (r"The constants in~(i) and~(iii) depend on $\theta$ and the bounds and primitives listed in "
              r"Theorem~\ref{n:eqcut}(iv). The constants in~(ii) may also depend on $M_0$." + "\n" + r"\end{theorem}")
    main = _sub(main, anchor, anchor + "\n\n" + NEW_NOTE_74, 1, who)
    main = _sub(main, r"Theorem~\ref{n:exactrate} and its proof were first drafted with an AI tool. Checks by AI tools "
                r"are not independent review.",
                r"Theorem~\ref{n:exactrate} and its proof were first drafted with an AI tool. For that theorem an "
                r"audit, run with an AI tool, compiled the 29 Lean declarations cited for it, confirmed that each "
                r"depends only on the three standard axioms, and matched every hypothesis and conclusion of the "
                r"printed statement to a Lean one; the verification note after the theorem and "
                r"Section~\ref{T-app:thm74audit} list the differences. The audit covers the Lean statements, which "
                r"are for finite populations; it does not cover the proof in Section~\ref{S-sec:exactrate} beyond "
                r"them. Checks by AI tools are not independent review.", 1, who)
    tech = _sub(tech, "\n" + r"\begin{thebibliography}{99}",
                "\n" + thm74_audit_1204.tex_section() + r"\begin{thebibliography}{99}", 1, who)
    return main, supp, tech


def fix4_calibration_frame(main, supp, tech):
    """Fix 4, the part that changes no record of a test: titles and wording say calibration, the information ratio
    is stated where the two rates are, and the status of designs without analysed data is left to the register in
    the Technical Appendix (Table tab:prespec), which keeps every row. The new number 4.7e5 is the saved
    information_ratio_tags_to_prices of the primary run; taiwan_numbers_1202.json has its claim."""
    who = 'fix4'
    main = _sub(main, r"\subsection{Taiwan Stock Exchange tagged flows: an illustration}\label{sec:taiwan}",
                r"\subsection{Taiwan Stock Exchange tagged flows: calibration and information ratio}\label{sec:taiwan}",
                1, who)
    main = _sub(main, r"\subsection{Evidence beyond Taiwan}\label{sec:beyond}",
                r"\subsection{Class reports and supervisory episodes}\label{sec:beyond}", 1, who)
    main = _sub(main, r"Two episodes show the separation in supervisory practice.",
                r"Two episodes illustrate the separation in supervisory practice.", 1, who)
    main = _sub(main, r"Scripts check every number of the Taiwan evidence (Section",
                r"Scripts check every number of the Taiwan calibration (Section", 1, who)
    main = _sub(main, r"\textbf{Empirical illustration.} Daily class-tagged institutional order flows from the Taiwan "
                r"Stock Exchange (300 stocks, 2013--2016) illustrate the model's magnitudes (Section~\ref{sec:taiwan}).",
                r"\textbf{Empirical calibration.} Daily class-tagged institutional order flows from the Taiwan Stock "
                r"Exchange (300 stocks, 2013--2016) calibrate the model's magnitudes (Section~\ref{sec:taiwan}). Per "
                r"stock-day, tagged flows carry about $5 \times 10^5$ times the information of prices about class "
                r"composition, and that ratio is what the calibration is for.", 1, who)
    main = _sub(main, r"and one stock-day of tagged flows $8.0 \times 10^{-7}$~nats. The whole tagged panel",
                r"and one stock-day of tagged flows $8.0 \times 10^{-7}$~nats. The ratio, $4.7 \times 10^{5}$, is the "
                r"number this calibration is for: it measures the information gap between prices and tags, not "
                r"whether feedback is present. The whole tagged panel", 1, who)
    main = _sub(main, r"Registered tests on Hyperliquid's wallet-level trades are collecting data; their analysis opens "
                r"at the first run on or after 10 December 2026 with at least 20 evaluable coins, and on 31 January "
                r"2027 in any case (void with fewer than 20 then).",
                r"Table~\ref{T-tab:prespec} lists every pre-specified test, including designs whose analysis has not "
                r"opened.", 1, who)
    supp = _sub(supp, r"Binance futures metrics: the retrospective window is void (0 of 30 symbols met the coverage "
                r"rule) and the prospective window is open until 14 January 2027. Hyperliquid wallets (2 tests): "
                r"collecting; the analysis opens at the first run on or after 10 December 2026 with at least 20 "
                r"evaluable coins, and on 31 January 2027 in any case (void with fewer than 20 then). A Korea "
                r"short-sale-ban design, never registered, failed its power check on 2015--2019 data, and no "
                r"2020--2025 data were read. Table~\ref{T-tab:prespec} gives the data and dates of every test.",
                r"Three further designs have no analysed data: two registered prospective designs (three tests) whose "
                r"analysis has not opened, one of which also had a retrospective sample that did not meet its "
                r"coverage rule, and one unregistered design that did not pass its power check before any outcome "
                r"data were read. Table~\ref{T-tab:prespec} gives the data, dates and status of every test.", 1, who)
    return main, supp, tech


def fix5_noise_posthoc(main, supp, tech):
    """Fix 5: the registered Table S2 and its text are unchanged. The post hoc analysis without the Gaussian draw is
    a new section of the Technical Appendix, and the supplement points to it."""
    who = 'fix5'
    supp = _sub(supp, r"Averaging should make heavy tails matter less as $N$ grows, but the test does not show this.",
                r"Averaging should make heavy tails matter less as $N$ grows, but the test does not show this."
                + noise_posthoc_1204.supp_sentences(), 1, who)
    tech = _sub(tech, "\n" + r"\begin{thebibliography}{99}",
                "\n" + noise_posthoc_1204.tex_section() + r"\begin{thebibliography}{99}", 1, who)
    return main, supp, tech


def fix6_returns(main, supp, tech):
    """Fix 6: the comparison of returns with pricing errors gets its own subsection and table in Section 7; the
    abstract and the introduction say what it costs; the supplement's simulation line follows the current code."""
    who = 'fix6'
    r = returns_table_1204
    main = _sub(main, r.OLD_PARAGRAPH, r.NEW_PARAGRAPH, 1, who)
    main = _sub(main, r"\subsection{Pilots}\label{sec:pilots}", r.subsection() + r"\subsection{Pilots}\label{sec:pilots}", 1,
                who)
    main = _sub(main, r.OLD_ABSTRACT, r.abstract_sentence(), 1, who)
    main = _sub(main, r.OLD_INTRO, r.intro_sentence(), 1, who)
    supp = _sub(supp, r.old_d(), r.new_d(), 1, who)
    return main, supp, tech


def anon_supplement_pre(text):
    """Before anonymize_1129.supplement: the title block of the supplement, which now carries the date macro."""
    return _sub(text, r"Niroula, Niroula and Khatiwada, \paperdate}", r"Anonymous submission, \paperdate}", 1, 'fix1 anon')


def fix7_instruments(main, supp, tech):
    """Fix 7: Proposition S20.1 (i), (iii), (iv) restated as the last theorem of Section 7; institutional mapping."""
    who = 'fix7'
    m = instruments_1204
    main = _sub(main, m.OLD_71, m.NEW_71, 1, who)
    main = _sub(main, m.ANCHOR_TAKEAWAY, m.SUBSECTION + m.ANCHOR_TAKEAWAY, 1, who)
    main = _sub(main, m.OLD_INTRO, m.NEW_INTRO, 1, who)
    main = _sub(main, m.OLD_FIGURE, m.NEW_FIGURE, 1, who)
    main = _sub(main, m.OLD_CONCLUSION, m.NEW_CONCLUSION, 1, who)
    supp = _sub(supp, m.OLD_LOCATION, m.NEW_LOCATION, 1, who)
    supp = _sub(supp, m.OLD_PARTIAL, m.NEW_PARTIAL, 1, who)
    supp = _sub(supp, m.CLAIMS_ANCHOR, m.CLAIMS_ROW + m.CLAIMS_ANCHOR, 1, who)
    supp = _sub(supp, m.OLD_COVERAGE, m.NEW_COVERAGE, 1, who)
    tech = _sub(tech, m.OLD_FULL_ROW, m.NEW_FULL_ROW, 1, who)
    tech = _sub(tech, "\n" + r"\begin{thebibliography}{99}", "\n" + m.tex_section() + r"\begin{thebibliography}{99}", 1, who)
    return main, supp, tech


def fix8_lucas(main, supp, tech):
    who = 'fix8'
    m = lucas_1204
    main = _sub(main, m.MAIN_OLD_HOLD, m.MAIN_NEW_HOLD, 1, who)
    main = _sub(main, m.MAIN_OLD_CAP, m.MAIN_NEW_CAP, 1, who)
    main = _sub(main, m.MAIN_OLD_PAPER, m.MAIN_NEW_PAPER, 1, who)
    supp = _sub(supp, m.SUPP_OLD, m.SUPP_NEW, 1, who)
    tech = _sub(tech, m.NEWLEAN_ANCHOR, m.newlean_row() + m.NEWLEAN_ANCHOR, 1, who)
    tech = _sub(tech, "\n" + r"\begin{thebibliography}{99}", "\n" + m.tex_section() + r"\begin{thebibliography}{99}",
                1, who)
    m.mapping_table()
    return main, supp, tech


def fix9_hetimpact(main, supp, tech):
    who = 'fix9'
    m = hetimpact_1204
    main = _sub(main, m.MAIN_OLD, m.MAIN_NEW, 1, who)
    supp = _sub(supp, m.SUPP_OLD, m.SUPP_NEW, 1, who)
    tech = _sub(tech, m.NEWLEAN_ANCHOR, m.newlean_row() + m.NEWLEAN_ANCHOR, 1, who)
    tech = _sub(tech, "\n" + r"\begin{thebibliography}{99}", "\n" + m.tex_section() + r"\begin{thebibliography}{99}",
                1, who)
    m.mapping_table()
    return main, supp, tech


def fix10_aggregation(main, supp, tech):
    who = 'fix10'
    m = aggregation_1204
    main = _sub(main, m.MAIN_OLD, m.MAIN_NEW, 1, who)
    supp = _sub(supp, m.SUPP_OLD, m.SUPP_NEW, 1, who)
    tech = _sub(tech, m.NEWLEAN_ANCHOR, m.newlean_row() + m.NEWLEAN_ANCHOR, 1, who)
    tech = _sub(tech, "\n" + r"\begin{thebibliography}{99}", "\n" + m.tex_section() + r"\begin{thebibliography}{99}",
                1, who)
    m.mapping_table()
    return main, supp, tech


def fix11_stationarity(main, supp, tech):
    who = 'fix11'
    m = stationarity_1204
    main = _sub(main, m.MAIN_OLD, m.MAIN_NEW, 1, who)
    supp = _sub(supp, m.SUPP_OLD, m.SUPP_NEW, 1, who)
    tech = _sub(tech, "\n" + r"\begin{thebibliography}{99}", "\n" + m.tex_section() + r"\begin{thebibliography}{99}",
                1, who)
    return main, supp, tech


def fix13_enforcement(main, supp, tech):
    who = 'fix13'
    m = enforcement_1204
    main = _sub(main, m.MAIN_OLD, m.MAIN_NEW, 1, who)
    main = _sub(main, m.ROOM_OLD, m.ROOM_NEW, 1, who)
    supp = _sub(supp, m.SUPP_OLD, m.SUPP_NEW, 1, who)
    tech = _sub(tech, m.SCOPE_OLD, m.SCOPE_NEW, 1, who)
    tech = _sub(tech, m.NEWLEAN_ANCHOR, m.newlean_row() + m.NEWLEAN_ANCHOR, 1, who)
    tech = _sub(tech, "\n" + r"\begin{thebibliography}{99}", "\n" + m.tex_section() + r"\begin{thebibliography}{99}",
                1, who)
    m.mapping_table()
    return main, supp, tech


def fix12_status(main, supp, tech):
    """Fixes 4 and 12, second instruction: a status for every row of Table T3; the holdout is called underpowered in
    Section 8.3; the on-chain illustration that was considered and not run is recorded after Table T3."""
    main = status_1204.main_text(main)
    tech = status_1204.appendix(tech)
    return main, supp, tech


def apply(main, supp, tech):
    main, supp, tech = fix1_dates(main, supp, tech)
    main, supp, tech = fix2_self_contained(main, supp, tech)
    main, supp, tech = fix3_audit(main, supp, tech)
    main, supp, tech = fix4_calibration_frame(main, supp, tech)
    main, supp, tech = fix5_noise_posthoc(main, supp, tech)
    main, supp, tech = fix6_returns(main, supp, tech)
    main, supp, tech = fix7_instruments(main, supp, tech)
    main, supp, tech = fix8_lucas(main, supp, tech)
    main, supp, tech = fix9_hetimpact(main, supp, tech)
    main, supp, tech = fix10_aggregation(main, supp, tech)
    main, supp, tech = fix11_stationarity(main, supp, tech)
    main, supp, tech = fix13_enforcement(main, supp, tech)
    main, supp, tech = fix12_status(main, supp, tech)
    main, supp, tech = panel_1205.apply(main, supp, tech)  # blind panel, round 1 (5 December 2026)
    main, supp, tech = panel2_1205.apply(main, supp, tech)  # blind panel, round 2 (5 December 2026)
    main, supp, tech = panel3_1205.apply(main, supp, tech)  # blind panel, round 2 minors (5 December 2026)
    main, supp, tech = panel4_1205.apply(main, supp, tech)  # blind panel, round 3 (5 December 2026)
    main, supp, tech = panel5_1205.apply(main, supp, tech)  # blind panel, round 4 (5 December 2026)
    main, supp, tech = panel6_1205.apply(main, supp, tech)  # blind panel, round 5 (5 December 2026)
    main, supp, tech = panel7_1206.apply(main, supp, tech)  # blind panel, round 6 (6 December 2026)
    main, supp, tech = panel8_1206.apply(main, supp, tech)  # blind panel, round 7 (6 December 2026)
    main, supp, tech = panel9_1206.apply(main, supp, tech)  # blind panel, round 8 (6 December 2026)
    main, supp, tech = panel10_1206.apply(main, supp, tech)  # blind panel, round 9 (6 December 2026)
    main, supp, tech = panel11_1206.apply(main, supp, tech)  # blind panel, round 10 (6 December 2026)
    main, supp, tech = panel12_1206.apply(main, supp, tech)  # blind panel, round 11 (6 December 2026)
    main, supp, tech = panel13_1206.apply(main, supp, tech)  # every open minor of rounds 10-11
    main, supp, tech = panel14_1206.apply(main, supp, tech)  # own papers; blind panel, round 12
    main, supp, tech = panel15_1206.apply(main, supp, tech)  # blind panel, round 13
    main, supp, tech = signoff_1204.apply(main, supp, tech)
    return main, supp, tech
