"""Publication pass and blind panel, round 14 (11 December 2026).

Applied in build_short.py after gmx_wording_1211.main_text. Part A holds what was fixed before the round, part B the
fixes for the round's findings. Each edit is (old, new, label) and must match exactly once.

Part A
A1. Abstract: "Finite-population theorems are machine-checked in Lean 4" claimed more than Section 9 and the
    verification note of Theorem 7.4 report (some statements are narrower in Lean, one part uses another estimator).
    It now reads "Most finite-population statements are machine-checked in Lean 4."
A2. Section 8.4 and Technical Appendix T20 (GMX v2), after verify_gmx_numbers.py tied every printed number to the
    result files (gmx_v2_full_17market_results.json = F, gmx_v2_empirical_pilot_results.json = P, DOWNLOAD_MANIFEST.json):
    - split-check p-values 0.78 and 0.53 are 0.77 and 0.52 in F; the incumbent share 95.3% is 95.2%;
    - the oracle match is 130,069 of 130,072 = 99.998% (printed 99.997%);
    - the high-frequency ranges were those of the 15-minute bars only, with post-change values under a "pre-shock"
      label; they now cover the 5- and 15-minute bars as the text says (kappa t 3.4 to 7.0; persistence gap 0.035 to
      0.103 before and 0.003 to 0.086 after; basis-response t -6.3 to -2.3 for cohorts H and L; 1,824 to 7,488 bars);
    - the bootstrap p-values are stored as 0 from 999 draws, which supports p < 0.002, not p < 0.001;
    - "all p <= 0.014": the largest is 0.01401, so the text says p < 0.015;
    - the text said that volatility controls "eliminate" a raw basis effect; in F the pooled basis estimate is null
      with and without controls (-0.88 bps, p = 0.35; -0.84 bps, p = 0.39), and the Wave 2 comparison gives -3.26 bps
      (p = 0.042). Both are now reported;
    - the main text reported the one pre-trend test that passes (>55x share, p = 0.17); F rejects flat pre-trends for
      the 95th-percentile and mean leverage (p = 0.00065, 0.00012). The main text now says so;
    - the H-against-L impact difference is significant on ETH (-0.30 bps, p = 0.011); the main text gave BTC only;
    - the net-flow estimate does not replicate against never-treated controls (+0.278, p = 0.102): added to T20;
    - T20 now names the second result file, which holds the high-frequency fits (five-market first stage).

Part B (round 14: seven blind reports, 178 findings; reports and dispositions are kept outside the repository)
B1. gmx_blocks_1211.py: main Section 8.4 becomes one paragraph of Section 8.3 (an exploratory description that tests
    no theorem); Technical Appendix T20 is rewritten as an exploratory event study with the figure and summary table;
    the status paragraph of Table T3 says the study is unregistered and has no row in the table.
B2. panel16_1211_edits.json: exact replacements by region, applied in order with exact counts:
    - Sections 6 and 7 and the supplement proofs: Theorem 7.4(ii) is restated (for every T >= T_0, two populations
      with the pre-cut root of M_0 that meet the hypotheses of Theorem 7.3(iv) and the bound on F(.;1) with the
      margins halved; number of groups not restricted), (iii) holds for T >= T_0, the supplement proof writes out the
      margin step, symbols used twice are renamed (thm74_audit_1204.py rows 2, 16, 17, 18, 21 follow);
    - Section 9, the verification note and the Lean tables: revision history, file names and unverifiable counts
      leave the main text; the tables say which statement of 7.4(ii) is audited;
    - Sections 3 to 7: assumptions stated before the results that use them, the lower bound stated once, Theorem
      7.7(iii) shortened, Table 3 notes spelled out, the minimax sentence moved from Theorem 7.1(i) to Section 7.6,
      the quadratic charge written nu_q in the main text;
    - Sections 8.1 to 8.3: registered wording before the post hoc reading, the information ratio with its range
      across specifications, a fifth qualification (specification sensitivity);
    - abstract (no venue names, no empirical sentence), Introduction, Section 2, conclusion and Declarations.
    make_fig1_jedc.py: the Panel B legend says "Verified class reports" (the curve is a function of their number);
    Supplement Section S14 prints the Panel B computation.
"""
import json
from pathlib import Path

import gmx_blocks_1211

HERE = Path(__file__).resolve().parent
STATS = {}

MAIN = [
    # A1
    (r"Finite-population theorems are machine-checked in Lean~4.",
     r"Most finite-population statements are machine-checked in Lean~4.",
     'A1 abstract, Lean sentence', 1),
    # A2, item 1
    (r"$p<0.001$", r"$p<0.002$", 'A2 bootstrap p, main', 5),
    (r"Day-boot $p < 0.001$", r"Day-boot $p < 0.002$", 'A2 bootstrap p, table', 1),
    (r"day-cluster bootstrap ($B = 999$), each",
     r"day-cluster bootstrap ($B = 999$; no draw has the opposite sign where $p<0.002$ is printed), each",
     'A2 bootstrap p, note', 1),
    (r"split check $p=0.78$", r"split check $p=0.77$", 'A2 split p95', 1),
    (r"split check $p=0.53$", r"split check $p=0.52$", 'A2 split mean', 1),
    (r"daily event-study pre-trend Wald $p=0.17$)",
     r"daily event-study pre-trend Wald $p=0.17$ for this outcome)", 'A2 pretrend, share', 1),
    (r"all $p \le 0.014$). Crucially, adding volatility controls eliminates an unadjusted basis jump "
     r"($|\text{basis}|$: $-0.84\text{ bps}$, $p = 0.39$, split check $p = 0.21$), showing that raw basis moves "
     r"reflected late-May volatility rather than the cap rule.",
     r"all $p < 0.015$). The same pre-trend test rejects flat pre-trends for $p_{95}$ and mean leverage "
     r"($p = 0.00065$ and $p = 0.00012$) and for volume, liquidations and the basis, even with the volatility "
     r"controls, and the split checks are marginal for volume ($p = 0.084$) and liquidations ($p = 0.050$); the "
     r"estimates for those outcomes are therefore less secure than the one for the $>55\times$ share. The pooled estimate for the absolute basis is null with and without "
     r"the controls ($-0.84\text{ bps}$, $p = 0.39$; $-0.88\text{ bps}$, $p = 0.35$; split check $p = 0.21$), while "
     r"the Wave~2 comparison gives $-3.26\text{ bps}$ ($p = 0.042$).",
     'A2 basis and pre-trends', 1),
    (r"joint pre-trend Wald $p = 0.17$).", r"joint pre-trend Wald $p = 0.17$ for the $>55\times$ share).",
     'A2 figure caption', 1),
    # A2, item 2 and table
    (r"account for $95.3\%$ of incumbent", r"account for $95.2\%$ of incumbent", 'A2 incumbent share, text', 1),
    (r"($95.3\%$ of incumbents)", r"($95.2\%$ of incumbents)", 'A2 incumbent share, table', 1),
    # A2, item 3 and table
    (r"lagged-flow impact $\kappa$ $t$-statistics $+3.5$ to $+5.3$, $R^2 = 0.786$ on $5$-minute \texttt{BTC}), with "
     r"nearly uniform realized impact across $H$ and $L$ on \texttt{BTC} ($-0.22\text{ bps}$, $p = 0.087$). Yet "
     r"pre-shock $H$ and $L$ wallets exhibit nearly colliding flow persistences ($\Delta\eta = |r_H - r_L| \in "
     r"[0.020, 0.103]$;",
     r"lagged-flow impact $\kappa$ $t$-statistics $+3.4$ to $+7.0$, $R^2 = 0.786$ on $5$-minute \texttt{BTC} before "
     r"the change). Realized impact differs little between $H$ and $L$ on \texttt{BTC} ($-0.22\text{ bps}$, "
     r"$p = 0.087$) and significantly on \texttt{ETH} ($-0.30\text{ bps}$, $p = 0.011$). Yet $H$ and $L$ wallets have "
     r"close flow persistences ($\Delta\eta = |r_H - r_L| \in [0.035, 0.103]$ before the change and "
     r"$[0.003, 0.086]$ after;",
     'A2 high-frequency ranges, text', 1),
    (r"cohort flows respond contrarian to basis ($w_{\text{basis}} < 0$, $t \in [-6.0, -2.5]$)",
     r"the flows of cohorts $H$ and $L$ respond contrarian to basis ($w_{\text{basis}} < 0$, $t \in [-6.3, -2.3]$)",
     'A2 basis response, text', 1),
    (r"$\Delta\eta(H,L) \in [0.020, 0.103]$; basis AR(1) $a \in [0.88, 0.94]$, $\kappa$ $t \in [3.5, 5.3]$",
     r"$\Delta\eta(H,L) \in [0.003, 0.103]$; basis AR(1) $a \in [0.88, 0.94]$, $\kappa$ $t \in [3.4, 7.0]$",
     'A2 high-frequency ranges, table', 1),
    (r"$W_0$ split $p \in [0.52, 0.88]$; event-study Wald $p=0.17$;",
     r"$W_0$ split $p \in [0.52, 0.88]$ (leverage outcomes), $0.084$ (volume); pre-trend Wald $p=0.17$ "
     r"($>55\times$ share), rejected for $p_{95}$ and mean;",
     'A2 table row 1', 1),
]
TECH = [
    (r"$p<0.001$", r"$p<0.002$", 'A2 bootstrap p, appendix', 6),
    (r"day-cluster bootstrap ($B = 999$) estimates",
     r"day-cluster bootstrap ($B = 999$; $p<0.002$ means that no draw has the opposite sign) estimates",
     'A2 bootstrap p note, appendix', 1),
    (r"($99.997\%$ match to Chainlink", r"($99.998\%$ match to Chainlink", 'A2 oracle match', 1),
    (r"Controlling for volatility eliminates the raw basis DiD ($-0.84\text{ bps}$, $p = 0.394$, split check "
     r"$p = 0.212$), underscoring that causal identification is sharpest on the leverage-cap uptake and "
     r"within-wallet incidence margins rather than market-wide basis spreads.",
     r"The pooled basis estimate is null with and without the volatility controls ($-0.84\text{ bps}$, $p = 0.394$; "
     r"$-0.88\text{ bps}$, $p = 0.350$; split check $p = 0.212$), while Wave~2 against never-treated controls alone "
     r"gives $-3.26\text{ bps}$ ($p = 0.042$); in that comparison the estimate for log $|\text{net signed flow}|$ "
     r"does not replicate ($+0.278$, $p = 0.102$). The evidence is therefore on leverage-cap uptake and "
     r"within-wallet incidence, not on market-wide basis spreads.",
     'A2 basis, appendix', 1),
    (r"($1{,}824$--$5{,}470$ bars per window)", r"($1{,}824$--$7{,}488$ bars per window)", 'A2 bars', 1),
    (r"$w_{\text{basis}} < 0$ ($t \in [-6.0, -2.5]$)",
     r"$w_{\text{basis}} < 0$ ($t \in [-6.3, -2.3]$ for cohorts $H$ and $L$)", 'A2 basis response, appendix', 1),
    (r"strict RFC-8259 JSON exports (\nolinkurl{gmx_v2_full_17market_results.json}) are archived",
     r"strict RFC-8259 JSON exports (\nolinkurl{gmx_v2_full_17market_results.json}; the high-frequency fits are in "
     r"\nolinkurl{gmx_v2_empirical_pilot_results.json}, the five-market first stage) are archived",
     'A2 second result file', 1),
]
SUPP = []


def _apply(t, edits, doc):
    for old, new, who, n in edits:
        c = t.count(old)
        if c != n:
            raise SystemExit(f'panel16_1211 [{doc}: {who}]: expected {n} of {old[:80]!r}, found {c}')
        t = t.replace(old, new)
        STATS[who] = n
    return t


def _apply_file(texts):
    """Part B, edits of the round's findings by region (panel16_1211_edits.json): a list of
    {"doc": main|supp|tech, "old": ..., "new": ..., "finding": ..., "n": 1}, applied in order with exact counts."""
    for k, e in enumerate(json.loads((HERE / 'panel16_1211_edits.json').read_text())):
        t = texts[e['doc']]
        n = e.get('n', 1)
        c = t.count(e['old'])
        if c != n:
            raise SystemExit(f"panel16_1211 part B [{k}: {e['doc']}: {e.get('finding')}]: expected {n} of "
                             f"{e['old'][:80]!r}, found {c}")
        texts[e['doc']] = t.replace(e['old'], e['new'])
        STATS[f"B{k}:{e.get('finding')}"] = n
    return texts


def apply(main, supp, tech):
    main, supp, tech = _apply(main, MAIN, 'main'), _apply(supp, SUPP, 'supplement'), _apply(tech, TECH, 'appendix')
    main, tech = gmx_blocks_1211.main_text(main), gmx_blocks_1211.tech_text(tech)
    texts = _apply_file({'main': main, 'supp': supp, 'tech': tech})
    return texts['main'], texts['supp'], texts['tech']
