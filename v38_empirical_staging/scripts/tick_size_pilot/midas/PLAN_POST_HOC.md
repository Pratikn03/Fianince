# Post hoc robustness plan: Idea A classifier with SEC MIDAS market-structure features

Written 19 Dec 2026, BEFORE any MIDAS file was downloaded or any MIDAS result computed.

## 0. Status: post hoc

This analysis is **post hoc**. It was written after the Idea A results (`IDEA_A_RESULTS.md`, `results/idea_a_classifier.json`, `results/IDEA_A_SUMMARY.txt`) were known: P (public daily OHLCV) at chance (primary test AUROC 0.400), O (FINRA/CHX order-level) near perfect (0.935). It is not part of the pre-analysis plan `PAP_idea_A_certifiability_classifier.md` and must be labelled post hoc wherever it is reported. Nothing below is changed after MIDAS results are seen; any change would be reported alongside the original with the reason.

## 1. Data

SEC MIDAS "metrics by individual security" quarterly files, downloaded once from
`https://www.sec.gov/files/opa/data/market-structure/metrics-individual-security/individual_security_{2015_q4, 2016_q1..q4, 2017_q1..q4}.zip`
(9 files; generic User-Agent without personal contact; at most one request every 2 s; HTTP codes and sizes logged). Stored under `data/midas/` (git-ignored), treated as untrusted data: unzipped there only, read with `python -I`, nothing executed.

Window coverage: the primary window (1 Nov 2016 – 30 Apr 2017) needs 2016 Q4, 2017 Q1, 2017 Q2; the placebo window (1 Apr – 30 Sep 2016) needs 2016 Q2, 2016 Q3. **The reversal window (1 Oct 2018 – 31 Mar 2019) is not covered by the approved files and cannot be run**; this is reported, not filled with other data. 2015 Q4, 2016 Q1, 2017 Q3 and 2017 Q4 are downloaded as approved but enter no window.

## 2. MIDAS feature set (set M), fixed now

For each stock and trading day, the six MIDAS metrics, computed as in the SEC MIDAS methodology (https://www.sec.gov/marketstructure/mar_methodology.html; that page is not re-fetched here, to stay within the 9 approved downloads, so the formulas below are the definitions as recorded from the methodology and mapped onto the column names in the files):

| Feature | Definition (per stock-day) |
|---|---|
| `M_cancel_to_trade` | Cancels / LitTrades |
| `M_trade_to_order_vol` | LitVol / OrderVol × 100 |
| `M_oddlot_rate` | OddLots / TradesForOddLots × 100 (if the file has no TradesForOddLots column: OddLots / LitTrades × 100) |
| `M_oddlot_vol_share` | OddLotVol / TradeVolForOddLots × 100 (if absent: OddLotVol / LitVol × 100) |
| `M_hidden_rate` | Hidden / TradesForHidden × 100 |
| `M_hidden_vol_share` | HiddenVol / TradeVolForHidden × 100 |

A stock-day value is missing when its denominator is zero or missing. If a ticker has more than one row on a date, count fields are summed before the ratio. Each stock-level feature is the **mean of the daily values over the window** (days with a missing value skipped). No standard deviations, no logs, no other MIDAS fields (ranks, volumes as levels). If the files' column names differ from the above, the mapping actually used is written into the results JSON and summary as a deviation note; the feature definitions do not change.

## 3. Matching to the pilot sample

- Sample: exactly the Idea A matched sample for each window (same G2/G3 labels, same Yahoo/FINRA coverage and ticker-validity rules), rebuilt from the cached inputs by calling the original `idea_a_classifier.build` unchanged. Expected: primary 353 stocks (167 G2 / 186 G3), placebo 349 (166 / 183). The original P and O AUROCs must be reproduced exactly; if not, the run is reported as failed.
- Matching: by ticker and date. Ticker normalization on both sides: upper case, strip spaces; `/`, `-`, and space separators mapped to `.`. A pilot stock-day is matched if a MIDAS row with the same normalized ticker and the same date exists; MIDAS days used are those in the window.
- A stock counts as MIDAS-matched in a window if it has at least one matched day; reported: stock match rate by group, stock-day match rate (matched MIDAS days / Yahoo trading days in window for the kept stocks), and per-feature coverage (share of kept stocks with a non-missing stock-level value), by group and by MIDAS listing exchange.
- Diagnostic only (no filter): Spearman correlation between MIDAS lit volume and Yahoo volume per stock, summarized.

## 4. NYSE/Amex caveat

In the 2015–2017 MIDAS files, cancel-to-trade and odd-lot fields exclude NYSE and NYSE MKT (Amex) venues. Handling: use only what the files provide. If those fields are blank/NaN, the stock-level value is missing and is imputed with the training-set median (the original Idea A rule); if they are populated but exclude those venues' messages, they are used as given. Coverage of each feature by listing exchange is reported either way.

## 5. Procedure (identical to Idea A)

Same seed 20261218; same stock-level stratified 60/20/20 split (the sample is unchanged, so the split is identical to Idea A); same two models (logistic L2 C=1, standardized; gradient boosting 200 trees with 5-fold CV over depth {2,3} × learning rate {0.05, 0.1}); validation AUROC selects the model family per feature set; test set used once; training-median imputation; one-sided permutation p from 1,000 within-training label shuffles (CV-chosen boosting hyperparameters held fixed, as in the original); 2,000-draw stock-level bootstrap on the common test set for AUROC differences, 95% percentile CI, one-sided p = share of draws ≤ 0.

Feature sets: **M** (six MIDAS features; primary new set), **P** and **O** (re-fitted, must equal the originals), and secondary **P∪M**.

Comparisons (bootstrap): **AUROC(M) − AUROC(P)** (main new comparison), **AUROC(O) − AUROC(M)**, AUROC(P∪M) − AUROC(P).

Pre-specified sensitivity (reported whatever it shows): the same procedure on the subsample of kept stocks with all six M features non-missing (new split from the same seed on that subsample; P, O, M refitted there).

Windows: primary and placebo. Reversal: not available (Section 1).

## 6. Interpretation rule, fixed in advance

MIDAS metrics are **public composition aggregates** published by the SEC from exchange order-book data (exchange venues only, not off-exchange). Therefore:

- If M separates G3 from G2 in the primary window (permutation p < 0.05 and M − P CI above 0), this supports "public daily prices alone do not suffice to certify composition", and shows that **some public composition statistics can reveal the change**. It does **not** support "order-level records are required"; it weakens that stronger reading.
- If M does not separate the groups, this is consistent with public data (prices and published aggregates) not revealing this composition change, but it does not by itself show order-level records are necessary (M covers exchange venues only, while trade-at moves volume between off-exchange and exchange venues).
- Placebo: M should be at chance; an above-band placebo AUROC is reported as a balance/chance concern.
- No feature, window, threshold or model is changed after results are seen.

## 7. Amendment before data (19 Dec 2026)

Written after the MIDAS zip files were placed in `data/midas/` and after reading ONLY the CSV header lines and the `README.txt` bundled in each zip. No MIDAS data row had been read and no MIDAS statistic, match rate or model result had been computed when this was written. Sections 0–6 above are unchanged; where this amendment differs, it replaces them, and each change is listed as a deviation in the results.

**A1. Files obtained (replaces Section 1's list of 9 files).** Seven files are present: `individual_security_2016_q2, 2016_q3` (placebo window), `2016_q4, 2017_q1, 2017_q2` (primary window), `2018_q4, 2019_q1` (after-pilot/reversal window). 2015 Q4, 2016 Q1, 2017 Q3 and 2017 Q4 were not obtained; they entered no window, so nothing is lost. No further download or web request is made. Each zip (one `q?_YYYY_all.csv` plus `README.txt`) is unzipped into its own folder under `data/midas/unzipped/` and read with `python -I`; nothing in it is executed.

**A2. The reversal window CAN now be run (replaces the last sentence of Section 1 and "Windows" in Section 5).** Windows: primary (1 Nov 2016 – 30 Apr 2017), placebo (1 Apr – 30 Sep 2016) and reversal (1 Oct 2018 – 31 Mar 2019), each with the Idea A sample for that window from the unchanged `idea_a_classifier.build` (reversal: modal Apr–Sep 2018 label; expected 351 stocks, 166 G2 / 185 G3). The same feature sets (P, O, M, P∪M), comparisons (M − P, O − M, (P∪M) − P; O − P is re-reported as the reproduction check) and the all-six-features-present sensitivity run are computed in all three windows.

**A3. Column names found in the files (header inspection only).** All seven CSVs have the same header:
`Date, Security, Ticker, McapRank, TurnRank, VolatilityRank, PriceRank, LitVol('000), OrderVol('000), Hidden, TradesForHidden, HiddenVol('000), TradeVolForHidden('000), Cancels, LitTrades, OddLots, TradesForOddLots, OddLotVol('000), TradeVolForOddLots('000)`.
Differences from the names expected in the task brief and in Section 2: (i) the volume columns carry a `('000)` suffix (thousands of shares; numerator and denominator of every volume ratio are in the same unit, so ratios are unaffected); they are mapped to `LitVol, OrderVol, HiddenVol, TradeVolForHidden, OddLotVol, TradeVolForOddLots`; (ii) there are **no `Trades` and no `TradeVol` columns**; the plan's formulas never used them (cancel-to-trade uses LitTrades, trade-to-order volume uses LitVol); (iii) `TradesForOddLots` and `TradeVolForOddLots` **are present**, so the main odd-lot formulas of Section 2 apply and the "if absent" fallbacks are not used; (iv) column order differs (Date, Security, Ticker), which is immaterial; (v) there is **no listing-exchange column** (see A5).

**A4. Formulas (unchanged; confirmed against the bundled README).** The README in every zip gives: Cancel-to-Trade = Cancels/LitTrades; Trade-to-Order-Volume = 100·LitVol/OrderVol; Hidden Rate = 100·Hidden/TradesForHidden; Hidden Volume = 100·HiddenVol/TradeVolForHidden; Oddlot Rate = 100·OddLots/TradesForOddLots; Oddlot Volume = 100·OddLotVol/TradeVolForOddLots. These are exactly the six Section 2 definitions, which are used as written (stock-day ratio, missing when the denominator is zero or missing or the numerator is missing; duplicate ticker-date rows summed before the ratio; stock-level feature = mean of daily values over the window). The task brief mentioned "Cancels/Trades" as a possible cancel-to-trade form; the plan's lit-trade form (Cancels/LitTrades) is the one fixed in Section 2 and is used. Non-numeric entries are read as missing. `Security` (stock/ETF flag) and the rank columns are not used and no row is filtered on them. The date format is taken as found and recorded in the results.

**A5. Listing exchange (deviation, descriptive only).** Section 3 asked for coverage "by MIDAS listing exchange", but the MIDAS files carry no listing exchange. It is taken instead from FINRA's pilot change log already on disk, `data/tick_size_pilot/TSPilotChanges.txt` (`Listing_Exchange` codes as in that file: N, Q, A, V): for each kept stock, the row for the same normalized ticker with the latest `Posting_Date` on or before the window's last day; if none, that ticker's earliest row; if the ticker is absent, "unknown". This labels the coverage and match-rate tables only; it enters no feature, sample rule or model.

**A6. Venue-coverage notes from the README (no change to handling; Section 4 stands).** Through April 2017 NYSE and Amex are level-book feeds: Cancels, LitTrades-based cancel-to-trade and the odd-lot metrics exclude those two venues, and their hidden trades are inferred as SIP minus direct feed. MIDAS switched to the NYSE Integrated Feed on 1 May 2017 (outside the primary window, which ends 30 Apr 2017), and from 9 Apr 2018 NYSE reports all events for all symbols, so in the reversal window NYSE is inside every metric. M feature levels are therefore not comparable between the 2016–17 and 2018–19 windows for NYSE-traded stocks; each window is classified separately (G2 vs G3 within window), so this does not create a G2/G3 difference, and no cross-window comparison of M levels is made.

**A7. Points Section 3 left open, fixed now.** (a) Stock-level M features use every MIDAS row of the stock's normalized ticker dated inside the window. (b) Stock-day match rate = Yahoo trading days in the window (kept stocks) that have a MIDAS row with the same normalized ticker and date, divided by those Yahoo trading days. (c) Kept stocks with no MIDAS match stay in the main sample with all six M features imputed by the training-set median (original Idea A rule); they are excluded only in the sensitivity run. (d) If the all-six-present subsample equals the full sample in a window, the sensitivity run for that window is identical to the main run and is reported as such.

**A8. Reproduction check, made operational.** Before any M model is fitted, P and O are re-fitted in all three windows and compared with `results/idea_a_classifier.json`: sample (n, kept by group, attrition lists), selected model, boosting parameters, split sizes, validation and test AUROC, the four permutation outputs, and the O − P bootstrap estimate, CI and p. "Exactly" means identical discrete outputs and floats equal to within 1e-12 (the largest absolute difference and whether all floats are bit-identical are both reported). If the check fails the script stops before fitting M and the run is reported as failed.

**A9. No-network guard.** `idea_a_classifier.build` would download any Yahoo ticker missing from the cache. The script installs a stub in place of `yfinance` that raises an error if a download is attempted, so the run either uses the cached files only or stops; `idea_a_classifier.py` itself is not edited.

**A10. Interpretation rule for the reversal window (added; Section 6 otherwise unchanged).** The trade-at rule ended with the pilot (last pilot day 28 Sep 2018), so M should be at chance in the reversal window (inside its permutation band), as O was in Idea A (0.483). If M separates G3 from G2 in the primary window and not in the reversal or placebo windows, that pattern is consistent with the separation coming from the rule in force. If M is above its band in the reversal window (permutation p < 0.05), it is reported as a concern (sample imbalance, chance across tests, or a lasting difference), not explained away. The "separates" criterion stays as in Section 6: permutation p < 0.05 for M and the M − P bootstrap CI above 0, primary window. All tiers, windows and differences are reported whatever their sign; with 12 main level tests (4 sets × 3 windows) some nominal rejections are expected by chance and no multiplicity correction was pre-specified.

## 8. Correction after the first run (19 Dec 2026): date-parsing error. Written AFTER first-run results were seen, BEFORE the corrected results were computed

**What happened.** The first full run of `midas_classifier.py` read the `Date` column as text and accepted only 8-digit strings. The three 2016 files (2016 Q2, Q3, Q4) write the date as `YYYYMMDD.0` (e.g. `20160401.0`); the 2017–2019 files write `YYYYMMDD`. Every date in the three 2016 files therefore failed to parse (unparsed rows: 338,183, 338,099 and 331,875, i.e. all of them; recorded in the first-run JSON). Consequences in the first run: (i) **placebo window: zero MIDAS matches**, so all six M features were imputed for every stock and the reported placebo M AUROC of 0.5000 was an artefact, not a test; (ii) **primary window: Nov–Dec 2016 MIDAS days were dropped**, so M features were means over Jan–Apr 2017 only (stock-day match rate 0.58 instead of the expected ~0.88); (iii) reversal window: unaffected (both files use 8 digits). P and O are unaffected (they use no MIDAS data); their reproduction check passed bit-identically.

**Results had been seen when this correction was written.** The first run reported, primary window: M 0.7181 (permutation p 0.0020), P∪M 0.7751 (p 0.0010), M − P +0.3178 [+0.1593, +0.4738], O − M +0.2173 [+0.1046, +0.3409], (P∪M) − P +0.3748 [+0.2147, +0.5239]; primary sensitivity (n = 312): P 0.6566 (p 0.0180), O 0.9808, M 0.7515 (p 0.0250), M − P +0.0949 [−0.0927, +0.2702]; reversal: M 0.4467 (p 0.8651). These first-run numbers are kept, in full, in `results/midas_classifier.json` under `first_run_with_date_parsing_error` and are listed in the summary; they are superseded for the primary and placebo windows because they do not use the window fixed in the plan.

**The correction (one change, to parsing only).** A `Date` entry is read as `YYYYMMDD` when, after stripping blanks, it is 8 digits optionally followed by `.0` (regex `\d{8}(\.0+)?`); the first 8 characters are the date. Any other entry is unparsed; the script now stops if any row of any file is unparsed, and records the format per file. The reason is that the plan fixes the windows (Section 1, A2) and the first run did not use them; the correction is dictated by the file format, not by any result. It was identified from the zero placebo match and the "mixed" date-format flag, not from the size or sign of an AUROC.

**Nothing else changes**: features, matching rule, ticker normalization, sample, split, seed, models, permutation and bootstrap counts, comparisons, sensitivity run and interpretation rules are as in Sections 2–7. Two reporting safeguards are added: if a window has zero MIDAS-matched stocks, the summary says M was NOT TESTED there instead of "at chance"; and the summary lists the first-run numbers next to the corrected ones. The 41–43 kept stocks without any MIDAS row in the primary and reversal windows (limited partnerships and foreign issuers, e.g. AB, CG, IMAX; checked absent from the MIDAS ticker list) are a property of the MIDAS files, not of the parsing; they stay in the main sample with imputed M features, as fixed in A7(c).
