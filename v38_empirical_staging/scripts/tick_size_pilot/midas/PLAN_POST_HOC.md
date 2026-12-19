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
