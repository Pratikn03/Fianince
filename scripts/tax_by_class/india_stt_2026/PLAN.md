# India, securities transaction tax on futures, 1 April 2026: frozen analysis plan
Status: exploratory test with a frozen plan. NOT a registered test.

## 0. Known before freezing
- Read before freezing: NSE class volumes up to 30 Jan 2026 only (india_design.py, india_grid.py; both refuse later files). Files up to
  18 Dec 2026 have been downloaded unread. One file of 11 Feb 2026 was printed to check the format (before the rule date).
- The author has seen no report on trading after 1 April 2026. News searches were limited to the rule and to other rule changes.
- The window length and the absence of a gap were chosen on placebo precision (india_grid.py), not on event outcomes.

## 1. Rule (verified)
Tax on the SALE of a future rises from 0.02% to 0.05% of traded price; on the sale of an option from 0.10% to 0.15% of the PREMIUM;
exercised options 0.125% to 0.15% of intrinsic value. Equity rates unchanged. Trades on or after 1 April 2026. Announced 1 Feb 2026.
Sources: NSE circular NSE/FATAX/73524 of 31 March 2026 (nsearchives.nseindia.com/content/circulars/FATAX73524.pdf); Finance Bill 2026
clause 143 and memorandum (indiabudget.gov.in). Copies and hashes kept with the raw data.
The tax is charged per sale on the gross amount, with no offset of purchases: a kink at zero in each trade.

## 2. Prediction and its content
- Class with the smallest profit per unit: PROPRIETARY traders. Fixed from data before the event. SEBI (PR 22/2024): gross profits in FY24 of
  Rs 33,000 crore (proprietary) and 28,000 crore (foreign); all others lost 61,000 crore. Divided by the contracts in the NSE class files
  for Apr 2023-Mar 2024: proprietary Rs 2.9 per contract-side, foreign Rs 24.7, clients and domestic institutions negative (-9.4).
  Caveat: these totals pool futures and options and contracts of different size, and SEBI covers all exchanges.
  Clients lose on average, so "profit per unit below the charge" does not rank them cleanly; the contrast with foreign investors alone is 5.2.
- Taxed most: futures. +3 bp of notional a round trip. Options: +5 bp of the premium, small against option spreads. Options are thus a
  weakly treated control, not an untreated one.
- Predicted sign: proprietary share of futures volume falls relative to its share of options volume (D < 0).
- Reference size, an ASSUMPTION fixed now: round-trip cost before, proprietary 5 bp (tax 2, exchange and stamp 0.5, spread 2.5), others 10 bp.
  Unit elasticity of volume to cost gives log(8/5) - log(13/10) = 0.21. Reference D = -0.20.

## 3. Data
Daily NSE file fao_participant_vol_DDMMYYYY.csv: contracts bought and sold by Client, DII, FII, Pro in index futures, stock futures, index
options, stock options. Class volume = long + short. Unreadable files are listed; days with stock-futures volume below 20% of the
41-day median (special sessions) are dropped. Prices: NSE ind_close_all files (NIFTY 50 close and turnover).

## 4. Primary estimate
y_p,t = log(Pro / (all - Pro)) for product p on day t. D_t = average of (index futures - index options) and (stock futures - stock options).
Estimate = mean D over Apr-Jun 2026 minus mean D over Jan-Mar 2026. The post window ends before 1 July 2026 (see 7).
Inference from placebo dates: the same statistic at every month start whose six-month window contains no tax change and ends by Jan 2026
(139 windows, 26 non-overlapping). SE = placebo SD x sqrt(1 + 1/26); interval from t with 25 d.f. Also the rank p-value.
Precision, computed from pre-event data only: SE 0.076, 95% half-width 0.157, minimum detectable effect (80% power) 0.223. This is slightly
ABOVE the reference size: power against the reference is about 70%.
Self-test: 20 log points injected into a placebo window are recovered exactly.

## 5. Verdict rule
C1: Jan-Mar 2026 against Oct-Dec 2025 not significant (same inference). C2: index leg and stock leg both have the predicted sign.
C3: the futures part alone (without options) has the predicted sign.
Significant = 95% interval excludes 0 and rank p < 0.05.
- SUPPORTS: significant, D < 0, C1-C3 hold.
- AGAINST: significant with D > 0 and C1 holds; OR not significant and the interval excludes the reference size and anything larger
  (lower end above -0.20). The second kind is reported as "against an effect of the reference size", not as proof of no effect.
- UNINFORMATIVE: everything else.

## 6. Prices only (P4)
Same windows, same placebo inference, for NIFTY 50: mean daily return, log mean absolute return, log cash turnover; and for total futures
contracts (all classes). If the class estimate is significant and none of the four is, that is consistent with P4. If aggregates also move,
aggregates suffice here. If the class estimate is not significant, P4 is not tested.

## 7. Threats
- Futures tax and options tax rise together; the control is also treated.
- Bank-lending rules for brokers' own trading (Reserve Bank, 13 Feb 2026) were due on 1 April and were deferred on 30 March to 1 July 2026.
  Anticipation may lower proprietary volume in all products. Hence the post window ends in June. Options difference this out only in part.
- War-related volatility in March 2026 lies in the pre window. Robustness: pre window Nov 2025-Jan 2026, which also precedes the announcement.
- NSE only: moves to BSE are not seen. Class labels are the broker's; relabelling between Client and Pro cannot be seen.
- Contracts are not notional; lot changes affect a share only through product mix.
- Totals by class show a class trading less, not a strategy going dormant. A fall is also what ordinary cost sensitivity gives.
  A pass would be consistent with P1; it would not identify the kink.

## 8. Secondary (no weight in the verdict)
Legs separately; futures and options parts; Pro against FII; one-month window; pre-announcement window; total volumes; dose-response
over the futures-tax changes of June 2013, April 2023, October 2024 and April 2026 (inverse-variance slope through zero).

## 9. Code
../india_core.py, ../india_run.py; second implementation ../india_second.py (standard library, from raw files), tolerance 1e-6.
Deviations go to AMENDMENTS.md when they happen, saying whether outcomes had been seen.
