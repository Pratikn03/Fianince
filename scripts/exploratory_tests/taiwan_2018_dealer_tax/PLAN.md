# Taiwan, 28 April 2018: day-trade tax halved for securities firms' own trades. Frozen plan
Status: EXPLORATORY. Not a registered test; nothing here belongs to thesis/checks/prereg.
Hard limit: no Taiwan market data dated after 2018-12-28 (asserted in download_t86.py and analyze.py).
"Pre-event" means dated on or before 27 April 2018. The hashes in FREEZE.txt are taken before any by-class-and-stock file dated later is requested.

## 0. What was already known or glimpsed
- Scout: one by-class-and-stock file dated 3 May 2018 was downloaded and not looked at (scout_tests/twse/T86_20180503.csv). I did not open it.
- NOT BLIND on dealer volume. The project's earlier test of the April 2017 cut (scripts/tax_by_class/taiwan_2017/run.py) already downloaded the
  aggregate by-class report (BFI82U) to 28 Dec 2018 and computed a step in dealers' share of turnover at 28 April 2018. I know this from its plan and
  code; I have not read its results. Dealer volume is therefore secondary here and has no weight in the verdict.
- That earlier test did not compute the primary outcome below: its files hold no by-stock data by class after 2016. I did not open its results.
- Pre-event data of 1 Dec 2014-27 Apr 2018 were studied freely to write this plan (design.json).
- Rule searches were limited to texts of rules; an official evaluation report of the tax cut turned up in search results and was not opened.

## 1. Rule, from primary sources
- Securities Transaction Tax Act, Article 2-2 (law.moj.gov.tw, pcode G0340078): same account, same day, same kind and quantity of a listed share, bought
  and sold: the sale is taxed at 0.15% instead of 0.30%. For customers from 28 April 2017; for securities firms' own trades from 28 April 2018.
  Presidential order 27 April 2018. Cabinet approved the bill 1 February 2018; the Legislature passed it 13 April 2018 (central bank diary).
- First session under the lower rate: Monday 30 April 2018.
- Dealers could day-trade shares before, at 0.30% (cabinet statement of 1 February 2018; TWSE day-trading page). How much they did is not published there.
- What else changed for dealers near the date. TWSE history page: 14 May, information system for securities lending; 16 May, an exemption for professional
  institutions (the entry was read in truncated form); 28 May, futures warrants (first listed 31 May and 1 June), which concern warrant hedging, a different
  account; regulator's briefings of June and December 2018: whistle-blower and information-security rules (30 May), exchange-traded notes (28 June).
  The Regulations Governing Securities Firms were amended on 5 December 2017 (Articles 13, 14, 19, 19-3 and others; content not read) and not again in 2018
  in the listing consulted. That date is before the primary pre-window. No other change to dealers' own trading of shares in April-May 2018 was found.
  The search was not exhaustive. The corporate income tax rise and dividend tax reform of 2018 are from general knowledge and were not checked.
- The 0.1% rate for warrant hedging was added only in 2023 and does not matter here.

## 2. Hypothesis and sign
Under a charge that is proportional to gross trade, strategies whose unit margin is below the charge stay dormant (deadband: Theorem mf_clarke_char and
Main Theorem A(ii); condition (2) of thm:rule and Main Theorem C(i)). Halving the tax on same-day round trips lowers the deadband from 30 to
15 bp per round trip, only for dealers. Dormant round-trip strategies with margins in between should enter.
Prediction: the share of dealers' own trading that is matched within stock and day RISES (POSITIVE sign). The theory gives no size.
The step from theorem to market is loose. The theorems say that some population in a rich class has a strategy that a lower kink wakes, not that this market has one.
They are for convex fees on a unit's net flow, with price-taking units; the tax is on sales, and the lower rate is for matched quantity within a day. So a null or
a fall would weaken the claim that the mechanism matters here, and would not refute a theorem. Main Theorem B (netting inside a firm) is not touched.
ORDINARY COST SENSITIVITY PREDICTS THE SAME SIGN. If a lower price of round trips simply raises their quantity, the matched share rises too. This test cannot
separate the theory from it, does not identify a kink, and says nothing about netting inside a firm. A pass would be "consistent with", no more.

## 3. Data, groups, outcome
- TWSE report T86, daily, shares bought and sold by stock for: dealers' own account (treated), dealers' hedging account, foreign investors, trusts.
- Ordinary listed shares only: four-digit codes not starting 0 or 91. Funds (codes starting 00; tax 0.1%, not changed) are a separate placebo group.
- For class c in window W: M = sum over days and stocks of 2 min(buys, sells) / sum of (buys + sells), in shares.
- PRIMARY: change in log M of dealers' own account, the 60 sessions from 30 April 2018 against the 60 sessions up to 27 April 2018.
- Comparison group: foreign investors, whose rate did not change at this date (a foreign customer's day trades had the lower rate since 2017). Foreign includes foreign
  dealers, added back where the report splits them out, so its definition is constant.
- M is a proxy. It mixes one firm's round trips with one firm buying while another sells. If firms trade the same stock independently, it also rises
  with volume. Tax is billed per firm account; the public record has only the class.
- Why the plain dealer change is primary and not dealers minus foreigners: scout's choice, and slightly more precise before the event (RMS 0.081 against 0.084).

## 4. Inference
- Standard error = the larger of (a) RMS of the same 60/60 step at 143 placebo positions, one every 5 sessions, all windows pre-event, and (b) Newey-West with 10
  lags on daily influence values in the two event windows. (a) is 0.0813.
- t with 6 degrees of freedom: six non-overlapping pairs of windows fit in the 833 pre-event sessions. Rank p against the placebo steps.
  The placebos overlap, so both p-values are approximate.
- Detectable effect at 80% power, from pre-event data only: 0.27 log points (3.35 x 0.0813); 95% half-width 0.20. This is worse than the scout's 0.20, which used
  data to 2016, normal quantiles and an RMS of 0.070. For the pre-window level of 0.377, 0.27 log points is a rise to about 0.49.
- Precision of others (RMS, 60/60): dealers minus foreigners 0.084; foreigners 0.035; hedging account 0.098; funds 0.124;
  dealers' over foreigners' traded value 0.134 (detectable about 0.45: secondary only).

## 5. Verdict (fixed)
Significant = 95% interval excludes 0 AND rank p < 0.05.
C1 pre-trend: the step 60 sessions before the event (60/60) has a 95% interval that includes 0. Known already: -0.018, holds.
C2: dealers minus foreigners has the same sign and at least half the size of the primary.
C3: with 120/120 sessions the change has the same sign.
Reference size R = 0.274: the log change in M if dealers' matched volume responded half as much, in logs, as customers' day trading did in 2017 (0.97, scouting
note) and unmatched volume stayed put.
- SUPPORTS: significant, positive, C1-C3 hold.
- AGAINST: significant, negative, C1-C3 hold.
- NULL: not significant and the upper end of the interval is below R.
- UNINFORMATIVE: anything else.
A NULL therefore excludes only a response of size R or more. With this precision it needs an estimate below about 0.07.

## 6. Placebos and secondary results (no weight in the verdict)
- Placebo dates, seen before freezing: 28 April 2015 -0.035, 2016 -0.082, 2017 -0.141 (the 2017 date is the customers' cut, from which dealers were excluded).
  All three are negative, so a spring seasonal of the wrong sign is possible; the primary is not adjusted for it.
- Placebo groups at the event: foreigners; dealers' hedging account (its eligibility is unclear, so it is not a clean control); dealers' own trading in funds.
- Dealers minus hedging; shares minus funds; dealers' over foreigners' volume in value and shares; 40 sessions; all sessions to 28 December 2018;
  first 10 sessions skipped; levels by 20 sessions. Many secondary numbers: none is corrected for multiplicity and none can rescue the primary.

## 7. Exclusions
Days whose file has no data or no split between own and hedging account are dropped (none before the event). No stock or day is dropped as an outlier.

## 8. Code
download_t86.py (refuses later dates until the hashes match), analyze.py (run once in full mode). Deviations go to AMENDMENTS.md.
