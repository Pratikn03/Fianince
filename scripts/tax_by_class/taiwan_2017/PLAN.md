# Taiwan, day-trading tax halved, 28 April 2017: frozen analysis plan
Status: exploratory test with a frozen plan. NOT a registered test. Nothing here belongs to thesis/checks/prereg.
Hard limit: no Taiwan market data after 2018-12-28 is requested, opened or computed (asserted in download_twse.py and core.py).
2019-01-02 to 2023-12-29 stays a reserved holdout.

## 0. Known before freezing (this test is not blind)
- Published, read before freezing: day-trading volume and share rose after the cut (Wu and Wang 2020; official statements). So volume is only
  a replication here. The abstract of Wu and Wang also reports that day trades offset in margin accounts fell: some relabelling is known.
- Published, read before freezing: Chen and Lin (working paper, Nov 2025; read through a Chicago Booth Review article), 14,000 day-trading accounts of
  one broker, Nov 2016-Oct 2017. Gross return per dollar was 0.28% before; net return rose by about 0.10% where the tax saving was 0.15%,
  so the gross return fell by roughly 5 bp. THE SIGN OF OUR PRIMARY OUTCOME IS THEREFORE NOT NEWS TO US. What is added: the whole exchange
  instead of one broker, public records, and a verdict rule fixed in advance.
- This project already read 2017-2018 Taiwan data once, for a different forecasting test on net flows by investor class. It did not compute
  day-trading margins, as far as its files show; the files with results of reserved tests were not opened to check.
- Read here before freezing: TWSE files up to 27 April 2017 only (design.py refuses later ones). Later files are being downloaded unread.

## 1. Rule (verified)
- Securities Transaction Tax Act, Article 2-2, version of 26 April 2017 (Ministry of Finance law database, hid=1695): same broker, same
  account, same day, cash purchase and sale of the same kind and QUANTITY of a listed SHARE: sale taxed at 0.15% instead of 0.30%.
- Version of 27 April 2018 (same database, id=330): brokered trades 28 April 2017 to end 2021; dealers' OWN trades only from 28 April 2018.
- Funds (ETFs) and depositary receipts pay 0.1% and were not changed (Article 2; the receipts' and funds' rate is from general knowledge).
- Nearby rules (TWSE history and day-trading pages): eligible list widened 1 June 2015 (with price limits 7% to 10%), 1 Feb 2016,
  15 Nov 2016 (securities-lending names); borrowing-based short-sale ceiling 20% to 30% on 23 Feb 2017; lending system opened wider 31 July 2017.
  No tick or fee change was found; the search was not exhaustive. Cabinet approved the bill in January 2017; passed 11 April 2017.

## 2. Prediction
A proportional charge keeps round trips with unit profit below the charge dormant (thm:kink_reveals, thm:rule; the deadband is per unit). A lower
charge admits trips earning between the new and the old charge, so the average GROSS profit per unit of day trading must FALL.
TWSE publishes the day's matched buy value B and sell value S for each stock (report TWTB4U). The gross unit profit of all day trading is
m = (S - B)/B, the exact base on which the lower rate is billed.
- Sizes. If margins above the charge have a constant hazard, the mean margin falls one for one: -15 bp. Chen and Lin suggest about -5 bp.
- A fact that already strains the premise: before the event the mean margin is only 13.5 bp, below the 30 bp tax alone. As a group day traders
  lose money after tax, so "active means profitable" fails on average. A fall in m would fit the prediction without proving it.
- Named in advance: ordinary shares (taxed group). Among them, by range tercile (mean log(high/low), July-December 2016), the HIGH-range tercile, because its
  measured pre-event margin is the lowest (10.9 bp, against 14.0 and 22.4). The opposite case can be argued (margins scale with
  range, so a fixed cut matters more in low-range stocks). Hence this has no weight in the verdict.

## 3. Primary outcome
m_t = 1e4 (sum S / sum B - 1) over all shares with codes not starting 00 (funds) or 91 (receipts), all stocks pooled by value.
Adjusted for the day's index open-to-close log move, its absolute value, and log(high/low); coefficients from 1 June 2015-27 April 2017 only.
Estimate = mean over the 120 sessions from 28 April 2017 minus mean over the 120 sessions before. Sample starts 1 June 2015 (last price-limit change).
TWSE only; the smaller market (TPEx) is not used: its endpoint refused our request format.
Window chosen on pre-event precision among 40, 60, 80, 120 sessions: only 120 can detect half the cut (7.5 bp).

## 4. Precision (days up to 27 April 2017)
Adjusted m has daily SD 18.6 bp and no autocorrelation (-0.03, -0.03, 0.00, -0.02, 0.05 at lags 1, 2, 5, 10, 20).
Standard error = the LARGEST of (a) Newey-West, 10 lags, whole pre-event sample, (b) Newey-West in the two event windows, (c) SD of placebo steps
(46 dates every 5 sessions, overlapping; only one non-overlapping pair of windows fits, so (c) alone would be weak). Now (a) 2.16, (c) 2.18.
t with 10 d.f. (240 sessions in blocks of 20, less 2): 95% half-width 4.9 bp, detectable effect at 80% power 6.8 bp.
So the design can see half the cut or more; it cannot reliably see the -5 bp suggested by the one-broker study.

## 5. Verdict rule
Significant = 95% interval excludes 0 AND rank p < 0.05 against the placebo steps.
C1: no step at the middle of the pre window (60 against 60 sessions). C2: the fall appears in at least 2 of the 3 range terciles.
C3: the 120 post sessions are also below ALL pre-event sessions since 1 June 2015, with a 95% interval that excludes 0. Reason: a dry run on
pre-event data (event moved to 28 October 2016) showed that the 120 sessions before the cut are 4.3 bp above the 120 before them
(interval -0.0 to 8.6), so part of a fall could be a return to normal.
- SUPPORTS: significant, negative, C1, C2 and C3 hold.
- AGAINST: significant, positive, C1 holds.
- NULL: not significant and the lower end is above -7.5 bp (a fall of half the cut is excluded).
- UNINFORMATIVE: everything else.

## 6. Prices only
Same windows and inference for the index: mean daily return, log range, log absolute return, log total turnover. If the primary is significant and
none of these is, that fits "prices alone may miss it". If not significant, this is not tested.

## 7. Alternative explanations with the same sign, and what separates them
- Ordinary cost sensitivity (marginal trades are the least profitable): same prediction. NOT separable here. A pass does not identify a kink.
- Weaker traders entering or trading worse (Chen and Lin): same sign. Not separable without accounts.
- Relabelling (trips formerly settled through margin accounts, or positions formerly held overnight): could move m either way. Partial check: number of
  shares offset in margin accounts (report MI_MARGN) before and after, against the rise in cash day trades. Overnight positions are not visible.
- Rising market in 2017: removed only as far as index open-to-close moves and range go. Range fell in 2017 (public knowledge); margin
  over range is a robustness row.
- Better liquidity or more competition compresses margins without new low-margin strategies: same sign, not separable.

## 8. Secondary, no weight in the verdict
- Replication: log day-trade value, log day-trade share of turnover.
- Share by range tercile, high minus low: SE about 0.13, detectable about 0.4 log points.
- Implied gross margin of the added volume = change in gross profit / change in value (unadjusted, descriptive).
- Dealers: own-account share of turnover should rise at the 28 April 2018 step and not at the 28 April 2017 step. m at the 2018 step.
  Precision for the dealers' share (1.3% of turnover): SE about 0.06, detectable about 0.19 log points.
  Dealer trades are part of the published day-trade totals as far as the rules say; the report does not state it.
- Exempt group: log day-trade value in funds and receipts, and taxed minus exempt.
- Robustness of the primary: unadjusted; 40, 60, 80 sessions; stocks listed before 15 Nov 2016; equal weights; without the ten largest
  each day; margin over index range; without April 2017.

## 9. Code
download_twse.py, core.py, design.py, run.py; second implementation second.py (standard library, raw files), tolerance 1e-6 bp.
Deviations go to AMENDMENTS.md, saying whether outcomes had been seen.
