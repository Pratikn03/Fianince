# India, securities transaction tax on futures, 1 June 2013: frozen analysis plan
Status: exploratory test with a frozen plan. NOT a registered test. Same design as ../india_stt_2026/PLAN.md, opposite sign.

## 0. Known before freezing
No estimate for windows containing June 2013 has been computed. Files of all dates were read by the placebo script, which skips every window that
contains a tax change but uses windows starting from June 2013 on. The file of 15 April 2013 was printed to check the format.
It is widely reported that Indian futures and options volume grew over 2013-14; no class result is known to the author.

## 1. Rule (verified)
Tax on the sale of a future falls from 0.017% to 0.010% of traded price on 1 June 2013. Options (0.017% of premium), equity delivery (0.1%) and
equity intraday (0.025%) unchanged; only units of equity funds also fell. Announced 28 Feb 2013.
Source: NSE circular NSE/FATAX/23500 of 24 May 2013 (nsearchives.nseindia.com/content/circulars/FATAX23500.pdf).
This is the cleanest event found: one product changes, the other products stay.

## 2. Prediction
Lowest profit per unit: PROPRIETARY traders. No profit data by class exist for 2013; the ranking is taken from FY24 (see the 2026 plan), eleven
years later. This is an assumption. Predicted sign: proprietary share of futures rises relative to options, D > 0.
Reference size (assumption, same cost bases): log(4.8/4.1) - log(9.8/9.1) = 0.08. Reference D = +0.08.

## 3. Data, estimate, inference
As in the 2026 plan. Pre Mar-May 2013, post Jun-Aug 2013. SE from the 139 placebo windows: 0.076; half-width 0.157; minimum detectable effect 0.223,
almost three times the reference. THE TEST CAN ONLY FIND AN EFFECT MUCH LARGER THAN PREDICTED; UNINFORMATIVE is the likely result.
It is run because its result enters the dose-response, and because the sign prediction is opposite.

## 4. Verdict rule
As in the 2026 plan with the sign reversed: SUPPORTS if significant, D > 0, C1-C3; AGAINST if significant with D < 0 and C1, or if not
significant and the interval's upper end is below +0.08; else UNINFORMATIVE. C1: Mar-May 2013 against Dec 2012-Feb 2013.

## 5. Prices only (P4)
As in the 2026 plan.

## 6. Threats
Commodity transaction tax from 1 July 2013 may push traders to equity derivatives. Rupee crisis and Reserve Bank tightening from mid-July 2013
raise volatility and may move foreign and proprietary flow. Placebo SE comes from later, calmer and larger markets as well.

## 7. Secondary (no weight)
As in the 2026 plan, plus a second control: the proprietary share of cash-equity turnover (NSE category files, 2012-2016, "PRO-TRADES"), whose
tax did not change. One-month window (June against May 2013) ends before the July events.

## 8. Code
As in the 2026 plan.
