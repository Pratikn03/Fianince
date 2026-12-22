# PLAN: close-today fee changes on Chinese futures (EXPLORATORY, not registered)
Written 22 December 2026, before any trading outcome for the event sample was downloaded. The hashes are in FREEZE.txt.

## Question and predicted sign
The close-today fee is charged on each lot opened and closed the same day, so it is a gross charge on round trips. Main Theorem A(ii) and
the rule (Theorem "The rule", condition 2) say that a per-unit charge keeps out strategies whose unit profit is below it. A rise should
therefore push low-margin round trips out, and a cut should let them in: volume relative to open interest falls after a rise and rises
after a cut. **Predicted sign of the slope on the log fee: negative.**

**What this cannot show.** Ordinary cost sensitivity (any downward-sloping demand for trading) predicts the same sign, for rises, for cuts
and across members. The theory gives no size without the distribution of unit profits. The test cannot separate the theory from ordinary cost
sensitivity, cannot see the kink, and cannot see netting inside a firm (Theorem B) or by billing base (Theorem C). A supporting
result would be "consistent with", nothing more. A clear positive slope would count against both.

## Data
Zhengzhou Commodity Exchange, daily public files: settlement parameters (fees, margins, limits), quotes (volume, open interest), member rankings.
Fees: 2 January 2018 to 18 December 2026, all trading days (2,175 files). They were read before the freeze because they define the treatment.
CFFEX (secondary): monthly history files.

## Outcomes already seen (disclosure)
- The scout saw the CSI 300 member rankings of 7 September 2015 (very large fall in volume) and 20 March 2023 (top rows). Both dates are left
  out of every estimate here. 26 August 2015 is left out too, because the 7 September change falls inside its window.
- The scout opened one Zhengzhou ranking file, 10 May 2023; I looked at a few rows of it to write the parser. It lies in the pre-window of one episode.
- For noise only: Zhengzhou quotes of 2017 and CFFEX files of 2016, both before the first event used.
- General knowledge: it is widely known that index-futures volume collapsed in September 2015. No outcome for the Zhengzhou episodes is known to me.

## Episodes (fixed by events.py from fees alone; episodes.csv, legs.csv)
Unit: product x day t on which the close-today fee of at least one contract changes. x = log change of (opening fee + close-today fee), mean over treated legs.
- Treated legs: fee changed on day t, no other fee change in days -12..+10, fee quoted in the same unit, delivery month starts after day +10.
- Controls: other delivery months of the same product with no fee change in days -12..+10, same delivery rule.
- Dropped: windows outside the data (4), legs changed again (46), rises and cuts mixed or no change in the sum (14). Of 168 product-days, 104 remain; 75 have controls.
- **Primary sample ("clean")**: with controls, and margin and price limit moved by less than 10% for treated relative to control legs
  from day -4 to +10. 50 episodes: 36 rises, 14 cuts.
- **Calendar-scheduled cuts**: on the first trading day of a month, where the product makes the same change at the same distance to delivery on the
  first trading day of at least two other months. Found from fees alone: 11 cuts in 2021, methanol 8 and glass 3. They do not react to current trading.
- Liquidity (pre-window only): a leg needs mean volume >= 100 lots and mean open interest >= 100 lots in days -13..-4. The sample can shrink.

## Outcome and windows (trading days)
y = log(volume + 1) - log(previous day's open interest + 1). Post = +1..+10. Pre = -13..-4. Days -3..0 are left out (announcement,
night session). At least 8 days in each window. D = change of y, treated minus control legs, equal weights.

## Primary estimate
OLS of D on x with an intercept, over the clean episodes with controls. The intercept takes out any drift common to treated contracts (life cycle).
Clusters by product and by month; we report the one with the larger p. p is the larger of that p and a permutation p (4,999 shuffles of x).

## Checks fixed now
1. Pre-trend: same regression with D from days -23..-14 to -13..-4. Exchanges raise fees when trading is hot, so this is the main threat.
2. Matched bursts: control = the 5 nearest contracts of OTHER products with no fee change, matched before the event on the level of y, its
   earlier change (the burst), open interest, volume and time to delivery. This handles fall-back after a burst and volume moving to sister months.
3. Cuts alone; rises alone; scheduled cuts alone (mean D, predicted positive).
4. Placebo: dates 30 trading days earlier, for legs without a fee change around that date.
5. Reported, not decisive: pre-trend as covariate, all 75 episodes, margin covariate, close-today fee only, log volume, log open interest, 5-day path.

## Verdict (frozen; coded in analyze.py)
- UNINFORMATIVE if the pre-trend has p < 0.10, whatever the estimate.
- SUPPORTS if slope < 0 with p < 0.05, AND the matched slope is negative with p < 0.10, AND the mean D of cuts is positive. If the first holds and another fails: UNINFORMATIVE.
- AGAINST if slope > 0 with p < 0.05.
- NULL if p >= 0.05 and the 95% interval lies above -0.25. Otherwise UNINFORMATIVE.
The effect of interest, -0.25, is an assumption: a volume elasticity to total trading cost of -1 with the fee a quarter of that cost. It is not derived from the theory.

## Power (2017 only, before the sample; mde.json)
SD of D across 443 placebo product-dates: 0.576. With the actual x values, the slope detectable with 80% power is -0.28 (design effect 1.24). This
is slightly above the effect of interest, so a miss may well be uninformative. If fewer episodes pass the liquidity rule, it is worse.

## Secondary 1: members (members.py)
Clean episodes, most traded treated leg. For members in the top 20 by volume, T = log(volume / (long + short)) in days -18..-14, demeaned within
episode, in SD. dy = log change of the member's volume from days -8..-4 to +1..+5. Days outside the top 20 are set to the 20th value.
Regress dy, demeaned within episode, on T and (x - mean x) x T. **Predicted sign of the interaction: negative.** Same regression on days -18..-14 to -8..-4 is
the placebo. Larger p of product and episode clusters. Members are brokers with many clients, not billing units. Not part of the verdict.

## Secondary 2: index futures (cffex.py), descriptive
Cuts of 17 Feb 2017, 18 Sep 2017, 3 Dec 2018 and 22 Apr 2019. log(volume / previous open interest), mean of IF, IH, IC minus mean of T, TF, days -23..-4
to +1..+20. Slope through the origin on x. Errors from 201 overlapping placebo windows in 2016. Detectable slope: 0.82, so only a very large effect shows.
Margins may have changed on the same dates. Predicted sign: negative slope (volume rises). Not part of the verdict.

## Multiple tests
One primary slope decides. Everything else is reported without correction and labelled secondary.
