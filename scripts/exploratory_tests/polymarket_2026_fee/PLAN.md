# Polymarket fee change of 20 November 2026: analysis plan

EXPLORATORY, with a frozen plan. Not registered, and nothing is written under thesis/checks/prereg. Every planned estimate is reported whatever its sign.

## What was seen before the freeze
- By the scout (samples/NOTES.md, CANDIDATES.md): about 45 on-chain receipts read for the fee paid, some from December 2026; market lists (fee type, market counts) for a few November and December days.
  The scout also disclosed glimpses of other tests' outcomes (CSI 300 member ranking on 7 Sep 2015 and 20 Mar 2023, three Base blocks' transaction counts; the TWSE file of 3 May 2018 was not opened). None concerns Polymarket.
- By me: all PRE-event data described below (metadata, trades of sampled markets and wallets up to 16 November 2026). No market list, volume or trade dated after 20 November was requested; collect.py and meta.py refuse such windows until FREEZE.txt exists.
- While reading pre-event metadata I saw daily market volumes, and among them that weather volume was about 2 million dollars a day both in and out of the October fee holiday (below). That is an outcome for the secondary holiday test, not for the main test.
- An earlier test in the paper on this venue (fee introduction, January and March 2026) was a weak null.

## The change (verified)
Taker fee = shares x coefficient x p(1-p); makers pay nothing. New coefficients from 20 November 2026, 23:59 UTC (changelog), announced 16 November. Old table: page archived 12 November. The feeSchedule field of the market list is overwritten and is NOT used.

| Category (code) | Old | New | Change (0.01) |
|---|---|---|---|
| Crypto except BTC 5/15-minute (ALT) | 0.07 | 0.01 | -6 |
| BTC 5- and 15-minute (BTCFAST) | 0.07 | 0.05 | -2 |
| Weather, Culture, Economics | 0.05 | 0.01 | -4 |
| Mentions | 0.04 | 0.01 | -3 |
| Finance, Tech | 0.04 | 0.05 | +1 |
| Sports; Geopolitics | 0.05; 0 | 0.05; 0 | 0 |

I re-read the coefficient on chain for pre-event trades (rates.py): 9-15 November agrees with the old table in every category with a usable trade (none for Tech; one receipt in crypto gave 0.118, a parsing artefact of multi-fill transactions).
Politics and elections are left out everywhere (election of 3 November). Football and NBA are left out of Sports, because they had fee holidays in September and October. "Other" is left out (few markets).

Found while preparing: a fee holiday that the changelog does not list. In markets of about 19 October to 31 October the coefficient was 0 in Weather, Culture, Economics, Mentions, Finance and Tech, and unchanged in crypto (0.07) and other sports (0.05); on-chain receipts of 26-28 October confirm it.
So the window 24 October - 2 November cannot serve as a placebo. It gives two secondary tests (below).

## Theory and predicted sign
Main Theorem A(ii): a strategy billed alone stays at zero if and only if its unit profit is at most the charge at the margin. A cut of the charge from t to t' frees units with unit profit between t' and t; a rise locks units between them.
Main Theorem C(i) (thm:rule) uses the same slope condition; it says nothing on category volume. Theorem B (netting) is not tested: a taker fee is charged fill by fill, and no netting inside a firm is seen.
Predictions, per category: participation of low-margin wallets RISES where the coefficient falls and FALLS where it rises. So the slope of participation on the size of the cut is POSITIVE.
Ordinary cost sensitivity predicts the same sign for every one of these outcomes, including a stronger response of low-margin wallets. THE TEST CANNOT SEPARATE THE THEORY FROM ORDINARY COST SENSITIVITY. Two signs in one event only exclude a shock common to all categories. A result in the predicted direction would be consistent with the theory and no more.

## Rebates changed at the same moment
- Taker rebates (share of the own fee): 3/8/18/32/44/50% became 0/0/10/25/40/50% (60% above 75 million). The net fee is the coefficient times (1 - share), so for a wallet of given tier the proportional change caused by the rebate is the same in every fee-paying category and drops out of the comparison in logs, though not exactly in levels.
  Wallets with 30-day weighted volume under $2,000 had no rebate before and have none after: for them the net fee is the gross fee. The primary estimate is repeated on them (three times their 10-day weighted volume, old category weights, under $2,000). One-time level-up bonuses ended; not modelled.
- Maker rebates: 15-25% of category fees became 0-15% of the new, smaller fees. Maker income per dollar therefore falls most where the taker fee was cut. This can widen spreads there and works AGAINST the prediction. The reduced-form estimate is of the whole package. A spread proxy from trades is reported to show it.

## Windows (UTC, 10 days from a Saturday to a Monday)
Before: 7-16 November. After: 21-30 November. The pair is 14 days apart, so weekdays match. The after window ends before 1 December, 19:00 UTC, when new crypto, finance and weather markets moved to a new contract system. 17-20 November is dropped (announced, not in force).
Placebo pairs, same shape, first window starting 25 July, 1, 8, 15, 22, 29 August, 5, 12, 19, 26 September. They start after the sports fee change of 10 July and the World Cup final and end before the October holiday. Known noise in them: crypto taker delay changed on 17 August and 4 September.
Thanksgiving (26 November) is in the after window and in no placebo.

## Sample
1. Metadata of all closed markets by scheduled end date. Category from fee type, slug and tags (cats.py).
2. Frame: in each first window and category, markets with recorded volume, in the order of a hash, 40 at a time until 700 distinct taker wallets or 240 markets; the latest 1,000 taker trades of each.
3. From each category's frame wallets the first 250 by hash: about 2,300 wallets a pair. All their taker trades on the whole venue in both windows (at most 10,000 per window). Wallets cut off by this cap in the first window are dropped (counted). Wallets are not persons.
Data: Gamma API and Data API v2, public, no key.

## Classes, from the FIRST window only
Gross unit profit e = sum size x side x (final value - price) / sum of dollars, over trades in markets of the ten categories resolved within 3 days of the window's end. Fee cost f = the old fee those trades paid per dollar. LOW-MARGIN: e < f. Needs 10 such trades in 3 markets; other wallets are unclassified.

## Outcome and estimator
For low-margin wallets and category c in a pair: continuation = share of wallets with a taker trade in c before that have one after; entry = share of wallets without one before that have one after.
Index y_c = average of the two log odds (0.5 added to each count). A category needs 20 wallets active before.
b = weighted regression slope over categories of y_c on the cut of the coefficient (in 0.01), with a constant. Weights: inverse variance of y_c over placebo pairs after removing category and pair means, floored; frozen in design.json.
ESTIMATE = b in the real pair minus the mean b of the 10 placebo pairs. A shock common to all categories drops out through the constant, a stable category trend through the placebo mean.
STANDARD ERROR = standard deviation of the 10 placebo slopes x sqrt(1 + 1/5), since only 5 pairs do not overlap; t with 4 degrees of freedom; if a bootstrap over wallets (500 draws) gives a larger error, that one is used. A rank p-value against the placebos is also given (its minimum is 1/11).

## Secondary (none changes the verdict)
Continuation only; entry only (the closest to "dormant strategies enter"); all wallets; other classified wallets; low-margin minus other; no-rebate wallets; cut categories and raised categories each against Sports and Geopolitics; other crypto against BTC 5/15-minute (same product, cut of 6 against 2);
dollars traded by the sampled wallets (99th percentile cap, log change); spread proxy; leave out one category at a time; placebo contrast Geopolitics against Sports (no change in either).
October holiday: fees removed (10-19 October to 24 October-2 November; dose 5 for Weather, Culture, Economics, 4 for Mentions, Finance, Tech) and restored (24 October-2 November to 7-16 November). Same estimator, weights and errors. The last day or two of these windows are mixed. Because the holiday ended about 1 November, the main "before" window starts only a week after fees came back.
Volume of the market list is not used: it is missing for 40-75% of small crypto and sports markets, some of which traded.
No correction for multiple tests; only the primary estimate gives the verdict.

## Verdict (fixed)
- Pre-trend check: linear trend of the 10 placebo slopes over time. If p < 0.05: UNINFORMATIVE.
- SUPPORTS: 95% interval of the primary estimate above 0, and the raised categories do not show a rise significant at 5% against the zero-change ones (else UNINFORMATIVE).
- AGAINST: 95% interval below 0.
- NULL: interval contains 0 and the minimum detectable effect (80% power) is at most 0.05 log odds per 0.01 of coefficient, that is 0.30 for the crypto cut of 0.06 (continuation from 50% to 57%). This bound is a judgment made before the data; the theory gives no magnitude, as the density of unit profits near the fee is not known.
- Otherwise UNINFORMATIVE.

## Precision, from pre-event data only (design.json, precision.py)
- The 10 placebo slopes have standard deviation 0.0316 per 0.01 of coefficient; the error is 0.0346 and the MINIMUM DETECTABLE EFFECT is 0.129 (80% power, 5% two-sided, t with 4 degrees of freedom).
  For the crypto cut of 0.06 that is 0.77 log odds: continuation from 50% to 68%. Only a large response can be seen.
- So the verdict NULL cannot be reached, by the 0.05 bound above. The possible verdicts are SUPPORTS, AGAINST and UNINFORMATIVE. The bound was written before this number was known and is not changed.
- Four times as many wallets would lower the detectable effect only to about 0.11: most of the noise is shocks to categories. The sample is therefore not enlarged.
- Raised categories against zero-change ones: detectable effect 0.89 log odds for a rise of 0.01. That arm has almost no power, and the negative side of the prediction is in effect untested by the November change. The end of the October holiday (rises of 0.04-0.05) tests it better, though next to the election.
- Pre-trend check: p = 0.83 for a linear trend in the placebo slopes, so that condition is already met.
- Reliability of unit profit (split half, Spearman-Brown): 0.09 to 0.27. The low-margin class is noisy, so differences between classes are attenuated.
- Size ordinary cost sensitivity would give (illustration, assumed numbers): at p = 0.5 the crypto fee falls from 3.5% to 0.5% of the stake. With other costs of 1.5%, total cost falls by 0.92 in logs. If log odds of participation move one for one with log cost, the slope is 0.15 per 0.01, just detectable; at half that response it is not.

## Order of work after the freeze
meta.py 2026-11-21; collect.py index; collect.py frame 2026-11-21; collect.py wallets 2026-11-07 2026-11-21 250; lookup.py; analyze.py final (once). rates.py post only checks the coefficient on chain.
