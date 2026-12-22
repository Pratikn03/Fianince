# Taker-fee introduction on Polymarket and the deadband prediction: analysis plan

Exploratory, with a frozen plan. Not a registered test. Every planned estimate is reported whatever its sign.

## What was seen before this plan was frozen
- Documentation, archived documentation and market metadata (creation times, fee flags).
- Format check on trades of 3 Solana markets (Solana is excluded from the sample), including the on-chain
  receipts of 3 of those trades.
- Row counts and download times only, for 13 BTC/ETH markets on 6-7 January and 6 March 2026, which lie in
  the gaps between the windows below. No prices, wallets or outcomes of those markets were looked at.
- It is known that others have published aggregate volume patterns for the fee rollout; their numbers were not read.

## Verified facts
1. 15-minute crypto "Up or Down" markets: taker fee announced and enabled 5 January 2026 (official changelog).
   The market flag `feesEnabled` is false for markets starting 6 January 12:00 UTC and true from
   7 January 00:00 UTC in the spots checked. Fees attach to a market when it is created.
2. Hourly, 4-hour, daily and weekly crypto markets: the changelog says new markets created after 6 March 2026.
   The flag is already true on an hourly market created 4 March 19:00 UTC and starting 6 March, and false on
   one created 3 March and starting 5 March. Per-market flags are used, not the announced date.
3. "Fees apply only to markets deployed on or after the activation date. Pre-existing markets are unaffected"
   (official fee page, archived 5 March, 30 March and 1 April 2026).
4. Fee in both steps: fee in USDC = C * p * 0.25 * (p(1-p))^2, C shares at price p, taker only. Per dollar taken:
   c(p) = 0.25 (p(1-p))^2, at most 1.5625% at p = 0.5, near zero at the extremes. Checked against one on-chain
   Solana trade: fee net of the module's refund 0.0993 shares at p = 0.78, formula 0.0994.
5. Maker rebates start with the fee: 100% of fees to 11 January, then 20%; 20% in the March step.
6. Hourly crypto markets were never charged before March 2026. 15-minute markets were charged from January on.
7. Other rules moved in February 2026: 5-minute markets launched 12 February; press reported (20 February) that a
   500 ms taker delay had been removed that month. These fall inside Step B's windows, not Step A's.

## Design
Step A (primary). Treated: 15-minute markets. Control: hourly markets on the same assets, uncharged in every window.
Step B (replication). Treated: hourly markets. Control: 15-minute markets, charged in every window.
The control is a set of markets whose fee status does not change, on the same coins and hours. Geopolitics
is not used: its markets last weeks and have no matching short-horizon structure.

Windows, 14 days each, by market start time, UTC, end exclusive:

| | EARLY (E) | LATER (L) | POST (P) |
|---|---|---|---|
| A real | 9 Dec - 23 Dec 2025 | 23 Dec - 6 Jan 2026 | 8 Jan - 22 Jan 2026 |
| A placebo (28 days earlier) | 11 Nov - 25 Nov | 25 Nov - 9 Dec | 11 Dec - 25 Dec |
| B real | 5 Feb - 19 Feb 2026 | 19 Feb - 5 Mar | 7 Mar - 21 Mar |
| B placebo (28 days earlier) | 8 Jan - 22 Jan | 22 Jan - 5 Feb | 7 Feb - 21 Feb |

Sampling frame: BTC and ETH. All hourly markets. For 15-minute markets, one of the four slots in each hour and
asset, slot = first byte of sha256("20261221|asset|hour_epoch") mod 4. So 24 markets a day per asset and family.
A market is dropped, and counted, if it is missing, its times do not match its slot, it has no clear 0/1
resolution, or its fee flag is not the one its cell requires. All taker trades of kept markets are used
(API minimum size 0.01 share). Wallets are not sampled. A wallet is the unit; no attempt is made to link wallets,
and one owner may hold several.

Data: Gamma API (metadata) and Data API /v2/trades (public, no key). Cap: about two hours of trade downloads.
Step A is always completed. Step B is dropped as a whole if not complete when the cap is reached.
Maker rows: a quarter of Step A markets (sha256("maker|slug") mod 4 = 0).

## Measures
Prices are put on the "Up" side: q = p for Up tokens, 1-p for Down tokens.
Mark of a trade at time t: volume-weighted q of trades in [t+60 s, t+120 s]; if none, the last q up to t+120 s;
if t+60 s is at or after the market's end, the resolution (0 or 1).
Wallet edge in E: e = sum size*s*(mark - p) / sum size*p, with s = +1 buy, -1 sell, mark in the traded token.
It includes the half-spread paid and nothing is deducted. Wallet fee cost: f = sum size*p*c(p) / sum size*p,
the fee its own E trades would have paid. Gap g = e - f. "Below" means g < 0. The threshold is g = 0; it is not searched.
Eligible wallet (per family and cohort): at least 20 taker trades in at least 5 sampled markets in E, and at least
one taker trade in L. Outcome Y = 1 if at least one taker trade in the family in P.
"Taker share" is not computed for the whole sample, since only a quarter of markets have maker rows.

## Estimates
(a) PRIMARY. beta = [(Y below - Y above) treated - same in control] real cohort - the same in the placebo cohort.
    Saturated linear regression, standard errors clustered by wallet. Prediction: beta < 0.
    Secondary: the real-cohort double difference alone; outcome log(1+trades in P) - log(1+trades in L);
    thin band (0 <= e < f) against e >= f, and against e < 0; local-linear jump at g = 0 with bandwidth 0.05 (triangular
    kernel), same triple difference; plot and table of Y by bins of g with edges
    -.2 -.1 -.05 -.03 -.015 0 .015 .03 .05 .1 .2.
    Robustness: mark to resolution; mark over [300, 360] s; at least 50 trades; groups formed on E and L together;
    controlling for log trades in E interacted with family and cohort.
(b) Per market: log(1 + distinct taker wallets) and log(1 + taker trades under $10). Daily treated-minus-control
    difference averaged over assets; change of its mean from L to P, minus the same in the placebo cohort.
    Newey-West errors, 3 lags, within window.
(c) Same as (b) for log(1 + distinct maker wallets) and log(1 + maker rows). Descriptive: rebates start with the fee.
(d) Same as (b) for three price series, using trades between market start and end:
    spread proxy = mean of q(up-taker) - q(down-taker) over consecutive trades of opposite direction at most 5 s apart;
    volatility = standard deviation of 60-second changes in last q; pricing error = (last q before mid-life - outcome)^2.

## Measurement error
Split-half reliability of e: odd against even sampled markets (time order), Spearman-Brown corrected rank correlation,
in control E. Also reported: rank correlation of e between E and L in all four cells. Groups use E only, so mean
reversion in L and P does not enter Y mechanically, and it is common to treated, control and placebo.

## Minimum detectable effect
From the E window of Step A CONTROL markets of the real cohort only. Split E at 7 days; wallets with at least 10 trades
in at least 3 markets in the first half; gap from the first half; Y = any trade in the second half.
SE_c = standard error of (Y below - Y above). MDE = 2.8 * 2 * SE_c (four such differences enter beta).
Computed and written to disk before any treated or post-window outcome is computed.

## Decision rules
Step A, estimate (a):
- UNINFORMATIVE if any of the 8 cells has under 50 wallets.
- SUPPORTS if beta <= -0.05 and the 95% interval is below 0.
- AGAINST if beta >= +0.05 and the 95% interval is above 0.
- Otherwise NULL if MDE <= 0.15 and reliability >= 0.20; else UNINFORMATIVE.
Step B gets the same rule. The headline verdict is Step A's; Step B is called "replicates" only if it also SUPPORTS.
(b) each outcome: SUPPORTS if effect <= -0.10 and interval below 0; AGAINST if >= +0.10 and interval above 0; else NULL.
(d)/P4: composition is "detected" if (a) SUPPORTS, or (b) distinct wallets SUPPORTS. Not detected: P4 UNINFORMATIVE.
    Detected, and any price series has a 95% interval excluding 0: P4 AGAINST. Detected, and all three intervals lie inside
    +-0.5 standard deviations of the daily treated-minus-control difference in the real E window: P4 SUPPORTS.
    Otherwise P4 NOT ESTABLISHED (no detection in prices, but too imprecise to call it absence).
No adjustment for multiple tests; only (a) in Step A carries the headline.

## Limits known now
Fee and maker rebate start together, so this is not a pure charge. Wallets can move between families, which would
raise control activity. The New Year holiday lies in Step A's L window, removed only as far as hourly markets share it.
The fee depends on price, so f differs by habit of price. No fee is removed, so re-entry is not tested.
E of the real cohort and P of the placebo cohort overlap in time in Step A; clustering by wallet covers this.
