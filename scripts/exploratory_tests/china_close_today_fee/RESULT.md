# RESULT: close-today fee changes on Chinese futures (EXPLORATORY, not registered)
**Verdict by the frozen rule: UNINFORMATIVE (the pre-trend check fails).** The sign is the predicted one. The primary slope also misses the 5% level.

## Primary (Zhengzhou, 2018-2026)
| Quantity | Estimate | SE | p | N |
|---|---|---|---|---|
| **Primary slope on log fee** | -0.818, 95% CI [-1.734, 0.099] | 0.411 | 0.075 | 44 episodes, 11 products (35 rises, 9 cuts) |
| **Pre-trend slope** (same regression, before the event) | -0.371 [-0.662, -0.079] | 0.143 | 0.014 | 44 |
| Matched bursts, other products | -0.462 [-0.925, 0.001] | 0.218 | 0.050 | 63, 17 products |
| Placebo, 30 trading days earlier | -0.112 [-0.375, 0.152] | 0.128 | 0.39 | 39 |
| Rises alone, mean D | -0.045 | 0.117 | 0.71 | 35 |
| Cuts alone, mean D | +2.391 | 0.662 | 0.069 | 9, 3 products |
| Calendar-scheduled cuts, mean D | +2.701 | 0.516 | 0.002 | 7 (methanol 6, glass 1) |
| Scheduled cuts, matched | +2.640 | 0.400 | 0.0006 | 7 |
| Scheduled cuts, change before the event | +0.376 | 0.256 | 0.19 | 7 |

p is the larger of the product-cluster, month-cluster and (for slopes) permutation p. For the primary these are 0.075, 0.010 and 0.0002.
SEs for scheduled cuts are clustered by month (7 clusters), since there are only two products.
Of 50 frozen episodes 6 failed the liquidity rule.

Other planned rows (not decisive): with pre-trend covariate -0.816 (0.500, p 0.13); all episodes with controls -0.672 (0.359, p 0.084, N 68), with margin
covariate -0.617 (0.353, p 0.10), matched -0.416 (0.189, p 0.041, N 95); only the close-today fee changed -1.832 (0.285, p 0.0002, N 26);
log volume -1.013 (0.379, p 0.023); log open interest -0.233 (0.125, p 0.072). Changes on 3+ products the same day: 2 episodes, not estimated.

## How to read it
- The slope rests mainly on the contrast between a few large cuts and the rises. Rises, the larger group, show no detectable mean effect (-0.045).
- Seven of the nine cuts are the 2021 schedule. They were set by the calendar, not by hot trading, and volume over open interest rose about 15-fold.
- **Post hoc (written after seeing results):** in months with NO fee change, methanol contracts five months from delivery (months other than
  1, 5, 9; 2022 on) also jump on the first trading day: mean +0.94, SD 1.41, 39 cases, 41% above 1. So part of the scheduled jump is
  a calendar pattern that is not the fee. One possible cause is an exchange market-making or active-contract programme; we did not verify this.
  The matched control did not remove it, because it matches to other products.
- The pre-trend has the same sign as the effect: treated cut contracts were already gaining and raised ones already slowing.

## Secondary
- Members (37 episodes, 602 member-episodes): fee x turnover interaction +0.039 (SE 0.051, p 0.46). The predicted sign is negative, so this is a null with the wrong
  sign. Pre-event placebo +0.055 (0.041, p 0.21).
- Index futures, four cuts: change of log volume/open interest against bond futures +0.13, +0.18, +0.17, +0.08; slope -0.230 (SE 0.294, t -0.78). Predicted sign, far inside noise.

## Power
Before the event, the detectable slope was put at 0.29. The realised SE (0.411) implies about 1.15 (2.8 x SE), four times worse, because a few cuts have very large changes.
The assumed effect of interest (-0.25) lies well inside the interval, so this is not evidence of no effect.

## Limitations
1. Ordinary cost sensitivity predicts the same signs. Nothing here identifies the kink, a dormant strategy, or netting.
2. Exchanges set fees in response to trading. The failed pre-trend says the controls do not remove this.
3. Volume may move to sister delivery months, which are the controls.
4. Fee cuts come from three products. Product clusters are few (11), so p-values are approximate.
5. Margins and position limits often move with fees; changes under 10% in margin were allowed.
6. Members are brokers, not billing units; members outside the top 20 are censored.
7. "Scheduled" was inferred from the pattern of fees over the whole file. No exchange notice was read.
8. Volume over open interest is only a proxy for same-day round trips.
9. The freeze has no outside timestamp.

## Seen before the plan
The scout saw CFFEX member rankings of 7 Sep 2015 and 20 Mar 2023; both dates are left out of every estimate. It also opened one Zhengzhou ranking file (10 May 2023), of
which a few rows were read to write the parser. Zhengzhou quotes for 2017 and CFFEX files for 2016 were used for noise only.

## Files
PLAN.md, FREEZE.txt (2026-12-22T18:07:43Z), AMENDMENTS.md, results.json (raw output of the frozen run), results_all.json (all tests), episode_estimates.csv, members.json, cffex_main.json, posthoc.json, TEX_PROPOSAL.md.
Raw data: ~/Downloads/Machine_Markets_Local_Backups/china_futures/ (czce_params, czce_quotes, czce_quotes2017, czce_hold, cffex_pre, cffex_ev).
