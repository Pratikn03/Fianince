# Netting atom on public multi-account records: measurement plan

Exploratory. Written before any fill was downloaded for this measurement; not a registered test.
It replaces the Colab measurement (Supplement S13, tracks 1 and 1b), whose results were known when this
was written: pooled slope +0.09, whole-firm flow used in place of other-pod flow, near-zero counted as
zero, empty windows dropped, accounts taken from the top of the leaderboard.
It does not use or open any data of the registered test H1; the 30 coins of H1's universe are excluded.

## Data
Hyperliquid public info API. A firm is a master account with its sub-accounts; a pod is one account.
Frame: public leaderboard accounts with month volume of at least $1 million, in random order (seed 20261221).
Walk down that order and keep the first 60 firms with at least 3 pods (master included) that had a fill in
the window; stop after 1,500 accounts. Window: the last 7 full days (UTC). The API serves at most the
10,000 most recent fills per account; if a pod is cut off, the firm's window starts at the latest
cut-off time. Firms with under 24 hours, or fewer than 2 active pods, are dropped and counted.
Perpetuals only.

## Measures (per firm, coin and window length B = 1, 5, 15, 60 minutes, 4 hours)
Signed quantity in coin units; zero means exactly zero (tolerance 1e-9 of a coin unit).
All clock windows count, including those with no trades.
For pod k with own flow s and other-pod flow u0 = sum of the firm's other pods in the same coin:
1. p_atom = share of windows with u0 = 0.
2. kink share = sum|s| 1{u0=0} / sum|s| (Theorem 2.6(iii), the share of the deadband that survives).
3. active-window atom = P(u0 = 0 | some other pod traded): exact offsetting, not inactivity.
4. cross-pod netting = 1 - sum|net firm flow| / sum over pods |pod net flow|. Buying and then selling
   within one account does not count.
Firm value: activity-weighted (|s|) over pods and coins. Report median and mean over firms, with a
bootstrap 95% interval that resamples firms.

## Theorem 2.26
Prediction under its diffusive case: ln p_atom has slope -1/2 in ln B and in ln M.
- B slope: within firm, regression of ln p_atom on ln B with firm fixed effects.
- M slope: within firm, p_atom of the summed flow of random subsets of m = 1, 2, 4, 8, ... active pods
  (20 draws, seed 20261221), firm fixed effects, B = 15 minutes.
Both are also reported on windows where the summed pods traded (part 3), which removes inactivity.
Intervals: bootstrap over firms. Reading: "consistent" if the 95% interval contains -1/2; "rejected" if not.
Zeros of p_atom are replaced by 1/(2n) and counted.

## Conditioning
Theorem 2.6(iii) needs E[|s| | u0 = 0] = E|s|. Report the ratio kink share / p_atom: 1 supports it,
below 1 means pods trade more when others trade.

## What this cannot show
Pods are accounts, not strategies. A pod that never traded is invisible. No fee changed, so nothing here
tests whether a fee wakes a dormant strategy. One venue, one week.
Every result is reported whatever its sign.
