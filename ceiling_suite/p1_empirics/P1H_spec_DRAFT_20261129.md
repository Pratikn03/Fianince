# P1H (DRAFT, not registered): the supervisory separation on wallet-tagged intraday data

Drafted 29 November 2026 by an AI system for the authors, as Path A of the master revision plan. **Nothing is registered,
no trade contents have been read, and nothing is run.** Registration needs the authors' explicit approval. This test reads
only data that the registered H1 collector records, and only under H1's own opening rule.

## Why this test

The paper's empirical anchor is weak for a stated reason: in daily Taiwan data, feedback adds 0.0017 to a budget of 0.97,
the data reject a common impact (p = 2e-49), and first differencing flips the sign of the foreign response. Path A asks
for data where feedback is economically large. Hyperliquid publishes every trade with both wallet addresses, so it
provides participant-level tags at one-minute resolution. The registered H1 test (prospective, collecting since
25 October 2026) asks whether real agents have distinct memories. P1H asks the paper's own questions on the same record:
how large feedback is, and whether the price record answers the uniform question while leaving the targeted one open.

## Data and lock

- **Data.** Exactly the H1 record: the 30 perpetuals in `thesis/evidence/H1_universe.json`, H1's valid-day rule and
  evaluable-coin rule (at least 30 valid days).
- **Lock.** P1H reads no trade contents before both of the following hold:
  1. P1H is registered (spec, executor and notebook hashed and pushed);
  2. H1's opening rule has fired: the first run on or after 2026-12-10 with at least 20 evaluable coins, or 2027-01-31
     in any case.
  H1's registered primaries run first and unchanged. P1H uses the same files and adds nothing to H1's decisions.
- **Timing.** To stay prospective in the sense that matters, P1H must be registered before H1 opens.

## Construction, per evaluable coin

- **Bars and pricing error.** Bars are 5-minute. The pricing-error proxy x_k is H1's displacement at the last minute of
  bar k, computed as in H1 and known before any trade of bar k+1.
- **Impact and persistence.** Over all valid bars, regress x_{k+1} on x_k, ..., x_{k-L+1} and the bar's signed taker
  notional F_k, with L = 12 (one hour). The coefficient on F_k is κ̂. The persistence is â = Σ_l â_l.
- **Accounts.** The tagged accounts are H1's top 10 accounts by traded notional. For each account j, H1's regression gives
  (r̂_j, ŵ_j):

  dP_{j,k+1} = c_j + (r_j − 1) P_{j,k} + w_j x_k + e.

- **Tagged contributions.** Account j's contribution to the feedback budget is ĝ_j = κ̂ ŵ_j / (1 − r̂_j), computed only
  if r̂_j lies in (0, 1). The tagged feedback share is f̂ = Σ_j ĝ_j.
- **Uncertainty.** All intervals use H1's 200-draw day-block bootstrap with seed 20261108.

## Predictions (fixed before any data)

**Primary A1, a large feedback share.** The median over evaluable coins of |f̂| is at least 0.05. That is 30 times the
Taiwan value, and the level at which the stakes table in the paper shows a fixed-impact error of practical size.

**Primary A2, the information gap.** For each coin, compute the per-bar Gaussian Kullback–Leibler information about
composition, against the best single-memory alternative, with Taiwan's method (main Section 6.6, item 1). Do it once for
the price record and once for the tagged record. The coin passes if tagged information exceeds price information by a
factor of at least 100. A2 holds if at least 75% of evaluable coins pass, with a one-sided binomial p against 1/2 below
0.05.

**Primary A3, the separation.** For each coin, take the halt of the top account and the price-consistent range of its
budget effect, found by Taiwan's search with the impact and the non-feedback law granted.
- **A3a.** The price-consistent range contains zero and reaches at least half of the uniform-cut effect in at least 75%
  of coins.
- **A3b.** The tagged 95% interval for the same effect excludes zero in at least half of the coins.

A3 holds if both A3a and A3b hold.

**Multiplicity.** Holm correction across A1–A3 at 0.05. The verdict for A1 and A3 is supportive or not; there is no
p-value beyond the binomial in A2.

**Secondary (descriptive only).**
- The distribution of ĝ_j across accounts.
- The share of notional in contrarian (ŵ < 0) and momentum (ŵ > 0) accounts.
- The correlation of f̂ with coin volatility.
- Whether a common impact across accounts is rejected (as in Taiwan).

## What each outcome would mean

- **A1 fails.** Feedback is small intraday too. The paper keeps Path B framing; Taiwan and P1H together say the
  separation is a theoretical result with small measured stakes.
- **A1 holds and A2–A3 hold.** This is the first participant-level evidence that prices identify the aggregate but not who
  carries it, where it matters. It is reported in the main text with this specification quoted.
- **A1 holds and A2 or A3 fails.** The record is reported, including where tags did not beat prices.

## Not covered: a causal test

P1H measures; it does not test a policy. A causal test of the class-ban prediction (Supplement Proposition on class bans)
needs an exogenous class-specific restriction. The Korea short-sale design failed its power check (27 November 2026).

Candidate events, each needing a power check on development data before any registration:
- per-coin leverage-cap changes on Hyperliquid, which bind on high-leverage momentum accounts;
- Binance's per-symbol leverage changes;
- TWSE day-trading tax changes.

None is assessed here.

## Protocol

1. **Authors approve this draft.**
2. **Write the executor and notebook.** They use H1's loaders unchanged and are tested on synthetic data only, generated
   from the paper's model with known (r_j, w_j, κ).
3. **Hash and push** the spec, executor and notebook, then register.
4. **Run once,** after H1 opens, and report the result whatever it is. No reruns and no redefinitions. Any change after
   registration is an amendment that needs approval and is disclosed.

**Open choices for the authors before registration:**
- the A1 threshold (0.05);
- the A2 factor (100);
- whether A3 uses the top account or the top three accounts.
