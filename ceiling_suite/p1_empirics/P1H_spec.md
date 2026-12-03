# P1H: the supervisory separation on wallet-tagged intraday data (registered specification)

Registered on 3 December 2026 (UTC), before the registered Test H1 was opened: H1's counter reads 0, and no trade of
its record has been read by anyone for this test. Written by an AI system for the authors; the executor was built and
tested on synthetic data only.

**Approval.** The author approved the draft of 29 November with the thresholds 0.05 and 100 and the three largest
accounts on 2 December 2026 (voice, US Central: "the decision what you made, I approve all of it"), and the design
below on 3 December 2026 at 00:47 US Central (chat: "i approve for p1h design"), after being shown the simulation
table of Section 6 and two options. The AI system read that as the option it had recommended (two scored tests, two
measurements, a placebo). One change was made after that message and is disclosed in Section 7 (twelve own-flow lags).

## 1. Question

In daily Taiwan data the feedback the paper studies is small (0.0017 of a budget of 0.97). P1H asks, on five-minute
data with every trade tagged by wallet: is the feedback carried by the largest accounts large, and do the tags pin down
what halting them would do?

## 2. Data and lock

- **Data.** Exactly the record of Test H1 (`thesis/evidence/h1_hyperliquid.py`): its 30 perpetuals, its loaders, its
  valid-day rule and its evaluable-coin rule (at least 30 valid days), called unchanged.
- **Lock.** `p1h_executor.run` refuses to start unless (i) this registration's hashes match, (ii) H1 has been run and
  its result and counter are committed to the repository, and (iii) H1's own data gate opens. P1H adds nothing to H1's
  decisions.
- **Once.** The counter `P1H_unlock.json` goes from 0 to 1 before any computation. A run that stops while reading files
  is continued with `resume=True`; coins already computed are kept and not computed again. No reruns, no redefinitions.

## 3. Construction, per evaluable coin

Five-minute bars of the coin's valid days. x_k is H1's displacement at the end of bar k (basis points), known before
any trade of bar k+1. Flows are signed taker notional in millions of dollars: the aggressor is the buyer when the
collector's `side` is `B`, the seller otherwise.

- **Tagged accounts.** The ten accounts with the largest taker notional on valid days (ties by address).
- **Rows.** Bars k = 11, ..., 286 of each valid day with x_{k-11}, ..., x_{k+1} finite. No row crosses a day.
- **Price equation.** x_{k+1} = c + Σ_{l=1..12} a_l x_{k+1-l} + κ F_k + e, with F_k the signed taker notional of all
  accounts in bar k.
- **Account rule.** u_{j,k+1} = c_j + Σ_{l=0..11} ρ_{j,l} u_{j,k-l} + w_j x_k + e, with u_j account j's signed taker
  notional in a bar.
- **Contribution.** H_j = κ w_j / (1 − Σ_l ρ_{j,l}) if |Σ_l ρ_{j,l}| < 0.99; otherwise the account has no contribution
  and is left out of the sum. The tagged feedback share is f = Σ_j H_j. The halt effect is H_top = H_1 + H_2 + H_3 (the
  three largest accounts); it is undefined if one of them has no contribution.
- **Uncertainty.** H1's day-block bootstrap: 200 draws of the coin's valid days with replacement, the same days for
  every equation, generator seeded by (20261108, coin index). Intervals are the 2.5 and 97.5 percentiles and need at
  least 180 finite draws.
- **Placebo.** The account rule is fitted again with x_k replaced by the displacement of the next valid day at the same
  bar (the last day uses the first), which the account cannot have responded to. Same rows where that value is finite,
  same bootstrap draws.
- **Errors.** A coin whose estimation raises an error stays evaluable, enters with f = 0 and fails A3b; the error is
  reported.

## 4. Scored tests (two)

**A1, feedback is large.** The median over evaluable coins of |f| is at least 0.05.

**A3b, the tags pin down the halt.** Let n be the number of evaluable coins. A3b holds if
(i) the 95% interval of H_top excludes zero in at least ⌈n/2⌉ coins, and
(ii) it does so in more coins than the placebo: with b the coins where the real interval excludes zero and the
placebo's does not, and c the reverse, b > c and the exact one-sided McNemar p is below 0.05/2.

The test is void if fewer than 20 coins are evaluable (H1's rule). There are two scored tests; the 0.05/2 in A3b is
the Bonferroni share of its only p-value. A1 is a threshold on an estimate and has no p-value.

## 5. Measurements (reported, not scored) and secondary figures

The draft of 29 November scored two further statements. In every simulated market of Section 6 they hold whether or
not there is feedback, so they are reported as measurements and no verdict is attached to them. They use the one-lag
account rule u_{j,k+1} = c_j + r_j u_{j,k} + w_j x_k + e (the form of the paper's Taiwan measurement, `p1m_core.py`):

- **A2.** Coins in which the tagged information rate is at least 100 times the price information rate, each against
  its closest single-memory alternative (`p1m_core.q1_price`; the tagged-record rate of `p1m_core.q1_tags` written for
  ten accounts, with the filter run across consecutive valid days and a burn-in of 48 bars).
- **A3a.** Coins in which the range of the halt effect over compositions that the price record cannot tell apart
  (n × rate ≤ 0.02, each |H'_j| below a cap, stationary price process) contains zero and reaches half of |f| under the
  one-lag rule. The search stops when those two conditions are certified, so the range reported is an inner range.

Secondary, descriptive: the share of coins whose interval for f excludes zero; the median |f| under the placebo and
under the one-lag rule; the quantiles of H_j; the notional shares of accounts whose interval for w lies below zero
(contrarian) and above zero (momentum); the rank correlation of |f| with five-minute volatility.

## 6. What the design does on synthetic markets (20 coins, 30 days each, seed fixed; `--simulate`)

| Synthetic market | True f | Median \|f\| | A1 | Halt interval excludes zero (placebo) | A3b | A2 coins | A3a coins |
|---|---|---|---|---|---|---|---|
| Large feedback | 0.168 | 0.172 | pass | 20 (1) | pass | 20 | 20 |
| No feedback | 0 | 0.0004 | fail | 0 (2) | fail | 20 | 20 |
| Order splitting, no feedback | 0 | 0.0020 | fail | 2 (2) | fail | 20 | 20 |

(Values of the registered self-test, 20 coins. With a one-lag account rule the order-splitting market gave 12 of 20,
which is why the primary rule has twelve lags.) A market with small true feedback, f = 0.002, fails A1 and passes A3b:
tags can pin down a halt whose effect is small, which is why both tests are needed for the supportive reading.

## 7. Differences from the draft of 29 November

1. **Account rule on taker flow, not on positions.** The draft took H1's position regression and a price equation in
   taker flow; the product of the two is not a contribution to the feedback budget. Both equations are now in taker
   flow.
2. **Tagged accounts by taker notional** (the draft: by traded notional), because the model's feedback traders are the
   ones who send orders.
3. **Two scored tests, two measurements** (the draft scored A1, A2 and A3). See Section 5.
4. **A placebo for A3b**, as in the wallet-identity literature (Zhai, 2026).
5. **Twelve lags of own flow in the account rule.** Added after the author's message of 3 December, when the
   order-splitting simulation showed that the one-lag rule reads split orders as feedback. It can only make A1 and A3b
   harder to pass.
6. A3 concerns the three largest accounts (the author's choice); the thresholds 0.05 and 100 are the author's.

## 8. Readings (fixed in advance)

- **A1 and A3b both hold.** Supportive: where wallet tags exist, the largest accounts carry feedback of practical size
  and the tags pin down what halting them would do. Reported in the main text with this specification quoted.
- **A1 fails.** Feedback is small intraday as well; the separation remains a theoretical result with small measured
  stakes. A3b is then reported but does not change this reading.
- **A1 holds and A3b fails.** Feedback is large but the tags do not pin down the halt; reported as it is.
- The measurements A2 and A3a are reported in every case and are never described as tests passed.

## 9. Limits stated in advance

- Wallets are accounts, not firms or algorithms; one entity can control several.
- The estimates are reduced-form: a response of taker flow to the displacement is not shown to be a trading rule, and
  informed trading also produces it. P1H measures; it does not test a policy.
- One venue, about a month of data, coins ranked 11 to 40 by volume.
- H_j divides by 1 − Σρ; the cap 0.99 excludes near-unit-root accounts.
- The simulations of Section 6 use the paper's own linear model; real flows are heavier-tailed.

## 10. Protocol

1. The author runs H1 once (its notebook) and its result is committed.
2. The author opens `P1H_Colab.ipynb`: the self-test on synthetic data runs first in the same runtime, then the
   registered run, once.
3. Every output is committed as produced and reported whatever it is. Any change after registration is an amendment
   that needs the author's approval and is disclosed.
