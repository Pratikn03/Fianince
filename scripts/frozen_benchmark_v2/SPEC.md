# Rebuilt 200-seed benchmark: specification

Written before any 200-seed run. The hash and UTC time are in `SPEC.sha256`.

## 1. Why this exists and what was known when it was written

The paper's benchmark tables cannot be reproduced by the script the paper cites
(`scripts/run_frozen_benchmark.py`), and that script's stored output disagrees with them.
The author of this specification had seen, before writing it: the printed tables; the cited
script's output; the 40-seed results of the 20 Dec 2026 code (`posthoc_benchmark.json`).
So this is not a blind registration. No parameter was chosen to match a printed number.

Before this file was frozen, only these simulations were run: (a) the no-fee calibration of
section 3 on seeds 1,000,000 to 1,001,999 (2,000 seeds, no fee rule simulated; this goes beyond
the two-seed smoke test and is disclosed for that reason); (b) unit tests; (c) a smoke run on two
seeds (900001, 900002) whose wake counts and variances were not looked at.

## 2. Rule for filling gaps

The paper's text fixes some constants and is silent on others. Order used: (1) main text and
supplement; (2) the script the paper cites; (3) the 20 Dec code; (4) the simplest textbook form.

| Item | Value | Source |
|---|---|---|
| Seeds, T, intervention, evaluation window | 0-199; 5,800; t=1,450; [3,250, 5,800) | text |
| Wake rule | mean w2 over the window > 0.05 (also 0.01, 0.10) | text |
| Pricing error | x_t = a x_{t-1} + 0.30 sgn(Q_t) sqrt|Q_t| + e_t | text: eq. (baseline) with square-root impact 0.30 |
| a | 0.30 | text: DGP of Figure "intervention" |
| e_t | Student-t4, unit variance (t5 variant: unit variance) | text ("unit variance" is stated for t5) |
| Background flow u0 | B_t Z_t, Z ~ N(0, 0.45^2), P(B=0) = p_atom | text |
| Signals | s_i,t = -(1-r_i) sum_j r_i^j x_{t-1-j} | EMA form: text. Sign: the text says fees on the fast desk raise Var(x), so the desk trades against the error. Normalised by (1-r): 20 Dec code |
| r1, r2 | 0.55, 0.90 | cited script |
| w2 range, c2, gradient step | [0,4], 0.10, 0.35 per 250-period batch | cited script |
| Fast-desk size w1 | 9.53 (t4), 8.97 (t5) | calibrated by rule, section 3 |
| Profit of an order placed at t | u_t (x_{t+1} - x_t) - (c2/2) u_t^2 - fee | 20 Dec code and frontier code describe next-period P&L. The order's own impact is in x_t, so it is a cost, as in the theorem's return mu - lambda Q. The cited script instead credits the order with the price move it causes; that is not used |
| Clipping of profits | none | the text mentions none |

## 3. Fast-desk size

Economic rule: with no fee the incumbent earns zero marginal profit, E[s1_t (x_{t+1}-x_t)] = 0
(competitive baseline). `calibrate.py` solves this on the calibration seeds. Nothing about the slow sleeve enters.
Result: at that size the slow sleeve's marginal profit is negative (-0.0092 per period, s.e. 0.00004;
-0.078 per unit of |s2|), so it is dormant in the paper's sense in expectation. That is an outcome, not a constraint.

## 4. Rules (from t = 1,450)

Fast-desk responses are PRESCRIBED, that is fixed by construction, in every table except section 7.

| Rule | Fast desk (prescribed) | Slow sleeve's fee |
|---|---|---|
| No fee | u | 0 |
| Smooth c = 1.5, 2.75, 8 | u/(1+1.10c) | (c/2)(w s)^2 |
| Gross L1 tau = 0.10, 0.25, 0.50, 0.75 | soft threshold at 1.55 tau | tau |w s| |
| Firm-netted L1 tau = 0.50 | u/(1+1.10*1.50), so population A equals Smooth 1.50 by construction | tau(|u0 + w s| - |u0|) |
| Order-to-trade surcharge c = 1.5 | flow above the allowance divided by 1+1.10c | (c/2)(|w s| - A)_+^2, free allowance A = 0.45 sqrt(2/pi) |
| Maker-taker 0.30/0.15 | soft threshold at 1.55*0.075 | 0.075 |w s| |
| Batch auction B = 5 | orders unchanged | none; orders of 5 periods clear together, positions earn the next period's change |

The text gives no formula for the last three; these are the simplest readings. (Order-to-trade: a charge only on
activity above a free allowance equal to mean background activity. Maker-taker: half the orders take at 0.30, half make
at -0.15.) They are therefore not tests of whatever produced the printed rows.
The netting base is the background flow u0 alone, as in the text's deadband formula E[|s2| 1{u0=0}]/E|s2|.

## 5. Learners

* Gradient: every 250 periods, w2 <- clip(w2 + 0.35 * mean marginal net profit, 0, 4), starting at 0, active from t=0.
  The marginal fee at w2 = 0 is the right derivative. Not held at zero before the intervention: whatever it does is reported.
* Multiplicative weights (Hedge): experts w in {0, 0.1, ..., 4}, uniform prior (text), score = cumulative counterfactual net
  profit since the intervention, eta = 1, no forgetting, exposure = weighted mean (text: "hedge weight").
  Held at 0 before the intervention BY CONSTRUCTION.
* Epsilon-greedy 0.05: one decision per period, arms {0, .25, .5, .75, 1} (mean 0.5: the text's exploration floor is 0.025),
  exploration uniform over arms, value = sample-average realised net profit, ties to the smaller arm.
  Held at 0 before the intervention BY CONSTRUCTION.

The cited script's versions differ (Hedge scores divided by 250 and decayed by 0.9, so its weights drift to uniform under every rule).

## 6. Outputs

Population A (no slow sleeve) and B (with it) use the same shocks. Per rule: median over seeds of Var(x), IQR(x), SD(dx) in A;
median |Var_B - Var_A| with a paired 10,000-draw bootstrap interval, its sign, median |IQR_B - IQR_A|; fast-desk drop = 1 - mean|u1| relative
to No fee, in A; wakes with Clopper-Pearson 95% intervals; maximum w2 before t=1,450; Fisher p against No fee for epsilon-greedy.
Also the slow sleeve's realised profit per unit in A, the number a kink must exceed to lock it.
p_atom sweep: netted 0.50, gradient, p in {0,.25,.5,.75,1}; spread twin s2; conditioning twin s2 1{u0 != 0};
deadband share = sum |s| 1{u0=0} / sum |s| over the window. The atom is in u0 for all t.

## 7. Student-t5 variant with a responding fast desk

From t=1,450 the fast desk scales its flow by alpha* in {0, .005, ..., 1}. For each seed, alpha* is the largest grid value at which its marginal net
profit, E[u (x_{t+1}-x_t)] - marginal fee, is non-negative, both measured over [1,450, 3,250) on the path generated by that alpha
(price-taking equilibrium; own fee under firm netting is tau|u0 + u1|). Same rules, 200 seeds; also t4 on seeds 0-49.

## 8. Copycat-N

Theorem "natural_uncond_witness" with w1 = 0: z = +-1 equally likely, N identical long-only copycats, x = lambda(N w 1{z=1} + eta),
eta ~ N(0,1), T=2,000, burn-in 1,000, w from 0, step 0.40/(c+0.5 N lambda) (smooth) or 0.25 (kink), projected at 0. Breach: sample Var(x) > 1.50.
The text calls the learner both "expected-gradient" and "stochastic-gradient", so both are run: (i) expected return mu0 - lambda N w/2 on z=+1;
(ii) realised return, which adds -lambda eta. (i) is primary because the theorem assumes it. Second parameter set mu0=.1, lambda=.5: breach = mean flow N w > 0.2.

## 9. Companion economy

The 20 Dec 2026 code (trend-following sleeves, impact 0.85, a fast desk that itself learns) is imported unchanged and run with this paper's fee levels on seeds
0-199, with its own learners (gradient, Hedge with prior -8 and decay 0.9, epsilon-greedy at 0.05). It checks whether a conclusion depends on the economy above.
Its fees are netted against the whole firm flow u0+u1+u2.

## 10. Reporting

Every cell is reported whatever it shows. Changes after the freeze go to `AMENDMENTS.md` with both results kept.
