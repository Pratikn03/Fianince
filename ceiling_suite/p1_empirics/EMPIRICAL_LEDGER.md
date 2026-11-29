# Paper 1 empirical ledger (Phase 1 of the empirical plan, 7 November 2026)

This ledger lists all 23 recorded outcomes in `tab:scorecard` of `papers/paper1/paper1.tex`. The table, not earlier
summaries, is the count of record: 11 passed or held, 11 failed, 1 not supported. Among the 19 primary outcomes,
9 passed and 10 failed. An earlier chat summary said "22 tests, 11 passed, 10 failed"; that was stale.

## Theorem-connection codes

- **D** (direct): the observed variable is the variable in a theorem.
- **B** (bridge): the test is direct only if a stated observation bridge holds, for example weekly position changes
  standing in for executed class flow.
- **P** (proxy): the test checks an implication or analogue of the model on a different observable.
- **S** (semi-synthetic): synthetic groups with real noise. It tests the implementation and the rate, not real
  traders.

## Reproduction status

Column R records reproduction status.
- **not reproduced**: only the saved results file is in the repository, so the number has not been rebuilt from raw
  inputs in this session.
- **raw in repo**: the raw inputs are also present.

No outcome below has been rebuilt from raw inputs yet. Raw market data are not stored in the repository, and this
workspace cannot reach the exchanges. Reproduction therefore requires a Colab run by the author.

| ID | Observation | Conn. | Prediction tested | Recorded result | Specification / unlock | Selection history | R |
|---|---|---|---|---|---|---|---|
| E1 | CFTC COT positions, 8 markets | P | class positions pin down persistence prices leave open | Pass 8/8 | `p11res/prereg/P11_cot.json` | registered before data | not reproduced |
| E2 | same | P | designated class trend-follows | Fail 4/8 | same | registered | not reproduced |
| E3 | same | P | that class has less persistent positions | Pass 6/8 | same | registered | not reproduced |
| E4 | CFTC weekly position changes | B | class flows pin down their persistence | Fail 3/8 (6 req.) | `p11res/prereg/P11F_unlocks.json`, `p11/prereg_flow/P11F_cot_tagged_flow.json` | registered after E1–E3 results | not reproduced |
| E5 | CFTC positions, two-root model | P | second, faster memory root | Fail 2/8 (6 req.) | `p11/prereg_memory/P11M_two_root.json` | registered after E1–E4 | not reproduced |
| E6 | real BTC noise, synthetic K=2 groups | S | price-only requirement ∝ (Δη)^−6; tagged bounded | Pass, slope −6.01 | `p1_injection/prereg/P1_injection.json` | registered | not reproduced |
| E7 | same, K=3 (secondary) | S | slope −10 | Holds, −9.81 | same | registered | not reproduced |
| E8 | Binance top-trader positions, 30 markets | P | class data restrict persistence; price-only wide | Pass 30/30 | `thesis/checks/prereg/C2_margin_vs_identify.json` (SHA `c7981a8b...`) | registered 2026-10-24, seed 20261101 | not reproduced |
| E9 | same | P | prices pin down combined response | Fail 5/30 | `thesis/checks/prereg/C2_margin_vs_identify.json` | registered 2026-10-24 | not reproduced |
| E10 | Binance, 30 new markets, horizon-matched | P | class interval narrower | Pass 29/29 | `thesis/checks/prereg/C2_margin_vs_identify.json` | registered | not reproduced |
| E11 | same, secondary | P | class persistence is a stable memory | Not supported | `thesis/checks/prereg/C3_margin_more_days.json` | registered | not reproduced |
| E12 | Binance, 105-day follow-up | P | combined response cheaper than separate rates | Fail 10/30 (23 req.) | `thesis/checks/prereg/E1v2_certify_vs_identify.json` | registered follow-up | not reproduced |
| E13 | Binance, 58-day follow-up, P2 | P | tagging advantage grows with sample | Pass 22/29 (22 req.) | `thesis/checks/prereg/D1_tagging_scaling.json` | registered | not reproduced |
| E14 | same, P1 | P | tagged interval shrinks at parametric rate | Fail 20/29 (22 req.) | `thesis/checks/prereg/D1_tagging_scaling.json` | registered | not reproduced |
| E15 | Binance, return forecasts | P | class memory states improve 30-min return forecasts | Fail (inconclusive) | `thesis/evidence/Pilot_After_E1v2.ipynb`, `hardened_empirical_audits.py` | pre-specified 30-min evaluation | not reproduced |
| E16 | Binance, state tracking | P | class data track class positions better | Pass, explained by target persistence | `hardened_empirical_audits.py`, `R_hardened_empirical_audits.json` | pre-specified tracking check | not reproduced |
| E17 | CFTC, 12 new markets (replication of E1) | P | as E1 | Pass 12/12 | `p11/prereg_replication/P11R_cot_replication.json` (SHA `591e71c9...`) | registered | verified in `C6R_extract.json` |
| E18 | same, as E2 | P | trend-follows | Pass 11/12 | same | registered | verified in `C6R_extract.json` |
| E19 | same, as E3 | P | less persistent | Fail 3/12 | same | registered | verified in `C6R_extract.json` |
| E20 | Binance Oct 2026, N2 | P | prices forecast top-trader position beyond its persistence | Fail 1/30 | `p1_oct/prereg/P1O_october2026.json` (SHA 72cbc8ba…) | registered | results zip in repo |
| E21 | same, N3 | P | aggregate taker flow pins down combined response | Fail 5/30 | same | registered | same |
| E22 | same, N3 secondary | P | sign stable within month | Fail 21/30 | same | registered | same |
| E23 | same, N3 secondary | P | interval shrinks at root-T | Pass 30/30, median ratio 1.69 vs 1.73 | same | registered | same |
| E24 (P1T) | TWSE tagged flows, holdout 2019-2023 | B | price deviation improves out-of-sample forecasts of foreign flow (D > 0) | Supportive: D = 0.0426 [0.0206, 0.0643]; pre-specified reverse-causality check D = -0.0065 [-0.0316, 0.0165], not supportive (reading B) | `results/p1t_holdout_A4_printed_output.txt`; full output `results/p1t_holdout_results.zip` (retrieved 28 Nov 2026) | registered (P1T, A1-A4) | run once, 8 Nov 2026 |
| E25 (P7S) | Binance USDT perpetuals 5m, prospective 2026-11-16 to 2027-02-14 | P | Stress moves reveal limit proximity (DiD != 0) while calm moves remain silent (|beta_calm| < E) | Registered; burned schema probe passed (2024-01-02). **The frozen executor does not implement the spec** (audit of 10 November, item 5). Amendment A1 was approved by the author and registered on 11 November 2026 (option B, E = 0.10), before any development or evaluation data were read. Primary test: retrospective, evaluation 2024-07-01 to 2026-10-28; the registered prospective window is kept as a replication | `P7S_stress_spec.md` (SHA 780a1d70...), `P7S_amendment_A1.md`, `P7S_SHA256SUMS`, `P7S_unlocks.json` | retrospective primary (disclosed) and prospective replication | evaluation run once on 11 November 2026: **inconclusive** (calm difference -0.002, 90% CI [-0.007, 0.004]; DiD 0.041, shift-test p = 0.553); `P7S_RESULT_A1.md`. Replication development stage run once by the author before the window opened (universe of 30 fixed, 12 on non-crypto underlyings; SE calm 0.0074, DiD 0.0773); amendment A2 registered 12 November 2026: descriptive crypto vs non-crypto split, verdict on all 30 unchanged. Replication evaluation after 2027-02-14 |
| E26 (P1M) | TWSE tagged flows, development period 2013–2016 (300 stocks, 270,060 stock-days) | B | measurement, not a test: the identification barrier calibrated at the tagged responses | prices carry 1.7×10^-12 nats per stock-day against the closest single-memory population, tagged flows 8.0×10^-7 (4.7×10^5 times more); prices need at least 9.1×10^6 years of the panel; the foreign contribution 0.0014 [0.0012, 0.0016] with tags, but any value in the box ±0.028 (±0.0027 tight) from prices; the uniform cut's effect pinned to [0.0014, 0.0019] by prices | `P1M_measurement_protocol.md`, `p1m_core.py` (SHA 50df914b…), `P1M_SHA256SUMS` | fixed before the run; development period designated for exploration | run once, 21 Nov 2026, `results/p1m_results.json` (SHA b7ad67bb…) |
| E27 (post hoc) | Simulation only, panels of the P1T holdout's size drawn from the E26 estimates | B | power of the registered P1T statistic and reverse-causality check against foreign feedback of the estimated size | Not a test. At the estimate: expected D 0.0038, expected check -0.0011; power about 10% and 4% at the realized standard errors; the check's expected value reaches its observed upper bound 0.0165 only at 8.4 times the foreign response (contribution 0.012 to a budget of 0.97) | `power/p1t_detectable_feedback.py`, `power/p1t_detectable_feedback_results.json` | post hoc, not registered; no market data read | run 28 Nov 2026 |
| E28 (dev checks) | TWSE tagged flows, development period 2013–2016 only | B | equal impacts across classes; E26 information measures under the limit-excluded and first-differenced specifications; Table 3 at bootstrap block 60 | Run once in Colab by the author on 28 Nov 2026 (`results/p1_dev_checks_results.json`, zip SHA-256 c24cd691…); ranges from the estimates by `p1_dev_ranges.py` (`results/p1_dev_ranges_results.json`) | `p1_dev_checks.py`, `test_p1_dev_checks.py`, `p1_dev_ranges.py` | not registered; development period designated for exploration | Equal impacts rejected (Wald χ²₂ p = 1.8e−49; bootstrap p = 0.001; block 60 p = 1.4e−46): κ_F 0.0035 [0.0028, 0.0043], κ_T 0.012 [0.010, 0.013], κ_D −0.00037 [−0.0011, 0.00026]; class-impact contributions foreign 0.0013 and trusts 0.0013, not rankable. Tag/price information ratio 4.8e5 (baseline), 6.4e5 (limit days excluded), 4.4e6 (first differenced). Positive-class foreign range [0, 0.0020] limit-excluded; empty under first differencing. Under first differencing the foreign contribution is −0.0063 [−0.0090, −0.0041] (sign flips). Block 60 changes interval widths by at most 27% (w_D), no interval changes sign. |

Note (12 November 2026): by the authors' decision the JEDC theory version of Paper 1 reports E24 in its supplement
only, not in the abstract (`P1T_readout_amendment_R1.md`); every other version keeps the reading-B text as before.

## Findings of the audit

1. **No outcome is a direct (D) test of a Paper 1 theorem.**
   - Every CFTC test uses positions.
   - Every Binance test uses top-trader account ratios or aggregate taker flow. These are not executed flow tagged by
     trader class.
   - E6–E7 are semi-synthetic.

   This is the main empirical gap.
2. **E23 should not be promoted.**
   - The 1.69 vs 1.73 agreement checks root-T shrinkage: an interval from three times the data should be √3 ≈ 1.73
     times narrower. Any regular estimator does this, so it is not evidence for the feedback model.
   - Its 30 markets are on one venue in one month, so they share shocks and are not 30 independent replications.
   - It stays in the table as a secondary outcome only.
3. **Independence.** E8–E16 and E20–E23 use the same Binance perpetuals universe and overlapping periods. Counts out
   of 30 should be read as one venue, not as 30 replications.
4. **Housekeeping resolved.** All 25 rows have been mapped to their exact specification files, SHA-256 hashes, and results files (E8--E11 in C2/C3, E12 in E1v2, E13--E14 in D1, E15--E16 in hardened audits, E17--E19 in `C6R_extract.json`, E24 in P1T A4, and E25 in P7S).
5. **Replication verification.** C6R replication results for E17–E19 are stored locally in `ceiling_suite/p11res/results/C6R_extract.json` with spec SHA `591e71c9...`, matching the Drive archive byte-exact summary.

## What this means for new data

- A direct test needs instrument-level signed flow by investor class: TWSE/TPEx three-institution daily flows, or
  KRX investor-type flows.
- Those sources still need an observation bridge before any test counts as direct:
  - daily net flow to the model's per-period flow;
  - a reference price to the pricing error x_t.
- No new test may be run until its specification is frozen and the author approves it.

The schema probe in `SCHEMA_PROBE.md` looks only at field layouts on two declared days. It is not a test, and those
days are excluded from every future confirmatory sample.

## Empirical runs still missing (7 November 2026)

1. **P1T validation, then holdout.**
   - First attempt (7 November 2026): the download completed, and the run stopped at parsing because TWSE's T86
     report has three column schemas over 2013–2018. No statistic was computed.
   - Amendment A1 (`P1T_amendment_A1.md`) maps the schemas to the registered classes without changing the
     hypothesis, statistic or criteria. It is validated on simulation, and the Foreign verdicts are unchanged.
   - Validation pass 1 (A1 executor, 7 November 2026): Foreign D = 0.0405, 95% interval [0.0226, 0.0542],
     one-sided p < 1/9999, 292 stocks, 75% with a positive gain. That is the 'supportive' pattern, at about 11 times D*.
     This is the validation pass, not the registered result.
   - The results zip is stored as `results/p1t_validation_results.zip`.
     - Robustness: mean blocks 10 and 60 give the same D and verdict.
     - S1 (validation): Investment trusts D = −0.0130, interval [−0.0328, 0.0069], inconclusive; Dealers' own
       account D = −0.0468, interval [−0.1210, 0.0003], inconsistent with the effect of interest.
     - T86 accounting in every era: the three-institution total equals the sum of the parts, and the dealer total
       equals own + hedging, on 100% of stock-days. The foreign-dealer column is zero in E3, so the Foreign
       definition is the same across all eras.
   - Found in validation: the pre-specified diagnostics of spec §7 are not implemented in the executor. The key
     one is the reverse-causality check, because the price basis can proxy for flow lags that M0 omits. It must be
     implemented, simulation-validated and frozen before the holdout is opened.
   - Amendment A2 (`P1T_amendment_A2.md`, approved) implements them.
     - In simulation, the reverse-causality check removes the long-memory proxy confound.
     - It does **not** remove the noisy-report confound, in which prices reveal true flow better than the
       reports do. That remaining channel requires misreported flow of about the size of the flow itself.
     - Diagnostics on the validation period: `P1T_Diagnostics_A2_Colab.ipynb`, labelled exploratory.
   - The holdout is opened once, after validation is checked and any bug fixes are logged. This is the first
     direct test on tagged flow.
2. **P1T replication on TPEx (P1R).** A separate registered specification with the same frozen procedure on the
   OTC market. It must be registered before the TPEx test data are requested.
   - Draft: `P1R_TPEx_spec_DRAFT.md`, not registered.
   - Probe 4 (`P1_Schema_Probe4_TPEx_Colab.ipynb`, burned days only) must first find an index source and an
     ex-rights source.
   - Registration needs the author's approval and is best done after the P1T validation pass is checked.
3. **Calibrated cost illustration for Taiwan.**
   - Fit (a, κ, r_i, w_i) on development data.
   - Report the sample, quantity and capital requirements for price-only versus tagged observation.
   - Carry the fitted parameters' uncertainty through.
   - Label it a model-based illustration, with lower bounds labelled as lower bounds.
4. **Independent reproduction of the Binance results E10 and E23.** This is a labelled check, and the recorded
   outcomes do not change. It needs the author's ruling on reruns.
5. **S3 of P1T.** The formula-based standard error of r̂_F against the holdout bootstrap standard error. This is the
   paper's quantitative holdout prediction and comes with the holdout run.
