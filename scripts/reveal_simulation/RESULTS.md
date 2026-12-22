# Results: simulation of "what a kink reveals"

Specification: `SPEC.md`, frozen 2026-12-22T04:03:23Z (UTC), before the full run. Full run started 2026-12-22T04:03:23Z and took 182 s. All numbers come from `results.json`, `results_extra*.json` and
`check_independent.json`. Files: `sim.py` (simulation), `check_independent.py` (second check), `extra_*.py` (amendments), `figure.py`, `report.py`.

## In short
* No claim of the theorem, the corollary's first-response part or the base-order theorem was contradicted under its own assumptions.
* The method is fragile outside them. More records do not repair shading that starts when the rate turns positive, unequal or misjudged friction, a
  coarse rate grid, or netting. A market that is never reset did not work at all.
* The paper's 2.03 million is reproduced under the noise the supplement states for reset records: independent observation noise at each lag. If the noise is
  instead news that feeds back through the market, as in the paper's price equation, the same test needs about 6.75 million, 3.3 times as many.

## A. The theorem under its own assumptions (12,000 random populations, 1-50 units, ties and near-ties included)
| claim | result |
|---|---|
| (i) buy sweep gives number and sizes exactly | 12,000 of 12,000 |
| (i) sell side | 12,000 of 12,000 |
| (i) sweep stopped at Theta: sizes below, number at or above | 12,000 of 12,000 |
| (ii) pooled base returns exactly the net sizes | 12,000 of 12,000 |
| (ii) pooled base also gives the right number of buyers (not claimed) | 857 of 12,000 |
| (ii) equal nets at every history: largest gap between the two tapes | 2e-13 (billed separately: 1.9); 200 pairs, 300 periods |
| (iii) equal rates: slope is minus the difference of counts | 12,000 of 12,000 |
| (iii) an added pair (g,-g) is invisible | 12,000 of 12,000 |
| (iii) equal rates give a wrong number of buyers | 11,483 of 12,000: every population with a seller |
| (v) dormant units change the count found | 0 of 11,067 populations that have them |
| base order (ii): firm-by-firm rates at the fine base give firm nets | 12,000 of 12,000 |
| other frictions: bend at m_i with jump 1/c_i | 12,000 of 12,000 |
| rule: flow moved inside a shared unit is invisible / between separate units is seen by the two sweeps | 2,000 / 2,000 of 2,000 |

(iv) Noise bound, 9,000 populations, 4,000 draws each, noise 0.1, 1 and 10:

| beta | mean coverage | worst population | needed | rounding right at the stated n0: mean, worst | at half the stated n0: mean, worst |
|---|---|---|---|---|---|
| 0.25 | 97.16% | 94.55% | 75% | 96.4%, 94.8% | 86.7%, 75.7% |
| 0.05 | 99.55% | 98.80% | 95% | 99.4%, 98.7% | 94.9%, 87.8% |
| 0.01 | 99.92% | 99.65% | 99% | 99.9%, 99.7% | 98.0%, 93.9% |

No population fell below the stated level. The bound is conservative: at beta = 0.05 about half the stated records already give 95% on average.

## B. Departures
Share of populations recovered. "Count" = right number of buyers; "sizes" = right number and every size within 0.1 (or 0.25) of the truth; sizes run from 0.3 to 2.5.
"Limit" = no noise, or, for B1, B4 and B8, the largest number of records run (about 316,000; 1,000,000 for B4). Records are totals over all rates.
R90 = records at which 90% of populations are recovered; "never" = not within the range run (1e7; for B1, B4, B8 as above).
B1, B4 and B8 use 200 populations (standard error up to 3.5 points), the others 2,000 (up to 1.1).

| departure | count, 1e4 | count, 1e5 | count, limit | sizes .1, 1e5 | sizes .1, limit | sizes .25, limit | mean count error, limit | R90 count | R90 sizes .1 |
|---|---|---|---|---|---|---|---|---|---|
| B0 no departure, noise 0.3 | 100% | 100% | 100% | 100% | 100% | 100% | 0.00 | <= 1,000 | 5,100 |
| B0 no departure, noise 1 | 89% | 100% | 100% | 99% | 100% | 100% | 0.00 | 11,000 | 59,000 |
| B0 no departure, noise 3 | 44% | 92% | 100% | 36% | 100% | 100% | 0.00 | 92,000 | 500,000 |
| B1 full reset before each test, noise 1 | 94% | 100% | 100% | 99% | 100% | 100% | 0.00 | 8,700 | 68,000 |
| B1 price-only reset every 20; sizes at the tests | 91% | 100% | 100% | 98% | 100% | 100% | 0.00 | 9,600 | 64,000 |
|   same; sizes after a full reset (flows 1% larger at tests) | 91% | 100% | 100% | 89% | 93% | 100% | 0.00 | 9,600 | 130,000 |
| B1 price-only reset every 10; sizes at the tests | 90% | 100% | 100% | 98% | 100% | 100% | 0.00 | 11,000 | 63,000 |
|   same; sizes after a full reset (flows 4% larger at tests) | 90% | 100% | 100% | 70% | 74% | 88% | 0.00 | 11,000 | never |
| B1 price-only reset every 5; sizes at the tests | 88% | 100% | 100% | 96% | 99% | 100% | 0.00 | 13,000 | 73,000 |
|   same; sizes after a full reset (flows 12% larger at tests) | 88% | 100% | 100% | 33% | 33% | 56% | 0.00 | 13,000 | never |
| B1 price-only reset every 2; sizes at the tests | 92% | 100% | 100% | 89% | 92% | 94% | 0.00 | 9,200 | 150,000 |
|   same; sizes after a full reset (flows 45% larger at tests) | 92% | 100% | 100% | 2% | 2% | 11% | 0.00 | 9,200 | never |
| B2 10% of units shade by 10% at every rate | 91% | 100% | 100% | 84% | 85% | 100% | 0.00 | 9,700 | never |
| B2 25% of units shade by 10% at every rate | 90% | 100% | 100% | 66% | 66% | 100% | 0.00 | 9,900 | never |
| B2 50% of units shade by 10% at every rate | 90% | 100% | 100% | 46% | 43% | 100% | 0.00 | 10,000 | never |
| B2 100% of units shade by 10% at every rate | 91% | 100% | 100% | 21% | 18% | 100% | 0.00 | 9,500 | never |
| B2 10% of units shade by 30% at every rate | 89% | 100% | 100% | 63% | 64% | 84% | 0.00 | 11,000 | never |
| B2 25% of units shade by 30% at every rate | 89% | 100% | 100% | 32% | 32% | 65% | 0.00 | 11,000 | never |
| B2 50% of units shade by 30% at every rate | 88% | 98% | 99% | 12% | 12% | 39% | 0.01 | 13,000 | never |
| B2 100% of units shade by 30% at every rate | 81% | 94% | 95% | 2% | 1% | 12% | 0.05 | 27,000 | never |
| B2 10% of units shade by 10% only when the rate is positive | 74% | 82% | 84% | 65% | 69% | 84% | 0.16 | never | never |
| B2 25% of units shade by 10% only when the rate is positive | 56% | 62% | 62% | 37% | 39% | 62% | 0.41 | never | never |
| B2 50% of units shade by 10% only when the rate is positive | 41% | 44% | 45% | 16% | 16% | 44% | 0.66 | never | never |
| B2 100% of units shade by 10% only when the rate is positive | 26% | 27% | 27% | 3% | 3% | 26% | 1.11 | never | never |
| B2 10% of units shade by 30% only when the rate is positive | 49% | 51% | 52% | 39% | 39% | 50% | 0.71 | never | never |
| B2 25% of units shade by 30% only when the rate is positive | 28% | 29% | 30% | 12% | 12% | 24% | 1.32 | never | never |
| B2 50% of units shade by 30% only when the rate is positive | 16% | 16% | 16% | 3% | 3% | 8% | 2.10 | never | never |
| B2 100% of units shade by 30% only when the rate is positive | 8% | 8% | 8% | 0% | 0% | 1% | 3.38 | never | never |
| B2 10% of units internalise own impact | 84% | 97% | 98% | 73% | 77% | 95% | 0.02 | 20,000 | never |
| B2 25% of units internalise own impact | 71% | 81% | 82% | 47% | 54% | 78% | 0.18 | never | never |
| B2 50% of units internalise own impact | 48% | 49% | 49% | 24% | 29% | 47% | 0.52 | never | never |
| B2 100% of units internalise own impact | 21% | 21% | 21% | 11% | 15% | 20% | 1.09 | never | never |
| B3 friction log-s.d. 0.05 | 88% | 100% | 100% | 69% | 78% | 100% | 0.00 | 12,000 | never |
| B3 friction log-s.d. 0.1 | 79% | 94% | 96% | 37% | 42% | 88% | 0.04 | 25,000 | never |
| B3 friction log-s.d. 0.2 | 65% | 74% | 76% | 16% | 18% | 54% | 0.25 | never | never |
| B3 friction log-s.d. 0.4 | 45% | 47% | 48% | 9% | 10% | 26% | 0.67 | never | never |
| B3 common friction 0.8, assumed 1 | 18% | 17% | 19% | 3% | 4% | 14% | 1.23 | never | never |
| B3 common friction 0.9, assumed 1 | 41% | 41% | 41% | 11% | 14% | 39% | 0.59 | never | never |
| B3 common friction 1.1, assumed 1 | 49% | 50% | 50% | 19% | 24% | 48% | 0.50 | never | never |
| B3 common friction 1.25, assumed 1 | 21% | 21% | 21% | 10% | 12% | 19% | 1.09 | never | never |
| B4 Gaussian control | 90% | 100% | 100% | 99% | 100% | 100% | 0.00 | 9,800 | 64,000 |
| B4 Student t(5) | 92% | 100% | 100% | 100% | 100% | 100% | 0.00 | 9,300 | 58,000 |
| B4 Student t(3) | 88% | 100% | 100% | 98% | 100% | 100% | 0.00 | 12,000 | 68,000 |
| B5 rate step 0.05 | 75% | 100% | 100% | 95% | 100% | 100% | 0.00 | 22,000 | 86,000 |
| B5 rate step 0.1 | 90% | 100% | 100% | 99% | 100% | 100% | 0.00 | 9,800 | 58,000 |
| B5 rate step 0.2 | 87% | 100% | 100% | 92% | 96% | 100% | 0.00 | 13,000 | 81,000 |
| B5 rate step 0.3 | 100% | 100% | 100% | 64% | 69% | 100% | 0.00 | 4,000 | never |
| B5 rate step 0.5 | 79% | 78% | 78% | 38% | 40% | 74% | 0.22 | never | never |
| B5 rate step 1 | 16% | 17% | 16% | 12% | 12% | 14% | 1.46 | never | never |
| B5 rate step 2 | 4% | 4% | 4% | 3% | 3% | 3% | 3.03 | never | never |
| B6 flows vary 5% per record, common | 89% | 100% | 100% | 95% | 100% | 100% | 0.00 | 11,000 | 79,000 |
| B6 flows vary 10% per record, common | 87% | 100% | 100% | 73% | 90% | 100% | 0.00 | 13,000 | never |
| B6 flows vary 20% per record, common | 80% | 100% | 100% | 34% | 49% | 93% | 0.00 | 21,000 | never |
| B6 flows vary 40% per record, common | 63% | 89% | 96% | 12% | 18% | 45% | 0.04 | 120,000 | never |
| B6 flows vary 5% per record, independent | 90% | 100% | 100% | 95% | 100% | 100% | 0.00 | 10,000 | 80,000 |
| B6 flows vary 10% per record, independent | 88% | 100% | 100% | 76% | 90% | 100% | 0.00 | 12,000 | never |
| B6 flows vary 20% per record, independent | 82% | 100% | 100% | 36% | 49% | 93% | 0.00 | 18,000 | never |
| B6 flows vary 40% per record, independent | 64% | 90% | 96% | 15% | 18% | 45% | 0.04 | 96,000 | never |
| B7 firms of 2: firms' net sizes | 74% | 84% | 84% | 83% | 84% | 84% | 0.17 | never | never |
| B7 firms of 3: firms' net sizes | 76% | 90% | 90% | 87% | 90% | 90% | 0.10 | 3,200,000 | 3,200,000 |
| B7 firms of 5: firms' net sizes | 71% | 92% | 91% | 85% | 91% | 91% | 0.09 | 56,000 | 240,000 |
| B8 mild, all together | 88% | 100% | 100% | 55% | 62% | 98% | 0.01 | 12,000 | never |
| B8 mild, all together, pairs netted: net sizes | 80% | 87% | 88% | 55% | 60% | 86% | 0.12 | never | never |
| B8 mild, all together, pairs netted: strategies | 34% | 36% | 36% | 24% | 24% | 30% | 1.26 | never | never |
| B8 strong, all together | 92% | 96% | 97% | 12% | 13% | 50% | 0.03 | 8,800 | never |
| B8 strong, all together, pairs netted: net sizes | 86% | 90% | 90% | 16% | 18% | 46% | 0.12 | 320,000 | never |
| B8 strong, all together, pairs netted: strategies | 32% | 34% | 34% | 8% | 8% | 15% | 1.27 | never | never |

**B1, no resets.** One continuing market, 320,000 periods, rate redrawn every period, 100 populations. Flows are then small: noise relative to flow size is on
average 15 times that in the reset design. Even with the news noise removed from the records, conditioning on the last one or two prices leaves too much variation in
history.

| records used | share kept | count | sizes .1 | count, news noise removed | sizes .1, news noise removed |
|---|---|---|---|---|---|
| all periods | 99.4% | 22% | 1% | 17% | 1% |
| last price within 10pct | 2.7% | 7% | 0% | 59% | 11% |
| last two prices within 10pct | 0.4% | 6% | 0% | 65% | 13% |

**B4, bound (iv) with heavy tails.** Miss rates (nominal beta in the header; 400,000 draws). The bound assumes Gaussian noise. With t(3) and t(5) noise it fails at
beta = 0.001 for small n0. Recovery rates barely change.

| noise | n0 | 5% | 1% | 0.1% |
|---|---|---|---|---|
| normal | 2 | 0.68% | 0.12% | 0.012% |
| normal | 10 | 0.65% | 0.11% | 0.009% |
| normal | 100 | 0.66% | 0.12% | 0.010% |
| t(5) | 2 | 1.20% | 0.45% | 0.151% |
| t(5) | 10 | 0.84% | 0.21% | 0.042% |
| t(5) | 100 | 0.68% | 0.12% | 0.013% |
| t(3) | 2 | 1.53% | 0.83% | 0.435% |
| t(3) | 10 | 1.20% | 0.54% | 0.252% |
| t(3) | 100 | 0.88% | 0.28% | 0.103% |

**B7, netting inside firms (no noise).**

| strategies per firm | net sizes exact | buying strategies | units found | mean ratio | count equal | net buy volume / gross buy volume |
|---|---|---|---|---|---|---|
| 2 | 100% | 4.2 | 2.1 | 49% | 10.9% | 73% |
| 3 | 100% | 6.2 | 2.2 | 33% | 2.1% | 63% |
| 5 | 100% | 10.5 | 2.3 | 21% | 0.1% | 54% |

With noise the count estimator misses some net sizes, because a net can be smaller than the assumed smallest size 0.3.

**Reading the table.**
* The count estimator is helped by knowing that no buyer is smaller than 0.3. Without that knowledge it would have to use closer rates and more records.
* Price-only resets do not harm the count, but the sizes are those at the disturbed history, not after a full reset.
* Shading at every rate leaves the count nearly intact and returns the shaded sizes. Shading only when taxed ruins the count, because the drop at the first positive rate looks like extra units.
* The strong joint case has a better count than some single departures because its wider rate step averages out noise. Its sizes are poor.

## C. Hard pair
Smallest number of records with both errors at most 1/4 (or 5%).

| K | spacing | no kink, idealised, 1/4 | same, 5% | no kink, closed loop, 1/4, simulated | same, exact information | closed loop, 5%, exact information | kink, 1/4 | kink, 5% | pooled kink, closed loop, 1/4 (information-based) |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 0.3 | 9 | 49 | 29 | 29 | 173 | 2 | 7 | 3e+07 |
| 2 | 0.2 | 97 | 583 | 315 | 330 | 1,962 | 2 | 7 | 6e+10 |
| 2 | 0.1 | 5,772 | 34,507 | 19,631 | 19,202 | 114,195 | 2 | 7 | none found |
| 2 | 0.05 | 347,632 | 2,037,465 | 938,544 | 1,134,813 | 6,748,825 | 2 | 7 | none found |
| 2 | 0.025 | 20,987,675 | 125,011,459 | - | - | - | 2 | 7 | - |
| 2 | 0.0125 | 1,317,651,513 | 7,778,871,297 | - | - | - | 2 | 7 | - |
| 3 | 0.3 | 796 | 4,706 | 2,929 | 3,052 | 18,152 | 3 | 16 | 3e+08 |
| 3 | 0.2 | 62,544 | 367,660 | - | - | - | 3 | 16 | - |
| 3 | 0.1 | 68,335,322 | 407,279,664 | - | - | - | 3 | 16 | - |
| 3 | 0.05 | 67,462,389,316 | 398,932,916,469 | - | - | - | 3 | 16 | - |

* Paper: 2.03e6 at 5% (K=2, spacing 0.05). Simulated: 2,037,465.
* Paper: 7 tests at 5% with the per-unit kink. Simulated: 7 (error 4.97% at 7, 6.37% at 6). At 1/4: 2 (one record gives 26.6%).
  First responses do not involve the memory rates, so these numbers are simulated once and hold at every spacing.
* Exponent of the spacing between 0.1 and the smallest spacing run: -5.93 for K=2 (paper: -6) and -9.95 for K=3 (paper: -10).
* Pooled kink: first responses have equal means, so they carry no information. Over 30 periods the information is positive but tiny, and it comes from rare large shocks,
  so the simulated values are rough; at spacings of 0.1 and below none was found in 800,000 records. This is for the one rate W/u_K.
* Closed loop, spacing 0.05: errors 0.277 and 0.177 at 1,133,472 records (300 experiments per population). The fitted 938,544 has a standard error of roughly 15%.
* The two columns differ only in the noise. The supplement defines reset records by independent N(0, sigma^2) noise on every lag, so 2.03 million is right as defined;
  the paragraph that derives it (the DGP of the intervention figure) does not repeat this. The rate in the spacing is the same in both.

## Second check
Separately written estimator: same count in 300 of 300 noisy samples, sizes equal to 1e-15. A scan of every integer rate agrees in 200 of 200 populations. A unit's
problem solved numerically matches the soft threshold to 6e-08. Record-by-record noise gives recovery rates within |z| = 1.5 of the main run. Closed-form nodes give 2,026,828 for the 2.03 million.
Both checks were written by the same author (an AI agent), so they protect against coding slips, not against a shared misreading.

## Amendments after the full run
1. `extra_c3.py`: the specified direct closed-loop run at spacing 0.05 without a kink was skipped by a cost guard in `sim.py`. It was run afterwards, first with 150 and then with the
   specified 300 experiments (the first 150 are included). The exact information calculation was added to explain the gap to 2.03 million; it was not in the specification.
2. `extra_a6.py`: the check that flow moved between separate units is seen looked only at the buy sweep, and reported 1,809 of 2,000. In all 191 others both
   units were sellers. The rule asks for both sweeps; with both, all 2,000 are separated.
The frozen files were not changed (`shasum -a 256 -c SPEC.sha256`).
