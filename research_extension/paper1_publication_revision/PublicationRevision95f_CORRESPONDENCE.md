# Revision 95f: correspondence note

Certificates for numbers that the paper prints in examples, captions and tables and that follow from its formulas
(13 December 2026). Third box of 95E and fixtures N01 to N14 of the plan. Namespace `Paper1Revision95F`, 19 files:

| File | Content |
|---|---|
| `95f1` | interval arithmetic on integers with scale `2^110`, evaluated by the Lean kernel |
| `95f2` | enclosures of `log`, `exp` and the normal distribution function from Taylor polynomials with proved remainders |
| `95f3`, `95f4` | convexity of the dealer equation; root certificates that also exclude every other admissible root |
| `95f5`, `95f14` | the dealer examples: roots, budgets, slopes, the fold, the capacity threshold |
| `95f6`, `95f7`, `95f10`, `95f11` | price responses, test errors, sample counts, the fee example, the memory cutoff |
| `95f8`, `95f9`, `95f15`, `95f17`, `95f18` | stationary covariances, determinants, definiteness, the history exhibit |
| `95f12`, `95f19` | the stakes table |
| `95f13` | the exponents `gamma` and `h` |
| `95f16` | buying after reading the prices; the largest added value |

Every file compiles with warnings as errors. `PublicationRevision95fAxioms.lean` prints the axioms of all theorems: each uses
only `propext`, `Classical.choice` and `Quot.sound`, or a part of them. There is no `native_decide` and no floating-point
number in a proof; the kernel checks the integer computations (`decide +kernel`). Python was used only to guess brackets and
approximate solutions, which Lean then checks. The files were written with an AI tool; this note compares them with the
printed text and is not independent review.

Files `95f20` to `95f26` continue this part and close the last column of the rows on the stakes scale and on the purchase
probability; see `PublicationRevision95f20_CORRESPONDENCE.md`.

## Reading the statements

* `|x - p| ≤ e`, with `e` half a unit of the last printed digit of `p`, is the rounding statement. Where the paper rounds
  down or up (history exhibit), the statement is the printed inequality.
* `In x I` says that the real number `x` lies in the integer interval `I`; it occurs only in intermediate theorems.
* `TwoRoots ... D1 D2`: the admissible roots of `F(·; theta)` are exactly `D1 < D2`, with admissible meaning above `D_min`
  and above every memory, and at most one. `IsPrincipal`: the largest admissible root.
* `gW`, `gR` (`rW`, `rR`): weights and memories of the Gauss (Gauss-Radau) economy of the realization. `bud` is the budget of
  Main Theorem 7.3(i), which equals the budget of the reduced form at a root (`reduced_eq_post`); `slo` is the derivative of
  `F` (`hasDerivAt_Fcut`).
* `priceRec N`, `reportRec k`, `bothRec N k`: laws of `N` price responses of 30 dates, of `k` reports, and of both, with
  independent normal errors of standard deviation `0.01`. `feeLoss` is the loss table of the fee example, `b0` and `b1` its
  gaps. `lawRisk` is `R(E)` of Revision 87.
* `historyRec M rp tau e`: law, in economy `e`, of `M + 5` consecutive stationary prices and of the reports `rp`, as the normal
  law with the covariances of the stationary path (`hist_moments`). The exhibit has `M = 995`.

## Dealer examples

| Printed clause | Lean name | Difference from the text | What stays on paper |
|---|---|---|---|
| both equilibrium roots of the realization, their slopes | `both_roots` | `A = 16/85`, printed `0.18824` | none |
| differences `1.6e-3`, `2.4e-4`, `3.2e-5` of the principal roots | `principal_root_gaps` | none | none |
| 50% cut: `0.650` to `0.487` (`0.557`), `0.755` to `0.913`; roots `0.954`, `0.702` | `half_cut_gauss` | none | none |
| second example: `0.9533`, `0.6871`, weights, `0.6379`, `0.6286`, `16%` | `second_example` | none | none |
| check (f): `0.979`, `0.94`, `0.670`, `0.650` | `f_gauss`, `f_radau`, `f_constructed` | none | none |
| realization of Table tab:returnsvserrors | `returns_realization`, `returns_bounds` | none | the simulated errors |
| one-group example, `rho = 3`, `sqrt(15/7)`, `1.1` | `one_group_root`, `one_group_example` | none | none |
| `lambda_crit = 1.468`, `27.99`, `D_crit = 0.889` and the branch values | `fold_threshold`, `fold_upper_bound`, `fold_at_threshold`, `fold_row_*` | the threshold is enclosed in an interval of length `4e-13`; the other statements hold for every load in it | none |
| `A* = 0.2547`; none at `A = 0.26` | `capacity_threshold` | none | none |

## Budgets, stakes and counts

| Printed clause | Lean name | Difference from the text | What stays on paper |
|---|---|---|---|
| budgets of the two-class pair | `cut_budgets`, `Paper1Revision87.printed_pair` | none | none |
| Table tab:stakes, budgets, ceilings, `theta`, shares, misses | `stakes_identities`, `stakes_budgets`, `stakes_cut` | `62.5%` is printed `63%` (exact tie) | none |
| Table tab:stakes, variances | `stakes_variance_*` | the variance is the first entry of the only solution of the covariance equation | that this is the variance of the path is `Paper1Revision87.stationary_covariance`, whose hypotheses are those of a stationary path |
| Table tab:stakes, scale `1/(2I)` | `stakes_scale` | `I` is half the stationary mean square of the difference of the two one-step predictors | that this is the divergence rate of the two price records |
| 25, 100, 400, 1,603 tagged resets | `cutoff_counts` | exact smallest counts for both errors at most 5% | none |
| budgets `0.40`, `0.50` around `0.45` | `cutoff_budgets` | none | none |
| `2.31e-3`, `2.03e6`, `0.106`, `0.039` | `small_numbers`, `price_test_count`, `report_test_errors` | the exact count is 2,026,833 | none |

## The fee example

| Printed clause | Lean name | Difference from the text | What stays on paper |
|---|---|---|---|
| losses, `5.32`, `0.004807` | `feeLoss_printed`, `small_numbers` | none | none |
| Table tab:fee | `fee_row_*`, `report_risk` | rows `2.03e6` and `2.34e6` are at `N = 2,026,833` and `2,341,065` | none |
| `-0.000219`, `+0.000208` | `two_contracts` | none | none |
| six correlations, `0.0016` | `correlated_values` | stated for the two normalized scores | that a vector record with correlated errors reduces to its score |
| largest added value `0.00405` near `7.8e4` | `largest_added_value` | bound for every `N`, value at `N = 78,000` | the exact maximizer |
| band `0.2492`, `0.9585` | `purchase_band` | none | none |
| purchase probability `0.39` | `purchase_probability` | for the normalized price score | that the posterior of the price record is that of its score |
| gain `0.001030` | none | | all of it |
| `0.81`, `0.86` | `unit_cost_thresholds` | none | none |

## The history exhibit

| Printed clause | Lean name | Difference from the text | What stays on paper |
|---|---|---|---|
| `P = F P F^T + G G^T`, lagged covariances, the covariances of the variables | `statCov_unique`, `lag_enc`, `hist_moments` | none | that a stationary path driven by normal news is jointly normal |
| `C0 - C1` positive definite for the reports; ratios `4.07, 3.99, 3.70, 3.03`; worth nothing | `alone_diff`, `alone_worthless` | closes the two hypotheses of `Paper1Revision87.reports_alone_worthless` | none |
| affinities and joint risks of Table tab:history | `affinities`, `joint_risk` | none | none |
| price-only risk at least `0.004804` | `path_tv`, `price_risk_floor` | through the total variation distance, at most `0.00042`, and not through the divergence | the divergence `3.1595e-7` |
| values and net gains of Tables tab:history and tab:historyfees | `history_table`, `history_fees`, `history_dashes` | none | none |
| `0.00181`, `0.00103`, `0.00232`; wrong labels; priors | `history_sensitivity`, `history_wrong_labels`, `history_other_priors` | none | none |
| a delay costs nothing in information | none | | all of it |

The distance of the two laws of 1,000 prices is bounded in two steps. The prices of economy 0 are the prices of economy 1 after
each news term has been raised by the difference of the two one-step predictors, whose mean square is `6.4e-10` (`rows_shift`,
`shiftN_size`, `pred_gap`); the starting states differ by the distance of two normal laws on `R^3` (`tvDist_sq_le_affinity`).

## Exponents

`exponent_pairs`, `exponent_pairs_07`, `returns_exponents` and `truncation_exponents` enclose `gamma` and the elliptic formula
`Paper1Revision35.hSlit` of the supplement, rewritten without singular integrals (`hSlit_eq_ellInt`). Each pair also has
`gamma < h`.

## Fixtures of the plan

| Fixture | Where |
|---|---|
| N01 | `feeLoss_printed`, `b0_pos`, `b1_pos` |
| N02 | `two_contracts`, `purchase_probability` (score); the gain `0.001030` is open |
| N03 | `correlated_values` |
| N04 | `history_table`, `alone_worthless` |
| N05 | `history_dashes`, `history_sensitivity`, `history_fees` |
| N06, N07 | not numbers; not done here |
| N08 to N11 | computed from simulated records; not done here |
| N12 | `cutoff_counts`, `cutoff_budgets` |
| N13 | `twoRoots_cert`, `principal_cert`, `both_roots`, `one_group_example`, `fold_threshold` |
| N14 | `exponent_pairs`, `exponent_pairs_07`, `returns_exponents`; the modulus slopes are open |

## Remarks on the printed text

No printed number covered here was found wrong in its last digit. Two row labels of Table tab:fee are rounded counts: with
exactly 2,030,000 responses the entries of the row `2.03e6` would be `0.001012`, `0.000846`, `0.000222`
(`fee_row_at_2030000`). The numbers not reached are listed as OPEN in `validation/paper1/lean_full/numerical.json`.

The stored radius `0.002` of the first certificate case in `targets_and_roots.py` uses the slope bound `0.5`, while the slope
at the left end of that bracket is `0.394` (`bracket_slope`). No printed number rests on it: the Technical Appendix prints the
root `0.8672`, certified here without that bound, and says that the script certifies the larger of the two roots, which also
holds with the bound `0.39`.
