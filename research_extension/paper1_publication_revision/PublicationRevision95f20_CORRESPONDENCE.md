# Revision 95f20 to 95f26: correspondence note

Second part of the number certificates (13 December 2026). It adds tables of the Technical Appendix and the Online Supplement
and closes three steps that `PublicationRevision95f_CORRESPONDENCE.md` left open: the stakes scale as a divergence rate, the
purchase probability for the full price record, and the joint normal law of the history record. Namespace
`Paper1Revision95F`. The files were written with an AI tool; this note compares them with the printed text and is not
independent review.

Every file compiles with warnings as errors. `PublicationRevision95f20Axioms.lean` prints the axioms of all theorems of these
files: each uses only `propext`, `Classical.choice` and `Quot.sound`, or a part of them. There is no `native_decide` and no
floating-point number in a proof. `|x - p| ≤ e`, with `e` half a unit of the last printed digit, is the rounding statement.

## Tables and examples

| Printed | Theorem | What it says | Not covered |
|---|---|---|---|
| T. Appendix Table tab:auditfine | `audit_table_1`, `audit_table_2` | all 48 entries, from `V_C` as defined in Revision 95C (supremum over the policies); the entry `0.000` is positive | none |
| T. Appendix Table tab:mindiscount | `discount_table` | the group separates exactly when the discount factor is at least `d`, and `d` rounds to the entry; "none" where no factor below one works | none |
| T. Appendix Table tab:hetimpact | `hetimpact_table`, `hetimpact_radius_C1`, `hetimpact_radius_C2` | weights, contributions, budgets, spectral radii, smallest moduli | the two rows computed from simulated paths |
| T. Appendix Table tab:aggregation | `aggregation_table` | `rho` and `R^2_n` at `S = 0.75`, from the impulse recursion of one class | the daily estimates and the ratio `S / U` |
| T. Appendix Table tab:lucas | none | | all entries: the retentions solve a fixed-point problem in stationary moments |
| Supplement, table of solved equilibria | `solver_one_group`, `solver_negative`, `solver_two_groups`, `solver_split`, `solver_gauss_pair`, `solver_radau_pair`, `solver_none`, `solver_benchmark`; `radius_*` | `kappa`, `D`, `kappa/D`, spectral radius; second root and slope; no admissible root in the last row | the simulation checks of the residual |
| Supplement, Fragility, Several groups, Existence region | `capacity_*` | no admissible root at `A ≥ p + e`, and one at every `A ≤ p - e`, with `e` half a unit of the last digit of `p` | the 15 cases of the scan; the spectral radii at the threshold |
| Supplement, first-order formula | `small_feedback_005`, `small_feedback_01` | solved and first-order values | the factor `4.5` |
| Supplement, root between two memories | `root_between` | a root that rounds to `0.567` | its spectral radius `0.95`; no root in `(0.9, 1]` |
| Supplement, after prop:tagtargets | `cutoff_budgets_spacing` | `0.4081`, `0.5134`, `0.4009`, `0.5016` | none |
| Supplement Table tab:revisionnumerics | none | | fitted slopes of finite-design information |

The spectral radius is the largest modulus of an eigenvalue of the state recursion (`IsMode`, `IsSpecRadius`), over all complex
eigenvalues. For the solver table the recursion is the reduced form of Theorem S-thm:eqreduced.

## Steps that were open

| Step | Theorem | Statement |
|---|---|---|
| the stakes scale is `1/(2I)` | `rate_exact`, `lyap_sum`, `stakes_rate` | For two stationary price records with the same news variance, the divergence per observation converges to half the sum of squares of the impulse response of the difference of the one-step predictors, which is half the stationary mean square. `stakes_rate` is stated for every pair of stationary price processes of the two economies (`Paper1Revision95A.PassiveEconomy`) |
| the purchase probability | `noisy_score`, `reportValue_indep`, `value_given_prices`, `purchase_full_record` | Given the full record of `30 N` prices, the value of two independent reports (`Paper1Revision87.reportValue`, a conditional expectation) is a function of one normal score. At `10^6` responses it exceeds the fee with probability `0.39` |
| the history record is jointly normal | `Hspan_law`, `state_gram`, `history_law` | Price and orders solve the recursion at every integer date, with second moments bounded over time, independent standard normal news and independent normal reporting errors (`IsHistory`). Then prices and reports have the law `historyRec` used in `history_table`. Stationarity is not assumed separately; it follows |

`Paper1Revision86.passive_record_law` and the theorems of Revision 82 give the law of price records only, so they did not cover
the reports.

## Row labels of Table tab:fee

`fee_row_at_2340000`: at exactly 2,340,000 responses the row reads `0.000790`, `0.000659`; the printed `0.000658` holds at
2,341,065 (`fee_row_234e6`). With `fee_row_at_2030000` this completes the remark on the two rounded labels.

## Still open

The gain `0.001030`, the divergence `3.1595e-7` and the other entries marked OPEN in
`validation/paper1/lean_full/numerical.json`.
