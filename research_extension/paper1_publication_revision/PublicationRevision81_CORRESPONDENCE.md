# Revision 81: correspondence note

Value of a joint record, principal root, and screening steps (12 December 2026). Namespace `Paper1Revision81`; the file
imports only Mathlib. Every declaration below compiles with `-DwarningAsError=true` and depends only on `propext`,
`Classical.choice` and `Quot.sound` (`PublicationRevision81Axioms.lean`, 36 theorems).

This note was written together with the Lean file, before the paper text that will cite it. It compares the Lean
statements with the planned statements and with Main Proposition `n:fee`; check it again when the text is final.

## Notation

Two markets with equal prior probability. `f0`, `f1` are the densities of a record in markets 0 and 1 with respect to a
common measure, `b0` is the cost of the halt in market 0 and `b1` the cost of the throttle in market 1.

* `recordRisk μ b0 b1 f0 f1` is `(1/2) ∫ min (b0 f0) (b1 f1) dμ`, the paper's `R(E)`.
* `ruleLoss μ b0 b1 f0 f1 δ` is `(1/2) ∫ (b0 f0 δ + b1 f1 (1 - δ)) dμ`; `δ` is the probability of the halt.
* `marginalFst ν f0` is the density of `p` and `marginalSnd μ f0` that of `v` when `f0` is the density of `(p, v)` with
  respect to `μ.prod ν`. So `recordRisk (μ.prod ν) ..` is `R(P, V)`, `recordRisk μ .. (marginalFst ν f0) ..` is `R(P)`.
* `conditionalValue ν b0 b1 f0 f1 p` is `min (b0 f0P(p)) (b1 f1P(p)) - ∫ min (b0 f0(p,v)) (b1 f1(p,v)) dν(v)`.

"Nonnegative" densities are nonnegative almost everywhere. Measures are s-finite, which includes every sigma-finite one.
The costs may have any sign unless a row says otherwise.

## Statements

| Part | Lean declaration | What it proves | Hypotheses | What remains on paper |
|---|---|---|---|---|
| 1 | `joint_risk_le_first`, `joint_risk_le_second` | `R(P, V) ≤ R(P)` and `R(P, V) ≤ R(V)` | `f0`, `f1` integrable for the product measure (no sign condition on the densities or the costs) | that the two laws of `(p, v)` have densities with respect to one product measure; more generally Blackwell's comparison for records without such densities |
| 1 | `joint_value_bounds_first`, `joint_value_bounds_second` | `0 ≤ R(P) - R(P,V) ≤ R(P) ≤ min(b0,b1)/2`, and the same with `V` in place of `P` | `b0, b1 ≥ 0`; densities nonnegative, integrable, with integral one | as above |
| 1 | `record_risk_nonneg`, `record_risk_le_half_min` | `R ≥ 0`; `R ≤ min(b0,b1)/2` for one record on any measure space | first: costs and densities nonnegative; second: densities integrable with integral one | none |
| 2 | `record_risk_le_rule_loss` | every randomized rule has `ruleLoss ≥ R` | densities integrable; `δ` measurable with values in `[0, 1]` | that a supervisor's decision rule is such a `δ` |
| 2 | `bayes_rule_attains_risk` | equality for the rule `bayesRule` that picks the smaller term | none | none |
| 2 | `risk_is_least_loss` | `R` is the least element of the set of expected excess losses of measurable rules with values in `[0, 1]` | densities measurable and integrable | none beyond the two rows above |
| 2 | `rule_loss_eq_law_loss` | `ruleLoss = (b0 E_{P0} δ + b1 (1 - E_{P1} δ)) / 2` with `P_i` the measure with density `f_i` | densities measurable, nonnegative, integrable; `f1` integrates to one | the right side is written out as in `Paper1Revision52.decisionLoss` (`PublicationRevision52b.lean`); that file is not imported, so the identification with it is by reading the two formulas |
| 3 | `conditional_value_nonneg`, `conditional_value_nonneg_ae` | the conditional value is nonnegative at every `p` with integrable sections, hence at almost every `p` | densities integrable | the value is not divided by the density of `p`; division by the positive number `(f0P(p) + f1P(p))/2` gives twice the posterior value and keeps the sign |
| 3 | `integrable_conditional_value`, `integral_conditional_value` | `(1/2) ∫ conditionalValue dμ = R(P) - R(P, V)` | densities integrable | none |
| 3 | `conditional_purchase_ge` | `E[max(g - ψ, 0)] ≥ max(E g - ψ, 0)` | probability measure; `g` integrable; `ψ` any real number (the sign of the fee is not used) | none |
| 3 | `conditional_purchase_record` | `∫ max((1/2) conditionalValue - ψ (f0P + f1P)/2, 0) dμ ≥ max(R(P) - R(P,V) - ψ, 0)` | densities integrable with integral one; `ψ` any real number | that the left side is the gain from buying after seeing `p` and the right side the gain from deciding before |
| 4 | `integral_min_le_affinity`, `record_risk_le_affinity` | `∫ min(b0 f0, b1 f1) ≤ √(b0 b1) ∫ √(f0 f1)`, and `R` at most half of that | `b0, b1 ≥ 0`; densities nonnegative and integrable | the value of the affinity for Gaussian records |
| 5 | `risk_zero_of_dominance`, `risk_zero_of_common_action` | `R = 0` for every record if `b0 = 0` or `b1 = 0`; the same with `b0 = max(H0 - U0, 0)`, `b1 = max(U1 - H1, 0)` when one action is at least as good in both markets | first: `b0, b1 ≥ 0`; both: densities nonnegative | none |
| 5 | `throttle_loss_le_breaching_halt`, `throttle_loss_le_complying_halt` | in one market, `cU ≤ cH + π` when the throttle complies, the halt breaches and `π ≥ max(0, cU - cH)`; `cU ≤ cH` when both comply | loss is opportunity cost plus `π` if the budget is strictly above the ceiling; second statement: `cU ≤ cH` | that the two opportunity costs satisfy `cU ≤ cH` where that is claimed; the combination over the two markets (it is the hypothesis of `risk_zero_of_common_action`) |
| 6 | `convex_pos_of_slope_nonneg` | `F > 0` on `(D, 1]` | `F` strictly convex on `[D, 1]`, `F D = 0`, right derivative `m ≥ 0` at `D` | that the paper's equilibrium function is strictly convex on `[D, 1]` and has that derivative |
| 6 | `root_of_slope_neg` | a zero in the open interval `(D, 1)` | `D < 1`, `F D = 0`, right derivative `m < 0` at `D`, `F` continuous on `[D, 1]`, `F 1 > 0`; convexity is not used | continuity and the sign at `1` for the paper's function |
| 6 | `principal_root_iff` | `D` is the largest zero of `F` in `[D, 1]` if and only if `m ≥ 0` | the hypotheses of the two rows above together | as above |
| 7 | `root_slope_mono`, `root_slope_nonneg_upward` | the slope `1 - (1-d-a)(1+ρ²)/(d(ρ²-1)) - (1/d) Σ c_i r_i/(d+a-r_i)` does not decrease when `a` and `ρ` increase, so a nonnegative slope stays nonnegative | `d > 0`; `c_i, r_i ≥ 0`; `r_i < d + a`; `1 < ρ ≤ ρ'`; `a ≤ a'`; `d + a' ≤ 1` (so `d + a ≤ 1`) | that this expression is the right derivative at the root; `d` and the `c_i` are held fixed, so in the paper's model the statement is about the same root and the same effective weights |
| 8 | `contribution_error_le` | `\|κw/(1-r) - κw'/(1-r')\| ≤ κ\|w-w'\|/(1-rmax) + κW\|r-r'\|/(1-rmax)²` | `κ ≥ 0`, `0 ≤ w' ≤ W`, `r, r' ≤ rmax < 1` (no bound on `w`, no lower bound on `r`, `r'`) | the bounds on `\|w-w'\|` and `\|r-r'\|` from the record |
| 9 | `cutoff_screen` | upper end `θ SU + (1-θ) aU ≤ s̄` implies `θS + (1-θ)a ≤ s̄`; lower end above `s̄` implies the budget is above `s̄` | `S ∈ [SL, SU]`, `a ∈ [aL, aU]`, `θ ∈ [0, 1]` | that the rectangle contains `(S, a)` with the stated probability; the budget formula. The interval step is also `Paper1Decision.budget_band` |

Helper theorems, not meant to be cited: `integrable_min_terms`, `integral_min_le_min_integral`, `record_risk_swap`,
`integrable_rule_terms`, `measurable_bayes_rule`, `integral_pos_part_ge`, `integrable_sqrt_density`.

## Relation to earlier files

* `Paper1Revision52.decision_loss_chain` (`PublicationRevision52b.lean`) bounds the loss of every measurable randomized
  rule below by `min(b, c)/2 · (1 - TV)`, for `b, c > 0`. Part 2 here gives the exact minimum, with its minimizer, when the
  laws have densities. Neither file imports the other.
* `Paper1Decision.price_floor`, `buy_signal` and `no_purchase` are inequalities on real numbers. The two points left on
  paper for Proposition `n:fee` in that file, that `R(E)` is the least expected excess loss and that `R ≤ min(b0,b1)/2`,
  are now `risk_is_least_loss` and `record_risk_le_half_min`; the case of one action at least as good in both markets is
  `risk_zero_of_common_action`. The equivalence "buying lowers expected loss iff `ψ < R(E_P) - R(E_V)`" is the definition
  of the gain rearranged and is not stated in Lean.
