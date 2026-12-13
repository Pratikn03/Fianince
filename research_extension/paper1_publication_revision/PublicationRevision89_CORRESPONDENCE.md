# Revision 89: correspondence note

Inventory equilibrium from the model (12 December 2026). Covers Main Theorem 5.1 (`n:thm_inventory`, with its setting
paragraph) and Online Supplement Theorem S3.1 (`thm:inventory`). The second theorem of that section, S3.2, belongs to
Revision 88. Namespace `Paper1Revision89`; files `PublicationRevision89a` to `89e` and `PublicationRevision89` (the final
statements). Every file compiles with `-DwarningAsError=true`, and every theorem listed in
`PublicationRevision89Axioms.lean` depends only on `propext`, `Classical.choice` and `Quot.sound`. The files were written
with an AI tool; this note compares them with the printed text and is not independent review.

## How the model is written

- `Dealers`: `ā ∈ [0, 1)`, `A > 0`, `σ_F > 0`, `σ_ξ > 0`.
- One step (`89a`). From any state `(H, v)`, with `v_i = u_{i,t+1}`, inventory moves by `H' = ā H - (∑ v_i + ξ)`, trades by
  `u'_i = r_i v_i + w_i x'`, and `x'` satisfies the pricing law at the new state. The law contains `u'`, hence `x'` itself.
- `dealerUtility`: `E[-exp(-A W)]`, where the dealer buys `h` at `p_t` and sells the shares `ā` and `1 - ā` at `p_{t+1}`.
- `ClearsEverywhere`: at every state `H` maximizes this utility, and `V` is the variance of the next price. The
  first-order condition is a theorem (`demand_iff`, both directions), not part of the definition.
- `StationaryEconomy` (`89c`): processes on the whole time line with inventory accounting, the groups' rules and the
  pricing law at every date, finite second moments, a joint law that does not change under shifts, and a filtration of
  dealers' information that contains the current state and is independent of the next shocks.
- `IsEquilibrium`: `ClearsEverywhere`, and a `StationaryEconomy` exists. Neither the system nor Schur stability is part of
  the definition; both are derived. `IsTuple`: the printed law with `(κ, D)`, `D ≠ 0`, `D ≠ r_i`, is an equilibrium.

## Printed clauses

| Printed clause | Lean name | Differences in the hypotheses |
|---|---|---|
| Setting: `u_{i,t+1} = q_i y_{i,t}` is `r_i u_{i,t} + w_i x_t` | `setting_group_rule` | none |
| Setting: `H_t = (E_t p_{t+1} - p_t)/(A V)`, `V = Var_t(p_{t+1})` | `setting_demand` (every state), `main_5_1_clearing` (conditional expectation and variance given the dealers' information, every date) | derived from CARA utility; `F_t` is any known integrable variable, for example a random walk from date 0 (`fundamental_known`) |
| 5.1(i), equivalence | `main_5_1_i` | at least one group (its weight may be zero); weights of any sign; repeated rates allowed |
| 5.1(i), all linear laws | `main_5_1_i_every_law` | none; any number of groups. Every linear equilibrium has the printed form |
| 5.1(i), impact `κ/D` | `main_5_1_i_impact`, `main_5_1_i_impact_path` | the second measures the surprise in `Y_{t+1}` and in `p_{t+1}` against the conditional expectations |
| 5.1(ii), `D = 1` | `main_5_1_ii_D` | at least one group |
| 5.1(ii), `x_t = ā x_{t-1} + κ Y_t` | `main_5_1_ii_path` | in a stationary economy, where groups with zero weight do not trade |
| 5.1(ii), equation for `κ`, existence, `κ_-` | `main_5_1_ii`, `main_5_1_ii_roots` | none; `κ_-` and `κ_+` are the only two equilibria if `Λ₀ > 0` |
| 5.1(ii), `κ_- ≈ A σ_F²/(1 - ā)` | `main_5_1_ii_approx` | two-sided bound with relative error at most `(2 A σ_F σ_ξ/(1 - ā))²` |
| 5.1(iii), coefficients | `main_5_1_iii`, `main_5_1_iii_reduced` | `D` is not a rate of either population; not needed if no merged weight is zero |
| 5.1(iii), price process | `main_5_1_iii_process` | same shocks: equal paths of pricing error, inventory and total feedback flow; different spaces: equal laws |
| 5.1(iii), `S_M` and `M` | `main_5_1_iii_measure` | `S_M` on any interval `[1, 1 + δ]` determines `M` |
| 5.1(iv), existence, uniqueness, expansions | `main_5_1_iv` parts 1 and 2 | none. Not assumed: `D_min < 1 - δ`, bounds on `κ_-` and its derivatives, distinct rates. Errors are at most `C ε²` with `C` free of the population |
| 5.1(iv), threshold | `main_5_1_iv` parts 1 and 2 | nonnegative weights: one threshold for all populations; any signs: it depends on the rates |
| 5.1(iv), `S_M(1) = ∑ q_i` | `SM_one_eq_sum` | none |
| 5.1(iv), both impacts rise | `main_5_1_iv` parts 3, 4 and 5 | none; for nonnegative weights, not all zero, the threshold does not depend on the rates |
| S3.1(i) | `supp_S3_1_i` | as 5.1(i) |
| S3.1(ii) | `supp_S3_1_ii`, `main_5_1_ii_path`, `main_5_1_ii_approx` | as 5.1(ii) |
| S3.1(iii) | `supp_S3_1_iii`, `main_5_1_iii_reduced`, `main_5_1_iii_process` | as 5.1(iii); the printed `G` is `G(z) = z S_M(z)` |
| S3.1(iv) | `supp_S3_1_iv` | "positive feedback" is read as nonnegative weights, not all zero |

## Steps that were on paper

- The computation of `E_t x_{t+1}` and `Var_t`: `freezing`, `condExp_step`, `condVar_step`, `next_price`.
- Necessity of the first equation `D = 1 - κ S_M(D)`: `printed_clears_iff`. It is derived from the market clearing on
  each `u_{i,t+1}`; that `κ ≠ 0` and that the next price is determined are also derived.
- Necessity of Schur stability: `schur_of_economy`. A mode that does not decay is excited by the flow shock
  (`unstable_mode_is_excited`), so its second moment would grow at every date.
- Sufficiency: `economy_exists` builds the stationary economy; `economy_unique` shows there is one for given shocks.

## Where the printed text needs attention

1. **5.1(iii) and S3.1(iii).** "Solely through `S_M`" needs the condition `D ≠ r_i` of part (i) for both populations.
   `zero_weight_group_matters`: at `ā = 1/4`, `A = 1/3`, `σ_F = 1`, `σ_ξ = 3/4`, one group with rate `1/2` and weight
   `1/16` has the equilibrium `κ = 1`, `D = 3/4`, `V = 2`. Add a group with weight zero and rate `3/4`: `M` is the same,
   and no linear law with `κ = 1` clears the market at every state. Suggested wording: "for `D` that is not a memory rate".
   With positive weights the condition holds by itself.
2. **S3.1(iv).** For weights of both signs "small" depends on the memory rates, and "positive feedback raises the impact"
   needs `S_M(1) ≥ c ε`, as Main Theorem 5.1(iv) says. The supplement prints neither. No counterexample is given here.
3. **5.1(i) without groups.** `D` does not enter the law (`no_groups_D_free`), so the equivalence needs `K ≥ 1`.

## Readings and limits

- "Stationary" means strictly stationary with finite second moments and adapted to the dealers' information. Necessity of
  Schur stability uses the finite second moments; a version without them is not proved.
- Both shock variances are positive. With `σ_F = 0` the dealers' problem is degenerate at `κ = 0`.
- `condExp_utility` identifies the state-by-state utility with a conditional expectation when the utility is integrable.
- Clearing at one realized state is not enough for the coefficients: `single_state_is_not_enough`.
- `StationaryEconomy.toStationaryPath` connects these economies to the processes of Revision 82. The choice of the
  principal root among several roots is not part of these two theorems.
- The existing theorem `p1_inventory_small_feedback_uniform` is used, with its extra hypotheses discharged.
