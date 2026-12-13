# Revision 92: correspondence note

A general population of memory rates and the transfer from finite populations (12 December 2026). Files
`PublicationRevision92a.lean` (measures), `PublicationRevision92b.lean` (processes), `PublicationRevision92.lean` (transfer);
namespace `Paper1Revision92`. Every declaration compiles with `-DwarningAsError=true` and depends only on `propext`,
`Classical.choice` and `Quot.sound` (`PublicationRevision92Axioms.lean`, 96 theorems). The files were written with an AI
tool; this note compares them with the printed text and is not independent review.

| Lean declaration | What it proves or defines | Printed counterpart |
|---|---|---|
| `Population b M` (definition) | `M` is a finite positive Borel measure on the reals with no mass outside `[0, b]` | "positive population with memory rates at most `r̄`", merged measure `M` |
| `moment`, `stieltjes`, `tilt`, `measureTap`, `measureAR` (definitions) | `k_j = ∫ r^j dM`, `S_M(z) = ∫ 1/(z-r) dM`, the effective measure with density `(D-a)/(D-r)`, the taps in equilibrium and at fixed impact | Sections 4 to 7, Theorem 5.3(i) |
| `atoms`, `integral_atoms`, `mass_atoms`, `moment_atoms`, `stieltjes_atoms`, `tilt_moment_atoms`, `tilt_stieltjes_atoms`, `measureTap_atoms`, `measureAR_atoms`, `measureCutClass_atoms`, `measureCutBudget_atoms` | on `∑ w_i δ_{r_i}`, `w_i ≥ 0`, the definitions are the finite formulas of Revisions 33, 40 and 84 | finite `K` |
| `atoms_filter_ne_zero`, `atoms_merge` | groups of weight zero can be dropped, groups with equal rates merge | Supplement, `thm:merged` |
| `moment_nonneg`, `moment_le`, `moment_hasSum`, `moment_hasSum_one`, `moment_tail`, `stieltjes_mass_bounds`, `stieltjes_hasDerivAt` | `0 ≤ k_j ≤ W b^j`, `∑ k_j z^{-(j+1)} = S_M(z)`, the tail `W b^L/(1-b)`, `W ≤ S_M ≤ W/μ`, the derivative under the integral | used in Sections 6 and 7 |
| `measureTap_nonneg`, `measureTap_tsum`, `measureAR_tsum`, `measureTap_zero` | nonnegative taps, their sum is the budget, `φ_0 = 1 + a - D` at a root | Theorem 7.3(iv) |
| `finite_quadrature` | for finitely many continuous functions on `[0, b]` a finite population with the same weight and the same integrals, exactly | not printed |
| `uniform_transform_net` | a finite list of integrals controls `S_M` and `S_M'` uniformly on `[b+μ, 1]` | not printed |
| `MeasurePath`, `MeasureStationaryPath` (definitions) | inventory accounting, equilibrium price and group recursions on the two-sided time line, integrals over `M` in place of sums | Theorem 5.1 |
| `MeasurePath.reduced`, `MeasurePath.eq_filter`, `measurePath_exists` | reduced form; uniqueness and existence of the solution with bounded second moments | Theorem 5.3(i) |
| `MeasureStationaryPath.isFilter`, `IsFilter.record_law`, `IsFilter.pair_law`, `IsFilter.return_law`, `errorRecord_law_measure` | the Gaussian laws of the pricing-error record and of the returns | "the stationary record" |
| `MeasureStationaryPath.toStationaryPath`, `MeasureStationaryLoop.toStationaryLoop` | on an atomic population with positive weights the processes are those of Revisions 82 and 85 | finite `K` |
| `MeasureLoopPath`, `MeasureStationaryLoop`, `MeasureLoopPath.eq_filter`, `measureLoopPath_exists`, `loop_record_law_measure` | the same for the loop at fixed impact without probe | equation (1) |
| `gaussian_limit_bound` | a probability bound for any event, measurable or not, passes from `N(0, T_k)` to `N(0, S)` when `T_k → S`, `S` positive definite | not printed |
| `cutClass_approx`, `cutClass_sequence`, `cutClass_error_transfer`, `cutClass_return_transfer`, `passive_transfer` | a bound that holds for the finite populations of the class (slope margin `ν/2`) holds for every Borel population of the class | not printed |
| `equilibrium_process_exists_measure`, `loop_process_exists_measure` | every population of the class has a stationary process | not printed |

Choices to know about
- The flow `u r t` of the groups with memory rate `r` is per unit of weight and is an element of `L²(P)`; the integrals over the
  population are Bochner integrals in `L²(P)`. A version with flows that are jointly measurable in `(r, ω)` and integrals
  taken for each `ω` is not proved to be equivalent. The records (prices, pricing errors, returns) are ordinary processes.
- The group recursion and the bound on second moments are required for almost every `r` only. Measurability in `r` is not
  assumed; it follows.
- In the loop, `y r t` is the signal of the groups with rate `r`, and gross weight is `M(dr)/(1-r)`.

Not here: that equal moments imply equal measures (plan item 92.3), and the complex transform off the support. Nothing in
Revisions 93 and 94 uses them.
