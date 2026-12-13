# Revision 90: correspondence note

Main Theorem 7.3 (`n:eqcut`) and Online Supplement Proposition S16.1 (`prop:principalbarrier`), 12 December 2026. Namespace
`Paper1Revision90`; files `PublicationRevision90a.lean` to `90f`, and `90`. Every declaration compiles with `-DwarningAsError=true` and depends
only on `propext`, `Classical.choice` and `Quot.sound` (`PublicationRevision90Axioms.lean`, 68 theorems). The files were written with an AI
tool; this note compares them with the printed text and is not independent review.

Definitions. `Primitives`: `0 ≤ ā < 1`, `A, σ_F, σ_ξ > 0`. `dealerFloor` is `D_min = ā + 2Aσ_Fσ_ξ`. `postCutF a A sF sX θ S D` is `F(D; θ)` for a
population with Stieltjes transform `S`. `LargestRoot … lo S D`: `D` is the largest zero of `F(·; θ)` on `(lo, 1]`. `transformOf g Q z` is
`∫ g(r)/(z-r) dQ(r)`. `MatchedTo n Q_A Q_B`: equal integrals of every polynomial of degree at most `n`. `loopBudget`: the budget of a closed loop.

| Printed clause | Lean name | Hypotheses that differ from the printed ones | Stays on paper |
|---|---|---|---|
| 7.3(i), the formula at every root, `θ ∈ [0,1]` | `main_7_3_i` | at least one group; memory rates below one; valid at every real `θ` at which the equation has a root, including `θ = 0` | - |
| 7.3(i), roots are the post-cut equilibria | `post_cut_equilibrium` | `θ > 0` (at `θ = 0` there is no feedback and the root is `1`) | - |
| 7.3(i), two populations share every pre-cut object and differ after the cut | `main_7_3_i_example` | an existence statement; the example is not the paper's numerical one: `ā = 2/5`, `A = 1/5`, `σ_F = 3/5`, `σ_ξ = 1`, pre-cut principal root `4/5`, `θ = 1464/2275` | the decimal values quoted after the theorem and in Section S16 (ball arithmetic) |
| 7.3(ii), strictly decreasing | `main_7_3_ii`, item 1 | none | - |
| 7.3(ii), a smaller cut scale: largest root above every root, lower budget | `main_7_3_ii`, item 2 | none; the existence of the largest root at `θ'` is a conclusion; `θ' = 0` included | - |
| 7.3(ii), near a root with negative or positive slope | `main_7_3_ii`, items 3 and 4 | none | - |
| 7.3(iii) | `main_7_3_iii` (fixed compact neighbourhood of analyticity), `main_7_3_iii_at` (`g` analytic at `r_c`) | none added. `Q_A`, `Q_B` are finite positive measures on the window, not only finite sums. The four hypotheses listed in the claim register are now conclusions or derived, see below | - |
| 7.3(iii), with the budgets of the equilibria of finite populations | `main_7_3_iii_finite` | none | - |
| 7.3(iii), "the hard pairs are of this form" | `hardPair_form` (pairs of 5.3(iv), `g(r) = (D-r)/(D-ā)`); `costPair_form` (pairs of Theorem 6.1, `g = 1`) | - | - |
| 7.3(iv) | `main_7_3_iv` | finite populations; `Paper1Revision93.main_7_3_iv_measure` has every positive population and is the reference for this part | - |
| S16.1 | `supp_S16_1` (positive finite measures), `supp_S16_1_finite` (finite populations, with the coefficients, budget and price response of the equilibrium) | none added; `K ≥ 1`. The test clause is stated for records of any finite length and for complete responses | the closing remark of the proof (constants stay fixed as `Δη → 0` when the limiting economy has a simple principal root) except for the small-weight case in `small_weight` |

What was a hypothesis before and is derived now, for (iii).

1. The bound on the `(2K-1)`th derivative of `g(r)/(z-r)`: `quotient_derivative_bound` (Leibniz, with `k!/μ^{k+1}` for the resolvent), uniform in
   the window and in `z`.
2. `S_{M_A}(1) ≥ W_min min g`: `transform_one_lower`.
3. Existence of the largest post-cut root of `M_B` and its location in `[D_θ - δ₁, 1]`: `exists_largest_root`, `post_cut_perturbation`. No slope bound
   on `F` for `M_B` is used.
4. The smallness conditions: one threshold `Δ₀ > 0`. `Δ₀` and `C` are chosen after `K`, `g` with its interval, `ν, δ₁, μ, W_min, W̄` and the dealer
   primitives, and before `r̄`, `r_c`, `Δη`, the measures, the cut `θ ∈ [0,1]` and the roots.

Order of quantifiers in S16.1: `C` and `c` are chosen after the same data together with `r̄` and `m`, and before `r_c`, `Δη`, the populations, the roots,
`N`, `T`, `σ²` and the test. No upper bound on `Δη` is assumed.

7.3(iv) and Revision 85. `Paper1Revision85.error_rate_on_equilibrium` has a free search floor `f`, a level `β ∈ (0,1)` and the conclusion
"failure probability at most `β`". The printed clause has `f = max(D_min, r̄) + μ` and success probability at least `1 - 2β` for `β ∈ (0, 1/2)`.
`main_7_3_iv` is the printed form; it is the older theorem at level `2β`, together with the case `f ≥ 1`, in which no population satisfies the
hypotheses. An undefined estimate counts as a failure, so the fallback value plays no role.

The hypotheses can be met: `hypotheses_met`. For all primitives with `D_min < 1` (equivalently `Λ₀ > 0`), every `K ≥ 2`, every center and all small
`Δη` the scaled Gauss and Gauss-Radau rules satisfy every hypothesis of 7.3(iii) at `θ = 1` and of S16.1.

Remarks on the printed text.

1. In 7.3(iii), "analytic near `r_c + Δη[-1,1]`" has to mean a neighbourhood that does not shrink with `Δη`. The constants depend on `g` through its
   bounds on that fixed neighbourhood.
2. S16.1 still ends with "Proved on paper only." in the printed statement; that sentence no longer holds.
3. The largest root may be sought on `(max(D_min, max r_i), 1]` or on `(max(D_min, r̄), 1]`. The theorems cover both, because the root of `M_A`, and then
   that of `M_B`, lies above the larger of the two left ends.
