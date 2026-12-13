# Revision 95g: Technical Appendix, Proposition T21.1(iii)

Files `PublicationRevision95g1.lean` to `PublicationRevision95g4.lean`, namespace `Paper1Revision95G`; axiom lists in
`PublicationRevision95gAxioms.lean` (parts 1 to 3) and `PublicationRevision95g4Axioms.lean`. Written with an AI tool. The statements were compared with the TeX by the author of these
files only; this is not independent review. Names without a prefix are in `Paper1Revision95G`.

## Objects

- `Economy`: dealer primitives `(ā, A, σ_F, σ_ξ)`, groups `(w_i, r_i)` with `w_i > 0`, `0 < r_i < 1` (at least one), and a weight
  `w₀ ≥ 0` at memory zero. `Economy.Admissible` adds `0 ≤ ā < 1` and positive `A, σ_F, σ_ξ` (Revision 88).
- `Economy.IsPrincipal θ z`: `z` is the largest root of Main equation (Fcut) on `(max(D_min, max r_i), 1]` (`Paper1Revision90.LargestRoot`).
- `Economy.tap`: the autoregressive coefficients `φ_j` of the pricing error (`Paper1Revision33.populationTap`); `Economy.innov`:
  `σ_e = (κ/D) σ_ξ`. "The law of the pricing error" is the sequence `φ_j` and `σ_e`; `Economy.Generates L D` says that an economy,
  with any number of groups, has this law at the root `D`.
- `Economy.budget θ z`: the budget of the reduced form with weights `θ w` and impact `κ_-(z)`.
- `RecordLaw`: `a'`, the atoms `c_i`, the rates `r_i` and `σ_e`. `RecordLaw.Candidate` is the printed definition;
  `RecordLaw.WidePair` is the same with `ā = 0` allowed. `RecordLaw.Compatible`: a candidate for which `D` is the largest root in
  an economy with the law.

## Table

| Printed clause | Lean | Differences from the print |
|---|---|---|
| the post-cut budget depends on the primitives only through `(ā, ϱ)` | `appendix_T21_1_iii_reduction` | None that narrows. The function `RecordLaw.budget L θ` is fixed by the law and `θ`; the economies may have different numbers of groups. It also proves that the post-cut principal root exists. `D` may be any root of the pre-cut equation |
| `ϱ > 1` | `varrho_facts` | Derived for every admissible economy |
| a candidate gives a root above the memory rates and the discriminant boundary, positive weights, nonnegative mass at zero | `appendix_T21_1_iii_candidate` | Wider: `ā = 0` allowed, and for every `A > 0` the whole economy is built, with the same law |
| converse: the pair of every economy with the law meets the candidate conditions | `Economy.Generates.identify` | With `ā = 0` allowed (an economy may have `ā = 0`, which the printed `0 < ā` excludes) |
| compatible exactly when (rootslope) holds | `appendix_T21_1_iii_compatible` | None |
| equality is a fold | `appendix_T21_1_iii_fold` | The left side of (rootslope) is `∂_D F(·; 1)` at `D`; at equality it is zero and `D` is still the largest root of `F(·; 1)` |
| at the fold the slope condition of Main Theorem 7.3(iv) fails | `fold_slope_condition`, `fold_in_class`, `fold_counterexample` | **False as printed**, see below |
| larger candidates stay compatible | `appendix_T21_1_iii_upwards` | Uses `Paper1Revision95D.appendix_T21_1_iii_closed` |
| `S*_θ` is strictly increasing in each | `appendix_T21_1_iii_increasing` | Wider: on all candidate pairs, not only the compatible ones |
| the least upper bound is the finite limit as `ϱ → ∞` at `ā_max`, approached and not attained | `appendix_T21_1_iii_bound` | Needs mass at memory zero, `a' > 0`; see below |
| no smaller upper bound follows from the law alone | `appendix_T21_1_iii_bound_economies` | None: the least upper bound over all economies that have the law at their principal equilibrium, `ā = 0` and `a' = 0` included |

## The slope condition at a fold

The slope condition of Main Theorem 7.3(iv) is on `F(·; θ)`, the dealer equation after the cut, on `[D_θ - δ₁, 1]`, and the
proposition fixes `0 < θ < 1`. Equality in (rootslope) makes the slope of `F(·; 1)` zero at `D`. Since
`F(z; θ) = (1 - θ)(z - 1) + θ F(z; 1)` and `F(·; 1)` is convex, the slope of `F(·; θ)` is then at least `1 - θ` on `[D, 1]`
(`slope_after_cut`, proved whenever the slope of `F(·; 1)` at `D` is nonnegative, so for every compatible pair). The condition
therefore holds at a fold for every `0 ≤ θ < 1`, with `ν = 1 - θ` and `δ₁ = D_θ - D`, as soon as
`D ≥ max(D_min, r̄) + μ` (`fold_slope_condition`). `fold_in_class`: without a group of memory zero the population then meets all
conditions `CutClass` of the Lean form of 7.3(iv), given its weight and budget bounds. `fold_counterexample`: the printed example
at `ϱ = √(15/7)` and `θ = 1/2` is such a fold, with `r̄ = 0.20`, `μ = 0.02`, `ν = 1/2`, weight `0.15` and budget margin `1/2`.

What does fail is the slope bound for `F(·; 1)` near `D`. That is the second part of `appendix_T21_1_iii_fold`; its docstring
calls it "the slope condition of Main Theorem 7.3(iv)", which is right for `θ = 1` only.

## One edge case of the printed text

The printed definition of a candidate asks for `0 < ā`. The proof says that the pair of the true economy is compatible. For a true
economy with `ā = 0` (allowed in the main text) it is not a candidate, and if there is also no trader of memory zero then
`a' = 0`, `ā_max = 0`, and there is no candidate at all: `zero_carry_example`. `compatible_exists_iff`: compatible pairs exist
exactly when `a' > 0`. With `0 ≤ ā` in place of `0 < ā` this exception goes away.

## Proof

The monotonicity in `ā` does not follow the printed proof, which differentiates along the root. With `u = 1 - D_θ` and
`y = D_θ - D` the post-cut equation separates: `(1/h(y) - θ)/y = θ (1 - X(1 - u)/d)/u`, `X(z) = ∑ c_i r_i/(z - r_i)`. Both sides are
strictly decreasing, so `y` and `u` move together; a larger `ā` lowers `u + y`, hence both, and `1 - S*_θ` is increasing in both.
The strict convexity of Theorem S8.1 is not used there; part 4 uses the convexity.

Witness: `example_pairs`, the example printed after the proposition: `(0.20, 3)` is compatible, `(0.20, 1.1)` is a candidate and is not.

Not here: parts (i) and (ii) (Revision 95d), the simulations and numerical values of the remarks.

## Part 5, 13 December 2026: the corrected text

The text now lets a candidate have a carry share of zero and says that equality is a fold of `F(.;1)`. `PublicationRevision95g5.lean` proves every
clause of part (iii) with that definition (`corrected_iii_reduction` to `corrected_iii_bound`, `corrected_zero_max`), without exception.
