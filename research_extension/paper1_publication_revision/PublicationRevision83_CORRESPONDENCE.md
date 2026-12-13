# Revision 83: correspondence note

The two-stage estimator of Main Theorem 7.4(iii) (12 December 2026). Namespace `Paper1Revision83`. Every declaration compiles with `-DwarningAsError=true` and depends
only on `propext`, `Classical.choice` and `Quot.sound` (`PublicationRevision83Axioms.lean`, 24 theorems). The file was written with
an AI tool; this note compares it with the printed text and is not independent review.

## What it closes

Part (iii) was proved in Lean for a one-stage estimator (`adaptivePriceCut`, Revision 37). This file defines the estimator that
the proof in Section S17 constructs and proves the printed rate for it.

## The construction, step by step

| Printed step (Section S17, proof of (iii)) | Lean |
|---|---|
| fitted coefficients from either record | `olsFit` (pricing errors), `recordYuleWalker` (prices) |
| pre-cut root `D̂ = 1 + ā - φ̂_0`, projected on the search interval | `fittedDealerRoot` |
| Stage 1: the estimator of Theorem 7.3(iv) gives `D̂^(1)` | `pilotRoot`, the largest root of the plug-in equation on `[f, 1]` |
| window `W_T = [D̂^(1) - τ_T, D̂^(1) + τ_T]`, `τ_T = C (log T)^4 T^(-γ/2)` | `windowHalf` |
| inclusion in `K_θ = [max(D_min, r̄) + μ, (1 + D̄_θ)/2]`, `D̄_θ = 1 - θ κ(1) W_min` | the test in `twoStageCut`; `windowCeiling` |
| grid of mesh at most `1/T` | `n` cells on a window of length at most one; the theorems state `2 τ/n ≤ 1/n` |
| `Ĝ(z) = Σ_{t<L} c_t(z) k̂_t` with the coefficients of Lemma B | `lemmaBCore`; the division by `κ*` cancels in the reconstruction and is left out |
| linear interpolation | `gridInterp`; `gridInterp_cell` proves it is the straight line on each cell |
| largest root of the estimated equation on `W_T` | `selectPrincipalRoot` |
| output `1 - θ Ŝ_M(1) Q(D̂_θ)`, `Ŝ_M(1)` by truncation | last line of `twoStageCut`; `cutQ`, `pilotStieltjes` at one |
| fallback | `none`, counted as an error |

## Statements

* `two_stage_certified`: the deterministic certificate. `two_stage_rate_core`: the rate for every fitted vector within
  `E (log n)^κ n^(-1/2)` of the true coefficients, uniformly over the class, with `κ ≤ 7/2` and `κ h ≤ 3`.
* `error_record_two_stage_rate` (`κ = 1/2`), `price_record_two_stage_rate` (`κ` in `(3, 7/2]`): part (iii) under the law of the
  record, for every `θ ≥ 0`.
* `full_cut_target`: at `θ = 0` the post-cut root is one and the budget of Theorem 7.3(i) is `a`.

The printed proof was changed on the same day to state this tuning: one event for both stages and `δ_T = C (log T)^ϑ T^(-1/2)`.

What stays on paper: the numerical implementation, and populations that are not finitely supported. The coefficients of Lemma B are
shown to exist, not computed, in Lean and on paper.
