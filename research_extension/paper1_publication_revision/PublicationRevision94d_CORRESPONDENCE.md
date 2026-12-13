# Revision 94d: correspondence note

The named claims outside the numbering in Supplement Section S17 (`sec:exactrate`) and Main Section 7.4: the duality
display, Lemma A, Lemma B and the harmonic measure `h` with its Brownian description (12 December 2026). Namespace
`Paper1Revision94D`; files `PublicationRevision94d1` to `94d12`. Every declaration compiles with
`-DwarningAsError=true` and depends only on `propext`, `Classical.choice` and `Quot.sound`
(`PublicationRevision94dAxioms.lean`, 163 theorems). The files were written with an AI tool; this note compares them with the printed
text and is not independent review.

## How the objects are written

- `b` is the printed `r̄`. `slitDisk b` is `Ω`, `slitSet b` is `[0, r̄]` (Revisions 35 and 46).
- A finite signed measure on `[0, r̄]` is Mathlib's `SignedMeasure (Icc 0 b)`; `|χ|` is `χ.variation univ`.
  `moment χ t` is `k_t(χ)` and `cauchyT χ z` is `G_χ(z)`, both as integrals with respect to the signed measure.
- `Admissible δ B χ` is `|χ| ≤ B` and `‖k(χ)‖₂ ≤ δ`. Its third condition, square summability of the moments, always holds
  (`summable_moment_sq`). `modulus b z δ B` is `ω_z(δ, B)`, the supremum of `|G_χ(z)|`; the set is bounded and not empty
  (`bddAbove_modulus`, `admissible_zero`).
- `ℓ²` is Mathlib's `lp _ 2`, real (`L2R`) or complex (`L2C`). `dualR`, `dualC` are the right side of the display.
- `h` is `slitHarmonicMeasure b` of Revision 46, the solution of the Dirichlet problem, at every point of `Ω`. It is not
  the elliptic formula; the two agree on `(r̄, 1)` by `Paper1Revision46.slitHarmonicMeasure_eq_hSlit`.
- `IsPlanarBrownian W z P`: the two coordinates of `W - z` are independent and each is a Brownian motion in the sense of
  Mathlib's `IsBrownianReal` (the finite-dimensional laws, and almost surely continuous paths).

## Printed clauses

| Printed clause | Lean name | Differences in the hypotheses |
|---|---|---|
| Duality, real `z ∈ (r̄, 1)`: the equality | `duality_real` (real `c`), `duality_real_complexCoef` (complex `c`) | `0 ≤ r̄ < 1` and `δ, B ≥ 0`; printed `δ, B > 0` |
| Duality, complex `z ∈ Ω`: the right side is an upper bound | `modulus_le_dualC`; for each `χ` and `c`, `norm_cauchyT_le` | as above |
| In the proof: inner infimum, inner supremum, minimax equality | `iInf_lagr_of_le`, `iInf_lagr_of_lt`, `isGreatest_lagr`, `minimax` | infima and suprema in the extended reals |
| In the proof: finitely supported measures on `(0, r̄]` suffice, with the exact moment bound | `modulus_eq_finitelySupported` | every complex `z ∈ Ω`, `0 < r̄` |
| Lemma A | `lemmaA` | none; `c` and `δ₀ < 1` are chosen before `B` and `δ` |
| In the proof of Lemma A: `0 ≤ h_ρ - h ≤ C(1 - ρ)` | `harmonicMeasureR_exists`, `harmonicMeasureR_sub_le` | every `ρ ∈ (r̄, 1)`; `h_ρ` is any solution of its Dirichlet problem |
| Lemma B, approximants, compact `K ⊂ Ω`, non-real points included | `lemmaB` | none; also: at real `z` the coefficients are real |
| Lemma B, "in particular" for `ω_z` | `lemmaB` | none |
| `h`: unique bounded harmonic function with the two boundary limits | `harmonicMeasure_defined` | uniqueness is on `Ω` |
| `h(z)` is the probability that Brownian motion from `z` reaches the circle before `[0, r̄]` (Kakutani) | `kakutani` | any planar Brownian motion on any probability space; `z ∈ Ω`, real or not |
| `γ(z) < h(z)` on `(r̄, 1)` | `gamma_lt_h` | none |
| After Lemma B: the truncated criterion is of order `B^(1-γ) δ^γ` | `truncation_order`, with `gapR_trunc` and `norm_truncCoef` | proved for all `0 < δ ≤ B`, not only small `δ/B` |

Also proved: `modulus_attained` (the supremum is attained at real `z`), `reversed_boundary` (exchanging the boundary values
gives `1 - h`), `ae_exits` (Brownian motion leaves `Ω` almost surely), and the witness `exists_planarBrownian`: a planar
Brownian motion started at any point exists. Mathlib defines Brownian motion but has no existence theorem; files `94d10`
and `94d11` construct one.

## Where the Lean proofs differ from the printed ones

- Duality. The printed proof uses Sion's minimax theorem on the weak-* compact ball. Lean uses the Hahn-Banach theorem for a
  sublinear functional and the Riesz representation theorem, and gets the minimax equality as a consequence.
- Finitely supported measures. Lean moves the mass of `χ` to a grid in `(0, r̄]` and scales by `δ/max(δ, ‖k‖₂)`.
- Lemma A uses the finite separation of Revision 38 and not the duality, as the text says.
- Lemma B is `Paper1Revision37.lemmaB_upper_modulus_annulus`, whose approximants have complex coefficients, at the points
  `Ξ(z)`, `z ∈ K`. Compactness of `K` puts these points in a closed smaller annulus.
- Kakutani. No stopping theorem is used. On a dyadic grid each step has a rotation invariant law, so the mean value property
  of `h` on circles makes the mean of `h` at the first grid exit from a compact part of `Ω` equal to `h(z)` up to a Gaussian
  tail. The mesh goes to zero, then the compact part grows to `Ω`, then the time limit goes to infinity.

## What the statements do not say

- `kakutani` states that the event is measurable for the completed measure (`NullMeasurableSet`), not for the given σ-algebra.
  The paths are assumed continuous almost surely only.
- The harmonic measure is the solution of the Dirichlet problem. Harmonic measure as a measure on the boundary is not defined.
- The analytic continuation of `Ξ` across the unit circle, which the printed proof of Lemma B mentions, is not proved; no
  proof here uses it.

## Printed sentences that are now out of date

These sentences are not wrong about the mathematics; they understate what Lean proves. No TeX was changed.

- Lemma A: "the duality equality (proved on paper)" and "the comparison of `h_ρ` with `h` below is on paper".
- Lemma B: "for non-real `K` it is proved on paper only".
- After the elliptic formula: "its Brownian-motion form is not".
- Technical Appendix, Theorem 7.4 audit: row 20 ("quoted, not formalized") and items (b) and (c) of "What the audit does not
  cover".

No printed statement of this section was found to be false.
