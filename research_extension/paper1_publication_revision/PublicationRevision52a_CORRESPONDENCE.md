# PublicationRevision52a: correspondence note (total variation, Pinsker, Gaussian tails, Gaussian linear statistics)

This note was written by a reviewer who did not write the Lean file (the author stopped before writing it). It
compares the compiled statements with the generated paper files in `ceiling_suite/papers/paper1_jedc_short/`.
Paper numbers such as "T1.1" or "S9.5" are the ones given in the task; the reviewer checked the LaTeX labels, not the
printed numbers.

Files: `PublicationRevision52a.lean` (namespace `Paper1Revision52`, 38 theorems), `PublicationRevision52aAxioms.lean`.
Imports: `CurrentProofs.Paper1Pinsker`, `CurrentProofs.GaussianRecords`, `Mathlib.Probability.Moments.Basic`.

## Status

This file is a library. It does not state a numbered claim of the paper; it proves the standard probability inputs
that the claims register lists as "on paper" for several items. Relative to those inputs it is FULLY closed. The
paper items themselves are in 52b, 52c, 52d.

## Paper statements (quoted)

The inputs appear in the paper only inside other statements and in the claims register
(`Paper1_Technical_Appendix.tex`, register rows):

> Prop.~\ref{n:interv} & (ii)--(iii) (\texttt{interv\_\allowbreak{}same}, \texttt{interv\_\allowbreak{}tv}) & --- & the definition of total variation\\

> Cor.~\ref{n:decisionloss} & two-point loss bound and its divergence form (\texttt{decision\_\allowbreak{}loss\_\allowbreak{}tv}) & Pinsker; Gaussian tail & those inputs\\

> Thm.~\ref{S-n:recordvalue} & value of information on finite records; crowding divergence; record choice; the two-sided crowding and value bounds (\texttt{voi\_\allowbreak{}le\_\allowbreak{}tv\_\allowbreak{}mul\_\allowbreak{}gain}, \texttt{crowding\_\allowbreak{}divergence\_\allowbreak{}bound}, \texttt{trail\_\allowbreak{}beats\_\allowbreak{}prices}, \texttt{p1\_\allowbreak{}twosided\_\allowbreak{}crowding}, \texttt{p1\_\allowbreak{}twosided\_\allowbreak{}value\_\allowbreak{}bound}) & finite records; Pinsker's inequality & the integral form of (i)\\

Pinsker as used (Technical Appendix, Corollary `n:decisionloss`):

> \[
>   R \ge \frac{\min(b, c)}{2}\bigl\{1 - \TV(P_0, P_1)\bigr\} \ge \frac{\min(b, c)}{2}\Bigl[1 - \sqrt{\KL(P_0 \| P_1)/2}\Bigr]_+.
> \]

Gaussian tail as used (same corollary):

> "the likelihood-ratio rule achieves $R_{\mathrm{tag}} \le \frac{1}{2}\max(b, c)\exp\{-N \|d\|^2 / (8\tau^2)\}$" (last sentence of the corollary)

## Lean statements (verbatim, the main ones)

Definition of total variation:

```lean
/-- **Total variation distance** `TV(P, Q) = sup_A |P(A) - Q(A)|` over measurable sets `A` (real valued). -/
noncomputable def tvDist (P Q : Measure α) : ℝ :=
  ⨆ A : {A : Set α // MeasurableSet A}, |P.real A - Q.real A|
```

Test functions (randomized tests and rules):

```lean
/-- **Test functions.** For every measurable `φ : α → [0, 1]` (a randomized test),
`|∫ φ dP - ∫ φ dQ| ≤ TV(P, Q)`. -/
theorem abs_integral_sub_le_tvDist (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : α → ℝ) (hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    |∫ x, φ x ∂P - ∫ x, φ x ∂Q| ≤ tvDist P Q := by
```

Scheffe identity and overlap:

```lean
/-- **Scheffé's identity.** `TV(P, Q) = P(A) - Q(A)` for `A = {dQ/dμ < dP/dμ}` and any finite `μ` dominating both. -/
theorem tvDist_eq_upSet (P Q μ : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsFiniteMeasure μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    tvDist P Q = P.real (upSet P Q μ) - Q.real (upSet P Q μ) := by
```

```lean
/-- **Overlap identity.** `∫ min(dP/dμ, dQ/dμ) dμ = 1 - TV(P, Q)`. -/
theorem integral_min_rdens (P Q μ : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsFiniteMeasure μ] (hP : P ≪ μ) (hQ : Q ≪ μ) :
    ∫ x, min (rdens P μ x) (rdens Q μ x) ∂μ = 1 - tvDist P Q := by
```

Pinsker:

```lean
/-- **Pinsker's inequality for total variation**, `2 TV(P, Q)² ≤ KL(P ‖ Q)` (in `[0, ∞]`; trivially true when the
divergence is infinite). -/
theorem pinsker_tvDist (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (2 * tvDist P Q ^ 2) ≤ klDiv P Q := by
```

```lean
/-- Pinsker with a real divergence budget: `KL(P ‖ Q) ≤ κ` gives `TV(P, Q) ≤ √(κ/2)`. -/
theorem tvDist_le_sqrt_of_klDiv_le (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {κ : ℝ} (h : klDiv P Q ≤ ENNReal.ofReal κ) : tvDist P Q ≤ Real.sqrt (κ / 2) := by
```

```lean
/-- **Pinsker**, `TV(P, Q) ≤ √(KL(P ‖ Q)/2)` when the divergence is finite. -/
theorem tvDist_le_sqrt_klDiv (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : klDiv P Q ≠ ⊤) : tvDist P Q ≤ Real.sqrt ((klDiv P Q).toReal / 2) :=
```

Gaussian tails:

```lean
/-- **Gaussian tail (Chernoff).** For `Z ~ N(0, 1)` and `t ≥ 0`, `P(Z ≥ t) ≤ exp(-t²/2)`. -/
theorem gaussian_tail_chernoff (t : ℝ) (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x | t ≤ x} ≤ Real.exp (-t ^ 2 / 2) := by
```

```lean
/-- **Sharp Gaussian upper tail.** For `X ~ N(m, v)`, `v ≠ 0`, `s ≥ 0`: `P(X ≥ m + s) ≤ exp(-s²/(2v))/2`. -/
theorem gaussian_upper_tail (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    (gaussianReal m v).real {x | m + s ≤ x} ≤ Real.exp (-s ^ 2 / (2 * v)) / 2 := by
```

```lean
/-- **Sharp Gaussian lower tail.** For `X ~ N(m, v)`, `v ≠ 0`, `s ≥ 0`: `P(X ≤ m - s) ≤ exp(-s²/(2v))/2`. -/
theorem gaussian_lower_tail (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    (gaussianReal m v).real {x | x ≤ m - s} ≤ Real.exp (-s ^ 2 / (2 * v)) / 2 := by
```

```lean
/-- **Two-sided sharp Gaussian tail.** `P(|X - m| ≥ s) ≤ exp(-s²/(2v))`. -/
theorem gaussian_two_sided_tail (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    (gaussianReal m v).real {x | s ≤ |x - m|} ≤ Real.exp (-s ^ 2 / (2 * v)) := by
```

```lean
/-- **Sharp standard Gaussian tail.** For `Z ~ N(0, 1)` and `t ≥ 0`, `P(Z ≥ t) ≤ exp(-t²/2)/2`. -/
theorem gaussian_tail_sharp (t : ℝ) (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x | t ≤ x} ≤ Real.exp (-t ^ 2 / 2) / 2 := by
```

Linear statistics of the Gaussian record:

```lean
/-- **Linear images of the Gaussian record.** Under independent coordinates `xᵢ ~ N(mᵢ, v)`,
`∑ᵢ aᵢ xᵢ ~ N(∑ᵢ aᵢ mᵢ, v ∑ᵢ aᵢ²)`. -/
theorem map_recordLinear (v : ℝ≥0) : (T : ℕ) → (mean a : Fin T → ℝ) →
    (gaussianRecordLaw T mean v).map (recordLinear T a) =
      gaussianReal (∑ i, a i * mean i) (Real.toNNReal ((v : ℝ) * ∑ i, a i ^ 2))
```

```lean
/-- **Two-sided tail of a linear statistic of the Gaussian record.**
`P(|∑ aᵢ xᵢ - ∑ aᵢ mᵢ| ≥ s) ≤ exp(-s²/(2 v ∑ aᵢ²))` when `v ∑ aᵢ² > 0` and `s ≥ 0`. -/
theorem recordLinear_two_sided_tail (v : ℝ≥0) {T : ℕ} (mean a : Fin T → ℝ) (hpos : 0 < (v : ℝ) * ∑ i, a i ^ 2)
    {s : ℝ} (hs : 0 ≤ s) :
    (gaussianRecordLaw T mean v).real {x | s ≤ |recordLinear T a x - ∑ i, a i * mean i|} ≤
      Real.exp (-s ^ 2 / (2 * ((v : ℝ) * ∑ i, a i ^ 2))) := by
```


## Differences and modelling choices

1. `tvDist P Q` is the real-valued supremum of `|P(A) - Q(A)|` over measurable `A`. It is the usual total variation
   only for probability measures (the supremum is bounded then, `tvDist_bddAbove`); all substantive theorems carry
   `[IsProbabilityMeasure P] [IsProbabilityMeasure Q]`. `tvDist_comm`, `tvDist_self`, `tvDist_le_of_forall` do not need
   it and are true as stated. The half-`L¹` form is not stated; `integral_min_rdens` gives the equivalent overlap
   identity `∫ min(p, q) dμ = 1 - TV` for a finite dominating `μ` (hypotheses `P ≪ μ`, `Q ≪ μ`, satisfied by
   `μ = P + Q`, `absolutelyContinuous_add_left'`, `absolutelyContinuous_add_right'`).
2. A randomized test or rule is a measurable function `φ : α → ℝ` with `0 ≤ φ ≤ 1` everywhere (probability of
   acting given the record). This is the marginal of any randomized rule, so nothing is lost for statements about
   acceptance probabilities.
3. Pinsker is `ENNReal.ofReal (2 TV²) ≤ klDiv P Q` in `[0, ∞]`. The square-root form with the divergence itself
   (`tvDist_le_sqrt_klDiv`) needs `klDiv P Q ≠ ⊤`; this hypothesis is necessary in Lean because `(⊤).toReal = 0`. The
   budget form `tvDist_le_sqrt_of_klDiv_le` has no finiteness hypothesis. The proof is not new: it reduces to
   `CurrentMM.p1_set_pinsker` (event form) applied to the Scheffe set. No constant differs from the paper
   (`TV ≤ √(KL/2)`).
4. Gaussian tails: variance is `v : ℝ≥0` with `v ≠ 0`; the bound is `exp(-s²/(2v))/2` one-sided, `exp(-s²/(2v))`
   two-sided. These are stronger than the Chernoff bound `exp(-t²/2)`, which is also proved.
5. `map_recordLinear`: the variance of the linear statistic is written `Real.toNNReal (v * ∑ aᵢ²)`; the tail theorems
   need `0 < v * ∑ aᵢ²` (nondegenerate statistic).
6. Satisfiability: there are no hypothesis bundles. Every hypothesis is a plain side condition (`0 ≤ t`, `v ≠ 0`,
   absolute continuity with respect to an explicit `μ`).

## Problems found

None. No hypothesis assumes a conclusion; nothing is vacuous.

## What remains open

Nothing inside this file. The file by itself closes no numbered paper item.

## Commands run by the reviewer (2 December 2026) and exit status

Run from `/home/claude/fianince`:

```
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision52aAxioms.lean      -> exit=0
/home/claude/leanbuild/check.sh research_extension/paper1_publication_revision/PublicationRevision52a.lean            -> exit=0   (no -o; source recompiled with -DwarningAsError=true, 0 lines of output)
```

The first command printed 38 lines, each ending in `[propext, Classical.choice, Quot.sound]`; lines with any other
axiom list or any error: 0. The reviewer compared the declaration names in the source (`theorem`, `lemma`,
`instance`) with the names printed: every theorem and instance of `PublicationRevision52a.lean` is listed in
`PublicationRevision52aAxioms.lean`; nothing had to be added and no existing file was edited. The olean in
`/home/claude/leanbuild/olean/PublicationRevision52a.olean` is newer than the source file (timestamps checked), and the
source recompiles as shown.

```
grep -nE "sorry|admit|axiom|native_decide|implemented_by|unsafe|opaque|set_option" PublicationRevision52a.lean
```

Result of the grep: no match.
