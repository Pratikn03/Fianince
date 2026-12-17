import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic

/-!
# Bonferroni FWER Union Bound and Benjamini-Hochberg Threshold Monotonicity

Formalizes two foundational multiple-testing results:
1. `bonferroni_fwer_union_bound`: measure-theoretic union bound for family-wise
   error rate (FWER) control under per-hypothesis level `α / |S|`.
2. `bh_threshold_monotone`: monotonicity of the Benjamini-Hochberg step-up
   critical value `(k / m) * q` in the rank index `k`.
-/

namespace DeepBenjaminiHochbergAndFWER

open MeasureTheory

/-- Measure-theoretic Bonferroni FWER union bound: if each event `A i` for
`i ∈ S` has measure at most `α / S.card`, then the union over `S` has measure
at most `α`. -/
theorem bonferroni_fwer_union_bound
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (A : ι → Set Ω) (α : ENNReal)
    (hbound : ∀ i ∈ S, μ (A i) ≤ α / (S.card : ENNReal)) :
    μ (⋃ i ∈ S, A i) ≤ α := by
  by_cases hS : S.Nonempty
  · calc
      μ (⋃ i ∈ S, A i) ≤ ∑ i ∈ S, μ (A i) :=
        measure_biUnion_finset_le S A
      _ ≤ ∑ _i ∈ S, (α / (S.card : ENNReal)) :=
        Finset.sum_le_sum hbound
      _ = (S.card : ENNReal) * (α / (S.card : ENNReal)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ α := ENNReal.mul_div_le
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp

/-- Companion Bonferroni FWER union bound from a sum-of-measures budget
`∑ i ∈ S, μ (A i) ≤ α`. -/
theorem bonferroni_fwer_union_bound_of_sum
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S : Finset ι) (A : ι → Set Ω) (α : ENNReal)
    (hsum : ∑ i ∈ S, μ (A i) ≤ α) :
    μ (⋃ i ∈ S, A i) ≤ α :=
  (measure_biUnion_finset_le S A).trans hsum

/-- Monotonicity of the Benjamini-Hochberg linear step-up threshold
`(k / m) * q` in the rank `k` for `0 < m` and `0 < q`. -/
theorem bh_threshold_monotone
    (m k1 k2 : ℕ) (q : ℝ)
    (_hm : 0 < m) (hq : 0 < q) (_hk1 : 1 ≤ k1) (hk : k1 ≤ k2) :
    (k1 : ℝ) / (m : ℝ) * q ≤ (k2 : ℝ) / (m : ℝ) * q := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hk_real : (k1 : ℝ) ≤ (k2 : ℝ) := Nat.cast_le.mpr hk
  have hdiv : (k1 : ℝ) / (m : ℝ) ≤ (k2 : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right hk_real hm_nonneg
  exact mul_le_mul_of_nonneg_right hdiv hq.le

end DeepBenjaminiHochbergAndFWER
