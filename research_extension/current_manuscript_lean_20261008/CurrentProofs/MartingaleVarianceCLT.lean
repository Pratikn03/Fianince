import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Martingale Difference Orthogonality and Sample-Mean L2 Variance Decay

Formalization of the Pythagorean identity for orthogonal (martingale-difference)
increments in `L^2(μ)` and the resulting `O(σ² / N)` variance decay of the
sample mean.
-/

namespace MartingaleVarianceCLT

open MeasureTheory

private lemma orthogonal_sum_integrable_and_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ) (d : ℕ → Ω → ℝ)
    (hsq : ∀ i < N, Integrable (fun ω => (d i ω) ^ 2) μ)
    (horth : ∀ i < N, ∀ j < N, i ≠ j →
      Integrable (fun ω => d i ω * d j ω) μ ∧ ∫ ω, d i ω * d j ω ∂μ = 0) :
    Integrable (fun ω => (∑ i ∈ Finset.range N, d i ω) ^ 2) μ ∧
      ∫ ω, (∑ i ∈ Finset.range N, d i ω) ^ 2 ∂μ =
        ∑ i ∈ Finset.range N, ∫ ω, (d i ω) ^ 2 ∂μ := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hsq_N : ∀ i < N, Integrable (fun ω => (d i ω) ^ 2) μ :=
      fun i hi => hsq i (Nat.lt_succ_of_lt hi)
    have horth_N : ∀ i < N, ∀ j < N, i ≠ j →
        Integrable (fun ω => d i ω * d j ω) μ ∧ ∫ ω, d i ω * d j ω ∂μ = 0 :=
      fun i hi j hj hij => horth i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij
    obtain ⟨hInt_S, hEq_S⟩ := ih hsq_N horth_N
    have hInt_last : Integrable (fun ω => (d N ω) ^ 2) μ :=
      hsq N (Nat.lt_succ_self N)
    have hCross_term : ∀ i ∈ Finset.range N,
        Integrable (fun ω => d i ω * d N ω) μ ∧ ∫ ω, d i ω * d N ω ∂μ = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      exact horth i (Nat.lt_succ_of_lt hi) N (Nat.lt_succ_self N) hi.ne
    have hInt_cross : Integrable (fun ω => (∑ i ∈ Finset.range N, d i ω) * d N ω) μ := by
      have hfun : (fun ω => (∑ i ∈ Finset.range N, d i ω) * d N ω) =
          (fun ω => ∑ i ∈ Finset.range N, d i ω * d N ω) := by
        ext ω
        rw [Finset.sum_mul]
      rw [hfun]
      exact integrable_finsetSum _ (fun i hi => (hCross_term i hi).1)
    have hEq_cross : ∫ ω, (∑ i ∈ Finset.range N, d i ω) * d N ω ∂μ = 0 := by
      have hfun : (fun ω => (∑ i ∈ Finset.range N, d i ω) * d N ω) =
          (fun ω => ∑ i ∈ Finset.range N, d i ω * d N ω) := by
        ext ω
        rw [Finset.sum_mul]
      rw [hfun, integral_finsetSum _ (fun i hi => (hCross_term i hi).1)]
      exact Finset.sum_eq_zero (fun i hi => (hCross_term i hi).2)
    have hInt_two_cross : Integrable (fun ω => 2 * ((∑ i ∈ Finset.range N, d i ω) * d N ω)) μ :=
      hInt_cross.const_mul 2
    have hEq_two_cross : ∫ ω, 2 * ((∑ i ∈ Finset.range N, d i ω) * d N ω) ∂μ = 0 := by
      rw [integral_const_mul, hEq_cross, mul_zero]
    have hExpand : (fun ω => (∑ i ∈ Finset.range (N + 1), d i ω) ^ 2) =
        (fun ω => (∑ i ∈ Finset.range N, d i ω) ^ 2 +
          2 * ((∑ i ∈ Finset.range N, d i ω) * d N ω) + (d N ω) ^ 2) := by
      ext ω
      rw [Finset.sum_range_succ]
      ring
    rw [hExpand]
    refine ⟨(hInt_S.add hInt_two_cross).add hInt_last, ?_⟩
    have hAdd1 :
        ∫ ω, ((∑ i ∈ Finset.range N, d i ω) ^ 2 +
            2 * ((∑ i ∈ Finset.range N, d i ω) * d N ω)) + (d N ω) ^ 2 ∂μ =
          ∫ ω, (∑ i ∈ Finset.range N, d i ω) ^ 2 +
            2 * ((∑ i ∈ Finset.range N, d i ω) * d N ω) ∂μ +
          ∫ ω, (d N ω) ^ 2 ∂μ :=
      integral_add (hInt_S.add hInt_two_cross) hInt_last
    have hAdd2 :
        ∫ ω, (∑ i ∈ Finset.range N, d i ω) ^ 2 +
            2 * ((∑ i ∈ Finset.range N, d i ω) * d N ω) ∂μ =
          ∫ ω, (∑ i ∈ Finset.range N, d i ω) ^ 2 ∂μ +
          ∫ ω, 2 * ((∑ i ∈ Finset.range N, d i ω) * d N ω) ∂μ :=
      integral_add hInt_S hInt_two_cross
    rw [hAdd1, hAdd2, hEq_S, hEq_two_cross, add_zero, Finset.sum_range_succ]

/-- Pythagorean identity for orthogonal increments: the `L^2(μ)` norm squared
of the partial sum equals the sum of the `L^2(μ)` norms squared. -/
theorem orthogonal_sum_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ) (d : ℕ → Ω → ℝ)
    (hsq : ∀ i < N, Integrable (fun ω => (d i ω) ^ 2) μ)
    (horth : ∀ i < N, ∀ j < N, i ≠ j →
      Integrable (fun ω => d i ω * d j ω) μ ∧ ∫ ω, d i ω * d j ω ∂μ = 0) :
    ∫ ω, (∑ i ∈ Finset.range N, d i ω) ^ 2 ∂μ =
      ∑ i ∈ Finset.range N, ∫ ω, (d i ω) ^ 2 ∂μ :=
  (orthogonal_sum_integrable_and_integral_sq μ N d hsq horth).2

/-- Sample-mean `L^2(μ)` variance decay: if each orthogonal increment has
second moment at most `σ2` and `0 < N`, then the sample mean has second moment
at most `σ2 / N`. -/
theorem sample_mean_l2_variance_decay
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ) (d : ℕ → Ω → ℝ) (σ2 : ℝ)
    (hN : 0 < N)
    (hsq : ∀ i < N, Integrable (fun ω => (d i ω) ^ 2) μ)
    (horth : ∀ i < N, ∀ j < N, i ≠ j →
      Integrable (fun ω => d i ω * d j ω) μ ∧ ∫ ω, d i ω * d j ω ∂μ = 0)
    (hvar : ∀ i < N, ∫ ω, (d i ω) ^ 2 ∂μ ≤ σ2) :
    ∫ ω, ((∑ i ∈ Finset.range N, d i ω) / (N : ℝ)) ^ 2 ∂μ ≤ σ2 / (N : ℝ) := by
  have hrew : (fun ω => ((∑ i ∈ Finset.range N, d i ω) / (N : ℝ)) ^ 2) =
      (fun ω => (1 / (N : ℝ) ^ 2) * (∑ i ∈ Finset.range N, d i ω) ^ 2) := by
    ext ω
    ring
  rw [hrew, integral_const_mul, orthogonal_sum_integral_sq μ N d hsq horth]
  have hsum_le : ∑ i ∈ Finset.range N, ∫ ω, (d i ω) ^ 2 ∂μ ≤
      ∑ _i ∈ Finset.range N, σ2 :=
    Finset.sum_le_sum (fun i hi => hvar i (Finset.mem_range.mp hi))
  have hsum_const : ∑ _i ∈ Finset.range N, σ2 = (N : ℝ) * σ2 := by
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_const] at hsum_le
  have hnonneg : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2 := by positivity
  have hmul : (1 / (N : ℝ) ^ 2) * ∑ i ∈ Finset.range N, ∫ ω, (d i ω) ^ 2 ∂μ ≤
      (1 / (N : ℝ) ^ 2) * ((N : ℝ) * σ2) :=
    mul_le_mul_of_nonneg_left hsum_le hnonneg
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hrhs : (1 / (N : ℝ) ^ 2) * ((N : ℝ) * σ2) = σ2 / (N : ℝ) := by
    field_simp
  linarith

end MartingaleVarianceCLT
