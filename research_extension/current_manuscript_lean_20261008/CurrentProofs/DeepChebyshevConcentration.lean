import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import CurrentProofs.MartingaleVarianceCLT

/-!
# Markov Inequality and Chebyshev Tail Concentration for Orthogonal Increments

Formalizes:
1. `measure_markov_nonneg`: measure-theoretic Markov inequality wrapping
   `MeasureTheory.mul_meas_ge_le_integral_of_nonneg` into the `ENNReal` bound
   `μ {ω | ε ≤ f ω} ≤ ENNReal.ofReal ((∫ ω, f ω ∂μ) / ε)`.
2. `sample_mean_tail_prob_decay`: `O(1 / (N * ε^2))` sample-mean tail
   concentration for orthogonal (martingale-difference) increments, combining
   `MartingaleVarianceCLT.sample_mean_l2_variance_decay` with `measure_markov_nonneg`.
-/

namespace DeepChebyshevConcentration

open MeasureTheory

/-- Measure-theoretic Markov inequality for non-negative integrable functions:
if `0 ≤ᵐ[μ] f`, `Integrable f μ`, and `0 < ε`, then
`μ {ω | ε ≤ f ω} ≤ ENNReal.ofReal ((∫ ω, f ω ∂μ) / ε)`. -/
theorem measure_markov_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) {ε : ℝ}
    (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hf_int : Integrable f μ)
    (hε : 0 < ε) :
    μ {ω | ε ≤ f ω} ≤ ENNReal.ofReal ((∫ ω, f ω ∂μ) / ε) := by
  have hlt : μ {ω | ε ≤ f ω} < ⊤ := hf_int.measure_ge_lt_top hε
  have hmarkov : ε * μ.real {ω | ε ≤ f ω} ≤ ∫ ω, f ω ∂μ :=
    mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int ε
  have hreal : (μ {ω | ε ≤ f ω}).toReal ≤ (∫ ω, f ω ∂μ) / ε := by
    rw [← MeasureTheory.measureReal_def]
    exact (le_div_iff₀' hε).mpr hmarkov
  calc
    μ {ω | ε ≤ f ω} = ENNReal.ofReal (μ {ω | ε ≤ f ω}).toReal :=
      (ENNReal.ofReal_toReal hlt.ne).symm
    _ ≤ ENNReal.ofReal ((∫ ω, f ω ∂μ) / ε) :=
      ENNReal.ofReal_le_ofReal hreal

private lemma orthogonal_sum_sq_integrable
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ) (d : ℕ → Ω → ℝ)
    (hsq : ∀ i < N, Integrable (fun ω => (d i ω) ^ 2) μ)
    (horth : ∀ i < N, ∀ j < N, i ≠ j →
      Integrable (fun ω => d i ω * d j ω) μ ∧ ∫ ω, d i ω * d j ω ∂μ = 0) :
    Integrable (fun ω => (∑ i ∈ Finset.range N, d i ω) ^ 2) μ := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    have hInt_S : Integrable (fun ω => (∑ i ∈ Finset.range N, d i ω) ^ 2) μ :=
      ih (fun i hi => hsq i (Nat.lt_succ_of_lt hi))
        (fun i hi j hj hij => horth i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij)
    have hInt_last : Integrable (fun ω => (d N ω) ^ 2) μ :=
      hsq N (Nat.lt_succ_self N)
    have hInt_cross : Integrable (fun ω => (∑ i ∈ Finset.range N, d i ω) * d N ω) μ := by
      have hfun : (fun ω => (∑ i ∈ Finset.range N, d i ω) * d N ω) =
          (fun ω => ∑ i ∈ Finset.range N, d i ω * d N ω) := by
        ext ω
        rw [Finset.sum_mul]
      rw [hfun]
      refine integrable_finsetSum _ (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      exact (horth i (Nat.lt_succ_of_lt hi) N (Nat.lt_succ_self N) hi.ne).1
    have hExpand : (fun ω => (∑ i ∈ Finset.range (N + 1), d i ω) ^ 2) =
        (fun ω => (∑ i ∈ Finset.range N, d i ω) ^ 2 +
          2 * ((∑ i ∈ Finset.range N, d i ω) * d N ω) + (d N ω) ^ 2) := by
      ext ω
      rw [Finset.sum_range_succ]
      ring
    rw [hExpand]
    exact (hInt_S.add (hInt_cross.const_mul 2)).add hInt_last

/-- Exact `O(1 / (N * ε^2))` sample-mean tail concentration bound for orthogonal
(martingale-difference) increments, combining `MartingaleVarianceCLT.sample_mean_l2_variance_decay`
with `measure_markov_nonneg`. -/
theorem sample_mean_tail_prob_decay
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ) (d : ℕ → Ω → ℝ) (σ2 ε : ℝ)
    (hN : 0 < N) (hε : 0 < ε)
    (hsq : ∀ i < N, Integrable (fun ω => (d i ω) ^ 2) μ)
    (horth : ∀ i < N, ∀ j < N, i ≠ j →
      Integrable (fun ω => d i ω * d j ω) μ ∧ ∫ ω, d i ω * d j ω ∂μ = 0)
    (hvar : ∀ i < N, ∫ ω, (d i ω) ^ 2 ∂μ ≤ σ2) :
    μ {ω | ε ≤ |(∑ i ∈ Finset.range N, d i ω) / (N : ℝ)|} ≤
      ENNReal.ofReal (σ2 / ((N : ℝ) * ε ^ 2)) := by
  let f : Ω → ℝ := fun ω => ((∑ i ∈ Finset.range N, d i ω) / (N : ℝ)) ^ 2
  have hsubset : {ω | ε ≤ |(∑ i ∈ Finset.range N, d i ω) / (N : ℝ)|} ⊆ {ω | ε ^ 2 ≤ f ω} := by
    intro ω hω
    change ε ≤ |(∑ i ∈ Finset.range N, d i ω) / (N : ℝ)| at hω
    change ε ^ 2 ≤ ((∑ i ∈ Finset.range N, d i ω) / (N : ℝ)) ^ 2
    have hsq_le : ε ^ 2 ≤ |(∑ i ∈ Finset.range N, d i ω) / (N : ℝ)| ^ 2 :=
      pow_le_pow_left₀ hε.le hω 2
    simpa [sq_abs] using hsq_le
  have hf_nonneg : 0 ≤ᵐ[μ] f := Filter.Eventually.of_forall (fun ω => sq_nonneg _)
  have hf_int : Integrable f μ := by
    have hrew : f = fun ω => (1 / (N : ℝ) ^ 2) * (∑ i ∈ Finset.range N, d i ω) ^ 2 := by
      ext ω
      simp only [f]
      ring
    rw [hrew]
    exact (orthogonal_sum_sq_integrable μ N d hsq horth).const_mul (1 / (N : ℝ) ^ 2)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hmarkov : μ {ω | ε ^ 2 ≤ f ω} ≤ ENNReal.ofReal ((∫ ω, f ω ∂μ) / ε ^ 2) :=
    measure_markov_nonneg μ f hf_nonneg hf_int hε2
  have hl2 : ∫ ω, f ω ∂μ ≤ σ2 / (N : ℝ) :=
    MartingaleVarianceCLT.sample_mean_l2_variance_decay μ N d σ2 hN hsq horth hvar
  have hdiv : (∫ ω, f ω ∂μ) / ε ^ 2 ≤ σ2 / ((N : ℝ) * ε ^ 2) := by
    calc
      (∫ ω, f ω ∂μ) / ε ^ 2 ≤ (σ2 / (N : ℝ)) / ε ^ 2 :=
        div_le_div_of_nonneg_right hl2 hε2.le
      _ = σ2 / ((N : ℝ) * ε ^ 2) := by ring
  calc
    μ {ω | ε ≤ |(∑ i ∈ Finset.range N, d i ω) / (N : ℝ)|}
        ≤ μ {ω | ε ^ 2 ≤ f ω} := measure_mono hsubset
    _ ≤ ENNReal.ofReal ((∫ ω, f ω ∂μ) / ε ^ 2) := hmarkov
    _ ≤ ENNReal.ofReal (σ2 / ((N : ℝ) * ε ^ 2)) := ENNReal.ofReal_le_ofReal hdiv

end DeepChebyshevConcentration
