import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Discrete KL Divergence, Binary Pinsker Inequality, and 1D Gaussian KL

First-principles Mathlib proofs of:
1. `kl_f_divergence_nonneg_finite`: Gibbs' inequality (nonnegativity of discrete KL divergence
   over a `Finset ι`) via `Real.log_le_sub_one_of_pos`.
2. `elementary_pinsker_two_point`: Exact 2-point binary Pinsker inequality
   `2 * (p - q)^2 ≤ p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))`
   for `0 < p < 1` and `0 < q < 1`, proved via `HasDerivAt` and the Mean Value Theorem.
3. `gaussian_kl_1d_exact_algebra`, `gaussian_kl_1d_nonneg`, `gaussian_kl_1d_pos_of_ne`:
   Exact algebraic identity, nonnegativity, and strict positivity off the diagonal for the
   1D Gaussian KL divergence.
-/

namespace DeepMathlibKLAndPinsker

open scoped BigOperators

/-- **Gibbs' Inequality (Discrete KL Divergence Nonnegativity)**:
For any finite probability distributions `p, q : ι → ℝ` on `s : Finset ι` with strictly
positive weights and unit total mass, the KL divergence `∑ i ∈ s, p i * Real.log (p i / q i)`
is nonnegative. -/
theorem kl_f_divergence_nonneg_finite {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
    (hpq : ∀ i ∈ s, 0 < p i ∧ 0 < q i)
    (hp_sum : ∑ i ∈ s, p i = 1)
    (hq_sum : ∑ i ∈ s, q i = 1) :
    0 ≤ ∑ i ∈ s, p i * Real.log (p i / q i) := by
  have hpoint : ∀ i ∈ s, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i hi
    obtain ⟨hpi, hqi⟩ := hpq i hi
    have hdiv_pos : 0 < q i / p i := div_pos hqi hpi
    have hlog_le : Real.log (q i / p i) ≤ q i / p i - 1 :=
      Real.log_le_sub_one_of_pos hdiv_pos
    have hmul : p i * Real.log (q i / p i) ≤ p i * (q i / p i - 1) :=
      mul_le_mul_of_nonneg_left hlog_le hpi.le
    have hrhs : p i * (q i / p i - 1) = q i - p i := by
      field_simp [hpi.ne']
    have hinv : Real.log (q i / p i) = -Real.log (p i / q i) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv, hrhs] at hmul
    linarith
  have hsum : ∑ i ∈ s, (p i - q i) ≤ ∑ i ∈ s, p i * Real.log (p i / q i) :=
    Finset.sum_le_sum hpoint
  have hzero : ∑ i ∈ s, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
  linarith

/-- Binary KL minus quadratic Pinsker gap. -/
noncomputable def binaryPinskerGap (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) - 2 * (p - q) ^ 2

private lemma four_mul_self_one_sub_le_one (q : ℝ) : 4 * (q * (1 - q)) ≤ 1 := by
  nlinarith [sq_nonneg (2 * q - 1)]

private lemma hasDerivAt_binaryPinskerGap {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (binaryPinskerGap p) ((q - p) * (1 / (q * (1 - q)) - 4)) q := by
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hq_ne : q ≠ 0 := hq0.ne'
  have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have h1 : HasDerivAt (fun x : ℝ => p * Real.log (p / x))
      (p * ((p / q)⁻¹ * ((0 * q - p * 1) / q ^ 2))) q :=
    (((Real.hasDerivAt_log (div_ne_zero hp_ne hq_ne)).comp q
      ((hasDerivAt_const q p).div (hasDerivAt_id q) hq_ne)).const_mul p)
  have h2 : HasDerivAt (fun x : ℝ => (1 - p) * Real.log ((1 - p) / (1 - x)))
      ((1 - p) * (((1 - p) / (1 - q))⁻¹ *
        ((0 * (1 - q) - (1 - p) * (0 - 1)) / (1 - q) ^ 2))) q :=
    (((Real.hasDerivAt_log (div_ne_zero h1p_ne h1q_ne)).comp q
      ((hasDerivAt_const q (1 - p)).div
        ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)) h1q_ne)).const_mul (1 - p))
  have h3 : HasDerivAt (fun x : ℝ => 2 * (p - x) ^ 2)
      (2 * (2 * (p - q) ^ (2 - 1) * (0 - 1))) q :=
    ((((hasDerivAt_const q p).sub (hasDerivAt_id q)).pow 2).const_mul 2)
  have hcomb : HasDerivAt (binaryPinskerGap p)
      (p * ((p / q)⁻¹ * ((0 * q - p * 1) / q ^ 2)) +
        (1 - p) * (((1 - p) / (1 - q))⁻¹ *
          ((0 * (1 - q) - (1 - p) * (0 - 1)) / (1 - q) ^ 2)) -
        2 * (2 * (p - q) ^ (2 - 1) * (0 - 1))) q :=
    (h1.add h2).sub h3
  convert hcomb using 1
  field_simp [hp_ne, h1p_ne, hq_ne, h1q_ne]
  ring

/-- **Elementary 2-Point Binary Pinsker Inequality**:
For `0 < p < 1` and `0 < q < 1`,
`2 * (p - q)^2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))`.
Proved from first principles via the derivative of `binaryPinskerGap p` and the
Mean Value Theorem. -/
theorem elementary_pinsker_two_point {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
  have hgap_p : binaryPinskerGap p p = 0 := by
    unfold binaryPinskerGap
    rw [div_self hp0.ne', div_self (sub_pos.mpr hp1).ne', Real.log_one]
    ring
  have hderiv_nonneg_factor : ∀ c : ℝ, 0 < c → c < 1 → 0 ≤ 1 / (c * (1 - c)) - 4 := by
    intro c hc0 hc1
    have hden : 0 < c * (1 - c) := mul_pos hc0 (sub_pos.mpr hc1)
    have hle : 4 ≤ 1 / (c * (1 - c)) := by
      rw [le_div_iff₀ hden]
      exact four_mul_self_one_sub_le_one c
    linarith
  have hgap_nonneg : 0 ≤ binaryPinskerGap p q := by
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have hcont : ContinuousOn (binaryPinskerGap p) (Set.Icc p q) := by
        intro c hc
        have hc0 : 0 < c := lt_of_lt_of_le hp0 hc.1
        have hc1 : c < 1 := lt_of_le_of_lt hc.2 hq1
        exact (hasDerivAt_binaryPinskerGap hp0 hp1 hc0 hc1).continuousAt.continuousWithinAt
      have hdiff : ∀ c ∈ Set.Ioo p q,
          HasDerivAt (binaryPinskerGap p) ((c - p) * (1 / (c * (1 - c)) - 4)) c := by
        intro c hc
        exact hasDerivAt_binaryPinskerGap hp0 hp1 (lt_trans hp0 hc.1) (lt_trans hc.2 hq1)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (binaryPinskerGap p)
        (fun x => (x - p) * (1 / (x * (1 - x)) - 4)) hpq hcont hdiff
      have hc0 : 0 < c := lt_trans hp0 hc_mem.1
      have hc1 : c < 1 := lt_trans hc_mem.2 hq1
      have hslope_nonneg : 0 ≤ (binaryPinskerGap p q - binaryPinskerGap p p) / (q - p) := by
        rw [← hc_eq]
        exact mul_nonneg (sub_nonneg.mpr hc_mem.1.le) (hderiv_nonneg_factor c hc0 hc1)
      have hnum : 0 ≤ binaryPinskerGap p q - binaryPinskerGap p p :=
        (div_nonneg_iff.mp hslope_nonneg).elim (fun h => h.1)
          (fun h => absurd (sub_pos.mpr hpq) (not_lt.mpr h.2))
      linarith [hgap_p]
    · linarith [hgap_p]
    · have hcont : ContinuousOn (binaryPinskerGap p) (Set.Icc q p) := by
        intro c hc
        have hc0 : 0 < c := lt_of_lt_of_le hq0 hc.1
        have hc1 : c < 1 := lt_of_le_of_lt hc.2 hp1
        exact (hasDerivAt_binaryPinskerGap hp0 hp1 hc0 hc1).continuousAt.continuousWithinAt
      have hdiff : ∀ c ∈ Set.Ioo q p,
          HasDerivAt (binaryPinskerGap p) ((c - p) * (1 / (c * (1 - c)) - 4)) c := by
        intro c hc
        exact hasDerivAt_binaryPinskerGap hp0 hp1 (lt_trans hq0 hc.1) (lt_trans hc.2 hp1)
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (binaryPinskerGap p)
        (fun x => (x - p) * (1 / (x * (1 - x)) - 4)) hqp hcont hdiff
      have hc0 : 0 < c := lt_trans hq0 hc_mem.1
      have hc1 : c < 1 := lt_trans hc_mem.2 hp1
      have hslope_nonpos : (binaryPinskerGap p p - binaryPinskerGap p q) / (p - q) ≤ 0 := by
        rw [← hc_eq]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc_mem.2.le)
          (hderiv_nonneg_factor c hc0 hc1)
      have hnum : binaryPinskerGap p p - binaryPinskerGap p q ≤ 0 := by
        have hpos : 0 < p - q := sub_pos.mpr hqp
        exact (div_nonpos_iff.mp hslope_nonpos).elim
          (fun h => absurd hpos (not_lt.mpr h.2))
          (fun h => h.1)
      linarith [hgap_p]
  unfold binaryPinskerGap at hgap_nonneg
  linarith

/-- **Exact 1D Gaussian KL Divergence Formula**:
For `0 < σ1` and `0 < σ0`, the 1D Gaussian log-density ratio expectation
`Real.log (σ0 / σ1) + (σ1^2 + (μ1 - μ0)^2) / (2 * σ0^2) - 1 / 2`
equals `(1 / 2) * (σ1^2 / σ0^2 - 1 - Real.log (σ1^2 / σ0^2)) + (μ1 - μ0)^2 / (2 * σ0^2)`. -/
theorem gaussian_kl_1d_exact_algebra {μ1 μ0 σ1 σ0 : ℝ} (_hσ1 : 0 < σ1) (_hσ0 : 0 < σ0) :
    Real.log (σ0 / σ1) + (σ1 ^ 2 + (μ1 - μ0) ^ 2) / (2 * σ0 ^ 2) - 1 / 2 =
      (1 / 2) * (σ1 ^ 2 / σ0 ^ 2 - 1 - Real.log (σ1 ^ 2 / σ0 ^ 2)) +
        (μ1 - μ0) ^ 2 / (2 * σ0 ^ 2) := by
  have hlog_sq : Real.log (σ1 ^ 2 / σ0 ^ 2) = 2 * Real.log (σ1 / σ0) := by
    have hsq : σ1 ^ 2 / σ0 ^ 2 = (σ1 / σ0) ^ 2 := by ring
    rw [hsq, Real.log_pow]
    norm_num
  have hlog_inv : Real.log (σ1 / σ0) = -Real.log (σ0 / σ1) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog_sq, hlog_inv]
  ring

/-- Nonnegativity of the 1D Gaussian KL divergence for `0 < σ1` and `0 < σ0`. -/
theorem gaussian_kl_1d_nonneg {μ1 μ0 σ1 σ0 : ℝ} (hσ1 : 0 < σ1) (hσ0 : 0 < σ0) :
    0 ≤ Real.log (σ0 / σ1) + (σ1 ^ 2 + (μ1 - μ0) ^ 2) / (2 * σ0 ^ 2) - 1 / 2 := by
  rw [gaussian_kl_1d_exact_algebra hσ1 hσ0]
  have hr : 0 < σ1 ^ 2 / σ0 ^ 2 := div_pos (sq_pos_of_pos hσ1) (sq_pos_of_pos hσ0)
  have h1 : 0 ≤ σ1 ^ 2 / σ0 ^ 2 - 1 - Real.log (σ1 ^ 2 / σ0 ^ 2) := by
    linarith [Real.log_le_sub_one_of_pos hr]
  have h2 : 0 ≤ (μ1 - μ0) ^ 2 / (2 * σ0 ^ 2) := by positivity
  linarith

/-- Strict positivity of the 1D Gaussian KL divergence whenever `σ1 ≠ σ0 ∨ μ1 ≠ μ0`. -/
theorem gaussian_kl_1d_pos_of_ne {μ1 μ0 σ1 σ0 : ℝ} (hσ1 : 0 < σ1) (hσ0 : 0 < σ0)
    (hne : σ1 ≠ σ0 ∨ μ1 ≠ μ0) :
    0 < Real.log (σ0 / σ1) + (σ1 ^ 2 + (μ1 - μ0) ^ 2) / (2 * σ0 ^ 2) - 1 / 2 := by
  rw [gaussian_kl_1d_exact_algebra hσ1 hσ0]
  have hr : 0 < σ1 ^ 2 / σ0 ^ 2 := div_pos (sq_pos_of_pos hσ1) (sq_pos_of_pos hσ0)
  have h1 : 0 ≤ σ1 ^ 2 / σ0 ^ 2 - 1 - Real.log (σ1 ^ 2 / σ0 ^ 2) := by
    linarith [Real.log_le_sub_one_of_pos hr]
  have h2 : 0 ≤ (μ1 - μ0) ^ 2 / (2 * σ0 ^ 2) := by positivity
  rcases hne with hσ_ne | hμ_ne
  · have hsq_ne : σ1 ^ 2 ≠ σ0 ^ 2 := by
      intro hsq
      have hsq' : (σ1 - σ0) * (σ1 + σ0) = 0 := by linarith
      rcases mul_eq_zero.mp hsq' with hsub | hadd
      · exact hσ_ne (sub_eq_zero.mp hsub)
      · linarith
    have hr_ne : σ1 ^ 2 / σ0 ^ 2 ≠ 1 := fun h => hsq_ne ((div_eq_one_iff_eq (sq_pos_of_pos hσ0).ne').mp h)
    have hy : σ1 ^ 2 / σ0 ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr_ne
    have hlt : Real.log (σ1 ^ 2 / σ0 ^ 2) < σ1 ^ 2 / σ0 ^ 2 - 1 := by
      by_contra hle
      have hle' : σ1 ^ 2 / σ0 ^ 2 - 1 ≤ Real.log (σ1 ^ 2 / σ0 ^ 2) := le_of_not_gt hle
      have hexp := Real.add_one_lt_exp hy
      have hre : σ1 ^ 2 / σ0 ^ 2 - 1 + 1 = σ1 ^ 2 / σ0 ^ 2 := by ring
      rw [hre] at hexp
      have hexp_mono : Real.exp (σ1 ^ 2 / σ0 ^ 2 - 1) ≤ Real.exp (Real.log (σ1 ^ 2 / σ0 ^ 2)) :=
        Real.exp_le_exp.mpr hle'
      rw [Real.exp_log hr] at hexp_mono
      linarith
    linarith
  · have hμ_pos : 0 < (μ1 - μ0) ^ 2 / (2 * σ0 ^ 2) := by
      exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hμ_ne)) (by positivity)
    linarith

#print axioms kl_f_divergence_nonneg_finite
#print axioms elementary_pinsker_two_point
#print axioms gaussian_kl_1d_exact_algebra
#print axioms gaussian_kl_1d_nonneg
#print axioms gaussian_kl_1d_pos_of_ne

end DeepMathlibKLAndPinsker
