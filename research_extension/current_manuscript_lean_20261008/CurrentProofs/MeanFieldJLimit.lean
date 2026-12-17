import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mean-Field J-Limit Invariance and Finite-Population Variance Decay

Classical finite-population O(1/J) variance decay, mean-field impact
invariance across J agents, and deviation threshold scaling.
-/

namespace MeanFieldJLimit

theorem mean_field_impact_invariance (J : ℕ) (hJ : 0 < J) (κ0 q : ℝ) :
    ∑ _i ∈ Finset.range J, (κ0 / (J : ℝ)) * q = κ0 * q := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  field_simp

theorem finite_population_variance_decay {σ2 : ℝ} {J : ℕ}
    (hσ : 0 < σ2) (hJ : 0 < J) :
    0 < σ2 / (J : ℝ) :=
  div_pos hσ (Nat.cast_pos.mpr hJ)

theorem finite_population_variance_strict_anti {σ2 : ℝ} {J1 J2 : ℕ}
    (hσ : 0 < σ2) (hJ1 : 0 < J1) (hJ : J1 < J2) :
    σ2 / (J2 : ℝ) < σ2 / (J1 : ℝ) :=
  div_lt_div_of_pos_left hσ (Nat.cast_pos.mpr hJ1) (Nat.cast_lt.mpr hJ)

theorem mean_field_deviation_threshold {σ2 ε : ℝ} {J : ℕ}
    (hσ : 0 < σ2) (hε : 0 < ε) (hJ : (J : ℝ) > σ2 / ε) :
    σ2 / (J : ℝ) < ε := by
  have hJpos : 0 < (J : ℝ) := lt_of_lt_of_le (div_pos hσ hε) hJ.le
  rw [div_lt_iff₀ hJpos]
  have h1 : σ2 / ε * ε < (J : ℝ) * ε := mul_lt_mul_of_pos_right hJ hε
  rw [div_mul_cancel₀ _ hε.ne'] at h1
  linarith

end MeanFieldJLimit
