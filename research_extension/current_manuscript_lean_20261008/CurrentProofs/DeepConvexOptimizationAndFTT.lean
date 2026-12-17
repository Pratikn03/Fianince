import Mathlib.Tactic

/-!
# Deep Convex Optimization and the Fundamental Theorem of Trading (FTT)

Formalizes the exact global optimality and deadband characterization of the
L1-penalized quadratic trading objective (the Fundamental Theorem of Trading):
`fttObjective c τ g u = c * u ^ 2 - g * u + τ * |u|`.

1. `softThreshold_global_optimality`: for `0 < c`, `0 ≤ τ`, and any `g u : ℝ`,
   `fttObjective c τ g (softThreshold c τ g) ≤ fttObjective c τ g u`.
2. `softThreshold_deadband_iff`: for `0 < c` and `0 ≤ τ`,
   `softThreshold c τ g = 0 ↔ |g| ≤ τ`.
-/

namespace DeepConvexOptimizationAndFTT

/-- The L1-regularized quadratic trading objective `c * u^2 - g * u + τ * |u|`. -/
noncomputable def fttObjective (c τ g u : ℝ) : ℝ :=
  c * u ^ 2 - g * u + τ * |u|

/-- The soft-thresholding operator solving the FTT convex optimization problem. -/
noncomputable def softThreshold (c τ g : ℝ) : ℝ :=
  if τ < g then (g - τ) / (2 * c)
  else if g < -τ then (g + τ) / (2 * c)
  else 0

/-- Global optimality of soft-thresholding for the L1-penalized quadratic FTT objective. -/
theorem softThreshold_global_optimality {c τ : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) (g u : ℝ) :
    fttObjective c τ g (softThreshold c τ g) ≤ fttObjective c τ g u := by
  unfold fttObjective softThreshold
  have h2c_pos : 0 < 2 * c := by linarith
  have h2c_ne : 2 * c ≠ 0 := h2c_pos.ne'
  split_ifs with hpos hneg
  · -- Case 1: `τ < g`, so `u* = (g - τ) / (2 * c) > 0`.
    have hu_pos : 0 < (g - τ) / (2 * c) := div_pos (sub_pos.mpr hpos) h2c_pos
    rw [abs_of_pos hu_pos]
    have hsq : 0 ≤ c * (u - (g - τ) / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have hdiff :
        c * u ^ 2 - g * u + τ * u -
            (c * ((g - τ) / (2 * c)) ^ 2 - g * ((g - τ) / (2 * c)) + τ * ((g - τ) / (2 * c))) =
          c * (u - (g - τ) / (2 * c)) ^ 2 := by
      field_simp [h2c_ne]
      ring
    have hτu : τ * u ≤ τ * |u| := mul_le_mul_of_nonneg_left (le_abs_self u) hτ
    linarith
  · -- Case 2: `g < -τ`, so `u* = (g + τ) / (2 * c) < 0`.
    have hu_neg : (g + τ) / (2 * c) < 0 := div_neg_of_neg_of_pos (by linarith) h2c_pos
    rw [abs_of_neg hu_neg]
    have hsq : 0 ≤ c * (u - (g + τ) / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have hdiff :
        c * u ^ 2 - g * u - τ * u -
            (c * ((g + τ) / (2 * c)) ^ 2 - g * ((g + τ) / (2 * c)) + τ * -((g + τ) / (2 * c))) =
          c * (u - (g + τ) / (2 * c)) ^ 2 := by
      field_simp [h2c_ne]
      ring
    have hτu : -(τ * u) ≤ τ * |u| := by
      have hneg_abs : -u ≤ |u| := neg_le_abs u
      nlinarith [mul_le_mul_of_nonneg_left hneg_abs hτ]
    linarith
  · -- Case 3: `|g| ≤ τ`, so `u* = 0`.
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      abs_zero, add_zero]
    have hcu2 : 0 ≤ c * u ^ 2 := mul_nonneg hc.le (sq_nonneg u)
    have hgu_abs : g * u ≤ |g| * |u| := by
      calc
        g * u ≤ |g * u| := le_abs_self (g * u)
        _ = |g| * |u| := abs_mul g u
    have hg_le : |g| ≤ τ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hτu : |g| * |u| ≤ τ * |u| := mul_le_mul_of_nonneg_right hg_le (abs_nonneg u)
    linarith

/-- Deadband characterization: soft-thresholding vanishes iff the expected return
lies within the transaction-cost deadband `|g| ≤ τ`. -/
theorem softThreshold_deadband_iff {c τ : ℝ} (hc : 0 < c) (_hτ : 0 ≤ τ) (g : ℝ) :
    softThreshold c τ g = 0 ↔ |g| ≤ τ := by
  unfold softThreshold
  have h2c_ne : 2 * c ≠ 0 := by linarith
  split_ifs with hpos hneg
  · constructor
    · intro h
      have hgt : g - τ = 0 := (div_eq_zero_iff.mp h).resolve_right h2c_ne
      linarith
    · intro habs
      have hg_le : g ≤ τ := (abs_le.mp habs).2
      linarith
  · constructor
    · intro h
      have hgt : g + τ = 0 := (div_eq_zero_iff.mp h).resolve_right h2c_ne
      linarith
    · intro habs
      have hneg_le : -τ ≤ g := (abs_le.mp habs).1
      linarith
  · constructor
    · intro _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro _
      rfl

end DeepConvexOptimizationAndFTT
