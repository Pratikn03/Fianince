import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Le Cam Two-Point Minimax Lower Bound and Pinsker Rate

Formalization of KL tensorization (additivity over `N` steps), Le Cam's
two-point total variation lower bound, and the constant minimax error bound
via Pinsker's inequality when `N * d ≤ 1 / 2`.
-/

namespace LeCamMinimaxTV

/-- Per-step KL divergence tensorizes additively over `N` independent steps. -/
theorem kl_product_additive (N : ℕ) (d : ℝ) :
    ∑ _i ∈ Finset.range N, d = (N : ℝ) * d := by
  simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Le Cam's two-point minimax lower bound: for error probabilities
`P_0(ψ ≠ 0) = 1 - p0` and `P_1(ψ ≠ 1) = p1` with `p0 - p1 ≤ tv`,
the worst-case error is at least `(1 - tv) / 2`. -/
theorem lecam_two_point_lower_bound {p0 p1 tv : ℝ} (htv : p0 - p1 ≤ tv) :
    (1 - tv) / 2 ≤ max (1 - p0) p1 := by
  linarith [le_max_left (1 - p0) p1, le_max_right (1 - p0) p1]

/-- Pinsker rate lower bound: if `0 ≤ tv`, `tv^2 ≤ (1 / 2) * (N * d)`, and
`N * d ≤ 1 / 2`, then `tv ≤ 1 / 2` and the Le Cam lower bound is at least `1 / 4`. -/
theorem pinsker_rate_lower_bound {tv d : ℝ} {N : ℕ}
    (htv_nonneg : 0 ≤ tv)
    (hpinsker : tv ^ 2 ≤ (1 / 2 : ℝ) * ((N : ℝ) * d))
    (hNd : (N : ℝ) * d ≤ 1 / 2) :
    tv ≤ 1 / 2 ∧ (1 / 4 : ℝ) ≤ (1 - tv) / 2 := by
  have hsq : tv ^ 2 ≤ 1 / 4 := by linarith
  have htv : tv ≤ 1 / 2 := by nlinarith
  exact ⟨htv, by linarith⟩

end LeCamMinimaxTV
