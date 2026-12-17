import Mathlib.Tactic

/-!
# Square-Root Impact Sublinearity and Volatility-Targeted Absorbing Ball

Formalizes three core stability propositions for volatility-targeted trading under
square-root market impact:
1. `sqrt_impact_sublinear`: for `1 ≤ |u|`, `Real.sqrt |u| ≤ |u|`.
2. `vol_target_position_cap`: for `0 < σ_hat` and `0 ≤ σ_target`, the volatility-targeted
   position `w := σ_target / σ_hat` satisfies `w * σ_hat = σ_target` and
   `|w * σ_hat| = σ_target`.
3. `absorbing_ball_invariant`: under contractive gain `0 ≤ a < 1` and bounded impact
   `0 ≤ C_bound`, the ball `|x| ≤ C_bound / (1 - a)` is forward-invariant, ruling out
   finite-time blow-up.
-/

namespace SqrtImpactAndVolTarget

theorem sqrt_impact_sublinear {u : ℝ} (hu : 1 ≤ |u|) :
    Real.sqrt |u| ≤ |u| := by
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have hsq : |u| ≤ |u| ^ 2 := by nlinarith
  rw [Real.sqrt_le_iff]
  exact ⟨hu0, hsq⟩

theorem vol_target_position_cap {σ_hat σ_target : ℝ}
    (hσ_hat : 0 < σ_hat) (hσ_target : 0 ≤ σ_target) :
    let w := σ_target / σ_hat
    w * σ_hat = σ_target ∧ |w * σ_hat| = σ_target := by
  intro w
  have hw : w * σ_hat = σ_target := div_mul_cancel₀ σ_target hσ_hat.ne'
  refine ⟨hw, ?_⟩
  rw [hw, abs_of_nonneg hσ_target]

theorem absorbing_ball_invariant {a C_bound x x_next : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (_hC : 0 ≤ C_bound)
    (hstep : |x_next| ≤ a * |x| + C_bound)
    (hx : |x| ≤ C_bound / (1 - a)) :
    |x_next| ≤ C_bound / (1 - a) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have h1a_ne : 1 - a ≠ 0 := h1a.ne'
  have hmul : a * |x| ≤ a * (C_bound / (1 - a)) := mul_le_mul_of_nonneg_left hx ha0
  have hEq : a * (C_bound / (1 - a)) + C_bound = C_bound / (1 - a) := by
    field_simp [h1a_ne]
    ring
  linarith

end SqrtImpactAndVolTarget
