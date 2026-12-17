import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# ODE Averaging Limits, Discrete Gronwall Contraction, and Boundary-Layer Scaling

Classical discrete Gronwall contraction, Euler-step exponential bound, and
boundary-layer cubic root scaling.
-/

namespace ODEAveragingLimits

theorem discrete_gronwall_contraction {e : ℕ → ℝ} {ρ B : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B)
    (_he0 : 0 ≤ e 0) (hstep : ∀ k, e (k + 1) ≤ ρ * e k + B) :
    ∀ n : ℕ, e n ≤ ρ ^ n * e 0 + B / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  intro n
  induction n with
  | zero =>
    have hdiv : 0 ≤ B / (1 - ρ) := div_nonneg hB h1ρ.le
    simp only [pow_zero, one_mul]
    linarith
  | succ n ih =>
    have h1 : e (n + 1) ≤ ρ * e n + B := hstep n
    have h2 : ρ * e n + B ≤ ρ * (ρ ^ n * e 0 + B / (1 - ρ)) + B := by
      nlinarith [ih, hρ0]
    have h3 : ρ * (ρ ^ n * e 0 + B / (1 - ρ)) + B =
        ρ ^ (n + 1) * e 0 + B / (1 - ρ) := by
      have hne : 1 - ρ ≠ 0 := h1ρ.ne'
      field_simp
      ring
    linarith

theorem euler_step_exp_bound {x : ℝ} (_hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

theorem boundary_layer_scaling {J κ α ε : ℝ}
    (hJ : 0 < J) (hκ : 0 < κ) (hα : 0 < α) (hε : α * J < ε) :
    ((J * κ * α) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = J * κ * α ∧ J * κ * α < κ * ε := by
  constructor
  · have hnonneg : 0 ≤ J * κ * α := by positivity
    rw [← Real.rpow_natCast ((J * κ * α) ^ (1 / 3 : ℝ)) 3]
    rw [← Real.rpow_mul hnonneg]
    norm_num
  · have hmul : α * J * κ < ε * κ := mul_lt_mul_of_pos_right hε hκ
    linarith

end ODEAveragingLimits
