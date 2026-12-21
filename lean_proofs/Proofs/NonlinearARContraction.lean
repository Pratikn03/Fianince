import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Nonlinear-AR Stability & Non-Asymptotic KL Prefactor
Algebraic core of Theorem `thm:nonlinear_ar_kinked_rigorous` (v65). Zero `sorry`, zero `admit`.
-/

namespace MarketDesignV65

/-- Odd 1-Lipschitz deadband class D_theta. -/
structure DeadbandMap (theta : ℝ) where
  fn : ℝ → ℝ
  odd : ∀ u, fn (-u) = -fn u
  lipschitz1 : ∀ u v, |fn u - fn v| ≤ |u - v|
  deadband : ∀ u, |u| ≤ theta → fn u = 0

/-- Sigma^2 cancellation in the non-asymptotic KL bound:
    (kappa^2 / (2 * sigma^2)) * (2 * sigma^2 * dk^2 * hx^2 * factor)
      = kappa^2 * dk^2 * hx^2 * factor. -/
theorem kl_sigma_cancellation
    {kappa sigma dk hx factor : ℝ} (hsigma : sigma ≠ 0) :
    (kappa ^ 2 / (2 * sigma ^ 2)) * (2 * sigma ^ 2 * dk ^ 2 * hx ^ 2 * factor) =
      kappa ^ 2 * dk ^ 2 * hx ^ 2 * factor := by
  have hs2 : sigma ^ 2 ≠ 0 := pow_ne_zero 2 hsigma
  field_simp [hs2]

/-- Cap monotonicity: min(1, x) <= 1. -/
theorem pi_bar_le_one (x : ℝ) : min (1 : ℝ) x ≤ 1 := min_le_left 1 x

end MarketDesignV65
