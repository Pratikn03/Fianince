import Mathlib.Tactic

/-!
# Deep GARCH(1,1) Unconditional Variance and ARCH(1) Tail Kurtosis

Formalizes two foundational volatility-clustering and heavy-tail identities:
1. `garch11_unconditional_var`: for `0 < ω`, `0 ≤ α`, `0 ≤ β`, `α + β < 1`,
   the unconditional variance `σ² = ω / (1 - (α + β))` is strictly positive and
   satisfies the fixed-point equation `σ² = ω + (α + β) * σ²`.
2. `arch1_excess_kurtosis_strict`: for `0 < α1` and `3 * α1 ^ 2 < 1`,
   the stationary ARCH(1) kurtosis `3 * (1 - α1 ^ 2) / (1 - 3 * α1 ^ 2)` is
   strictly greater than `3`, proving endogenous fat tails.
-/

namespace DeepGARCHAndTailKurtosis

/-- Unconditional variance positivity and fixed-point identity for a covariance-stationary
GARCH(1,1) process with `α + β < 1`. -/
theorem garch11_unconditional_var {ω α β : ℝ}
    (hω : 0 < ω) (_hα : 0 ≤ α) (_hβ : 0 ≤ β) (hsum : α + β < 1) :
    0 < ω / (1 - (α + β)) ∧
      ω / (1 - (α + β)) = ω + (α + β) * (ω / (1 - (α + β))) := by
  have hden_pos : 0 < 1 - (α + β) := sub_pos.mpr hsum
  have hden_ne : 1 - (α + β) ≠ 0 := hden_pos.ne'
  refine ⟨div_pos hω hden_pos, ?_⟩
  field_simp [hden_ne]
  ring

/-- Strict excess kurtosis (`κ > 3`) for a fourth-moment-stationary ARCH(1) process
with `0 < α1` and `3 * α1^2 < 1`. -/
theorem arch1_excess_kurtosis_strict {α1 : ℝ} (hα1 : 0 < α1) (h3 : 3 * α1 ^ 2 < 1) :
    3 < 3 * (1 - α1 ^ 2) / (1 - 3 * α1 ^ 2) := by
  have hden_pos : 0 < 1 - 3 * α1 ^ 2 := sub_pos.mpr h3
  rw [lt_div_iff₀ hden_pos]
  have hsq : 0 < α1 ^ 2 := sq_pos_of_pos hα1
  linarith

end DeepGARCHAndTailKurtosis
