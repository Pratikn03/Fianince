import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Optimal Audited-Kink Mechanism: Binary Bang-Bang Phase Transition
Algebraic core of Theorem `thm:bang_bang_mechanism` (v65). Zero `sorry`, zero `admit`.
-/

namespace MarketDesignV65

theorem incumbent_ic_iff_qm_ge_one
    {tau p q m : ℝ} (htau : 0 < tau) (hp : p < 1) :
    tau ≤ (p + q * m * (1 - p)) * tau ↔ 1 ≤ q * m := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp
  constructor
  · intro h
    have h1 : 1 ≤ p + q * m * (1 - p) := by nlinarith
    have h2 : (1 - p) * (1 - q * m) ≤ 0 := by linarith
    nlinarith
  · intro hqm
    have h2 : (1 - p) * (1 - q * m) ≤ 0 := by nlinarith
    have h1 : 1 ≤ p + q * m * (1 - p) := by linarith
    nlinarith

theorem bang_bang_switching_threshold
    {alpha gbar p c_audit m : ℝ} :
    ((1 / 2 : ℝ) * alpha * gbar ^ 2 + c_audit / m <
      (1 / 2 : ℝ) * alpha * (gbar / p) ^ 2) ↔
    (c_audit / m < (1 / 2 : ℝ) * alpha * gbar ^ 2 * (p⁻¹ ^ 2 - 1)) := by
  have hsq : (gbar / p) ^ 2 = gbar ^ 2 * p⁻¹ ^ 2 := by
    rw [div_eq_mul_inv, mul_pow]
  rw [hsq]
  constructor <;> intro h <;> linarith

end MarketDesignV65
