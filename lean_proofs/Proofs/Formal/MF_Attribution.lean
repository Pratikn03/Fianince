import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.Formal

/-!
# Billing-Unit Attribution Core (Zero-Mathlib, Prop 2.9)
-/

def pureKinkBill (tauLin x : Rat) : Rat :=
  tauLin * (if x ≥ 0 then x else -x)

theorem mf_split_invariance_pure_kink_witness :
    pureKinkBill (1/2) 1 = pureKinkBill (1/2) (1/3) + pureKinkBill (1/2) (2/3) := by
  unfold pureKinkBill; decide +kernel

theorem mf_merge_defeats_sign_pair (c gbar muPos muNeg : Rat)
    (hpos : muPos > 0) (hneg : muNeg > 0) (hg : gbar > 0) :
    ¬ (c * muPos ≥ gbar * muPos ∧ (-c) * muNeg ≥ gbar * muNeg) := by
  intro ⟨h1, h2⟩
  have hc1 : gbar ≤ c := by
    have h := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr hpos))
    have hp0 : muPos ≠ 0 := fun he => by rw [he] at hpos; exact absurd hpos (by decide +kernel)
    rw [Rat.mul_assoc gbar muPos muPos⁻¹, Rat.mul_assoc c muPos muPos⁻¹,
        Rat.mul_inv_cancel _ hp0, Rat.mul_one, Rat.mul_one] at h
    exact h
  have hc2 : gbar ≤ -c := by
    have h := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (Rat.inv_pos.mpr hneg))
    have hn0 : muNeg ≠ 0 := fun he => by rw [he] at hneg; exact absurd hneg (by decide +kernel)
    rw [Rat.mul_assoc gbar muNeg muNeg⁻¹, Rat.mul_assoc (-c) muNeg muNeg⁻¹,
        Rat.mul_inv_cancel _ hn0, Rat.mul_one, Rat.mul_one] at h
    exact h
  grind

end MachineMarkets.Formal
