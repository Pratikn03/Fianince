import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.Formal

/-!
# Non-Local Entry & Audit Deterrence Core (Zero-Mathlib, Props 2.10-2.11)
-/

def minAuditProb (tauLin absC phiFine : Rat) : Rat :=
  (tauLin + absC) / phiFine

def fixedCostSmoothCap (gk F c vk : Rat) : Rat :=
  (gk * gk / (2 * F) - c) / vk

theorem mf_expected_fine_deterrence_bound (tauLin absC phiFine pa : Rat)
    (hphi : phiFine > 0) (hpa : pa ≥ minAuditProb tauLin absC phiFine) :
    pa * phiFine ≥ tauLin + absC := by
  unfold minAuditProb at hpa
  have hmul := Rat.mul_le_mul_of_nonneg_right hpa (Rat.le_of_lt hphi)
  have hne : phiFine ≠ 0 := fun he => by rw [he] at hphi; exact absurd hphi (by decide +kernel)
  have hcancel : (tauLin + absC) / phiFine * phiFine = tauLin + absC := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one]
  rw [hcancel] at hmul
  exact hmul

theorem mf_fixed_cost_audit_witness :
    minAuditProb (1/2) (1/4) 2 = 3 / 8 ∧
    fixedCostSmoothCap 1 (1/10) 0 1 = 5 := by
  unfold minAuditProb fixedCostSmoothCap; decide +kernel

end MachineMarkets.Formal
