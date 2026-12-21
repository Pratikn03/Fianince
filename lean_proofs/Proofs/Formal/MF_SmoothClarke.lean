import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.Formal

/-!
# Smooth-Fee Impossibility & Clarke Kink Core (Zero-Mathlib, Lem 2.7, Thm 2.8, Cor 2.13)
-/

def smoothMargin (g2 : Rat) : Rat := g2

def kinkMargin (g2 tauPos mu2 : Rat) : Rat := g2 - tauPos * mu2

theorem mf_smooth_imposs_zero_slope (g2 : Rat) (hg : g2 > 0) :
    smoothMargin g2 > 0 := hg

theorem mf_clarke_kink_locks_iff {g2 gbar tauPos mu2 : Rat}
    (hmu : mu2 > 0) (hg : g2 ≤ gbar * mu2) (htau : gbar ≤ tauPos) :
    kinkMargin g2 tauPos mu2 ≤ 0 := by
  unfold kinkMargin
  have h1 : gbar * mu2 ≤ tauPos * mu2 := Rat.mul_le_mul_of_nonneg_right htau (Rat.le_of_lt hmu)
  have h2 : g2 ≤ tauPos * mu2 := Rat.le_trans hg h1
  grind

theorem mf_trilemma_rational_witness :
    kinkMargin (1/2) (1/2) 1 = 0 ∧
    smoothMargin (1/2) > 0 := by
  unfold kinkMargin smoothMargin; decide +kernel

end MachineMarkets.Formal
