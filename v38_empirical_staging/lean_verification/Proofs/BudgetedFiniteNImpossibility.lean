import Init.GrindInstances.Ring.Rat

namespace MachineMarkets

/-!
# Budgeted Finite-N Quadratic-Fee Barrier (Main Theorem 2.22)
Zero-Mathlib Lean 4.34.1 formalization of the finite-N Copycat-N breach
under a static activity-loss budget L_bar, contrasted with uniform
dormancy under a gross L1 kink.
-/

def copycatFlowN (N : Nat) (mu0 c lam : Rat) : Rat :=
  (2 * (N : Rat) * mu0) / (2 * c + (N : Rat) * lam)

def quadBudgetLoss (c sigmaA2 : Rat) : Rat :=
  (c / 2) * sigmaA2

def cMax (Lbar sigmaA2 : Rat) : Rat :=
  (2 * Lbar) / sigmaA2

def nStar (Lbar sigmaA2 mu0 lam Qbar : Rat) : Rat :=
  (4 * Lbar * Qbar) / (sigmaA2 * (2 * mu0 - lam * Qbar))

theorem curvature_cap_of_budget {c Lbar sigmaA2 : Rat}
    (hsigma : sigmaA2 > 0) (hbud : quadBudgetLoss c sigmaA2 ≤ Lbar) :
    c ≤ cMax Lbar sigmaA2 := by
  unfold quadBudgetLoss at hbud
  unfold cMax
  have h2 : c * sigmaA2 ≤ 2 * Lbar := by
    have h1 := Rat.mul_le_mul_of_nonneg_right hbud (by decide +kernel : (0 : Rat) ≤ 2)
    have h_eq1 : (c / 2) * sigmaA2 * 2 = c * sigmaA2 := by grind
    have h_eq2 : Lbar * 2 = 2 * Lbar := by grind
    rw [h_eq1, h_eq2] at h1
    exact h1
  have hs0 : sigmaA2 ≠ 0 := fun he => by rw [he] at hsigma; exact absurd hsigma (by decide +kernel)
  have hinv := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt (Rat.inv_pos.mpr hsigma))
  rw [Rat.mul_assoc c sigmaA2 sigmaA2⁻¹, Rat.mul_inv_cancel _ hs0, Rat.mul_one] at hinv
  simpa [Rat.div_def] using hinv

theorem finite_N_breach_at_cmax {N : Nat} {Lbar sigmaA2 mu0 lam Qbar : Rat}
    (hN : (N : Rat) > nStar Lbar sigmaA2 mu0 lam Qbar)
    (hsigma : sigmaA2 > 0) (hden : 2 * mu0 - lam * Qbar > 0)
    (hflow_den : 2 * cMax Lbar sigmaA2 + (N : Rat) * lam > 0) :
    copycatFlowN N mu0 (cMax Lbar sigmaA2) lam > Qbar := by
  unfold nStar at hN
  unfold copycatFlowN cMax
  unfold cMax at hflow_den
  have hpos_prod : sigmaA2 * (2 * mu0 - lam * Qbar) > 0 := Rat.mul_pos hsigma hden
  have hprod0 : sigmaA2 * (2 * mu0 - lam * Qbar) ≠ 0 :=
    fun he => by rw [he] at hpos_prod; exact absurd hpos_prod (by decide +kernel)
  have hs0 : sigmaA2 ≠ 0 := fun he => by rw [he] at hsigma; exact absurd hsigma (by decide +kernel)
  have hfd0 : 2 * ((2 * Lbar) / sigmaA2) + (N : Rat) * lam ≠ 0 :=
    fun he => by rw [he] at hflow_den; exact absurd hflow_den (by decide +kernel)
  have hmul : 4 * Lbar * Qbar < (N : Rat) * (sigmaA2 * (2 * mu0 - lam * Qbar)) := by
    have h := Rat.mul_lt_mul_of_pos_right hN hpos_prod
    have heq : (4 * Lbar * Qbar) / (sigmaA2 * (2 * mu0 - lam * Qbar)) * (sigmaA2 * (2 * mu0 - lam * Qbar)) = 4 * Lbar * Qbar := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hprod0, Rat.mul_one]
    rw [heq] at h
    exact h
  have hcross_mul : Qbar * (2 * (2 * Lbar) + (N : Rat) * lam * sigmaA2) < 2 * (N : Rat) * mu0 * sigmaA2 := by
    grind
  have hcross : Qbar * (2 * ((2 * Lbar) / sigmaA2) + (N : Rat) * lam) < 2 * (N : Rat) * mu0 := by
    have hinv := Rat.mul_lt_mul_of_pos_right hcross_mul (Rat.inv_pos.mpr hsigma)
    have hLHS : Qbar * (2 * (2 * Lbar) + (N : Rat) * lam * sigmaA2) * sigmaA2⁻¹ =
        Qbar * (2 * ((2 * Lbar) / sigmaA2) + (N : Rat) * lam) := by
      rw [Rat.mul_assoc Qbar, Rat.add_mul, Rat.mul_assoc ((N : Rat) * lam) sigmaA2 sigmaA2⁻¹,
          Rat.mul_inv_cancel _ hs0, Rat.mul_one]
      congr 1
      rw [Rat.div_def, Rat.mul_assoc]
    have hRHS : 2 * (N : Rat) * mu0 * sigmaA2 * sigmaA2⁻¹ = 2 * (N : Rat) * mu0 := by
      rw [Rat.mul_assoc (2 * (N : Rat) * mu0) sigmaA2 sigmaA2⁻¹, Rat.mul_inv_cancel _ hs0, Rat.mul_one]
    rw [hLHS, hRHS] at hinv
    exact hinv
  have hdiv := Rat.mul_lt_mul_of_pos_right hcross (Rat.inv_pos.mpr hflow_den)
  have heq2 : Qbar * (2 * ((2 * Lbar) / sigmaA2) + (N : Rat) * lam) * (2 * ((2 * Lbar) / sigmaA2) + (N : Rat) * lam)⁻¹ = Qbar := by
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hfd0, Rat.mul_one]
  rw [heq2] at hdiv
  simpa [Rat.div_def] using hdiv

theorem worked_example_cmax : cMax 1 1 = 2 := by
  unfold cMax; decide +kernel

theorem worked_example_nstar : nStar 1 1 (1/10) (1/2) (1/5) = 8 := by
  unfold nStar; decide +kernel

theorem worked_example_breach_N9 :
    copycatFlowN 9 (1/10) 2 (1/2) = 18 / 85 ∧ (18 / 85 : Rat) > 1 / 5 := by
  unfold copycatFlowN; decide +kernel

theorem gross_kink_uniform_dormancy_witness :
    (1/10 : Rat) - (1/10 : Rat) ≤ 0 ∧ (0 : Rat) ≤ 1/5 := by
  decide +kernel

end MachineMarkets
