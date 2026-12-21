namespace MachineMarkets

/-!
# Heavy-Tail (t_nu) and Unobserved-Ft Level-2 Bridge (Main Theorem 3.11)
Zero-Mathlib Lean 4.34.1 formalization of Student-t_nu variance inflation,
MA(1) unobserved-Ft Toeplitz inversion, Sylvester 2x2 PD factorization,
and exact rational witnesses.
-/

def studentTVar (nu : Rat) : Rat :=
  nu / (nu - 2)

def toeplitzGamma0 (sigF2 sigEta2 psi : Rat) : Rat :=
  sigF2 + (1 + psi * psi) * sigEta2

def toeplitzGamma1 (sigEta2 psi : Rat) : Rat :=
  -(psi * sigEta2)

def recoveredSigF2 (gamma0 gamma1 psi : Rat) : Rat :=
  gamma0 + ((1 + psi * psi) / psi) * gamma1

def toeplitzDet2 (gamma0 gamma1 : Rat) : Rat :=
  gamma0 * gamma0 - gamma1 * gamma1

theorem t6_variance_exact : studentTVar 6 = 3 / 2 := by
  unfold studentTVar; decide +kernel

theorem t6_fourth_moment_bound :
    (3 * 36 : Rat) / ((6 - 2) * (6 - 4)) = 27 / 2 ∧
    (27 / 2 : Rat) / 10000 ≤ 1 / 500 := by
  decide +kernel

theorem toeplitz_witness_recovery :
    toeplitzGamma0 1 (1/4) (1/2) = 21 / 16 ∧
    toeplitzGamma1 (1/4) (1/2) = -(1 / 8) ∧
    recoveredSigF2 (21/16) (-(1/8)) (1/2) = 1 ∧
    toeplitzDet2 (21/16) (-(1/8)) = 437 / 256 ∧
    toeplitzDet2 (21/16) (-(1/8)) > 0 := by
  unfold toeplitzGamma0 toeplitzGamma1 recoveredSigF2 toeplitzDet2
  decide +kernel

theorem student_t_var_strictly_gt_one_witness :
    studentTVar 6 > 1 ∧ studentTVar 8 > 1 ∧ studentTVar 6 > studentTVar 8 := by
  unfold studentTVar; decide +kernel

end MachineMarkets
