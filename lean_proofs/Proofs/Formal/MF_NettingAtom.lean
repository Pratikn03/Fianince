import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.Formal

/-!
# Netting Atom Algebraic Core (Zero-Mathlib, Main Theorem 2.6)
Exact rational verification of one-sided derivatives, deadband collapse at
p_atom = 0, and linear p_atom shrinkage for spread twins.
-/

def nettingRightDeriv (tauLin eSgnU0S eAbsSZero : Rat) : Rat :=
  tauLin * (eSgnU0S + eAbsSZero)

def nettingLeftDeriv (tauLin eSgnU0S eAbsSZero : Rat) : Rat :=
  tauLin * (eSgnU0S - eAbsSZero)

def nettingDeadbandHalfWidth (tauLin eAbsSZero : Rat) : Rat :=
  tauLin * eAbsSZero

theorem mf_netting_atom_one_sided_derivs_witness :
    nettingRightDeriv (1/2) 0 (1/4) = 1 / 8 ∧
    nettingLeftDeriv (1/2) 0 (1/4) = -(1 / 8) ∧
    nettingDeadbandHalfWidth (1/2) (1/4) = 1 / 8 := by
  unfold nettingRightDeriv nettingLeftDeriv nettingDeadbandHalfWidth; decide +kernel

theorem mf_netting_atom_kink_annihilation (tauLin eSgnU0S : Rat) :
    nettingRightDeriv tauLin eSgnU0S 0 = nettingLeftDeriv tauLin eSgnU0S 0 := by
  unfold nettingRightDeriv nettingLeftDeriv
  grind

theorem mf_spread_twin_linear_shrinkage (tauLin pAtom muS : Rat) :
    nettingDeadbandHalfWidth tauLin (pAtom * muS) = pAtom * (tauLin * muS) := by
  unfold nettingDeadbandHalfWidth
  rw [← Rat.mul_assoc, Rat.mul_comm tauLin pAtom, Rat.mul_assoc]

end MachineMarkets.Formal
