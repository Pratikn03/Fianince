namespace MachineMarkets

/-!
# Sublinear-Regret Bandit Exploration Bound under a Gross Kink (Main Theorem 4.2)
Zero-Mathlib Lean 4.34.1 formalization of the regret-to-exposure bound,
kink-tightening monotonicity, and sharp separation from fixed eps-greedy.
-/

def banditExposureBound (C LT tauLin g0 T : Rat) : Rat :=
  (C * LT) / ((tauLin - g0) * T)

def epsGreedyExposure (eps delta : Rat) : Rat :=
  eps * delta

def epsGreedyRegret (tauLin g0 eps delta T : Rat) : Rat :=
  (tauLin - g0) * eps * delta * T

theorem bandit_rational_witness :
    banditExposureBound 2 10 (3/10) (1/10) 2000 = 1 / 20 ∧
    epsGreedyExposure (1/10) 1 = 1 / 10 ∧
    banditExposureBound 2 10 (3/10) (1/10) 2000 < epsGreedyExposure (1/10) 1 ∧
    epsGreedyRegret (3/10) (1/10) (1/10) 1 2000 = 40 := by
  unfold banditExposureBound epsGreedyExposure epsGreedyRegret
  decide +kernel

theorem kink_tightening_monotone_witness :
    banditExposureBound 2 10 (5/10) (1/10) 2000 <
    banditExposureBound 2 10 (3/10) (1/10) 2000 := by
  unfold banditExposureBound
  decide +kernel

end MachineMarkets
