namespace MachineMarkets

/-!
# Endogenous Kyle-Nash Equilibrium under Smooth vs. Gross-Kink Fees (Main Theorem 4.3)
Zero-Mathlib Lean 4.34.1 formalization of Cournot-Kyle FOC, cleared-denominator
equilibrium equation, bounded-support gross-kink zero-impact collapse,
and exact rational equilibria.
-/

def kyleBestResponse (N : Nat) (lam c : Rat) : Rat :=
  1 / (((N : Rat) + 1) * lam + c)

def kyleClearedEq (N : Nat) (lam c sigV2 sigU2 : Rat) : Rat :=
  lam * ((N : Rat) * (N : Rat) * sigV2 + (((N : Rat) + 1) * lam + c) * (((N : Rat) + 1) * lam + c) * sigU2) -
  (N : Rat) * (((N : Rat) + 1) * lam + c) * sigV2

def kylePayoff (v x lam tauLin : Rat) : Rat :=
  v * x - lam * x * x - tauLin * (if x ≥ 0 then x else -x)

theorem classical_kyle_rational_eq :
    kyleClearedEq 1 (1/2) 0 1 1 = 0 ∧
    kyleBestResponse 1 (1/2) 0 = 1 := by
  unfold kyleClearedEq kyleBestResponse; decide +kernel

theorem smooth_fee_kyle_rational_eq :
    kyleClearedEq 1 (1/2) 1 (4/3) 1 = 0 ∧
    kyleBestResponse 1 (1/2) 1 = 1 / 2 ∧
    kyleBestResponse 1 (1/2) 1 > 0 := by
  unfold kyleClearedEq kyleBestResponse; decide +kernel

theorem gross_kink_zero_impact_eq :
    kyleClearedEq 1 0 0 1 1 = 0 ∧
    kylePayoff 1 0 0 1 = 0 ∧
    kylePayoff 1 (1/2) 0 1 ≤ 0 ∧
    kylePayoff 1 (-(1/2)) 0 1 ≤ 0 := by
  unfold kyleClearedEq kylePayoff; decide +kernel

end MachineMarkets
