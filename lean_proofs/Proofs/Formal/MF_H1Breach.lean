namespace MachineMarkets.Formal

/-!
# Class-L H1 Breach Core (Zero-Mathlib, Props 2.17-2.18, Cor 2.19)
-/

def h1ExactBreachIdentity (lam wB2 iota2 mcB2 wA1 wB1 iota1 mcB1 normDm2 : Rat) : Rat :=
  2 * lam * (wB2 * (iota2 - mcB2) - (wA1 - wB1) * (iota1 - mcB1)) - lam * lam * normDm2

def h1CauchySchwarzFloor (lam sigEta iota2 muB normS2Sq : Rat) : Rat :=
  lam * lam * (sigEta * sigEta) + ((iota2 - muB) * (iota2 - muB)) / normS2Sq

theorem h1_worked_instance_rational_check :
    h1CauchySchwarzFloor 1 1 (7978/10000) 0 1 = 163648484 / 100000000 ∧
    (163648484 / 100000000 : Rat) > 16 / 10 ∧
    (183186 / 100000 - 18 / 10 : Rat) / (18 / 10) = 177 / 10000 ∧
    (175763 / 100000 - 17 / 10 : Rat) / (17 / 10) = 339 / 10000 ∧
    (168288 / 100000 - 16 / 10 : Rat) / (16 / 10) = 518 / 10000 := by
  unfold h1CauchySchwarzFloor; decide +kernel

theorem h1_exact_breach_positive_witness :
    h1ExactBreachIdentity 1 (1/2) (1/2) 0 0 0 0 0 (1/4) = 1 / 4 ∧
    h1ExactBreachIdentity 1 (1/2) (1/2) 0 0 0 0 0 (1/4) > 0 := by
  unfold h1ExactBreachIdentity; decide +kernel

end MachineMarkets.Formal
