namespace MachineMarkets

/-!
# Exact Curvature Bracket for f''(0) = sqrt(2/pi) (Worklist Slot 5)
Zero-Mathlib supplement to InternalNetting.lean certifying Table 6's 0.7979
via exact rational squared bounds.
-/

theorem fpp_zero_rational_bracket :
    (7978 / 10000 : Rat) * (7978 / 10000) = 63648484 / 100000000 ∧
    (7979 / 10000 : Rat) * (7979 / 10000) = 63664441 / 100000000 ∧
    (63648484 / 100000000 : Rat) < 2 / (3141592654 / 1000000000) ∧
    (2 / (3141592653 / 1000000000) : Rat) < 63664441 / 100000000 := by
  decide +kernel

end MachineMarkets
