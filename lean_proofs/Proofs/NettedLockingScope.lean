import Init.GrindInstances.Ring.Rat

namespace MachineMarkets.NettedLockingScope

/-!
# Which twins an unaudited firm-netted kink locks (scope of Theorem `thm:bang_bang_mechanism`)

The marginal netted fee of a dormant signal `s` against the firm's other flow `u` is
`tau * (E[sgn(u) s 1{u ≠ 0}] + E[|s| 1{u = 0}])` (Theorem `thm:mf_netting_atom`(i)).
1. Balanced spread twins (`E[sgn(u) s] = 0`, `E[|s| | u = 0] = E|s|`) pay `tau * p * mu`,
   so they are locked exactly when `gbar ≤ p * tau`.
2. A conditioning twin (trades only when `u ≠ 0`) pays zero at every rate `tau`, so no
   unaudited netted rate locks a class that contains it.
Part 2 is shown on an explicit finite probability space with netting atom `1/4`.
-/

/-- Sign of a rational number. -/
def sgn (x : Rat) : Rat := if x > 0 then 1 else if x < 0 then -1 else 0

/-- Absolute value of a rational number. -/
def absR (x : Rat) : Rat := if x ≥ 0 then x else -x

/-- A finite probability space: atoms `(probability, u, s)`. -/
abbrev Space := List (Rat × Rat × Rat)

/-- Expectation of `f u s`. -/
def expect (f : Rat → Rat → Rat) : Space → Rat
  | [] => 0
  | (p, u, s) :: t => p * f u s + expect f t

/-- Integrand of the netted marginal fee at unit rate. -/
def nettedUnit (u s : Rat) : Rat := if u = 0 then absR s else sgn u * s

/-- Netted marginal fee at rate `tau`. -/
def nettedFee (tau : Rat) (X : Space) : Rat := tau * expect nettedUnit X

/-- Other flow `u` is `0` with probability `1/4` and `±1` with probability `3/8` each;
the spread signal `s = ±1` is fair and independent of `u`. -/
def spreadTwin : Space :=
  [(1/8, 0, 1), (1/8, 0, -1), (3/16, 1, 1), (3/16, 1, -1), (3/16, -1, 1), (3/16, -1, -1)]

/-- The same signal switched off when `u = 0`. -/
def conditioningTwin : Space :=
  [(1/8, 0, 0), (1/8, 0, 0), (3/16, 1, 1), (3/16, 1, -1), (3/16, -1, 1), (3/16, -1, -1)]

/-- A balanced spread twin with profit `gbar * mu` is locked iff `gbar ≤ p * tau`. -/
theorem balanced_spread_locked_iff {gbar p tau mu : Rat} (hmu : mu > 0) :
    gbar * mu ≤ tau * (p * mu) ↔ gbar ≤ p * tau := by
  constructor
  · intro h
    by_cases hc : gbar ≤ p * tau
    · exact hc
    · have hd : gbar - p * tau > 0 := by grind
      have hm : (gbar - p * tau) * mu > 0 := Rat.mul_pos hd hmu
      grind
  · intro h
    by_cases he : gbar = p * tau
    · have e : gbar * mu = tau * (p * mu) := by rw [he]; grind
      grind
    · have hd : p * tau - gbar > 0 := by grind
      have hm : (p * tau - gbar) * mu > 0 := Rat.mul_pos hd hmu
      grind

theorem spread_unit_fee : expect nettedUnit spreadTwin = 1 / 4 := by decide +kernel

theorem conditioning_unit_fee : expect nettedUnit conditioningTwin = 0 := by decide +kernel

/-- The witness spread twin pays the netting-atom share `1/4` of the rate. -/
theorem spread_twin_fee (tau : Rat) : nettedFee tau spreadTwin = tau / 4 := by
  unfold nettedFee; rw [spread_unit_fee]; grind

/-- The conditioning twin pays nothing at the margin, whatever the rate. -/
theorem conditioning_twin_fee (tau : Rat) : nettedFee tau conditioningTwin = 0 := by
  unfold nettedFee; rw [conditioning_unit_fee]; grind

/-- The conditioning twin does trade: its mean absolute signal is `3/4`. -/
theorem conditioning_twin_active :
    expect (fun _ s => absR s) conditioningTwin = 3 / 4 := by decide +kernel

/-- No unaudited netted rate locks a profitable conditioning twin. -/
theorem no_unaudited_rate_locks_conditioning {g : Rat} (hg : g > 0) (tau : Rat) :
    ¬ g ≤ nettedFee tau conditioningTwin := by
  rw [conditioning_twin_fee]; grind

/-- The rate `gbar / p_atom` locks the spread twin but not the conditioning twin, each with
unit profit exactly `gbar` (`gbar = 1`, `p_atom = 1/4`, rate `4`). -/
theorem rate_gbar_over_p_separates_twins :
    (1 : Rat) ≤ nettedFee 4 spreadTwin ∧ ¬ (3 / 4 : Rat) ≤ nettedFee 4 conditioningTwin := by
  rw [spread_twin_fee, conditioning_twin_fee]; decide +kernel

end MachineMarkets.NettedLockingScope
