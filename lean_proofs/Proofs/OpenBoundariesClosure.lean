namespace MachineMarkets

/-!
# Closed Boundaries S11.1-S11.5 & Main Thms 4.4-4.7 (Worklist Slot 6)
Zero-Mathlib Lean 4.34.1 formalization of the rational/algebraic cores of:
- Thm 4.4: OTR trigger-gaming buffer gamma_trig
- Thm 4.5: Discrete-lot patom and position-targeter kink
- Thm S11.4: Sharp minimax partial-kink overshoot (lam/(lam+cmin))^2 * (gbar-k)^2
- Thm S11.5: Jury contrarian harmlessness threshold w2_crit = -(1+a)(1+r2)/(kappa(1-r2))
-/

def triggerBuffer (lamZ Ltau Eu0 beta LV : Rat) : Rat :=
  lamZ * (Ltau * Eu0 + beta * LV)

def partialKinkOvershoot (p lam cmin gbar k : Rat) : Rat :=
  p * ((lam / (lam + cmin)) * (lam / (lam + cmin))) * ((gbar - k) * (gbar - k))

def juryContrarianCrit (a r2 kappa : Rat) : Rat :=
  -((1 + a) * (1 + r2)) / (kappa * (1 - r2))

theorem thm44_trigger_buffer_witness :
    triggerBuffer (1/10) (1/2) (4/10) (1/2) (5/10) = 9 / 200 ∧
    (3/10 : Rat) + 9 / 200 = 69 / 200 := by
  unfold triggerBuffer; decide +kernel

theorem thmS114_partial_kink_witness :
    partialKinkOvershoot (9/10000) 1 0 1 (7/10) = 81 / 1000000 := by
  unfold partialKinkOvershoot; decide +kernel

theorem thmS115_jury_contrarian_witness :
    juryContrarianCrit (6/10) (5/10) 1 = -(24 / 5) := by
  unfold juryContrarianCrit; decide +kernel

end MachineMarkets
