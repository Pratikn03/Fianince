import PublicationRevision54c

/-!
# Paper 1, revision 70: Proposition S11.2(i) (`prop:endogenous_supervisor`), low stakes against the two-sided test

Online Supplement, Proposition `prop:endogenous_supervisor`(i): "Conversely, if `𝓛 (1 - α) < c_d δ₀²`, full
separation prevails (`δ_N* → δ₀`, `P_d → 1`)."

Revision 42 proves this for the one-sided test (`oneSided_lowStakes`, restated as `S11_2_i_lowStakes` in
Revision 54c), and the registers listed the low-stakes case as checked "for the one-sided test at a fixed `α`".
Every other part of the proposition is checked for both normal tests. This file proves the low-stakes case for the
two-sided test `P_α(s) = Φ(s - z_{α/2}) + Φ(-s - z_{α/2})`, `s = √(2J)`, `J = c N δ^n`, from the same general
statement (`lowStakes_separation` of Revision 42b, for any power family).

* `twoSided_lowStakes`: at a fixed `α ∈ (0, 1/2)` with `L (1 - α) < k d₀²`, every best response to the two-sided
  test converges to `d₀` and the detection probability converges to one;
* `S11_2_i_lowStakes_twoSided`: the same with the power written as the rejection probability of the test
  (`P2meas` of Revision 54c).
-/

namespace Paper1Revision70

open Filter Set Paper1Revision42 Paper1Revision54

/-- **Low-stakes separation (two-sided).** At a fixed `α` with `L (1 - α) < k d₀²`, best responses to the
two-sided test converge to `d₀` and detection converges to one. -/
theorem twoSided_lowStakes {α k L d₀ c n : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hk : 0 < k)
    (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n) (hlow : L * (1 - α) < k * d₀ ^ 2) :
    (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P2 α) k L d₀ c n N d → d₀ - ε < d) ∧
    (∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P2 α) k L d₀ c n N d →
      1 - η < P2 α (snr c n N d)) :=
  lowStakes_separation (twoSided_powerFamily (αmin := α) (αbar := α) hα0 le_rfl hα1)
    ⟨le_rfl, le_rfl⟩ hk hL hd₀ hc hn hlow

/-- **Proposition S11.2(i), low stakes, two-sided test**, with the power written as the rejection probability of
the two-sided test in the Gaussian experiment. -/
theorem S11_2_i_lowStakes_twoSided {α k L d₀ c n : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hk : 0 < k)
    (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n) (hlow : L * (1 - α) < k * d₀ ^ 2) :
    (∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P2meas α) k L d₀ c n N d → d₀ - ε < d) ∧
    (∀ η > 0, ∀ᶠ N : ℕ in atTop, ∀ d, IsBestResponse (P2meas α) k L d₀ c n N d →
      1 - η < P2meas α (snr c n N d)) := by
  rw [P2meas_eq]
  exact twoSided_lowStakes hα0 hα1 hk hL hd₀ hc hn hlow

end Paper1Revision70
