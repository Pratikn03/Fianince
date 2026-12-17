import Mathlib.Tactic

/-!
# Paper 1 — Section 6 Closure Theorems

Formalizes the remaining Section 6 analytic propositions and remarks for Paper 1:

1. `cournot_gradient_destabilization` (`prop:adapt_cournot`):
   For `2 ≤ J`, `0 < κ`, `0 < α_c`, if `2 / ((J : ℝ) * κ) < α_c`, then the symmetric
   Cournot error multiplier satisfies `1 - (J : ℝ) * κ * α_c < -1` and
   `1 < |1 - (J : ℝ) * κ * α_c|`.
2. `adaptive_crowding_cliff` (`thm:adapt_crowding`):
   `1 < crowdingBudget J κ q a_base ↔ (1 - a_base) / (κ * q) < (J : ℝ)`.
3. `open_set_nonid_baseline_invariance` & `tax_collapse_sign_flip` (`thm:adapt_nonid`):
   Pre-shock characteristic coefficient invariance when `Φ2 = 0`, and exact sign
   reversal between `0 < s0` and `s_tax < 0`.
4. `linear_ftt_l1_deadband` & `quad_tax_zero_threshold`:
   `L_1` deadband `0 ≤ τ_lin * |u| - g * u` for `|g| ≤ τ_lin`, versus strict
   interior activation `u_star ≠ 0` and `(c_eff * u_star ^ 2 - g * u_star) < 0`
   for `0 < c_eff` and `g ≠ 0`.
5. `mixed_holding_dc_crit`:
   For `0 < γ` and `0 < s_base`, `s_base / (1 + γ) < s_base` and `1 / (1 + γ) < 1`.
-/

namespace Paper1Section6Closure

/-- **Cournot gradient destabilization (`prop:adapt_cournot`):**
    For `2 ≤ J`, `0 < κ`, `0 < α_c`, whenever `2 / ((J : ℝ) * κ) < α_c`, the symmetric
    Cournot error multiplier `1 - (J : ℝ) * κ * α_c` satisfies `1 - (J : ℝ) * κ * α_c < -1`
    and `1 < |1 - (J : ℝ) * κ * α_c|`. -/
theorem cournot_gradient_destabilization (J : ℕ) (hJ : 2 ≤ J)
    (κ α_c : ℝ) (hκ : 0 < κ) (_hα : 0 < α_c)
    (hstep : 2 / ((J : ℝ) * κ) < α_c) :
    1 - (J : ℝ) * κ * α_c < -1 ∧ 1 < |1 - (J : ℝ) * κ * α_c| := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by
    have : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    linarith
  have hJκ_pos : 0 < (J : ℝ) * κ := mul_pos hJ_pos hκ
  have hmul : 2 < (J : ℝ) * κ * α_c := by
    have h := (div_lt_iff₀ hJκ_pos).mp hstep
    linarith
  have hlt : 1 - (J : ℝ) * κ * α_c < -1 := by linarith
  have habs : 1 < |1 - (J : ℝ) * κ * α_c| := by
    rw [lt_abs]
    right
    linarith
  exact ⟨hlt, habs⟩

/-- Effective adaptive crowding budget `J * κ * q / (1 - a_base)`. -/
noncomputable def crowdingBudget (J : ℕ) (κ q a_base : ℝ) : ℝ :=
  (J : ℝ) * κ * q / (1 - a_base)

/-- **Adaptive crowding cliff (`thm:adapt_crowding`):**
    For `0 < κ`, `0 < q`, `a_base < 1`, the crowding budget exceeds `1` if and only if
    `J` exceeds `(1 - a_base) / (κ * q)`. -/
theorem adaptive_crowding_cliff (J : ℕ) (κ q a_base : ℝ)
    (hκ : 0 < κ) (hq : 0 < q) (ha : a_base < 1) :
    1 < crowdingBudget J κ q a_base ↔ (1 - a_base) / (κ * q) < (J : ℝ) := by
  unfold crowdingBudget
  have h1a : 0 < 1 - a_base := sub_pos.mpr ha
  have hκq : 0 < κ * q := mul_pos hκ hq
  rw [one_lt_div h1a, div_lt_iff₀ hκq]
  constructor
  · intro h
    linarith [mul_assoc (J : ℝ) κ q]
  · intro h
    linarith [mul_assoc (J : ℝ) κ q]

/-- **Open-set non-identification baseline invariance (`thm:adapt_nonid`):**
    When slow weights are inactive (`Φ2 = 0`), the pre-shock characteristic
    coefficient `w1 * 1 + w2 * Φ2` is identically `w1`, independent of `(w2, τ_tx)`. -/
theorem open_set_nonid_baseline_invariance (w1 w2 _τ_tx Φ2 : ℝ) (hΦ2 : Φ2 = 0) :
    w1 * 1 + w2 * Φ2 = w1 := by
  rw [hΦ2]
  ring

/-- **Tax-collapse sign flip (`thm:adapt_nonid`):**
    For `0 < s0` and `s_tax < 0`, we have `s_tax < 0 < s0` and `0 < s0 - s_tax`. -/
theorem tax_collapse_sign_flip (s0 s_tax : ℝ) (hs0 : 0 < s0) (hstax : s_tax < 0) :
    (s_tax < 0 ∧ 0 < s0) ∧ 0 < s0 - s_tax := by
  exact ⟨⟨hstax, hs0⟩, sub_pos.mpr (lt_trans hstax hs0)⟩

/-- **Linear-FTT `L_1` deadband:**
    For `0 ≤ τ_lin` and `|g| ≤ τ_lin`, every `u : ℝ` satisfies `0 ≤ τ_lin * |u| - g * u`. -/
theorem linear_ftt_l1_deadband (g τ_lin : ℝ) (_hτ : 0 ≤ τ_lin) (hg : |g| ≤ τ_lin) :
    ∀ u : ℝ, 0 ≤ τ_lin * |u| - g * u := by
  intro u
  have h1 : g * u ≤ |g * u| := le_abs_self (g * u)
  have h2 : |g * u| = |g| * |u| := abs_mul g u
  have h3 : |g| * |u| ≤ τ_lin * |u| := mul_le_mul_of_nonneg_right hg (abs_nonneg u)
  linarith

/-- **Smooth quadratic tax zero threshold:**
    For `0 < c_eff` and `g ≠ 0`, the interior optimizer `u_star := g / (2 * c_eff)`
    is nonzero and achieves strictly negative objective value `c_eff * u_star ^ 2 - g * u_star < 0`. -/
theorem quad_tax_zero_threshold (c_eff g : ℝ) (hc : 0 < c_eff) (hg : g ≠ 0) :
    let u_star := g / (2 * c_eff)
    u_star ≠ 0 ∧ c_eff * u_star ^ 2 - g * u_star < 0 := by
  intro u_star
  have h2c : (2 * c_eff) ≠ 0 := by positivity
  have hu : u_star ≠ 0 := div_ne_zero hg h2c
  have hid : c_eff * u_star ^ 2 - g * u_star = -(g ^ 2 / (4 * c_eff)) := by
    dsimp [u_star]
    field_simp
    ring
  have hneg : c_eff * u_star ^ 2 - g * u_star < 0 := by
    rw [hid]
    exact neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero hg) (by positivity))
  exact ⟨hu, hneg⟩

/-- **Mixed holding-target boundary (`S_DC,crit < 1`):**
    For `0 < γ` and `0 < s_base`, `s_base / (1 + γ) < s_base`, and in particular
    `1 / (1 + γ) < 1`. -/
theorem mixed_holding_dc_crit (γ s_base : ℝ) (hγ : 0 < γ) (hs : 0 < s_base) :
    s_base / (1 + γ) < s_base ∧ 1 / (1 + γ) < 1 := by
  have h1γ : 1 < 1 + γ := by linarith
  have hpos : 0 < 1 + γ := by linarith
  exact ⟨div_lt_self hs h1γ, (div_lt_one hpos).mpr h1γ⟩

end Paper1Section6Closure
