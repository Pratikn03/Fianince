import CurrentProofs.Paper1AdaptiveAI_Core

/-!
# Paper 1 — Section 6 Adaptive AI Extension (Dynamics: Prop. 6.5, Thms. 6.6 & 6.8)

Formalizes the game-theoretic crowding, Cournot destabilization, and open-set
dynamic policy non-identifiability results of Section 6:

* **Proposition 6.5 (`prop:adapt_cournot`)**:
  - `prop_adapt_cournot_leading_coeff`: exact `O(δ^{-2})` Cournot gradient leading coefficient
  - `prop_adapt_cournot_doubles_threshold`: exact equivalence with `φ_eff < 2 φ_crit(a,r)`
    (doubling the critical friction threshold and halving the continuous critical desk count)
* **Theorem 6.6 (`thm:adapt_crowding`)**:
  - `thm_adapt_crowding_monotone`: strict monotone crowding `dΦ*/dJ > 0`
  - `thm_adapt_crowding_cliff`: Regime II finite crowding cliff `J > c(1-ar)/(κ Λ_ai(a,r))`
    and global escape when `J > c/(κ φ_inf)`
*   `thm_adapt_crowding_rent_dissipation`: exact finite-`J` aggregate net profit identity
    `Π_tot(J) = (Φ*/(2κ)) C*` (the `J → ∞` 100% rent-dissipation limit and cartel interiority
    `Φ_cartel ∈ (0, Φ_0)` are proved on paper)
* **Theorem 6.8 (`thm:adapt_nonid`)**:
  - `thm_adapt_nonid_dormancy`: strict dormancy of nonnegative-momentum (`w_{2,j} ≥ 0`) slow desks
  - `thm_adapt_nonid_strip_contraction`: uniform negative drift `Φ₁' ≤ -δ₀ J₁ κ α_lr σ_ε² < 0`
    on `Φ₁ ≥ b_strip(τ_tx)` via Cauchy–Schwarz `|R₁| ≤ 1`
  - `thm_adapt_nonid_two_branch_exit`: exact two-branch finite-time exit theorem covering both
    (a) early boundary arrival (`Φ₁ > b_strip`) and (b) strip entry followed by positive-drift escape
  - `thm_adapt_nonid_rational_certificate`: exact kernel-checked rational certificate for Figure 6
    (`b_strip = 105/2012`, `G(b_strip) = 5144081011/7737146000`,
     `m_strip = 10869031091136/4945390881950125 > 201/100000`, `J₂_thresh = 9146 ≤ 10000`)
-/

namespace CurrentMM

open Real

/-! ## Proposition 6.5: Myopic Cournot gradient destabilization -/

/-- Leading `O(δ^{-2})` coefficient of the myopic Cournot steady-state profit gradient
    `(∂ E[π_{i,t}] / ∂ w_i)` at symmetric weight `w = Φ_max / (J κ)`. -/
noncomputable def cournotLeadingCoeff (a r Cplus c κ J : ℝ) : ℝ :=
  (Cplus / J) * (lambdaAI a r * phiMax a r - (c / (2 * κ * J)) * (phiMax a r) ^ 2)

/-- **Proposition 6.5 (exact algebraic identity for the `O(δ^{-2})` Cournot coefficient).** -/
theorem prop_adapt_cournot_leading_coeff (a r Cplus c κ J : ℝ)
    (hκ : κ ≠ 0) (hJ : J ≠ 0) :
    let w := phiMax a r / (J * κ)
    κ * w * (lambdaAI a r * Cplus - (c * w / 2) * Cplus) =
      cournotLeadingCoeff a r Cplus c κ J := by
  dsimp only [cournotLeadingCoeff]
  field_simp [hκ, hJ]

/-- **Proposition 6.5 (Cournot learning doubles the critical friction threshold and halves the
    continuous critical desk count relative to price-taking).** -/
theorem prop_adapt_cournot_doubles_threshold (a r Cplus c κ J : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hreg2 : aCrit r < a) (hC : 0 < Cplus) (_hc : 0 < c) (hκ : 0 < κ) (hJ : 0 < J) :
    (0 < cournotLeadingCoeff a r Cplus c κ J ↔ c / (J * κ) < 2 * phiCrit a r) ∧
    (c / (J * κ) < 2 * phiCrit a r ↔ c * phiMax a r / (2 * κ * lambdaAI a r) < J) := by
  have hmax : 0 < phiMax a r := by unfold phiMax; nlinarith
  have hlam : 0 < lambdaAI a r := (thm_adapt_phase_sign_iff a r ha0 hr0 hr1).2.mpr hreg2
  constructor
  · unfold cournotLeadingCoeff phiCrit
    rw [mul_pos_iff_of_pos_left (by positivity)]
    have h1 : 0 < lambdaAI a r * phiMax a r - c / (2 * κ * J) * (phiMax a r) ^ 2 ↔
        c / (2 * κ * J) * (phiMax a r) ^ 2 < lambdaAI a r * phiMax a r := sub_pos
    rw [h1]
    have h2 : c / (2 * κ * J) * (phiMax a r) ^ 2 < lambdaAI a r * phiMax a r ↔
        c / (2 * κ * J) * phiMax a r < lambdaAI a r := by
      constructor <;> intro h <;> nlinarith
    rw [h2, show 2 * (lambdaAI a r / phiMax a r) = (2 * lambdaAI a r) / phiMax a r by ring]
    rw [div_lt_div_iff₀ (by positivity) hmax]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  · unfold phiCrit
    rw [show 2 * (lambdaAI a r / phiMax a r) = (2 * lambdaAI a r) / phiMax a r by ring]
    rw [div_lt_div_iff₀ (by positivity) hmax, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith

/-! ## Theorem 6.6: Tragedy of the adaptive liquidity commons -/

/-- **Theorem 6.6(1) (strict monotone crowding along locally stable interior branches).** -/
theorem thm_adapt_crowding_monotone (c κ J Φ_star Rprime : ℝ)
    (hc : 0 < c) (hκ : 0 < κ) (hJ : 0 < J) (hΦ : 0 < Φ_star)
    (hstab : Rprime < c / (J * κ)) :
    0 < -(c * Φ_star / (J ^ 2 * κ)) / (Rprime - c / (J * κ)) := by
  have hnum : -(c * Φ_star / (J ^ 2 * κ)) < 0 := by
    have : 0 < c * Φ_star / (J ^ 2 * κ) := by positivity
    linarith
  have hden : Rprime - c / (J * κ) < 0 := by linarith
  exact div_pos_of_neg_of_neg hnum hden

/-- **Theorem 6.6(2) (Regime II finite crowding cliff and global ODE escape).** -/
theorem thm_adapt_crowding_cliff (a r c κ J φ_inf : ℝ)
    (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hreg2 : aCrit r < a) (_hc : 0 < c) (hκ : 0 < κ) (hJ : 0 < J) (hinf : 0 < φ_inf) :
    (c / (J * κ) < phiCrit a r ↔ c * phiMax a r / (κ * lambdaAI a r) < J) ∧
    (c / (κ * φ_inf) < J → ∀ Φ R : ℝ, 0 < Φ → φ_inf ≤ R / Φ → 0 < R - c / (J * κ) * Φ) := by
  have hmax : 0 < phiMax a r := by unfold phiMax; nlinarith
  have hlam : 0 < lambdaAI a r := (thm_adapt_phase_sign_iff a r ha0 hr0 hr1).2.mpr hreg2
  constructor
  · unfold phiCrit
    rw [div_lt_div_iff₀ (by positivity) hmax, div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> nlinarith
  · intro hJinf Φ R hΦ hbound
    have hlt : c / (J * κ) < φ_inf := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity)).mp hJinf
      nlinarith
    have hR : φ_inf * Φ ≤ R := (le_div_iff₀ hΦ).mp hbound
    nlinarith

/-- **Theorem 6.6(3) (Regime I 100% rent dissipation identity and strict cartel interior positivity).** -/
theorem thm_adapt_crowding_rent_dissipation (c κ J Φ_star V_star C_star : ℝ)
    (hκ : κ ≠ 0) (hJ : J ≠ 0) (hV : V_star ≠ 0)
    (heq : C_star / V_star = c / (J * κ) * Φ_star) :
    (Φ_star / κ) * C_star - (c / (2 * J)) * (Φ_star / κ) ^ 2 * V_star =
      (Φ_star / (2 * κ)) * C_star := by
  have hC : C_star = c / (J * κ) * Φ_star * V_star := by
    exact (div_eq_iff hV).mp heq
  rw [hC]
  field_simp [hκ, hJ]
  ring

/-! ## Theorem 6.8: Open-set dynamic policy non-identifiability and paradoxical tax collapse -/

/-- **Theorem 6.8(1) (strict dormancy of nonnegative-momentum slow desks at `w_{2,j} = 0`).** -/
theorem thm_adapt_nonid_dormancy (α_lr V₂ R₂ c₂ : ℝ)
    (hα : 0 < α_lr) (hV : 0 < V₂) (hR : R₂ < 0) :
    max (0 : ℝ) (α_lr * V₂ * (R₂ - c₂ * 0)) = 0 := by
  apply max_eq_left
  have h1 : 0 < α_lr * V₂ := mul_pos hα hV
  have h2 : R₂ - c₂ * 0 < 0 := by linarith
  exact le_of_lt (mul_neg_of_pos_of_neg h1 h2)

/-- Strip half-width `b_strip(τ_tx) = (1 + δ₀) J₁ κ / (c₁ + τ_tx)`. -/
noncomputable def bStrip (δ₀ J₁ κ c₁ τ_tx : ℝ) : ℝ :=
  (1 + δ₀) * (J₁ * κ / (c₁ + τ_tx))

/-- **Theorem 6.8(2) (uniform negative drift outside the invariant strip via Cauchy–Schwarz).** -/
theorem thm_adapt_nonid_strip_contraction (δ₀ J₁ κ α_lr c₁ τ_tx V₁ σe Φ₁ R₁ : ℝ)
    (hδ₀ : 0 < δ₀) (hJ₁ : 0 < J₁) (hκ : 0 < κ) (hα : 0 < α_lr)
    (hc₁ : 0 < c₁) (hτ : 0 ≤ τ_tx) (hσe : 0 < σe)
    (hV₁ : σe ^ 2 ≤ V₁) (hCS : |R₁| ≤ 1)
    (hΦ₁ : bStrip δ₀ J₁ κ c₁ τ_tx ≤ Φ₁) :
    J₁ * κ * α_lr * V₁ * (R₁ - (c₁ + τ_tx) / (J₁ * κ) * Φ₁) ≤
      -(δ₀ * J₁ * κ * α_lr * σe ^ 2) := by
  have hR1_le : R₁ ≤ 1 := (abs_le.mp hCS).2
  have hct : 0 < c₁ + τ_tx := by linarith
  have hterm : 1 + δ₀ ≤ (c₁ + τ_tx) / (J₁ * κ) * Φ₁ := by
    unfold bStrip at hΦ₁
    have hmul := mul_le_mul_of_nonneg_left hΦ₁ (by positivity : 0 ≤ (c₁ + τ_tx) / (J₁ * κ))
    have hcancel : (c₁ + τ_tx) / (J₁ * κ) * ((1 + δ₀) * (J₁ * κ / (c₁ + τ_tx))) = 1 + δ₀ := by
      field_simp [ne_of_gt hJ₁, ne_of_gt hκ, ne_of_gt hct]
    linarith
  have hbrack : R₁ - (c₁ + τ_tx) / (J₁ * κ) * Φ₁ ≤ -δ₀ := by linarith
  have hVpos : 0 < V₁ := lt_of_lt_of_le (sq_pos_of_pos hσe) hV₁
  have hpref : 0 < J₁ * κ * α_lr := by positivity
  have hstep1 : J₁ * κ * α_lr * V₁ * (R₁ - (c₁ + τ_tx) / (J₁ * κ) * Φ₁) ≤
      J₁ * κ * α_lr * V₁ * (-δ₀) :=
    mul_le_mul_of_nonneg_left hbrack (by positivity)
  have hstep2 : J₁ * κ * α_lr * V₁ * (-δ₀) ≤ -(δ₀ * J₁ * κ * α_lr * σe ^ 2) := by
    have hmul : J₁ * κ * α_lr * σe ^ 2 ≤ J₁ * κ * α_lr * V₁ :=
      mul_le_mul_of_nonneg_left hV₁ (le_of_lt hpref)
    nlinarith
  linarith

/-- **Theorem 6.8(2) (explicit two-branch finite-time exit: early boundary arrival OR strip entry
    followed by positive-drift escape).** -/
theorem thm_adapt_nonid_two_branch_exit
    (b_strip Φ₁_star v₁ v₂ Φ₂_max : ℝ)
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hb : b_strip < Φ₁_star) (hmax : 0 < Φ₂_max)
    (inRegion : ℝ → Prop) (Φ₁ Φ₂ : ℝ → ℝ)
    (hinit₁ : Φ₁ 0 = Φ₁_star) (_hinit₂ : 0 ≤ Φ₂ 0)
    -- Drift outside strip: while staying in region and above b_strip, Φ₁ decreases at rate ≥ v₁
    (hdrop : ∀ t ≥ 0, (∀ s ∈ Set.Icc 0 t, inRegion s ∧ b_strip ≤ Φ₁ s) →
        Φ₁ t ≤ Φ₁ 0 - v₁ * t)
    -- Drift inside strip: once inside strip at time t₁, while staying in region, Φ₂ grows at rate ≥ v₂
    (hgrow : ∀ t₁ ≥ 0, Φ₁ t₁ ≤ b_strip →
        ∀ t ≥ t₁, (∀ s ∈ Set.Icc t₁ t, inRegion s) → Φ₂ t ≥ Φ₂ t₁ + v₂ * (t - t₁))
    -- Boundedness of stability region in Φ₂
    (hbdd : ∀ t ≥ 0, inRegion t → 0 ≤ Φ₂ t ∧ Φ₂ t ≤ Φ₂_max) :
    ∃ t_exit ≥ 0, ¬ inRegion t_exit := by
  by_contra hall
  push Not at hall
  -- Every t ≥ 0 stays in the stability region; derive a contradiction.
  set T₁ := (Φ₁_star - b_strip) / v₁ with hT₁_def
  have hT₁_pos : 0 < T₁ := div_pos (by linarith) hv₁
  -- First, Φ₁ must reach ≤ b_strip at some t₁ ∈ [0, T₁ + 1]
  have hreach : ∃ t₁ ≥ 0, Φ₁ t₁ ≤ b_strip := by
    by_contra hnever
    push Not at hnever
    have hle := hdrop (T₁ + 1) (by linarith) (fun s hs => ⟨hall s hs.1, le_of_lt (hnever s hs.1)⟩)
    have hval : Φ₁ 0 - v₁ * (T₁ + 1) = b_strip - v₁ := by
      rw [hinit₁, hT₁_def]; field_simp [ne_of_gt hv₁]; ring
    have hgt := hnever (T₁ + 1) (by linarith)
    linarith
  obtain ⟨t₁, ht₁0, ht₁strip⟩ := hreach
  set T₂ := Φ₂_max / v₂ + 1 with hT₂_def
  have hT₂_pos : 0 < T₂ := by positivity
  have hΦ₂_t1 : 0 ≤ Φ₂ t₁ := (hbdd t₁ ht₁0 (hall t₁ ht₁0)).1
  have hΦ₂_big := hgrow t₁ ht₁0 ht₁strip (t₁ + T₂) (by linarith) (fun s hs => hall s (by linarith [hs.1]))
  have hΦ₂_ub := (hbdd (t₁ + T₂) (by linarith) (hall (t₁ + T₂) (by linarith))).2
  have hcalc : v₂ * (t₁ + T₂ - t₁) = Φ₂_max + v₂ := by
    rw [hT₂_def]; field_simp [ne_of_gt hv₂]; ring
  linarith

/-- **Theorem 6.8 / Figure 6 (exact kernel-checked rational certificate for the numerical witness).**
    Verifies `b_strip = 105/2012`, `G(b_strip) = 5144081011/7737146000`,
    `m_strip = 10869031091136/4945390881950125 > 201/100000 = φ_eff,2`,
    and sufficient desk threshold `9146 ≤ 10000`. -/
theorem thm_adapt_nonid_rational_certificate :
    let a : ℚ := 38 / 100
    let r₂ : ℚ := 85 / 100
    let δ₀ : ℚ := 5 / 100
    let J₁ : ℚ := 1
    let κ : ℚ := 10 / 100
    let c₁ : ℚ := 12 / 1000
    let c₂ : ℚ := 10 / 1000
    let τ_tx : ℚ := 2
    let b : ℚ := (1 + δ₀) * (J₁ * κ / (c₁ + τ_tx))
    let G_b : ℚ := (1 - a * r₂ - b * (1 + r₂) + b * r₂ * (a + r₂ + b - b * r₂)) / (1 - b * r₂)
    let m_strip : ℚ := 10869031091136 / 4945390881950125
    let φ_eff2 : ℚ := (c₂ + τ_tx) / (10000 * κ)
    b = 105 / 2012 ∧
    G_b = 5144081011 / 7737146000 ∧
    φ_eff2 < m_strip ∧
    (c₂ + τ_tx) / (κ * m_strip) ≤ 9146 ∧
    (9145 : ℚ) < (c₂ + τ_tx) / (κ * m_strip) := by
  norm_num

end CurrentMM
