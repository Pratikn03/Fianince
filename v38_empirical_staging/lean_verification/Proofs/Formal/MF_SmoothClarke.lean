import Mathlib

/-!
# Section 2 of Paper 1: Theorems 2.5 and 2.6 (smooth-fee impossibility, Clarke characterization)

Paper: `Paper1_Elevated_Adaptive_AI_Main.tex`, Section 2 (`sec:mf_paradigm`).

* Theorem 2.5 `thm:mf_smooth_imposs`  -> `MFSmoothClarke.thm_2_5_smooth_imposs`
* Theorem 2.6 `thm:mf_clarke_char`    -> `MFSmoothClarke.thm_2_6_sufficiency`,
                                         `MFSmoothClarke.thm_2_6_necessity`,
                                         `MFSmoothClarke.thm_2_6_L1_kink`
* Key analytic lemma (proof of Thm 2.6) -> `MFSmoothClarke.tendsto_convex_fee_quotient`
* Key analytic lemma (proof of Thm 2.5) -> `MFSmoothClarke.tendsto_smooth_fee_quotient`

## Modelling conventions (read before trusting any statement)

* The probability space is `(Ω, P)` with `[IsProbabilityMeasure P]`; `P` plays the role of the
  post-intervention public law `ℙ_τ` (or `ℙ_0` when stated).  A signal is `s : Ω → ℝ`.
* The sleeve objective is `Π(w) = Πgross(w) - E_P[τ(w s)]` (`netObjective`), eq. (mf_sleeve_obj)
  with gross assessment `τ_eff = τ`.
* "`Πgross` is locally C¹ at 0 with derivative `g`" is replaced by the *weaker* hypothesis that
  `Πgross` has right derivative `g` at `0` (`HasRightDerivZero Πgross g`); `HasDerivAt` implies it
  (`HasRightDerivZero.of_hasDerivAt`).  Weaker hypothesis => stronger theorem.
* The right-hand directional derivative `D_+Π(0)` of the paper is formalized as the limit
  statement `HasRightDerivZero (netObjective ...) L`, i.e.
  `Tendsto (fun w => (Π w - Π 0)/w) (𝓝[>] 0) (𝓝 L)`.
* **Clarke subdifferential.**  We never use the Clarke subdifferential as a Mathlib object.
  For a convex finite `τ : ℝ → ℝ` the Clarke subdifferential at 0 equals the convex
  subdifferential `[τ'_-(0), τ'_+(0)]` (Clarke 1990, Prop. 2.2.7); this identity is *not*
  formalized here.  We work with the one-sided derivatives
  `τ'_+(0) = derivWithin τ (Ioi 0) 0` and `τ'_-(0) = derivWithin τ (Iio 0) 0`
  (both exist for convex `τ` by Mathlib's `ConvexOn.hasDerivWithinAt_rightDeriv_of_mem_interior`),
  and the inclusion `[-ḡ, ḡ] ⊆ ∂_C τ(0)` is stated as
  `Set.Icc (-ḡ) ḡ ⊆ Set.Icc τ'_-(0) τ'_+(0)`.
* **Assumption 2.4** (`ass:mf_profit_seeking`) is the structure `LocalProfitSeeking D w`:
  the sleeve's chosen exposure `w` is `> 0` whenever `D_+Π(0) = D > 0` and is `= 0` whenever
  `D ≤ 0`.  It is always an explicit hypothesis.
* **Public-price equivalence** (Def. 2.1) is formalized pathwise for an explicit causal
  tape recursion (`IsTape`): price `p_t = Φ_t(ω, Q_t, history)`, flow
  `Q_t = ξ_t(ω) + U_t(ω, history) + w₂ s₂,t(ω, history)`.  If `w₂ = 0` the two tapes coincide
  for every `ω` (`tape_eq_of_dormant`), hence have the same law (`tape_law_eq_of_dormant`).
  The paper's general class of populations (arbitrary measurable `Φ_imp`, finitely many sleeves,
  equilibrium determination of the public law under `τ`) is abstracted into this recursion:
  the other sleeves are lumped into `U`, and `ξ`, `F` into the `ω`-dependence of `Φ`, `ξ`.
-/

open MeasureTheory Filter Topology Set

namespace MFSmoothClarke

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## Basic objects -/

/-- Right derivative at `0`: `D_+f(0) = L`, i.e. `(f w - f 0)/w → L` as `w ↓ 0`. -/
def HasRightDerivZero (f : ℝ → ℝ) (L : ℝ) : Prop :=
  Tendsto (fun w => (f w - f 0) / w) (𝓝[>] 0) (𝓝 L)

/-- A two-sided derivative gives the right derivative. -/
lemma HasRightDerivZero.of_hasDerivAt {f : ℝ → ℝ} {L : ℝ} (h : HasDerivAt f L 0) :
    HasRightDerivZero f L := by
  have := h.tendsto_slope_zero_right
  refine this.congr' ?_
  filter_upwards with t
  simp [div_eq_inv_mul, smul_eq_mul]

/-- Net sleeve objective, eq. (mf_sleeve_obj), gross assessment: `Π(w) = Πgross(w) - E[τ(w s)]`. -/
noncomputable def netObjective (P : Measure Ω) (Pig : ℝ → ℝ) (τ : ℝ → ℝ) (s : Ω → ℝ) (w : ℝ) : ℝ :=
  Pig w - ∫ ω, τ (w * s ω) ∂P

/-- Assumption 2.4 (local profit-seeking awakening) for a sleeve whose right derivative of
the net objective at `0` is `D` and whose chosen exposure is `w ≥ 0`. -/
structure LocalProfitSeeking (D w : ℝ) : Prop where
  awaken : 0 < D → 0 < w
  stay : D ≤ 0 → w = 0

/-- The marginal fee of a convex fee on gross flow: `τ'_+(0) E[s⁺] - τ'_-(0) E[s⁻]`. -/
noncomputable def marginalFee (P : Measure Ω) (τ : ℝ → ℝ) (s : Ω → ℝ) : ℝ :=
  derivWithin τ (Ioi 0) 0 * ∫ ω, max (s ω) 0 ∂P
    - derivWithin τ (Iio 0) 0 * ∫ ω, max (-s ω) 0 ∂P

/-! ## Pointwise lemmas for convex fees -/

section Convex

variable {τ : ℝ → ℝ}

lemma slope_zero_eq (h0 : τ 0 = 0) (x : ℝ) : slope τ 0 x = τ x / x := by
  simp [slope_def_field, h0]

lemma convex_rightDeriv_hasDerivWithinAt (hτ : ConvexOn ℝ univ τ) :
    HasDerivWithinAt τ (derivWithin τ (Ioi 0) 0) (Ioi 0) 0 :=
  hτ.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

lemma convex_leftDeriv_hasDerivWithinAt (hτ : ConvexOn ℝ univ τ) :
    HasDerivWithinAt τ (derivWithin τ (Iio 0) 0) (Iio 0) 0 :=
  hτ.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)

/-- `τ(x)/x → τ'_+(0)` as `x ↓ 0`. -/
lemma tendsto_quot_right (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) :
    Tendsto (fun x => τ x / x) (𝓝[>] 0) (𝓝 (derivWithin τ (Ioi 0) 0)) := by
  have := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi)).mp
    (convex_rightDeriv_hasDerivWithinAt hτ)
  rwa [show slope τ 0 = fun x => τ x / x from funext (slope_zero_eq h0)] at this

/-- `τ(x)/x → τ'_-(0)` as `x ↑ 0`. -/
lemma tendsto_quot_left (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) :
    Tendsto (fun x => τ x / x) (𝓝[<] 0) (𝓝 (derivWithin τ (Iio 0) 0)) := by
  have := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Iio)).mp
    (convex_leftDeriv_hasDerivWithinAt hτ)
  rwa [show slope τ 0 = fun x => τ x / x from funext (slope_zero_eq h0)] at this

/-- For convex `τ` with `τ 0 = 0`: `τ'_+(0) ≤ τ(x)/x` for `x > 0`. -/
lemma rightDeriv_le_quot (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) {x : ℝ} (hx : 0 < x) :
    derivWithin τ (Ioi 0) 0 ≤ τ x / x := by
  have := hτ.rightDeriv_le_slope (mem_univ 0) (mem_univ x) hx
    (convex_rightDeriv_hasDerivWithinAt hτ).differentiableWithinAt
  simpa [slope_zero_eq h0] using this

/-- For convex `τ` with `τ 0 = 0`: `τ(x)/x ≤ τ'_-(0)` for `x < 0`. -/
lemma quot_le_leftDeriv (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) {x : ℝ} (hx : x < 0) :
    τ x / x ≤ derivWithin τ (Iio 0) 0 := by
  have := hτ.slope_le_leftDeriv (mem_univ x) (mem_univ 0) hx
    (convex_leftDeriv_hasDerivWithinAt hτ).differentiableWithinAt
  rw [slope_comm, slope_zero_eq h0] at this
  exact this

/-- Monotonicity of the chord slope from `0`. -/
lemma quot_mono (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≤ y) : τ x / x ≤ τ y / y := by
  have := hτ.slope_mono (mem_univ 0) (a := x) (b := y) ⟨mem_univ x, hx⟩ ⟨mem_univ y, hy⟩ hxy
  simpa [slope_zero_eq h0] using this

/-- The pointwise limit `ℓ(x) = τ'_+(0) x⁺ - τ'_-(0) x⁻`. -/
noncomputable def lim0 (τ : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin τ (Ioi 0) 0 * max x 0 - derivWithin τ (Iio 0) 0 * max (-x) 0

/-- Pointwise: `τ(w x)/w → τ'_+(0) x⁺ - τ'_-(0) x⁻` as `w ↓ 0`. -/
lemma tendsto_quot_pointwise (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) (x : ℝ) :
    Tendsto (fun w => τ (w * x) / w) (𝓝[>] 0) (𝓝 (lim0 τ x)) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · -- x < 0 : w*x ↑ 0
    have hmap : Tendsto (fun w : ℝ => w * x) (𝓝[>] 0) (𝓝[<] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun w : ℝ => w * x) (𝓝 0) (𝓝 (0 * x)) :=
          (continuous_id.mul continuous_const).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
        exact mul_neg_of_pos_of_neg hw hx
    have h1 := ((tendsto_quot_left hτ h0).comp hmap).const_mul x
    have hl : lim0 τ x = x * derivWithin τ (Iio 0) 0 := by
      simp [lim0, max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le)]; ring
    rw [hl]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    have hx0 : x ≠ 0 := by intro h; simp_all
    simp only [Function.comp]
    field_simp
  · simp [lim0, h0]
  · -- x > 0 : w*x ↓ 0
    have hmap : Tendsto (fun w : ℝ => w * x) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have : Tendsto (fun w : ℝ => w * x) (𝓝 0) (𝓝 (0 * x)) :=
          (continuous_id.mul continuous_const).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
        exact mul_pos hw hx
    have h1 := ((tendsto_quot_right hτ h0).comp hmap).const_mul x
    have hl : lim0 τ x = x * derivWithin τ (Ioi 0) 0 := by
      simp [lim0, max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le)]; ring
    rw [hl]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    have hx0 : x ≠ 0 := by intro h; simp_all
    simp only [Function.comp]
    field_simp

/-- Sandwich: for `0 < w ≤ δ`, `ℓ(x) ≤ τ(w x)/w ≤ τ(δ x)/δ`. -/
lemma quot_sandwich (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) (x : ℝ) {w δ : ℝ}
    (hw : 0 < w) (hwδ : w ≤ δ) :
    lim0 τ x ≤ τ (w * x) / w ∧ τ (w * x) / w ≤ τ (δ * x) / δ := by
  have hδ : 0 < δ := hw.trans_le hwδ
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hx0 : x ≠ 0 := hx.ne
    have hwx : w * x < 0 := mul_neg_of_pos_of_neg hw hx
    have hδx : δ * x < 0 := mul_neg_of_pos_of_neg hδ hx
    have e1 : τ (w * x) / w = x * (τ (w * x) / (w * x)) := by field_simp
    have e2 : τ (δ * x) / δ = x * (τ (δ * x) / (δ * x)) := by field_simp
    have hl : lim0 τ x = x * derivWithin τ (Iio 0) 0 := by
      simp [lim0, max_eq_right hx.le, max_eq_left (neg_nonneg.mpr hx.le)]; ring
    rw [e1, e2, hl]
    refine ⟨?_, ?_⟩
    · exact mul_le_mul_of_nonpos_left (quot_le_leftDeriv hτ h0 hwx) hx.le
    · refine mul_le_mul_of_nonpos_left ?_ hx.le
      exact quot_mono hτ h0 hδx.ne hwx.ne (mul_le_mul_of_nonpos_right hwδ hx.le)
  · simp [lim0, h0]
  · have hx0 : x ≠ 0 := hx.ne'
    have hwx : 0 < w * x := mul_pos hw hx
    have hδx : 0 < δ * x := mul_pos hδ hx
    have e1 : τ (w * x) / w = x * (τ (w * x) / (w * x)) := by field_simp
    have e2 : τ (δ * x) / δ = x * (τ (δ * x) / (δ * x)) := by field_simp
    have hl : lim0 τ x = x * derivWithin τ (Ioi 0) 0 := by
      simp [lim0, max_eq_left hx.le, max_eq_right (neg_nonpos.mpr hx.le)]; ring
    rw [e1, e2, hl]
    refine ⟨?_, ?_⟩
    · exact mul_le_mul_of_nonneg_left (rightDeriv_le_quot hτ h0 hwx) hx.le
    · refine mul_le_mul_of_nonneg_left ?_ hx.le
      exact quot_mono hτ h0 hwx.ne' hδx.ne' (mul_le_mul_of_nonneg_right hwδ hx.le)

end Convex

/-! ## Key analytic lemmas -/

section Analytic

variable {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- **Key analytic lemma (proof of Theorem 2.6).**  For a convex fee `τ : ℝ → ℝ` with
`τ 0 = 0`, an integrable signal `s`, and `E[τ(δ₀ s)] < ∞` for some `δ₀ > 0`:
`E[τ(w s)]/w → τ'_+(0) E[s⁺] - τ'_-(0) E[s⁻]` as `w ↓ 0`,
where `τ'_±(0)` are the one-sided derivatives (`derivWithin τ (Ioi 0) 0`, `derivWithin τ (Iio 0) 0`)
and `s⁺ = max s 0`, `s⁻ = max (-s) 0`.

Proof route: the paper uses monotone convergence of the nondecreasing quotients `τ(w s)/w`;
we use the same monotonicity to sandwich `ℓ(s) ≤ τ(w s)/w ≤ τ(δ₀ s)/δ₀` on `0 < w ≤ δ₀` and apply
dominated convergence (equivalent conclusion).  Only `E[τ(+δ₀ s)] < ∞` is needed; the paper's
`E[τ(-δ₀ s)] < ∞` is not used.  Integrability of `s` is Definition 2.1(iii) (`E|s| < ∞`).  Holds for any measure `P`
(probability not needed). -/
theorem tendsto_convex_fee_quotient {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0)
    {s : Ω → ℝ} (hs : Integrable s P) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hint : Integrable (fun ω => τ (δ0 * s ω)) P) :
    Tendsto (fun w => (∫ ω, τ (w * s ω) ∂P) / w) (𝓝[>] 0) (𝓝 (marginalFee P τ s)) := by
  have hcont : Continuous τ := continuousOn_univ.mp (hτ.continuousOn isOpen_univ)
  have hL : Integrable (fun ω => lim0 τ (s ω)) P :=
    (hs.pos_part.const_mul _).sub (hs.neg_part.const_mul _)
  have hfee : marginalFee P τ s = ∫ ω, lim0 τ (s ω) ∂P := by
    unfold marginalFee lim0
    rw [integral_sub (hs.pos_part.const_mul _) (hs.neg_part.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hfee]
  have hcongr : (fun w => (∫ ω, τ (w * s ω) ∂P) / w) = fun w => ∫ ω, τ (w * s ω) / w ∂P := by
    funext w; exact (integral_div w _).symm
  rw [hcongr]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => |lim0 τ (s ω)| + |τ (δ0 * s ω) / δ0|) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun w =>
      (show Continuous (fun x : ℝ => τ (w * x) / w) from
        (hcont.comp (continuous_const.mul continuous_id)).div_const w).comp_aestronglyMeasurable
        hs.aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT hδ0] with w hw
    refine Eventually.of_forall fun ω => ?_
    obtain ⟨h1, h2⟩ := quot_sandwich hτ h0 (s ω) hw.1 hw.2
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (lim0 τ (s ω)), abs_nonneg (τ (δ0 * s ω) / δ0)]
    · linarith [le_abs_self (τ (δ0 * s ω) / δ0), abs_nonneg (lim0 τ (s ω))]
  · exact hL.abs.add (hint.div_const δ0).abs
  · exact Eventually.of_forall fun ω => tendsto_quot_pointwise hτ h0 (s ω)

/-- Pointwise lemma for Theorem 2.5: if `τ` is differentiable at `0` with `τ'(0) = 0` and
`τ 0 = 0`, then `τ(w x)/w → 0` as `w ↓ 0`. -/
lemma tendsto_smooth_quot_pointwise {τ : ℝ → ℝ} (h0 : τ 0 = 0) (hd : HasDerivAt τ 0 0) (x : ℝ) :
    Tendsto (fun w => τ (w * x) / w) (𝓝[>] 0) (𝓝 0) := by
  have hd' : HasDerivAt τ 0 ((fun w : ℝ => w * x) 0) := by simpa using hd
  have hc := (hd'.comp (0 : ℝ) (hasDerivAt_mul_const x)).tendsto_slope_zero_right
  simp only [zero_mul] at hc
  refine hc.congr' ?_
  filter_upwards with t
  simp [Function.comp, h0, smul_eq_mul, div_eq_inv_mul]

omit [IsProbabilityMeasure P] in
/-- **Key analytic lemma (proof of Theorem 2.5).**  If `τ` is continuous, `τ 0 = 0`,
`τ'(0) = 0`, and `|τ(u)/u| ≤ C(1 + |u|^q)` for `u ≠ 0` with `C > 0`, `q ≥ 0`, and
`E|s| < ∞`, `E|s|^{q+1} < ∞`, then `E[τ(w s)]/w → 0` as `w ↓ 0` (dominated convergence with
dominating function `C(|s| + |s|^{q+1})` on `0 < w ≤ 1`, exactly as in the paper's proof).
Only differentiability of `τ` at `0` is used, not `C¹`. -/
theorem tendsto_smooth_fee_quotient {τ : ℝ → ℝ} (hcont : Continuous τ) (h0 : τ 0 = 0)
    (hd : HasDerivAt τ 0 0) {C q : ℝ} (hC : 0 < C) (hq : 0 ≤ q)
    (hdom : ∀ u : ℝ, u ≠ 0 → |τ u / u| ≤ C * (1 + |u| ^ q))
    {s : Ω → ℝ} (hs : Integrable s P) (hsq : Integrable (fun ω => |s ω| ^ (q + 1)) P) :
    Tendsto (fun w => (∫ ω, τ (w * s ω) ∂P) / w) (𝓝[>] 0) (𝓝 0) := by
  have hcongr : (fun w => (∫ ω, τ (w * s ω) ∂P) / w) = fun w => ∫ ω, τ (w * s ω) / w ∂P := by
    funext w; exact (integral_div w _).symm
  rw [hcongr]
  suffices h : Tendsto (fun w => ∫ ω, τ (w * s ω) / w ∂P) (𝓝[>] 0) (𝓝 (∫ _ω, (0 : ℝ) ∂P)) by
    simpa using h
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => C * (|s ω| + |s ω| ^ (q + 1))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun w =>
      (show Continuous (fun x : ℝ => τ (w * x) / w) from
        (hcont.comp (continuous_const.mul continuous_id)).div_const w).comp_aestronglyMeasurable
        hs.aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with w hw
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs]
    have hbnd : 0 ≤ C * (|s ω| + |s ω| ^ (q + 1)) := by positivity
    by_cases hs0 : s ω = 0
    · have hz : τ (w * s ω) / w = 0 := by simp [hs0, h0]
      rw [hz, abs_zero]; exact hbnd
    · have hw0 : w ≠ 0 := hw.1.ne'
      have hu : w * s ω ≠ 0 := mul_ne_zero hw0 hs0
      have e : τ (w * s ω) / w = (τ (w * s ω) / (w * s ω)) * s ω := by field_simp
      rw [e, abs_mul]
      have habs : |w * s ω| ≤ |s ω| := by
        rw [abs_mul, abs_of_pos hw.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hw.2
      have hpow : |w * s ω| ^ q ≤ |s ω| ^ q := Real.rpow_le_rpow (abs_nonneg _) habs hq
      have hsplit : |s ω| ^ (q + 1) = |s ω| ^ q * |s ω| :=
        Real.rpow_add_one (abs_ne_zero.mpr hs0) q
      calc |τ (w * s ω) / (w * s ω)| * |s ω|
          ≤ C * (1 + |w * s ω| ^ q) * |s ω| :=
            mul_le_mul_of_nonneg_right (hdom _ hu) (abs_nonneg _)
        _ ≤ C * (1 + |s ω| ^ q) * |s ω| := by gcongr
        _ = C * (|s ω| + |s ω| ^ (q + 1)) := by rw [hsplit]; ring
  · exact (hs.abs.add hsq).const_mul C
  · exact Eventually.of_forall fun ω => tendsto_smooth_quot_pointwise h0 hd (s ω)

omit [IsProbabilityMeasure P] in
/-- `D_+Π(0) = g - (marginal fee)` for the net objective `Π(w) = Πgross(w) - E[τ(w s)]`. -/
lemma netObjective_rightDeriv {τ : ℝ → ℝ} (h0 : τ 0 = 0) {s : Ω → ℝ} {Pig : ℝ → ℝ} {g F : ℝ}
    (hg : HasRightDerivZero Pig g)
    (hF : Tendsto (fun w => (∫ ω, τ (w * s ω) ∂P) / w) (𝓝[>] 0) (𝓝 F)) :
    HasRightDerivZero (netObjective P Pig τ s) (g - F) := by
  unfold HasRightDerivZero netObjective
  refine (hg.sub hF).congr' ?_
  filter_upwards with w
  simp [h0, sub_div]
  ring

end Analytic

/-! ## Public-tape model and pathwise equivalence (Definition 2.1) -/

section Tape

/-- `x` is the public tape `(p_t, Q_t)_t` of a population whose price map is `Φ`, exogenous flow
`ξ`, lumped incumbent-sleeve flow `U`, plus one appended sleeve with exposure `w` on the
public-history signal `sig`:
`Q_t = ξ_t + U_t(hist) + w · sig_t(hist)`, `p_t = Φ_t(Q_t, hist)`, `hist = (x_s)_{s<t}`. -/
def IsTape (Φ : (t : ℕ) → Ω → ℝ → (Fin t → ℝ × ℝ) → ℝ) (ξ : ℕ → Ω → ℝ)
    (U : (t : ℕ) → Ω → (Fin t → ℝ × ℝ) → ℝ) (w : ℝ)
    (sig : (t : ℕ) → Ω → (Fin t → ℝ × ℝ) → ℝ) (x : Ω → ℕ → ℝ × ℝ) : Prop :=
  ∀ ω t,
    x ω t = (Φ t ω (ξ t ω + U t ω (fun i => x ω i) + w * sig t ω (fun i => x ω i))
                (fun i => x ω i),
             ξ t ω + U t ω (fun i => x ω i) + w * sig t ω (fun i => x ω i))

omit [MeasurableSpace Ω] in
/-- Pathwise equivalence: appending a sleeve with exposure `w = 0` leaves the public tape
unchanged path by path (the paragraph after Definition 2.1). -/
theorem tape_eq_of_dormant {Φ : (t : ℕ) → Ω → ℝ → (Fin t → ℝ × ℝ) → ℝ} {ξ : ℕ → Ω → ℝ}
    {U : (t : ℕ) → Ω → (Fin t → ℝ × ℝ) → ℝ} {sig : (t : ℕ) → Ω → (Fin t → ℝ × ℝ) → ℝ}
    {w : ℝ} {xA xB : Ω → ℕ → ℝ × ℝ}
    (hA : IsTape Φ ξ U 0 (fun _ _ _ => 0) xA) (hB : IsTape Φ ξ U w sig xB) (hw : w = 0) :
    xA = xB := by
  subst hw
  funext ω t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hh : (fun i : Fin t => xA ω i) = fun i : Fin t => xB ω i := funext fun i => ih i i.2
    rw [hA ω t, hB ω t, hh]
    simp

/-- Definition 2.1 for the tape model: equal tapes induce equal laws on the public tape. -/
theorem tape_law_eq_of_dormant (P : Measure Ω)
    {Φ : (t : ℕ) → Ω → ℝ → (Fin t → ℝ × ℝ) → ℝ} {ξ : ℕ → Ω → ℝ}
    {U : (t : ℕ) → Ω → (Fin t → ℝ × ℝ) → ℝ} {sig : (t : ℕ) → Ω → (Fin t → ℝ × ℝ) → ℝ}
    {w : ℝ} {xA xB : Ω → ℕ → ℝ × ℝ}
    (hA : IsTape Φ ξ U 0 (fun _ _ _ => 0) xA) (hB : IsTape Φ ξ U w sig xB) (hw : w = 0) :
    P.map xA = P.map xB := by
  rw [tape_eq_of_dormant hA hB hw]

end Tape

/-- Assumption 2.4 applied to a net objective `Π`: whenever `D_+Π(0)` exists and equals `D`,
the exposure `w` obeys `LocalProfitSeeking D w`. -/
def ProfitSeeking (obj : ℝ → ℝ) (w : ℝ) : Prop :=
  ∀ D, HasRightDerivZero obj D → LocalProfitSeeking D w

/-! ## Theorem 2.5 -/

/-- **Theorem 2.5 (`thm:mf_smooth_imposs`, model-free impossibility of smooth flow fees).**

Hypotheses (all explicit): `τ` is `C¹`, nonnegative, `τ 0 = 0`, `τ'(0) = 0`, local dominance
`|τ(u)/u| ≤ C(1+|u|^q)` (`u ≠ 0`), `C > 0`, `q ≥ 0`; the signal `s` has `E_{ℙ_τ}|s| < ∞`
(Def. 2.1) and `E_{ℙ_τ}|s|^{q+1} < ∞`; gross profit under `ℙ_0` / `ℙ_τ` has right derivative
`g₀` / `g_τ` at 0 with `g₀ ≤ 0 < g_τ`; Assumption 2.4 governs the sleeve's exposure `w₀`
(baseline, fee `≡ 0`) and `w_τ` (under `τ`); the public tapes `xA` (population `𝒫_A`) and
`xB` (`𝒫_B = 𝒫_A ∪ {sleeve 2}` with exposure `w₀`) are generated by the baseline tape
recursion.

Conclusions: (i) `w₀ = 0` (dormant at baseline); (ii) `xA = xB` pathwise and
`Law(xA) = Law(xB)` (`𝒫_A ∼_pub 𝒫_B`); (iii) `D_+Π₂(0; ℙ_τ) = g_τ > 0`;
(iv) `w_τ > 0` (sleeve 2 awakens); (v) if activation moves `𝒲` then `𝒲_A ≠ 𝒲_B`, so `τ` is
not exactly price-certifiable on a class containing the pair.

Gaps vs. paper: the market population is abstracted to the tape recursion `IsTape` (one
lumped incumbent flow `U`); the link between the one-date signal `s : Ω → ℝ` used in the
objective and the history-signal `sig` in the tape is not formalized (they play separate roles
and the proof never needs it); the welfare functional is an abstract pair of reals `𝒲_A, 𝒲_B`
with "activation moves 𝒲" as a hypothesis.  `C¹` is only used through continuity and
`HasDerivAt τ 0 0`; nonnegativity of `τ` is not needed. -/
theorem thm_2_5_smooth_imposs
    {P0 Pτ : Measure Ω} [IsProbabilityMeasure P0] [IsProbabilityMeasure Pτ]
    (τ : ℝ → ℝ) (hC1 : ContDiff ℝ 1 τ) (_hnn : ∀ u, 0 ≤ τ u) (h0 : τ 0 = 0)
    (hτ'0 : deriv τ 0 = 0)
    {C q : ℝ} (hC : 0 < C) (hq : 0 ≤ q) (hdom : ∀ u : ℝ, u ≠ 0 → |τ u / u| ≤ C * (1 + |u| ^ q))
    (s : Ω → ℝ) (hs : Integrable s Pτ) (hsq : Integrable (fun ω => |s ω| ^ (q + 1)) Pτ)
    (Pig0 Pigτ : ℝ → ℝ) (g0 gτ : ℝ) (hg0 : HasRightDerivZero Pig0 g0)
    (hgτ : HasRightDerivZero Pigτ gτ) (hsign : g0 ≤ 0 ∧ 0 < gτ)
    (w0 wτ : ℝ) (hA0 : ProfitSeeking (netObjective P0 Pig0 (fun _ => 0) s) w0)
    (hAτ : ProfitSeeking (netObjective Pτ Pigτ τ s) wτ)
    (Φ : (t : ℕ) → Ω → ℝ → (Fin t → ℝ × ℝ) → ℝ) (ξ : ℕ → Ω → ℝ)
    (U : (t : ℕ) → Ω → (Fin t → ℝ × ℝ) → ℝ) (sig : (t : ℕ) → Ω → (Fin t → ℝ × ℝ) → ℝ)
    (xA xB : Ω → ℕ → ℝ × ℝ)
    (hxA : IsTape Φ ξ U 0 (fun _ _ _ => 0) xA) (hxB : IsTape Φ ξ U w0 sig xB)
    (WA WB : ℝ) (hWmove : 0 < wτ → WA ≠ WB) :
    w0 = 0 ∧ xA = xB ∧ P0.map xA = P0.map xB ∧
      HasRightDerivZero (netObjective Pτ Pigτ τ s) gτ ∧ 0 < gτ ∧ 0 < wτ ∧ WA ≠ WB := by
  -- baseline: fee ≡ 0 so the marginal fee is 0
  have hD0 : HasRightDerivZero (netObjective P0 Pig0 (fun _ => 0) s) g0 := by
    have := netObjective_rightDeriv (P := P0) (τ := fun _ => (0 : ℝ)) (s := s) rfl hg0
      (F := 0) (by simp)
    simpa using this
  have hw0 : w0 = 0 := (hA0 g0 hD0).stay hsign.1
  -- post-intervention: marginal fee is 0 by dominated convergence
  have hdiff : Differentiable ℝ τ := hC1.differentiable (by norm_num)
  have hd : HasDerivAt τ 0 0 := by
    have := (hdiff 0).hasDerivAt; rwa [hτ'0] at this
  have hfee := tendsto_smooth_fee_quotient hdiff.continuous h0 hd hC hq hdom hs hsq
  have hDτ : HasRightDerivZero (netObjective Pτ Pigτ τ s) gτ := by
    simpa using netObjective_rightDeriv h0 hgτ hfee
  have hwτ : 0 < wτ := (hAτ gτ hDτ).awaken hsign.2
  exact ⟨hw0, tape_eq_of_dormant hxA hxB hw0, tape_law_eq_of_dormant P0 hxA hxB hw0, hDτ,
    hsign.2, hwτ, hWmove hwτ⟩

/-! ## Theorem 2.6 -/

/-- An appended sleeve in the class `𝔓_dorm` of Theorem 2.6, evaluated at the post-intervention
law `P` and gross-assessed convex fee `τ`: signal, gross profit, its marginal profitability `g`,
the integrability radius `δ₀`, and the exposure `w` chosen under Assumption 2.4. -/
structure DormSleeve (P : Measure Ω) (τ : ℝ → ℝ) where
  s : Ω → ℝ
  Pig : ℝ → ℝ
  g : ℝ
  δ0 : ℝ
  w : ℝ
  integrable_s : Integrable s P
  mu_pos : 0 < ∫ ω, |s ω| ∂P
  δ0_pos : 0 < δ0
  integrable_plus : Integrable (fun ω => τ (δ0 * s ω)) P
  integrable_minus : Integrable (fun ω => τ (-δ0 * s ω)) P
  hasDeriv : HasRightDerivZero Pig g
  profitSeeking : ProfitSeeking (netObjective P Pig τ s) w

/-- `μ_k = E|s|`. -/
noncomputable def DormSleeve.mu {P : Measure Ω} {τ : ℝ → ℝ} (k : DormSleeve P τ) : ℝ :=
  ∫ ω, |k.s ω| ∂P

lemma integral_pos_add_neg {P : Measure Ω} {s : Ω → ℝ} (hs : Integrable s P) :
    ∫ ω, max (s ω) 0 ∂P + ∫ ω, max (-s ω) 0 ∂P = ∫ ω, |s ω| ∂P := by
  rw [← integral_add hs.pos_part hs.neg_part]
  congr 1; funext ω
  rcases le_total 0 (s ω) with h | h
  · simp [max_eq_left h, abs_of_nonneg h, max_eq_right (neg_nonpos.mpr h)]
  · simp [max_eq_right h, abs_of_nonpos h, max_eq_left (neg_nonneg.mpr h)]

/-- The right derivative of the net objective of a class sleeve: `D_+Π(0) = g - marginalFee`. -/
lemma DormSleeve.rightDeriv {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ → ℝ}
    (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) (k : DormSleeve P τ) :
    HasRightDerivZero (netObjective P k.Pig τ k.s) (k.g - marginalFee P τ k.s) :=
  netObjective_rightDeriv h0 k.hasDeriv
    (tendsto_convex_fee_quotient hτ h0 k.integrable_s k.δ0_pos k.integrable_plus)

/-- **Theorem 2.6, sufficiency (`thm:mf_clarke_char`).**  Convex `τ ≥ 0` with `τ 0 = 0`,
`ḡ > 0`, and `[-ḡ, ḡ] ⊆ [τ'_-(0), τ'_+(0)]` (the paper's `[-ḡ,ḡ] ⊆ ∂_C τ(0)`, using
`∂_C τ(0) = [τ'_-(0), τ'_+(0)]` for convex `τ`, which is *not* formalized).  Then every class
sleeve with `|g|/μ ≤ ḡ` has `D_+Π(0) = g - (τ'_+(0)E[s⁺] - τ'_-(0)E[s⁻]) ≤ 0` and hence, by
Assumption 2.4, exposure `w = 0`.  ("Locally Lipschitz" is automatic for convex `τ : ℝ → ℝ` and
is not assumed; the class's "dormant at `τ ≡ 0`" clause is not needed for this direction.) -/
theorem thm_2_6_sufficiency {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ → ℝ}
    (hτ : ConvexOn ℝ univ τ) (_hnn : ∀ u, 0 ≤ τ u) (h0 : τ 0 = 0) {gbar : ℝ} (hgbar : 0 < gbar)
    (hkink : Icc (-gbar) gbar ⊆ Icc (derivWithin τ (Iio 0) 0) (derivWithin τ (Ioi 0) 0))
    (k : DormSleeve P τ) (hclass : |k.g| / k.mu ≤ gbar) :
    HasRightDerivZero (netObjective P k.Pig τ k.s) (k.g - marginalFee P τ k.s) ∧
      k.g - marginalFee P τ k.s ≤ 0 ∧ k.w = 0 := by
  have hD := k.rightDeriv hτ h0
  have ha : gbar ≤ derivWithin τ (Ioi 0) 0 := (hkink ⟨by linarith, le_rfl⟩).2
  have hb : derivWithin τ (Iio 0) 0 ≤ -gbar := (hkink ⟨le_rfl, by linarith⟩).1
  have hEp : 0 ≤ ∫ ω, max (k.s ω) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
  have hEm : 0 ≤ ∫ ω, max (-k.s ω) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
  have hsum := integral_pos_add_neg k.integrable_s
  have hmu : 0 < k.mu := k.mu_pos
  have hg : k.g ≤ gbar * k.mu := by
    have := (div_le_iff₀ hmu).mp hclass
    linarith [le_abs_self k.g]
  have hfee : gbar * k.mu ≤ marginalFee P τ k.s := by
    unfold marginalFee DormSleeve.mu
    rw [← hsum]
    nlinarith [mul_le_mul_of_nonneg_right ha hEp, mul_le_mul_of_nonneg_right hb hEm]
  have hle : k.g - marginalFee P τ k.s ≤ 0 := by linarith
  exact ⟨hD, hle, (k.profitSeeking _ hD).stay hle⟩

/-- Theorem 2.6 sufficiency, tape/welfare form: with the dormant class sleeve locked at `w = 0`,
the post-intervention tapes of `𝒫_A` and `𝒫_B` coincide pathwise, so any welfare functional
`𝒲` that is a function of the post-intervention tape takes the same value
(`𝒲(𝒫_B; τ) = 𝒲(𝒫_A; τ)`).  Gap: the paper's `𝒲` is a functional of the population; here it is
assumed to factor through the public tape. -/
theorem thm_2_6_sufficiency_tape {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ → ℝ}
    (hτ : ConvexOn ℝ univ τ) (hnn : ∀ u, 0 ≤ τ u) (h0 : τ 0 = 0) {gbar : ℝ} (hgbar : 0 < gbar)
    (hkink : Icc (-gbar) gbar ⊆ Icc (derivWithin τ (Iio 0) 0) (derivWithin τ (Ioi 0) 0))
    (k : DormSleeve P τ) (hclass : |k.g| / k.mu ≤ gbar)
    (Φ : (t : ℕ) → Ω → ℝ → (Fin t → ℝ × ℝ) → ℝ) (ξ : ℕ → Ω → ℝ)
    (U : (t : ℕ) → Ω → (Fin t → ℝ × ℝ) → ℝ) (sig : (t : ℕ) → Ω → (Fin t → ℝ × ℝ) → ℝ)
    (xA xB : Ω → ℕ → ℝ × ℝ)
    (hxA : IsTape Φ ξ U 0 (fun _ _ _ => 0) xA) (hxB : IsTape Φ ξ U k.w sig xB)
    (W : (Ω → ℕ → ℝ × ℝ) → ℝ) :
    xA = xB ∧ W xB = W xA := by
  have hw := (thm_2_6_sufficiency hτ hnn h0 hgbar hkink k hclass).2.2
  have := tape_eq_of_dormant hxA hxB hw
  exact ⟨this, by rw [this]⟩

/-- **Theorem 2.6, necessity (`thm:mf_clarke_char`) under richness (R).**  If, for each sign
`σ ∈ {+1, -1}`, the class contains a sleeve with `σ s ≥ 0` a.s. and `g = ḡ μ` (condition (R)),
and `τ` keeps **these two (R)-witness sleeves** locked at `w = 0`, then
`[-ḡ, ḡ] ⊆ [τ'_-(0), τ'_+(0)]` (= `∂_C τ(0)` for convex `τ`, identity not formalized).

The locking hypothesis is quantified only over the two witnesses supplied by (R) (it is the
third conjunct of `hR`).  The paper's hypotheses ((R) for its class `𝔓_dorm(𝒫_A; ḡ)`, plus "τ
keeps every appended sleeve in the class locked") imply it: the paper's (R)-witnesses are
class members, every class member is a `DormSleeve` (its fields are the paper's class
conditions, `E|s| < ∞` from Definition 2.2, and Assumption 2.4), and so they are locked.  Hence
this hypothesis is no stronger than the paper's.  The old form, which locks every `DormSleeve`
with `|g|/μ ≤ ḡ`, is kept as the corollary `thm_2_6_necessity_of_lock_all`. -/
theorem thm_2_6_necessity {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ → ℝ}
    (hτ : ConvexOn ℝ univ τ) (_hnn : ∀ u, 0 ≤ τ u) (h0 : τ 0 = 0) {gbar : ℝ} (_hgbar : 0 < gbar)
    (hR : ∀ σ ∈ ({1, -1} : Set ℝ), ∃ k : DormSleeve P τ,
      (∀ᵐ ω ∂P, 0 ≤ σ * k.s ω) ∧ k.g = gbar * k.mu ∧ k.w = 0) :
    Icc (-gbar) gbar ⊆ Icc (derivWithin τ (Iio 0) 0) (derivWithin τ (Ioi 0) 0) := by
  -- a locked sleeve has `D_+Π(0) ≤ 0`
  have key : ∀ k : DormSleeve P τ, k.w = 0 → k.g - marginalFee P τ k.s ≤ 0 := by
    intro k hw
    by_contra hpos
    have := (k.profitSeeking _ (k.rightDeriv hτ h0)).awaken (by linarith)
    linarith
  obtain ⟨kp, hkp, hgp, hwp⟩ := hR 1 (by simp)
  obtain ⟨km, hkm, hgm, hwm⟩ := hR (-1) (by simp)
  have hp := key kp hwp
  have hm := key km hwm
  -- σ = +1: s ≥ 0, so E[s⁺] = μ, E[s⁻] = 0
  have hpp : ∫ ω, max (kp.s ω) 0 ∂P = kp.mu := by
    unfold DormSleeve.mu
    refine integral_congr_ae ?_
    filter_upwards [hkp] with ω h
    simp only [one_mul] at h
    simp [max_eq_left h, abs_of_nonneg h]
  have hpm : ∫ ω, max (-kp.s ω) 0 ∂P = 0 := by
    rw [integral_eq_zero_of_ae]
    filter_upwards [hkp] with ω h
    simp only [one_mul] at h
    simp [max_eq_right (neg_nonpos.mpr h)]
  have hmp : ∫ ω, max (km.s ω) 0 ∂P = 0 := by
    rw [integral_eq_zero_of_ae]
    filter_upwards [hkm] with ω h
    have h' : km.s ω ≤ 0 := by linarith
    simp [max_eq_right h']
  have hmm : ∫ ω, max (-km.s ω) 0 ∂P = km.mu := by
    unfold DormSleeve.mu
    refine integral_congr_ae ?_
    filter_upwards [hkm] with ω h
    have h' : km.s ω ≤ 0 := by linarith
    simp [max_eq_left (neg_nonneg.mpr h'), abs_of_nonpos h']
  unfold marginalFee at hp hm
  rw [hpp, hpm, hgp] at hp
  rw [hmp, hmm, hgm] at hm
  have hmup : 0 < kp.mu := kp.mu_pos
  have hmum : 0 < km.mu := km.mu_pos
  have ha : gbar ≤ derivWithin τ (Ioi 0) 0 := by
    by_contra h; push Not at h; nlinarith
  have hb : derivWithin τ (Iio 0) 0 ≤ -gbar := by
    by_contra h; push Not at h; nlinarith
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Theorem 2.6 necessity in the earlier (stronger-hypothesis) form: (R) plus "τ locks every
`DormSleeve` with `|g|/μ ≤ ḡ`".  A corollary of `thm_2_6_necessity`. -/
theorem thm_2_6_necessity_of_lock_all {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℝ → ℝ}
    (hτ : ConvexOn ℝ univ τ) (hnn : ∀ u, 0 ≤ τ u) (h0 : τ 0 = 0) {gbar : ℝ} (hgbar : 0 < gbar)
    (hR : ∀ σ ∈ ({1, -1} : Set ℝ), ∃ k : DormSleeve P τ,
      (∀ᵐ ω ∂P, 0 ≤ σ * k.s ω) ∧ k.g = gbar * k.mu)
    (hlock : ∀ k : DormSleeve P τ, |k.g| / k.mu ≤ gbar → k.w = 0) :
    Icc (-gbar) gbar ⊆ Icc (derivWithin τ (Iio 0) 0) (derivWithin τ (Ioi 0) 0) := by
  refine thm_2_6_necessity (P := P) hτ hnn h0 hgbar fun σ hσ => ?_
  obtain ⟨k, hs, hk⟩ := hR σ hσ
  have hmu : 0 < k.mu := k.mu_pos
  refine ⟨k, hs, hk, hlock k ?_⟩
  rw [hk, abs_of_nonneg (by positivity), mul_div_assoc, div_self hmu.ne', mul_one]

/-- **Theorem 2.6, "in particular" clause.**  The symmetric `L₁` kink
`τ(u) = ḡ|u| + τ_smooth(u)` with `τ_smooth'(0) = 0` has `τ'_+(0) = ḡ` and `τ'_-(0) = -ḡ`, so it
attains `[-ḡ, ḡ] = [τ'_-(0), τ'_+(0)]` with equality; by `thm_2_6_necessity` any fee satisfying
(mf_clarke_nec_suff) has `τ'_+(0) ≥ ḡ` and `-τ'_-(0) ≥ ḡ`, which is the sense of "minimal".
The paper's word "minimal-distortion" is not otherwise formalized. -/
theorem thm_2_6_L1_kink (gbar : ℝ) {σ : ℝ → ℝ} (hσ : HasDerivAt σ 0 0) :
    derivWithin (fun u => gbar * |u| + σ u) (Ioi 0) 0 = gbar ∧
      derivWithin (fun u => gbar * |u| + σ u) (Iio 0) 0 = -gbar := by
  constructor
  · have h1 : HasDerivWithinAt (fun u : ℝ => |u|) 1 (Ioi 0) 0 :=
      (hasDerivWithinAt_id 0 (Ioi 0)).congr (fun u hu => abs_of_pos hu) (by simp)
    have h2 : HasDerivWithinAt (fun u => gbar * |u| + σ u) (gbar * 1 + 0) (Ioi 0) 0 :=
      (h1.const_mul gbar).add hσ.hasDerivWithinAt
    rw [h2.derivWithin (uniqueDiffWithinAt_Ioi 0)]; ring
  · have h1 : HasDerivWithinAt (fun u : ℝ => |u|) (-1) (Iio 0) 0 :=
      ((hasDerivWithinAt_id 0 (Iio 0)).neg).congr (fun u hu => abs_of_neg hu) (by simp)
    have h2 : HasDerivWithinAt (fun u => gbar * |u| + σ u) (gbar * (-1) + 0) (Iio 0) 0 :=
      (h1.const_mul gbar).add hσ.hasDerivWithinAt
    rw [h2.derivWithin (uniqueDiffWithinAt_Iio 0)]; ring

end MFSmoothClarke

#print axioms MFSmoothClarke.tendsto_convex_fee_quotient
#print axioms MFSmoothClarke.tendsto_smooth_fee_quotient
#print axioms MFSmoothClarke.tape_eq_of_dormant
#print axioms MFSmoothClarke.thm_2_5_smooth_imposs
#print axioms MFSmoothClarke.thm_2_6_sufficiency
#print axioms MFSmoothClarke.thm_2_6_sufficiency_tape
#print axioms MFSmoothClarke.thm_2_6_necessity
#print axioms MFSmoothClarke.thm_2_6_necessity_of_lock_all
#print axioms MFSmoothClarke.thm_2_6_L1_kink
