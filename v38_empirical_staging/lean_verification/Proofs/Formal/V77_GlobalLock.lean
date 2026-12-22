import Proofs.Formal.V77_JumpFormula

/-!
# thm:gab_global and thm:gab_nonconvex: trades of every size, and fees that are not convex

A strategy trades `w s`, `w ≥ 0`, and earns `Π w`, with `Π 0 = 0` and right derivative `g` at `0`.
Billed alone it pays `cost μ τ s w = E τ(w s) ∈ [0,∞]` (an upper integral of a nonnegative fee, so
`+∞` is allowed as in print).

* `GLock`: `Π w ≤ E τ(w s)` for all `w ≥ 0`.
* `MLock`: `limsup_{w ↓ 0} (Π w - E τ(w s)) / w ≤ 0` in `[-∞,∞]`, the printed upper derivative.

thm:gab_global: (i) `global_iff`, `concave_line`; (ii) `global_iff_marginal`;
(iii) `cubic_marginal`, `cubic_not_global`, `cubic_not_line`.
thm:gab_nonconvex: (i) `marginal_suff`; (ii) `marginal_nec_const`, `marginal_nec_const_neg`,
`marginal_nec_limit`, `marginal_nec_limit_neg`; (iii) `global_suff`, `global_nec`, `least_global`;
(iv) `capped_marginal`, `capped_global_iff`, `capped_marginal_all`, `capped_below`.

Differences from print.
* (i) of gab_global: `[-ḡ,ḡ] ⊆ ∂τ(0)` is written `∀ c ∈ [-ḡ,ḡ], ∀ x, c x ≤ τ x` (with `τ 0 = 0`).
* (ii) of gab_global: if `C` is finite only for `w ≥ 0`, `C'₊(0)` can be `-∞`; "locked at the margin"
  is therefore "`C'₊(0)` exists as a number and is at least `g`".  The equivalence then needs no
  further hypothesis.
* (ii) of gab_nonconvex, second sentence: the bound is an integrable `G` with `τ(w s)/w ≤ G` for
  `0 < w ≤ δ`, which is what finiteness of the expected supremum provides.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set MFNettingAtom V77Jump
open scoped ENNReal

namespace V77Global

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Ω → ℝ} {τ Pig : ℝ → ℝ}
  {g gbar : ℝ}

/-- `E τ(w s)` for a nonnegative fee. -/
noncomputable def cost (μ : Measure Ω) (τ : ℝ → ℝ) (s : Ω → ℝ) (w : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (τ (w * s ω)) ∂μ

/-- Global lock, billed alone. -/
def GLock (μ : Measure Ω) (τ : ℝ → ℝ) (s : Ω → ℝ) (Pig : ℝ → ℝ) : Prop :=
  ∀ w, 0 ≤ w → ENNReal.ofReal (Pig w) ≤ cost μ τ s w

/-- Upper derivative of net profit at zero. -/
noncomputable def Dbar (μ : Measure Ω) (τ : ℝ → ℝ) (s : Ω → ℝ) (Pig : ℝ → ℝ) : EReal :=
  limsup (fun w : ℝ => ((Pig w : EReal) - (cost μ τ s w : EReal)) * ((w⁻¹ : ℝ) : EReal)) (𝓝[>] 0)

/-- Marginal lock, billed alone. -/
def MLock (μ : Measure Ω) (τ : ℝ → ℝ) (s : Ω → ℝ) (Pig : ℝ → ℝ) : Prop := Dbar μ τ s Pig ≤ 0

/-- When the charge is finite, `GLock` is `Π w ≤ E τ(w s)` with an ordinary integral. -/
theorem glock_iff_integral (h0 : ∀ x, 0 ≤ τ x)
    (hi : ∀ w, 0 ≤ w → Integrable (fun ω => τ (w * s ω)) μ) :
    GLock μ τ s Pig ↔ ∀ w, 0 ≤ w → Pig w ≤ ∫ ω, τ (w * s ω) ∂μ := by
  refine forall₂_congr fun w hw => ?_
  unfold cost
  rw [← ofReal_integral_eq_lintegral_ofReal (hi w hw) (Eventually.of_forall fun _ => h0 _),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => h0 _)]

theorem mlock_iff : MLock μ τ s Pig ↔
    ∀ ε > 0, ∀ᶠ w in 𝓝[>] (0 : ℝ), ENNReal.ofReal (Pig w - ε * w) ≤ cost μ τ s w := by
  unfold MLock Dbar
  rw [limsup_le_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε (by exact_mod_cast hε), self_mem_nhdsWithin] with w hw (hw0 : 0 < w)
    rcases eq_or_ne (cost μ τ s w) ⊤ with ht | ht
    · rw [ht]; exact le_top
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (cost μ τ s w).toReal := ⟨_, rfl⟩
      have e : (cost μ τ s w : EReal) = (c : EReal) := by rw [hc, EReal.coe_ennreal_toReal ht]
      rw [e, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_lt_coe_iff, ← div_eq_mul_inv,
        div_lt_iff₀ hw0] at hw
      rw [← ENNReal.ofReal_toReal ht, ← hc]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro h y hy
    obtain ⟨ε, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    have hε : 0 < ε := by exact_mod_cast h1
    filter_upwards [h ε hε, self_mem_nhdsWithin] with w hw (hw0 : 0 < w)
    refine lt_of_le_of_lt ?_ h2
    rcases eq_or_ne (cost μ τ s w) ⊤ with ht | ht
    · rw [ht, EReal.coe_ennreal_top, EReal.sub_top,
        EReal.bot_mul_coe_of_pos (inv_pos.2 hw0)]
      exact bot_le
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (cost μ τ s w).toReal := ⟨_, rfl⟩
      have hc0 : 0 ≤ c := hc ▸ ENNReal.toReal_nonneg
      have e : (cost μ τ s w : EReal) = (c : EReal) := by rw [hc, EReal.coe_ennreal_toReal ht]
      rw [← ENNReal.ofReal_toReal ht, ← hc, ENNReal.ofReal_le_ofReal_iff hc0] at hw
      rw [e, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff, ← div_eq_mul_inv,
        div_le_iff₀ hw0]
      linarith

/-! ## thm:gab_global -/

lemma cost_abs (hs : Integrable s μ) (hg : 0 ≤ gbar) {w : ℝ} (hw : 0 ≤ w) :
    cost μ (fun x => gbar * |x|) s w = ENNReal.ofReal (gbar * (∫ ω, |s ω| ∂μ) * w) := by
  unfold cost
  have e : ∀ ω, gbar * |w * s ω| = (gbar * w) * |s ω| := fun ω => by
    rw [abs_mul, abs_of_nonneg hw]; ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (hs.abs.const_mul _)
    (Eventually.of_forall fun _ => by positivity), integral_const_mul]
  congr 1; ring

/-- A fee above `ḡ|x|` costs at least `ḡ E|s| w`. -/
lemma cost_ge (hs : Integrable s μ) (hg : 0 ≤ gbar) (hτ : ∀ x, gbar * |x| ≤ τ x) {w : ℝ}
    (hw : 0 ≤ w) : ENNReal.ofReal (gbar * (∫ ω, |s ω| ∂μ) * w) ≤ cost μ τ s w := by
  rw [← cost_abs hs hg hw]
  exact lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hτ _)

/-- **(i) Billed alone.** The strategy is locked globally under every convex fee whose
subdifferential at `0` contains `[-ḡ,ḡ]` iff `Π w ≤ ḡ E|s| w` for all `w ≥ 0`. -/
theorem global_iff (hs : Integrable s μ) (hg : 0 ≤ gbar) :
    (∀ τ : ℝ → ℝ, ConvexOn ℝ univ τ → (∀ x, 0 ≤ τ x) → τ 0 = 0 →
        (∀ c ∈ Icc (-gbar) gbar, ∀ x, c * x ≤ τ x) → GLock μ τ s Pig) ↔
      ∀ w, 0 ≤ w → Pig w ≤ gbar * (∫ ω, |s ω| ∂μ) * w := by
  have hA : 0 ≤ ∫ ω, |s ω| ∂μ := integral_nonneg fun _ => abs_nonneg _
  constructor
  · intro h w hw
    have := h (fun x => gbar * |x|) (abs_convex hg) (fun x => by positivity) (by simp)
      (fun c hc x => ?_) w hw
    · rwa [cost_abs hs hg hw, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    · calc c * x ≤ |c * x| := le_abs_self _
        _ = |c| * |x| := abs_mul _ _
        _ ≤ gbar * |x| := mul_le_mul_of_nonneg_right (abs_le.2 hc) (abs_nonneg _)
  · intro h τ _ _ _ hk w hw
    refine (ENNReal.ofReal_le_ofReal (h w hw)).trans (cost_ge hs hg (fun x => ?_) hw)
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact hk gbar ⟨by linarith, le_rfl⟩ x
    · rw [abs_of_nonpos hx]; have := hk (-gbar) ⟨le_rfl, by linarith⟩ x; linarith

/-- A concave profit lies below its tangent at zero. -/
lemma concave_tangent (hc : ConcaveOn ℝ (Ici 0) Pig) (h0 : Pig 0 = 0)
    (hd : HasDerivWithinAt Pig g (Ioi 0) 0) {w : ℝ} (hw : 0 ≤ w) : Pig w ≤ g * w := by
  rcases hw.eq_or_lt with rfl | hw
  · rw [h0, mul_zero]
  rw [← div_le_iff₀ hw]
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hd) ?_
  filter_upwards [Ioo_mem_nhdsGT hw] with y hy
  rw [slope_def_field, h0, sub_zero, sub_zero, div_le_div_iff₀ hw hy.1]
  have ha : y / w ≤ 1 := (div_le_one hw).2 hy.2.le
  have := hc.2 (mem_Ici.2 hw.le) (mem_Ici.2 le_rfl) (div_pos hy.1 hw).le (sub_nonneg.2 ha) (by ring)
  simp only [smul_eq_mul, h0, mul_zero, add_zero] at this
  rw [div_mul_cancel₀ _ hw.ne', div_mul_eq_mul_div, div_le_iff₀ hw] at this
  linarith

/-- The line condition holds if `Π` is concave with `Π'₊(0) ≤ ḡ E|s|`. -/
theorem concave_line (hc : ConcaveOn ℝ (Ici 0) Pig) (h0 : Pig 0 = 0)
    (hd : HasDerivWithinAt Pig g (Ioi 0) 0) (hg : g ≤ gbar * ∫ ω, |s ω| ∂μ) (w : ℝ) (hw : 0 ≤ w) :
    Pig w ≤ gbar * (∫ ω, |s ω| ∂μ) * w :=
  (concave_tangent hc h0 hd hw).trans (mul_le_mul_of_nonneg_right hg hw)

/-- **(ii) Any base.** Convex fee, other flow `u₀` fixed, `C(w)` finite for `w ≥ 0`, `Π` concave:
the strategy is locked globally iff it is locked at the margin. -/
theorem global_iff_marginal {u : Ω → ℝ} (hτ : ConvexOn ℝ univ τ)
    (hi : ∀ w, 0 ≤ w → Integrable (incr τ u s w) μ) (hc : ConcaveOn ℝ (Ici 0) Pig) (h0 : Pig 0 = 0)
    (hd : HasDerivWithinAt Pig g (Ioi 0) 0) :
    (∀ w, 0 ≤ w → Pig w ≤ charge μ τ u s w) ↔
      ∃ d, HasDerivWithinAt (charge μ τ u s) d (Ioi 0) 0 ∧ g ≤ d := by
  have hC : ConvexOn ℝ (Ici 0) (charge μ τ u s) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hz := convex_Ici (0 : ℝ) hx hy ha hb hab
    simp only [smul_eq_mul, charge] at hz ⊢
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hi x hx).const_mul a) ((hi y hy).const_mul b)]
    exact integral_mono (hi _ hz) (((hi x hx).const_mul a).add ((hi y hy).const_mul b))
      fun ω => (incr_conv hτ ω).2 (mem_univ _) (mem_univ _) ha hb hab
  have hC0 : charge μ τ u s 0 = 0 := by simp [charge, incr_zero]
  constructor
  · intro h
    have hsl : ∀ w, 0 < w → slope (charge μ τ u s) 0 w = charge μ τ u s w / w := fun w _ => by
      rw [slope_def_field, hC0, sub_zero, sub_zero]
    have hmono : MonotoneOn (slope (charge μ τ u s) 0) (Ioo 0 1) := fun x hx y hy hxy =>
      hC.slope_mono (mem_Ici.2 le_rfl) ⟨hx.1.le, hx.1.ne'⟩ ⟨hy.1.le, hy.1.ne'⟩ hxy
    have hb : BddBelow (slope (charge μ τ u s) 0 '' Ioo 0 1) := by
      refine ⟨Pig 1, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [hsl x hx.1, le_div_iff₀ hx.1]
      refine le_trans ?_ (h x hx.1.le)
      have := hc.2 (mem_Ici.2 zero_le_one) (mem_Ici.2 le_rfl) hx.1.le (sub_nonneg.2 hx.2.le)
        (by ring)
      simp only [smul_eq_mul, h0, mul_zero, add_zero, mul_one] at this
      linarith
    have ht := hmono.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 zero_lt_one) hb
    refine ⟨_, (hasDerivWithinAt_iff_tendsto_slope' (by simp)).2 ht, ?_⟩
    refine le_of_tendsto_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hd) ht ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    rw [hsl w hw, slope_def_field, h0, sub_zero, sub_zero]
    exact div_le_div_of_nonneg_right (h w hw.le) hw.le
  · rintro ⟨d, hdC, hgd⟩ w hw
    have hneg : ConcaveOn ℝ (Ici 0) fun w => -charge μ τ u s w := hC.neg
    have := concave_tangent hneg (by simp [hC0]) hdC.neg hw
    have := concave_tangent hc h0 hd hw
    nlinarith [mul_le_mul_of_nonneg_right hgd hw]

/-- The profit of the counterexample. -/
def cubic (w : ℝ) : ℝ := 3 * w ^ 2 - w ^ 3

/-- **(iii)** Marginal profit is `0` and the strategy is locked at the margin under `|x|`. -/
theorem cubic_marginal : HasDerivAt cubic 0 0 ∧ MLock μ (fun x => |x|) s cubic := by
  constructor
  · have := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).sub (hasDerivAt_pow 3 (0 : ℝ))
    refine this.congr_deriv (by norm_num)
  · rw [mlock_iff]
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ε / 3)] with w hw
    have : cubic w - ε * w ≤ 0 := by
      unfold cubic
      have := hw.2; rw [lt_div_iff₀ (by norm_num)] at this
      nlinarith [pow_pos hw.1 3, hw.1, mul_pos hw.1 (sub_pos.2 this)]
    rw [ENNReal.ofReal_of_nonpos this]; exact bot_le

/-- With `|s| = 1` net profit at `w = 1` is `1 > 0`, so the global lock fails. -/
theorem cubic_not_global [IsProbabilityMeasure μ] (hs : ∀ᵐ ω ∂μ, |s ω| = 1) :
    cubic 1 - ∫ ω, |1 * s ω| ∂μ = 1 ∧ ¬ GLock μ (fun x => |x|) s cubic := by
  have e : ∫ ω, |1 * s ω| ∂μ = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (by filter_upwards [hs] with ω h; simpa using h)]
    simp
  refine ⟨by rw [e]; norm_num [cubic], fun h => ?_⟩
  have h1 := h 1 zero_le_one
  have e2 : cost μ (fun x => |x|) s 1 = 1 := by
    unfold cost
    rw [lintegral_congr_ae (g := fun _ => (1 : ℝ≥0∞)) (by
      filter_upwards [hs] with ω h; simp [h])]
    simp
  rw [e2, ENNReal.ofReal_le_one] at h1
  norm_num [cubic] at h1

/-- The line condition fails for it, as `global_iff` requires. -/
theorem cubic_not_line : ¬ ∀ w, 0 ≤ w → cubic w ≤ 1 * 1 * w := fun h => by
  have := h 1 zero_le_one; norm_num [cubic] at this

/-! ## thm:gab_nonconvex -/

/-- `a = liminf_{x ↓ 0} τ(x)/x` in `[-∞,∞]`.  The printed `b` is `slopeInf` of `x ↦ τ(-x)`. -/
noncomputable def slopeInf (τ : ℝ → ℝ) : EReal :=
  liminf (fun x : ℝ => ((τ x / x : ℝ) : EReal)) (𝓝[>] 0)

lemma slopeInf_iff : (gbar : EReal) ≤ slopeInf τ ↔
    ∀ η > 0, ∀ᶠ x in 𝓝[>] (0 : ℝ), (gbar - η) * x ≤ τ x := by
  unfold slopeInf
  rw [le_liminf_iff]
  constructor
  · intro h η hη
    filter_upwards [h ((gbar - η : ℝ) : EReal) (by exact_mod_cast sub_lt_self _ hη),
      self_mem_nhdsWithin] with x hx (hx0 : 0 < x)
    rw [EReal.coe_lt_coe_iff, lt_div_iff₀ hx0] at hx
    exact hx.le
  · intro h y hy
    obtain ⟨r, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hy
    have h2' : r < gbar := by exact_mod_cast h2
    filter_upwards [h (gbar - r) (by linarith), self_mem_nhdsWithin] with x hx (hx0 : 0 < x)
    refine h1.trans_le ?_
    rw [EReal.coe_le_coe_iff, le_div_iff₀ hx0]
    linarith

lemma upper_slope (h0 : Pig 0 = 0) (hd : HasDerivWithinAt Pig g (Ioi 0) 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), Pig w ≤ (g + ε) * w ∧ (g - ε) * w ≤ Pig w := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hd
  filter_upwards [h.eventually (Ioo_mem_nhds (by linarith : g - ε < g) (by linarith : g < g + ε)),
    self_mem_nhdsWithin] with w hw (hw0 : 0 < w)
  rw [slope_def_field, h0, sub_zero, sub_zero] at hw
  exact ⟨((div_lt_iff₀ hw0).1 hw.2).le, ((lt_div_iff₀ hw0).1 hw.1).le⟩

/-- **(i) Sufficient.** `min{a,b} ≥ ḡ` locks at the margin every strategy with unit profit at most
`ḡ`.  No growth condition; `a`, `b` may be `+∞`. -/
theorem marginal_suff (hτ0 : ∀ x, 0 ≤ τ x) (hg0 : 0 < gbar)
    (ha : (gbar : EReal) ≤ slopeInf τ) (hb : (gbar : EReal) ≤ slopeInf fun x => τ (-x))
    (hsm : Measurable s) (hs : Integrable s μ) (h0 : Pig 0 = 0)
    (hd : HasDerivWithinAt Pig g (Ioi 0) 0) (hg : g ≤ gbar * ∫ ω, |s ω| ∂μ) :
    MLock μ τ s Pig := by
  rw [mlock_iff]
  intro ε hε
  set A := ∫ ω, |s ω| ∂μ with hA
  have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  -- choice of `η`
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > 0, η ≤ gbar ∧ η * (gbar + A) ≤ ε / 2 := by
    refine ⟨min gbar (ε / 2 / (gbar + A)), by positivity, min_le_left _ _, ?_⟩
    have hp : 0 < gbar + A := by linarith
    calc _ ≤ ε / 2 / (gbar + A) * (gbar + A) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
      _ = ε / 2 := div_mul_cancel₀ _ hp.ne'
  obtain ⟨δ₁, hδ₁, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (slopeInf_iff.1 ha η hη)
  obtain ⟨δ₂, hδ₂, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (slopeInf_iff.1 hb η hη)
  set δ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  have low : ∀ x, |x| < δ → (gbar - η) * |x| ≤ τ x := by
    intro x hx
    rcases lt_trichotomy x 0 with h | h | h
    · rw [abs_of_neg h] at hx ⊢
      have := h2 (show -x ∈ Ioo 0 δ₂ from ⟨by linarith, hx.trans_le (min_le_right _ _)⟩)
      simpa using this
    · rw [h, abs_zero, mul_zero]; exact hτ0 0
    · rw [abs_of_pos h] at hx ⊢
      exact h1 (show x ∈ Ioo 0 δ₁ from ⟨h, hx.trans_le (min_le_left _ _)⟩)
  -- truncated mean
  have hmeas : ∀ w : ℝ, MeasurableSet {ω | |w * s ω| < δ} := fun w =>
    measurableSet_lt (hsm.const_mul w).abs measurable_const
  have htr : Tendsto (fun w : ℝ => ∫ ω, {ω | |w * s ω| < δ}.indicator (fun ω => |s ω|) ω ∂μ)
      (𝓝[>] 0) (𝓝 A) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => |s ω|) ?_ ?_ hs.abs ?_
    · exact Eventually.of_forall fun w => (hs.abs.indicator (hmeas w)).aestronglyMeasurable
    · refine Eventually.of_forall fun w => Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) _)]
      exact indicator_le_self' (fun _ _ => abs_nonneg _) _
    · refine Eventually.of_forall fun ω => tendsto_const_nhds.congr' ?_
      have hc : Tendsto (fun w : ℝ => |w * s ω|) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun w : ℝ => |w * s ω| := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [hc.eventually (gt_mem_nhds hδ0)] with w hw
      rw [indicator_of_mem (show ω ∈ {ω | |w * s ω| < δ} from hw)]
  filter_upwards [htr.eventually (lt_mem_nhds (by linarith : A - η < A)),
    upper_slope h0 hd (by positivity : 0 < ε / 2), self_mem_nhdsWithin] with w hw hup (hw0 : 0 < w)
  set B := ∫ ω, {ω | |w * s ω| < δ}.indicator (fun ω => |s ω|) ω ∂μ with hB
  have hstep : ENNReal.ofReal ((gbar - η) * w * B) ≤ cost μ τ s w := by
    rw [hB, ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((hs.abs.indicator (hmeas w)).const_mul _) (Eventually.of_forall fun ω =>
        mul_nonneg (mul_nonneg (by linarith) hw0.le) (indicator_nonneg (fun _ _ => abs_nonneg _) _))]
    refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
    by_cases hω : |w * s ω| < δ
    · rw [indicator_of_mem (show ω ∈ {ω | |w * s ω| < δ} from hω)]
      have := low _ hω
      rw [abs_mul, abs_of_pos hw0] at this
      linarith
    · rw [indicator_of_notMem (show ω ∉ {ω | |w * s ω| < δ} from hω), mul_zero]
      exact hτ0 _
  refine (ENNReal.ofReal_le_ofReal ?_).trans hstep
  have k1 : (gbar - η) * (A - η) ≤ (gbar - η) * B :=
    mul_le_mul_of_nonneg_left hw.le (by linarith)
  have k2 : gbar * A - ε / 2 ≤ (gbar - η) * B := by nlinarith [sq_nonneg η]
  nlinarith [hup.1, mul_le_mul_of_nonneg_right k2 hw0.le, mul_le_mul_of_nonneg_right hg hw0.le]

lemma cost_const [IsProbabilityMeasure μ] {k : ℝ} (hs : ∀ᵐ ω ∂μ, s ω = k) (w : ℝ) :
    cost μ τ s w = ENNReal.ofReal (τ (w * k)) := by
  unfold cost
  rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (τ (w * k))) (by
    filter_upwards [hs] with ω h; rw [h])]
  simp

/-- **(ii) Necessary, constant size.** A strategy that trades `s = k > 0` with unit profit `ḡ` and is
locked at the margin forces `a ≥ ḡ`. -/
theorem marginal_nec_const [IsProbabilityMeasure μ] (hτ0 : ∀ x, 0 ≤ τ x) {k : ℝ} (hk : 0 < k)
    (hs : ∀ᵐ ω ∂μ, s ω = k) (h0 : Pig 0 = 0) (hd : HasDerivWithinAt Pig (gbar * k) (Ioi 0) 0)
    (hl : MLock μ τ s Pig) : (gbar : EReal) ≤ slopeInf τ := by
  rw [slopeInf_iff]
  intro η hη
  rw [mlock_iff] at hl
  have hkη : 0 < η * k / 2 := by positivity
  have hx : Tendsto (fun x : ℝ => x / k) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun x : ℝ => x / k := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) using div_pos hx hk
  filter_upwards [hx.eventually (hl _ hkη), hx.eventually (upper_slope h0 hd hkη)] with x h1 h2
  rw [cost_const hs, div_mul_cancel₀ _ hk.ne', ENNReal.ofReal_le_ofReal_iff (hτ0 _)] at h1
  have e : (gbar * k - η * k / 2) * (x / k) - η * k / 2 * (x / k) = (gbar - η) * x := by
    field_simp; ring
  linarith [h2.2]

lemma cost_neg (w : ℝ) : cost μ (fun x => τ (-x)) (fun ω => -s ω) w = cost μ τ s w := by
  unfold cost; simp

lemma mlock_neg : MLock μ (fun x => τ (-x)) (fun ω => -s ω) Pig ↔ MLock μ τ s Pig := by
  simp only [mlock_iff, cost_neg]

/-- The same for the negative side: `s = -k` forces `b ≥ ḡ`. -/
theorem marginal_nec_const_neg [IsProbabilityMeasure μ] (hτ0 : ∀ x, 0 ≤ τ x) {k : ℝ} (hk : 0 < k)
    (hs : ∀ᵐ ω ∂μ, s ω = -k) (h0 : Pig 0 = 0) (hd : HasDerivWithinAt Pig (gbar * k) (Ioi 0) 0)
    (hl : MLock μ τ s Pig) : (gbar : EReal) ≤ slopeInf fun x => τ (-x) :=
  marginal_nec_const (s := fun ω => -s ω) (fun _ => hτ0 _) hk
    (by filter_upwards [hs] with ω h; rw [h, neg_neg]) h0 hd (mlock_neg.2 hl)

/-- **(ii) Necessary, limits exist.** If `τ(x)/x → a` as `x ↓ 0`, `s ≥ 0` has unit profit `ḡ`, and
`τ(w s)/w ≤ G` with `G` integrable for small `w`, the marginal lock forces `ḡ ≤ a`.  (If the limit
is `+∞` there is nothing to prove.) -/
theorem marginal_nec_limit (hτ0 : ∀ x, 0 ≤ τ x) (hz : τ 0 = 0) (hτm : Measurable τ) {a : ℝ}
    (ha : Tendsto (fun x => τ x / x) (𝓝[>] 0) (𝓝 a)) (hsm : Measurable s)
    (hs0 : ∀ ω, 0 ≤ s ω) (hpos : 0 < ∫ ω, |s ω| ∂μ) {G : Ω → ℝ} (hG : Integrable G μ) {δ : ℝ}
    (hδ : 0 < δ) (hb : ∀ w, 0 < w → w ≤ δ → ∀ ω, τ (w * s ω) / w ≤ G ω) (h0 : Pig 0 = 0)
    (hd : HasDerivWithinAt Pig (gbar * ∫ ω, |s ω| ∂μ) (Ioi 0) 0) (hl : MLock μ τ s Pig) :
    gbar ≤ a := by
  have hsmall : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w ∧ w ≤ δ := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with w hw using ⟨hw.1, hw.2.le⟩
  have hlim : Tendsto (fun w : ℝ => ∫ ω, τ (w * s ω) / w ∂μ) (𝓝[>] 0) (𝓝 (∫ ω, a * |s ω| ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence G ?_ ?_ hG ?_
    · exact Eventually.of_forall fun w =>
        ((hτm.comp (hsm.const_mul w)).div_const w).aestronglyMeasurable
    · filter_upwards [hsmall] with w hw
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hτ0 _) hw.1.le)]
      exact hb w hw.1 hw.2 ω
    · refine Eventually.of_forall fun ω => ?_
      rcases (hs0 ω).eq_or_lt with h | h
      · rw [← h]; simp [hz]
      · have hx : Tendsto (fun w : ℝ => w * s ω) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have : Continuous fun w : ℝ => w * s ω := by fun_prop
            simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w) using mul_pos hw h
        rw [abs_of_pos h]
        refine ((ha.comp hx).mul_const (s ω)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
        simp only [Function.comp]; field_simp
  rw [integral_const_mul] at hlim
  refine le_of_mul_le_mul_right ?_ hpos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [mlock_iff] at hl
  refine ge_of_tendsto (hlim.add_const ε) ?_
  filter_upwards [hsmall, hl _ (half_pos hε), upper_slope h0 hd (half_pos hε)] with w hw h1 h2
  have hi : Integrable (fun ω => τ (w * s ω)) μ := by
    refine (hG.const_mul w).mono' (hτm.comp (hsm.const_mul w)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hτ0 _)]
    have := hb w hw.1 hw.2 ω
    rw [div_le_iff₀ hw.1] at this; linarith
  unfold cost at h1
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => hτ0 _),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => hτ0 _)] at h1
  rw [integral_div, ← sub_le_iff_le_add, le_div_iff₀ hw.1]
  linarith [h2.2]

/-- The same for a strategy that only sells, with `b = lim τ(-x)/x`. -/
theorem marginal_nec_limit_neg (hτ0 : ∀ x, 0 ≤ τ x) (hz : τ 0 = 0) (hτm : Measurable τ) {b : ℝ}
    (hb' : Tendsto (fun x => τ (-x) / x) (𝓝[>] 0) (𝓝 b)) (hsm : Measurable s)
    (hs0 : ∀ ω, s ω ≤ 0) (hpos : 0 < ∫ ω, |s ω| ∂μ) {G : Ω → ℝ} (hG : Integrable G μ) {δ : ℝ}
    (hδ : 0 < δ) (hb : ∀ w, 0 < w → w ≤ δ → ∀ ω, τ (w * s ω) / w ≤ G ω) (h0 : Pig 0 = 0)
    (hd : HasDerivWithinAt Pig (gbar * ∫ ω, |s ω| ∂μ) (Ioi 0) 0) (hl : MLock μ τ s Pig) :
    gbar ≤ b :=
  marginal_nec_limit (τ := fun x => τ (-x)) (s := fun ω => -s ω) (fun _ => hτ0 _) (by simpa using hz)
    (hτm.comp measurable_neg) hb' hsm.neg (fun ω => by linarith [hs0 ω]) (by simpa using hpos) hG hδ
    (fun w h1 h2 ω => by simpa using hb w h1 h2 ω) h0 (by simpa using hd) (mlock_neg.2 hl)

/-- **(iii) Global, sufficient**, for any fee above `ḡ|x|`. -/
theorem global_suff (hs : Integrable s μ) (hg : 0 ≤ gbar) (hτ : ∀ x, gbar * |x| ≤ τ x)
    (hP : ∀ w, 0 ≤ w → Pig w ≤ gbar * (∫ ω, |s ω| ∂μ) * w) : GLock μ τ s Pig :=
  fun w hw => (ENNReal.ofReal_le_ofReal (hP w hw)).trans (cost_ge hs hg hτ hw)

/-- **(iii) Global, necessary**: if constant strategies `s = k` and `s' = -k'` with the linear profits
`ḡ k w`, `ḡ k' w` are locked globally, the fee is above `ḡ|x|` everywhere. -/
theorem global_nec [IsProbabilityMeasure μ] (hτ0 : ∀ x, 0 ≤ τ x) {s' : Ω → ℝ} {k k' : ℝ}
    (hk : 0 < k) (hk' : 0 < k') (hs : ∀ᵐ ω ∂μ, s ω = k) (hs' : ∀ᵐ ω ∂μ, s' ω = -k')
    (h1 : GLock μ τ s fun w => gbar * k * w) (h2 : GLock μ τ s' fun w => gbar * k' * w) (x : ℝ) :
    gbar * |x| ≤ τ x := by
  rcases le_total 0 x with hx | hx
  · have := h1 (x / k) (by positivity)
    rw [cost_const hs, div_mul_cancel₀ _ hk.ne', ENNReal.ofReal_le_ofReal_iff (hτ0 _)] at this
    rw [abs_of_nonneg hx]
    calc gbar * x = gbar * k * (x / k) := by field_simp
      _ ≤ _ := this
  · have := h2 (-x / k') (div_nonneg (by linarith) hk'.le)
    rw [cost_const hs', show -x / k' * -k' = x by field_simp,
      ENNReal.ofReal_le_ofReal_iff (hτ0 _)] at this
    rw [abs_of_nonpos hx]
    calc gbar * -x = gbar * k' * (-x / k') := by field_simp
      _ ≤ _ := this

/-- **`ḡ|x|` is the least globally locking fee**, convex or not: it is nonnegative, it locks every
strategy below the line, and every nonnegative fee that locks the two constant strategies is above
it. -/
theorem least_global [IsProbabilityMeasure μ] (hg : 0 ≤ gbar) :
    (∀ (s : Ω → ℝ) (Pig : ℝ → ℝ), Integrable s μ →
      (∀ w, 0 ≤ w → Pig w ≤ gbar * (∫ ω, |s ω| ∂μ) * w) → GLock μ (fun x => gbar * |x|) s Pig) ∧
    ∀ τ : ℝ → ℝ, (∀ x, 0 ≤ τ x) → GLock μ τ (fun _ => 1) (fun w => gbar * 1 * w) →
      GLock μ τ (fun _ => -1) (fun w => gbar * 1 * w) → ∀ x, gbar * |x| ≤ τ x :=
  ⟨fun _ _ hs hP => global_suff hs hg (fun _ => le_rfl) hP, fun _ h0 h1 h2 =>
    global_nec h0 one_pos one_pos (Eventually.of_forall fun _ => rfl)
      (Eventually.of_forall fun _ => rfl) h1 h2⟩

/-! ### (iv) A capped fee -/

/-- `min(ḡ|x|, K)`. -/
noncomputable def capped (gbar K x : ℝ) : ℝ := min (gbar * |x|) K

/-- `Π(w) = ḡ w - (c/2) w²`. -/
noncomputable def quadP (gbar c w : ℝ) : ℝ := gbar * w - c / 2 * w ^ 2

lemma capped_slopes {K : ℝ} (hg : 0 < gbar) (hK : 0 < K) :
    (gbar : EReal) ≤ slopeInf (capped gbar K) ∧
      (gbar : EReal) ≤ slopeInf fun x => capped gbar K (-x) := by
  have key : ∀ η > 0, ∀ᶠ x in 𝓝[>] (0 : ℝ), (gbar - η) * x ≤ capped gbar K x := fun η hη => by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hK hg)] with x hx
    have h1 := hx.2; rw [lt_div_iff₀ hg] at h1
    unfold capped
    rw [abs_of_pos hx.1, min_eq_left (by linarith)]
    nlinarith [mul_pos hη hx.1]
  refine ⟨slopeInf_iff.2 key, slopeInf_iff.2 fun η hη => ?_⟩
  filter_upwards [key η hη] with x hx
  simpa [capped] using hx

/-- The capped fee locks at the margin every strategy with unit profit at most `ḡ`. -/
theorem capped_marginal_all {K : ℝ} (hg0 : 0 < gbar) (hK : 0 < K) (hsm : Measurable s)
    (hs : Integrable s μ) (h0 : Pig 0 = 0) (hd : HasDerivWithinAt Pig g (Ioi 0) 0)
    (hg : g ≤ gbar * ∫ ω, |s ω| ∂μ) : MLock μ (capped gbar K) s Pig :=
  marginal_suff (fun x => le_min (by positivity) hK.le) hg0 (capped_slopes hg0 hK).1
    (capped_slopes hg0 hK).2 hsm hs h0 hd hg

/-- It is below `ḡ|x|`, strictly for `|x| > K/ḡ`: so `ḡ|x|` is not the least marginally locking
fee. -/
theorem capped_below {K : ℝ} (hg : 0 < gbar) (x : ℝ) : capped gbar K x ≤ gbar * |x| ∧
    (K / gbar < |x| → capped gbar K x < gbar * |x|) := by
  refine ⟨min_le_left _ _, fun h => ?_⟩
  rw [div_lt_iff₀ hg] at h
  exact (min_le_right _ _).trans_lt (by linarith)

lemma capped_cost [IsProbabilityMeasure μ] {K : ℝ} (hs : ∀ᵐ ω ∂μ, |s ω| = 1) {w : ℝ} (hw : 0 ≤ w) :
    cost μ (capped gbar K) s w = ENNReal.ofReal (min (gbar * w) K) := by
  unfold cost
  rw [lintegral_congr_ae (g := fun _ => ENNReal.ofReal (min (gbar * w) K)) (by
    filter_upwards [hs] with ω h
    simp only [capped]; rw [abs_mul, h, mul_one, abs_of_nonneg hw])]
  simp

/-- **(iv)** With `|s| = 1` and `Π = ḡ w - (c/2) w²` the marginal lock holds for every cap. -/
theorem capped_marginal [IsProbabilityMeasure μ] {K c : ℝ} (hg : 0 < gbar) (hK : 0 < K)
    (hsm : Measurable s) (hs : ∀ᵐ ω ∂μ, |s ω| = 1) :
    MLock μ (capped gbar K) s (quadP gbar c) := by
  have hi : Integrable s μ := Integrable.of_bound hsm.aestronglyMeasurable 1
    (by filter_upwards [hs] with ω h; rw [Real.norm_eq_abs, h])
  have e : ∫ ω, |s ω| ∂μ = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)) hs]; simp
  refine capped_marginal_all (g := gbar) hg hK hsm hi (by simp [quadP]) ?_ (by rw [e, mul_one])
  have := ((hasDerivAt_id (0 : ℝ)).const_mul gbar).sub ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (c / 2))
  exact (this.congr_deriv (by norm_num)).hasDerivWithinAt

/-- **(iv)** The global lock holds iff `K ≥ ḡ²/(2c)`. -/
theorem capped_global_iff [IsProbabilityMeasure μ] {K c : ℝ} (hg : 0 < gbar) (hK : 0 < K)
    (hc : 0 < c) (hs : ∀ᵐ ω ∂μ, |s ω| = 1) :
    GLock μ (capped gbar K) s (quadP gbar c) ↔ gbar ^ 2 / (2 * c) ≤ K := by
  have e : GLock μ (capped gbar K) s (quadP gbar c) ↔
      ∀ w, 0 ≤ w → quadP gbar c w ≤ min (gbar * w) K := by
    refine forall₂_congr fun w hw => ?_
    rw [capped_cost hs hw, ENNReal.ofReal_le_ofReal_iff (le_min (by positivity) hK.le)]
  rw [e]
  constructor
  · intro h
    have := (h (gbar / c) (by positivity)).trans (min_le_right _ _)
    convert this using 1
    unfold quadP; field_simp; ring
  · intro h w hw
    have h1 : 0 ≤ c / 2 * w ^ 2 := by positivity
    refine le_min (by unfold quadP; linarith) (le_trans ?_ h)
    rw [le_div_iff₀ (by positivity)]
    unfold quadP
    nlinarith [sq_nonneg (gbar - c * w)]

end V77Global

#print axioms V77Global.global_iff
#print axioms V77Global.concave_line
#print axioms V77Global.global_iff_marginal
#print axioms V77Global.cubic_marginal
#print axioms V77Global.cubic_not_global
#print axioms V77Global.marginal_suff
#print axioms V77Global.marginal_nec_const
#print axioms V77Global.marginal_nec_const_neg
#print axioms V77Global.marginal_nec_limit
#print axioms V77Global.marginal_nec_limit_neg
#print axioms V77Global.least_global
#print axioms V77Global.capped_marginal
#print axioms V77Global.capped_marginal_all
#print axioms V77Global.capped_global_iff
