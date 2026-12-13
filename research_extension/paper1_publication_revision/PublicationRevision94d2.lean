import PublicationRevision94d1

/-!
# Paper 1, Revision 94d2: the two halves of the duality

* `norm_cauchyT_le`: `|G_χ(z)| ≤ δ‖c‖₂ + B sup |1/(z - r) - p_c(r)|` for admissible `χ` and complex `c`.
* `exists_admissible`: the Hahn-Banach theorem for a sublinear functional on pairs of continuous functions, and the
  Riesz representation theorem for positive functionals, give an admissible `χ` that attains the infimum.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal CompactlySupported

namespace Paper1Revision94D

variable {b : ℝ}

section ell2
variable {E : Type*} [NormedAddCommGroup E]

/-- A square summable sequence as an element of `ℓ²`. -/
def toL2 (c : ℕ → E) (h : Summable fun t => ‖c t‖ ^ 2) : lp (fun _ : ℕ => E) 2 :=
  ⟨c, (memℓp_gen_iff (p := 2) (by norm_num)).2 (by simpa using h)⟩

@[simp] theorem toL2_apply (c : ℕ → E) (h : Summable fun t => ‖c t‖ ^ 2) (t : ℕ) : toL2 c h t = c t := rfl

theorem norm_sq_eq_tsum (c : lp (fun _ : ℕ => E) 2) : ‖c‖ ^ 2 = ∑' t, ‖c t‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) c
  simpa using h

theorem summable_norm_sq (c : lp (fun _ : ℕ => E) 2) : Summable fun t => ‖c t‖ ^ 2 := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).1 (lp.memℓp c)
  simpa using h

theorem norm_eq_sqrt (c : lp (fun _ : ℕ => E) 2) : ‖c‖ = Real.sqrt (∑' t, ‖c t‖ ^ 2) := by
  rw [← norm_sq_eq_tsum, Real.sqrt_sq (norm_nonneg _)]

end ell2

/-- **The upper bound in the duality, one pair at a time**: `|G_χ(z)| ≤ δ‖c‖₂ + B sup |1/(z - r) - p_c(r)|` for every
admissible `χ`, every complex `c ∈ ℓ²` and every `z` off the slit. -/
theorem norm_cauchyT_le (hb : 0 ≤ b) (hb1 : b < 1) {z : ℂ} (hz : z ∉ Paper1Revision35.slitSet b) {δ B : ℝ}
    (hB : 0 ≤ B) {χ : SignedMeasure (Icc (0:ℝ) b)} (hχ : Admissible δ B χ) (c : L2C) :
    ‖cauchyT χ z‖ ≤ δ * ‖c‖ + B * gapC b z c := by
  have hg : Continuous fun r : Icc (0:ℝ) b => 1 / (z - ((r : ℝ) : ℂ)) := by
    simpa [one_div] using continuous_cauchyKernel hz
  have hp := continuous_pser hb hb1 c
  have hsplit : cauchyT χ z = (∫ᵛ r, (1 / (z - ((r : ℝ) : ℂ)) - pser c ((r : ℝ) : ℂ)) ∂<•χ) +
      ∫ᵛ r, pser c (((r : Icc (0:ℝ) b) : ℝ) : ℂ) ∂<•χ := by
    rw [VectorMeasure.integral_fun_sub (integrable_of_continuous _ hg) (integrable_of_continuous _ hp),
      sub_add_cancel]
    simp [cauchyT, one_div]
  have h1 : ‖∫ᵛ r, (1 / (z - ((r : ℝ) : ℂ)) - pser c ((r : ℝ) : ℂ)) ∂<•χ‖ ≤ B * gapC b z c := by
    refine (norm_vint_le χ (gapC_nonneg b z c) fun r => le_ciSup (bddAbove_gapC hb hb1 hz c) r).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (variation_real_le hB hχ.1) (gapC_nonneg b z c)
  have h2 : ‖∫ᵛ r, pser c (((r : Icc (0:ℝ) b) : ℝ) : ℂ) ∂<•χ‖ ≤ δ * ‖c‖ := by
    have hs : Summable fun t => ‖(moment χ t : ℂ)‖ ^ 2 := by simpa using hχ.2.1
    set k : L2C := toL2 (fun t => (moment χ t : ℂ)) hs with hk
    have hin : HasSum (fun t => c t * (moment χ t : ℂ)) (inner ℂ k c) := by
      have := lp.hasSum_inner (𝕜 := ℂ) k c
      simpa [hk, mul_comm] using this
    rw [(hasSum_pairing hb hb1 c χ).unique hin]
    refine (norm_inner_le_norm k c).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_eq_sqrt]
    simpa [hk] using hχ.2.2
  rw [hsplit]
  exact (norm_add_le _ _).trans (by linarith)

/-! ## Real coefficients -/

theorem norm_coefR_le (c : L2R) (r : Icc (0:ℝ) b) (t : ℕ) : ‖c t * (r : ℝ) ^ t‖ ≤ ‖c‖ * b ^ t := by
  rw [norm_mul, norm_pow, Real.norm_eq_abs (r:ℝ), abs_of_nonneg r.2.1]
  exact mul_le_mul (lp.norm_apply_le_norm two_ne_zero c t) (pow_le_pow_left₀ r.2.1 r.2.2 t)
    (pow_nonneg r.2.1 t) (norm_nonneg _)

theorem summable_coefR (hb : 0 ≤ b) (hb1 : b < 1) (c : L2R) (r : Icc (0:ℝ) b) :
    Summable fun t => c t * (r : ℝ) ^ t :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hb hb1).mul_left ‖c‖) (norm_coefR_le c r)

/-- The power series of real coefficients, as a continuous function on `[0, b]`. -/
noncomputable def tser (hb : 0 ≤ b) (hb1 : b < 1) (c : L2R) : C(Icc (0:ℝ) b, ℝ) where
  toFun r := ∑' t, c t * (r : ℝ) ^ t
  continuous_toFun := continuous_tsum (fun t => by fun_prop)
    ((summable_geometric_of_lt_one hb hb1).mul_left ‖c‖) fun t r => norm_coefR_le c r t

theorem tser_add (hb : 0 ≤ b) (hb1 : b < 1) (c d : L2R) (r : Icc (0:ℝ) b) :
    tser hb hb1 (c + d) r = tser hb hb1 c r + tser hb hb1 d r := by
  simp only [tser, ContinuousMap.coe_mk]
  rw [← (summable_coefR hb hb1 c r).tsum_add (summable_coefR hb hb1 d r)]
  simp [add_mul]

theorem tser_smul (hb : 0 ≤ b) (hb1 : b < 1) (a : ℝ) (c : L2R) (r : Icc (0:ℝ) b) :
    tser hb hb1 (a • c) r = a * tser hb hb1 c r := by
  simp only [tser, ContinuousMap.coe_mk]
  rw [← tsum_mul_left]
  simp [mul_assoc]

theorem tser_zero (hb : 0 ≤ b) (hb1 : b < 1) (r : Icc (0:ℝ) b) : tser hb hb1 0 r = 0 := by
  simp [tser]

/-! ## The sublinear functional -/

/-- Pairs of continuous functions on `[0, b]`. -/
abbrev CPair (b : ℝ) := C(Icc (0:ℝ) b, ℝ) × C(Icc (0:ℝ) b, ℝ)

/-- The values `δ‖c‖₂ + B s` over `c` and `s ≥ 0` with `F₁ - p_c ≤ s` and `F₂ + p_c ≤ s`. -/
def costSet (hb : 0 ≤ b) (hb1 : b < 1) (δ B : ℝ) (F : CPair b) : Set ℝ :=
  {v | ∃ (c : L2R) (s : ℝ), 0 ≤ s ∧ (∀ r, F.1 r - tser hb hb1 c r ≤ s) ∧
    (∀ r, F.2 r + tser hb hb1 c r ≤ s) ∧ v = δ * ‖c‖ + B * s}

noncomputable def cost (hb : 0 ≤ b) (hb1 : b < 1) (δ B : ℝ) (F : CPair b) : ℝ := sInf (costSet hb hb1 δ B F)

theorem costSet_nonempty (hb : 0 ≤ b) (hb1 : b < 1) (δ B : ℝ) (F : CPair b) :
    (costSet hb hb1 δ B F).Nonempty := by
  refine ⟨_, 0, max ‖F.1‖ ‖F.2‖, (norm_nonneg _).trans (le_max_left _ _), fun r => ?_, fun r => ?_, rfl⟩
  · rw [tser_zero, sub_zero]
    exact (Real.le_norm_self _).trans ((F.1.norm_coe_le_norm r).trans (le_max_left _ _))
  · rw [tser_zero, add_zero]
    exact (Real.le_norm_self _).trans ((F.2.norm_coe_le_norm r).trans (le_max_right _ _))

theorem costSet_nonneg (hb : 0 ≤ b) (hb1 : b < 1) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (F : CPair b) :
    ∀ v ∈ costSet hb hb1 δ B F, 0 ≤ v := by
  rintro _ ⟨c, s, hs, -, -, rfl⟩
  positivity

theorem cost_le (hb : 0 ≤ b) (hb1 : b < 1) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) {F : CPair b} {v : ℝ}
    (hv : v ∈ costSet hb hb1 δ B F) : cost hb hb1 δ B F ≤ v :=
  csInf_le ⟨0, costSet_nonneg hb hb1 hδ hB F⟩ hv

theorem cost_smul_le (hb : 0 ≤ b) (hb1 : b < 1) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) {a : ℝ} (ha : 0 < a)
    (F : CPair b) : cost hb hb1 δ B (a • F) ≤ a * cost hb hb1 δ B F := by
  rw [← div_le_iff₀' ha]
  refine le_csInf (costSet_nonempty hb hb1 δ B F) ?_
  rintro _ ⟨c, s, hs, h1, h2, rfl⟩
  rw [div_le_iff₀' ha]
  refine cost_le hb hb1 hδ hB ⟨a • c, a * s, by positivity, fun r => ?_, fun r => ?_, ?_⟩
  · rw [tser_smul]
    have := mul_le_mul_of_nonneg_left (h1 r) ha.le
    simp only [Prod.smul_fst, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    linarith
  · rw [tser_smul]
    have := mul_le_mul_of_nonneg_left (h2 r) ha.le
    simp only [Prod.smul_snd, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    linarith
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]; ring

theorem cost_smul (hb : 0 ≤ b) (hb1 : b < 1) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (a : ℝ) (ha : 0 < a)
    (F : CPair b) : cost hb hb1 δ B (a • F) = a * cost hb hb1 δ B F := by
  refine le_antisymm (cost_smul_le hb hb1 hδ hB ha F) ?_
  have h := cost_smul_le hb hb1 hδ hB (inv_pos.2 ha) (a • F)
  rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul] at h
  calc a * cost hb hb1 δ B F ≤ a * (a⁻¹ * cost hb hb1 δ B (a • F)) := by gcongr
    _ = cost hb hb1 δ B (a • F) := by field_simp

theorem cost_add (hb : 0 ≤ b) (hb1 : b < 1) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (F G : CPair b) :
    cost hb hb1 δ B (F + G) ≤ cost hb hb1 δ B F + cost hb hb1 δ B G := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (costSet_nonempty hb hb1 δ B F) ?_
  rintro _ ⟨c, s, hs, h1, h2, rfl⟩
  rw [sub_le_comm]
  refine le_csInf (costSet_nonempty hb hb1 δ B G) ?_
  rintro _ ⟨d, u, hu, k1, k2, rfl⟩
  rw [sub_le_iff_le_add]
  have hmem : δ * ‖c + d‖ + B * (s + u) ∈ costSet hb hb1 δ B (F + G) := by
    refine ⟨c + d, s + u, by positivity, fun r => ?_, fun r => ?_, rfl⟩
    · rw [tser_add]
      simp only [Prod.fst_add, ContinuousMap.coe_add, Pi.add_apply]
      linarith [h1 r, k1 r]
    · rw [tser_add]
      simp only [Prod.snd_add, ContinuousMap.coe_add, Pi.add_apply]
      linarith [h2 r, k2 r]
  have := mul_le_mul_of_nonneg_left (norm_add_le c d) hδ
  linarith [cost_le hb hb1 hδ hB hmem]

/-! ## Hahn-Banach and Riesz -/

/-- The linear functional on `C_c([0, b])` given by one slot of a functional on pairs. -/
def slotFst (g : CPair b →ₗ[ℝ] ℝ) : C_c(Icc (0:ℝ) b, ℝ) →ₗ[ℝ] ℝ where
  toFun f := g (f.toContinuousMap, 0)
  map_add' f h := by rw [← map_add]; congr 1; ext <;> simp
  map_smul' a f := by rw [RingHom.id_apply, ← map_smul]; congr 1; ext <;> simp

def slotSnd (g : CPair b →ₗ[ℝ] ℝ) : C_c(Icc (0:ℝ) b, ℝ) →ₗ[ℝ] ℝ where
  toFun f := g (0, f.toContinuousMap)
  map_add' f h := by rw [← map_add]; congr 1; ext <;> simp
  map_smul' a f := by rw [RingHom.id_apply, ← map_smul]; congr 1; ext <;> simp

/-- A linear functional on pairs that is nonnegative on nonnegative pairs is a difference-of-measures functional. -/
theorem exists_measures (g : CPair b →ₗ[ℝ] ℝ) (hg : ∀ F : CPair b, (∀ r, 0 ≤ F.1 r) → (∀ r, 0 ≤ F.2 r) → 0 ≤ g F) :
    ∃ μ₁ μ₂ : Measure (Icc (0:ℝ) b), IsFiniteMeasure μ₁ ∧ IsFiniteMeasure μ₂ ∧
      ∀ F : CPair b, g F = ∫ r, F.1 r ∂μ₁ + ∫ r, F.2 r ∂μ₂ := by
  set Λ₁ : C_c(Icc (0:ℝ) b, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (slotFst g)
    (fun f hf => hg _ (fun r => hf r) (fun r => le_rfl)) with h1
  set Λ₂ : C_c(Icc (0:ℝ) b, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (slotSnd g)
    (fun f hf => hg _ (fun r => le_rfl) (fun r => hf r)) with h2
  refine ⟨RealRMK.rieszMeasure Λ₁, RealRMK.rieszMeasure Λ₂, inferInstance, inferInstance, fun F => ?_⟩
  have e1 := RealRMK.integral_rieszMeasure Λ₁ (CompactlySupportedContinuousMap.continuousMapEquiv F.1)
  have e2 := RealRMK.integral_rieszMeasure Λ₂ (CompactlySupportedContinuousMap.continuousMapEquiv F.2)
  have k1 : Λ₁ (CompactlySupportedContinuousMap.continuousMapEquiv F.1) = g (F.1, 0) := rfl
  have k2 : Λ₂ (CompactlySupportedContinuousMap.continuousMapEquiv F.2) = g (0, F.2) := rfl
  have hF : F = (F.1, 0) + (0, F.2) := by ext <;> simp
  rw [k1] at e1
  rw [k2] at e2
  calc g F = g (F.1, 0) + g (0, F.2) := by rw [← map_add, ← hF]
    _ = _ := by rw [← e1, ← e2]; rfl

/-- The constant pair `(1, 1)`. -/
def onePair (b : ℝ) : CPair b := (1, 1)

/-- The functional `a • x ↦ a * y` on the line through `x`. -/
noncomputable def lineMap {V : Type*} [AddCommGroup V] [Module ℝ V] (x : V) (hx : x ≠ 0) (y : ℝ) : V →ₗ.[ℝ] ℝ :=
  LinearPMap.mkSpanSingleton x y hx

theorem lineMap_apply {V : Type*} [AddCommGroup V] [Module ℝ V] {x : V} (hx : x ≠ 0) (y a : ℝ)
    (h : a • x ∈ (lineMap x hx y).domain) : lineMap x hx y ⟨a • x, h⟩ = a * y :=
  LinearPMap.mkSpanSingleton'_apply x y (fun c hc => by rw [(smul_eq_zero.1 hc).resolve_right hx]; simp) a h

/-- **The extension step of the duality.** For every function `f ≠ 0` on `[0, b]` there is an admissible signed measure
`χ` with `∫ f dχ = inf {δ‖c‖₂ + B s}`, the infimum over `c` and `s` with `|f - p_c| ≤ s`. -/
theorem exists_admissible (hb : 0 ≤ b) (hb1 : b < 1) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (f : C(Icc (0:ℝ) b, ℝ)) (hf : f ≠ 0) :
    ∃ χ : SignedMeasure (Icc (0:ℝ) b), Admissible δ B χ ∧
      ∫ᵛ r, f r ∂<•χ = cost hb hb1 δ B (f, -f) := by
  set N := cost hb hb1 δ B with hN
  have hx : ((f, -f) : CPair b) ≠ 0 := fun h => hf (congrArg Prod.fst h)
  have hN0 : ∀ F, 0 ≤ N F := fun F =>
    le_csInf (costSet_nonempty hb hb1 δ B F) (costSet_nonneg hb hb1 hδ hB F)
  obtain ⟨g, hg1, hg2⟩ := exists_extension_of_le_sublinear
    (lineMap ((f, -f) : CPair b) hx (N (f, -f))) N
    (fun a ha F => cost_smul hb hb1 hδ hB a ha F) (cost_add hb hb1 hδ hB) (by
      rintro ⟨x, hxd⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hxd
      rw [lineMap_apply]
      rcases lt_or_ge 0 a with ha | ha
      · exact (cost_smul hb hb1 hδ hB a ha _).ge
      · exact (mul_nonpos_of_nonpos_of_nonneg ha (hN0 _)).trans (hN0 _))
  have hval : g (f, -f) = N (f, -f) := by
    have hm : (1:ℝ) • ((f, -f) : CPair b) ∈ (lineMap ((f, -f) : CPair b) hx (N (f, -f))).domain := by
      rw [one_smul]; exact Submodule.mem_span_singleton_self _
    have h := hg1 ⟨_, hm⟩
    rw [lineMap_apply, one_mul] at h
    change g ((1:ℝ) • ((f, -f) : CPair b)) = _ at h
    rwa [one_smul] at h
  have hpos : ∀ F : CPair b, (∀ r, 0 ≤ F.1 r) → (∀ r, 0 ≤ F.2 r) → 0 ≤ g F := by
    intro F h1 h2
    have h := (hg2 (-F)).trans (cost_le hb hb1 hδ hB (v := 0)
      ⟨0, 0, le_rfl, fun r => by simpa [tser_zero] using h1 r, fun r => by simpa [tser_zero] using h2 r, by simp⟩)
    rw [map_neg] at h
    linarith
  obtain ⟨μ₁, μ₂, _, _, hrep⟩ := exists_measures g hpos
  have hmass : μ₁.real univ + μ₂.real univ ≤ B := by
    have h := (hg2 (onePair b)).trans (cost_le hb hb1 hδ hB (v := B)
      ⟨0, 1, zero_le_one, fun r => by simp [onePair, tser_zero], fun r => by simp [onePair, tser_zero], by simp⟩)
    rw [hrep] at h
    simpa [onePair] using h
  set χ := μ₁.toSignedMeasure - μ₂.toSignedMeasure with hχ
  have hint : ∀ F : C(Icc (0:ℝ) b, ℝ), ∫ᵛ r, F r ∂<•χ = g (F, -F) := by
    intro F
    have i1 := integrable_of_continuous μ₁ F.continuous
    have i2 := integrable_of_continuous μ₂ F.continuous
    rw [hχ, VectorMeasure.integral_sub_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
      VectorMeasure.integral_toSignedMeasure, hrep]
    · simp [integral_neg, sub_eq_add_neg]
    · rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]; exact i1
    · rw [VectorMeasure.Integrable, Measure.variation_toSignedMeasure]; exact i2
  have hvar : χ.variation univ ≤ ENNReal.ofReal B := by
    refine ((VectorMeasure.variation_sub_le) univ).trans ?_
    rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure, Measure.add_apply,
      ← ofReal_measureReal, ← ofReal_measureReal, ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hmass
  have hpair : ∀ c : L2R, g (tser hb hb1 c, -tser hb hb1 c) ≤ δ * ‖c‖ := fun c =>
    (hg2 _).trans (cost_le hb hb1 hδ hB ⟨c, 0, le_rfl, fun r => by simp, fun r => by simp, by simp⟩)
  have hfin : ∀ n, ∑ t ∈ Finset.range n, moment χ t ^ 2 ≤ δ ^ 2 := by
    intro n
    have hs : Summable fun t => ‖(if t ∈ Finset.range n then moment χ t else 0 : ℝ)‖ ^ 2 :=
      summable_of_ne_finset_zero (s := Finset.range n) fun t ht => by simp [ht]
    set c : L2R := toL2 _ hs with hc
    have hcn : ‖c‖ ^ 2 = ∑ t ∈ Finset.range n, moment χ t ^ 2 := by
      rw [norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range n) fun t ht => by rw [hc, toL2_apply, ite_eq_right ht]; simp]
      exact Finset.sum_congr rfl fun t ht => by rw [hc, toL2_apply, ite_eq_left ht]; try simp
    have hc1 : ∀ r : Icc (0:ℝ) b, tser hb hb1 c r = ∑ t ∈ Finset.range n, moment χ t * (r : ℝ) ^ t := by
      intro r
      simp only [tser, ContinuousMap.coe_mk]
      rw [tsum_eq_sum (s := Finset.range n) fun t ht => by rw [hc, toL2_apply, ite_eq_right ht]; simp]
      exact Finset.sum_congr rfl fun t ht => by rw [hc, toL2_apply, ite_eq_left ht]; try simp
    have hv : ∫ᵛ r, tser hb hb1 c r ∂<•χ = ∑ t ∈ Finset.range n, moment χ t ^ 2 := by
      simp_rw [hc1]
      rw [VectorMeasure.integral_finsetSum]
      · refine Finset.sum_congr rfl fun t _ => ?_
        have := VectorMeasure.integral_fun_smul χ (ContinuousLinearMap.lsmul ℝ ℝ).flip (moment χ t)
          (fun r : Icc (0:ℝ) b => (r : ℝ) ^ t)
        simp only [smul_eq_mul] at this
        rw [this, sq, moment]
      · exact fun t _ => integrable_of_continuous _ (by fun_prop)
    have h := hpair c
    rw [← hint, hv, ← hcn, sq] at h
    have h3 : ‖c‖ ≤ δ := by
      by_contra hlt
      push Not at hlt
      nlinarith [norm_nonneg c]
    rw [← hcn]
    exact pow_le_pow_left₀ (norm_nonneg _) h3 2
  refine ⟨χ, ⟨hvar, summable_moment_sq hb hb1 χ, ?_⟩, by rw [hint, hval]⟩
  rw [Real.sqrt_le_left hδ]
  exact Real.tsum_le_of_sum_range_le (fun t => sq_nonneg _) hfin

end Paper1Revision94D
