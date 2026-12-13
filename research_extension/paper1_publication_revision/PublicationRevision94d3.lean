import PublicationRevision94d2

/-!
# Paper 1, Revision 94d3: the duality display `eq:exactdual`

* `duality_real`, `duality_real_complexCoef`: the equality for real `z ∈ (b, 1)`, over real or complex `ℓ²`.
* `modulus_le_dualC`: the upper bound for every `z` in the slit disk.
* `modulus_attained`: the supremum is attained for real `z`.
* `modulus_eq_finitelySupported`: the supremum over finitely supported measures on `(0, b]` is the same.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Paper1Revision94D

open Paper1Revision35 (slitSet)
open Paper1Revision46 (slitDisk)

variable {b : ℝ}

/-- The right side of the duality equality for complex coefficients:
`inf_{c ∈ ℓ²} {δ‖c‖₂ + B sup_{[0, b]} |1/(z - r) - p_c(r)|}`. -/
noncomputable def dualC (b : ℝ) (z : ℂ) (δ B : ℝ) : ℝ := ⨅ c : L2C, (δ * ‖c‖ + B * gapC b z c)

/-- The same infimum over real sequences, for real `z`. -/
noncomputable def dualR (b z : ℝ) (δ B : ℝ) : ℝ := ⨅ c : L2R, (δ * ‖c‖ + B * gapR b z c)

theorem gapR_nonneg (b z : ℝ) (c : ℕ → ℝ) : 0 ≤ gapR b z c := Real.iSup_nonneg fun _ => abs_nonneg _

theorem ofReal_notMem_slit {z : ℝ} (hz : b < z) : (z : ℂ) ∉ slitSet b := fun h => not_le.2 hz (by simpa using h.2.2)

/-- A real sequence as a complex one. -/
noncomputable def cplx (c : L2R) : L2C := toL2 (fun t => ((c t : ℝ) : ℂ)) (by simpa using summable_norm_sq c)

theorem norm_cplx (c : L2R) : ‖cplx c‖ = ‖c‖ := by rw [norm_eq_sqrt, norm_eq_sqrt]; simp [cplx]

theorem gapC_cplx (z : ℝ) (c : L2R) : gapC b z (cplx c) = gapR b z c := by
  unfold gapC gapR
  congr 1
  funext r
  have h : pser (cplx c) ((r : ℝ) : ℂ) = ((∑' t, c t * (r : ℝ) ^ t : ℝ) : ℂ) := by
    simp only [pser, cplx, toL2_apply]
    push_cast
    rfl
  rw [h, ← Complex.ofReal_sub, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

theorem bddBelow_critC (z : ℂ) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) :
    BddBelow (range fun c : L2C => δ * ‖c‖ + B * gapC b z c) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c, rfl⟩
  have := gapC_nonneg b z c
  positivity

theorem bddBelow_critR (z : ℝ) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) :
    BddBelow (range fun c : L2R => δ * ‖c‖ + B * gapR b z c) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c, rfl⟩
  have := gapR_nonneg b z c
  positivity

/-- **The upper bound for complex `z`**: for every `z` in the slit disk `ω_z(δ, B) ≤ inf_c {...}`. -/
theorem modulus_le_dualC (hb : 0 ≤ b) (hb1 : b < 1) {z : ℂ} (hz : z ∈ slitDisk b) {δ B : ℝ} (hδ : 0 ≤ δ)
    (hB : 0 ≤ B) : modulus b z δ B ≤ dualC b z δ B :=
  le_ciInf fun c => modulus_le hδ fun _ hχ => norm_cauchyT_le hb hb1 hz.2 hB hχ c

theorem dualC_le_dualR (z : ℝ) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) : dualC b z δ B ≤ dualR b z δ B := by
  refine le_ciInf fun c => ?_
  have h := ciInf_le (bddBelow_critC (b := b) (z : ℂ) hδ hB) (cplx c)
  rwa [norm_cplx, gapC_cplx] at h

/-- For real `z ∈ (b, 1)` some admissible signed measure has `|G_χ(z)|` at least the infimum. -/
theorem exists_dual_measure (hb : 0 ≤ b) (hb1 : b < 1) {z : ℝ} (hz : b < z) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) :
    ∃ χ : SignedMeasure (Icc (0:ℝ) b), Admissible δ B χ ∧ dualR b z δ B ≤ ‖cauchyT χ z‖ := by
  have hne : ∀ r : Icc (0:ℝ) b, z - (r : ℝ) ≠ 0 := fun r => by linarith [r.2.2]
  let f : C(Icc (0:ℝ) b, ℝ) := ⟨fun r => 1 / (z - r), Continuous.div (by fun_prop) (by fun_prop) hne⟩
  have hf : f ≠ 0 := fun h => by
    have := DFunLike.congr_fun h (⟨0, le_rfl, hb⟩ : Icc (0:ℝ) b)
    exact hne ⟨0, le_rfl, hb⟩ (by simpa [f] using this)
  obtain ⟨χ, hχ, hval⟩ := exists_admissible hb hb1 hδ hB f hf
  refine ⟨χ, hχ, ?_⟩
  have hG : cauchyT χ z = ((∫ᵛ r, f r ∂<•χ : ℝ) : ℂ) := by
    rw [cauchyT, (vint_eq χ (integrable_of_continuous _ (continuous_cauchyKernel (ofReal_notMem_slit hz)))).2.2,
      (vint_eq χ (integrable_of_continuous _ f.continuous)).2.2]
    have hc : ∀ r : Icc (0:ℝ) b, ((z : ℂ) - ((r : ℝ) : ℂ))⁻¹ = ((f r : ℝ) : ℂ) := fun r => by
      simp [f]
    simp_rw [hc, integral_complex_ofReal]
    push_cast
    rfl
  rw [hG, Complex.norm_real, hval]
  refine le_trans (le_csInf (costSet_nonempty hb hb1 δ B _) ?_) (Real.le_norm_self _)
  rintro _ ⟨c, s, hs, h1, h2, rfl⟩
  refine (ciInf_le (bddBelow_critR (b := b) z hδ hB) c).trans ?_
  have hne' : Nonempty (Icc (0:ℝ) b) := ⟨⟨0, le_rfl, hb⟩⟩
  have hgap : gapR b z c ≤ s := by
    refine ciSup_le fun r => abs_le.2 ⟨?_, h1 r⟩
    have := h2 r
    simp only [ContinuousMap.coe_neg, Pi.neg_apply] at this
    have e : tser hb hb1 c r = ∑' t, c t * (r : ℝ) ^ t := rfl
    have e2 : f r = 1 / (z - r) := rfl
    linarith
  have := mul_le_mul_of_nonneg_left hgap hB
  linarith

/-- **Duality (display `eq:exactdual`), real coefficients.** For real `z ∈ (b, 1)`,
`ω_z(δ, B) = inf_{c ∈ ℓ²} {δ‖c‖₂ + B sup_{r ∈ [0, b]} |1/(z - r) - p_c(r)|}`. -/
theorem duality_real (hb : 0 ≤ b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) :
    modulus b z δ B = dualR b z δ B := by
  have hns := ofReal_notMem_slit hz.1
  have hzΩ : (z : ℂ) ∈ slitDisk b := ⟨by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb.trans hz.1.le)]; exact hz.2, hns⟩
  obtain ⟨χ, hχ, h⟩ := exists_dual_measure hb hb1 hz.1 hδ hB
  exact le_antisymm ((modulus_le_dualC hb hb1 hzΩ hδ hB).trans (dualC_le_dualR z hδ hB))
    (h.trans (le_modulus hns hB hχ))

/-- **Duality, complex coefficients.** For real `z ∈ (b, 1)` the infimum over complex `ℓ²` is the same number. -/
theorem duality_real_complexCoef (hb : 0 ≤ b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) {δ B : ℝ} (hδ : 0 ≤ δ)
    (hB : 0 ≤ B) : modulus b z δ B = dualC b z δ B := by
  have hzΩ : (z : ℂ) ∈ slitDisk b := ⟨by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb.trans hz.1.le)]; exact hz.2,
    ofReal_notMem_slit hz.1⟩
  exact le_antisymm (modulus_le_dualC hb hb1 hzΩ hδ hB)
    ((dualC_le_dualR z hδ hB).trans (duality_real hb hb1 hz hδ hB).ge)

/-- For real `z ∈ (b, 1)` the supremum defining `ω_z(δ, B)` is attained. -/
theorem modulus_attained (hb : 0 ≤ b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) :
    ∃ χ : SignedMeasure (Icc (0:ℝ) b), Admissible δ B χ ∧ ‖cauchyT χ z‖ = modulus b z δ B := by
  obtain ⟨χ, hχ, h⟩ := exists_dual_measure hb hb1 hz.1 hδ hB
  exact ⟨χ, hχ, le_antisymm (le_modulus (ofReal_notMem_slit hz.1) hB hχ)
    ((duality_real hb hb1 hz hδ hB).le.trans h)⟩

/-! ## Finitely supported measures -/

/-- `χ` is carried by finitely many points of `(0, b]`. -/
def FinitelySupported (χ : SignedMeasure (Icc (0:ℝ) b)) : Prop :=
  ∃ S : Finset (Icc (0:ℝ) b), (∀ s ∈ S, 0 < (s : ℝ)) ∧ χ.variation (↑S)ᶜ = 0

/-- The point `b max(1, ⌈n r / b⌉) / n` of the grid with `n` cells (with `n + 1` for `n`). -/
noncomputable def snap (hb : 0 ≤ b) (n : ℕ) (r : Icc (0:ℝ) b) : Icc (0:ℝ) b :=
  ⟨b * (max 1 (min (n + 1) ⌈(n + 1 : ℝ) * (r / b)⌉₊) : ℕ) / (n + 1), by positivity, by
    have h : ((max 1 (min (n + 1) ⌈(n + 1 : ℝ) * (r / b)⌉₊) : ℕ) : ℝ) ≤ n + 1 := by
      have : max 1 (min (n + 1) ⌈(n + 1 : ℝ) * (r / b)⌉₊) ≤ n + 1 :=
        max_le (by omega) (min_le_left _ _)
      exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h hb⟩

theorem snap_pos (hb : 0 < b) (n : ℕ) (r : Icc (0:ℝ) b) : 0 < (snap hb.le n r : ℝ) := by
  have : (0:ℝ) < (max 1 (min (n + 1) ⌈(n + 1 : ℝ) * (r / b)⌉₊) : ℕ) := by
    exact_mod_cast lt_of_lt_of_le one_pos (le_max_left _ _)
  simp only [snap]
  positivity

theorem measurable_snap (hb : 0 ≤ b) (n : ℕ) : Measurable (snap hb n) := by
  apply Measurable.subtype_mk
  have h1 : Measurable fun r : Icc (0:ℝ) b => ⌈(n + 1 : ℝ) * ((r : ℝ) / b)⌉₊ :=
    Nat.measurable_ceil.comp (by fun_prop)
  have h2 : Measurable fun k : ℕ => b * ((max 1 (min (n + 1) k) : ℕ) : ℝ) / (n + 1) := measurable_from_top
  exact h2.comp h1

theorem finite_range_snap (hb : 0 ≤ b) (n : ℕ) : (range (snap hb n)).Finite := by
  have h : (range fun k : Fin (n + 2) => b * (k : ℕ) / (n + 1)).Finite := finite_range _
  refine Finite.of_finite_image (f := Subtype.val) (h.subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
  refine ⟨⟨max 1 (min (n + 1) ⌈(n + 1 : ℝ) * (r / b)⌉₊), ?_⟩, rfl⟩
  have : max 1 (min (n + 1) ⌈(n + 1 : ℝ) * (r / b)⌉₊) ≤ n + 1 := max_le (by omega) (min_le_left _ _)
  omega

theorem abs_snap_sub_le (hb : 0 < b) (n : ℕ) (r : Icc (0:ℝ) b) :
    |(snap hb.le n r : ℝ) - r| ≤ b / (n + 1) := by
  have hn : (0:ℝ) < n + 1 := by positivity
  set y : ℝ := (n + 1 : ℝ) * (r / b) with hy
  have hy0 : 0 ≤ y := mul_nonneg hn.le (div_nonneg r.2.1 hb.le)
  have hy1 : y ≤ n + 1 := by
    have : (r : ℝ) / b ≤ 1 := (div_le_one hb).2 r.2.2
    nlinarith
  have hr : (r : ℝ) = b * y / (n + 1) := by rw [hy]; field_simp
  have hk : |((max 1 (min (n + 1) ⌈y⌉₊) : ℕ) : ℝ) - y| ≤ 1 := by
    have hc1 : ⌈y⌉₊ ≤ n + 1 := Nat.ceil_le.2 (by exact_mod_cast hy1)
    rw [min_eq_right hc1]
    have h1 := Nat.le_ceil y
    have h2 := Nat.ceil_lt_add_one hy0
    rcases Nat.eq_zero_or_pos ⌈y⌉₊ with h0 | h0
    · rw [h0] at h1
      have : y = 0 := le_antisymm (by simpa using h1) hy0
      simp [this]
    · rw [max_eq_right h0, abs_le]
      constructor <;> linarith
  have e : (snap hb.le n r : ℝ) - r = b / (n + 1) * (((max 1 (min (n + 1) ⌈y⌉₊) : ℕ) : ℝ) - y) := by
    have e1 : (snap hb.le n r : ℝ) - r =
        b * ((max 1 (min (n + 1) ⌈y⌉₊) : ℕ) : ℝ) / (n + 1) - b * y / (n + 1) := by rw [← hr]; rfl
    rw [e1]
    ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hk

theorem tendsto_snap (hb : 0 < b) (r : Icc (0:ℝ) b) : Tendsto (fun n => snap hb.le n r) atTop (𝓝 r) := by
  rw [tendsto_subtype_rng, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => abs_snap_sub_le hb n r) ?_
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [div_eq_mul_inv] using this.const_mul b

theorem finitelySupported_map_snap (hb : 0 < b) (n : ℕ) (χ : SignedMeasure (Icc (0:ℝ) b)) :
    FinitelySupported (χ.map (snap hb.le n)) := by
  refine ⟨(finite_range_snap hb.le n).toFinset, fun s hs => ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := (finite_range_snap hb.le n).mem_toFinset.1 hs
    exact snap_pos hb n r
  · refine le_antisymm ((VectorMeasure.variation_map_le _).trans ?_) zero_le
    rw [Measure.map_apply (measurable_snap hb.le n) (Finset.measurableSet _).compl]
    convert (measure_empty (μ := χ.variation)).le
    ext r
    simp

theorem finitelySupported_smul {χ : SignedMeasure (Icc (0:ℝ) b)} (h : FinitelySupported χ) (a : ℝ) :
    FinitelySupported (a • χ) := by
  obtain ⟨S, h1, h2⟩ := h
  exact ⟨S, h1, by rw [VectorMeasure.variation_smul]; simp [h2]⟩

theorem vint_map_snap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hb : 0 < b)
    (χ : SignedMeasure (Icc (0:ℝ) b)) {f : Icc (0:ℝ) b → E} (hf : Continuous f) :
    Tendsto (fun n => ∫ᵛ r, f r ∂<•(χ.map (snap hb.le n))) atTop (𝓝 (∫ᵛ r, f r ∂<•χ)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hm : ∀ n, AEStronglyMeasurable (fun r => f (snap hb.le n r)) χ.variation := fun n =>
    (hf.stronglyMeasurable.comp_measurable (measurable_snap hb.le n)).aestronglyMeasurable
  have he : ∀ n, ∫ᵛ r, f r ∂<•(χ.map (snap hb.le n)) = ∫ᵛ r, f (snap hb.le n r) ∂<•χ := fun n =>
    VectorMeasure.integral_map (measurable_snap hb.le n) hf.aestronglyMeasurable
      (Integrable.of_bound (hm n) C (Eventually.of_forall fun r => hC _ (mem_univ _)))
  simp_rw [he]
  exact VectorMeasure.tendsto_integral_of_dominated_convergence (fun _ => C) hm (integrable_const _)
    (fun n => Eventually.of_forall fun r => hC _ (mem_univ _))
    (Eventually.of_forall fun r => (hf.tendsto r).comp (tendsto_snap hb r))

theorem variation_map_univ_le (hb : 0 ≤ b) (n : ℕ) (χ : SignedMeasure (Icc (0:ℝ) b)) :
    (χ.map (snap hb n)).variation univ ≤ χ.variation univ := by
  refine (VectorMeasure.variation_map_le univ).trans ?_
  rw [Measure.map_apply (measurable_snap hb n) MeasurableSet.univ, preimage_univ]

/-- **The supremum over finitely supported measures** on `(0, b]` is the same, for every complex `z` in the slit disk:
the moment constraint is kept exactly, by scaling the atomic approximants. -/
theorem modulus_eq_finitelySupported (hb : 0 < b) (hb1 : b < 1) {z : ℂ} (hz : z ∈ slitDisk b) {δ B : ℝ}
    (hδ : 0 < δ) (hB : 0 ≤ B) :
    modulus b z δ B = sSup {x | ∃ χ : SignedMeasure (Icc (0:ℝ) b),
      FinitelySupported χ ∧ Admissible δ B χ ∧ x = ‖cauchyT χ z‖} := by
  have hsub : {x | ∃ χ : SignedMeasure (Icc (0:ℝ) b), FinitelySupported χ ∧ Admissible δ B χ ∧
      x = ‖cauchyT χ z‖} ⊆ {x | ∃ χ : SignedMeasure (Icc (0:ℝ) b), Admissible δ B χ ∧ x = ‖cauchyT χ z‖} :=
    fun x ⟨χ, _, h⟩ => ⟨χ, h⟩
  have hbdd := bddAbove_modulus (b := b) hz.2 δ hB
  refine le_antisymm (modulus_le hδ.le fun χ hχ => ?_)
    (csSup_le_csSup hbdd ⟨_, 0, ⟨∅, by simp, by simp⟩, admissible_zero hδ.le B, rfl⟩ hsub)
  set χn := fun n => χ.map (snap hb.le n) with hχn
  set q := fun n => Real.sqrt (∑' t, moment (χn n) t ^ 2) with hq
  have hmom : ∀ t, Tendsto (fun n => moment (χn n) t) atTop (𝓝 (moment χ t)) := fun t =>
    vint_map_snap hb χ (by fun_prop)
  have hqlim : Tendsto q atTop (𝓝 (Real.sqrt (∑' t, moment χ t ^ 2))) := by
    refine (Real.continuous_sqrt.tendsto _).comp ?_
    refine tendsto_tsum_of_dominated_convergence (bound := fun t : ℕ => (b ^ 2) ^ t * (χ.variation.real univ) ^ 2)
      ((summable_geometric_of_lt_one (by positivity) (by nlinarith)).mul_right _)
      (fun t => (hmom t).pow 2) (Eventually.of_forall fun n t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul, mul_comm 2 t, pow_mul, ← mul_pow, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_moment_le _ t hb.le).trans ?_) 2
    gcongr
    exact ENNReal.toReal_mono (measure_ne_top _ _) (variation_map_univ_le hb.le n χ)
  set a := fun n => δ / max δ (q n) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  have ha1 : ∀ n, a n ≤ 1 := fun n => div_le_one_of_le₀ (le_max_left _ _) (by positivity)
  have halim : Tendsto a atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := δ)).div ((tendsto_const_nhds (x := δ)).max hqlim) (by positivity)
    rwa [max_eq_left hχ.2.2, div_self hδ.ne'] at h
  have hms : ∀ n t, moment (a n • χn n) t = a n * moment (χn n) t := fun n t => by
    simp [moment]
  have hG : Tendsto (fun n => ‖cauchyT (a n • χn n) z‖) atTop (𝓝 ‖cauchyT χ z‖) := by
    have h1 : Tendsto (fun n => cauchyT (χn n) z) atTop (𝓝 (cauchyT χ z)) :=
      vint_map_snap hb χ (continuous_cauchyKernel hz.2)
    have h2 := (halim.smul h1).norm
    rw [one_smul] at h2
    refine h2.congr fun n => ?_
    simp [cauchyT]
  refine le_of_tendsto hG (Eventually.of_forall fun n => le_csSup (hbdd.mono hsub)
    ⟨a n • χn n, finitelySupported_smul (finitelySupported_map_snap hb n χ) _, ⟨?_, ?_, ?_⟩, rfl⟩)
  · rw [VectorMeasure.variation_smul]
    refine le_trans ?_ ((variation_map_univ_le hb.le n χ).trans hχ.1)
    have : ‖a n‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (ha0 n)]; exact ha1 n
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact mul_le_of_le_one_left zero_le (by exact_mod_cast this)
  · exact summable_moment_sq hb.le hb1 _
  · have hmax : 0 < max δ (q n) := hδ.trans_le (le_max_left _ _)
    simp_rw [hms, mul_pow]
    rw [tsum_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha0 n)]
    change δ / max δ (q n) * q n ≤ δ
    rw [div_mul_eq_mul_div, div_le_iff₀ hmax]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le

end Paper1Revision94D
