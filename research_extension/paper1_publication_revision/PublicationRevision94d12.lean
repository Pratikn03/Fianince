import PublicationRevision94d3

/-!
# Paper 1, Revision 94d12: the minimax equality in the printed proof of the duality

`lagr` is the printed `L(χ, c) = ∫ (g - p_c) dχ + δ‖c‖₂`. The inner infimum (`iInf_lagr_of_le`, `iInf_lagr_of_lt`), the
inner supremum (`isGreatest_lagr`) and `minimax`: `sup inf L = inf sup L = ω_z(δ, B)` for real `z`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Paper1Revision94D

open Paper1Revision35 (slitSet)

variable {b : ℝ}

/-- The moment sequence of `χ` as an element of `ℓ²`. -/
noncomputable def kvec (hb : 0 ≤ b) (hb1 : b < 1) (χ : SignedMeasure (Icc (0:ℝ) b)) : L2R :=
  toL2 (moment χ) (by simpa using summable_moment_sq hb hb1 χ)

theorem norm_kvec (hb : 0 ≤ b) (hb1 : b < 1) (χ : SignedMeasure (Icc (0:ℝ) b)) :
    ‖kvec hb hb1 χ‖ = Real.sqrt (∑' t, moment χ t ^ 2) := by rw [norm_eq_sqrt]; simp [kvec]

/-- `∫ p_c dχ = ∑ c_t k_t(χ)`, the inner product of `k(χ)` and `c`. -/
theorem pairingR (hb : 0 ≤ b) (hb1 : b < 1) (c : L2R) (χ : SignedMeasure (Icc (0:ℝ) b)) :
    ∫ᵛ r, tser hb hb1 c r ∂<•χ = inner ℝ (kvec hb hb1 χ) c := by
  have hs := (summable_geometric_of_lt_one hb hb1).mul_left ‖c‖
  have hmeas : ∀ t : ℕ, AEStronglyMeasurable (fun r : Icc (0:ℝ) b => c t * (r : ℝ) ^ t) χ.variation :=
    fun t => Continuous.aestronglyMeasurable (by fun_prop)
  have h : HasSum (fun t => ∫ᵛ r, c t * ((r : Icc (0:ℝ) b) : ℝ) ^ t ∂<•χ) (∫ᵛ r, tser hb hb1 c r ∂<•χ) :=
    VectorMeasure.hasSum_integral_of_dominated_convergence (fun t _ => ‖c‖ * b ^ t) hmeas
      (fun t => Eventually.of_forall fun r => norm_coefR_le c r t) (Eventually.of_forall fun _ => hs)
      (integrable_const _) (Eventually.of_forall fun r => (summable_coefR hb hb1 c r).hasSum)
  have h2 := lp.hasSum_inner (𝕜 := ℝ) (kvec hb hb1 χ) c
  refine h.unique ?_
  convert h2 using 2 with t
  have := VectorMeasure.integral_fun_smul χ (ContinuousLinearMap.lsmul ℝ ℝ).flip (c t)
    (fun r : Icc (0:ℝ) b => (r : ℝ) ^ t)
  simp only [smul_eq_mul] at this
  rw [this]
  simp [kvec, moment]

/-- The kernel `1/(z - r)` as a continuous function on `[0, b]`. -/
noncomputable def kern (z : ℝ) (hz : b < z) : C(Icc (0:ℝ) b, ℝ) :=
  ⟨fun r => 1 / (z - r), Continuous.div (by fun_prop) (by fun_prop) fun r => by
    have := r.2.2
    intro h
    linarith⟩

/-- The Lagrangian `L(χ, c) = ∫ (g - p_c) dχ + δ‖c‖₂` of the printed proof. -/
noncomputable def lagr (hb : 0 ≤ b) (hb1 : b < 1) (z δ : ℝ) (χ : SignedMeasure (Icc (0:ℝ) b)) (c : L2R) : ℝ :=
  ∫ᵛ r, (1 / (z - r) - tser hb hb1 c r) ∂<•χ + δ * ‖c‖

theorem lagr_eq (hb : 0 ≤ b) (hb1 : b < 1) {z : ℝ} (hz : b < z) (δ : ℝ) (χ : SignedMeasure (Icc (0:ℝ) b)) (c : L2R) :
    lagr hb hb1 z δ χ c = ∫ᵛ r, kern z hz r ∂<•χ - inner ℝ (kvec hb hb1 χ) c + δ * ‖c‖ := by
  rw [lagr, ← pairingR, ← VectorMeasure.integral_fun_sub (integrable_of_continuous _ (kern z hz).continuous)
    (integrable_of_continuous _ (tser hb hb1 c).continuous)]
  rfl

/-- The inner infimum is `∫ g dχ` when `‖k(χ)‖₂ ≤ δ`. -/
theorem iInf_lagr_of_le (hb : 0 ≤ b) (hb1 : b < 1) {z : ℝ} (hz : b < z) {δ : ℝ} {χ : SignedMeasure (Icc (0:ℝ) b)}
    (h : ‖kvec hb hb1 χ‖ ≤ δ) : ⨅ c : L2R, (lagr hb hb1 z δ χ c : EReal) = (∫ᵛ r, kern z hz r ∂<•χ : ℝ) := by
  refine le_antisymm ((iInf_le _ 0).trans (by rw [lagr_eq hb hb1 hz]; simp)) (le_iInf fun c => ?_)
  rw [EReal.coe_le_coe_iff, lagr_eq hb hb1 hz]
  have h1 := (Real.le_norm_self _).trans (norm_inner_le_norm (𝕜 := ℝ) (kvec hb hb1 χ) c)
  have h2 := mul_le_mul_of_nonneg_right h (norm_nonneg c)
  linarith

/-- The inner infimum is `-∞` when `‖k(χ)‖₂ > δ`. -/
theorem iInf_lagr_of_lt (hb : 0 ≤ b) (hb1 : b < 1) {z : ℝ} (hz : b < z) {δ : ℝ} (hδ : 0 ≤ δ)
    {χ : SignedMeasure (Icc (0:ℝ) b)} (h : δ < ‖kvec hb hb1 χ‖) :
    ⨅ c : L2R, (lagr hb hb1 z δ χ c : EReal) = ⊥ := by
  rw [EReal.eq_bot_iff_forall_lt]
  intro M
  set k := kvec hb hb1 χ with hk
  set G := ∫ᵛ r, kern z hz r ∂<•χ with hG
  have hk0 : 0 < ‖k‖ := hδ.trans_lt h
  have hd : 0 < ‖k‖ * (‖k‖ - δ) := mul_pos hk0 (by linarith)
  set s := (|G - M| + 1) / (‖k‖ * (‖k‖ - δ)) with hs
  have hs0 : 0 < s := by positivity
  have hval : lagr hb hb1 z δ χ (s • k) = G - (|G - M| + 1) := by
    rw [lagr_eq hb hb1 hz, ← hk, ← hG, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs0]
    have : s * (‖k‖ * (‖k‖ - δ)) = |G - M| + 1 := div_mul_cancel₀ _ hd.ne'
    linarith
  refine (iInf_le _ (s • k)).trans_lt ?_
  rw [EReal.coe_lt_coe_iff, hval]
  linarith [le_abs_self (G - M)]

/-- The inner supremum over `|χ| ≤ B` is attained and equals `B sup |g - p_c| + δ‖c‖₂`. -/
theorem isGreatest_lagr (hb : 0 ≤ b) (hb1 : b < 1) {z : ℝ} (hz : b < z) (δ : ℝ) {B : ℝ} (hB : 0 ≤ B) (c : L2R) :
    IsGreatest {x | ∃ χ : SignedMeasure (Icc (0:ℝ) b), χ.variation univ ≤ ENNReal.ofReal B ∧ x = lagr hb hb1 z δ χ c}
      (B * gapR b z c + δ * ‖c‖) := by
  have hne : Nonempty (Icc (0:ℝ) b) := ⟨⟨0, le_rfl, hb⟩⟩
  set f : C(Icc (0:ℝ) b, ℝ) := kern z hz - tser hb hb1 c with hf
  have hfv : ∀ r : Icc (0:ℝ) b, f r = 1 / (z - r) - tser hb hb1 c r := fun r => rfl
  obtain ⟨r₀, -, hr₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (f.continuous.abs).continuousOn
  have hgap : gapR b z c = |f r₀| :=
    le_antisymm (ciSup_le fun r => hr₀ (mem_univ r))
      (le_ciSup (f := fun r : Icc (0:ℝ) b => |f r|) ⟨_, by rintro _ ⟨r, rfl⟩; exact hr₀ (mem_univ r)⟩ r₀)
  constructor
  · refine ⟨VectorMeasure.dirac r₀ (B * SignType.sign (f r₀)), ?_, ?_⟩
    · rw [VectorMeasure.variation_dirac]
      simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_mul, abs_of_nonneg hB]
      refine mul_le_of_le_one_right hB ?_
      rcases SignType.sign (f r₀) with _ | _ | _ <;> simp
    · rw [lagr, VectorMeasure.integral_dirac, hgap]
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← hfv, mul_assoc, sign_mul_self]
  · rintro _ ⟨χ, hχ, rfl⟩
    rw [lagr]
    have h1 := norm_vint_le χ (C := gapR b z c) (f := fun r => f r) (gapR_nonneg b z c)
      (fun r => by rw [hgap, Real.norm_eq_abs]; exact hr₀ (mem_univ r))
    have h2 := mul_le_mul_of_nonneg_left (variation_real_le hB hχ) (gapR_nonneg b z c)
    have h3 := (Real.le_norm_self _).trans h1
    have e : ∫ᵛ r, f r ∂<•χ = ∫ᵛ r, (1 / (z - r) - tser hb hb1 c r) ∂<•χ := rfl
    rw [e] at h3
    linarith

/-- **The minimax equality of the printed proof**: over `{|χ| ≤ B}` and `ℓ²`, `sup_χ inf_c L = inf_c sup_χ L`, and the
common value is `ω_z(δ, B)`. Lean gets it from the extension theorem of Hahn and Banach and the Riesz representation
theorem, not from Sion's theorem. -/
theorem minimax (hb : 0 ≤ b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) :
    (⨆ χ : {χ : SignedMeasure (Icc (0:ℝ) b) // χ.variation univ ≤ ENNReal.ofReal B},
        ⨅ c : L2R, (lagr hb hb1 z δ χ c : EReal)) = (modulus b z δ B : EReal) ∧
      (⨅ c : L2R, ⨆ χ : {χ : SignedMeasure (Icc (0:ℝ) b) // χ.variation univ ≤ ENNReal.ofReal B},
        (lagr hb hb1 z δ χ c : EReal)) = (modulus b z δ B : EReal) := by
  have hle := iSup_iInf_le_iInf_iSup
    (fun (χ : {χ : SignedMeasure (Icc (0:ℝ) b) // χ.variation univ ≤ ENNReal.ofReal B}) (c : L2R) =>
      (lagr hb hb1 z δ χ c : EReal))
  have hhi : (⨅ c : L2R, ⨆ χ : {χ : SignedMeasure (Icc (0:ℝ) b) // χ.variation univ ≤ ENNReal.ofReal B},
      (lagr hb hb1 z δ χ c : EReal)) ≤ (modulus b z δ B : EReal) := by
    rw [duality_real hb hb1 hz hδ hB]
    refine EReal.le_of_forall_lt_iff_le.1 fun M hM => ?_
    rw [EReal.coe_lt_coe_iff] at hM
    obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt hM
    refine (iInf_le _ c).trans (iSup_le fun χ => ?_)
    rw [EReal.coe_le_coe_iff]
    have := (isGreatest_lagr hb hb1 hz.1 δ hB c).2 ⟨χ.1, χ.2, rfl⟩
    linarith
  have hlo : (modulus b z δ B : EReal) ≤
      ⨆ χ : {χ : SignedMeasure (Icc (0:ℝ) b) // χ.variation univ ≤ ENNReal.ofReal B},
        ⨅ c : L2R, (lagr hb hb1 z δ χ c : EReal) := by
    have hf : kern z hz.1 ≠ 0 := fun h => by
      have := DFunLike.congr_fun h (⟨0, le_rfl, hb⟩ : Icc (0:ℝ) b)
      have h2 : 1 / (z - 0) = (0:ℝ) := this
      rw [sub_zero, one_div, inv_eq_zero] at h2
      linarith [hz.1]
    obtain ⟨χ, hχ, hval⟩ := exists_admissible hb hb1 hδ hB (kern z hz.1) hf
    refine le_trans ?_ (le_iSup _ ⟨χ, hχ.1⟩)
    rw [iInf_lagr_of_le hb hb1 hz.1 (by rw [norm_kvec]; exact hχ.2.2), EReal.coe_le_coe_iff, hval,
      duality_real hb hb1 hz hδ hB]
    refine le_csInf (costSet_nonempty hb hb1 δ B _) ?_
    rintro _ ⟨c, s, hs, h1, h2, rfl⟩
    refine (ciInf_le (bddBelow_critR (b := b) z hδ hB) c).trans ?_
    have hne' : Nonempty (Icc (0:ℝ) b) := ⟨⟨0, le_rfl, hb⟩⟩
    have hgap : gapR b z c ≤ s := by
      refine ciSup_le fun r => abs_le.2 ⟨?_, h1 r⟩
      have := h2 r
      simp only [ContinuousMap.coe_neg, Pi.neg_apply] at this
      have e : tser hb hb1 c r = ∑' t, c t * (r : ℝ) ^ t := rfl
      have e2 : kern z hz.1 r = 1 / (z - r) := rfl
      linarith
    have := mul_le_mul_of_nonneg_left hgap hB
    linarith
  exact ⟨le_antisymm (hle.trans hhi) hlo, le_antisymm hhi (hlo.trans hle)⟩

end Paper1Revision94D
