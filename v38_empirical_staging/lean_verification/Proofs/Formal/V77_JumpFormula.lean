import Proofs.Formal.MF_NettingAtom

/-!
# thm:gab_jump and cor:gab_cases: one deadband formula for netting and merging

`φ` is a convex fee, `rd φ`, `ld φ` its one-sided derivatives, `J φ = rd φ - ld φ` its slope jump and
`charge μ φ u s w = E[φ(u + w s) - φ(u)]`.  The only integrability hypothesis is the printed one:
the fee increments at `w = δ` and `w = -δ` are integrable, for one `δ > 0` (structure `Setup`).

* thm:gab_jump (all in namespace `Setup`): `charge_integrable`, `charge_convex`, `right_deriv`, `left_deriv`, `subdiff`,
  `halfWidth_eq`, `deadband_zero_iff`; all in one statement: `gab_jump`.
* cor:gab_cases (i): `Setup.abs`, `J_abs`, `netting_subdiff`, `netting_halfWidth`,
  `netting_atomless`.
* (ii): `kinks_countable`, `jump_null_of_atomless`, `merging`, `merging_indep`, `sign_pair`,
  `atomless_single_kink`.
* (iii): `indep_deadband`, `indep_share`, `share_abs`, `share_exceeds_one`.
* (iv): `effective_kink_suff`, `effective_kink_nec`.

Differences from print.
* `μ` may be any measure in gab_jump (print: a probability).  `φ ≥ 0` and `φ 0 = 0` are not used.
* The subdifferential is the set of `c` with `c w ≤ C(w)` for every `w` at which the increment is
  integrable.  Where it is not integrable `C(w) = +∞` (`charge_lower` is an integrable lower bound
  for the increment), so this is the printed set.
* In (iv) "locked at the margin" is `g ≤ C'₊(0)`, the form used in the printed proof.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set MFNettingAtom

namespace V77Jump

/-! ## One-sided slopes of a convex fee -/

/-- Right derivative of the fee. -/
noncomputable def rd (φ : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin φ (Ioi x) x

/-- Left derivative of the fee. -/
noncomputable def ld (φ : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin φ (Iio x) x

/-- Slope jump. -/
noncomputable def J (φ : ℝ → ℝ) (x : ℝ) : ℝ := rd φ x - ld φ x

variable {φ : ℝ → ℝ}

lemma hasDeriv_rd (h : ConvexOn ℝ univ φ) (x : ℝ) : HasDerivWithinAt φ (rd φ x) (Ioi x) x :=
  h.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

lemma hasDeriv_ld (h : ConvexOn ℝ univ φ) (x : ℝ) : HasDerivWithinAt φ (ld φ x) (Iio x) x :=
  h.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)

lemma ld_le_rd (h : ConvexOn ℝ univ φ) (x : ℝ) : ld φ x ≤ rd φ x :=
  h.leftDeriv_le_rightDeriv_of_mem_interior (by simp)

lemma J_nonneg (h : ConvexOn ℝ univ φ) (x : ℝ) : 0 ≤ J φ x := sub_nonneg.2 (ld_le_rd h x)

lemma rd_mono (h : ConvexOn ℝ univ φ) : Monotone (rd φ) := fun x y hxy =>
  h.monotoneOn_rightDeriv (by simp) (by simp) hxy

lemma ld_mono (h : ConvexOn ℝ univ φ) : Monotone (ld φ) := fun x y hxy =>
  h.monotoneOn_leftDeriv (by simp) (by simp) hxy

lemma sub_right (h : ConvexOn ℝ univ φ) {x y : ℝ} (hxy : x ≤ y) :
    rd φ x * (y - x) ≤ φ y - φ x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have := h.rightDeriv_le_slope_of_mem_interior (x := x) (y := y) (by simp) (mem_univ _) hlt
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at this
    exact this

lemma sub_left (h : ConvexOn ℝ univ φ) {x y : ℝ} (hxy : y ≤ x) :
    ld φ x * (y - x) ≤ φ y - φ x := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · have := h.slope_le_leftDeriv_of_mem_interior (x := y) (y := x) (mem_univ _) (by simp) hlt
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at this
    unfold ld; linarith

lemma rd_le_ld (h : ConvexOn ℝ univ φ) {x y : ℝ} (hxy : x < y) : rd φ x ≤ ld φ y := by
  have h1 := sub_right h hxy.le
  have h2 := sub_left h hxy.le
  have : 0 < y - x := sub_pos.2 hxy
  by_contra hlt; push Not at hlt
  nlinarith

/-- A convex function has at most countably many kinks. -/
theorem kinks_countable (h : ConvexOn ℝ univ φ) : {x | 0 < J φ x}.Countable := by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun x => Ioo (ld φ x) (rd φ x)) ?_
    (fun _ _ => isOpen_Ioo) (fun x hx => nonempty_Ioo.2 (sub_pos.1 hx))
  intro x _ y _ hne
  show Disjoint (Ioo _ _) (Ioo _ _)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Set.disjoint_left.2 fun z hz hz' => absurd (rd_le_ld h hlt) (by
      have := hz.2; have := hz'.1; simp only [not_le]; linarith)
  · exact Set.disjoint_left.2 fun z hz hz' => absurd (rd_le_ld h hlt) (by
      have := hz'.2; have := hz.1; simp only [not_le]; linarith)

/-! ## The charge -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u s : Ω → ℝ} {δ : ℝ}

/-- Fee increment in one state. -/
def incr (φ : ℝ → ℝ) (u s : Ω → ℝ) (w : ℝ) (ω : Ω) : ℝ := φ (u ω + w * s ω) - φ (u ω)

/-- `C(w) = E[φ(u₀ + w s) - φ(u₀)]`. -/
noncomputable def charge (μ : Measure Ω) (φ : ℝ → ℝ) (u s : Ω → ℝ) (w : ℝ) : ℝ :=
  ∫ ω, incr φ u s w ω ∂μ

/-- `φ'₊(u) s₊ - φ'₋(u) s₋`. -/
noncomputable def dR (φ : ℝ → ℝ) (u s : ℝ) : ℝ := rd φ u * max s 0 - ld φ u * max (-s) 0

/-- `φ'₋(u) s₊ - φ'₊(u) s₋`. -/
noncomputable def dL (φ : ℝ → ℝ) (u s : ℝ) : ℝ := ld φ u * max s 0 - rd φ u * max (-s) 0

lemma dR_sub_dL (φ : ℝ → ℝ) (u s : ℝ) : dR φ u s - dL φ u s = J φ u * |s| := by
  unfold dR dL J
  rcases le_total 0 s with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring

lemma dR_add_dL (φ : ℝ → ℝ) (u s : ℝ) : dR φ u s + dL φ u s = (rd φ u + ld φ u) * s := by
  unfold dR dL
  rcases le_total 0 s with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

/-- The hypotheses of thm:gab_jump; `int_pos`, `int_neg` are eq:gab_int. -/
structure Setup (μ : Measure Ω) (φ : ℝ → ℝ) (u s : Ω → ℝ) (δ : ℝ) : Prop where
  convex : ConvexOn ℝ univ φ
  meas_u : AEMeasurable u μ
  meas_s : AEMeasurable s μ
  pos : 0 < δ
  int_pos : Integrable (incr φ u s δ) μ
  int_neg : Integrable (incr φ u s (-δ)) μ

lemma incr_meas (h : ConvexOn ℝ univ φ) (hu : AEMeasurable u μ) (hs : AEMeasurable s μ) (w : ℝ) :
    AEStronglyMeasurable (incr φ u s w) μ := by
  have hc : Continuous φ := continuousOn_univ.1 (h.continuousOn isOpen_univ)
  exact ((hc.measurable.comp_aemeasurable (hu.add (hs.const_mul w))).sub
    (hc.measurable.comp_aemeasurable hu)).aestronglyMeasurable

omit [MeasurableSpace Ω] in
lemma incr_conv (h : ConvexOn ℝ univ φ) (ω : Ω) : ConvexOn ℝ univ fun w => incr φ u s w ω := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have := h.2 (mem_univ (u ω + x * s ω)) (mem_univ (u ω + y * s ω)) ha hb hab
  simp only [smul_eq_mul, incr] at this ⊢
  have e : a * (u ω + x * s ω) + b * (u ω + y * s ω) = u ω + (a * x + b * y) * s ω := by
    linear_combination (u ω) * hab
  rw [e] at this
  linear_combination this + (φ (u ω)) * hab

omit [MeasurableSpace Ω] in
lemma incr_zero (ω : Ω) : incr φ u s 0 ω = 0 := by simp [incr]

omit [MeasurableSpace Ω] in
/-- Lower bound for `w ≥ 0`. -/
lemma right_le (h : ConvexOn ℝ univ φ) (ω : Ω) {w : ℝ} (hw : 0 ≤ w) :
    w * dR φ (u ω) (s ω) ≤ incr φ u s w ω := by
  unfold dR incr
  rcases le_total 0 (s ω) with hs | hs
  · have := sub_right h (x := u ω) (y := u ω + w * s ω) (by nlinarith [mul_nonneg hw hs])
    rw [max_eq_left hs, max_eq_right (by linarith)]; linarith
  · have := sub_left h (x := u ω) (y := u ω + w * s ω) (by nlinarith [mul_nonneg hw (neg_nonneg.2 hs)])
    rw [max_eq_right hs, max_eq_left (by linarith)]; linarith

omit [MeasurableSpace Ω] in
/-- Lower bound for `w ≤ 0`. -/
lemma left_le (h : ConvexOn ℝ univ φ) (ω : Ω) {w : ℝ} (hw : w ≤ 0) :
    w * dL φ (u ω) (s ω) ≤ incr φ u s w ω := by
  have := right_le (u := u) (s := fun ω => -s ω) h ω (neg_nonneg.2 hw)
  have e : dR φ (u ω) (-s ω) = -dL φ (u ω) (s ω) := by unfold dR dL; rw [neg_neg]; ring
  have e2 : incr φ u (fun ω => -s ω) (-w) ω = incr φ u s w ω := by simp [incr]
  rw [e, e2] at this; linarith

omit [MeasurableSpace Ω] in
/-- Difference quotients are bounded by the two end quotients. -/
lemma incr_abs (h : ConvexOn ℝ univ φ) (hδ : 0 < δ) (ω : Ω) {w : ℝ} (hw : |w| ≤ δ) :
    |incr φ u s w ω| ≤ |w| * ((|incr φ u s δ ω| + |incr φ u s (-δ) ω|) / δ) := by
  have hc := incr_conv (u := u) (s := s) h ω
  -- upper bound along the ray, for both directions
  have key : ∀ d : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, incr φ u s (t * d) ω ≤ t * incr φ u s d ω ∧
      -(t * incr φ u s (-d) ω) ≤ incr φ u s (t * d) ω := by
    intro d t ht
    have h1 := hc.2 (mem_univ d) (mem_univ 0) ht.1 (sub_nonneg.2 ht.2) (by ring)
    have h2 := hc.2 (mem_univ (-d)) (mem_univ 0) ht.1 (sub_nonneg.2 ht.2) (by ring)
    have h3 := hc.2 (mem_univ (t * d)) (mem_univ (-(t * d))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, incr_zero, mul_zero, add_zero] at h1 h2 h3
    have e1 : t * -d = -(t * d) := by ring
    have e2 : 1 / 2 * (t * d) + 1 / 2 * -(t * d) = 0 := by ring
    rw [e1] at h2; rw [e2, incr_zero] at h3
    exact ⟨h1, by linarith⟩
  set A := |incr φ u s δ ω|
  set B := |incr φ u s (-δ) ω|
  have hA := le_abs_self (incr φ u s δ ω)
  have hB := le_abs_self (incr φ u s (-δ) ω)
  have hA0 : 0 ≤ A := abs_nonneg _
  have hB0 : 0 ≤ B := abs_nonneg _
  have ht : |w| / δ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hδ).2 hw⟩
  have e : |w| * ((A + B) / δ) = |w| / δ * A + |w| / δ * B := by ring
  rw [e]
  have m1 := mul_le_mul_of_nonneg_left hA ht.1
  have m2 := mul_le_mul_of_nonneg_left hB ht.1
  have p1 := mul_nonneg ht.1 hA0
  have p2 := mul_nonneg ht.1 hB0
  rcases le_total 0 w with h0 | h0
  · have k := key δ _ ht
    have ew : |w| / δ * δ = w := by rw [abs_of_nonneg h0]; field_simp
    rw [ew] at k
    rw [abs_le]; constructor <;> linarith [k.1, k.2]
  · have k := key (-δ) _ ht
    have ew : |w| / δ * -δ = w := by rw [abs_of_nonpos h0]; field_simp
    rw [ew, neg_neg] at k
    rw [abs_le]; constructor <;> linarith [k.1, k.2]

lemma quot_right (h : ConvexOn ℝ univ φ) (a b : ℝ) :
    Tendsto (fun w => (φ (a + w * b) - φ a) / w) (𝓝[>] 0) (𝓝 (dR φ a b)) := by
  have main : ∀ {S : Set ℝ} {D : ℝ}, HasDerivWithinAt φ D S a →
      MapsTo (fun w : ℝ => a + w * b) (Ioi 0) S →
      Tendsto (fun w => (φ (a + w * b) - φ a) / w) (𝓝[>] 0) (𝓝 (D * b)) := by
    intro S D hD hm
    have h1 : HasDerivWithinAt (fun w : ℝ => a + w * b) b (Ioi 0) 0 := by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).mul_const b).const_add a
    have h2 := HasDerivWithinAt.comp (0 : ℝ) (h₂ := φ) (h := fun w : ℝ => a + w * b)
      (by simpa using hD) h1 hm
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h2
    refine h2.congr fun w => ?_
    rw [slope_def_field]; simp
  unfold dR
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have := main (hasDeriv_ld h a) (fun w (hw : 0 < w) => by
      show a + w * b < a; nlinarith [mul_pos hw (neg_pos.2 hb)])
    rw [max_eq_right hb.le, max_eq_left (by linarith)]
    convert this using 2; ring
  · simp
  · have := main (hasDeriv_rd h a) (fun w (hw : 0 < w) => by
      show a < a + w * b; nlinarith [mul_pos hw hb])
    rw [max_eq_left hb.le, max_eq_right (by linarith)]
    convert this using 2; ring

lemma quot_left (h : ConvexOn ℝ univ φ) (a b : ℝ) :
    Tendsto (fun w => (φ (a + w * b) - φ a) / w) (𝓝[<] 0) (𝓝 (dL φ a b)) := by
  have hn : Tendsto (fun w : ℝ => -w) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
  have := ((quot_right h a (-b)).comp hn).neg
  have e : -dR φ a (-b) = dL φ a b := by unfold dR dL; rw [neg_neg]; ring
  rw [e] at this
  refine this.congr fun w => ?_
  simp [div_neg]

namespace Setup
variable (S : Setup μ φ u s δ)
include S

/-- `C` is finite on `[-δ, δ]`. -/
theorem charge_integrable {w : ℝ} (hw : |w| ≤ δ) : Integrable (incr φ u s w) μ := by
  refine (((S.int_pos.abs.add S.int_neg.abs).div_const δ).const_mul |w|).mono'
    (incr_meas S.convex S.meas_u S.meas_s w) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]; exact incr_abs S.convex S.pos ω hw

/-- `C` is convex on `[-δ, δ]`. -/
theorem charge_convex : ConvexOn ℝ (Icc (-δ) δ) (charge μ φ u s) := by
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have hz := convex_Icc (-δ) δ hx hy ha hb hab
  simp only [smul_eq_mul, charge] at hz ⊢
  have ix := S.charge_integrable (abs_le.2 hx)
  have iy := S.charge_integrable (abs_le.2 hy)
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (ix.const_mul a) (iy.const_mul b)]
  exact integral_mono (S.charge_integrable (abs_le.2 hz)) ((ix.const_mul a).add (iy.const_mul b))
    fun ω => (incr_conv S.convex ω).2 (mem_univ _) (mem_univ _) ha hb hab

lemma meas_dR : AEStronglyMeasurable (fun ω => dR φ (u ω) (s ω)) μ :=
  ((((rd_mono S.convex).measurable.comp_aemeasurable S.meas_u).mul
    (S.meas_s.max aemeasurable_const)).sub
    (((ld_mono S.convex).measurable.comp_aemeasurable S.meas_u).mul
    (S.meas_s.neg.max aemeasurable_const))).aestronglyMeasurable

lemma meas_dL : AEStronglyMeasurable (fun ω => dL φ (u ω) (s ω)) μ :=
  ((((ld_mono S.convex).measurable.comp_aemeasurable S.meas_u).mul
    (S.meas_s.max aemeasurable_const)).sub
    (((rd_mono S.convex).measurable.comp_aemeasurable S.meas_u).mul
    (S.meas_s.neg.max aemeasurable_const))).aestronglyMeasurable

lemma d_bounds (ω : Ω) : -(incr φ u s (-δ) ω) / δ ≤ dL φ (u ω) (s ω) ∧
    dL φ (u ω) (s ω) ≤ dR φ (u ω) (s ω) ∧ dR φ (u ω) (s ω) ≤ incr φ u s δ ω / δ := by
  have h1 := right_le (u := u) (s := s) S.convex ω S.pos.le
  have h2 := left_le (u := u) (s := s) S.convex ω (neg_nonpos.2 S.pos.le)
  refine ⟨by rw [div_le_iff₀ S.pos]; linarith, ?_, by rw [le_div_iff₀ S.pos]; linarith⟩
  have := dR_sub_dL φ (u ω) (s ω)
  nlinarith [mul_nonneg (J_nonneg S.convex (u ω)) (abs_nonneg (s ω))]

lemma d_abs {x : ℝ} {ω : Ω} (h1 : dL φ (u ω) (s ω) ≤ x) (h2 : x ≤ dR φ (u ω) (s ω)) :
    ‖x‖ ≤ (|incr φ u s δ ω| + |incr φ u s (-δ) ω|) / δ := by
  obtain ⟨a, -, c⟩ := S.d_bounds ω
  rw [div_le_iff₀ S.pos] at a
  rw [le_div_iff₀ S.pos] at c
  rw [Real.norm_eq_abs, le_div_iff₀ S.pos, ← abs_of_pos S.pos, ← abs_mul, abs_of_pos S.pos, abs_le]
  have hA := le_abs_self (incr φ u s δ ω)
  have hB := le_abs_self (incr φ u s (-δ) ω)
  have hA0 := abs_nonneg (incr φ u s δ ω)
  have hB0 := abs_nonneg (incr φ u s (-δ) ω)
  have m1 := mul_le_mul_of_nonneg_right h1 S.pos.le
  have m2 := mul_le_mul_of_nonneg_right h2 S.pos.le
  constructor <;> linarith

lemma dom_int : Integrable (fun ω => (|incr φ u s δ ω| + |incr φ u s (-δ) ω|) / δ) μ :=
  (S.int_pos.abs.add S.int_neg.abs).div_const δ

theorem dR_integrable : Integrable (fun ω => dR φ (u ω) (s ω)) μ :=
  S.dom_int.mono' S.meas_dR (Eventually.of_forall fun ω => S.d_abs (S.d_bounds ω).2.1 le_rfl)

theorem dL_integrable : Integrable (fun ω => dL φ (u ω) (s ω)) μ :=
  S.dom_int.mono' S.meas_dL (Eventually.of_forall fun ω => S.d_abs le_rfl (S.d_bounds ω).2.1)

theorem jump_integrable : Integrable (fun ω => J φ (u ω) * |s ω|) μ :=
  (S.dR_integrable.sub S.dL_integrable).congr (Eventually.of_forall fun _ => dR_sub_dL _ _ _)

theorem mean_integrable : Integrable (fun ω => (rd φ (u ω) + ld φ (u ω)) / 2 * s ω) μ :=
  ((S.dR_integrable.add S.dL_integrable).div_const 2).congr (Eventually.of_forall fun ω => by
    show (dR φ (u ω) (s ω) + dL φ (u ω) (s ω)) / 2 = _
    rw [dR_add_dL]; ring)

lemma quot_tendsto {l : Filter ℝ} [l.IsCountablyGenerated] {F : Ω → ℝ} (hl : l ≤ 𝓝 0)
    (hne : ∀ᶠ w in l, w ≠ 0)
    (hF : ∀ ω, Tendsto (fun w => (φ (u ω + w * s ω) - φ (u ω)) / w) l (𝓝 (F ω))) :
    Tendsto (fun w => (charge μ φ u s w - charge μ φ u s 0) / w) l (𝓝 (∫ ω, F ω ∂μ)) := by
  have hsm : ∀ᶠ w in l, |w| ≤ δ := by
    have h : Tendsto (fun w : ℝ => |w|) l (𝓝 0) := by
      simpa using ((continuous_abs (G := ℝ)).tendsto 0).mono_left hl
    filter_upwards [h.eventually (gt_mem_nhds S.pos)] with w hw using hw.le
  have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := l)
    (F := fun w ω => incr φ u s w ω / w) (f := F) _
    (Eventually.of_forall fun w =>
      by simpa [div_eq_mul_inv] using
        (incr_meas S.convex S.meas_u S.meas_s w).mul_const w⁻¹) ?_ S.dom_int
    (Eventually.of_forall hF)
  · refine this.congr fun w => ?_
    rw [integral_div]; simp [charge, incr_zero]
  · filter_upwards [hsm, hne] with w hw h0
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 h0), mul_comm]
    exact incr_abs S.convex S.pos ω hw

/-- `C'₊(0) = E[φ'₊(u₀) s₊ - φ'₋(u₀) s₋]`. -/
theorem right_deriv :
    HasDerivWithinAt (charge μ φ u s) (∫ ω, dR φ (u ω) (s ω) ∂μ) (Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine (S.quot_tendsto nhdsWithin_le_nhds ?_ fun ω => quot_right S.convex _ _).congr fun w => ?_
  · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w) using hw.ne'
  · rw [slope_def_field, sub_zero]

/-- `C'₋(0) = E[φ'₋(u₀) s₊ - φ'₊(u₀) s₋]`. -/
theorem left_deriv :
    HasDerivWithinAt (charge μ φ u s) (∫ ω, dL φ (u ω) (s ω) ∂μ) (Iio 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine (S.quot_tendsto nhdsWithin_le_nhds ?_ fun ω => quot_left S.convex _ _).congr fun w => ?_
  · filter_upwards [self_mem_nhdsWithin] with w (hw : w < 0) using hw.ne
  · rw [slope_def_field, sub_zero]

/-- An integrable lower bound for the increment at every `w`; so `C(w)` is a number or `+∞`. -/
theorem charge_lower (w : ℝ) : ∃ G : Ω → ℝ, Integrable G μ ∧ ∀ ω, G ω ≤ incr φ u s w ω := by
  rcases le_total 0 w with h | h
  · exact ⟨_, S.dR_integrable.const_mul w, fun ω => right_le S.convex ω h⟩
  · exact ⟨_, S.dL_integrable.const_mul w, fun ω => left_le S.convex ω h⟩

/-- **The subdifferential at `0`.**  It is the same set whether the subgradient inequality is asked
on `[-δ, δ]` or wherever `C` is finite. -/
theorem subdiff (c : ℝ) :
    ((∀ w, Integrable (incr φ u s w) μ → c * w ≤ charge μ φ u s w) ↔
      c ∈ Icc (∫ ω, dL φ (u ω) (s ω) ∂μ) (∫ ω, dR φ (u ω) (s ω) ∂μ)) ∧
    ((∀ w ∈ Icc (-δ) δ, c * w ≤ charge μ φ u s w) ↔
      c ∈ Icc (∫ ω, dL φ (u ω) (s ω) ∂μ) (∫ ω, dR φ (u ω) (s ω) ∂μ)) := by
  have hz : charge μ φ u s 0 = 0 := by simp [charge, incr_zero]
  have back : c ∈ Icc (∫ ω, dL φ (u ω) (s ω) ∂μ) (∫ ω, dR φ (u ω) (s ω) ∂μ) →
      ∀ w, Integrable (incr φ u s w) μ → c * w ≤ charge μ φ u s w := by
    intro hc w hw
    rcases le_total 0 w with h | h
    · have := integral_mono (S.dR_integrable.const_mul w) hw fun ω => right_le S.convex ω h
      rw [integral_const_mul] at this
      exact (by nlinarith [mul_le_mul_of_nonneg_left hc.2 h] : c * w ≤ _).trans this
    · have := integral_mono (S.dL_integrable.const_mul w) hw fun ω => left_le S.convex ω h
      rw [integral_const_mul] at this
      exact (by nlinarith [mul_le_mul_of_nonpos_left hc.1 h] : c * w ≤ _).trans this
  have forw : (∀ w ∈ Icc (-δ) δ, c * w ≤ charge μ φ u s w) →
      c ∈ Icc (∫ ω, dL φ (u ω) (s ω) ∂μ) (∫ ω, dR φ (u ω) (s ω) ∂μ) := by
    intro h
    have hr := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 S.right_deriv
    have hl := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 S.left_deriv
    constructor
    · refine le_of_tendsto hl ?_
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 S.pos)] with w hw
      rw [slope_def_field, hz, sub_zero, sub_zero, div_le_iff_of_neg hw.2]
      exact h w ⟨hw.1.le, hw.2.le.trans S.pos.le⟩
    · refine ge_of_tendsto hr ?_
      filter_upwards [Ioo_mem_nhdsGT S.pos] with w hw
      rw [slope_def_field, hz, sub_zero, sub_zero, le_div_iff₀ hw.1]
      exact h w ⟨by linarith [hw.1, S.pos], hw.2.le⟩
  exact ⟨⟨fun h => forw fun w hw => h w (S.charge_integrable (abs_le.2 hw)), back⟩,
    forw, fun hc w hw => back hc w (S.charge_integrable (abs_le.2 hw))⟩

lemma right_eq : ∫ ω, dR φ (u ω) (s ω) ∂μ =
    ∫ ω, (rd φ (u ω) + ld φ (u ω)) / 2 * s ω ∂μ + 1 / 2 * ∫ ω, J φ (u ω) * |s ω| ∂μ := by
  rw [← integral_const_mul, ← integral_add S.mean_integrable (S.jump_integrable.const_mul _)]
  congr 1; funext ω
  linear_combination (1 / 2) * dR_sub_dL φ (u ω) (s ω) + (1 / 2) * dR_add_dL φ (u ω) (s ω)

lemma left_eq : ∫ ω, dL φ (u ω) (s ω) ∂μ =
    ∫ ω, (rd φ (u ω) + ld φ (u ω)) / 2 * s ω ∂μ - 1 / 2 * ∫ ω, J φ (u ω) * |s ω| ∂μ := by
  rw [← integral_const_mul, ← integral_sub S.mean_integrable (S.jump_integrable.const_mul _)]
  congr 1; funext ω
  linear_combination -(1 / 2) * dR_sub_dL φ (u ω) (s ω) + (1 / 2) * dR_add_dL φ (u ω) (s ω)

/-- The deadband (half the gap between the one-sided derivatives) is `½ E[J(u₀)|s|]`. -/
theorem halfWidth_eq :
    halfWidth (charge μ φ u s) = 1 / 2 * ∫ ω, J φ (u ω) * |s ω| ∂μ := by
  unfold halfWidth rightDeriv leftDeriv
  rw [S.right_deriv.derivWithin (uniqueDiffWithinAt_Ioi _),
    S.left_deriv.derivWithin (uniqueDiffWithinAt_Iio _), S.right_eq, S.left_eq]
  ring

/-- The deadband is zero iff `P(J(u₀) > 0, s ≠ 0) = 0`. -/
theorem deadband_zero_iff :
    1 / 2 * ∫ ω, J φ (u ω) * |s ω| ∂μ = 0 ↔ μ {ω | 0 < J φ (u ω) ∧ s ω ≠ 0} = 0 := by
  have h0 : ∀ ω, 0 ≤ J φ (u ω) * |s ω| := fun ω =>
    mul_nonneg (J_nonneg S.convex _) (abs_nonneg _)
  have e : (0 = ∫ ω, J φ (u ω) * |s ω| ∂μ) ↔ ∀ᵐ ω ∂μ, J φ (u ω) * |s ω| = 0 := by
    rw [eq_comm, integral_eq_zero_iff_of_nonneg h0 S.jump_integrable]; rfl
  rw [mul_eq_zero_iff_left (by norm_num), eq_comm, e, ae_iff]
  have : {ω | ¬J φ (u ω) * |s ω| = 0} = {ω | 0 < J φ (u ω) ∧ s ω ≠ 0} := by
    ext ω
    have := J_nonneg S.convex (u ω)
    simp only [mem_ofPred_eq, mul_eq_zero, abs_eq_zero, not_or]
    exact ⟨fun h => ⟨lt_of_le_of_ne this (Ne.symm h.1), h.2⟩, fun h => ⟨h.1.ne', h.2⟩⟩
  rw [this]

/-- **thm:gab_jump.** -/
theorem gab_jump :
    (∀ w, |w| ≤ δ → Integrable (incr φ u s w) μ) ∧
    ConvexOn ℝ (Icc (-δ) δ) (charge μ φ u s) ∧
    Integrable (fun ω => J φ (u ω) * |s ω|) μ ∧
    Integrable (fun ω => (rd φ (u ω) + ld φ (u ω)) / 2 * s ω) μ ∧
    HasDerivWithinAt (charge μ φ u s) (∫ ω, dR φ (u ω) (s ω) ∂μ) (Ioi 0) 0 ∧
    HasDerivWithinAt (charge μ φ u s) (∫ ω, dL φ (u ω) (s ω) ∂μ) (Iio 0) 0 ∧
    {c | ∀ w, Integrable (incr φ u s w) μ → c * w ≤ charge μ φ u s w} =
      (fun v => ∫ ω, (rd φ (u ω) + ld φ (u ω)) / 2 * s ω ∂μ +
        1 / 2 * (∫ ω, J φ (u ω) * |s ω| ∂μ) * v) '' Icc (-1) 1 ∧
    halfWidth (charge μ φ u s) = 1 / 2 * ∫ ω, J φ (u ω) * |s ω| ∂μ ∧
    (halfWidth (charge μ φ u s) = 0 ↔ μ {ω | 0 < J φ (u ω) ∧ s ω ≠ 0} = 0) := by
  refine ⟨fun _ => S.charge_integrable, S.charge_convex, S.jump_integrable, S.mean_integrable,
    S.right_deriv, S.left_deriv, ?_, S.halfWidth_eq, by rw [S.halfWidth_eq, S.deadband_zero_iff]⟩
  have hh : 0 ≤ 1 / 2 * ∫ ω, J φ (u ω) * |s ω| ∂μ := mul_nonneg (by norm_num)
    (integral_nonneg fun ω => mul_nonneg (J_nonneg S.convex _) (abs_nonneg _))
  have hs : {c | ∀ w, Integrable (incr φ u s w) μ → c * w ≤ charge μ φ u s w} =
      Icc (∫ ω, dL φ (u ω) (s ω) ∂μ) (∫ ω, dR φ (u ω) (s ω) ∂μ) := by
    ext c; exact (S.subdiff c).1
  rw [hs, S.right_eq, S.left_eq]
  set m := ∫ ω, (rd φ (u ω) + ld φ (u ω)) / 2 * s ω ∂μ
  set h := 1 / 2 * ∫ ω, J φ (u ω) * |s ω| ∂μ
  ext c
  constructor
  · rintro ⟨h1, h2⟩
    rcases hh.eq_or_lt with h0 | h0
    · exact ⟨0, by norm_num, by show m + h * 0 = c; linarith⟩
    · refine ⟨(c - m) / h, ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ h0]; linarith
      · rw [div_le_iff₀ h0]; linarith
      · show m + h * ((c - m) / h) = c
        rw [mul_div_cancel₀ _ h0.ne']; ring
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    show m - h ≤ m + h * v ∧ m + h * v ≤ m + h
    constructor <;> nlinarith

/-! ## cor:gab_cases (ii): merging -/

/-- If `J(u₀) = 0` a.s. the charge is differentiable at `0` with derivative `E[φ'(u₀) s]`. -/
theorem merging (hJ : μ {ω | 0 < J φ (u ω)} = 0) :
    HasDerivAt (charge μ φ u s) (∫ ω, rd φ (u ω) * s ω ∂μ) 0 ∧
      halfWidth (charge μ φ u s) = 0 := by
  have hae : ∀ᵐ ω ∂μ, J φ (u ω) = 0 := by
    have : ∀ᵐ ω ∂μ, ¬ 0 < J φ (u ω) := by rw [ae_iff]; simpa using hJ
    filter_upwards [this] with ω h using le_antisymm (not_lt.1 h) (J_nonneg S.convex _)
  have e1 : ∫ ω, dR φ (u ω) (s ω) ∂μ = ∫ ω, rd φ (u ω) * s ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω h
    have h1 := dR_sub_dL φ (u ω) (s ω); have h2 := dR_add_dL φ (u ω) (s ω)
    rw [h] at h1; unfold J at h
    linear_combination (1 / 2) * h1 + (1 / 2) * h2 - (1 / 2) * s ω * h
  have e2 : ∫ ω, dL φ (u ω) (s ω) ∂μ = ∫ ω, rd φ (u ω) * s ω ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω h
    have h1 := dR_sub_dL φ (u ω) (s ω); have h2 := dR_add_dL φ (u ω) (s ω)
    rw [h] at h1; unfold J at h
    linear_combination -(1 / 2) * h1 + (1 / 2) * h2 - (1 / 2) * s ω * h
  constructor
  · have h1 := S.right_deriv; have h2 := S.left_deriv
    rw [e1] at h1; rw [e2] at h2
    have := (hasDerivWithinAt_Iio_iff_Iic.1 h2).union (hasDerivWithinAt_Ioi_iff_Ici.1 h1)
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [S.halfWidth_eq, S.deadband_zero_iff]
    exact measure_mono_null (fun ω h => h.1) hJ

/-- If moreover `s` is independent of `u₀`, `C'(0) = E[φ'(u₀)] E[s]`. -/
theorem merging_indep (hJ : μ {ω | 0 < J φ (u ω)} = 0) (hi : IndepFun u s μ) :
    HasDerivAt (charge μ φ u s) ((∫ ω, rd φ (u ω) ∂μ) * ∫ ω, s ω ∂μ) 0 := by
  have h : ∫ ω, rd φ (u ω) * s ω ∂μ = (∫ ω, rd φ (u ω) ∂μ) * ∫ ω, s ω ∂μ :=
    (hi.comp (rd_mono S.convex).measurable measurable_id).integral_fun_mul_eq_mul_integral
      ((rd_mono S.convex).measurable.comp_aemeasurable S.meas_u).aestronglyMeasurable
      S.meas_s.aestronglyMeasurable
  rw [← h]; exact (S.merging hJ).1

/-- Two one-signed strategies of opposite signs, each independent of `u₀` and with positive marginal
profit, cannot both be locked. -/
theorem sign_pair {s' : Ω → ℝ} {δ' : ℝ} (S' : Setup μ φ u s' δ')
    (hJ : μ {ω | 0 < J φ (u ω)} = 0) (hi : IndepFun u s μ) (hi' : IndepFun u s' μ)
    (hs : 0 ≤ᵐ[μ] s) (hs' : s' ≤ᵐ[μ] 0) {g g' : ℝ} (hg : 0 < g) (hg' : 0 < g') :
    ¬ (g ≤ MFNettingAtom.rightDeriv (charge μ φ u s) ∧
      g' ≤ MFNettingAtom.rightDeriv (charge μ φ u s')) := by
  unfold MFNettingAtom.rightDeriv
  rw [(S.merging_indep hJ hi).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _),
    (S'.merging_indep hJ hi').hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)]
  rintro ⟨h1, h2⟩
  have a1 : 0 ≤ ∫ ω, s ω ∂μ := integral_nonneg_of_ae hs
  have a2 : ∫ ω, s' ω ∂μ ≤ 0 := integral_nonpos_of_ae hs'
  rcases le_total 0 (∫ ω, rd φ (u ω) ∂μ) with hc | hc <;> nlinarith

/-! ## cor:gab_cases (iii): independent signals -/

lemma J_int (hi : IndepFun u s μ) (hs0 : ¬ s =ᵐ[μ] 0) : Integrable (fun ω => J φ (u ω)) μ := by
  have hJm : Measurable (J φ) := (rd_mono S.convex).measurable.sub (ld_mono S.convex).measurable
  refine (hi.comp hJm (measurable_norm (α := ℝ))).integrable_left_of_integrable_op
    (fun a b : ℝ => a * b) 1 one_ne_zero (fun a b => by simp [enorm_mul]) S.jump_integrable
    (hJm.comp_aemeasurable S.meas_u).aestronglyMeasurable
    (measurable_norm.comp_aemeasurable S.meas_s).aestronglyMeasurable fun h => hs0 ?_
  filter_upwards [h] with ω hω using by simpa using hω

/-- `E[J(u₀)] = Σ_x P(u₀ = x) J(x)`. -/
theorem jump_sum [IsFiniteMeasure μ] (hJi : Integrable (fun ω => J φ (u ω)) μ) :
    ∫ ω, J φ (u ω) ∂μ = ∑' x : ℝ, μ.real {ω | u ω = x} * J φ x := by
  have hJm : Measurable (J φ) := (rd_mono S.convex).measurable.sub (ld_mono S.convex).measurable
  have hK := kinks_countable S.convex
  have hi : Integrable (J φ) (μ.map u) :=
    (integrable_map_measure hJm.aestronglyMeasurable S.meas_u).2 hJi
  have h0 : ∀ x ∉ {x | 0 < J φ x}, J φ x = 0 := fun x hx =>
    le_antisymm (not_lt.1 hx) (J_nonneg S.convex x)
  rw [← integral_map S.meas_u hJm.aestronglyMeasurable,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h0, setIntegral_countable _ hK hi.integrableOn,
    ← tsum_subtype_eq_of_support_subset (s := {x | 0 < J φ x})]
  · refine tsum_congr fun x => ?_
    rw [map_measureReal_apply_of_aemeasurable S.meas_u (measurableSet_singleton _)]; rfl
  · intro x hx
    by_contra h
    exact hx (by simp only [h0 x h, mul_zero])

/-- **Independent signals.** The deadband is `½ (Σ_x P(u₀ = x) J(x)) E|s|`. -/
theorem indep_deadband [IsFiniteMeasure μ] (hi : IndepFun u s μ) (hs0 : ¬ s =ᵐ[μ] 0) :
    halfWidth (charge μ φ u s) =
      1 / 2 * (∑' x : ℝ, μ.real {ω | u ω = x} * J φ x) * ∫ ω, |s ω| ∂μ := by
  have hJm : Measurable (J φ) := (rd_mono S.convex).measurable.sub (ld_mono S.convex).measurable
  have h1 : ∫ ω, J φ (u ω) * |s ω| ∂μ = (∫ ω, J φ (u ω) ∂μ) * ∫ ω, |s ω| ∂μ :=
    (hi.comp hJm (measurable_norm (α := ℝ))).integral_fun_mul_eq_mul_integral
      (hJm.comp_aemeasurable S.meas_u).aestronglyMeasurable
      (measurable_norm.comp_aemeasurable S.meas_s).aestronglyMeasurable
  rw [S.halfWidth_eq, h1, S.jump_sum (S.J_int hi hs0)]
  ring

/-- **The share kept.**  `S₀` is the same strategy billed alone. -/
theorem indep_share [IsFiniteMeasure μ] {δ₀ : ℝ} (S₀ : Setup μ φ (fun _ => 0) s δ₀)
    (hi : IndepFun u s μ) (hs0 : ¬ s =ᵐ[μ] 0) (hJ0 : 0 < J φ 0) :
    halfWidth (charge μ φ (fun _ => 0) s) = 1 / 2 * J φ 0 * ∫ ω, |s ω| ∂μ ∧
    halfWidth (charge μ φ u s) = (∑' x : ℝ, μ.real {ω | u ω = x} * J φ x / J φ 0) *
      halfWidth (charge μ φ (fun _ => 0) s) := by
  have h1 : halfWidth (charge μ φ (fun _ => 0) s) = 1 / 2 * J φ 0 * ∫ ω, |s ω| ∂μ := by
    rw [S₀.halfWidth_eq, integral_const_mul]; ring
  refine ⟨h1, ?_⟩
  rw [h1, S.indep_deadband hi hs0, tsum_div_const]
  field_simp

/-! ## cor:gab_cases (iv): the merged unit as an effective kink -/

lemma right_indep (hi : IndepFun u s μ) (hsi : Integrable s μ)
    (h1 : Integrable (fun ω => rd φ (u ω)) μ) (h2 : Integrable (fun ω => ld φ (u ω)) μ) :
    MFNettingAtom.rightDeriv (charge μ φ u s) =
      (∫ ω, rd φ (u ω) ∂μ) * ∫ ω, max (s ω) 0 ∂μ -
        (∫ ω, ld φ (u ω) ∂μ) * ∫ ω, max (-s ω) 0 ∂μ := by
  have mp : Measurable fun x : ℝ => max x 0 := measurable_id.max measurable_const
  have mn : Measurable fun x : ℝ => max (-x) 0 := measurable_neg.max measurable_const
  have ip := hi.comp (rd_mono S.convex).measurable mp
  have im := hi.comp (ld_mono S.convex).measurable mn
  have hp : Integrable (fun ω => max (s ω) 0) μ := hsi.pos_part
  have hn : Integrable (fun ω => max (-s ω) 0) μ := hsi.neg_part
  unfold MFNettingAtom.rightDeriv
  rw [S.right_deriv.derivWithin (uniqueDiffWithinAt_Ioi _)]
  unfold dR
  have k1 : Integrable (fun ω => rd φ (u ω) * max (s ω) 0) μ := ip.integrable_mul h1 hp
  have k2 : Integrable (fun ω => ld φ (u ω) * max (-s ω) 0) μ := im.integrable_mul h2 hn
  rw [integral_sub k1 k2]
  congr 1
  · exact ip.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable hp.aestronglyMeasurable
  · exact im.integral_fun_mul_eq_mul_integral h2.aestronglyMeasurable hn.aestronglyMeasurable

/-- Sufficiency: under the inclusion every independent strategy with unit profit at most `ḡ` is
locked at the margin. -/
theorem effective_kink_suff (hi : IndepFun u s μ) (hsi : Integrable s μ)
    (h1 : Integrable (fun ω => rd φ (u ω)) μ) (h2 : Integrable (fun ω => ld φ (u ω)) μ)
    {gbar g : ℝ} (hgb : 0 ≤ gbar)
    (hK : Icc (-gbar) gbar ⊆ Icc (∫ ω, ld φ (u ω) ∂μ) (∫ ω, rd φ (u ω) ∂μ))
    (hg : g ≤ gbar * ∫ ω, |s ω| ∂μ) : g ≤ MFNettingAtom.rightDeriv (charge μ φ u s) := by
  have a := (hK ⟨le_rfl, by linarith⟩).1
  have b := (hK ⟨by linarith, le_rfl⟩).2
  have hp : Integrable (fun ω => max (s ω) 0) μ := hsi.pos_part
  have hn : Integrable (fun ω => max (-s ω) 0) μ := hsi.neg_part
  have e : ∫ ω, |s ω| ∂μ = ∫ ω, max (s ω) 0 ∂μ + ∫ ω, max (-s ω) 0 ∂μ := by
    rw [← integral_add hp hn]; congr 1; funext ω
    rcases le_total 0 (s ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  have p0 : 0 ≤ ∫ ω, max (s ω) 0 ∂μ := integral_nonneg fun _ => le_max_right _ _
  have n0 : 0 ≤ ∫ ω, max (-s ω) 0 ∂μ := integral_nonneg fun _ => le_max_right _ _
  rw [S.right_indep hi hsi h1 h2]
  rw [e] at hg
  nlinarith

/-- Necessity: one locked strategy of each sign with unit profit `ḡ` forces the inclusion. -/
theorem effective_kink_nec {s' : Ω → ℝ} {δ' : ℝ} (S' : Setup μ φ u s' δ')
    (hi : IndepFun u s μ) (hi' : IndepFun u s' μ) (hsi : Integrable s μ) (hsi' : Integrable s' μ)
    (h1 : Integrable (fun ω => rd φ (u ω)) μ) (h2 : Integrable (fun ω => ld φ (u ω)) μ)
    (hs : 0 ≤ᵐ[μ] s) (hs' : s' ≤ᵐ[μ] 0) (hm : 0 < ∫ ω, |s ω| ∂μ) (hm' : 0 < ∫ ω, |s' ω| ∂μ)
    {gbar : ℝ} (hl : gbar * ∫ ω, |s ω| ∂μ ≤ MFNettingAtom.rightDeriv (charge μ φ u s))
    (hl' : gbar * ∫ ω, |s' ω| ∂μ ≤ MFNettingAtom.rightDeriv (charge μ φ u s')) :
    Icc (-gbar) gbar ⊆ Icc (∫ ω, ld φ (u ω) ∂μ) (∫ ω, rd φ (u ω) ∂μ) := by
  rw [S.right_indep hi hsi h1 h2] at hl
  rw [S'.right_indep hi' hsi' h1 h2] at hl'
  have a1 : ∫ ω, max (s ω) 0 ∂μ = ∫ ω, |s ω| ∂μ := integral_congr_ae (by
    filter_upwards [hs] with ω (h : 0 ≤ s ω); rw [max_eq_left h, abs_of_nonneg h])
  have a2 : ∫ ω, max (-s ω) 0 ∂μ = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
      filter_upwards [hs] with ω (h : 0 ≤ s ω); exact max_eq_right (by linarith))]
    simp
  have b1 : ∫ ω, max (s' ω) 0 ∂μ = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
      filter_upwards [hs'] with ω (h : s' ω ≤ 0); exact max_eq_right h)]
    simp
  have b2 : ∫ ω, max (-s' ω) 0 ∂μ = ∫ ω, |s' ω| ∂μ := integral_congr_ae (by
    filter_upwards [hs'] with ω (h : s' ω ≤ 0)
    rw [max_eq_left (by linarith), abs_of_nonpos h])
  rw [a1, a2, mul_zero, sub_zero] at hl
  rw [b1, b2, mul_zero, zero_sub, ← neg_mul] at hl'
  have c1 := le_of_mul_le_mul_right hl hm
  have c2 := le_of_mul_le_mul_right hl' hm'
  exact Icc_subset_Icc (by linarith) c1

end Setup

/-- If `u₀` has no atoms then `J(u₀) = 0` a.s., for every convex fee. -/
theorem jump_null_of_atomless (h : ConvexOn ℝ univ φ) (hu : ∀ x, μ {ω | u ω = x} = 0) :
    μ {ω | 0 < J φ (u ω)} = 0 := by
  have : {ω | 0 < J φ (u ω)} = ⋃ x ∈ {x | 0 < J φ x}, {ω | u ω = x} := by ext ω; simp
  rw [this, measure_biUnion_null_iff (kinks_countable h)]
  exact fun x _ => hu x

/-- If the only kink is at zero, an atom at zero is all that matters. -/
theorem atomless_single_kink (S : Setup μ φ u s δ) (hk : ∀ x ≠ 0, J φ x = 0)
    (hu : μ {ω | u ω = 0} = 0) : halfWidth (charge μ φ u s) = 0 :=
  (S.merging (measure_mono_null (fun ω (h : 0 < J φ (u ω)) => by
    by_contra h0; exact h.ne' (hk _ h0)) hu)).2

/-- Where `J = 0` the fee is differentiable and `rd φ` is its derivative. -/
theorem hasDerivAt_of_J_zero (h : ConvexOn ℝ univ φ) {x : ℝ} (hx : J φ x = 0) :
    HasDerivAt φ (rd φ x) x := by
  have h1 := hasDeriv_rd h x
  have h2 := hasDeriv_ld h x
  rw [show ld φ x = rd φ x by unfold J at hx; linarith] at h2
  have := (hasDerivWithinAt_Iio_iff_Iic.1 h2).union (hasDerivWithinAt_Ioi_iff_Ici.1 h1)
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

/-! ## cor:gab_cases (i): netting -/

section abs
variable {t : ℝ}

lemma abs_convex (ht : 0 ≤ t) : ConvexOn ℝ univ fun x : ℝ => t * |x| := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  have := abs_add_le (a * x) (b * y)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at this
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left this ht]

lemma abs_right {x : ℝ} (hx : 0 ≤ x) : rd (fun x : ℝ => t * |x|) x = t := by
  have h : HasDerivWithinAt (fun x : ℝ => t * x) t (Ioi x) x := by
    simpa using ((hasDerivAt_id x).const_mul t).hasDerivWithinAt
  exact (h.congr (fun y (hy : x < y) => by rw [abs_of_nonneg (hx.trans hy.le)])
    (by rw [abs_of_nonneg hx])).derivWithin (uniqueDiffWithinAt_Ioi _)

lemma abs_right' {x : ℝ} (hx : x < 0) : rd (fun x : ℝ => t * |x|) x = -t := by
  have h : HasDerivAt (fun x : ℝ => t * |x|) (-t) x := by
    simpa using (hasDerivAt_abs_neg hx).const_mul t
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)

lemma abs_left {x : ℝ} (hx : x ≤ 0) : ld (fun x : ℝ => t * |x|) x = -t := by
  have h : HasDerivWithinAt (fun x : ℝ => t * -x) (-t) (Iio x) x := by
    simpa using ((hasDerivAt_id x).neg.const_mul t).hasDerivWithinAt
  exact (h.congr (fun y (hy : y < x) => by rw [abs_of_nonpos (hy.le.trans hx)])
    (by rw [abs_of_nonpos hx])).derivWithin (uniqueDiffWithinAt_Iio _)

lemma abs_left' {x : ℝ} (hx : 0 < x) : ld (fun x : ℝ => t * |x|) x = t := by
  have h : HasDerivAt (fun x : ℝ => t * |x|) t x := by
    simpa using (hasDerivAt_abs_pos hx).const_mul t
  exact h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _)

/-- `J = 2τ 1{0}` for the proportional fee. -/
theorem J_abs (x : ℝ) : J (fun x : ℝ => t * |x|) x = if x = 0 then 2 * t else 0 := by
  unfold J
  rcases lt_trichotomy x 0 with h | h | h
  · rw [abs_right' h, abs_left h.le, ite_eq_right h.ne]; ring
  · rw [abs_right h.ge, abs_left h.le, ite_eq_left h]; ring
  · rw [abs_right h.le, abs_left' h, ite_eq_right h.ne']; ring

lemma mean_abs (x : ℝ) : (rd (fun x : ℝ => t * |x|) x + ld (fun x : ℝ => t * |x|) x) / 2 =
    t * Real.sign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [abs_right' h, abs_left h.le, Real.sign_of_neg h]; ring
  · rw [abs_right h.ge, abs_left h.le, h, Real.sign_zero]; ring
  · rw [abs_right h.le, abs_left' h, Real.sign_of_pos h]; ring

/-- For `τ|x|` the integrability hypothesis is `E|s| < ∞`; nothing is asked of `u₀`. -/
theorem Setup.abs (ht : 0 ≤ t) (hu : AEMeasurable u μ) (hs : Integrable s μ) (hδ : 0 < δ) :
    Setup μ (fun x => t * |x|) u s δ := by
  have key : ∀ w, Integrable (incr (fun x => t * |x|) u s w) μ := fun w => by
    refine (hs.abs.const_mul (t * |w|)).mono'
      (incr_meas (abs_convex ht) hu hs.aemeasurable w) (Eventually.of_forall fun ω => ?_)
    have h1 := abs_abs_sub_abs_le_abs_sub (u ω + w * s ω) (u ω)
    rw [add_sub_cancel_left, abs_mul] at h1
    simp only [incr]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg ht, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 ht
  exact ⟨abs_convex ht, hu, hs.aemeasurable, hδ, key _, key _⟩

lemma int_J_abs (hu : AEMeasurable u μ) :
    1 / 2 * ∫ ω, J (fun x : ℝ => t * |x|) (u ω) * |s ω| ∂μ =
      t * ∫ ω in {ω | u ω = 0}, |s ω| ∂μ := by
  have hz : NullMeasurableSet {ω | u ω = 0} μ :=
    hu.nullMeasurableSet_preimage (measurableSet_singleton 0)
  rw [← integral_indicator₀ hz, ← integral_const_mul, ← integral_const_mul]
  congr 1; funext ω
  rw [J_abs]
  by_cases h : u ω = 0
  · simp [h]; ring
  · simp [h]

/-- **Netting, deadband**: `τ E[|s|; u₀ = 0]`. -/
theorem netting_halfWidth (ht : 0 ≤ t) (hu : AEMeasurable u μ) (hs : Integrable s μ) :
    halfWidth (charge μ (fun x => t * |x|) u s) = t * ∫ ω in {ω | u ω = 0}, |s ω| ∂μ := by
  rw [(Setup.abs ht hu hs one_pos).halfWidth_eq, int_J_abs hu]

/-- **Netting, subdifferential**: `τ E[sgn(u₀) s] + τ E[|s|; u₀ = 0] [-1, 1]`. -/
theorem netting_subdiff (ht : 0 ≤ t) (hu : AEMeasurable u μ) (hs : Integrable s μ) (c : ℝ) :
    (∀ w, c * w ≤ charge μ (fun x => t * |x|) u s w) ↔
      c ∈ Icc (t * ∫ ω, Real.sign (u ω) * s ω ∂μ - t * ∫ ω in {ω | u ω = 0}, |s ω| ∂μ)
        (t * ∫ ω, Real.sign (u ω) * s ω ∂μ + t * ∫ ω in {ω | u ω = 0}, |s ω| ∂μ) := by
  have S := Setup.abs ht hu hs one_pos
  have hall : ∀ w, Integrable (incr (fun x => t * |x|) u s w) μ := fun w =>
    (Setup.abs ht hu hs (by positivity : 0 < |w| + 1)).charge_integrable (by linarith)
  have hm : ∫ ω, (rd (fun x : ℝ => t * |x|) (u ω) + ld (fun x : ℝ => t * |x|) (u ω)) / 2 * s ω ∂μ
      = t * ∫ ω, Real.sign (u ω) * s ω ∂μ := by
    rw [← integral_const_mul]; congr 1; funext ω; rw [mean_abs]; ring
  have := (S.subdiff c).1
  rw [S.right_eq, S.left_eq, int_J_abs hu, hm] at this
  rw [← this]
  exact ⟨fun h w _ => h w, fun h w => h w (hall w)⟩

/-- No atom at zero, no deadband. -/
theorem netting_atomless (ht : 0 ≤ t) (hu : AEMeasurable u μ) (hs : Integrable s μ)
    (h0 : μ {ω | u ω = 0} = 0) : halfWidth (charge μ (fun x => t * |x|) u s) = 0 := by
  rw [netting_halfWidth ht hu hs, Measure.restrict_eq_zero.2 h0]; simp

/-- For `τ|x|` the share of `Setup.indep_share` is `P(u₀ = 0)`. -/
theorem share_abs (ht : 0 < t) : ∑' x : ℝ, μ.real {ω | u ω = x} *
    J (fun x : ℝ => t * |x|) x / J (fun x : ℝ => t * |x|) 0 = μ.real {ω | u ω = 0} := by
  rw [tsum_eq_single 0 fun x hx => by rw [J_abs, ite_eq_right hx]; simp]
  rw [J_abs, ite_eq_left rfl]; field_simp

end abs

/-! ## The share can exceed one -/

/-- `|x|` plus a kink of jump `2k = k J(0)` at `1`. -/
noncomputable def twoKink (k x : ℝ) : ℝ := |x| + 2 * k * max (x - 1) 0

lemma twoKink_convex {k : ℝ} (hk : 0 ≤ k) : ConvexOn ℝ univ (twoKink k) := by
  have h1 : ConvexOn ℝ univ fun x : ℝ => |x| := by simpa using abs_convex (t := 1) zero_le_one
  have h2 : ConvexOn ℝ univ fun x : ℝ => max (x - 1) 0 :=
    ((convexOn_id convex_univ).sub (concaveOn_const 1 convex_univ)).sup
      (convexOn_const 0 convex_univ)
  exact h1.add (h2.smul (by positivity : 0 ≤ 2 * k))

lemma twoKink_jumps (k : ℝ) : J (twoKink k) 0 = 2 ∧ J (twoKink k) 1 = 2 * k := by
  have lin : ∀ (c d x : ℝ) (S : Set ℝ), HasDerivWithinAt (fun y : ℝ => c * y + d) c S x :=
    fun c d x S => by simpa using (((hasDerivAt_id x).const_mul c).add_const d).hasDerivWithinAt
  have r0 : rd (twoKink k) 0 = 1 := by
    refine ((lin 1 0 0 (Ioi 0)).congr_of_eventuallyEq ?_ (by simp [twoKink])).derivWithin
      (uniqueDiffWithinAt_Ioi _)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
    simp only [twoKink]
    rw [abs_of_pos hy.1, max_eq_right (by linarith [hy.2])]; ring
  have l0 : ld (twoKink k) 0 = -1 := by
    refine ((lin (-1) 0 0 (Iio 0)).congr (fun y (hy : y < 0) => ?_) (by simp [twoKink])).derivWithin
      (uniqueDiffWithinAt_Iio _)
    simp only [twoKink]
    rw [abs_of_neg hy, max_eq_right (by linarith)]; ring
  have r1 : rd (twoKink k) 1 = 1 + 2 * k := by
    refine ((lin (1 + 2 * k) (-(2 * k)) 1 (Ioi 1)).congr (fun y (hy : 1 < y) => ?_)
      (by simp [twoKink])).derivWithin (uniqueDiffWithinAt_Ioi _)
    simp only [twoKink]
    rw [abs_of_pos (by linarith), max_eq_left (by linarith)]; ring
  have l1 : ld (twoKink k) 1 = 1 := by
    refine ((lin 1 0 1 (Iio 1)).congr_of_eventuallyEq ?_ (by simp [twoKink])).derivWithin
      (uniqueDiffWithinAt_Iio _)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with y hy
    simp only [twoKink]
    rw [abs_of_pos hy.1, max_eq_right (by linarith [hy.2])]; ring
  unfold J
  rw [r0, l0, r1, l1]; constructor <;> ring

/-- With `u₀ = 0` or `1`, each with probability `½`, the share is `½(1 + k)`: it is `½` for `|x|`
(`k = 0`) and exceeds one for `k > 1`. -/
theorem share_exceeds_one [IsProbabilityMeasure μ] (hu : AEMeasurable u μ)
    (h0 : μ.real {ω | u ω = 0} = 1 / 2) (h1 : μ.real {ω | u ω = 1} = 1 / 2) (k : ℝ) :
    ∑' x : ℝ, μ.real {ω | u ω = x} * J (twoKink k) x / J (twoKink k) 0 = 1 / 2 * (1 + k) ∧
      (1 < k → 1 < 1 / 2 * (1 + k)) := by
  refine ⟨?_, fun h => by linarith⟩
  have hz : ∀ x ∉ ({0, 1} : Finset ℝ), μ.real {ω | u ω = x} = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have m : ∀ y : ℝ, NullMeasurableSet {ω | u ω = y} μ := fun y =>
      hu.nullMeasurableSet_preimage (measurableSet_singleton y)
    have d01 : Disjoint {ω | u ω = 0} {ω | u ω = 1} :=
      Set.disjoint_left.2 fun ω (a : u ω = 0) (b : u ω = 1) => by rw [a] at b; norm_num at b
    have d : Disjoint ({ω | u ω = 0} ∪ {ω | u ω = 1}) {ω | u ω = x} := by
      refine Set.disjoint_left.2 fun ω a (b : u ω = x) => ?_
      rcases a with a | a
      · exact hx.1 (b.symm.trans a)
      · exact hx.2 (b.symm.trans a)
    have e1 := measureReal_union₀ (μ := μ) (m 1) d01.aedisjoint
    have e2 := measureReal_union₀ (μ := μ) (m x) d.aedisjoint
    have e3 := measureReal_le_one (μ := μ) (s := ({ω | u ω = 0} ∪ {ω | u ω = 1}) ∪ {ω | u ω = x})
    have e4 := measureReal_nonneg (μ := μ) (s := {ω | u ω = x})
    linarith
  rw [tsum_eq_sum (s := {0, 1}) fun x hx => by rw [hz x hx]; simp,
    Finset.sum_pair (by norm_num), h0, h1, (twoKink_jumps k).1, (twoKink_jumps k).2]
  ring

end V77Jump

#print axioms V77Jump.Setup.gab_jump
#print axioms V77Jump.netting_subdiff
#print axioms V77Jump.netting_halfWidth
#print axioms V77Jump.Setup.merging
#print axioms V77Jump.Setup.sign_pair
#print axioms V77Jump.Setup.indep_share
#print axioms V77Jump.share_exceeds_one
#print axioms V77Jump.Setup.effective_kink_suff
#print axioms V77Jump.Setup.effective_kink_nec
#print axioms V77Jump.atomless_single_kink
