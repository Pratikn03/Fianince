import Mathlib
import PublicationRevision35
import PublicationRevision36

/-!
# Paper 1, Revision 46a: the certificate map is onto the slit disk

For a slit-disk annulus certificate `C : SlitAnnulusCert b` (Revision 35) with `0 < b < 1` we prove:

* `isPreconnected_slitDisk`: the slit disk `Ω = {|w| < 1} \ [0, b]` is preconnected (open, bounded);
* `slit_map_surjective`: `C.Ψ` maps the open annulus `R < |ζ| < 1` **onto** `Ω`
  (open mapping: `Ψ' ≠ 0`; relative closedness in `Ω`: `Ψ` maps the compact closed annulus to a closed set and its
  boundary circles outside `Ω`; connectedness of `Ω`);
* `slit_map_bijOn`: `Ψ` is a bijection of the open annulus onto `Ω`;
* the inverse `invMap C = Φ` is holomorphic on `Ω` with nonzero derivative, is a bijection of `Ω` onto the annulus,
  and `‖Φ w‖ → 1` as `w → |ξ| = 1`, `‖Φ w‖ → R` as `w → ξ ∈ [0, b]` (from the collar and slit-distance bounds);
* the same for the explicit Weierstrass map `Psi hℓ` of Revision 36 (`Psi_surjOn`), and an unconditional conformal
  map `Φ : Ω → annulus` for every `0 < b < 1` (`exists_conformal_slit_annulus`).
-/

namespace Paper1Revision46

open Complex Set Filter Topology Paper1Revision35

/-- The slit disk `Ω = {|w| < 1} \ [0, b]` of Supplement S18. -/
def slitDisk (b : ℝ) : Set ℂ := {w : ℂ | ‖w‖ < 1 ∧ w ∉ slitSet b}

theorem isClosed_slitSet (b : ℝ) : IsClosed (slitSet b) := by
  have h : slitSet b = {w : ℂ | w.im = 0} ∩ ({w : ℂ | 0 ≤ w.re} ∩ {w : ℂ | w.re ≤ b}) := by
    ext w; simp [slitSet]
  rw [h]
  exact (isClosed_eq continuous_im continuous_const).inter
    ((isClosed_le continuous_const continuous_re).inter (isClosed_le continuous_re continuous_const))

theorem slitDisk_eq_ball_diff (b : ℝ) : slitDisk b = Metric.ball (0 : ℂ) 1 \ slitSet b := by
  ext w; simp [slitDisk]

theorem isOpen_slitDisk (b : ℝ) : IsOpen (slitDisk b) := by
  rw [slitDisk_eq_ball_diff]; exact Metric.isOpen_ball.sdiff (isClosed_slitSet b)

theorem isBounded_slitDisk (b : ℝ) : Bornology.IsBounded (slitDisk b) := by
  rw [slitDisk_eq_ball_diff]; exact Metric.isBounded_ball.subset sdiff_subset

/-- Every point of `closure Ω \ Ω` lies on the unit circle or on the slit. -/
theorem mem_circle_or_slit_of_mem_closure {b : ℝ} {q : ℂ} (hq : q ∈ closure (slitDisk b))
    (hqΩ : q ∉ slitDisk b) : ‖q‖ = 1 ∨ q ∈ slitSet b := by
  have h1 : q ∈ Metric.closedBall (0 : ℂ) 1 := by
    have : closure (slitDisk b) ⊆ Metric.closedBall (0 : ℂ) 1 :=
      closure_minimal (fun w hw => by simpa [mem_closedBall_zero_iff] using hw.1.le)
        Metric.isClosed_closedBall
    exact this hq
  rw [mem_closedBall_zero_iff] at h1
  by_cases hlt : ‖q‖ < 1
  · right
    by_contra hns
    exact hqΩ ⟨hlt, hns⟩
  · left; linarith [not_lt.mp hlt]

theorem convex_ball_inter {p : ℂ → Prop} (hp : Convex ℝ {w : ℂ | p w}) :
    Convex ℝ {w : ℂ | ‖w‖ < 1 ∧ p w} := by
  have h : {w : ℂ | ‖w‖ < 1 ∧ p w} = Metric.ball (0 : ℂ) 1 ∩ {w | p w} := by
    ext w; simp
  rw [h]; exact (convex_ball 0 1).inter hp

theorem norm_mk_lt_one {x y : ℝ} (h : x ^ 2 + y ^ 2 < 1) : ‖(⟨x, y⟩ : ℂ)‖ < 1 := by
  have h2 : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 < 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk, one_pow]; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h2

/-- `Ω` is the union of four convex pieces: the upper and lower half disks and the parts of the disk to the left
of `0` and to the right of `b`. -/
theorem slitDisk_eq_union (b : ℝ) : slitDisk b =
    (({w : ℂ | ‖w‖ < 1 ∧ 0 < w.im} ∪ {w : ℂ | ‖w‖ < 1 ∧ w.re < 0}) ∪
      {w : ℂ | ‖w‖ < 1 ∧ w.im < 0}) ∪ {w : ℂ | ‖w‖ < 1 ∧ b < w.re} := by
  ext w
  simp only [slitDisk, slitSet, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy w.im 0 with h | h | h
    · exact Or.inl (Or.inr ⟨h1, h⟩)
    · rcases lt_or_ge w.re 0 with h' | h'
      · exact Or.inl (Or.inl (Or.inr ⟨h1, h'⟩))
      · refine Or.inr ⟨h1, ?_⟩
        by_contra h''
        exact h2 ⟨h, h', not_lt.mp h''⟩
    · exact Or.inl (Or.inl (Or.inl ⟨h1, h⟩))
  · rintro (((⟨h1, h⟩ | ⟨h1, h⟩) | ⟨h1, h⟩) | ⟨h1, h⟩)
    · exact ⟨h1, fun h0 => by linarith [h0.1]⟩
    · exact ⟨h1, fun h0 => by linarith [h0.2.1]⟩
    · exact ⟨h1, fun h0 => by linarith [h0.1]⟩
    · exact ⟨h1, fun h0 => by linarith [h0.2.2]⟩

/-- **The slit disk is connected.** -/
theorem isPreconnected_slitDisk {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : IsPreconnected (slitDisk b) := by
  rw [slitDisk_eq_union b]
  have c1 := (convex_ball_inter (convex_halfSpace_im_gt (0 : ℝ))).isPreconnected
  have c2 := (convex_ball_inter (convex_halfSpace_im_lt (0 : ℝ))).isPreconnected
  have c3 := (convex_ball_inter (convex_halfSpace_re_lt (0 : ℝ))).isPreconnected
  have c4 := (convex_ball_inter (convex_halfSpace_re_gt b)).isPreconnected
  have n1 : ‖(⟨-1 / 2, 1 / 2⟩ : ℂ)‖ < 1 := norm_mk_lt_one (by norm_num)
  have n2 : ‖(⟨-1 / 2, -1 / 2⟩ : ℂ)‖ < 1 := norm_mk_lt_one (by norm_num)
  have n3 : ‖(⟨(1 + b) / 2, (1 - b) / 4⟩ : ℂ)‖ < 1 := norm_mk_lt_one (by nlinarith)
  have c13 := IsPreconnected.union (⟨-1 / 2, 1 / 2⟩ : ℂ)
    (show (⟨-1 / 2, 1 / 2⟩ : ℂ) ∈ {w : ℂ | ‖w‖ < 1 ∧ 0 < w.im} from ⟨n1, by norm_num⟩)
    (show (⟨-1 / 2, 1 / 2⟩ : ℂ) ∈ {w : ℂ | ‖w‖ < 1 ∧ w.re < 0} from ⟨n1, by norm_num⟩) c1 c3
  have c132 := IsPreconnected.union (⟨-1 / 2, -1 / 2⟩ : ℂ)
    (show (⟨-1 / 2, -1 / 2⟩ : ℂ) ∈ {w : ℂ | ‖w‖ < 1 ∧ 0 < w.im} ∪ {w : ℂ | ‖w‖ < 1 ∧ w.re < 0} from
      Or.inr ⟨n2, by norm_num⟩)
    (show (⟨-1 / 2, -1 / 2⟩ : ℂ) ∈ {w : ℂ | ‖w‖ < 1 ∧ w.im < 0} from ⟨n2, by norm_num⟩) c13 c2
  exact IsPreconnected.union (⟨(1 + b) / 2, (1 - b) / 4⟩ : ℂ)
    (Or.inl (Or.inl ⟨n3, show (0 : ℝ) < (1 - b) / 4 by linarith⟩))
    (show (⟨(1 + b) / 2, (1 - b) / 4⟩ : ℂ) ∈ {w : ℂ | ‖w‖ < 1 ∧ b < w.re} from
      ⟨n3, show b < (1 + b) / 2 by linarith⟩) c132 c4

/-! ## Surjectivity of a certificate map -/

theorem isOpen_annulus (R : ℝ) : IsOpen {ζ : ℂ | R < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isCompact_closedAnnulus (R : ℝ) : IsCompact {ζ : ℂ | R ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1} :=
  Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
      (fun ζ hζ => by simpa [mem_closedBall_zero_iff] using hζ.2))

section Cert

variable {b : ℝ}

theorem cert_R_pos (C : SlitAnnulusCert b) : 0 < C.R := C.hRin.trans C.hRinR

theorem cert_analyticAt (C : SlitAnnulusCert b) {ζ : ℂ} (h1 : C.Rin < ‖ζ‖) (h2 : ‖ζ‖ < C.Rout) :
    AnalyticAt ℂ C.Ψ ζ :=
  C.holo.analyticAt (((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨h1, h2⟩)

theorem cert_hasStrictDerivAt (C : SlitAnnulusCert b) {ζ : ℂ} (h1 : C.R < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    HasStrictDerivAt C.Ψ (deriv C.Ψ ζ) ζ :=
  (cert_analyticAt C (C.hRinR.trans h1) (h2.trans C.hRout)).hasStrictDerivAt

theorem cert_mapsTo (C : SlitAnnulusCert b) :
    MapsTo C.Ψ {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1} (slitDisk b) :=
  fun ζ hζ => C.maps_in ζ hζ.1 hζ.2

/-- Open mapping: the image of the open annulus is open (`Ψ' ≠ 0`). -/
theorem isOpen_image_annulus (C : SlitAnnulusCert b) :
    IsOpen (C.Ψ '' {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1}) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨ζ, hζ, rfl⟩
  rw [← (cert_hasStrictDerivAt C hζ.1 hζ.2).map_nhds_eq (C.deriv_ne ζ hζ.1 hζ.2)]
  exact image_mem_map ((isOpen_annulus C.R).mem_nhds hζ)

theorem isClosed_image_closedAnnulus (C : SlitAnnulusCert b) :
    IsClosed (C.Ψ '' {ζ : ℂ | C.R ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1}) :=
  ((isCompact_closedAnnulus C.R).image_of_continuousOn
    (C.holo.continuousOn.mono fun _ hζ => ⟨C.hRinR.trans_le hζ.1, hζ.2.trans_lt C.hRout⟩)).isClosed

/-- **Goal A. The certificate map is onto the slit disk.** -/
theorem slit_map_surjective (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) :
    SurjOn C.Ψ {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1} (slitDisk b) := by
  intro w hw
  refine (isPreconnected_slitDisk hb hb1).subset_of_closure_inter_subset (isOpen_image_annulus C) ?_ ?_ hw
  · have hR := cert_R_pos C
    have hR1 := C.hR1
    have hn : ‖(((C.R + 1) / 2 : ℝ) : ℂ)‖ = (C.R + 1) / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hmem : (((C.R + 1) / 2 : ℝ) : ℂ) ∈ {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
      ⟨by rw [hn]; linarith, by rw [hn]; linarith⟩
    exact ⟨_, cert_mapsTo C hmem, mem_image_of_mem _ hmem⟩
  · rintro x ⟨hx, hxΩ⟩
    have hsub : closure (C.Ψ '' {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1}) ⊆
        C.Ψ '' {ζ : ℂ | C.R ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1} :=
      closure_minimal (image_mono fun _ hζ => ⟨hζ.1.le, hζ.2.le⟩) (isClosed_image_closedAnnulus C)
    obtain ⟨ζ, ⟨h1, h2⟩, rfl⟩ := hsub hx
    refine ⟨ζ, ⟨lt_of_le_of_ne h1 ?_, lt_of_le_of_ne h2 ?_⟩, rfl⟩
    · intro h; exact hxΩ.2 (C.inner ζ h.symm)
    · intro h; exact (ne_of_lt hxΩ.1) (C.outer ζ h)

/-- The certificate map is a bijection of the open annulus onto the slit disk. -/
theorem slit_map_bijOn (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) :
    BijOn C.Ψ {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1} (slitDisk b) :=
  ⟨cert_mapsTo C, C.inj, slit_map_surjective hb hb1 C⟩

theorem slit_map_image_eq (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) :
    C.Ψ '' {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1} = slitDisk b :=
  (slit_map_bijOn hb hb1 C).image_eq

/-! ## The inverse map `Φ = Ψ⁻¹` -/

/-- The inverse `Φ = Ψ⁻¹ : Ω → annulus` of the certificate map. -/
noncomputable def invMap (C : SlitAnnulusCert b) : ℂ → ℂ :=
  Function.invFunOn C.Ψ {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1}

theorem invMap_mem (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) {w : ℂ} (hw : w ∈ slitDisk b) :
    C.R < ‖invMap C w‖ ∧ ‖invMap C w‖ < 1 :=
  Function.invFunOn_mem (slit_map_surjective hb hb1 C hw)

theorem Psi_invMap (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) {w : ℂ} (hw : w ∈ slitDisk b) :
    C.Ψ (invMap C w) = w :=
  Function.invFunOn_eq (slit_map_surjective hb hb1 C hw)

theorem invMap_Psi (C : SlitAnnulusCert b) {ζ : ℂ} (hζ : C.R < ‖ζ‖ ∧ ‖ζ‖ < 1) :
    invMap C (C.Ψ ζ) = ζ :=
  C.inj.leftInvOn_invFunOn hζ

theorem invMap_hasStrictDerivAt (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) {w : ℂ}
    (hw : w ∈ slitDisk b) : HasStrictDerivAt (invMap C) (deriv C.Ψ (invMap C w))⁻¹ w := by
  have hζ := invMap_mem hb hb1 C hw
  have h := (cert_hasStrictDerivAt C hζ.1 hζ.2).to_local_left_inverse (C.deriv_ne _ hζ.1 hζ.2)
    (g := invMap C)
    (Filter.eventually_of_mem ((isOpen_annulus C.R).mem_nhds hζ) fun x hx => invMap_Psi C hx)
  rwa [Psi_invMap hb hb1 C hw] at h

theorem invMap_differentiableOn (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) :
    DifferentiableOn ℂ (invMap C) (slitDisk b) :=
  fun _ hw => (invMap_hasStrictDerivAt hb hb1 C hw).hasDerivAt.differentiableAt.differentiableWithinAt

theorem invMap_analyticAt (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) {w : ℂ}
    (hw : w ∈ slitDisk b) : AnalyticAt ℂ (invMap C) w :=
  (invMap_differentiableOn hb hb1 C).analyticAt ((isOpen_slitDisk b).mem_nhds hw)

theorem invMap_deriv_ne (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) {w : ℂ}
    (hw : w ∈ slitDisk b) : deriv (invMap C) w ≠ 0 := by
  have hζ := invMap_mem hb hb1 C hw
  rw [(invMap_hasStrictDerivAt hb hb1 C hw).hasDerivAt.deriv]
  exact inv_ne_zero (C.deriv_ne _ hζ.1 hζ.2)

theorem invMap_bijOn (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) :
    BijOn (invMap C) (slitDisk b) {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  refine ⟨fun w hw => invMap_mem hb hb1 C hw, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ h
    rw [← Psi_invMap hb hb1 C hw₁, ← Psi_invMap hb hb1 C hw₂, h]
  · intro ζ hζ
    exact ⟨C.Ψ ζ, cert_mapsTo C hζ, invMap_Psi C hζ⟩

/-- `‖Φ w‖ → 1` as `w → ξ` in `Ω`, `|ξ| = 1` (from the collar bound). -/
theorem tendsto_norm_invMap_outer (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) : Tendsto (fun w => ‖invMap C w‖) (𝓝[slitDisk b] ξ) (𝓝 1) := by
  have hc := C.collar_pos
  have hlow : Tendsto (fun w : ℂ => 1 - (1 - ‖w‖) / C.collar_c) (𝓝[slitDisk b] ξ) (𝓝 1) := by
    have hcont : Continuous (fun w : ℂ => 1 - (1 - ‖w‖) / C.collar_c) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto' ξ 1 (by simp [hξ]))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hζ := invMap_mem hb hb1 C hw
    have h := C.collar (invMap C w) hζ.1.le hζ.2.le
    rw [Psi_invMap hb hb1 C hw] at h
    have : 1 - ‖invMap C w‖ ≤ (1 - ‖w‖) / C.collar_c := by rw [le_div_iff₀ hc]; linarith
    linarith
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (invMap_mem hb hb1 C hw).2.le

/-- `‖Φ w‖ → R` as `w → ξ` in `Ω`, `ξ ∈ [0, b]` (from the slit-distance bound). -/
theorem tendsto_norm_invMap_slit (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) {ξ : ℂ}
    (hξ : ξ ∈ slitSet b) : Tendsto (fun w => ‖invMap C w‖) (𝓝[slitDisk b] ξ) (𝓝 C.R) := by
  have hc := C.slit_pos
  have hup : Tendsto (fun w : ℂ => C.R + Real.sqrt (‖w - ξ‖ / C.slit_c)) (𝓝[slitDisk b] ξ) (𝓝 C.R) := by
    have hcont : Continuous (fun w : ℂ => C.R + Real.sqrt (‖w - ξ‖ / C.slit_c)) := by fun_prop
    exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto' ξ C.R (by simp))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact (invMap_mem hb hb1 C hw).1.le
  · filter_upwards [self_mem_nhdsWithin] with w hw
    have hζ := invMap_mem hb hb1 C hw
    have h := C.slit_dist (invMap C w) hζ.1.le hζ.2.le ξ hξ
    rw [Psi_invMap hb hb1 C hw] at h
    have hsq : (‖invMap C w‖ - C.R) ^ 2 ≤ ‖w - ξ‖ / C.slit_c := by
      rw [le_div_iff₀ hc]; linarith
    have := (le_abs_self _).trans (Real.abs_le_sqrt hsq)
    linarith

/-- On the real interval `(b, 1)` the inverse map is the certificate's `ζ₀`. -/
theorem invMap_real (C : SlitAnnulusCert b) {z : ℝ} (hz : z ∈ Ioo b 1) :
    invMap C z = C.ζ₀ z := by
  rw [← C.ζ₀_maps z hz]
  have h := C.ζ₀_mem z hz
  exact invMap_Psi C h

theorem real_mem_slitDisk {b z : ℝ} (hz : z ∈ Ioo b 1) (hb : 0 < b) : (z : ℂ) ∈ slitDisk b := by
  have hz0 : 0 < z := hb.trans hz.1
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]; exact hz.2
  · rintro ⟨-, -, h⟩
    simp only [Complex.ofReal_re] at h
    linarith [hz.1]

end Cert

/-! ## The explicit Weierstrass map of Revision 36 is onto -/

/-- **The explicit map `Ψ_ℓ(ζ) = κ(℘(log ζ − ℓ − πi) − e₁)` maps `e^{−ℓ} < |ζ| < 1` onto the slit disk
`{|w| < 1} \ [0, b_ℓ]`.** -/
theorem Psi_surjOn {ℓ : ℝ} (hℓ : 0 < ℓ) :
    SurjOn (Paper1Revision36.Psi hℓ) {ζ : ℂ | Paper1Revision36.Rad ℓ < ‖ζ‖ ∧ ‖ζ‖ < 1}
      (slitDisk (Paper1Revision36.bOf hℓ)) := by
  obtain ⟨c, hc, hsd⟩ := Paper1Revision36.Psi_slit_dist hℓ
  exact slit_map_surjective (Paper1Revision36.bOf_pos hℓ) (Paper1Revision36.bOf_lt_one hℓ)
    (Paper1Revision36.certOfEll hℓ c hc hsd)

theorem Psi_bijOn {ℓ : ℝ} (hℓ : 0 < ℓ) :
    BijOn (Paper1Revision36.Psi hℓ) {ζ : ℂ | Paper1Revision36.Rad ℓ < ‖ζ‖ ∧ ‖ζ‖ < 1}
      (slitDisk (Paper1Revision36.bOf hℓ)) := by
  obtain ⟨c, hc, hsd⟩ := Paper1Revision36.Psi_slit_dist hℓ
  exact slit_map_bijOn (Paper1Revision36.bOf_pos hℓ) (Paper1Revision36.bOf_lt_one hℓ)
    (Paper1Revision36.certOfEll hℓ c hc hsd)

/-- For every `0 < b < 1` there is a certificate whose map is a bijection of the annulus onto `Ω`. -/
theorem slitAnnulusCert_exists_bijOn (b : ℝ) (hb : 0 < b) (hb1 : b < 1) :
    ∃ C : SlitAnnulusCert b, BijOn C.Ψ {ζ : ℂ | C.R < ‖ζ‖ ∧ ‖ζ‖ < 1} (slitDisk b) := by
  obtain ⟨C⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  exact ⟨C, slit_map_bijOn hb hb1 C⟩

/-- **The conformal map of the proof of Lemma B (S18).** For every `0 < b < 1` there are `0 < R < 1` and a map
`Φ`, holomorphic with nonzero derivative on `Ω = {|w| < 1} \ [0, b]`, mapping `Ω` bijectively onto the annulus
`R < |ζ| < 1`, with `|Φ| → 1` at the unit circle, `|Φ| → R` at the slit, and `|Φ(z)| = R^(1 − hSlit b z)` for real
`z ∈ (b, 1)`. -/
theorem exists_conformal_slit_annulus (b : ℝ) (hb : 0 < b) (hb1 : b < 1) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∃ Φ : ℂ → ℂ,
      BijOn Φ (slitDisk b) {ζ : ℂ | R < ‖ζ‖ ∧ ‖ζ‖ < 1} ∧
      DifferentiableOn ℂ Φ (slitDisk b) ∧ (∀ w ∈ slitDisk b, deriv Φ w ≠ 0) ∧
      (∀ ξ : ℂ, ‖ξ‖ = 1 → Tendsto (fun w => ‖Φ w‖) (𝓝[slitDisk b] ξ) (𝓝 1)) ∧
      (∀ ξ ∈ slitSet b, Tendsto (fun w => ‖Φ w‖) (𝓝[slitDisk b] ξ) (𝓝 R)) ∧
      (∀ z ∈ Ioo b 1, ‖Φ z‖ = R ^ (1 - hSlit b z)) := by
  obtain ⟨C⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  refine ⟨C.R, cert_R_pos C, C.hR1, invMap C, invMap_bijOn hb hb1 C, invMap_differentiableOn hb hb1 C,
    fun w hw => invMap_deriv_ne hb hb1 C hw, fun ξ hξ => tendsto_norm_invMap_outer hb hb1 C hξ,
    fun ξ hξ => tendsto_norm_invMap_slit hb hb1 C hξ, fun z hz => ?_⟩
  rw [invMap_real C hz]
  exact C.ζ₀_norm z hz

end Paper1Revision46
