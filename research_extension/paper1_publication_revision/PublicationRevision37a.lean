import PublicationRevision35
import PublicationRevision34

/-!
# Paper 1, Revision 37a: Lemma B of Supplement S18 (approximants attaining the modulus)

Given a slit-disk annulus certificate `C : SlitAnnulusCert b` (Revision 35), this file proves Lemma B
of Section S18: on every compact part of the slit disk there is one constant `K` such that for all
`B` and `0 < δ ≤ B/2` some finite coefficient vector `c` has
`δ ‖c‖₂ + B sup_{[0,b]} |1/(z-r) - p_c(r)| ≤ K B^(1-h(z)) δ^(h(z)) log²(B/δ)`.

The proof follows the paper. `projF C n` is the Cauchy projection
`F_n(w) = (2πi)⁻¹ ∮_{|ζ|=1} ζⁿ Ψ'(ζ) / (Ψ(ζ) - w) dζ`, holomorphic on the unit disk
(`projF_differentiableOn`). Deforming the contour to `|ζ| = R (1 + 1/n)` (annulus Cauchy theorem,
`cauchyKernel_deform`) picks up the single residue `ζ_wⁿ` when `w = Ψ(ζ_w)` lies between the circles
(`cauchyKernel_residue`, from injectivity and `Ψ' ≠ 0`). The slit-distance and collar bounds of the
certificate then give `|F_n(z)| ≥ |ζ₁|ⁿ/2`, `|F_n| ≤ C n² Rⁿ` on the slit and `|F_n| ≤ C` on a circle
of radius `exp(-1/N)`; Revision 34's `hardy_polynomial_of_cauchy_quotient`, applied on that circle,
produces the polynomial (`degree_approximant`), and the rounded degree balances the two terms
(`lemmaB_rate_arith`).

Main results: `lemmaB_upper_modulus_annulus` (points `z = Ψ(ζ)`, `ζ` in a closed sub-annulus, complex
coefficients, exponent the annular coordinate) and `lemmaB_upper_modulus` (real `z` in a compact
subinterval of `(b,1)`, real coefficients, exponent `hSlit b z`).
-/
open Set Metric Complex
open scoped Real NNReal

namespace Paper1Revision37

open Paper1Revision35

variable {b : ℝ}

/-- The open annulus of analyticity of a certificate. -/
def certAnnulus (C : SlitAnnulusCert b) : Set ℂ := {ζ : ℂ | C.Rin < ‖ζ‖ ∧ ‖ζ‖ < C.Rout}

theorem certAnnulus_isOpen (C : SlitAnnulusCert b) : IsOpen (certAnnulus C) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem cert_R_pos (C : SlitAnnulusCert b) : 0 < C.R := C.hRin.trans C.hRinR

theorem mem_certAnnulus (C : SlitAnnulusCert b) {ζ : ℂ} (h1 : C.R ≤ ‖ζ‖) (h2 : ‖ζ‖ ≤ 1) :
    ζ ∈ certAnnulus C :=
  ⟨C.hRinR.trans_le h1, h2.trans_lt C.hRout⟩

theorem cert_differentiableAt (C : SlitAnnulusCert b) {ζ : ℂ} (h : ζ ∈ certAnnulus C) :
    DifferentiableAt ℂ C.Ψ ζ :=
  C.holo.differentiableAt ((certAnnulus_isOpen C).mem_nhds h)

theorem cert_deriv_differentiableAt (C : SlitAnnulusCert b) {ζ : ℂ} (h : ζ ∈ certAnnulus C) :
    DifferentiableAt ℂ (deriv C.Ψ) ζ :=
  ((C.holo.analyticOnNhd (certAnnulus_isOpen C)).deriv ζ h).differentiableAt

/-- A uniform bound for the derivative on the closed annulus `R ≤ |ζ| ≤ 1`. -/
theorem cert_deriv_bound (C : SlitAnnulusCert b) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ζ : ℂ, C.R ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → ‖deriv C.Ψ ζ‖ ≤ M := by
  let K := closedBall (0:ℂ) 1 ∩ {ζ : ℂ | C.R ≤ ‖ζ‖}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hcont : ContinuousOn (deriv C.Ψ) K := fun ζ hζ =>
    (cert_deriv_differentiableAt C (mem_certAnnulus C hζ.2
      (by simpa using hζ.1))).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max M 1, le_max_right _ _, fun ζ h1 h2 => (hM ζ ⟨by simpa using h2, h1⟩).trans
    (le_max_left _ _)⟩

theorem norm_le_of_mem_slitSet {w : ℂ} (hw : w ∈ slitSet b) : ‖w‖ ≤ b := by
  have he : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hw.1])
  rw [he, Complex.norm_real, Real.norm_of_nonneg hw.2.1]
  exact hw.2.2

/-- Radial Lipschitz estimate: every point of the closed annulus maps within
`M (|ζ| - R)` of the slit. -/
theorem cert_near_slit (C : SlitAnnulusCert b) {M : ℝ}
    (hM : ∀ ζ : ℂ, C.R ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → ‖deriv C.Ψ ζ‖ ≤ M)
    {ζ : ℂ} (h1 : C.R ≤ ‖ζ‖) (h2 : ‖ζ‖ ≤ 1) :
    ∃ w ∈ slitSet b, ‖C.Ψ ζ - w‖ ≤ M*(‖ζ‖-C.R) := by
  have hR := cert_R_pos C
  have hn : 0 < ‖ζ‖ := hR.trans_le h1
  let ζ' : ℂ := ((C.R/‖ζ‖ : ℝ) : ℂ) * ζ
  have hζ' : ‖ζ'‖ = C.R := by
    simp only [ζ', norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hR hn).le]
    field_simp
  refine ⟨C.Ψ ζ', C.inner ζ' hζ', ?_⟩
  let S := segment ℝ ζ' ζ
  have hS : ∀ x ∈ S, C.R ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by
    rintro x ⟨α,β,hα,hβ,hab,rfl⟩
    have heq : α • ζ' + β • ζ = (((α*(C.R/‖ζ‖)+β : ℝ)) : ℂ) * ζ := by
      simp only [ζ', Complex.real_smul]; push_cast; ring
    have hc : 0 ≤ α*(C.R/‖ζ‖)+β := by positivity
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    have : (α*(C.R/‖ζ‖)+β)*‖ζ‖ = α*C.R+β*‖ζ‖ := by field_simp
    rw [this]
    constructor <;> nlinarith
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := C.Ψ) (s := S)
    (fun x hx => cert_differentiableAt C (mem_certAnnulus C (hS x hx).1 (hS x hx).2))
    (fun x hx => hM x (hS x hx).1 (hS x hx).2) (convex_segment _ _)
    (left_mem_segment ℝ ζ' ζ) (right_mem_segment ℝ ζ' ζ)
  have hd : ‖ζ - ζ'‖ = ‖ζ‖ - C.R := by
    have : ζ - ζ' = (((1 - C.R/‖ζ‖ : ℝ)) : ℂ) * ζ := by simp only [ζ']; push_cast; ring
    have hc : 0 ≤ 1 - C.R/‖ζ‖ := by rw [sub_nonneg, div_le_one hn]; exact h1
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    field_simp
  rwa [hd] at hlip


/-- The Cauchy kernel `ζⁿ Ψ'(ζ) / (Ψ(ζ) - w)` of the projection. -/
noncomputable def cauchyKernel (C : SlitAnnulusCert b) (n : ℕ) (w ζ : ℂ) : ℂ :=
  ζ^n * deriv C.Ψ ζ * (C.Ψ ζ - w)⁻¹

/-- The projection `F_n(w) = (2πi)⁻¹ ∮_{|ζ|=1} ζⁿ Ψ'(ζ) / (Ψ(ζ) - w) dζ`. -/
noncomputable def projF (C : SlitAnnulusCert b) (n : ℕ) (w : ℂ) : ℂ :=
  (2*π*I)⁻¹ * ∮ ζ in C(0, 1), cauchyKernel C n w ζ

theorem cauchyKernel_differentiableAt (C : SlitAnnulusCert b) (n : ℕ) (w : ℂ) {ζ : ℂ}
    (h : ζ ∈ certAnnulus C) (hne : C.Ψ ζ ≠ w) :
    DifferentiableAt ℂ (cauchyKernel C n w) ζ :=
  ((differentiableAt_id.pow n).mul (cert_deriv_differentiableAt C h)).mul
    (((cert_differentiableAt C h).sub_const w).inv (sub_ne_zero.mpr hne))

theorem mem_closed_annulus_of {s : ℝ} {ζ : ℂ}
    (h : ζ ∈ closedBall (0:ℂ) 1 \ ball (0:ℂ) s) : s ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 := by
  simp only [mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at h
  exact ⟨h.2, h.1⟩

theorem mem_open_annulus_of {s : ℝ} {ζ : ℂ}
    (h : ζ ∈ (ball (0:ℂ) 1 \ closedBall (0:ℂ) s) \ ∅) : s < ‖ζ‖ ∧ ‖ζ‖ < 1 := by
  simp only [mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_le, mem_empty_iff_false,
    not_false_eq_true, and_true] at h
  exact ⟨h.2, h.1⟩

/-- Contour deformation when `w` has no preimage between the two circles. -/
theorem cauchyKernel_deform (C : SlitAnnulusCert b) (n : ℕ) (w : ℂ) {s : ℝ}
    (hRs : C.R ≤ s) (hs1 : s ≤ 1)
    (hne : ∀ ζ : ℂ, s ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → C.Ψ ζ ≠ w) :
    (∮ ζ in C(0, 1), cauchyKernel C n w ζ) = ∮ ζ in C(0, s), cauchyKernel C n w ζ := by
  have hs0 : 0 < s := (cert_R_pos C).trans_le hRs
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable hs0 hs1 countable_empty ?_ ?_
  · intro ζ hζ
    obtain ⟨h1,h2⟩ := mem_closed_annulus_of hζ
    exact (cauchyKernel_differentiableAt C n w (mem_certAnnulus C (hRs.trans h1) h2)
      (hne ζ h1 h2)).continuousAt.continuousWithinAt
  · intro ζ hζ
    obtain ⟨h1,h2⟩ := mem_open_annulus_of hζ
    exact cauchyKernel_differentiableAt C n w (mem_certAnnulus C (hRs.trans h1.le) h2.le)
      (hne ζ h1.le h2.le)

/-- Contour deformation across the single simple pole `ζ_w` of the kernel at `w = Ψ(ζ_w)`. -/
theorem cauchyKernel_residue (C : SlitAnnulusCert b) (n : ℕ) {s : ℝ}
    (hRs : C.R < s) (hs1 : s ≤ 1) {ζw : ℂ} (h1 : s < ‖ζw‖) (h2 : ‖ζw‖ < 1) :
    (∮ ζ in C(0, 1), cauchyKernel C n (C.Ψ ζw) ζ) =
      2*π*I*ζw^n + ∮ ζ in C(0, s), cauchyKernel C n (C.Ψ ζw) ζ := by
  have hs0 : 0 < s := (cert_R_pos C).trans hRs
  set O := certAnnulus C with hOdef
  have hO : IsOpen O := certAnnulus_isOpen C
  have hζwO : ζw ∈ O := mem_certAnnulus C (hRs.trans h1).le h2.le
  set D := dslope C.Ψ ζw with hDdef
  have hDdiff : DifferentiableOn ℂ D O := (differentiableOn_dslope (hO.mem_nhds hζwO)).2 C.holo
  have hfac (ζ : ℂ) : C.Ψ ζ - C.Ψ ζw = (ζ - ζw) * D ζ := by
    rw [← smul_eq_mul, sub_smul_dslope]
  have hDw : D ζw = deriv C.Ψ ζw := dslope_same _ _
  have hderw : deriv C.Ψ ζw ≠ 0 := C.deriv_ne ζw (hRs.trans h1) h2
  have hDne : ∀ ζ : ℂ, s ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → D ζ ≠ 0 := by
    intro ζ hs hζ1 hD0
    by_cases he : ζ = ζw
    · rw [he, hDw] at hD0; exact hderw hD0
    · have h0 : C.Ψ ζ - C.Ψ ζw = 0 := by rw [hfac, hD0, mul_zero]
      have heq : C.Ψ ζ = C.Ψ ζw := sub_eq_zero.mp h0
      rcases hζ1.lt_or_eq with hlt | heq1
      · exact he (C.inj ⟨hRs.trans_le hs, hlt⟩ ⟨hRs.trans h1, h2⟩ heq)
      · have := C.outer ζ heq1
        rw [heq] at this
        have := (C.maps_in ζw (hRs.trans h1) h2).1
        linarith
  set O' := O ∩ D ⁻¹' {0}ᶜ with hO'def
  have hO' : IsOpen O' := hDdiff.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton
  have hmemO' : ∀ ζ : ℂ, s ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → ζ ∈ O' := fun ζ h h' =>
    ⟨mem_certAnnulus C (hRs.le.trans h) h', hDne ζ h h'⟩
  have hζwO' : ζw ∈ O' := hmemO' ζw h1.le h2.le
  set H : ℂ → ℂ := fun ζ => ζ^n * deriv C.Ψ ζ * (D ζ)⁻¹ with hHdef
  have hHdiff : DifferentiableOn ℂ H O' := by
    intro ζ hζ
    have hζO : ζ ∈ O := hζ.1
    refine (((differentiableAt_id.pow n).mul (cert_deriv_differentiableAt C hζO)).mul
      ((hDdiff.differentiableAt (hO.mem_nhds hζO)).inv hζ.2)).differentiableWithinAt
  set K := dslope H ζw with hKdef
  have hKdiff : DifferentiableOn ℂ K O' := (differentiableOn_dslope (hO'.mem_nhds hζwO')).2 hHdiff
  have hHw : H ζw = ζw^n := by
    simp only [hHdef, hDw]; field_simp
  have hpt : ∀ ζ : ℂ, s ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → ζ ≠ ζw →
      cauchyKernel C n (C.Ψ ζw) ζ = K ζ + ζw^n * (ζ - ζw)⁻¹ := by
    intro ζ h h' hne
    have hD := hDne ζ h h'
    have hsub : ζ - ζw ≠ 0 := sub_ne_zero.mpr hne
    rw [hKdef, dslope_of_ne _ hne, slope_def_field, hHw, cauchyKernel, hfac]
    simp only [hHdef]
    field_simp
    ring
  have hKcont : ContinuousOn K {ζ : ℂ | s ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1} := fun ζ hζ =>
    (hKdiff.differentiableAt (hO'.mem_nhds (hmemO' ζ hζ.1 hζ.2))).continuousAt.continuousWithinAt
  have hsph (r : ℝ) (hr1 : s ≤ r) (hr2 : r ≤ 1) (hrw : r ≠ ‖ζw‖) :
      (∮ ζ in C(0, r), cauchyKernel C n (C.Ψ ζw) ζ) =
        (∮ ζ in C(0, r), K ζ) + ζw^n * ∮ ζ in C(0, r), (ζ - ζw)⁻¹ := by
    have hr0 : 0 ≤ r := hs0.le.trans hr1
    have hne' : ∀ ζ ∈ sphere (0:ℂ) r, ζ ≠ ζw := by
      intro ζ hζ he
      rw [mem_sphere_zero_iff_norm, he] at hζ
      exact hrw hζ.symm
    have hmem : ∀ ζ ∈ sphere (0:ℂ) r, s ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 := by
      intro ζ hζ
      rw [mem_sphere_zero_iff_norm.mp hζ]
      exact ⟨hr1, hr2⟩
    rw [circleIntegral.integral_congr hr0 (fun ζ hζ => hpt ζ (hmem ζ hζ).1 (hmem ζ hζ).2 (hne' ζ hζ))]
    rw [circleIntegral.integral_add, circleIntegral.integral_const_mul]
    · exact ContinuousOn.circleIntegrable hr0 (hKcont.mono fun ζ hζ => hmem ζ hζ)
    · refine ContinuousOn.circleIntegrable hr0 (continuousOn_const.mul ?_)
      exact (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => sub_ne_zero.mpr (hne' ζ hζ)
  rw [hsph 1 hs1 le_rfl h2.ne', hsph s le_rfl hs1 h1.ne]
  have hK : (∮ ζ in C(0, 1), K ζ) = ∮ ζ in C(0, s), K ζ := by
    refine circleIntegral_eq_of_differentiable_on_annulus_off_countable hs0 hs1 countable_empty
      (hKcont.mono fun ζ hζ => mem_closed_annulus_of hζ) ?_
    intro ζ hζ
    obtain ⟨h3,h4⟩ := mem_open_annulus_of hζ
    exact hKdiff.differentiableAt (hO'.mem_nhds (hmemO' ζ h3.le h4.le))
  have h1int : (∮ ζ in C(0, 1), (ζ - ζw)⁻¹) = 2*π*I :=
    circleIntegral.integral_sub_inv_of_mem_ball (by rw [mem_ball, dist_zero_right]; exact h2)
  have hsint : (∮ ζ in C(0, s), (ζ - ζw)⁻¹) = 0 := by
    have hne : ∀ ζ ∈ closedBall (0:ℂ) s, ζ - ζw ≠ 0 := by
      intro ζ hζ he
      rw [mem_closedBall, dist_zero_right, sub_eq_zero.mp he] at hζ
      linarith
    refine circleIntegral_eq_zero_of_differentiable_on_off_countable hs0.le countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ hne) ?_
    intro ζ hζ
    exact (differentiableAt_id.sub_const ζw).inv (hne ζ (ball_subset_closedBall hζ.1))
  rw [hK, h1int, hsint]
  ring


/-- Holomorphy of a Cauchy-type integral `w ↦ ∮_{|ζ|=1} φ(ζ) (γ(ζ) - w)⁻¹ dζ` on the unit disk
when `γ` maps the unit circle to the unit circle. -/
theorem hasDerivAt_circleIntegral_mul_inv_sub (φ γ : ℂ → ℂ)
    (hφ : ContinuousOn φ (sphere (0:ℂ) 1)) (hγc : ContinuousOn γ (sphere (0:ℂ) 1))
    (hγ : ∀ ζ ∈ sphere (0:ℂ) 1, ‖γ ζ‖ = 1) {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) :
    HasDerivAt (fun w => ∮ ζ in C(0, 1), φ ζ * (γ ζ - w)⁻¹)
      (∮ ζ in C(0, 1), φ ζ * ((γ ζ - w₀)^2)⁻¹) w₀ := by
  set d := (1 - ‖w₀‖)/2 with hddef
  have hd : 0 < d := by rw [hddef]; linarith
  have hcm : ∀ θ : ℝ, circleMap 0 1 θ ∈ sphere (0:ℂ) 1 := circleMap_mem_sphere 0 zero_le_one
  have hcφ : Continuous (fun θ => φ (circleMap 0 1 θ)) :=
    hφ.comp_continuous (continuous_circleMap 0 1) hcm
  have hcγ : Continuous (fun θ => γ (circleMap 0 1 θ)) :=
    hγc.comp_continuous (continuous_circleMap 0 1) hcm
  have hlow : ∀ x ∈ ball w₀ d, ∀ θ : ℝ, d ≤ ‖γ (circleMap 0 1 θ) - x‖ := by
    intro x hx θ
    have hx' : ‖x‖ ≤ ‖w₀‖ + d := by
      have := norm_le_norm_add_norm_sub' x w₀
      rw [mem_ball, dist_eq_norm] at hx
      linarith
    have h1 := hγ _ (hcm θ)
    have := norm_sub_norm_le (γ (circleMap 0 1 θ)) x
    rw [hddef] at hx' ⊢
    linarith
  have hne : ∀ x ∈ ball w₀ d, ∀ θ : ℝ, γ (circleMap 0 1 θ) - x ≠ 0 := fun x hx θ =>
    norm_pos_iff.mp (hd.trans_le (hlow x hx θ))
  simp only [circleIntegral, deriv_circleMap]
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun x θ => (circleMap 0 1 θ * I) • (φ (circleMap 0 1 θ) *
      ((γ (circleMap 0 1 θ) - x)^2)⁻¹))
    (bound := fun θ => ‖φ (circleMap 0 1 θ)‖ / d^2)
    (ball_mem_nhds w₀ hd) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [ball_mem_nhds w₀ hd] with x hx
    exact (Continuous.aestronglyMeasurable (by
      exact ((continuous_circleMap 0 1).mul continuous_const).smul
        (hcφ.mul ((hcγ.sub continuous_const).inv₀ (hne x hx)))))
  · exact Continuous.intervalIntegrable (((continuous_circleMap 0 1).mul continuous_const).smul
        (hcφ.mul ((hcγ.sub continuous_const).inv₀ (hne w₀ (mem_ball_self hd))))) _ _
  · exact (Continuous.aestronglyMeasurable (((continuous_circleMap 0 1).mul continuous_const).smul
        (hcφ.mul (((hcγ.sub continuous_const).pow 2).inv₀
          (fun θ => pow_ne_zero 2 (hne w₀ (mem_ball_self hd) θ))))))
  · filter_upwards with θ _ x hx
    have hl := hlow x hx θ
    have hpos : 0 < ‖γ (circleMap 0 1 θ) - x‖ := hd.trans_le hl
    rw [norm_smul, norm_mul, norm_circleMap_zero, norm_I, norm_mul, norm_inv, norm_pow, abs_one,
      one_mul, one_mul, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ hd.le hl 2)
  · exact (hcφ.norm.div_const _).intervalIntegrable _ _
  · filter_upwards with θ _ x hx
    have h1 := hasDerivAt_inv (hne x hx θ)
    have h2 := h1.comp_const_sub (γ (circleMap 0 1 θ)) x
    have h3 := (h2.const_mul (φ (circleMap 0 1 θ))).const_smul (circleMap 0 1 θ * I)
    convert h3 using 1
    simp

theorem projF_differentiableOn (C : SlitAnnulusCert b) (n : ℕ) :
    DifferentiableOn ℂ (projF C n) (ball (0:ℂ) 1) := by
  intro w hw
  rw [mem_ball, dist_zero_right] at hw
  have hsph : ∀ ζ ∈ sphere (0:ℂ) 1, ζ ∈ certAnnulus C := fun ζ hζ =>
    mem_certAnnulus C (by rw [mem_sphere_zero_iff_norm.mp hζ]; exact C.hR1.le)
      (by rw [mem_sphere_zero_iff_norm.mp hζ])
  have hφ : ContinuousOn (fun ζ : ℂ => ζ^n * deriv C.Ψ ζ) (sphere (0:ℂ) 1) := fun ζ hζ =>
    ((continuousAt_id.pow n).mul
      (cert_deriv_differentiableAt C (hsph ζ hζ)).continuousAt).continuousWithinAt
  have hγc : ContinuousOn C.Ψ (sphere (0:ℂ) 1) := fun ζ hζ =>
    (cert_differentiableAt C (hsph ζ hζ)).continuousAt.continuousWithinAt
  have hd := hasDerivAt_circleIntegral_mul_inv_sub (fun ζ => ζ^n * deriv C.Ψ ζ) C.Ψ hφ hγc
    (fun ζ hζ => C.outer ζ (mem_sphere_zero_iff_norm.mp hζ)) hw
  exact ((hd.const_mul (2*π*I)⁻¹).differentiableAt).differentiableWithinAt

/-- Size of the inner contour contribution. -/
theorem inner_contour_bound (C : SlitAnnulusCert b) (n : ℕ) {M : ℝ}
    (hM : ∀ ζ : ℂ, C.R ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → ‖deriv C.Ψ ζ‖ ≤ M)
    {s : ℝ} (hRs : C.R ≤ s) (hs1 : s ≤ 1) {w : ℂ} {d : ℝ} (hd : 0 < d)
    (hdist : ∀ ζ : ℂ, ‖ζ‖ = s → d ≤ ‖C.Ψ ζ - w‖) :
    ‖(2*π*I)⁻¹ * ∮ ζ in C(0, s), cauchyKernel C n w ζ‖ ≤ s^(n+1)*M/d := by
  have hs0 : 0 ≤ s := (cert_R_pos C).le.trans hRs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ((C.R : ℂ)) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (cert_R_pos C).le]) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (cert_R_pos C).le]; exact C.hR1.le))
  have hb : ∀ ζ ∈ sphere (0:ℂ) s, ‖cauchyKernel C n w ζ‖ ≤ s^n*M/d := by
    intro ζ hζ
    have hn := mem_sphere_zero_iff_norm.mp hζ
    have hl := hdist ζ hn
    have hpos : 0 < ‖C.Ψ ζ - w‖ := hd.trans_le hl
    rw [cauchyKernel, norm_mul, norm_mul, norm_pow, norm_inv, hn, ← div_eq_mul_inv]
    have hD := hM ζ (by rw [hn]; exact hRs) (by rw [hn]; exact hs1)
    calc s^n*‖deriv C.Ψ ζ‖/‖C.Ψ ζ - w‖ ≤ s^n*M/‖C.Ψ ζ - w‖ := by gcongr
      _ ≤ s^n*M/d := by gcongr
  have hI := circleIntegral.norm_integral_le_of_norm_le_const hs0 hb
  have h2pi : ‖(2*π*I : ℂ)⁻¹‖ = (2*π)⁻¹ := by
    rw [norm_inv]; congr 1; simp [abs_of_pos Real.pi_pos]
  rw [norm_mul, h2pi]
  calc (2*π)⁻¹ * ‖∮ ζ in C(0, s), cauchyKernel C n w ζ‖ ≤ (2*π)⁻¹ * (2*π*s*(s^n*M/d)) := by
        gcongr
    _ = s^(n+1)*M/d := by field_simp; ring


theorem one_add_inv_pow_le_exp (n : ℕ) (hn : 0 < n) : (1+1/(n:ℝ))^n ≤ Real.exp 1 := by
  have h := Real.add_one_le_exp (1/(n:ℝ))
  calc (1+1/(n:ℝ))^n ≤ (Real.exp (1/n))^n := by gcongr; linarith
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp

/-- The Hardy step on the disk of radius `ρ < 1`: a function holomorphic on the unit disk with the
three boundary estimates gives a polynomial approximant of `(z - r)⁻¹` on `[0, b]`. -/
theorem rescaled_hardy (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (ball (0:ℂ) 1)) (z : ℂ)
    (b T ds u p Bc ρ : ℝ) (hb0 : 0 ≤ b) (hzT : ‖z‖ ≤ T)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hρT : (1+T)/2 ≤ ρ) (hρb : (1+b)/2 ≤ ρ)
    (hds : 0 < ds) (hu : 0 < u) (hBc0 : 0 ≤ Bc) (hFz : u ≤ ‖F z‖)
    (hslit : ∀ w ∈ slitSet b, ds ≤ ‖z - w‖ ∧ ‖F w‖ ≤ p)
    (hcirc : ∀ w : ℂ, ‖w‖ = ρ → ‖F w‖ ≤ Bc) (N : ℕ) :
    ∃ c : ℕ → ℂ,
      (∑ j ∈ Finset.range N, ‖c j‖^2) ≤ ((ρ^N)⁻¹ * ((1 + Bc/u)/((1-T)/(1+T))))^2 ∧
      ∀ r ∈ Icc (0:ℝ) b, ‖(z - r)⁻¹ - ∑ j ∈ Finset.range N, c j * (r:ℂ)^j‖ ≤
        ρ⁻¹*(p/(u*ds) + ((1 + Bc/u)/((1-T)/(1+T)))*(b/ρ)^N/(1-b/ρ)) := by
  have hT0 : 0 ≤ T := (norm_nonneg z).trans hzT
  have hT1 : T < 1 := by linarith
  set d₁ := (1-T)/(1+T) with hd₁def
  have hd₁ : 0 < d₁ := by rw [hd₁def]; apply div_pos <;> linarith
  have hzρ : ‖z‖ < ρ := hzT.trans_lt (by linarith)
  have hρne : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have hbρ : b/ρ < 1 := by rw [div_lt_one hρ0]; linarith
  have hρinv : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
  let RH : ℝ≥0 := ((1+ρ⁻¹)/2).toNNReal
  let SH : ℝ≥0 := (ρ⁻¹).toNNReal
  have hRH : (1:ℝ≥0) < RH := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith)]; push_cast; linarith
  have hRSH : RH < SH := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)]
    linarith
  have hdiff : DifferentiableOn ℂ (fun w => F ((ρ:ℂ)*w)) (ball 0 (SH:ℝ)) := by
    refine hF.comp ((differentiableOn_const _).mul differentiableOn_id) ?_
    intro w hw
    rw [mem_ball, dist_zero_right, Real.coe_toNNReal _ (by linarith)] at hw
    simp only [mem_ball, dist_zero_right]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    calc ρ*‖w‖ < ρ*ρ⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hρ0.ne'
  have hzz : (ρ:ℂ)*(z/ρ) = z := mul_div_cancel₀ z hρne
  have hnz : ‖z/(ρ:ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le, div_lt_one hρ0]; exact hzρ
  have hFz' : u ≤ ‖(fun w => F ((ρ:ℂ)*w)) (z/(ρ:ℂ))‖ := by
    change u ≤ ‖F ((ρ:ℂ)*(z/ρ))‖
    rw [hzz]; exact hFz
  have hHslit : ∀ w : ℂ, ‖w‖ ≤ b/ρ → w.im = 0 → 0 ≤ w.re →
      ds ≤ ‖z/(ρ:ℂ) - w‖ ∧ ‖(fun w => F ((ρ:ℂ)*w)) w‖ ≤ p := by
    intro w hw him hre
    have hmem : (ρ:ℂ)*w ∈ slitSet b := by
      refine ⟨by simp [him], by simp; positivity, ?_⟩
      have h1 : ((ρ:ℂ)*w).re ≤ ‖(ρ:ℂ)*w‖ := Complex.re_le_norm _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at h1
      have h2 : ρ*‖w‖ ≤ b := by rwa [le_div_iff₀' hρ0] at hw
      linarith
    refine ⟨?_, (hslit _ hmem).2⟩
    have heq : z/(ρ:ℂ) - w = (z - (ρ:ℂ)*w)/ρ := by field_simp
    rw [heq, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le, le_div_iff₀ hρ0]
    have h1 := (hslit _ hmem).1
    have h2 := mul_le_mul_of_nonneg_left hρ1.le hds.le
    linarith
  have hHbd : ∀ w : ℂ, ‖w‖ = 1 → d₁ ≤ ‖z/(ρ:ℂ) - w‖ ∧ ‖(fun w => F ((ρ:ℂ)*w)) w‖ ≤ Bc := by
    intro w hw
    refine ⟨?_, hcirc _ (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, hw,
      mul_one])⟩
    have h1 := norm_sub_norm_le w (z/(ρ:ℂ))
    rw [norm_sub_rev, hw, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at h1
    have h2 : ‖z‖/ρ ≤ 2*T/(1+T) := by
      rw [div_le_div_iff₀ hρ0 (by linarith)]
      have := mul_le_mul_of_nonneg_left hρT (by linarith : (0:ℝ) ≤ 2*T)
      nlinarith [norm_nonneg z]
    have h3 : d₁ = 1 - 2*T/(1+T) := by rw [hd₁def]; field_simp; ring
    linarith
  obtain ⟨c,hc,herr⟩ := Paper1Revision34.hardy_polynomial_of_cauchy_quotient
    (fun w => F ((ρ:ℂ)*w)) (z/(ρ:ℂ)) RH SH (b/ρ) u p Bc ds d₁ hRH hRSH
    (by positivity) hbρ hnz hu hBc0 hds hd₁ hdiff hFz' hHslit hHbd N
  set A := (1 + Bc/u)/d₁ with hAdef
  refine ⟨fun j => c j * ((ρ:ℂ)^(j+1))⁻¹, ?_, ?_⟩
  · have hρN : 0 < ρ^N := pow_pos hρ0 N
    calc (∑ j ∈ Finset.range N, ‖c j * ((ρ:ℂ)^(j+1))⁻¹‖^2)
        ≤ ∑ j ∈ Finset.range N, ((ρ^N)⁻¹)^2 * ‖c j‖^2 := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          have hk : (ρ^(j+1))⁻¹ ≤ (ρ^N)⁻¹ :=
            inv_anti₀ (pow_pos hρ0 N) (pow_le_pow_of_le_one hρ0.le hρ1.le hj)
          have hk2 : ((ρ^(j+1))⁻¹)^2 ≤ ((ρ^N)⁻¹)^2 := pow_le_pow_left₀ (by positivity) hk 2
          rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le, mul_pow]
          calc ‖c j‖^2 * ((ρ^(j+1))⁻¹)^2 = ((ρ^(j+1))⁻¹)^2 * ‖c j‖^2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
      _ = ((ρ^N)⁻¹)^2 * ∑ j ∈ Finset.range N, ‖c j‖^2 := by rw [Finset.mul_sum]
      _ ≤ ((ρ^N)⁻¹)^2 * A^2 := by gcongr
      _ = _ := by ring
  · intro r hr
    have hr' : r/ρ ∈ Icc (0:ℝ) (b/ρ) :=
      ⟨div_nonneg hr.1 hρ0.le, div_le_div_of_nonneg_right hr.2 hρ0.le⟩
    have he := herr (r/ρ) hr'
    have hid : (z - (r:ℂ))⁻¹ - ∑ j ∈ Finset.range N, c j * ((ρ:ℂ)^(j+1))⁻¹ * (r:ℂ)^j =
        (ρ:ℂ)⁻¹ * ((z/(ρ:ℂ) - ((r/ρ : ℝ) : ℂ))⁻¹ -
          ∑ j ∈ Finset.range N, c j * ((r/ρ : ℝ) : ℂ)^j) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      · push_cast
        rw [div_sub_div_same, inv_div]
        field_simp
      · refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        rw [div_pow, pow_succ]
        field_simp
    rw [hid, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
    gcongr


/-- The degree-`n` approximant of Lemma B, from the Cauchy projection `F_n` and the Hardy step on
the disk of radius `exp (-1/N)`. -/
theorem degree_approximant (C : SlitAnnulusCert b) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ ζ : ℂ, C.R ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → ‖deriv C.Ψ ζ‖ ≤ M)
    {ζ₁ : ℂ} {T ds : ℝ} (hRt : C.R < ‖ζ₁‖) (ht1 : ‖ζ₁‖ < 1)
    (hzT : ‖C.Ψ ζ₁‖ ≤ T) (hds : 0 < ds) (hdsz : ∀ w ∈ slitSet b, ds ≤ ‖C.Ψ ζ₁ - w‖)
    (n : ℕ) (hn : 0 < n) (hn1 : M*(C.R/n) ≤ ds/2) (hn2 : M*(C.R/n) ≤ (1-b)/4)
    (hn3 : C.R*(1+1/(n:ℝ)) < ‖ζ₁‖) (hn4 : 4*Real.exp 1*M*C.R^n ≤ ds*‖ζ₁‖^n)
    (N : ℕ) (hN : 0 < N) (hNρ : max ((1+T)/2) ((1+b)/2) ≤ 1 - 1/(N:ℝ)) :
    ∃ c : ℕ → ℂ,
      (∑ j ∈ Finset.range N, ‖c j‖^2) ≤
        (Real.exp 1 * ((1 + (1+4*M/(1-b))/(‖ζ₁‖^n/2))/((1-T)/(1+T))))^2 ∧
      ∀ r ∈ Icc (0:ℝ) b, ‖(C.Ψ ζ₁ - r)⁻¹ - ∑ j ∈ Finset.range N, c j * (r:ℂ)^j‖ ≤
        2*((C.R*(1+1/(n:ℝ)))^(n+1)*M/(C.slit_c*(C.R/n)^2)/((‖ζ₁‖^n/2)*ds) +
          (1 + (1+4*M/(1-b))/(‖ζ₁‖^n/2))/((1-T)/(1+T)) * (b^N*Real.exp 1) * ((1+b)/(1-b))) := by
  have hR := cert_R_pos C
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set s := C.R*(1+1/(n:ℝ)) with hsdef
  have hsR : s - C.R = C.R/n := by rw [hsdef]; ring
  have hRs : C.R < s := by
    have : 0 < C.R/n := by positivity
    linarith
  have hs1 : s < 1 := hn3.trans ht1
  have hs0 : 0 < s := hR.trans hRs
  have ht0 : 0 < ‖ζ₁‖ := hR.trans hRt
  have hb1' : 0 < 1 - b := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hnear : ∀ ζ : ℂ, ‖ζ‖ = s → ∃ w ∈ slitSet b, ‖C.Ψ ζ - w‖ ≤ M*(C.R/n) := by
    intro ζ hζ
    obtain ⟨w,hw,hle⟩ := cert_near_slit C hM (ζ := ζ) (by rw [hζ]; exact hRs.le)
      (by rw [hζ]; exact hs1.le)
    exact ⟨w,hw,by rwa [hζ, hsR] at hle⟩
  have hspow : s^(n+1) ≤ Real.exp 1 * C.R^n := by
    calc s^(n+1) ≤ s^n := pow_le_pow_of_le_one hs0.le hs1.le (Nat.le_succ n)
      _ = C.R^n*(1+1/(n:ℝ))^n := by rw [hsdef, mul_pow]
      _ ≤ C.R^n*Real.exp 1 := by gcongr; exact one_add_inv_pow_le_exp n hn
      _ = _ := by ring
  have hspow1 : s^(n+1) ≤ 1 := pow_le_one₀ hs0.le hs1.le
  clear_value s
  -- the value at `Ψ ζ₁`
  have hFz : ‖ζ₁‖^n/2 ≤ ‖projF C n (C.Ψ ζ₁)‖ := by
    have hres := cauchyKernel_residue C n hRs hs1.le hn3 ht1
    have hdist : ∀ ζ : ℂ, ‖ζ‖ = s → ds/2 ≤ ‖C.Ψ ζ - C.Ψ ζ₁‖ := by
      intro ζ hζ
      obtain ⟨w,hw,hle⟩ := hnear ζ hζ
      have h1 := hdsz w hw
      have h2 := norm_sub_le_norm_sub_add_norm_sub (C.Ψ ζ₁) (C.Ψ ζ) w
      rw [norm_sub_rev (C.Ψ ζ₁) (C.Ψ ζ)] at h2
      linarith
    have hin := inner_contour_bound C n hM hRs.le hs1.le (by linarith : 0 < ds/2) hdist
    have hval : projF C n (C.Ψ ζ₁) =
        ζ₁^n + (2*π*I)⁻¹ * ∮ ζ in C(0, s), cauchyKernel C n (C.Ψ ζ₁) ζ := by
      rw [projF, hres]
      field_simp
    rw [hval]
    have h3 := norm_sub_norm_le (ζ₁^n) (-((2*π*I)⁻¹ * ∮ ζ in C(0, s), cauchyKernel C n (C.Ψ ζ₁) ζ))
    rw [sub_neg_eq_add, norm_neg, norm_pow] at h3
    have h4 : s^(n+1)*M/(ds/2) ≤ ‖ζ₁‖^n/2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hspow hM0]
    linarith
  -- values on the slit
  have hslitF : ∀ w ∈ slitSet b, ‖projF C n w‖ ≤ s^(n+1)*M/(C.slit_c*(C.R/n)^2) := by
    intro w hw
    have hwn := norm_le_of_mem_slitSet hw
    have hne : ∀ ζ : ℂ, s ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → C.Ψ ζ ≠ w := by
      intro ζ h1 h2 he
      rcases h2.lt_or_eq with h3 | h3
      · exact (C.maps_in ζ (hRs.trans_le h1) h3).2 (he ▸ hw)
      · have := C.outer ζ h3; rw [he] at this; linarith
    have hd : 0 < C.slit_c*(C.R/n)^2 := by have := C.slit_pos; positivity
    have hdist : ∀ ζ : ℂ, ‖ζ‖ = s → C.slit_c*(C.R/n)^2 ≤ ‖C.Ψ ζ - w‖ := by
      intro ζ hζ
      have := C.slit_dist ζ (by rw [hζ]; exact hRs.le) (by rw [hζ]; exact hs1.le) w hw
      rwa [hζ, hsR] at this
    rw [projF, cauchyKernel_deform C n w hRs.le hs1.le hne]
    exact inner_contour_bound C n hM hRs.le hs1.le hd hdist
  -- the Hardy radius
  set ρ := Real.exp (-1/(N:ℝ)) with hρdef
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hρ1 : ρ < 1 := by
    rw [hρdef, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos (by norm_num) hNpos)
  have hρlow : 1 - 1/(N:ℝ) ≤ ρ := by
    have := Real.add_one_le_exp (-1/(N:ℝ))
    rw [hρdef]
    have he : -1/(N:ℝ) = -(1/N) := by ring
    linarith
  have hρN : ρ^N = Real.exp (-1) := by
    rw [hρdef, ← Real.exp_nat_mul]; congr 1; field_simp
  have hρNinv : (ρ^N)⁻¹ = Real.exp 1 := by rw [hρN, Real.exp_neg, inv_inv]
  clear_value ρ
  have hρT : (1+T)/2 ≤ ρ := (le_max_left _ _).trans (hNρ.trans hρlow)
  have hρb : (1+b)/2 ≤ ρ := (le_max_right _ _).trans (hNρ.trans hρlow)
  -- values on the circle of radius ρ
  have hcircF : ∀ w : ℂ, ‖w‖ = ρ → ‖projF C n w‖ ≤ 1+4*M/(1-b) := by
    intro w hw
    have hsmall : ∀ ζ : ℂ, ‖ζ‖ = s → ‖C.Ψ ζ‖ ≤ b + (1-b)/4 := by
      intro ζ hζ
      obtain ⟨w0,hw0,hle⟩ := hnear ζ hζ
      have := norm_le_of_mem_slitSet hw0
      have := norm_le_norm_add_norm_sub' (C.Ψ ζ) w0
      linarith
    have hdist : ∀ ζ : ℂ, ‖ζ‖ = s → (1-b)/4 ≤ ‖C.Ψ ζ - w‖ := by
      intro ζ hζ
      have h1 := hsmall ζ hζ
      have h2 := norm_sub_norm_le w (C.Ψ ζ)
      rw [norm_sub_rev] at h2
      linarith
    have hin := inner_contour_bound C n hM hRs.le hs1.le (w := w) (by linarith) hdist
    have hin' : s^(n+1)*M/((1-b)/4) ≤ 4*M/(1-b) := by
      rw [div_le_div_iff₀ (by linarith) hb1']
      nlinarith [mul_le_mul_of_nonneg_left hspow1 hM0]
    have h4M : 0 ≤ 4*M/(1-b) := by positivity
    by_cases hcase : ∃ ζw : ℂ, s < ‖ζw‖ ∧ ‖ζw‖ < 1 ∧ C.Ψ ζw = w
    · obtain ⟨ζw,h1,h2,rfl⟩ := hcase
      have hres := cauchyKernel_residue C n hRs hs1.le h1 h2
      have hval : projF C n (C.Ψ ζw) =
          ζw^n + (2*π*I)⁻¹ * ∮ ζ in C(0, s), cauchyKernel C n (C.Ψ ζw) ζ := by
        rw [projF, hres]; field_simp
      rw [hval]
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow]
      have : ‖ζw‖^n ≤ 1 := pow_le_one₀ (norm_nonneg _) h2.le
      linarith
    · simp only [not_exists, not_and] at hcase
      have hne : ∀ ζ : ℂ, s ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → C.Ψ ζ ≠ w := by
        intro ζ h1 h2 he
        rcases h1.lt_or_eq with h3 | h3
        · rcases h2.lt_or_eq with h4 | h4
          · exact hcase ζ h3 h4 he
          · have := C.outer ζ h4; rw [he, hw] at this; linarith
        · have := hsmall ζ h3.symm; rw [he, hw] at this; linarith
      rw [projF, cauchyKernel_deform C n w hRs.le hs1.le hne]
      linarith
  have hBc0 : 0 ≤ 1+4*M/(1-b) := by positivity
  obtain ⟨c,hc,herr⟩ := rescaled_hardy (projF C n) (projF_differentiableOn C n) (C.Ψ ζ₁) b T ds
    (‖ζ₁‖^n/2) (s^(n+1)*M/(C.slit_c*(C.R/n)^2)) (1+4*M/(1-b)) ρ hb0 hzT hρ0 hρ1 hρT hρb hds
    (by positivity) hBc0 hFz (fun w hw => ⟨hdsz w hw, hslitF w hw⟩) hcircF N
  -- simplify the radius factors
  set A := (1 + (1+4*M/(1-b))/(‖ζ₁‖^n/2))/((1-T)/(1+T)) with hAdef
  have hT1 : T < 1 := by linarith [le_max_left ((1+T)/2) ((1+b)/2), hρ1]
  have hT0 : 0 ≤ T := (norm_nonneg _).trans hzT
  have hA0 : 0 ≤ A := by
    rw [hAdef]; apply div_nonneg (by positivity); apply div_nonneg <;> linarith
  refine ⟨c, by rw [← hρNinv]; exact hc, ?_⟩
  intro r hr
  refine (herr r hr).trans ?_
  have hP : 0 ≤ s^(n+1)*M/(C.slit_c*(C.R/n)^2)/((‖ζ₁‖^n/2)*ds) := by
    have := C.slit_pos; positivity
  have hbρN : (b/ρ)^N = b^N*Real.exp 1 := by rw [div_pow, div_eq_mul_inv, hρNinv]
  have hden : (1-b)/(1+b) ≤ 1 - b/ρ := by
    have h1 : b/ρ ≤ 2*b/(1+b) := by
      rw [div_le_div_iff₀ hρ0 (by linarith)]; nlinarith
    have h2 : (1-b)/(1+b) = 1 - 2*b/(1+b) := by field_simp; ring
    linarith
  have hden0 : 0 < (1-b)/(1+b) := by apply div_pos <;> linarith
  have hfrac : 1/(1-b/ρ) ≤ (1+b)/(1-b) := by
    have := one_div_le_one_div_of_le hden0 hden
    rwa [one_div_div] at this
  have hρinv : ρ⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hρ0 (by norm_num)]; linarith
  have htail : A*(b/ρ)^N/(1-b/ρ) ≤ A*(b^N*Real.exp 1)*((1+b)/(1-b)) := by
    rw [hbρN, div_eq_mul_one_div]
    gcongr
  have hin0 : 0 ≤ s^(n+1)*M/(C.slit_c*(C.R/n)^2)/((‖ζ₁‖^n/2)*ds) + A*(b/ρ)^N/(1-b/ρ) := by
    have : 0 < 1 - b/ρ := hden0.trans_le hden
    positivity
  calc ρ⁻¹*(s^(n+1)*M/(C.slit_c*(C.R/n)^2)/((‖ζ₁‖^n/2)*ds) + A*(b/ρ)^N/(1-b/ρ))
      ≤ 2*(s^(n+1)*M/(C.slit_c*(C.R/n)^2)/((‖ζ₁‖^n/2)*ds) + A*(b/ρ)^N/(1-b/ρ)) :=
        mul_le_mul_of_nonneg_right hρinv hin0
    _ ≤ _ := by gcongr


/-- The scalar rate step: at the rounded contour degree, the two degree-indexed terms are bounded by
`B^(1-h) δ^h log²(B/δ)` with an explicit constant. -/
theorem lemmaB_rate_arith (R B δ h K₁ : ℝ) (hR : 0 < R) (hR1 : R < 1) (hδ : 0 < δ)
    (hδB : δ ≤ B/2) (hh : h ∈ Icc (0:ℝ) 1) (hK : 0 ≤ K₁) :
    let n := ⌈Real.log (δ/B)/Real.log R⌉₊
    K₁*(δ/(R^(1-h))^n + B*(R/R^(1-h))^n*(n:ℝ)^2) ≤
      K₁*(R⁻¹/(Real.log 2)^2 + (1/(-Real.log R) + 1/Real.log 2)^2) *
        B^(1-h)*δ^h*(Real.log (B/δ))^2 := by
  intro n
  have hB : 0 < B := by linarith
  have hδB' : δ < B := by linarith
  have hratio := div_pos hδ hB
  have hratio1 := (div_lt_one hB).2 hδB'
  obtain ⟨_,hlo,hhi⟩ := Paper1Revision34.rounded_annulus_degree R (δ/B) hR hR1 hratio hratio1
  have hbal := Paper1Revision32.annulus_hardy_power_balance R B δ h n hR hB hδ hh hlo hhi
  have hlogR := Real.log_neg hR hR1
  have hpos : 0 < Real.log (δ/B)/Real.log R :=
    div_pos_of_neg_of_neg (Real.log_neg hratio hratio1) hlogR
  set L := Real.log (B/δ) with hLdef
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
  have hL : 0 < L := hl2.trans_le hL2
  have hn' : (n:ℝ) ≤ L/(-Real.log R)+1 := by
    have he : Real.log (δ/B)/Real.log R = L/(-Real.log R) := by
      rw [hLdef, Real.log_div hδ.ne' hB.ne', Real.log_div hB.ne' hδ.ne', div_neg, ← neg_div]
      congr 1
      ring
    rw [← he]
    exact (Nat.ceil_lt_add_one hpos.le).le
  have hnL : (n:ℝ) ≤ L*(1/(-Real.log R) + 1/Real.log 2) := by
    have h1 : 1 ≤ L/Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    calc (n:ℝ) ≤ L/(-Real.log R)+1 := hn'
      _ ≤ L/(-Real.log R) + L/Real.log 2 := by linarith
      _ = L*(1/(-Real.log R) + 1/Real.log 2) := by ring
  have hn2 : (n:ℝ)^2 ≤ L^2*(1/(-Real.log R) + 1/Real.log 2)^2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg n) hnL 2
  have hRh : R^(h-1) ≤ R⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hR hR1.le (by linarith [hh.1])
  have hRL : R⁻¹ ≤ R⁻¹/(Real.log 2)^2 * L^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : (Real.log 2)^2 ≤ L^2 := pow_le_pow_left₀ hl2.le hL2 2
    have hRi : 0 < R⁻¹ := inv_pos.mpr hR
    nlinarith
  have hpow : 0 ≤ B^(1-h)*δ^h := by positivity
  calc K₁*(δ/(R^(1-h))^n + B*(R/R^(1-h))^n*(n:ℝ)^2)
      ≤ K₁*((R^(h-1)+(n:ℝ)^2)*(B^(1-h)*δ^h)) := mul_le_mul_of_nonneg_left hbal hK
    _ ≤ K₁*((R⁻¹/(Real.log 2)^2 * L^2 + L^2*(1/(-Real.log R) + 1/Real.log 2)^2)*
          (B^(1-h)*δ^h)) := by gcongr; linarith
    _ = _ := by ring


/-- The annular coordinate of a point `ζ` of the certificate annulus. -/
noncomputable def annularCoord (C : SlitAnnulusCert b) (ζ : ℂ) : ℝ :=
  (Real.log ‖ζ‖ - Real.log C.R)/(Real.log 1 - Real.log C.R)

theorem annularCoord_mem (C : SlitAnnulusCert b) {ζ : ℂ} (h1 : C.R < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    annularCoord C ζ ∈ Icc (0:ℝ) 1 := by
  have hR := cert_R_pos C
  have hl := Real.log_lt_log hR h1
  have hl2 := Real.log_lt_log (hR.trans h1) h2
  have hlR := Real.log_neg hR C.hR1
  rw [annularCoord, Real.log_one]
  rw [Real.log_one] at hl2
  constructor
  · apply div_nonneg <;> linarith
  · rw [div_le_one (by linarith)]; linarith

theorem rpow_one_sub_annularCoord (C : SlitAnnulusCert b) {ζ : ℂ} (h1 : C.R < ‖ζ‖) :
    C.R^(1 - annularCoord C ζ) = ‖ζ‖ := by
  have hR := cert_R_pos C
  have hlR := Real.log_neg hR C.hR1
  rw [Real.rpow_def_of_pos hR, annularCoord, Real.log_one]
  have hne : Real.log C.R ≠ 0 := hlR.ne
  have : Real.log C.R * (1 - (Real.log ‖ζ‖ - Real.log C.R)/(0 - Real.log C.R)) = Real.log ‖ζ‖ := by
    field_simp; ring
  rw [this, Real.exp_log (hR.trans h1)]

/-- The constant of the degree-indexed bound in Lemma B. -/
noncomputable def lemmaBConst (C : SlitAnnulusCert b) (M T ds : ℝ) : ℝ :=
  max (3*Real.exp 1*(1+4*M/(1-b))/((1-T)/(1+T)))
    (2*(2*Real.exp 1*M/(C.slit_c*C.R^2*ds) +
      3*(1+4*M/(1-b))*Real.exp 1*(1+b)/(((1-T)/(1+T))*(1-b))))

theorem lemmaBConst_nonneg (C : SlitAnnulusCert b) {M T ds : ℝ} (hb1 : b < 1) (hM : 0 ≤ M)
    (hT0 : 0 ≤ T) (hT1 : T < 1) : 0 ≤ lemmaBConst C M T ds := by
  have : 0 < 1 - b := by linarith
  have : 0 < (1-T)/(1+T) := by apply div_pos <;> linarith
  exact le_trans (by positivity) (le_max_left _ _)

/-- Lemma B at a fixed admissible contour degree `n`: the coefficient norm and the uniform error
combine to at most `K₁ (δ |ζ₁|^(-n) + B n² (R/|ζ₁|)^n)`. -/
theorem degree_bound (C : SlitAnnulusCert b) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {M : ℝ} (hM1 : 1 ≤ M) (hM : ∀ ζ : ℂ, C.R ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → ‖deriv C.Ψ ζ‖ ≤ M)
    {ζ₁ : ℂ} {T ds : ℝ} (hRt : C.R < ‖ζ₁‖) (ht1 : ‖ζ₁‖ < 1) (hT1 : T < 1)
    (hzT : ‖C.Ψ ζ₁‖ ≤ T) (hds : 0 < ds) (hdsz : ∀ w ∈ slitSet b, ds ≤ ‖C.Ψ ζ₁ - w‖)
    (n : ℕ) (hn : 0 < n) (hn1 : M*(C.R/n) ≤ ds/2) (hn2 : M*(C.R/n) ≤ (1-b)/4)
    (hn3 : C.R*(1+1/(n:ℝ)) < ‖ζ₁‖) (hn4 : 4*Real.exp 1*M*C.R^n ≤ ds*‖ζ₁‖^n)
    {k : ℕ} (hk : b^k < C.R) {N₀ : ℕ} (hN₀ : 1/(1 - max ((1+T)/2) ((1+b)/2)) < N₀)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ (N : ℕ) (c : ℕ → ℂ) (A ε : ℝ), 0 ≤ A ∧ (∑ j ∈ Finset.range N, ‖c j‖^2) ≤ A^2 ∧
      (∀ r ∈ Icc (0:ℝ) b, ‖(C.Ψ ζ₁ - r)⁻¹ - ∑ j ∈ Finset.range N, c j * (r:ℂ)^j‖ ≤ ε) ∧
      δ*A + B*ε ≤ lemmaBConst C M T ds * (δ/‖ζ₁‖^n + B*(C.R^n/‖ζ₁‖^n)*(n:ℝ)^2) := by
  have hR := cert_R_pos C
  have hb1' : 0 < 1 - b := by linarith
  have hT0 : 0 ≤ T := (norm_nonneg _).trans hzT
  have ht0 : 0 < ‖ζ₁‖ := hR.trans hRt
  set ρ₀ := max ((1+T)/2) ((1+b)/2) with hρ₀def
  have hρ₀ : ρ₀ < 1 := max_lt (by linarith) (by linarith)
  set N := k*n + N₀ + 1 with hNdef
  have hN : 0 < N := by omega
  have hNρ : ρ₀ ≤ 1 - 1/(N:ℝ) := by
    have hρ' : 0 < 1 - ρ₀ := by linarith
    have hNN : (N₀:ℝ) ≤ N := by rw [hNdef]; push_cast; nlinarith
    have h1 : 1/(1-ρ₀) < N := hN₀.trans_le hNN
    have h2 : 1/(N:ℝ) < 1 - ρ₀ := by
      rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hρ'] at h1; linarith
    linarith
  obtain ⟨c,hc,herr⟩ := degree_approximant C hb0 hb1 hM1 hM hRt ht1 hzT hds hdsz n hn hn1 hn2
    hn3 hn4 N hN hNρ
  have hn1' : 1 ≤ n := hn
  set Bc := 1+4*M/(1-b) with hBcdef
  have hBc : 1 ≤ Bc := by have : 0 ≤ 4*M/(1-b) := by positivity
                          linarith
  set d₁ := (1-T)/(1+T) with hd₁def
  have hd₁ : 0 < d₁ := by apply div_pos <;> linarith
  set Kc := 3*Real.exp 1*Bc/d₁ with hKcdef
  set Ke := 2*(2*Real.exp 1*M/(C.slit_c*C.R^2*ds) + 3*Bc*Real.exp 1*(1+b)/(d₁*(1-b))) with hKedef
  have hK₁ : lemmaBConst C M T ds = max Kc Ke := rfl
  rw [hK₁]
  clear_value Kc Ke d₁ Bc
  set t := ‖ζ₁‖ with htdef
  have hx : 0 < t^n := pow_pos ht0 n
  have hx1 : t^n ≤ 1 := pow_le_one₀ ht0.le ht1.le
  have hy : 0 < C.R^n := pow_pos hR n
  set s := C.R*(1+1/(n:ℝ)) with hsdef
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := hn3.trans ht1
  have hspow : s^(n+1) ≤ Real.exp 1 * C.R^n := by
    calc s^(n+1) ≤ s^n := pow_le_pow_of_le_one hs0.le hs1.le (Nat.le_succ n)
      _ = C.R^n*(1+1/(n:ℝ))^n := by rw [hsdef, mul_pow]
      _ ≤ C.R^n*Real.exp 1 := by gcongr; exact one_add_inv_pow_le_exp n hn
      _ = _ := by ring
  have hbN : b^N ≤ C.R^n := by
    calc b^N ≤ b^(k*n) := pow_le_pow_of_le_one hb0 hb1.le (by rw [hNdef]; omega)
      _ = (b^k)^n := pow_mul b k n
      _ ≤ C.R^n := pow_le_pow_left₀ (pow_nonneg hb0 k) hk.le n
  have hsc := C.slit_pos
  have hAx : (1 + Bc/(t^n/2))/d₁ ≤ 3*Bc/(d₁*t^n) := by
    have h1 : 1 + Bc/(t^n/2) = (t^n + 2*Bc)/t^n := by field_simp
    rw [h1, div_div, mul_comm (t^n) d₁]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hA0 : 0 ≤ (1 + Bc/(t^n/2))/d₁ := by positivity
  have hn2 : (1:ℝ) ≤ (n:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn1')
  have hyx : 0 ≤ C.R^n/t^n := by positivity
  have hP : s^(n+1)*M/(C.slit_c*(C.R/n)^2)/((t^n/2)*ds) ≤
      (2*Real.exp 1*M/(C.slit_c*C.R^2*ds))*((n:ℝ)^2*(C.R^n/t^n)) := by
    have e1 : s^(n+1)*M/(C.slit_c*(C.R/n)^2)/((t^n/2)*ds) =
        s^(n+1)*(2*M*(n:ℝ)^2/(C.slit_c*C.R^2*ds*t^n)) := by field_simp
    have e2 : (2*Real.exp 1*M/(C.slit_c*C.R^2*ds))*((n:ℝ)^2*(C.R^n/t^n)) =
        (Real.exp 1*C.R^n)*(2*M*(n:ℝ)^2/(C.slit_c*C.R^2*ds*t^n)) := by field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hspow (by positivity)
  have hQ : (1 + Bc/(t^n/2))/d₁*(b^N*Real.exp 1)*((1+b)/(1-b)) ≤
      (3*Bc*Real.exp 1*(1+b)/(d₁*(1-b)))*((n:ℝ)^2*(C.R^n/t^n)) := by
    calc (1 + Bc/(t^n/2))/d₁*(b^N*Real.exp 1)*((1+b)/(1-b))
        ≤ 3*Bc/(d₁*t^n)*(C.R^n*Real.exp 1)*((1+b)/(1-b)) := by gcongr
      _ = (3*Bc*Real.exp 1*(1+b)/(d₁*(1-b)))*(C.R^n/t^n) := by field_simp
      _ ≤ (3*Bc*Real.exp 1*(1+b)/(d₁*(1-b)))*((n:ℝ)^2*(C.R^n/t^n)) := by
        gcongr; nlinarith
  have hε : 2*(s^(n+1)*M/(C.slit_c*(C.R/n)^2)/((t^n/2)*ds) +
      (1 + Bc/(t^n/2))/d₁*(b^N*Real.exp 1)*((1+b)/(1-b))) ≤ Ke*((n:ℝ)^2*(C.R^n/t^n)) := by
    have := add_le_add hP hQ
    rw [hKedef]; linarith
  have hAc : Real.exp 1 * ((1 + Bc/(t^n/2))/d₁) ≤ Kc/t^n := by
    rw [hKcdef]
    calc Real.exp 1 * ((1 + Bc/(t^n/2))/d₁) ≤ Real.exp 1 * (3*Bc/(d₁*t^n)) := by gcongr
      _ = _ := by field_simp
  refine ⟨N, c, Real.exp 1 * ((1 + Bc/(t^n/2))/d₁),
    2*(s^(n+1)*M/(C.slit_c*(C.R/n)^2)/((t^n/2)*ds) +
      (1 + Bc/(t^n/2))/d₁*(b^N*Real.exp 1)*((1+b)/(1-b))),
    by positivity, hc, herr, ?_⟩
  show δ*(Real.exp 1 * ((1 + Bc/(t^n/2))/d₁)) +
      B*(2*(s^(n+1)*M/(C.slit_c*(C.R/n)^2)/((t^n/2)*ds) +
        (1 + Bc/(t^n/2))/d₁*(b^N*Real.exp 1)*((1+b)/(1-b)))) ≤
      max Kc Ke*(δ/t^n + B*(C.R^n/t^n)*(n:ℝ)^2)
  have h1 : δ*(Real.exp 1 * ((1 + Bc/(t^n/2))/d₁)) ≤ max Kc Ke*(δ/t^n) := by
    calc δ*(Real.exp 1 * ((1 + Bc/(t^n/2))/d₁)) ≤ δ*(Kc/t^n) := by gcongr
      _ = Kc*(δ/t^n) := by ring
      _ ≤ max Kc Ke*(δ/t^n) := by gcongr; exact le_max_left _ _
  have h2 : B*(2*(s^(n+1)*M/(C.slit_c*(C.R/n)^2)/((t^n/2)*ds) +
      (1 + Bc/(t^n/2))/d₁*(b^N*Real.exp 1)*((1+b)/(1-b)))) ≤
      max Kc Ke*(B*(C.R^n/t^n)*(n:ℝ)^2) := by
    calc _ ≤ B*(Ke*((n:ℝ)^2*(C.R^n/t^n))) := by gcongr
      _ = Ke*(B*(C.R^n/t^n)*(n:ℝ)^2) := by ring
      _ ≤ max Kc Ke*(B*(C.R^n/t^n)*(n:ℝ)^2) := by gcongr; exact le_max_right _ _
  calc _ ≤ max Kc Ke*(δ/t^n) + max Kc Ke*(B*(C.R^n/t^n)*(n:ℝ)^2) := add_le_add h1 h2
    _ = _ := by ring

/-- **Lemma B (Supplement S18), annular form.** For every closed sub-annulus
`tlo ≤ |ζ| ≤ thi` of the certificate annulus there is one constant `K` such that, at every point
`z = Ψ(ζ)` of its image, every `B` and every `0 < δ ≤ B/2`, a finite coefficient vector `c` has
`δ ‖c‖₂ + B sup_{r ∈ [0,b]} |1/(z-r) - p_c(r)| ≤ K B^(1-h) δ^h log²(B/δ)`, `h` the annular
coordinate of `ζ` (the harmonic measure of the unit circle at `z`). The coefficient norm is
bounded by `A` and the uniform error by `ε`. -/
theorem lemmaB_upper_modulus_annulus (C : SlitAnnulusCert b) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {tlo thi : ℝ} (hlo : C.R < tlo) (hhi : thi < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ ζ : ℂ, tlo ≤ ‖ζ‖ → ‖ζ‖ ≤ thi → ∀ B δ : ℝ, 0 < δ → δ ≤ B/2 →
      ∃ (N : ℕ) (c : ℕ → ℂ) (A ε : ℝ), 0 ≤ A ∧ (∑ j ∈ Finset.range N, ‖c j‖^2) ≤ A^2 ∧
        (∀ r ∈ Icc (0:ℝ) b, ‖(C.Ψ ζ - r)⁻¹ - ∑ j ∈ Finset.range N, c j * (r:ℂ)^j‖ ≤ ε) ∧
        δ*A + B*ε ≤ K * B^(1 - annularCoord C ζ) * δ^(annularCoord C ζ) *
          (Real.log (B/δ))^2 := by
  have hR := cert_R_pos C
  have hR1 := C.hR1
  have hb1' : 0 < 1 - b := by linarith
  obtain ⟨M,hM1,hM⟩ := cert_deriv_bound C
  have hM0 : 0 < M := by linarith
  set ds := C.slit_c*(tlo - C.R)^2 with hdsdef
  have hds : 0 < ds := by have := C.slit_pos; have : 0 < tlo - C.R := by linarith
                          positivity
  set T := max 0 (1 - C.collar_c*(1-thi)) with hTdef
  have hT0 : 0 ≤ T := le_max_left _ _
  have hTge : 1 - C.collar_c*(1-thi) ≤ T := le_max_right _ _
  have hT1 : T < 1 := by
    have := C.collar_pos
    apply max_lt (by norm_num)
    have : 0 < C.collar_c*(1-thi) := by have : 0 < 1 - thi := by linarith
                                        positivity
    linarith
  set ρ₀ := max ((1+T)/2) ((1+b)/2) with hρ₀def
  have hρ₀ : ρ₀ < 1 := max_lt (by linarith) (by linarith)
  -- the contour-degree threshold n₀
  have hq : 0 < C.R/tlo := div_pos hR (hR.trans hlo)
  have hq1 : C.R/tlo < 1 := (div_lt_one (hR.trans hlo)).2 hlo
  obtain ⟨n₁,hn₁⟩ := exists_pow_lt_of_lt_one (show 0 < ds/(4*Real.exp 1*M) by positivity) hq1
  obtain ⟨n₂,hn₂⟩ := exists_nat_gt (max (2*M*C.R/ds) (max (4*M*C.R/(1-b)) (C.R/(tlo-C.R))))
  have hm1 : 2*M*C.R/ds < n₂ := (le_max_left _ _).trans_lt hn₂
  have hm2 : 4*M*C.R/(1-b) < n₂ := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn₂
  have hm3 : C.R/(tlo-C.R) < n₂ := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn₂
  clear hn₂
  set n₀ := max (max n₁ n₂) 1 with hn₀def
  -- the Taylor degree data
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hR hb1
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (1/(1-ρ₀))
  set K₁ := lemmaBConst C M T ds with hK₁def
  have hK₁ : 0 ≤ K₁ := lemmaBConst_nonneg C hb1 hM0.le hT0 hT1
  set Klarge := K₁*(C.R⁻¹/(Real.log 2)^2 + (1/(-Real.log C.R) + 1/Real.log 2)^2) with hKldef
  set Ksmall := 1/(ds*C.R^n₀*(Real.log 2)^2) with hKsdef
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKs : 0 < Ksmall := by positivity
  clear_value Klarge Ksmall
  refine ⟨max Klarge Ksmall, hKs.trans_le (le_max_right _ _), ?_⟩
  intro ζ hζlo hζhi B δ hδ hδB
  have hB : 0 < B := by linarith
  have hRt : C.R < ‖ζ‖ := hlo.trans_le hζlo
  have ht1 : ‖ζ‖ < 1 := hζhi.trans_lt hhi
  have ht0 : 0 < ‖ζ‖ := hR.trans hRt
  have hh := annularCoord_mem C hRt ht1
  set h := annularCoord C ζ with hhdef
  have hpt : C.R^(1-h) = ‖ζ‖ := rpow_one_sub_annularCoord C hRt
  have hzT : ‖C.Ψ ζ‖ ≤ T := by
    have := C.collar ζ hRt.le ht1.le
    have : C.collar_c*(1-thi) ≤ C.collar_c*(1-‖ζ‖) := by
      have := C.collar_pos; gcongr
    exact (by linarith : ‖C.Ψ ζ‖ ≤ 1 - C.collar_c*(1-thi)).trans hTge
  have hdsz : ∀ w ∈ slitSet b, ds ≤ ‖C.Ψ ζ - w‖ := by
    intro w hw
    refine le_trans ?_ (C.slit_dist ζ hRt.le ht1.le w hw)
    rw [hdsdef]
    have := C.slit_pos
    gcongr
  have hlogB : Real.log 2 ≤ Real.log (B/δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
  have hpow0 : 0 ≤ B^(1-h)*δ^h := by positivity
  by_cases hsmall : C.R^n₀ < δ/B
  · -- bounded `B/δ`: the zero approximant
    refine ⟨0, fun _ => 0, 0, 1/ds, le_rfl, by simp, ?_, ?_⟩
    · intro r hr
      have hmem : (r:ℂ) ∈ slitSet b := ⟨by simp, by simpa using hr.1, by simpa using hr.2⟩
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, norm_inv, one_div]
      exact inv_anti₀ hds (hdsz _ hmem)
    · have hratio := div_pos hδ hB
      have hratio1 : δ/B ≤ 1 := (div_le_one hB).2 (by linarith)
      have heq : B^(1-h)*δ^h = B*(δ/B)^h := by
        rw [Real.div_rpow hδ.le hB.le, Real.rpow_sub hB, Real.rpow_one]; field_simp
      have h1 : δ/B ≤ (δ/B)^h := by
        have := Real.rpow_le_rpow_of_exponent_ge hratio hratio1 hh.2
        rwa [Real.rpow_one] at this
      have h2 : B*C.R^n₀ ≤ B^(1-h)*δ^h := by
        rw [heq]; exact mul_le_mul_of_nonneg_left (hsmall.le.trans h1) hB.le
      have h3 : (Real.log 2)^2 ≤ (Real.log (B/δ))^2 := pow_le_pow_left₀ hl2.le hlogB 2
      have hRn : 0 < C.R^n₀ := pow_pos hR n₀
      have h4 : B*(1/ds) ≤ Ksmall*(B^(1-h)*δ^h)*(Real.log (B/δ))^2 := by
        rw [hKsdef]
        calc B*(1/ds) = 1/(ds*C.R^n₀*(Real.log 2)^2)*(B*C.R^n₀)*(Real.log 2)^2 := by
              field_simp
          _ ≤ 1/(ds*C.R^n₀*(Real.log 2)^2)*(B^(1-h)*δ^h)*(Real.log (B/δ))^2 := by gcongr
      have h5 : Ksmall*(B^(1-h)*δ^h)*(Real.log (B/δ))^2 ≤
          max Klarge Ksmall*(B^(1-h)*δ^h)*(Real.log (B/δ))^2 := by
        gcongr; exact le_max_right _ _
      calc δ*0 + B*(1/ds) ≤ max Klarge Ksmall*(B^(1-h)*δ^h)*(Real.log (B/δ))^2 := by
            linarith
        _ = _ := by ring
  · -- the contour degree
    push Not at hsmall
    set n := ⌈Real.log (δ/B)/Real.log C.R⌉₊ with hndef
    have hlogR := Real.log_neg hR hR1
    have hratio := div_pos hδ hB
    have hn₀n : n₀ ≤ n := by
      have h1 : Real.log (δ/B) ≤ n₀ * Real.log C.R := by
        rw [← Real.log_pow]; exact Real.log_le_log hratio hsmall
      have h2 : (n₀:ℝ) ≤ Real.log (δ/B)/Real.log C.R := by rwa [le_div_iff_of_neg hlogR]
      exact_mod_cast h2.trans (Nat.le_ceil _)
    have hn1' : 1 ≤ n := (le_max_right _ _).trans hn₀n
    have hn : 0 < n := hn1'
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    have hn2r : (n₂:ℝ) ≤ n := by exact_mod_cast (le_max_right n₁ n₂).trans ((le_max_left _ _).trans hn₀n)
    have hn1 : M*(C.R/n) ≤ ds/2 := by
      have := hm1.trans_le hn2r
      rw [div_lt_iff₀ hds] at this
      rw [mul_div_assoc', div_le_div_iff₀ hnpos (by norm_num)]; linarith
    have hn2 : M*(C.R/n) ≤ (1-b)/4 := by
      have := hm2.trans_le hn2r
      rw [div_lt_iff₀ hb1'] at this
      rw [mul_div_assoc', div_le_div_iff₀ hnpos (by norm_num)]; linarith
    have hn3 : C.R*(1+1/(n:ℝ)) < ‖ζ‖ := by
      have := hm3.trans_le hn2r
      rw [div_lt_iff₀ (by linarith)] at this
      have h5 : C.R/n < tlo - C.R := by rw [div_lt_iff₀ hnpos]; linarith
      have : C.R*(1+1/(n:ℝ)) = C.R + C.R/n := by ring
      linarith
    have hn4 : 4*Real.exp 1*M*C.R^n ≤ ds*‖ζ‖^n := by
      have h1 : (C.R/tlo)^n ≤ (C.R/tlo)^n₁ := pow_le_pow_of_le_one hq.le hq1.le
        ((le_max_left n₁ n₂).trans ((le_max_left _ _).trans hn₀n))
      have h2 : (C.R/tlo)^n < ds/(4*Real.exp 1*M) := h1.trans_lt hn₁
      rw [div_pow, div_lt_div_iff₀ (pow_pos (hR.trans hlo) n) (by positivity)] at h2
      have h3 : tlo^n ≤ ‖ζ‖^n := pow_le_pow_left₀ (hR.trans hlo).le hζlo n
      have h4 := mul_le_mul_of_nonneg_left h3 hds.le
      linarith
    obtain ⟨N,c,A,ε,hA,hc,herr,hbd⟩ := degree_bound C hb0 hb1 hM1 hM hRt ht1 hT1 hzT hds hdsz n hn
      hn1 hn2 hn3 hn4 hk hN₀ hB hδ
    refine ⟨N, c, A, ε, hA, hc, herr, ?_⟩
    have hstep2 : K₁*(δ/(C.R^(1-h))^n + B*(C.R/C.R^(1-h))^n*(n:ℝ)^2) ≤
        K₁*(C.R⁻¹/(Real.log 2)^2 + (1/(-Real.log C.R) + 1/Real.log 2)^2) *
          B^(1-h)*δ^h*(Real.log (B/δ))^2 :=
      lemmaB_rate_arith C.R B δ h K₁ hR hR1 hδ hδB hh hK₁
    rw [← hKldef, hpt, div_pow] at hstep2
    have hfin : Klarge*B^(1-h)*δ^h*(Real.log (B/δ))^2 ≤
        max Klarge Ksmall*B^(1-h)*δ^h*(Real.log (B/δ))^2 := by
      gcongr; exact le_max_left _ _
    linarith


/-- **Lemma B (Supplement S18), real form.** For every compact interval `[zlo, zhi] ⊂ (b, 1)` there
is one constant `K` such that for every real `z` in it, every `B` and every `0 < δ ≤ B/2` a finite
real coefficient vector `c` satisfies
`δ ‖c‖₂ + B sup_{r ∈ [0,b]} |1/(z-r) - Σ_j c_j r^j| ≤ K B^(1-h(z)) δ^(h(z)) log²(B/δ)`,
with `h = hSlit b` the exponent of Theorem 7.4 (the sup is bounded by `ε`). -/
theorem lemmaB_upper_modulus (C : SlitAnnulusCert b) (hb0 : 0 ≤ b) (hb1 : b < 1)
    {zlo zhi : ℝ} (hzlo : b < zlo) (hzhi : zhi < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ z ∈ Icc zlo zhi, ∀ B δ : ℝ, 0 < δ → δ ≤ B/2 →
      ∃ (N : ℕ) (c : EuclideanSpace ℝ (Fin N)) (ε : ℝ),
        (∀ r ∈ Icc (0:ℝ) b, |1/(z - r) - ∑ j : Fin N, c j * r^(j:ℕ)| ≤ ε) ∧
        δ*‖c‖ + B*ε ≤ K * B^(1 - hSlit b z) * δ^(hSlit b z) * (Real.log (B/δ))^2 := by
  by_cases hne : zlo ≤ zhi
  swap
  · refine ⟨1, one_pos, fun z hz => absurd (hz.1.trans hz.2) hne⟩
  have hsub : Icc zlo zhi ⊆ Ioo b 1 := fun z hz => ⟨hzlo.trans_le hz.1, hz.2.trans_lt hzhi⟩
  have hcont : ContinuousOn (fun z => ‖C.ζ₀ z‖) (Icc zlo zhi) :=
    (C.ζ₀_cont.mono hsub).norm
  obtain ⟨zm, hzm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hne) hcont
  obtain ⟨zM, hzM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hne) hcont
  obtain ⟨K, hK, hKb⟩ := lemmaB_upper_modulus_annulus C hb0 hb1 (C.ζ₀_mem zm (hsub hzm)).1
    (C.ζ₀_mem zM (hsub hzM)).2
  refine ⟨K, hK, ?_⟩
  intro z hz B δ hδ hδB
  have hzI := hsub hz
  have hcoord : annularCoord C (C.ζ₀ z) = hSlit b z := annular_coordinate_eq_hSlit C hzI
  obtain ⟨N, c, A, ε, hA, hc, herr, hbd⟩ := hKb (C.ζ₀ z) (hmin hz) (hmax hz) B δ hδ hδB
  rw [hcoord, C.ζ₀_maps z hzI] at *
  refine ⟨N, WithLp.toLp 2 (fun j : Fin N => (c j).re), ε, ?_, ?_⟩
  · intro r hr
    refine le_trans ?_ (herr r hr)
    have hre : (1/(z - r) - ∑ j : Fin N, (WithLp.toLp 2 (fun j : Fin N => (c j).re)) j * r^(j:ℕ)) =
        (((z:ℂ) - r)⁻¹ - ∑ j ∈ Finset.range N, c j * (r:ℂ)^j).re := by
      rw [Complex.sub_re, Complex.re_sum,
        ← Fin.sum_univ_eq_sum_range (fun j => (c j * (r:ℂ)^j).re) N]
      congr 1
      · have : ((z:ℂ) - r)⁻¹ = (((z - r)⁻¹ : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re, one_div]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
    rw [hre]
    exact Complex.abs_re_le_norm _
  · have hnorm : ‖(WithLp.toLp 2 (fun j : Fin N => (c j).re) : EuclideanSpace ℝ (Fin N))‖ ≤ A := by
      rw [EuclideanSpace.norm_eq]
      calc Real.sqrt (∑ j : Fin N, ‖(WithLp.toLp 2 (fun j : Fin N => (c j).re) :
              EuclideanSpace ℝ (Fin N)) j‖^2)
          ≤ Real.sqrt (∑ j : Fin N, ‖c j‖^2) := by
            apply Real.sqrt_le_sqrt
            refine Finset.sum_le_sum fun j _ => ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm (c j)) 2
        _ = Real.sqrt (∑ j ∈ Finset.range N, ‖c j‖^2) := by
            rw [Fin.sum_univ_eq_sum_range (fun j => ‖c j‖^2) N]
        _ ≤ Real.sqrt (A^2) := Real.sqrt_le_sqrt hc
        _ = A := Real.sqrt_sq hA
    calc δ*‖(WithLp.toLp 2 (fun j : Fin N => (c j).re) : EuclideanSpace ℝ (Fin N))‖ + B*ε
        ≤ δ*A + B*ε := by gcongr
      _ ≤ _ := hbd

end Paper1Revision37
