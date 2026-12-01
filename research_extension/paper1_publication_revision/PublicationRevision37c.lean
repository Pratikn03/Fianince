import PublicationRevision37b

/-!
# Paper 1, Revision 37c: local Lipschitz continuity of the exponent, from the certificate

For a slit-disk certificate, the exponent `hSlit b z` of Theorem 7.4 equals the annular coordinate
of the preimage `ζ₀ z`. On every compact interval `[zlo, zhi] ⊂ (b, 1)` this file proves three facts:

* `hSlit` lies in `[hmin, hmax] ⊂ (0, 1)`;
* `hSlit` is uniformly locally Lipschitz;
* the preimages are uniformly locally Lipschitz.

The proof uses only the certificate:

* `Ψ` has a nonvanishing derivative on a closed sub-annulus, with a positive minimum by compactness;
* the second derivative is bounded;
* a first-order Taylor bound along segments gives a local lower Lipschitz bound for `Ψ`;
* uniform continuity of `ζ₀` (Heine–Cantor) keeps the preimages of nearby points close.

This replaces the inverse function theorem.
-/

open Set Metric Complex
open scoped Real

namespace Paper1Revision37

open Paper1Revision35

variable {b : ℝ}

/-- A uniform bound for the second derivative on the closed annulus `R ≤ |ζ| ≤ 1`. -/
theorem cert_second_deriv_bound (C : SlitAnnulusCert b) :
    ∃ M : ℝ, 0 < M ∧ ∀ ζ : ℂ, C.R ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → ‖deriv (deriv C.Ψ) ζ‖ ≤ M := by
  let K := closedBall (0:ℂ) 1 ∩ {ζ : ℂ | C.R ≤ ‖ζ‖}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have han := C.holo.analyticOnNhd (certAnnulus_isOpen C)
  have hcont : ContinuousOn (deriv (deriv C.Ψ)) K := fun ζ hζ =>
    (han.deriv.deriv ζ (mem_certAnnulus C hζ.2 (by simpa using hζ.1))).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨max M 1, by positivity, fun ζ h1 h2 => (hM ζ ⟨by simpa using h2, h1⟩).trans
    (le_max_left _ _)⟩

/-- A positive lower bound for `|Ψ'|` on a closed sub-annulus of the open annulus. -/
theorem cert_deriv_lower_bound (C : SlitAnnulusCert b) {t₁ t₂ : ℝ} (h1 : C.R < t₁) (h2 : t₂ < 1) :
    ∃ m : ℝ, 0 < m ∧ ∀ ζ : ℂ, t₁ ≤ ‖ζ‖ → ‖ζ‖ ≤ t₂ → m ≤ ‖deriv C.Ψ ζ‖ := by
  by_cases hne : t₁ ≤ t₂
  swap
  · exact ⟨1, one_pos, fun ζ ha hb => absurd (ha.trans hb) hne⟩
  let K := closedBall (0:ℂ) t₂ ∩ {ζ : ℂ | t₁ ≤ ‖ζ‖}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hKne : K.Nonempty := ⟨(t₁ : ℂ), by
    have ht0 : 0 ≤ t₁ := (cert_R_pos C).le.trans h1.le
    refine ⟨?_, ?_⟩
    · simp [Complex.norm_real, abs_of_nonneg ht0, hne]
    · simp [Complex.norm_real, abs_of_nonneg ht0]⟩
  have hmem : ∀ ζ ∈ K, ζ ∈ certAnnulus C := fun ζ hζ =>
    mem_certAnnulus C (h1.le.trans hζ.2) ((by simpa using hζ.1 : ‖ζ‖ ≤ t₂).trans h2.le)
  have hcont : ContinuousOn (fun ζ => ‖deriv C.Ψ ζ‖) K := fun ζ hζ =>
    (cert_deriv_differentiableAt C (hmem ζ hζ)).continuousAt.norm.continuousWithinAt
  obtain ⟨ζm, hζm, hmin⟩ := hK.exists_isMinOn hKne hcont
  have hζm2 : ‖ζm‖ ≤ t₂ := by simpa using hζm.1
  refine ⟨‖deriv C.Ψ ζm‖, norm_pos_iff.mpr (C.deriv_ne ζm (h1.trans_le hζm.2) (hζm2.trans_lt h2)),
    fun ζ ha hb => hmin ⟨by simpa using hb, ha⟩⟩

/-- First-order Taylor bound along a segment inside the closed annulus. -/
theorem cert_taylor_segment (C : SlitAnnulusCert b) {M₂ : ℝ}
    (hM₂ : ∀ ζ : ℂ, C.R ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → ‖deriv (deriv C.Ψ) ζ‖ ≤ M₂)
    {u v : ℂ} (hseg : ∀ x ∈ segment ℝ v u, C.R ≤ ‖x‖ ∧ ‖x‖ ≤ 1) :
    ‖C.Ψ u - C.Ψ v - deriv C.Ψ v * (u - v)‖ ≤ M₂ * ‖u - v‖ * ‖u - v‖ := by
  have hin : ∀ x ∈ segment ℝ v u, x ∈ certAnnulus C := fun x hx =>
    mem_certAnnulus C (hseg x hx).1 (hseg x hx).2
  have hd' : ∀ x ∈ segment ℝ v u, ‖deriv C.Ψ x - deriv C.Ψ v‖ ≤ M₂ * ‖u - v‖ := by
    intro x hx
    have hsub : segment ℝ v x ⊆ segment ℝ v u :=
      (convex_segment v u).segment_subset (left_mem_segment ℝ v u) hx
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv C.Ψ) (s := segment ℝ v x)
      (fun y hy => cert_deriv_differentiableAt C (hin y (hsub hy)))
      (fun y hy => hM₂ y (hseg y (hsub hy)).1 (hseg y (hsub hy)).2) (convex_segment _ _)
      (left_mem_segment ℝ v x) (right_mem_segment ℝ v x)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ ((norm_nonneg _).trans (hM₂ v
      (hseg v (left_mem_segment ℝ v u)).1 (hseg v (left_mem_segment ℝ v u)).2)))
    obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hx
    have : α • v + β • u - v = (β:ℂ) * (u - v) := by
      rw [show α = 1 - β by linarith]; simp only [Complex.real_smul]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  let g : ℂ → ℂ := fun x => C.Ψ x - deriv C.Ψ v * x
  have hg : ∀ x ∈ segment ℝ v u, HasDerivAt g (deriv C.Ψ x - deriv C.Ψ v) x := by
    intro x hx
    have h1 := (cert_differentiableAt C (hin x hx)).hasDerivAt
    have h2 := (hasDerivAt_id' x).const_mul (deriv C.Ψ v)
    exact (h1.sub h2).congr_deriv (by ring)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := segment ℝ v u)
    (fun x hx => (hg x hx).differentiableAt)
    (fun x hx => by rw [(hg x hx).deriv]; exact hd' x hx) (convex_segment _ _)
    (left_mem_segment ℝ v u) (right_mem_segment ℝ v u)
  have he : g u - g v = C.Ψ u - C.Ψ v - deriv C.Ψ v * (u - v) := by simp only [g]; ring
  rwa [he] at h

/-- `|log x - log y| ≤ |x - y| / t` for `x, y ≥ t > 0`. -/
theorem abs_log_sub_log_le {x y t : ℝ} (ht : 0 < t) (hx : t ≤ x) (hy : t ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / t := by
  have hx0 := ht.trans_le hx
  have hy0 := ht.trans_le hy
  have h1 : Real.log x - Real.log y ≤ (x - y)/y := by
    rw [← Real.log_div hx0.ne' hy0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [show (x - y)/y = x/y - 1 by field_simp]; exact this
  have h2 : Real.log y - Real.log x ≤ (y - x)/x := by
    rw [← Real.log_div hy0.ne' hx0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [show (y - x)/x = y/x - 1 by field_simp]; exact this
  rw [abs_le]
  have h3 : (x - y)/y ≤ |x - y|/t := by
    rcases le_total 0 (x - y) with h | h
    · rw [abs_of_nonneg h]; exact div_le_div_of_nonneg_left h ht hy
    · exact (div_nonpos_of_nonpos_of_nonneg h hy0.le).trans (by positivity)
  have h4 : (y - x)/x ≤ |x - y|/t := by
    rcases le_total 0 (y - x) with h | h
    · rw [abs_sub_comm, abs_of_nonneg h]; exact div_le_div_of_nonneg_left h ht hx
    · exact (div_nonpos_of_nonpos_of_nonneg h hx0.le).trans (by positivity)
  constructor <;> linarith

/-- **The exponent on a compact interval.** On `[zlo, zhi] ⊂ (b,1)` the exponent `hSlit` has a
positive floor and a ceiling below one, and is uniformly locally Lipschitz. -/
theorem hSlit_bounds_and_lipschitz (C : SlitAnnulusCert b) {zlo zhi : ℝ}
    (hzlo : b < zlo) (hzhi : zhi < 1) (hne : zlo ≤ zhi) :
    ∃ hmin hmax r₀ L : ℝ, 0 < hmin ∧ hmax < 1 ∧ 0 < r₀ ∧ 0 ≤ L ∧
      (∀ z ∈ Icc zlo zhi, hmin ≤ hSlit b z ∧ hSlit b z ≤ hmax) ∧
      ∀ z ∈ Icc zlo zhi, ∀ z' ∈ Icc zlo zhi, |z - z'| ≤ r₀ →
        |hSlit b z - hSlit b z'| ≤ L * |z - z'| := by
  have hR := cert_R_pos C
  have hR1 := C.hR1
  have hlogR := Real.log_neg hR hR1
  have hsub : Icc zlo zhi ⊆ Ioo b 1 := fun z hz => ⟨hzlo.trans_le hz.1, hz.2.trans_lt hzhi⟩
  have hcont : ContinuousOn (fun z => ‖C.ζ₀ z‖) (Icc zlo zhi) := (C.ζ₀_cont.mono hsub).norm
  obtain ⟨zm, hzm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hne) hcont
  obtain ⟨zM, hzM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hne) hcont
  set tlo := ‖C.ζ₀ zm‖ with htlo
  set thi := ‖C.ζ₀ zM‖ with hthi
  have htlo1 : C.R < tlo := (C.ζ₀_mem zm (hsub hzm)).1
  have hthi1 : thi < 1 := (C.ζ₀_mem zM (hsub hzM)).2
  have hbnd : ∀ z ∈ Icc zlo zhi, tlo ≤ ‖C.ζ₀ z‖ ∧ ‖C.ζ₀ z‖ ≤ thi := fun z hz => ⟨hmin hz, hmax hz⟩
  have hcoord : ∀ z ∈ Icc zlo zhi, hSlit b z = annularCoord C (C.ζ₀ z) := fun z hz =>
    (annular_coordinate_eq_hSlit C (hsub hz)).symm
  -- second derivative and derivative lower bound
  obtain ⟨M₂, hM₂0, hM₂⟩ := cert_second_deriv_bound C
  obtain ⟨m₁, hm₁, hm₁b⟩ := cert_deriv_lower_bound C htlo1 hthi1
  set η := min (min ((tlo - C.R)/2) ((1 - thi)/2)) (m₁/(2*M₂)) with hηdef
  have hη : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hη1 : η ≤ (tlo - C.R)/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ (1 - thi)/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ m₁/(2*M₂) := min_le_right _ _
  -- uniform continuity of ζ₀
  have huc : UniformContinuousOn C.ζ₀ (Icc zlo zhi) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (C.ζ₀_cont.mono hsub)
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  -- exponent bounds
  let hlo := (Real.log tlo - Real.log C.R)/(Real.log 1 - Real.log C.R)
  let hhi := (Real.log thi - Real.log C.R)/(Real.log 1 - Real.log C.R)
  refine ⟨hlo, hhi, δ/2, 2/(m₁*tlo*(-Real.log C.R)), ?_, ?_, by positivity, ?_, ?_, ?_⟩
  · simp only [hlo, Real.log_one]
    exact div_pos (by linarith [Real.log_lt_log hR htlo1]) (by linarith)
  · simp only [hhi, Real.log_one]
    rw [div_lt_one (by linarith)]
    linarith [Real.log_lt_log (hR.trans_le (htlo1.le.trans (hbnd zM hzM).1)) hthi1, Real.log_one]
  · have : 0 < tlo := hR.trans htlo1
    have : 0 < -Real.log C.R := by linarith
    positivity
  · intro z hz
    rw [hcoord z hz, annularCoord]
    have h1 := hbnd z hz
    have hz0 : 0 < ‖C.ζ₀ z‖ := (hR.trans htlo1).trans_le h1.1
    have hden : 0 < Real.log 1 - Real.log C.R := by rw [Real.log_one]; linarith
    constructor
    · exact div_le_div_of_nonneg_right (by linarith [Real.log_le_log (hR.trans htlo1) h1.1]) hden.le
    · exact div_le_div_of_nonneg_right (by linarith [Real.log_le_log hz0 h1.2]) hden.le
  · intro z hz z' hz' hzz
    have hdist : dist z z' < δ := by rw [Real.dist_eq]; linarith
    have huv := hδc z hz z' hz' hdist
    rw [dist_eq_norm] at huv
    set u := C.ζ₀ z
    set v := C.ζ₀ z'
    have hu := hbnd z hz
    have hv := hbnd z' hz'
    -- the segment stays in the closed annulus
    have hseg : ∀ x ∈ segment ℝ v u, C.R ≤ ‖x‖ ∧ ‖x‖ ≤ 1 := by
      intro x hx
      obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hx
      have : α • v + β • u - v = (β:ℂ) * (u - v) := by
        rw [show α = 1 - β by linarith]; simp only [Complex.real_smul]; push_cast; ring
      have hxv : ‖α • v + β • u - v‖ ≤ ‖u - v‖ := by
        rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have h1 := norm_sub_norm_le v (α • v + β • u)
      have h2 := norm_sub_norm_le (α • v + β • u) v
      rw [norm_sub_rev] at h1
      constructor <;> linarith
    have htay := cert_taylor_segment C hM₂ hseg
    have hΨ : C.Ψ u - C.Ψ v = ((z - z' : ℝ) : ℂ) := by
      rw [C.ζ₀_maps z (hsub hz), C.ζ₀_maps z' (hsub hz')]; push_cast; ring
    rw [hΨ] at htay
    have hd := hm₁b v hv.1 hv.2
    -- lower Lipschitz bound
    have hkey : m₁/2 * ‖u - v‖ ≤ |z - z'| := by
      have h1 : ‖deriv C.Ψ v * (u - v)‖ ≤ ‖((z - z' : ℝ) : ℂ)‖ + M₂*‖u - v‖*‖u - v‖ := by
        have := norm_sub_norm_le (deriv C.Ψ v * (u - v)) (((z - z' : ℝ) : ℂ))
        have h3 : ‖deriv C.Ψ v * (u - v) - ((z - z' : ℝ) : ℂ)‖ =
            ‖((z - z' : ℝ) : ℂ) - deriv C.Ψ v * (u - v)‖ := norm_sub_rev _ _
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 : M₂*‖u - v‖ ≤ m₁/2 := by
        have := mul_le_mul_of_nonneg_left (huv.le.trans hη3) hM₂0.le
        rw [show M₂*(m₁/(2*M₂)) = m₁/2 by field_simp] at this
        exact this
      have h4 : m₁*‖u - v‖ ≤ ‖deriv C.Ψ v‖*‖u - v‖ :=
        mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      nlinarith [norm_nonneg (u - v)]
    rw [hcoord z hz, hcoord z' hz', annularCoord, annularCoord, ← sub_div, Real.log_one,
      zero_sub, sub_sub_sub_cancel_right, abs_div, abs_of_pos (by linarith : 0 < -Real.log C.R)]
    have hlog := abs_log_sub_log_le (hR.trans htlo1) hu.1 hv.1
    have hnn : |‖u‖ - ‖v‖| ≤ ‖u - v‖ := abs_norm_sub_norm_le u v
    have ht0 : 0 < tlo := hR.trans htlo1
    have hL0 : 0 < -Real.log C.R := by linarith
    rw [div_le_iff₀ hL0]
    calc |Real.log ‖u‖ - Real.log ‖v‖| ≤ |‖u‖ - ‖v‖|/tlo := hlog
      _ ≤ ‖u - v‖/tlo := by gcongr
      _ ≤ (2/m₁*(|z - z'|))/tlo := by
          gcongr
          rw [div_mul_eq_mul_div, le_div_iff₀ hm₁]
          linarith
      _ = 2/(m₁*tlo*(-Real.log C.R))*(|z - z'|)*(-Real.log C.R) := by
          have : Real.log C.R ≠ 0 := hlogR.ne
          field_simp

end Paper1Revision37
