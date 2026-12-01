import Mathlib
import PublicationRevision36f

/-!
# Paper 1, Revision 36g: the certificate fields for `Ψ_ℓ`

For every `ℓ > 0` and `b = b_ℓ` this file proves, for the explicit map `Ψ = Psi ℓ` with `R = e^{-ℓ}`,
`Rin = e^{-2ℓ}`, `Rout = e^{ℓ}`, every field of `Paper1Revision35.SlitAnnulusCert b` except `slit_dist`:
holomorphy, the outer and inner boundary behaviour, `|Ψ| < 1` and `Ψ ∉ [0, b]` in the open annulus,
injectivity, nonvanishing derivative, the collar bound, and the preimages `ζ₀(z)` with `|ζ₀(z)| = R^(1-hSlit b z)`.

The remaining field `slit_dist` is proved in Revisions 36i–36j (`Psi_slit_dist`), and the certificate is
assembled in `PublicationRevision36.lean`.
-/

namespace Paper1Revision36

open Complex Set Filter Topology PeriodPair Paper1Revision35

section fields

variable {ℓ : ℝ} (hℓ : 0 < ℓ)

theorem log_re_of_norm {ζ : ℂ} : (Complex.log ζ).re = Real.log ‖ζ‖ := Complex.log_re ζ

theorem log_im_mem (ζ : ℂ) : (Complex.log ζ).im ∈ Icc (-Real.pi) Real.pi :=
  ⟨(Complex.neg_pi_lt_log_im ζ).le, Complex.log_im_le_pi ζ⟩

include hℓ in
theorem Rin_lt_R : Real.exp (-2 * ℓ) < Rad ℓ := by
  unfold Rad; exact Real.exp_lt_exp.2 (by linarith)

include hℓ in
theorem one_lt_Rout : 1 < Real.exp ℓ := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 hℓ

/-- Real part of `log ζ` in the open annulus. -/
theorem log_re_mem {ζ : ℂ} (h1 : Rad ℓ < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    -ℓ < (Complex.log ζ).re ∧ (Complex.log ζ).re < 0 := by
  have hn : 0 < ‖ζ‖ := (Rad_pos).trans h1
  rw [log_re_of_norm]
  constructor
  · rw [← log_Rad (ℓ := ℓ)]; exact Real.log_lt_log Rad_pos h1
  · exact Real.log_neg hn h2

theorem ne_zero_of_annulus {ζ : ℂ} (h1 : Rad ℓ < ‖ζ‖) : ζ ≠ 0 := by
  intro h; rw [h, norm_zero] at h1; linarith [Rad_pos (ℓ := ℓ)]

/-- **Outer circle.** -/
theorem Psi_outer {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ‖Psi hℓ ζ‖ = 1 := by
  apply norm_Fmap_of_re_zero hℓ
  rw [log_re_of_norm, hζ, Real.log_one]

/-- **Inner circle.** -/
theorem Psi_inner {ζ : ℂ} (hζ : ‖ζ‖ = Rad ℓ) : Psi hℓ ζ ∈ slitSet (bOf hℓ) := by
  have hre : (Complex.log ζ).re = -ℓ := by rw [log_re_of_norm, hζ, log_Rad]
  obtain ⟨h1, h2, h3⟩ := Fmap_inner hℓ hre (log_im_mem ζ)
  unfold Psi
  rw [h1]
  exact ⟨by simp, by simpa using h2, by simpa using h3⟩

/-- Every point of the slit is a value of `F` on the inner line. -/
theorem slit_attained {w : ℝ} (hw : w ∈ Icc 0 (bOf hℓ)) :
    ∃ y ∈ Icc 0 Real.pi, Fmap hℓ (((-ℓ : ℝ) : ℂ) + ((Real.pi - y : ℝ) : ℂ) * I) = (w : ℂ) := by
  have hp := Real.pi_pos
  set g : ℝ → ℝ := fun y => kap hℓ * (phiV hℓ y - E₁ hℓ) with hg
  have hgc : ContinuousOn g (Icc 0 Real.pi) :=
    (continuous_const.mul ((continuous_phiV hℓ).sub continuous_const)).continuousOn
  have hg0 : g 0 = 0 := by simp only [hg, phiV_zero, sub_self, mul_zero]
  have hgπ : g Real.pi = bOf hℓ := by simp only [hg, phiV_pi]; rfl
  obtain ⟨y, hy, hyw⟩ := intermediate_value_Icc hp.le hgc (by rw [hg0, hgπ]; exact hw)
  refine ⟨y, hy, ?_⟩
  set u : ℂ := ((-ℓ : ℝ) : ℂ) + ((Real.pi - y : ℝ) : ℂ) * I
  have hre : u.re = -ℓ := by simp [u]
  have him : u.im = Real.pi - y := by simp [u]
  obtain ⟨h1, -, -⟩ := Fmap_inner hℓ hre ⟨by rw [him]; linarith [hy.2], by rw [him]; linarith [hy.1]⟩
  rw [h1, him, show Real.pi - y - Real.pi = -y by ring, phiV_neg]
  exact congrArg (fun t : ℝ => (t : ℂ)) hyw

/-- **`Ψ` avoids the slit in the open annulus.** -/
theorem Psi_notMem_slit {ζ : ℂ} (h1 : Rad ℓ < ‖ζ‖) (h2 : ‖ζ‖ < 1) :
    Psi hℓ ζ ∉ slitSet (bOf hℓ) := by
  intro hs
  obtain ⟨him, hre0, hreb⟩ := hs
  obtain ⟨y, hy, hyw⟩ := slit_attained hℓ ⟨hre0, hreb⟩
  have hval : Psi hℓ ζ = ((Psi hℓ ζ).re : ℂ) := Complex.ext (by simp) (by simp [him])
  obtain ⟨hr1, hr2⟩ := log_re_mem h1 h2
  set u := Complex.log ζ
  set u₁ : ℂ := ((-ℓ : ℝ) : ℂ) + ((Real.pi - y : ℝ) : ℂ) * I
  have hu₁re : u₁.re = -ℓ := by simp [u₁]
  have heq : Fmap hℓ u = Fmap hℓ u₁ := by
    change Psi hℓ ζ = _
    rw [hyw]; exact hval
  rcases Fmap_eq_imp hℓ (shift_notMem hℓ (by linarith) (by linarith))
      (shift_notMem hℓ (by rw [hu₁re]; linarith) (by rw [hu₁re]; linarith)) heq with h | h
  · exact notMem_rect_of_re hℓ (k := 0) (by simp [hu₁re]; linarith) (by simp [hu₁re]; linarith) h
  · exact notMem_rect_of_re hℓ (k := -1) (by simp [hu₁re, shiftC]; linarith)
      (by simp [hu₁re, shiftC]; linarith) h

/-- **Injectivity** on the open annulus. -/
theorem Psi_injOn : InjOn (Psi hℓ) {ζ : ℂ | Rad ℓ < ‖ζ‖ ∧ ‖ζ‖ < 1} := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ heq
  obtain ⟨a1, a2⟩ := log_re_mem hζ₁.1 hζ₁.2
  obtain ⟨b1, b2⟩ := log_re_mem hζ₂.1 hζ₂.2
  rcases Fmap_eq_imp hℓ (shift_notMem hℓ (by linarith) (by linarith))
      (shift_notMem hℓ (by linarith) (by linarith)) heq with h | h
  · obtain ⟨m, n, hm, hn⟩ := (mem_rect_iff hℓ).1 h
    have hm0 : m = 0 := by
      have h1 : (4 * ℓ * m : ℝ) < ℓ := by rw [← hm]; simp; linarith
      have h2 : -ℓ < (4 * ℓ * m : ℝ) := by rw [← hm]; simp; linarith
      have h3 : (m : ℝ) < 1 / 4 := by nlinarith
      have h4 : -(1 / 4 : ℝ) < m := by nlinarith
      have h5 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
      have h6 : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
      omega
    have hz1 := Complex.exp_log (ne_zero_of_annulus hζ₁.1)
    have hz2 := Complex.exp_log (ne_zero_of_annulus hζ₂.1)
    rw [← hz1, ← hz2]
    apply Complex.exp_eq_exp_iff_exists_int.2
    refine ⟨n, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im]
      have := hm; simp only [Complex.sub_re, hm0, Int.cast_zero, mul_zero] at this
      simp; linarith
    · have := hn; simp only [Complex.sub_im] at this
      simp; linarith
  · exfalso
    exact notMem_rect_of_re hℓ (k := -1) (by simp [shiftC]; linarith) (by simp [shiftC]; linarith) h

/-- **Nonvanishing derivative** on the open annulus. -/
theorem Psi_deriv_ne {ζ : ℂ} (h1 : Rad ℓ < ‖ζ‖) (h2 : ‖ζ‖ < 1) : deriv (Psi hℓ) ζ ≠ 0 := by
  obtain ⟨a1, a2⟩ := log_re_mem h1 h2
  have hζ0 := ne_zero_of_annulus h1
  set u := Complex.log ζ
  have hu := shift_notMem hℓ (u := u) (by linarith) (by linarith)
  have hd := hasDerivAt_Psi hℓ hu
  rw [Complex.exp_log hζ0] at hd
  rw [hd.deriv]
  refine div_ne_zero (mul_ne_zero (kap_ne hℓ) ?_) hζ0
  intro h0
  have hvre : (u - shiftC ℓ).re = u.re - ℓ := by simp [shiftC]
  rcases half_of_deriv_eq_zero _ hu h0 with (h | h) | (h | h) | (h | h)
  all_goals first
    | (rw [hp₁_rect hℓ] at h
       first
        | exact notMem_rect_of_re hℓ (k := -1) (by simp [shiftC]; linarith)
            (by simp [shiftC]; linarith) h
        | exact notMem_rect_of_re hℓ (k := 0) (by simp [shiftC]; linarith)
            (by simp [shiftC]; linarith) h)
    | (rw [hp₂_rect hℓ] at h
       exact notMem_rect_of_re hℓ (k := -1) (by simp [shiftC]; linarith)
            (by simp [shiftC]; linarith) h)
    | (rw [hp₃_rect hℓ] at h
       first
        | exact notMem_rect_of_re hℓ (k := -1) (by simp [shiftC]; linarith)
            (by simp [shiftC]; linarith) h
        | exact notMem_rect_of_re hℓ (k := 0) (by simp [shiftC]; linarith)
            (by simp [shiftC]; linarith) h)

/-- The preimage of a real point `z ∈ (b, 1)`. -/
noncomputable def zeta0 (z : ℝ) : ℂ := Complex.exp ((ℓ * (hSlit (bOf hℓ) z - 1) : ℝ) : ℂ)

theorem zeta0_cont : ContinuousOn (zeta0 hℓ) (Ioo (bOf hℓ) 1) := by
  have h := hSlit_continuousOn (bOf_pos hℓ) (bOf_lt_one hℓ)
  have h2 : ContinuousOn (fun z => ((ℓ * (hSlit (bOf hℓ) z - 1) : ℝ) : ℂ)) (Ioo (bOf hℓ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (h.sub continuousOn_const))
  exact Complex.continuous_exp.comp_continuousOn h2

theorem norm_zeta0 (z : ℝ) : ‖zeta0 hℓ z‖ = Real.exp (ℓ * (hSlit (bOf hℓ) z - 1)) := by
  unfold zeta0; rw [Complex.norm_exp, Complex.ofReal_re]

theorem zeta0_mem {z : ℝ} (hz : z ∈ Ioo (bOf hℓ) 1) : Rad ℓ < ‖zeta0 hℓ z‖ ∧ ‖zeta0 hℓ z‖ < 1 := by
  have h := hSlit_mem_Ioo (bOf_pos hℓ) (bOf_lt_one hℓ) hz
  rw [norm_zeta0]
  unfold Rad
  constructor
  · exact Real.exp_lt_exp.2 (by nlinarith [h.1])
  · calc Real.exp (ℓ * (hSlit (bOf hℓ) z - 1)) < Real.exp 0 := Real.exp_lt_exp.2 (by nlinarith [h.2])
      _ = 1 := Real.exp_zero

theorem zeta0_norm (z : ℝ) :
    ‖zeta0 hℓ z‖ = Rad ℓ ^ (1 - hSlit (bOf hℓ) z) := by
  rw [norm_zeta0, Rad, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1; ring

theorem zeta0_maps {z : ℝ} (hz : z ∈ Ioo (bOf hℓ) 1) : Psi hℓ (zeta0 hℓ z) = (z : ℂ) := by
  -- a real preimage by the intermediate value theorem
  have hb1 := bOf_lt_one hℓ
  obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc (show -ℓ ≤ 0 by linarith)
    (continuous_Fr hℓ).continuousOn (by rw [Fr_neg_ell, Fr_zero]; exact ⟨hz.1.le, hz.2.le⟩)
  have hs1 : s ≠ -ℓ := by rintro rfl; rw [Fr_neg_ell] at hsz; linarith [hz.1]
  have hs2 : s ≠ 0 := by rintro rfl; rw [Fr_zero] at hsz; linarith [hz.2]
  have hsI : s ∈ Ioo (-ℓ) 0 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs1), lt_of_le_of_ne hs.2 hs2⟩
  have hh := hSlit_Fr hℓ hsI
  rw [hsz] at hh
  have hsval : ℓ * (hSlit (bOf hℓ) z - 1) = s := by rw [hh]; field_simp; ring
  unfold zeta0
  rw [hsval, Psi_exp, Fmap_real, hsz]

end fields

end Paper1Revision36
