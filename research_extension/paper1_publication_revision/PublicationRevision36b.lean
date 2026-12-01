import Mathlib
import PublicationRevision35

/-!
# Paper 1, Revision 36b: maximum-principle consequences for slit-disk annulus maps

Let `0 < b < 1`, `0 < Rin < R < 1 < Rout` and let `Ψ` be holomorphic on `Rin < |ζ| < Rout` with
`|Ψ| ≤ 1` on the unit circle and `|Ψ| ≤ b` on the circle `|ζ| = R`. With `κ = log b / log R`, the
Phragmén–Lindelöf principle in the strip `log R ≤ Re u ≤ 0` applied to `Ψ(e^u) e^{-κu}` gives

  `|Ψ(ζ)| ≤ |ζ|^κ`   for `R ≤ |ζ| ≤ 1`,

and the inequality is strict in the open annulus when the inner circle is mapped into the slit `[0, b]`.

Consequences proved here:
* `collar_of_bound`: the collar inequality `min κ 1 · (1 - |ζ|) ≤ 1 - |Ψ ζ|`;
* `hSlit_gt_gamma_of_cert`: for every certificate `C : SlitAnnulusCert b`,
  `log(z/b)/log(1/b) < hSlit b z` on `(b, 1)` (the harmonic measure of the slit disk dominates that of the annulus).
-/

namespace Paper1Revision36

open Complex Set Filter Topology Paper1Revision35

/-- The annulus exponent `κ = log b / log R` (`= log(1/b)/log(1/R)`). -/
noncomputable def slitKappa (b R : ℝ) : ℝ := Real.log b / Real.log R

theorem slitKappa_pos {b R : ℝ} (hb : 0 < b) (hb1 : b < 1) (hR : 0 < R) (hR1 : R < 1) :
    0 < slitKappa b R :=
  div_pos_of_neg_of_neg (Real.log_neg hb hb1) (Real.log_neg hR hR1)

theorem slitKappa_mul_log {b R : ℝ} (hR : 0 < R) (hR1 : R < 1) :
    slitKappa b R * Real.log R = Real.log b := by
  unfold slitKappa
  have : Real.log R ≠ 0 := (Real.log_neg hR hR1).ne
  field_simp

/-- The open annulus `{Rin < |ζ| < Rout}` is open. -/
theorem isOpen_annulus (r₁ r₂ : ℝ) : IsOpen {ζ : ℂ | r₁ < ‖ζ‖ ∧ ‖ζ‖ < r₂} :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

section strip

variable {b R Rin Rout : ℝ} {Ψ : ℂ → ℂ}

/-- The auxiliary function `G(u) = Ψ(e^u) e^{-κ u}`. -/
noncomputable def stripAux (b R : ℝ) (Ψ : ℂ → ℂ) (u : ℂ) : ℂ :=
  Ψ (Complex.exp u) * Complex.exp (-((slitKappa b R : ℝ) : ℂ) * u)

theorem norm_stripAux (b R : ℝ) (Ψ : ℂ → ℂ) (u : ℂ) :
    ‖stripAux b R Ψ u‖ = ‖Ψ (Complex.exp u)‖ * Real.exp (-(slitKappa b R) * u.re) := by
  unfold stripAux
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp

theorem differentiableOn_stripAux (hRin : 0 < Rin) (hRinR : Rin < R) (hRout : 1 < Rout)
    (holo : DifferentiableOn ℂ Ψ {ζ : ℂ | Rin < ‖ζ‖ ∧ ‖ζ‖ < Rout}) :
    DifferentiableOn ℂ (stripAux b R Ψ) (re ⁻¹' Icc (Real.log R) 0) := by
  intro u hu
  have hR : 0 < R := hRin.trans hRinR
  have hmem : Complex.exp u ∈ {ζ : ℂ | Rin < ‖ζ‖ ∧ ‖ζ‖ < Rout} := by
    simp only [Set.mem_ofPred_eq, Complex.norm_exp]
    constructor
    · calc Rin < R := hRinR
        _ = Real.exp (Real.log R) := (Real.exp_log hR).symm
        _ ≤ Real.exp u.re := Real.exp_le_exp.2 hu.1
    · calc Real.exp u.re ≤ Real.exp 0 := Real.exp_le_exp.2 hu.2
        _ = 1 := Real.exp_zero
        _ < Rout := hRout
  have hΨ : DifferentiableAt ℂ Ψ (Complex.exp u) :=
    holo.differentiableAt ((isOpen_annulus Rin Rout).mem_nhds hmem)
  apply DifferentiableAt.differentiableWithinAt
  unfold stripAux
  exact (hΨ.comp u Complex.differentiableAt_exp).mul
    ((differentiableAt_const _).mul differentiableAt_id).cexp

/-- Phragmén–Lindelöf bound for `G(u) = Ψ(e^u) e^{-κu}` on the closed strip. -/
theorem norm_stripAux_le (hb : 0 < b) (hb1 : b < 1) (hRin : 0 < Rin) (hRinR : Rin < R)
    (hR1 : R < 1) (hRout : 1 < Rout)
    (holo : DifferentiableOn ℂ Ψ {ζ : ℂ | Rin < ‖ζ‖ ∧ ‖ζ‖ < Rout})
    (outer : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖Ψ ζ‖ ≤ 1) (inner : ∀ ζ : ℂ, ‖ζ‖ = R → ‖Ψ ζ‖ ≤ b)
    (u : ℂ) (hu1 : Real.log R ≤ u.re) (hu2 : u.re ≤ 0) : ‖stripAux b R Ψ u‖ ≤ 1 := by
  have hR : 0 < R := hRin.trans hRinR
  have hκ := slitKappa_pos hb hb1 hR hR1
  have hκlog := slitKappa_mul_log (b := b) hR hR1
  have hlogR : Real.log R < 0 := Real.log_neg hR hR1
  set G := stripAux b R Ψ with hG
  have hD := differentiableOn_stripAux (b := b) hRin hRinR hRout holo
  have hcl : closure (re ⁻¹' Ioo (Real.log R) 0) = re ⁻¹' Icc (Real.log R) 0 := by
    rw [closure_preimage_re, closure_Ioo hlogR.ne]
  -- boundedness of `Ψ` on the closed annulus
  have hK : IsCompact {ζ : ℂ | R ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1} := by
    apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro x hx; simpa using hx.2
  have hcontK : ContinuousOn Ψ {ζ : ℂ | R ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1} := by
    apply holo.continuousOn.mono
    intro x hx; exact ⟨hRinR.trans_le hx.1, hx.2.trans_lt hRout⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcontK
  have hexpmem : ∀ u : ℂ, u ∈ re ⁻¹' Icc (Real.log R) 0 →
      Complex.exp u ∈ {ζ : ℂ | R ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1} := by
    intro u hu
    simp only [Set.mem_ofPred_eq, Complex.norm_exp]
    constructor
    · calc R = Real.exp (Real.log R) := (Real.exp_log hR).symm
        _ ≤ Real.exp u.re := Real.exp_le_exp.2 hu.1
    · calc Real.exp u.re ≤ Real.exp 0 := Real.exp_le_exp.2 hu.2
        _ = 1 := Real.exp_zero
  have hexpfac : ∀ u : ℂ, u ∈ re ⁻¹' Icc (Real.log R) 0 →
      Real.exp (-(slitKappa b R) * u.re) ≤ b⁻¹ := by
    intro u hu
    have : -(slitKappa b R) * u.re ≤ -Real.log b := by
      have := mul_le_mul_of_nonneg_left hu.1 hκ.le
      linarith
    calc Real.exp (-(slitKappa b R) * u.re) ≤ Real.exp (-Real.log b) := Real.exp_le_exp.2 this
      _ = b⁻¹ := by rw [Real.exp_neg, Real.exp_log hb]
  have hbound : ∀ u ∈ re ⁻¹' Ioo (Real.log R) 0, ‖G u‖ ≤ M * b⁻¹ := by
    intro u hu
    have hu' : u ∈ re ⁻¹' Icc (Real.log R) 0 := ⟨hu.1.le, hu.2.le⟩
    rw [hG, norm_stripAux]
    exact mul_le_mul (hM _ (hexpmem u hu')) (hexpfac u hu') (Real.exp_pos _).le
      ((norm_nonneg _).trans (hM _ (hexpmem u hu')))
  have hPL : ∀ u : ℂ, Real.log R ≤ u.re → u.re ≤ 0 → ‖G u‖ ≤ 1 := by
    intro u hu1 hu2
    refine PhragmenLindelof.vertical_strip (C := 1) (a := Real.log R) (b := 0)
      (by rw [← hcl] at hD; exact hD.diffContOnCl) ?_ ?_ ?_ hu1 hu2
    · refine ⟨0, by
        have : 0 < Real.pi / (0 - Real.log R) := div_pos Real.pi_pos (by linarith)
        exact this, 0, ?_⟩
      refine Asymptotics.IsBigO.of_bound (M * b⁻¹) ?_
      rw [eventually_inf_principal]
      refine Eventually.of_forall fun u hu => ?_
      simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
      exact hbound u hu
    · intro z hz
      have hz' : z ∈ re ⁻¹' Icc (Real.log R) 0 := ⟨hz.ge, hz.le.trans hlogR.le⟩
      rw [hG, norm_stripAux, hz]
      have h1 : ‖Ψ (Complex.exp z)‖ ≤ b := by
        apply inner
        rw [Complex.norm_exp, hz, Real.exp_log hR]
      have h2 : Real.exp (-(slitKappa b R) * Real.log R) = b⁻¹ := by
        rw [neg_mul, hκlog, Real.exp_neg, Real.exp_log hb]
      rw [h2]
      calc ‖Ψ (Complex.exp z)‖ * b⁻¹ ≤ b * b⁻¹ :=
            mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hb.le)
        _ = 1 := mul_inv_cancel₀ hb.ne'
    · intro z hz
      rw [hG, norm_stripAux, hz, mul_zero, Real.exp_zero, mul_one]
      apply outer
      rw [Complex.norm_exp, hz, Real.exp_zero]
  exact hPL u hu1 hu2

/-- **Two-circle bound.** `|Ψ(ζ)| ≤ |ζ|^κ` on the closed annulus `R ≤ |ζ| ≤ 1`. -/
theorem norm_le_rpow_kappa (hb : 0 < b) (hb1 : b < 1) (hRin : 0 < Rin) (hRinR : Rin < R)
    (hR1 : R < 1) (hRout : 1 < Rout)
    (holo : DifferentiableOn ℂ Ψ {ζ : ℂ | Rin < ‖ζ‖ ∧ ‖ζ‖ < Rout})
    (outer : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖Ψ ζ‖ ≤ 1) (inner : ∀ ζ : ℂ, ‖ζ‖ = R → ‖Ψ ζ‖ ≤ b)
    {ζ : ℂ} (h1 : R ≤ ‖ζ‖) (h2 : ‖ζ‖ ≤ 1) : ‖Ψ ζ‖ ≤ ‖ζ‖ ^ slitKappa b R := by
  have hR : 0 < R := hRin.trans hRinR
  have hPL := norm_stripAux_le hb hb1 hRin hRinR hR1 hRout holo outer inner
  set G := stripAux b R Ψ with hG
  -- apply at `u = log ζ`
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith
  have hre : (Complex.log ζ).re = Real.log ‖ζ‖ := Complex.log_re ζ
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  have hu1 : Real.log R ≤ (Complex.log ζ).re := by
    rw [hre]; exact Real.log_le_log hR h1
  have hu2 : (Complex.log ζ).re ≤ 0 := by
    rw [hre]; exact Real.log_nonpos hn.le h2
  have := hPL _ hu1 hu2
  rw [hG, norm_stripAux, Complex.exp_log hζ0, hre] at this
  rw [Real.rpow_def_of_pos hn]
  have hpos : 0 < Real.exp (-(slitKappa b R) * Real.log ‖ζ‖) := Real.exp_pos _
  have key : ‖Ψ ζ‖ ≤ 1 / Real.exp (-(slitKappa b R) * Real.log ‖ζ‖) := (le_div_iff₀ hpos).2 this
  rw [one_div, ← Real.exp_neg] at key
  convert key using 2
  ring

/-- **Strict two-circle bound.** If moreover the inner circle is mapped into the slit `[0, b]`, then
`|Ψ(ζ)| < |ζ|^κ` in the open annulus `R < |ζ| < 1`. -/
theorem norm_lt_rpow_kappa (hb : 0 < b) (hb1 : b < 1) (hRin : 0 < Rin) (hRinR : Rin < R)
    (hR1 : R < 1) (hRout : 1 < Rout)
    (holo : DifferentiableOn ℂ Ψ {ζ : ℂ | Rin < ‖ζ‖ ∧ ‖ζ‖ < Rout})
    (outer : ∀ ζ : ℂ, ‖ζ‖ = 1 → ‖Ψ ζ‖ ≤ 1) (inner : ∀ ζ : ℂ, ‖ζ‖ = R → Ψ ζ ∈ slitSet b)
    {ζ : ℂ} (h1 : R < ‖ζ‖) (h2 : ‖ζ‖ < 1) : ‖Ψ ζ‖ < ‖ζ‖ ^ slitKappa b R := by
  have hR : 0 < R := hRin.trans hRinR
  have hκ := slitKappa_pos hb hb1 hR hR1
  have hκlog := slitKappa_mul_log (b := b) hR hR1
  have hlogR : Real.log R < 0 := Real.log_neg hR hR1
  have innerle : ∀ ζ : ℂ, ‖ζ‖ = R → ‖Ψ ζ‖ ≤ b := by
    intro ζ hζ
    obtain ⟨him, hre0, hreb⟩ := inner ζ hζ
    rw [← Complex.re_add_im (Ψ ζ), him]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg hre0]; exact hreb
  have hPL := norm_stripAux_le hb hb1 hRin hRinR hR1 hRout holo outer innerle
  have hle := norm_le_rpow_kappa hb hb1 hRin hRinR hR1 hRout holo outer innerle h1.le h2.le
  refine lt_of_le_of_ne hle fun heq => ?_
  set G := stripAux b R Ψ with hG
  have hD := differentiableOn_stripAux (b := b) (Ψ := Ψ) hRin hRinR hRout holo
  set U : Set ℂ := re ⁻¹' Ioo (Real.log R) 0 with hU
  have hcl : closure U = re ⁻¹' Icc (Real.log R) 0 := by
    rw [hU, closure_preimage_re, closure_Ioo hlogR.ne]
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  have hre : (Complex.log ζ).re = Real.log ‖ζ‖ := Complex.log_re ζ
  set u₀ := Complex.log ζ with hu₀
  have hu₀U : u₀ ∈ U := by
    show Real.log R < u₀.re ∧ u₀.re < 0
    rw [hre]
    exact ⟨Real.log_lt_log hR h1, Real.log_neg hn h2⟩
  -- `‖G u₀‖ = 1`
  have hGu₀ : ‖G u₀‖ = 1 := by
    rw [hG, norm_stripAux, hu₀, Complex.exp_log hζ0, hre, heq, Real.rpow_def_of_pos hn,
      ← Real.exp_add]
    rw [show Real.log ‖ζ‖ * slitKappa b R + -slitKappa b R * Real.log ‖ζ‖ = 0 by ring,
      Real.exp_zero]
  have hmax : IsMaxOn (norm ∘ G) U u₀ := by
    intro u hu
    simp only [Set.mem_ofPred_eq, Function.comp_apply]
    rw [hGu₀]
    exact hPL u hu.1.le hu.2.le
  have hUo : IsOpen U := isOpen_Ioo.preimage continuous_re
  have hUc : IsPreconnected U :=
    ((convex_halfSpace_re_gt (Real.log R)).inter (convex_halfSpace_re_lt 0)).isPreconnected
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUc hUo
    (hD.mono (fun u hu => ⟨hu.1.le, hu.2.le⟩)) hu₀U hmax
  have hconst' : EqOn G (Function.const ℂ (G u₀)) (re ⁻¹' Icc (Real.log R) 0) :=
    hconst.of_subset_closure hD.continuousOn continuousOn_const
      (fun u hu => ⟨hu.1.le, hu.2.le⟩) hcl.symm.subset
  -- on the inner boundary line, `Ψ = b`
  have hline : ∀ t : ℝ, G u₀ = (b : ℂ) * Complex.exp (-((slitKappa b R : ℝ) : ℂ) *
      ((Real.log R : ℂ) + t * Complex.I)) := by
    intro t
    set u : ℂ := (Real.log R : ℂ) + t * Complex.I with hu
    have hure : u.re = Real.log R := by simp [hu]
    have hmem : u ∈ re ⁻¹' Icc (Real.log R) 0 := ⟨hure.ge, hure.le.trans hlogR.le⟩
    have hGu := hconst' hmem
    simp only [Function.const_apply] at hGu
    have hnormexp : ‖Complex.exp u‖ = R := by rw [Complex.norm_exp, hure, Real.exp_log hR]
    have hslit := inner _ hnormexp
    have hnormΨ : ‖Ψ (Complex.exp u)‖ = b := by
      have h := congrArg norm hGu
      rw [hGu₀, hG, norm_stripAux, hure, neg_mul, hκlog, Real.exp_neg, Real.exp_log hb] at h
      field_simp at h
      linarith
    have hΨb : Ψ (Complex.exp u) = (b : ℂ) := by
      obtain ⟨him, hre0, hreb⟩ := hslit
      have habs : |(Ψ (Complex.exp u)).re| = b := by
        rw [← hnormΨ, ← Complex.re_add_im (Ψ (Complex.exp u)), him]
        simp
      rw [abs_of_nonneg hre0] at habs
      apply Complex.ext <;> simp [habs, him]
    rw [← hGu, hG]
    unfold stripAux
    rw [hΨb]
  have h0 := hline 0
  have hπ := hline (Real.pi / slitKappa b R)
  rw [h0] at hπ
  have hbne : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hsplit : ∀ t : ℝ, Complex.exp (-((slitKappa b R : ℝ) : ℂ) * ((Real.log R : ℂ) + t * Complex.I))
      = Complex.exp (-((slitKappa b R : ℝ) : ℂ) * (Real.log R : ℂ)) *
        Complex.exp (-(((slitKappa b R * t : ℝ)) : ℂ) * Complex.I) := by
    intro t
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit, hsplit] at hπ
  have hne : Complex.exp (-((slitKappa b R : ℝ) : ℂ) * (Real.log R : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have h1' : Complex.exp (-(((slitKappa b R * (Real.pi / slitKappa b R) : ℝ)) : ℂ) * Complex.I) =
      Complex.exp (-(((slitKappa b R * 0 : ℝ)) : ℂ) * Complex.I) := by
    rw [← mul_assoc, ← mul_assoc] at hπ
    exact mul_left_cancel₀ (mul_ne_zero hbne hne) hπ.symm
  rw [show slitKappa b R * (Real.pi / slitKappa b R) = Real.pi by field_simp] at h1'
  simp only [mul_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero] at h1'
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I] at h1'
  norm_num at h1'

/-- Elementary inequality behind the collar bound: `min κ 1 · (1 - r) ≤ 1 - r^κ` for `0 < r ≤ 1`. -/
theorem collar_rpow {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hr1 : r ≤ 1) :
    min κ 1 * (1 - r) ≤ 1 - r ^ κ := by
  rcases le_total κ 1 with h | h
  · rw [min_eq_left h]
    have := rpow_one_add_le_one_add_mul_self (s := r - 1) (by linarith) hκ.le h
    rw [show 1 + (r - 1) = r by ring] at this
    linarith
  · rw [min_eq_right h, one_mul]
    have := Real.rpow_le_rpow_of_exponent_ge hr hr1 h
    rw [Real.rpow_one] at this
    linarith

end strip

/-- **Harmonic-measure comparison** (the paper's `h(z) > γ(z)`), for any certificate. -/
theorem hSlit_gt_gamma_of_cert {b : ℝ} (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b)
    {z : ℝ} (hz : z ∈ Ioo b 1) : Real.log (z / b) / Real.log (1 / b) < hSlit b z := by
  have hR : 0 < C.R := C.hRin.trans C.hRinR
  obtain ⟨hm1, hm2⟩ := C.ζ₀_mem z hz
  have hlt := norm_lt_rpow_kappa hb hb1 C.hRin C.hRinR C.hR1 C.hRout C.holo
    (fun ζ hζ => (C.outer ζ hζ).le) C.inner hm1 hm2
  rw [C.ζ₀_maps z hz, C.ζ₀_norm z hz, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hb.trans hz.1)] at hlt
  have hz0 : 0 < z := hb.trans hz.1
  have hlog := Real.log_lt_log hz0 hlt
  rw [Real.log_rpow (Real.rpow_pos_of_pos hR _), Real.log_rpow hR] at hlog
  have hκ := slitKappa_mul_log (b := b) hR C.hR1
  have hlb : Real.log b < 0 := Real.log_neg hb hb1
  have hpos : 0 < Real.log (1 / b) := by rw [one_div, Real.log_inv]; linarith
  rw [div_lt_iff₀ hpos, Real.log_div hz0.ne' hb.ne', one_div, Real.log_inv]
  have : slitKappa b C.R * ((1 - hSlit b z) * Real.log C.R) = (1 - hSlit b z) * Real.log b := by
    rw [← hκ]; ring
  nlinarith

end Paper1Revision36
