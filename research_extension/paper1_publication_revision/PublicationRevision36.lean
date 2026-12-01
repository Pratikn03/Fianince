import Mathlib
import PublicationRevision35
import PublicationRevision36h
import PublicationRevision36j

/-!
# Paper 1, Revision 36: the slit-disk annulus certificate exists, and `h > γ`

Main results (all unconditional, for every `0 < b < 1`):

* `slitAnnulusCert_exists`: `Nonempty (Paper1Revision35.SlitAnnulusCert b)`;
* `hSlit_gt_gamma`: `log(z/b)/log(1/b) < hSlit b z` for `z ∈ (b, 1)`;
* (from Revision 36a, same namespace) `hSlit_continuousOn`, `hSlit_strictMonoOn`, `hSlit_mem_Ioo`.

The certificate is the explicit map `Ψ_ℓ(ζ) = κ (℘(log ζ - ℓ - πi) - e₁)` for the rectangular lattice
`4ℓℤ + 2πiℤ` (Revisions 36c–36g), with `ℓ = π N(b) / (2 D(b))` chosen so that the slit is exactly `[0, b]`
(Revision 36h), `R = e^{-ℓ}`, and the slit-distance bound of Revisions 36i–36j.
-/

namespace Paper1Revision36

open Complex Set Paper1Revision35

theorem norm_le_of_mem_slitSet {b : ℝ} {w : ℂ} (hw : w ∈ slitSet b) : ‖w‖ ≤ b := by
  obtain ⟨him, h0, hb⟩ := hw
  have : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  exact hb

/-- The certificate for `b = b_ℓ`, assembled from the explicit map `Ψ_ℓ` and a slit-distance constant. -/
noncomputable def certOfEll {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) (hc : 0 < c)
    (hsd : ∀ ζ : ℂ, Rad ℓ ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 →
      ∀ w ∈ slitSet (bOf hℓ), c * (‖ζ‖ - Rad ℓ) ^ 2 ≤ ‖Psi hℓ ζ - w‖) :
    SlitAnnulusCert (bOf hℓ) where
  R := Rad ℓ
  Rin := Real.exp (-2 * ℓ)
  Rout := Real.exp ℓ
  hRin := Real.exp_pos _
  hRinR := Rin_lt_R hℓ
  hR1 := Rad_lt_one hℓ
  hRout := one_lt_Rout hℓ
  Ψ := Psi hℓ
  holo := Psi_differentiableOn hℓ
  maps_in := fun ζ h1 h2 => by
    refine ⟨?_, Psi_notMem_slit hℓ h1 h2⟩
    have hlt := norm_lt_rpow_kappa (bOf_pos hℓ) (bOf_lt_one hℓ) (Real.exp_pos (-2 * ℓ))
      (Rin_lt_R hℓ) (Rad_lt_one hℓ) (one_lt_Rout hℓ) (Psi_differentiableOn hℓ)
      (fun ζ hζ => (Psi_outer hℓ hζ).le) (fun ζ hζ => Psi_inner hℓ hζ) h1 h2
    exact hlt.trans (Real.rpow_lt_one (norm_nonneg _) h2
      (slitKappa_pos (bOf_pos hℓ) (bOf_lt_one hℓ) Rad_pos (Rad_lt_one hℓ)))
  outer := fun ζ h => Psi_outer hℓ h
  inner := fun ζ h => Psi_inner hℓ h
  inj := Psi_injOn hℓ
  deriv_ne := fun ζ h1 h2 => Psi_deriv_ne hℓ h1 h2
  collar_c := min (slitKappa (bOf hℓ) (Rad ℓ)) 1
  collar_pos := lt_min (slitKappa_pos (bOf_pos hℓ) (bOf_lt_one hℓ) Rad_pos (Rad_lt_one hℓ)) one_pos
  collar := fun ζ h1 h2 => by
    have hκ := slitKappa_pos (bOf_pos hℓ) (bOf_lt_one hℓ) (Rad_pos (ℓ := ℓ)) (Rad_lt_one hℓ)
    have hle := norm_le_rpow_kappa (bOf_pos hℓ) (bOf_lt_one hℓ) (Real.exp_pos (-2 * ℓ))
      (Rin_lt_R hℓ) (Rad_lt_one hℓ) (one_lt_Rout hℓ) (Psi_differentiableOn hℓ)
      (fun ζ hζ => (Psi_outer hℓ hζ).le)
      (fun ζ hζ => norm_le_of_mem_slitSet (Psi_inner hℓ hζ)) h1 h2
    have := collar_rpow hκ ((Rad_pos (ℓ := ℓ)).trans_le h1) h2
    linarith
  slit_c := c
  slit_pos := hc
  slit_dist := hsd
  ζ₀ := zeta0 hℓ
  ζ₀_cont := zeta0_cont hℓ
  ζ₀_mem := fun _ hz => zeta0_mem hℓ hz
  ζ₀_maps := fun _ hz => zeta0_maps hℓ hz
  ζ₀_norm := fun z _ => zeta0_norm hℓ z

/-- **A uniformization certificate exists for every slit length `0 < b < 1`.** -/
theorem slitAnnulusCert_exists (b : ℝ) (hb : 0 < b) (hb1 : b < 1) :
    Nonempty (Paper1Revision35.SlitAnnulusCert b) := by
  obtain ⟨ℓ, hℓ, rfl⟩ := exists_ell b hb hb1
  obtain ⟨c, hc, hsd⟩ := Psi_slit_dist hℓ
  exact ⟨certOfEll hℓ c hc hsd⟩

/-- **`h(z) > γ(z) = log(z/b)/log(1/b)`** on `(b, 1)`, unconditionally. -/
theorem hSlit_gt_gamma {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    Real.log (z / b) / Real.log (1 / b) < hSlit b z := by
  obtain ⟨C⟩ := slitAnnulusCert_exists b hb hb1
  exact hSlit_gt_gamma_of_cert hb hb1 C hz

/-- The four properties of `hSlit` used in the paper, in one statement. -/
theorem hSlit_properties {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ContinuousOn (hSlit b) (Ioo b 1) ∧ StrictMonoOn (hSlit b) (Ioo b 1) ∧
      (∀ z ∈ Ioo b 1, hSlit b z ∈ Ioo 0 1) ∧
      (∀ z ∈ Ioo b 1, Real.log (z / b) / Real.log (1 / b) < hSlit b z) :=
  ⟨hSlit_continuousOn hb hb1, hSlit_strictMonoOn hb hb1, fun _ hz => hSlit_mem_Ioo hb hb1 hz,
    fun _ hz => hSlit_gt_gamma hb hb1 hz⟩

end Paper1Revision36
