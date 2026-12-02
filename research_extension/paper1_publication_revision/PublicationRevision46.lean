import Mathlib
import PublicationRevision35
import PublicationRevision36
import PublicationRevision46a
import PublicationRevision46b

/-!
# Paper 1, Revision 46: `hSlit` is the harmonic measure of the unit circle in the slit disk

Supplement S18 (`\label{sec:exactrate}`) takes `h` to be "the harmonic measure of the unit circle in
`Ω = {|w| < 1} \ [0, r̄]`" and states the elliptic-integral formula for `h` on `(r̄, 1)`. Revision 35 *defined*
`hSlit` by the elliptic formula. Here harmonic measure is defined analytically, by the Dirichlet problem
(Brownian motion is not in Mathlib):

`IsSlitHarmonicMeasure b ω` : `ω` is harmonic on `Ω` (Mathlib's `InnerProductSpace.HarmonicOnNhd`), bounded on `Ω`,
`ω(w) → 1` as `w → ξ` within `Ω` for every `|ξ| = 1`, and `ω(w) → 0` as `w → ξ` within `Ω` for every
`ξ ∈ [0, b]`.

Main results (for `0 < b < 1`, unconditional):

* `slitHarmonicMeasure_existsUnique`: such an `ω` exists and is unique on `Ω`;
* `annularCoord_isSlitHarmonicMeasure`: for **any** certificate `C`, `w ↦ log(|Φ w|/R)/log(1/R)` with `Φ = Ψ⁻¹` is one;
* `isSlitHarmonicMeasure_eq_log`: hence `ω(w) = log(|Φ(w)|/R)/log(1/R)` for every `w ∈ Ω` (the paper's identity,
  including non-real `w`);
* `isSlitHarmonicMeasure_eq_hSlit`, `slitHarmonicMeasure_eq_hSlit`: `ω(z) = hSlit b z` for `z ∈ (b, 1)`, i.e. the
  elliptic-integral formula of S18 computes the harmonic measure;
* `slitHarmonicMeasure_gt_gamma`: `h(z) > γ(z) = log(z/b)/log(1/b)` for the harmonic measure itself;
* `slitHarmonicMeasure_one_sub_le`: `1 − h(w) ≤ K(1 − |w|)` on `Ω` (the boundary bound used in Lemma A).

Uniqueness uses the maximum principle of Revision 46b; existence and the identities use the surjectivity of the
certificate map and the holomorphic inverse `Φ = Ψ⁻¹` of Revision 46a.
-/

namespace Paper1Revision46

open Complex Set Filter Topology Paper1Revision35 InnerProductSpace

/-- **Harmonic measure of the unit circle in `Ω = {|w| < 1} \ [0, b]`**, characterized by the Dirichlet problem:
harmonic and bounded on `Ω`, with boundary limit `1` at every point of the unit circle and `0` at every point of
the slit. -/
structure IsSlitHarmonicMeasure (b : ℝ) (ω : ℂ → ℝ) : Prop where
  harmonic : HarmonicOnNhd ω (slitDisk b)
  bounded : ∃ M : ℝ, ∀ w ∈ slitDisk b, |ω w| ≤ M
  tendsto_outer : ∀ ξ : ℂ, ‖ξ‖ = 1 → Tendsto ω (𝓝[slitDisk b] ξ) (𝓝 1)
  tendsto_slit : ∀ ξ ∈ slitSet b, Tendsto ω (𝓝[slitDisk b] ξ) (𝓝 0)

/-- **Uniqueness** (maximum principle): two solutions agree on `Ω`. Valid for every real `b`. -/
theorem IsSlitHarmonicMeasure.eqOn {b : ℝ} {ω₁ ω₂ : ℂ → ℝ} (h₁ : IsSlitHarmonicMeasure b ω₁)
    (h₂ : IsSlitHarmonicMeasure b ω₂) : EqOn ω₁ ω₂ (slitDisk b) :=
  harmonic_eqOn_of_tendsto (isOpen_slitDisk b) (isBounded_slitDisk b) h₁.harmonic h₂.harmonic
    (fun q hq hqΩ => by
      rcases mem_circle_or_slit_of_mem_closure hq hqΩ with h | h
      · exact ⟨1, h₁.tendsto_outer q h, h₂.tendsto_outer q h⟩
      · exact ⟨0, h₁.tendsto_slit q h, h₂.tendsto_slit q h⟩)

section Cert

variable {b : ℝ}

/-- The annular coordinate `w ↦ (log |Φ w| − log R)/(log 1 − log R)` of a certificate, `Φ = Ψ⁻¹`. -/
noncomputable def annularCoord (C : SlitAnnulusCert b) (w : ℂ) : ℝ :=
  (Real.log ‖invMap C w‖ - Real.log C.R) / (Real.log 1 - Real.log C.R)

theorem annularCoord_den_pos (C : SlitAnnulusCert b) : 0 < Real.log 1 - Real.log C.R := by
  rw [Real.log_one]; linarith [Real.log_neg (cert_R_pos C) C.hR1]

theorem annularCoord_mem_Ioo (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) {w : ℂ}
    (hw : w ∈ slitDisk b) : annularCoord C w ∈ Ioo 0 1 := by
  have hζ := invMap_mem hb hb1 C hw
  have hd := annularCoord_den_pos C
  have h1 : Real.log C.R < Real.log ‖invMap C w‖ := Real.log_lt_log (cert_R_pos C) hζ.1
  have h2 : Real.log ‖invMap C w‖ < 0 := Real.log_neg ((cert_R_pos C).trans hζ.1) hζ.2
  refine ⟨div_pos (by linarith) hd, (div_lt_one hd).mpr ?_⟩
  linarith [Real.log_one]

theorem annularCoord_eq_log_div (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) {w : ℂ}
    (hw : w ∈ slitDisk b) :
    annularCoord C w = Real.log (‖invMap C w‖ / C.R) / Real.log (1 / C.R) := by
  have hζ := invMap_mem hb hb1 C hw
  have hR := cert_R_pos C
  rw [annularCoord, Real.log_div (by linarith [hζ.1]) hR.ne', Real.log_div one_ne_zero hR.ne']

/-- **Existence.** For any certificate, the annular coordinate solves the Dirichlet problem defining the
harmonic measure of the unit circle in `Ω`. -/
theorem annularCoord_isSlitHarmonicMeasure (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) :
    IsSlitHarmonicMeasure b (annularCoord C) where
  harmonic := by
    intro w hw
    have hζ := invMap_mem hb hb1 C hw
    have hne : invMap C w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hζ
      linarith [cert_R_pos C, hζ.1]
    have hlog := (invMap_analyticAt hb hb1 C hw).harmonicAt_log_norm hne
    have heq : annularCoord C = (Real.log 1 - Real.log C.R)⁻¹ •
        ((fun x => Real.log ‖invMap C x‖) - fun _ => Real.log C.R) := by
      funext x
      simp only [annularCoord, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [heq]
    exact (hlog.sub (harmonicAt_const _)).const_smul
  bounded := ⟨1, fun w hw => by
    have h := annularCoord_mem_Ioo hb hb1 C hw
    rw [abs_le]; constructor <;> linarith [h.1, h.2]⟩
  tendsto_outer := fun ξ hξ => by
    have h := (((Real.continuousAt_log one_ne_zero).tendsto.comp
      (tendsto_norm_invMap_outer hb hb1 C hξ)).sub_const (Real.log C.R)).div_const
      (Real.log 1 - Real.log C.R)
    rw [div_self (annularCoord_den_pos C).ne'] at h
    exact h
  tendsto_slit := fun ξ hξ => by
    have h := (((Real.continuousAt_log (cert_R_pos C).ne').tendsto.comp
      (tendsto_norm_invMap_slit hb hb1 C hξ)).sub_const (Real.log C.R)).div_const
      (Real.log 1 - Real.log C.R)
    rw [sub_self, zero_div] at h
    exact h

/-- **The harmonic measure is the annular coordinate of any certificate on all of `Ω`**:
`ω(w) = log(|Φ(w)|/R) / log(1/R)` for every `w ∈ Ω`, `Φ = Ψ⁻¹`. -/
theorem isSlitHarmonicMeasure_eq_log (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b)
    {ω : ℂ → ℝ} (hω : IsSlitHarmonicMeasure b ω) {w : ℂ} (hw : w ∈ slitDisk b) :
    ω w = Real.log (‖invMap C w‖ / C.R) / Real.log (1 / C.R) := by
  rw [hω.eqOn (annularCoord_isSlitHarmonicMeasure hb hb1 C) hw, annularCoord_eq_log_div hb hb1 C hw]

/-- Boundary regularity at the unit circle: `1 − ω₀(w) ≤ (1 − |w|)/(c R log(1/R))` on `Ω`, `c` the collar constant. -/
theorem one_sub_annularCoord_le (hb : 0 < b) (hb1 : b < 1) (C : SlitAnnulusCert b) {w : ℂ}
    (hw : w ∈ slitDisk b) :
    1 - annularCoord C w ≤ (1 - ‖w‖) / (C.collar_c * C.R * (Real.log 1 - Real.log C.R)) := by
  have hζ := invMap_mem hb hb1 C hw
  have hR := cert_R_pos C
  have hd := annularCoord_den_pos C
  have hc := C.collar_pos
  have hx0 : 0 < ‖invMap C w‖ := hR.trans hζ.1
  have hcol := C.collar (invMap C w) hζ.1.le hζ.2.le
  rw [Psi_invMap hb hb1 C hw] at hcol
  have hlog : -Real.log ‖invMap C w‖ ≤ (1 - ‖invMap C w‖) / ‖invMap C w‖ := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
    rw [Real.log_inv] at h
    have he : (1 - ‖invMap C w‖) / ‖invMap C w‖ = ‖invMap C w‖⁻¹ - 1 := by field_simp
    linarith
  have h2 : -Real.log ‖invMap C w‖ ≤ (1 - ‖w‖) / (C.collar_c * C.R) :=
    calc -Real.log ‖invMap C w‖ ≤ (1 - ‖invMap C w‖) / ‖invMap C w‖ := hlog
      _ ≤ (1 - ‖invMap C w‖) / C.R := div_le_div_of_nonneg_left (by linarith [hζ.2]) hR hζ.1.le
      _ ≤ (1 - ‖w‖) / (C.collar_c * C.R) := by
        rw [div_le_div_iff₀ hR (by positivity)]; nlinarith
  have h1 : 1 - annularCoord C w = -Real.log ‖invMap C w‖ / (Real.log 1 - Real.log C.R) := by
    rw [annularCoord, eq_div_iff hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne', Real.log_one]
    ring
  rw [h1]
  calc -Real.log ‖invMap C w‖ / (Real.log 1 - Real.log C.R)
      ≤ (1 - ‖w‖) / (C.collar_c * C.R) / (Real.log 1 - Real.log C.R) :=
        div_le_div_of_nonneg_right h2 hd.le
    _ = (1 - ‖w‖) / (C.collar_c * C.R * (Real.log 1 - Real.log C.R)) := by rw [div_div]

end Cert

/-- **Existence and uniqueness of the harmonic measure of the unit circle in `Ω`**, `0 < b < 1`. -/
theorem slitHarmonicMeasure_existsUnique {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ ω : ℂ → ℝ, IsSlitHarmonicMeasure b ω ∧
      ∀ ω' : ℂ → ℝ, IsSlitHarmonicMeasure b ω' → EqOn ω' ω (slitDisk b) := by
  obtain ⟨C⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  exact ⟨annularCoord C, annularCoord_isSlitHarmonicMeasure hb hb1 C,
    fun _ h' => h'.eqOn (annularCoord_isSlitHarmonicMeasure hb hb1 C)⟩

/-- **The elliptic-integral formula computes the harmonic measure**: every solution `ω` of the Dirichlet problem
satisfies `ω(z) = hSlit b z` for real `z ∈ (b, 1)`. -/
theorem isSlitHarmonicMeasure_eq_hSlit {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {ω : ℂ → ℝ}
    (hω : IsSlitHarmonicMeasure b ω) {z : ℝ} (hz : z ∈ Ioo b 1) : ω z = hSlit b z := by
  obtain ⟨C⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  rw [hω.eqOn (annularCoord_isSlitHarmonicMeasure hb hb1 C) (real_mem_slitDisk hz hb), annularCoord,
    invMap_real C hz]
  exact annular_coordinate_eq_hSlit C hz

/-- The harmonic measure of the unit circle in `Ω`: the (unique on `Ω`) solution of the Dirichlet problem
`IsSlitHarmonicMeasure b`, chosen by Hilbert's ε when it exists (it does for `0 < b < 1`). -/
noncomputable def slitHarmonicMeasure (b : ℝ) : ℂ → ℝ :=
  Classical.epsilon (IsSlitHarmonicMeasure b)

theorem slitHarmonicMeasure_spec {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    IsSlitHarmonicMeasure b (slitHarmonicMeasure b) := by
  have h : ∃ ω : ℂ → ℝ, IsSlitHarmonicMeasure b ω :=
    (slitHarmonicMeasure_existsUnique hb hb1).imp fun _ h => h.1
  exact Classical.epsilon_spec h

/-- **Main statement (S18).** `h = hSlit b` on `(b, 1)` where `h` is the harmonic measure of the unit circle in
`Ω = {|w| < 1} \ [0, b]`. -/
theorem slitHarmonicMeasure_eq_hSlit {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    slitHarmonicMeasure b z = hSlit b z :=
  isSlitHarmonicMeasure_eq_hSlit hb hb1 (slitHarmonicMeasure_spec hb hb1) hz

/-- The paper's identity `h(w) = log(|Φ(w)|/R)/log(1/R)` for all `w ∈ Ω` with an explicit conformal map
`Φ : Ω → {R < |ζ| < 1}` (bijective, holomorphic, `Φ' ≠ 0`, `|Φ| → 1` at the circle, `|Φ| → R` at the slit). -/
theorem slitHarmonicMeasure_eq_log_conformal {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∃ Φ : ℂ → ℂ,
      BijOn Φ (slitDisk b) {ζ : ℂ | R < ‖ζ‖ ∧ ‖ζ‖ < 1} ∧
      DifferentiableOn ℂ Φ (slitDisk b) ∧ (∀ w ∈ slitDisk b, deriv Φ w ≠ 0) ∧
      (∀ ξ : ℂ, ‖ξ‖ = 1 → Tendsto (fun w => ‖Φ w‖) (𝓝[slitDisk b] ξ) (𝓝 1)) ∧
      (∀ ξ ∈ slitSet b, Tendsto (fun w => ‖Φ w‖) (𝓝[slitDisk b] ξ) (𝓝 R)) ∧
      ∀ w ∈ slitDisk b, slitHarmonicMeasure b w = Real.log (‖Φ w‖ / R) / Real.log (1 / R) := by
  obtain ⟨C⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  exact ⟨C.R, cert_R_pos C, C.hR1, invMap C, invMap_bijOn hb hb1 C, invMap_differentiableOn hb hb1 C,
    fun w hw => invMap_deriv_ne hb hb1 C hw, fun ξ hξ => tendsto_norm_invMap_outer hb hb1 C hξ,
    fun ξ hξ => tendsto_norm_invMap_slit hb hb1 C hξ,
    fun w hw => isSlitHarmonicMeasure_eq_log hb hb1 C (slitHarmonicMeasure_spec hb hb1) hw⟩

/-- The harmonic measure takes values in `(0, 1)` on `Ω`. -/
theorem slitHarmonicMeasure_mem_Ioo {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {w : ℂ} (hw : w ∈ slitDisk b) :
    slitHarmonicMeasure b w ∈ Ioo 0 1 := by
  obtain ⟨C⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  rw [(slitHarmonicMeasure_spec hb hb1).eqOn (annularCoord_isSlitHarmonicMeasure hb hb1 C) hw]
  exact annularCoord_mem_Ioo hb hb1 C hw

/-- `h(z) > γ(z) = log(z/b)/log(1/b)` on `(b, 1)` for the harmonic measure `h` (S18, after Lemma B). -/
theorem slitHarmonicMeasure_gt_gamma {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {z : ℝ} (hz : z ∈ Ioo b 1) :
    Real.log (z / b) / Real.log (1 / b) < slitHarmonicMeasure b z := by
  rw [slitHarmonicMeasure_eq_hSlit hb hb1 hz]
  exact Paper1Revision36.hSlit_gt_gamma hb hb1 hz

/-- **Lemma A's boundary bound for the harmonic measure (S18):** `1 − h(w) ≤ K (1 − |w|)` on all of `Ω`. -/
theorem slitHarmonicMeasure_one_sub_le {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ w ∈ slitDisk b, 1 - slitHarmonicMeasure b w ≤ K * (1 - ‖w‖) := by
  obtain ⟨C⟩ := Paper1Revision36.slitAnnulusCert_exists b hb hb1
  have hK : 0 < C.collar_c * C.R * (Real.log 1 - Real.log C.R) :=
    mul_pos (mul_pos C.collar_pos (cert_R_pos C)) (annularCoord_den_pos C)
  refine ⟨(C.collar_c * C.R * (Real.log 1 - Real.log C.R))⁻¹, inv_pos.mpr hK, fun w hw => ?_⟩
  rw [(slitHarmonicMeasure_spec hb hb1).eqOn (annularCoord_isSlitHarmonicMeasure hb hb1 C) hw, ← div_eq_inv_mul]
  exact one_sub_annularCoord_le hb hb1 C hw

end Paper1Revision46
