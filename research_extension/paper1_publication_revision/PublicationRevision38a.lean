import PublicationRevision34
import PublicationRevision35

/-!
# Paper 1, Revision 38a: Lemma A of Supplement S18 from a slit-annulus certificate

The two-constants estimate in the certificate's annular coordinate, the choice of the inner
radius with its explicit exponent loss, and the finite signed certificate (replacing the
infinite-dimensional duality by the finite separation of Revisions 33–34).
-/

open Set Filter
open Paper1Revision33 Paper1Revision34 Paper1Revision35

namespace Paper1Revision38

/-- Complex evaluation of a finite real coefficient vector. -/
noncomputable def polyEval {N : ℕ} (p : EuclideanSpace ℝ (Fin N)) (w : ℂ) : ℂ :=
  ∑ j : Fin N, (p j : ℂ) * w ^ j.val

theorem polyEval_differentiable {N : ℕ} (p : EuclideanSpace ℝ (Fin N)) :
    Differentiable ℂ (polyEval p) := by
  unfold polyEval
  fun_prop

theorem polyEval_ofReal {N : ℕ} (p : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    polyEval p (r : ℂ) = ((∑ j : Fin N, p j * r ^ j.val : ℝ) : ℂ) := by
  unfold polyEval
  push_cast
  rfl

theorem cert_collar_le_one {b : ℝ} (C : SlitAnnulusCert b) {ρ : ℝ} (hρ : C.R ≤ ρ) :
    C.collar_c * (1 - ρ) ≤ 1 := by
  have hR0 : 0 < C.R := C.hRin.trans C.hRinR
  have hn : ‖((C.R : ℝ) : ℂ)‖ = C.R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0]
  have h := C.collar (C.R : ℂ) (by rw [hn]) (by rw [hn]; exact C.hR1.le)
  rw [hn] at h
  have h2 : C.collar_c * (1 - ρ) ≤ C.collar_c * (1 - C.R) :=
    mul_le_mul_of_nonneg_left (by linarith) C.collar_pos.le
  linarith [norm_nonneg (C.Ψ (C.R : ℂ))]

/-- The slit is nonempty because the inner circle maps into it, so `0 ≤ b`. -/
theorem cert_b_nonneg {b : ℝ} (C : SlitAnnulusCert b) : 0 ≤ b := by
  have hR0 : 0 < C.R := C.hRin.trans C.hRinR
  have h := C.inner (C.R : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0])
  exact h.2.1.trans h.2.2

/-- C1. The two-constants estimate in the certificate's annular coordinate, for the
normalized residual `u = 1 - (z - w) p(w)` of one finite coefficient vector. The inner
circle maps into the slit (where `|u|` is the approximation error) and the circle of
radius `ρ` maps inside the disk of radius `1 - collar_c (1 - ρ)` (Hardy bound). -/
theorem cert_residual_tradeoff {b : ℝ} (C : SlitAnnulusCert b) {z : ℝ} (hz : z ∈ Ioo b 1)
    {ρ : ℝ} (hρ : ‖C.ζ₀ z‖ < ρ) (hρ1 : ρ < 1)
    {N : ℕ} (p : EuclideanSpace ℝ (Fin N)) {ε B Λ : ℝ} (hε : 0 < ε) (hεB : ε ≤ B)
    (hΛ : 0 < Λ)
    (happrox : ∀ r ∈ Icc (0:ℝ) b,
      |B / (z - r) - (B / ε) * (∑ j : Fin N, p j * r ^ j.val)| ≤ Λ) :
    let η := ε * Real.sqrt (C.collar_c * (1 - ρ)) / 2
    let h := (Real.log ‖C.ζ₀ z‖ - Real.log C.R) / (Real.log ρ - Real.log C.R)
    let q := h / (1 - h)
    min (1/2) ((2:ℝ) ^ (-q)) * (η ^ h * B ^ (1 - h)) ≤ ‖p‖ + Λ := by
  intro η h q
  have hR0 : 0 < C.R := C.hRin.trans C.hRinR
  have hb0 := cert_b_nonneg C
  have hz0 := C.ζ₀_mem z hz
  have hRρ : C.R < ρ := hz0.1.trans hρ
  have hB : 0 < B := hε.trans_le hεB
  have hcol : 0 < C.collar_c * (1 - ρ) := mul_pos C.collar_pos (by linarith)
  have hsq : 0 < Real.sqrt (C.collar_c * (1 - ρ)) := Real.sqrt_pos.mpr hcol
  have hsq1 : Real.sqrt (C.collar_c * (1 - ρ)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact cert_collar_le_one C hRρ.le
  let p' : EuclideanSpace ℝ (Fin N) := ε⁻¹ • p
  let F : ℂ → ℂ := fun ζ => 1 - ((z : ℂ) - C.Ψ ζ) * polyEval p' (C.Ψ ζ)
  let H : ℝ := 1 + 2 * (‖p‖ / ε) / Real.sqrt (C.collar_c * (1 - ρ))
  have hsub : {w : ℂ | ‖w‖ ∈ Icc C.R ρ} ⊆ {ζ : ℂ | C.Rin < ‖ζ‖ ∧ ‖ζ‖ < C.Rout} := by
    intro w hw
    exact ⟨C.hRinR.trans_le hw.1, hw.2.trans_lt (hρ1.trans C.hRout)⟩
  have hdF : DifferentiableOn ℂ F {w : ℂ | ‖w‖ ∈ Icc C.R ρ} := by
    have hΨ := C.holo.mono hsub
    have hP : DifferentiableOn ℂ (fun ζ => polyEval p' (C.Ψ ζ)) {w : ℂ | ‖w‖ ∈ Icc C.R ρ} :=
      (polyEval_differentiable p').comp_differentiableOn hΨ
    exact (differentiableOn_const _).sub ((differentiableOn_const _ |>.sub hΨ).mul hP)
  have hmain := annular_residual_modulus F (C.ζ₀ z) C.R ρ (Λ / B) H η B hR0 hRρ
    ⟨hz0.1, hρ⟩ hdF.continuousOn
    (hdF.mono (fun w hw => ⟨hw.1.le, hw.2.le⟩))
    (by
      intro ζ hζ
      have hs := C.inner ζ hζ
      obtain ⟨him, hre0, hreb⟩ := hs
      set r := (C.Ψ ζ).re
      have hw : C.Ψ ζ = (r : ℂ) := Complex.ext (by simp [r]) (by simpa using him)
      have hzr : 0 < z - r := by linarith [hz.1]
      have hzr1 : z - r ≤ 1 := by linarith [hz.2]
      have hval : F ζ = ((1 - (z - r) * (ε⁻¹ * ∑ j : Fin N, p j * r ^ j.val) : ℝ) : ℂ) := by
        simp only [F, hw, polyEval_ofReal]
        push_cast
        congr 2
        simp only [p', PiLp.smul_apply, smul_eq_mul]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
      have hA := happrox r ⟨hre0, hreb⟩
      have hid : 1 - (z - r) * (ε⁻¹ * ∑ j : Fin N, p j * r ^ j.val) =
          ((z - r) / B) * (B / (z - r) - (B / ε) * (∑ j : Fin N, p j * r ^ j.val)) := by
        field_simp
      rw [hid, abs_mul, abs_of_pos (div_pos hzr hB)]
      calc
        (z - r) / B * |B / (z - r) - B / ε * ∑ j : Fin N, p j * r ^ j.val|
            ≤ (z - r) / B * Λ := mul_le_mul_of_nonneg_left hA (div_pos hzr hB).le
        _ ≤ 1 / B * Λ := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hzr1 hB.le) hΛ.le
        _ = Λ / B := by ring)
    (by
      intro ζ hζ
      have hcl := C.collar ζ (by rw [hζ]; exact hRρ.le) (by rw [hζ]; exact hρ1.le)
      rw [hζ] at hcl
      set w := C.Ψ ζ
      have hw1 : ‖w‖ < 1 := by linarith
      have hpoly := finite_polynomial_disk_bound p' w ‖w‖ (norm_nonneg _) hw1 le_rfl
      have hp' : ‖p'‖ = ‖p‖ / ε := by
        simp only [p', norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
        ring
      have hgap : C.collar_c * (1 - ρ) ≤ 1 - ‖w‖ ^ 2 := by
        nlinarith [norm_nonneg w]
      have hsq2 : Real.sqrt (C.collar_c * (1 - ρ)) ≤ Real.sqrt (1 - ‖w‖ ^ 2) :=
        Real.sqrt_le_sqrt hgap
      have hpb : ‖polyEval p' w‖ ≤ (‖p‖ / ε) / Real.sqrt (C.collar_c * (1 - ρ)) := by
        rw [← hp']
        exact hpoly.trans (div_le_div_of_nonneg_left (norm_nonneg _) hsq hsq2)
      have hzw : ‖(z : ℂ) - w‖ ≤ 2 := by
        have := norm_sub_le (z : ℂ) w
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hz.1] :
          (0:ℝ) < z)] at this
        linarith [hz.2]
      calc
        ‖F ζ‖ ≤ ‖(1:ℂ)‖ + ‖((z : ℂ) - w) * polyEval p' w‖ := norm_sub_le _ _
        _ = 1 + ‖(z : ℂ) - w‖ * ‖polyEval p' w‖ := by rw [norm_one, norm_mul]
        _ ≤ 1 + 2 * ((‖p‖ / ε) / Real.sqrt (C.collar_c * (1 - ρ))) := by
          gcongr
        _ = H := by simp only [H]; ring)
    (div_pos hΛ hB)
    (by
      simp only [H]
      have : 0 ≤ 2 * (‖p‖ / ε) / Real.sqrt (C.collar_c * (1 - ρ)) := by positivity
      linarith)
    (by positivity)
    (by
      calc
        η ≤ ε * 1 / 2 := by
          simp only [η]
          gcongr
        _ ≤ B := by linarith)
    (by
      simp only [F, C.ζ₀_maps z hz, sub_self, zero_mul, sub_zero])
  have he : η * (H - 1) + B * (Λ / B) = ‖p‖ + Λ := by
    simp only [η, H]
    field_simp
    ring
  simpa only [he] using hmain


/-- The exponent `hSlit b z` lies in `(0, 1)`, read off from the certificate's preimage. -/
theorem cert_hSlit_mem {b : ℝ} (C : SlitAnnulusCert b) {z : ℝ} (hz : z ∈ Ioo b 1) :
    hSlit b z ∈ Ioo (0:ℝ) 1 := by
  have hR0 : 0 < C.R := C.hRin.trans C.hRinR
  have hm := C.ζ₀_mem z hz
  rw [C.ζ₀_norm z hz] at hm
  have hlR := Real.log_neg hR0 C.hR1
  have h1 := Real.log_lt_log hR0 hm.1
  have h2 := Real.log_lt_log (Real.rpow_pos_of_pos hR0 _) hm.2
  rw [Real.log_rpow hR0] at h1 h2
  rw [Real.log_one] at h2
  constructor
  · nlinarith
  · by_contra hc
    push Not at hc
    nlinarith

/-- C4. For every finite depth `N`, the certificate yields finitely supported signed
weights on `[0, b]` with variation at most `B`, full squared moment sum at most
`ε² + B² b^(2N)/(1-b²)`, and Stieltjes value at `z` at least a third of the annular
lower modulus. This is the finite-dimensional separation of Revisions 33–34 applied to the
certificate's two-constants bound; no infinite-dimensional duality is used. -/
theorem cert_signed_certificate {b : ℝ} (C : SlitAnnulusCert b) {z : ℝ} (hz : z ∈ Ioo b 1)
    {ρ : ℝ} (hρ : ‖C.ζ₀ z‖ < ρ) (hρ1 : ρ < 1) (N : ℕ) {ε B : ℝ} (hε : 0 < ε)
    (hεB : ε ≤ B) :
    let η := ε * Real.sqrt (C.collar_c * (1 - ρ)) / 2
    let h := (Real.log ‖C.ζ₀ z‖ - Real.log C.R) / (Real.log ρ - Real.log C.R)
    let q := h / (1 - h)
    let K := min (1/2) ((2:ℝ) ^ (-q)) * (η ^ h * B ^ (1 - h))
    ∃ (s : Finset (Icc (0:ℝ) b)) (ω : s → ℝ),
      let k := fun j : ℕ => ∑ i : s, ω i * i.val.val ^ j
      (∑ i, |ω i|) ≤ B ∧ Summable (fun j => (k j) ^ 2) ∧
      (∑' j, (k j) ^ 2) ≤ ε ^ 2 + B ^ 2 * b ^ (2 * N) / (1 - b ^ 2) ∧
      K / 3 ≤ finiteStieltjes Finset.univ ω (fun i : s => i.val.val) z := by
  intro η h q K
  have hb0 := cert_b_nonneg C
  have hb1 : b < 1 := hz.1.trans hz.2
  have hB : 0 < B := hε.trans_le hεB
  have hR0 : 0 < C.R := C.hRin.trans C.hRinR
  have hRρ : C.R < ρ := (C.ζ₀_mem z hz).1.trans hρ
  have hcol : 0 < C.collar_c * (1 - ρ) := mul_pos C.collar_pos (by linarith)
  have hη : 0 < η := by positivity
  have hK : 0 < K := by
    have : 0 < min (1/2 : ℝ) ((2:ℝ) ^ (-q)) := lt_min (by norm_num) (by positivity)
    positivity
  obtain ⟨s, ω, h1, h2, h3, h4⟩ := interval_signed_certificate_full_moments N b z B ε
    (K / 2) (K / 3) hb0 hb1 hB hε (by linarith) (by
      intro p hp
      by_contra hcon
      push Not at hcon
      have ht := cert_residual_tradeoff C hz hρ hρ1 p hε hεB (Λ := K / 2) (by linarith)
        (fun r hr => (hcon r hr).le)
      change K ≤ ‖p‖ + K / 2 at ht
      linarith)
  exact ⟨s, ω, h1, h2, h3, h4⟩


/-! ## C2/C3: the choice of the inner radius and the exponent loss -/


theorem one_sub_exp_neg_ge (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1) :
    lam/2 ≤ 1 - Real.exp (-lam) := by
  have he := Real.add_one_le_exp lam
  have hpos := Real.exp_pos lam
  rw [Real.exp_neg]
  have : (Real.exp lam)⁻¹ ≤ 1 - lam/2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  linarith

/-- Exponent comparison for the annular coordinate at an inner radius. -/
theorem annular_exponent_bounds (ℓ h lam h' : ℝ) (hℓ : 0 < ℓ) (hh0 : 0 < h) (hh1 : h < 1)
    (hlam0 : 0 < lam) (hlam2 : lam ≤ (1-h)*ℓ/2)
    (hh' : h' = ((1-h)*(-ℓ) - (-ℓ)) / (-lam - (-ℓ))) :
    h ≤ h' ∧ h' - h ≤ 2*lam/ℓ ∧ h'/(1-h') ≤ 2*h/(1-h) ∧ h' < 1 := by
  have h1h : 0 < 1 - h := by linarith
  have hden : 0 < ℓ - lam := by nlinarith
  have he : h' = h*ℓ/(ℓ-lam) := by rw [hh']; congr 1 <;> ring
  have hge : h ≤ h' := by
    rw [he, le_div_iff₀ hden]; nlinarith
  have hdiff : h' - h ≤ 2*lam/ℓ := by
    rw [he, div_sub' hden.ne', div_le_div_iff₀ hden hℓ]
    nlinarith [mul_pos hh0 hlam0, mul_pos hlam0 hℓ]
  have hmax : h'*(1+h) ≤ 2*h := by
    rw [he, div_mul_eq_mul_div, div_le_iff₀ hden]
    nlinarith [mul_pos hh0 hℓ]
  have hh'1 : h' < 1 := by nlinarith
  refine ⟨hge, hdiff, ?_, hh'1⟩
  rw [div_le_div_iff₀ (by linarith) h1h]
  nlinarith



theorem modulus_choice_bound (ℓ h h' c x B L ρ : ℝ) (hℓ : 0 < ℓ) (hh0 : 0 < h)
    (hh1 : h < 1) (hc : 0 < c) (hx : 0 < x) (hB : 0 < B) (δ : ℝ) (hδ : δ = x*B) (hL1 : 1 ≤ L)
    (hLx : Real.log x = -L) (hρlow : 1/L/2 ≤ 1-ρ) (hcol : c*(1-ρ) ≤ 1)
    (hdiff : h' - h ≤ 2*(1/L)/ℓ) (hq : h'/(1-h') ≤ 2*h/(1-h)) :
    min (1/2) ((2:ℝ)^(-(2*h/(1-h)))) * (Real.sqrt (c/2)/2)^h * Real.exp (-((2/ℓ)*(2+2/c)))
      * (B^(1-h) * (δ/Real.sqrt L)^h) ≤
      min (1/2) ((2:ℝ)^(-(h'/(1-h')))) *
        ((δ * Real.sqrt (c*(1-ρ)) / 2)^h' * B^(1-h')) := by
  subst hδ
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL1
  have hρ1 : 0 < 1 - ρ := lt_of_lt_of_le (by positivity) hρlow
  have hcol0 : 0 < c*(1-ρ) := mul_pos hc hρ1
  have hcq : min (1/2) ((2:ℝ)^(-(2*h/(1-h)))) ≤ min (1/2) ((2:ℝ)^(-(h'/(1-h')))) := by
    apply min_le_min le_rfl
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hs0 : 0 < Real.sqrt (c*(1-ρ)) / 2 := by positivity
  have hs1 : Real.sqrt (c*(1-ρ)) / 2 ≤ 1/2 := by
    have := Real.sqrt_le_one.mpr hcol; linarith
  have hslow : Real.sqrt (c/2) / 2 / Real.sqrt L ≤ Real.sqrt (c*(1-ρ)) / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hcl : c/2 ≤ c*(1-ρ)*L := by
      have h1 := mul_le_mul_of_nonneg_left hρlow hc.le
      have h2 : c*(1/L/2)*L = c/2 := by field_simp
      nlinarith
    have := Real.sqrt_le_sqrt hcl
    rw [Real.sqrt_mul (by positivity) L] at this
    nlinarith
  have hinvs : 1/(Real.sqrt (c*(1-ρ)) / 2) ≤ 1 + 2*L/c := by
    have hsq : 0 < Real.sqrt (c/2) / 2 / Real.sqrt L := by positivity
    have h1 := one_div_le_one_div_of_le hsq hslow
    have h2 : 1/(Real.sqrt (c/2) / 2 / Real.sqrt L) = 2*Real.sqrt (2*L/c) := by
      rw [show 2*L/c = L/(c/2) by field_simp, Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ c/2)]
      field_simp
    have h3 : 2*Real.sqrt (2*L/c) ≤ 1 + 2*L/c := by
      have hu := Real.sq_sqrt (show 0 ≤ 2*L/c by positivity)
      nlinarith [sq_nonneg (Real.sqrt (2*L/c) - 1)]
    linarith
  have hlogs : -(1 + 2*L/c) ≤ Real.log (Real.sqrt (c*(1-ρ)) / 2) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1/(Real.sqrt (c*(1-ρ)) / 2) by positivity)
    rw [one_div, Real.log_inv] at this
    rw [one_div] at hinvs
    linarith
  have hy0 : 0 < x * (Real.sqrt (c*(1-ρ)) / 2) := by positivity
  have hlogy : -(L*(2+2/c)) ≤ Real.log (x * (Real.sqrt (c*(1-ρ)) / 2)) := by
    rw [Real.log_mul hx.ne' hs0.ne', hLx]
    have : 2*L/c = L*(2/c) := by ring
    nlinarith
  have hx1 : x < 1 := by
    have : Real.log x < 0 := by rw [hLx]; linarith
    exact (Real.log_neg_iff hx).1 this
  have hy1 : x * (Real.sqrt (c*(1-ρ)) / 2) < 1 := by nlinarith
  have hpowloss : Real.exp (-((2/ℓ)*(2+2/c))) ≤ (x * (Real.sqrt (c*(1-ρ)) / 2))^(h'-h) := by
    rw [Real.rpow_def_of_pos hy0, Real.exp_le_exp]
    have hneg : Real.log (x * (Real.sqrt (c*(1-ρ)) / 2)) < 0 := Real.log_neg hy0 hy1
    calc -((2/ℓ)*(2+2/c)) = -(L*(2+2/c))*(2*(1/L)/ℓ) := by field_simp
      _ ≤ Real.log (x * (Real.sqrt (c*(1-ρ)) / 2)) * (2*(1/L)/ℓ) :=
          mul_le_mul_of_nonneg_right hlogy (by positivity)
      _ ≤ _ := mul_le_mul_of_nonpos_left hdiff hneg.le
  have hyh : (x/Real.sqrt L)^h * (Real.sqrt (c/2)/2)^h ≤
      (x * (Real.sqrt (c*(1-ρ)) / 2))^h := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hh0.le
    calc x/Real.sqrt L * (Real.sqrt (c/2)/2) = x * (Real.sqrt (c/2)/2/Real.sqrt L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hslow hx.le
  have hsplit : ((x*B) * Real.sqrt (c*(1-ρ)) / 2)^h' * B^(1-h') =
      B * ((x * (Real.sqrt (c*(1-ρ)) / 2))^h * (x * (Real.sqrt (c*(1-ρ)) / 2))^(h'-h)) := by
    rw [show (x*B) * Real.sqrt (c*(1-ρ)) / 2 = (x * (Real.sqrt (c*(1-ρ)) / 2)) * B by ring,
      Real.mul_rpow hy0.le hB.le, ← Real.rpow_add hy0, Real.rpow_sub hB, Real.rpow_one,
      show h + (h'-h) = h' by ring]
    field_simp
  have hsplit2 : B^(1-h) * ((x*B)/Real.sqrt L)^h = B * (x/Real.sqrt L)^h := by
    rw [show (x*B)/Real.sqrt L = (x/Real.sqrt L)*B by ring,
      Real.mul_rpow (by positivity) hB.le, Real.rpow_sub hB, Real.rpow_one]
    field_simp
  rw [hsplit, hsplit2]
  calc min (1/2) ((2:ℝ)^(-(2*h/(1-h)))) * (Real.sqrt (c/2)/2)^h * Real.exp (-((2/ℓ)*(2+2/c)))
        * (B * (x/Real.sqrt L)^h)
      = min (1/2) ((2:ℝ)^(-(2*h/(1-h)))) *
          (B * (((x/Real.sqrt L)^h * (Real.sqrt (c/2)/2)^h) * Real.exp (-((2/ℓ)*(2+2/c))))) := by
        ring
    _ ≤ _ := by
        apply mul_le_mul hcq _ (by positivity) (le_min (by norm_num) (by positivity))
        apply mul_le_mul_of_nonneg_left _ hB.le
        exact mul_le_mul hyh hpowloss (Real.exp_pos _).le (by positivity)


theorem exp_lt_one_of_neg {x : ℝ} (h : x < 0) : Real.exp x < 1 :=
  (Real.exp_lt_exp.2 h).trans_eq Real.exp_zero

/-! ## Finite signed measures on `[0, b]` as weighted real atoms -/

/-- Re-index weights on a finite set of points of `[0, b]` by the points themselves. -/
theorem subtype_weights_to_real {b : ℝ} (s : Finset (Icc (0:ℝ) b)) (ω : s → ℝ) :
    ∃ (S : Finset ℝ) (ν : ℝ → ℝ), (∀ r ∈ S, r ∈ Icc 0 b) ∧ (∀ r ∉ S, ν r = 0) ∧
      ∀ g : ℝ → ℝ → ℝ, (∑ r ∈ S, g (ν r) r) = ∑ i : s, g (ω i) i.val.val := by
  classical
  let ν : ℝ → ℝ := fun r =>
    if h : r ∈ Icc (0:ℝ) b then (if h' : (⟨r, h⟩ : Icc (0:ℝ) b) ∈ s then ω ⟨_, h'⟩ else 0)
    else 0
  refine ⟨s.map (Function.Embedding.subtype _), ν, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hr
    exact i.property
  · intro r hr
    simp only [ν]
    split_ifs with h h'
    · exact absurd (Finset.mem_map.2 ⟨_, h', rfl⟩) hr
    · rfl
    · rfl
  · intro g
    rw [Finset.sum_map, ← Finset.sum_attach, Finset.univ_eq_attach]
    apply Finset.sum_congr rfl
    intro i _
    have h1 : i.val.val ∈ Icc (0:ℝ) b := i.val.property
    have h2 : (⟨i.val.val, h1⟩ : Icc (0:ℝ) b) ∈ s := i.property
    simp only [Function.Embedding.subtype_apply, ν, h1, h2, dite_true]

/-- A finite moment depth at which the geometric tail is below `δ²`. -/
theorem exists_tail_depth (b B δ : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) (hB : 0 < B) (hδ : 0 < δ) :
    ∃ N : ℕ, B ^ 2 * b ^ (2 * N) / (1 - b ^ 2) ≤ δ ^ 2 := by
  have hb2 : 0 < 1 - b ^ 2 := by nlinarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ ^ 2 * (1 - b ^ 2) / B ^ 2 by positivity) hb1
  refine ⟨n, ?_⟩
  have hbn : b ^ (2 * n) ≤ b ^ n := by
    rw [pow_mul']
    have h0 := pow_nonneg hb0 n
    have h1 := pow_le_one₀ hb0 hb1.le (n := n)
    nlinarith
  rw [div_le_iff₀ hb2]
  have := lt_of_le_of_lt hbn hn
  rw [lt_div_iff₀ (by positivity)] at this
  nlinarith

/-- C5. Centering at the endpoint `b`: subtracting the total mass at `b` gives zero mass,
costs at most the mass in variation, at most a factor in the squared moments and at most
`δ/(z-b)` in the Stieltjes value. -/
theorem center_signed_at_endpoint (S : Finset ℝ) (ν : ℝ → ℝ) (b z δ Bv : ℝ)
    (hS : ∀ r ∈ S, r ∈ Icc 0 b) (hb0 : 0 ≤ b) (hb1 : b < 1) (hz : b < z)
    (hν0 : ∀ r ∉ S, ν r = 0) (hTV : (∑ r ∈ S, |ν r|) ≤ Bv) (hδ : 0 ≤ δ)
    (hsum : Summable (fun j : ℕ => (∑ r ∈ S, ν r * r ^ j) ^ 2))
    (hmom : (∑' j : ℕ, (∑ r ∈ S, ν r * r ^ j) ^ 2) ≤ δ ^ 2) :
    let μ := ∑ r ∈ insert b S, ν r
    let ν' := fun r => ν r - (if r = b then μ else 0)
    (∀ r ∈ insert b S, r ∈ Icc 0 b) ∧ (∑ r ∈ insert b S, ν' r) = 0 ∧
      (∑ r ∈ insert b S, |ν' r|) ≤ Bv + δ ∧
      Summable (fun j : ℕ => (∑ r ∈ insert b S, ν' r * r ^ j) ^ 2) ∧
      (∑' j : ℕ, (∑ r ∈ insert b S, ν' r * r ^ j) ^ 2) ≤ 2 * δ ^ 2 + 2 * δ ^ 2 / (1 - b ^ 2) ∧
      (∑ r ∈ S, ν r / (z - r)) - δ / (z - b) ≤ ∑ r ∈ insert b S, ν' r / (z - r) := by
  intro μ ν'
  classical
  have hins (f : ℝ → ℝ) : (∑ r ∈ insert b S, ν r * f r) = ∑ r ∈ S, ν r * f r := by
    by_cases hb : b ∈ S
    · rw [Finset.insert_eq_of_mem hb]
    · rw [Finset.sum_insert hb, hν0 b hb, zero_mul, zero_add]
  have hinsabs : (∑ r ∈ insert b S, |ν r|) = ∑ r ∈ S, |ν r| := by
    by_cases hb : b ∈ S
    · rw [Finset.insert_eq_of_mem hb]
    · rw [Finset.sum_insert hb, hν0 b hb, abs_zero, zero_add]
  obtain ⟨hm, hvar, hlin⟩ := center_finite_signed_direction (insert b S) ν b
    (Finset.mem_insert_self b S)
  have hμk : μ = ∑ r ∈ S, ν r * r ^ 0 := by
    simp only [μ, pow_zero, mul_one]
    simpa using hins (fun _ => 1)
  have hμ : |μ| ≤ δ := by
    have h0 : (∑ r ∈ S, ν r * r ^ 0) ^ 2 ≤ δ ^ 2 :=
      (hsum.le_tsum 0 (fun j _ => sq_nonneg _)).trans hmom
    rw [← hμk] at h0
    exact abs_le_of_sq_le_sq' h0 hδ |> fun h => abs_le.2 h
  have hb2 : 0 < 1 - b ^ 2 := by nlinarith
  have hbsq : b ^ 2 < 1 := by linarith
  have hk' (j : ℕ) : (∑ r ∈ insert b S, ν' r * r ^ j) = (∑ r ∈ S, ν r * r ^ j) - μ * b ^ j := by
    rw [hlin (fun r => r ^ j), hins (fun r => r ^ j)]
  have hgeo := (summable_geometric_of_lt_one (sq_nonneg b) hbsq).mul_left (2 * μ ^ 2)
  have hbound (j : ℕ) : (∑ r ∈ insert b S, ν' r * r ^ j) ^ 2 ≤
      2 * (∑ r ∈ S, ν r * r ^ j) ^ 2 + 2 * μ ^ 2 * (b ^ 2) ^ j := by
    rw [hk', ← pow_mul, mul_comm 2 j, pow_mul]
    nlinarith [sq_nonneg ((∑ r ∈ S, ν r * r ^ j) + μ * b ^ j)]
  have hsum2 := (hsum.mul_left 2).add hgeo
  have hs' : Summable (fun j : ℕ => (∑ r ∈ insert b S, ν' r * r ^ j) ^ 2) :=
    hsum2.of_nonneg_of_le (fun _ => sq_nonneg _) hbound
  refine ⟨?_, hm, ?_, hs', ?_, ?_⟩
  · intro r hr
    rcases Finset.mem_insert.1 hr with h | h
    · rw [h]; exact ⟨hb0, le_rfl⟩
    · exact hS r h
  · rw [hinsabs] at hvar
    linarith
  · calc (∑' j : ℕ, (∑ r ∈ insert b S, ν' r * r ^ j) ^ 2)
        ≤ ∑' j : ℕ, (2 * (∑ r ∈ S, ν r * r ^ j) ^ 2 + 2 * μ ^ 2 * (b ^ 2) ^ j) :=
          hs'.tsum_le_tsum hbound hsum2
      _ = 2 * (∑' j : ℕ, (∑ r ∈ S, ν r * r ^ j) ^ 2) + 2 * μ ^ 2 * (1 - b ^ 2)⁻¹ := by
          rw [(hsum.mul_left 2).tsum_add hgeo, tsum_mul_left, tsum_mul_left,
            tsum_geometric_of_lt_one (sq_nonneg b) hbsq]
      _ ≤ 2 * δ ^ 2 + 2 * δ ^ 2 / (1 - b ^ 2) := by
          have hμ2 : μ ^ 2 ≤ δ ^ 2 := by
            have := sq_le_sq' (abs_le.1 hμ).1 (abs_le.1 hμ).2
            simpa using this
          rw [div_eq_mul_inv]
          have hi : 0 ≤ (1 - b ^ 2)⁻¹ := inv_nonneg.2 hb2.le
          nlinarith
  · have hzb : 0 < z - b := by linarith
    have hl := hlin (fun r => (z - r)⁻¹)
    have hl2 := hins (fun r => (z - r)⁻¹)
    simp only [div_eq_mul_inv] at hl hl2 ⊢
    rw [hl, hl2]
    have : μ * (z - b)⁻¹ ≤ δ * (z - b)⁻¹ :=
      mul_le_mul_of_nonneg_right ((le_abs_self μ).trans hμ) (inv_nonneg.2 hzb.le)
    linarith

/-! ## Lemma A of Supplement S18, from a certificate -/

/-- **Lemma A (lower bound on the modulus), with the duality replaced by the finite
separation of Revisions 33–34.** For every `z ∈ (b, 1)` there are `c > 0` and `x₀ ∈ (0,1)`
such that for all `B > 0` and `0 < δ ≤ x₀ B` there is a finitely supported signed measure
`ν` on `[0, b]` with total variation at most `B`, full squared moment sum at most `2δ²`,
and `G_ν(z) ≥ c B^(1-h) (δ / log^(1/2)(B/δ))^h`, `h = hSlit b z`. -/
theorem lemmaA_signed_measure {b : ℝ} (C : SlitAnnulusCert b) {z : ℝ} (hz : z ∈ Ioo b 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ < 1 ∧
      ∀ B δ : ℝ, 0 < B → 0 < δ → δ ≤ x₀ * B →
        ∃ (S : Finset ℝ) (ν : ℝ → ℝ), (∀ r ∈ S, r ∈ Icc 0 b) ∧ (∀ r ∉ S, ν r = 0) ∧
          (∑ r ∈ S, |ν r|) ≤ B ∧
          Summable (fun j : ℕ => (∑ r ∈ S, ν r * r ^ j) ^ 2) ∧
          (∑' j : ℕ, (∑ r ∈ S, ν r * r ^ j) ^ 2) ≤ 2 * δ ^ 2 ∧
          c * (B ^ (1 - hSlit b z) * (δ / Real.sqrt (Real.log (B / δ))) ^ hSlit b z) ≤
            ∑ r ∈ S, ν r / (z - r) := by
  have hb0 := cert_b_nonneg C
  have hb1 : b < 1 := hz.1.trans hz.2
  have hR0 : 0 < C.R := C.hRin.trans C.hRinR
  have hlR := Real.log_neg hR0 C.hR1
  obtain ⟨hh0, hh1⟩ := cert_hSlit_mem C hz
  set h := hSlit b z with hhdef
  set ℓ := -Real.log C.R with hℓdef
  have hℓ : 0 < ℓ := by linarith
  set cc := C.collar_c with hccdef
  have hcc : 0 < cc := C.collar_pos
  set M := max 1 (2 / ((1 - h) * ℓ)) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨min (1/2) ((2:ℝ)^(-(2*h/(1-h)))) * (Real.sqrt (cc/2)/2)^h *
      Real.exp (-((2/ℓ)*(2+2/cc))) / 3, by
        have : 0 < min (1/2 : ℝ) ((2:ℝ)^(-(2*h/(1-h)))) := lt_min (by norm_num) (by positivity)
        positivity, Real.exp (-M), Real.exp_pos _, by
        exact exp_lt_one_of_neg (by linarith), ?_⟩
  intro B δ hB hδ hδB
  set x := δ / B with hxdef
  have hx : 0 < x := div_pos hδ hB
  have hxx0 : x ≤ Real.exp (-M) := by rw [hxdef, div_le_iff₀ hB]; exact hδB
  set L := Real.log (B / δ) with hLdef
  have hLx : Real.log x = -L := by
    rw [hxdef, hLdef, Real.log_div hδ.ne' hB.ne', Real.log_div hB.ne' hδ.ne']; ring
  have hLM : M ≤ L := by
    have := Real.log_le_log hx hxx0
    rw [Real.log_exp, hLx] at this
    linarith
  have hL1 : 1 ≤ L := hM1.trans hLM
  have hLpos : 0 < L := lt_of_lt_of_le one_pos hL1
  set lam := 1 / L with hlamdef
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by rw [hlamdef, div_le_one hLpos]; exact hL1
  have hlam2 : lam ≤ (1 - h) * ℓ / 2 := by
    have h2 : 2 / ((1 - h) * ℓ) ≤ L := (le_max_right _ _).trans hLM
    have hp : 0 < (1 - h) * ℓ := mul_pos (by linarith) hℓ
    rw [hlamdef, div_le_iff₀ hLpos]
    rw [div_le_iff₀ hp] at h2
    nlinarith
  set ρ := Real.exp (-lam) with hρdef
  have hlogρ : Real.log ρ = -lam := Real.log_exp _
  have hζ := C.ζ₀_mem z hz
  have hlogζ : Real.log ‖C.ζ₀ z‖ = (1 - h) * (-ℓ) := by
    rw [C.ζ₀_norm z hz, Real.log_rpow hR0, hℓdef]; ring
  have hρζ : ‖C.ζ₀ z‖ < ρ := by
    have hpos : 0 < ‖C.ζ₀ z‖ := hR0.trans hζ.1
    rw [← Real.exp_log hpos, hρdef, Real.exp_lt_exp, hlogζ]
    nlinarith
  have hρ1 : ρ < 1 := by rw [hρdef]; exact exp_lt_one_of_neg (by linarith)
  have hRρ : C.R < ρ := hζ.1.trans hρζ
  obtain ⟨N, hN⟩ := exists_tail_depth b B δ hb0 hb1 hB hδ
  have hδB' : δ ≤ B := by
    have : Real.exp (-M) < 1 := exp_lt_one_of_neg (by linarith)
    nlinarith
  obtain ⟨s, ω, hTV, hsum, hmom, hK⟩ := cert_signed_certificate C hz hρζ hρ1 N hδ hδB'
  obtain ⟨S, ν, hS, hν0, hg⟩ := subtype_weights_to_real s ω
  refine ⟨S, ν, hS, hν0, ?_, ?_, ?_, ?_⟩
  · rw [hg (fun v _ => |v|)]; exact hTV
  · have : (fun j : ℕ => (∑ r ∈ S, ν r * r ^ j) ^ 2) =
        (fun j : ℕ => (∑ i : s, ω i * i.val.val ^ j) ^ 2) := by
      funext j; rw [hg (fun v r => v * r ^ j)]
    rw [this]; exact hsum
  · have : (fun j : ℕ => (∑ r ∈ S, ν r * r ^ j) ^ 2) =
        (fun j : ℕ => (∑ i : s, ω i * i.val.val ^ j) ^ 2) := by
      funext j; rw [hg (fun v r => v * r ^ j)]
    rw [this]
    linarith
  · rw [hg (fun v r => v / (z - r))]
    change _ ≤ finiteStieltjes Finset.univ ω (fun i : s => i.val.val) z
    refine le_trans ?_ hK
    have hex := annular_exponent_bounds ℓ h lam
      ((Real.log ‖C.ζ₀ z‖ - Real.log C.R) / (Real.log ρ - Real.log C.R)) hℓ hh0 hh1 hlam0 hlam2
      (by rw [hlogζ, hlogρ, hℓdef, neg_neg])
    have hρlow : 1 / L / 2 ≤ 1 - ρ := by
      rw [← hlamdef]; exact one_sub_exp_neg_ge lam hlam0 hlam1
    have hmc := modulus_choice_bound ℓ h
      ((Real.log ‖C.ζ₀ z‖ - Real.log C.R) / (Real.log ρ - Real.log C.R)) cc x B L ρ
      hℓ hh0 hh1 hcc hx hB δ (by rw [hxdef]; field_simp) hL1 hLx hρlow
      (cert_collar_le_one C hRρ.le) hex.2.1 hex.2.2.1
    have h3 : (0:ℝ) < 3 := by norm_num
    rw [div_mul_eq_mul_div, div_le_iff₀ h3]
    linarith

end Paper1Revision38
