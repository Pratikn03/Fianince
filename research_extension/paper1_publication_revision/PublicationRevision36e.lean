import Mathlib
import PublicationRevision35
import PublicationRevision36d

/-!
# Paper 1, Revision 36e: the explicit annulus map `Ψ_ℓ`

For `ℓ > 0`, with `L = rectPair ℓ` (periods `4ℓ`, `2πi`), half-period values `e₁ > e₃ > e₂` and
`κ = -1/√((e₁ - e₂)(e₁ - e₃))`, put

  `F(u) = κ (℘(u - ℓ - πi) - e₁)`,   `Ψ(ζ) = F(log ζ)`,   `R = e^{-ℓ}`,   `b_ℓ = κ (e₃ - e₁) ∈ (0, 1)`.

`F` is `2πi`-periodic, so `Ψ(e^u) = F(u)` for every `u`. This file proves that `Ψ` is holomorphic on
`R² < |ζ| < e^{ℓ/2}`, `|Ψ| = 1` on the unit circle, and `Ψ` maps the circle `|ζ| = R` onto the slit
`[0, b_ℓ]`.
-/

namespace Paper1Revision36

open Complex Set Filter Topology PeriodPair

section map

variable {ℓ : ℝ} (hℓ : 0 < ℓ)

/-- Real half-period values. -/
noncomputable def E₁ : ℝ := (e₁ (rectPair ℓ hℓ)).re
noncomputable def E₂ : ℝ := (e₂ (rectPair ℓ hℓ)).re
noncomputable def E₃ : ℝ := (e₃ (rectPair ℓ hℓ)).re

theorem e₁_eq : e₁ (rectPair ℓ hℓ) = (E₁ hℓ : ℂ) :=
  Complex.ext (by simp [E₁]) (by simpa using e₁_im hℓ)
theorem e₂_eq : e₂ (rectPair ℓ hℓ) = (E₂ hℓ : ℂ) :=
  Complex.ext (by simp [E₂]) (by simpa using e₂_im hℓ)
theorem e₃_eq : e₃ (rectPair ℓ hℓ) = (E₃ hℓ : ℂ) :=
  Complex.ext (by simp [E₃]) (by simpa using e₃_im hℓ)

theorem E₂_lt_E₃ : E₂ hℓ < E₃ hℓ := (e_order hℓ).1
theorem E₃_lt_E₁ : E₃ hℓ < E₁ hℓ := (e_order hℓ).2

/-- `C₁ = (e₁ - e₂)(e₁ - e₃) > 0`. -/
noncomputable def C₁ : ℝ := (E₁ hℓ - E₂ hℓ) * (E₁ hℓ - E₃ hℓ)

theorem C₁_pos : 0 < C₁ hℓ := by
  unfold C₁
  have := E₂_lt_E₃ hℓ; have := E₃_lt_E₁ hℓ
  apply mul_pos <;> linarith

/-- The normalising constant `κ = -1/√C₁ < 0`. -/
noncomputable def kap : ℝ := -1 / Real.sqrt (C₁ hℓ)

theorem kap_neg : kap hℓ < 0 := by
  unfold kap
  have := Real.sqrt_pos.2 (C₁_pos hℓ)
  exact div_neg_of_neg_of_pos (by norm_num) this

theorem kap_sq_mul : kap hℓ ^ 2 * C₁ hℓ = 1 := by
  unfold kap
  have h := C₁_pos hℓ
  rw [div_pow, Real.sq_sqrt h.le]
  field_simp

/-- The slit length `b_ℓ = κ (e₃ - e₁)`. -/
noncomputable def bOf : ℝ := kap hℓ * (E₃ hℓ - E₁ hℓ)

theorem bOf_pos : 0 < bOf hℓ := by
  unfold bOf
  exact mul_pos_of_neg_of_neg (kap_neg hℓ) (by linarith [E₃_lt_E₁ hℓ])

theorem bOf_mul : bOf hℓ * (kap hℓ * (E₂ hℓ - E₁ hℓ)) = 1 := by
  unfold bOf
  have := kap_sq_mul hℓ
  unfold C₁ at this
  linear_combination this

theorem bOf_lt_one : bOf hℓ < 1 := by
  have hb := bOf_pos hℓ
  have hm := bOf_mul hℓ
  have h23 := E₂_lt_E₃ hℓ
  -- `κ(e₂ - e₁) > κ(e₃ - e₁) = b`, and their product is `1`
  have hk := kap_neg hℓ
  have hlt : bOf hℓ < kap hℓ * (E₂ hℓ - E₁ hℓ) := by
    unfold bOf; nlinarith
  nlinarith

/-- The shift `ℓ + πi`. -/
noncomputable def shiftC (ℓ : ℝ) : ℂ := (ℓ : ℂ) + (Real.pi : ℂ) * I

/-- `F(u) = κ (℘(u - ℓ - πi) - e₁)`. -/
noncomputable def Fmap (u : ℂ) : ℂ :=
  (kap hℓ : ℂ) * ((rectPair ℓ hℓ).weierstrassP (u - shiftC ℓ) - e₁ (rectPair ℓ hℓ))

/-- The annulus map `Ψ(ζ) = F(log ζ)`. -/
noncomputable def Psi (ζ : ℂ) : ℂ := Fmap hℓ (Complex.log ζ)

/-- The inner radius `R = e^{-ℓ}`. -/
noncomputable def Rad (ℓ : ℝ) : ℝ := Real.exp (-ℓ)

theorem Fmap_add_period (u : ℂ) (n : ℤ) :
    Fmap hℓ (u + n * (2 * Real.pi * I)) = Fmap hℓ u := by
  unfold Fmap
  congr 2
  have hmem : ((n : ℂ) * (2 * Real.pi * I)) ∈ (rectPair ℓ hℓ).lattice := by
    have : ((n : ℂ) * (2 * Real.pi * I)) = (n : ℤ) • (rectPair ℓ hℓ).ω₂ := by
      rw [rectPair_ω₂]; push_cast; ring
    rw [this]; exact Submodule.smul_mem _ _ (rectPair ℓ hℓ).ω₂_mem_lattice
  have := (rectPair ℓ hℓ).weierstrassP_add_coe (u - shiftC ℓ) ⟨_, hmem⟩
  simp only at this
  rw [← this]; congr 1; ring

/-- `Ψ(e^u) = F(u)`. -/
theorem Psi_exp (u : ℂ) : Psi hℓ (Complex.exp u) = Fmap hℓ u := by
  unfold Psi
  have : Complex.exp (Complex.log (Complex.exp u)) = Complex.exp u :=
    Complex.exp_log (Complex.exp_ne_zero u)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 this
  rw [hn, Fmap_add_period]

theorem Psi_eq_of_exp {u ζ : ℂ} (h : Complex.exp u = ζ) : Psi hℓ ζ = Fmap hℓ u := by
  rw [← h, Psi_exp]

/-- Lattice avoidance: if `-4ℓ < Re(u) - ℓ < 0` then `u - (ℓ + πi)` is not a lattice point. -/
theorem shift_notMem {u : ℂ} (h1 : -3 * ℓ < u.re) (h2 : u.re < ℓ) :
    u - shiftC ℓ ∉ (rectPair ℓ hℓ).lattice := by
  apply notMem_rect_of_re hℓ (k := -1)
  · simp [shiftC]; linarith
  · simp [shiftC]; linarith

theorem hasDerivAt_Fmap {u : ℂ} (hu : u - shiftC ℓ ∉ (rectPair ℓ hℓ).lattice) :
    HasDerivAt (Fmap hℓ)
      ((kap hℓ : ℂ) * (rectPair ℓ hℓ).derivWeierstrassP (u - shiftC ℓ)) u := by
  have h := (hasDerivAt_weierstrassP (rectPair ℓ hℓ) hu).comp u ((hasDerivAt_id u).sub_const (shiftC ℓ))
  have := (h.sub_const (e₁ (rectPair ℓ hℓ))).const_mul (kap hℓ : ℂ)
  have key : Fmap hℓ = fun y => (kap hℓ : ℂ) *
      (((rectPair ℓ hℓ).weierstrassP ∘ fun x => id x - shiftC ℓ) y - e₁ (rectPair ℓ hℓ)) := rfl
  rw [key]
  convert this using 1
  simp

/-- `Ψ` has derivative `F'(u)/ζ` at `ζ = e^u` (for any choice of `u`). -/
theorem hasDerivAt_Psi {u : ℂ} (hu : u - shiftC ℓ ∉ (rectPair ℓ hℓ).lattice) :
    HasDerivAt (Psi hℓ)
      ((kap hℓ : ℂ) * (rectPair ℓ hℓ).derivWeierstrassP (u - shiftC ℓ) / Complex.exp u)
      (Complex.exp u) := by
  set ζ := Complex.exp u with hζ
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero u
  -- a local logarithm `λ` with `exp (λ w) = w` near `ζ` and `λ ζ = u + 2πin`
  by_cases hs : ζ ∈ slitPlane
  · obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log hζ0)
    have hlog : HasDerivAt Complex.log ζ⁻¹ ζ := hasDerivAt_log hs
    have hu' : Complex.log ζ - shiftC ℓ ∉ (rectPair ℓ hℓ).lattice := by
      rw [hn]
      intro hm; apply hu
      have hmem : ((n : ℂ) * (2 * Real.pi * I)) ∈ (rectPair ℓ hℓ).lattice := by
        have : ((n : ℂ) * (2 * Real.pi * I)) = (n : ℤ) • (rectPair ℓ hℓ).ω₂ := by
          rw [rectPair_ω₂]; push_cast; ring
        rw [this]; exact Submodule.smul_mem _ _ (rectPair ℓ hℓ).ω₂_mem_lattice
      have := sub_mem hm hmem
      convert this using 1; ring
    have hF := (hasDerivAt_Fmap hℓ hu').comp ζ hlog
    have hderiv : (rectPair ℓ hℓ).derivWeierstrassP (Complex.log ζ - shiftC ℓ) =
        (rectPair ℓ hℓ).derivWeierstrassP (u - shiftC ℓ) := by
      rw [hn]
      have hmem : ((n : ℂ) * (2 * Real.pi * I)) ∈ (rectPair ℓ hℓ).lattice := by
        have : ((n : ℂ) * (2 * Real.pi * I)) = (n : ℤ) • (rectPair ℓ hℓ).ω₂ := by
          rw [rectPair_ω₂]; push_cast; ring
        rw [this]; exact Submodule.smul_mem _ _ (rectPair ℓ hℓ).ω₂_mem_lattice
      have := (rectPair ℓ hℓ).derivWeierstrassP_add_coe (u - shiftC ℓ) ⟨_, hmem⟩
      simp only at this
      rw [← this]; congr 1; ring
    have : (Psi hℓ) = fun w => Fmap hℓ (Complex.log w) := rfl
    rw [this]
    convert hF using 1
    all_goals first | rfl | rw [hderiv, div_eq_mul_inv]
  · -- on the negative real axis use `log(-w) + πi`
    have hs' : -ζ ∈ slitPlane := by
      rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hζ0 with h | h
      · exact absurd h hs
      · exact h
    set lf : ℂ → ℂ := fun w => Complex.log (-w) + (Real.pi : ℂ) * I with hlf
    have hexp : ∀ w : ℂ, w ≠ 0 → Complex.exp (lf w) = w := by
      intro w hw
      simp only [hlf, Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hw)]
      rw [show (Real.pi : ℂ) * I = (Real.pi * I : ℂ) by rfl, Complex.exp_pi_mul_I]
      ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hexp ζ hζ0)
    have hmem : ((n : ℂ) * (2 * Real.pi * I)) ∈ (rectPair ℓ hℓ).lattice := by
      have : ((n : ℂ) * (2 * Real.pi * I)) = (n : ℤ) • (rectPair ℓ hℓ).ω₂ := by
        rw [rectPair_ω₂]; push_cast; ring
      rw [this]; exact Submodule.smul_mem _ _ (rectPair ℓ hℓ).ω₂_mem_lattice
    have hu' : lf ζ - shiftC ℓ ∉ (rectPair ℓ hℓ).lattice := by
      rw [hn]
      intro hm; apply hu
      have := sub_mem hm hmem
      convert this using 1; ring
    have hld : HasDerivAt lf ζ⁻¹ ζ := by
      have h1 : HasDerivAt (fun w : ℂ => -w) (-1) ζ := hasDerivAt_neg ζ
      have h2 := h1.clog hs'
      have := h2.add_const ((Real.pi : ℂ) * I)
      convert this using 1
      field_simp
    have hF := (hasDerivAt_Fmap hℓ hu').comp ζ hld
    have heq : (Psi hℓ) =ᶠ[𝓝 ζ] fun w => Fmap hℓ (lf w) := by
      filter_upwards [isOpen_ne.mem_nhds hζ0] with w hw
      exact Psi_eq_of_exp hℓ (hexp w hw)
    have hderiv : (rectPair ℓ hℓ).derivWeierstrassP (lf ζ - shiftC ℓ) =
        (rectPair ℓ hℓ).derivWeierstrassP (u - shiftC ℓ) := by
      rw [hn]
      have := (rectPair ℓ hℓ).derivWeierstrassP_add_coe (u - shiftC ℓ) ⟨_, hmem⟩
      simp only at this
      rw [← this]; congr 1; ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    convert hF using 1
    all_goals first | rfl | rw [hderiv, div_eq_mul_inv]

end map

section edges

variable {ℓ : ℝ} (hℓ : 0 < ℓ)

theorem Rad_pos : 0 < Rad ℓ := Real.exp_pos _
theorem Rad_lt_one (hℓ : 0 < ℓ) : Rad ℓ < 1 := by
  unfold Rad; exact (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))
theorem log_Rad : Real.log (Rad ℓ) = -ℓ := by unfold Rad; exact Real.log_exp _

/-- `Ψ` is holomorphic on `e^{-2ℓ} < |ζ| < e^{ℓ}`. -/
theorem Psi_differentiableOn :
    DifferentiableOn ℂ (Psi hℓ) {ζ : ℂ | Real.exp (-2 * ℓ) < ‖ζ‖ ∧ ‖ζ‖ < Real.exp ℓ} := by
  intro ζ hζ
  have hζ0 : ζ ≠ 0 := by
    intro h; have := hζ.1; rw [h, norm_zero] at this; linarith [Real.exp_pos (-2 * ℓ)]
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  set u := Complex.log ζ
  have hre : u.re = Real.log ‖ζ‖ := Complex.log_re ζ
  have h1 : -2 * ℓ < u.re := by
    rw [hre]; exact (Real.lt_log_iff_exp_lt hn).2 hζ.1
  have h2 : u.re < ℓ := by
    rw [hre]; exact (Real.log_lt_iff_lt_exp hn).2 hζ.2
  have hu := shift_notMem hℓ (u := u) (by linarith) h2
  have := hasDerivAt_Psi hℓ hu
  rw [Complex.exp_log hζ0] at this
  exact this.differentiableAt.differentiableWithinAt

/-- The point `u - (ℓ + πi)` written in coordinates. -/
theorem sub_shiftC (u : ℂ) :
    u - shiftC ℓ = ((u.re - ℓ : ℝ) : ℂ) + ((u.im - Real.pi : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [shiftC]

/-- **Outer circle:** `|F(u)| = 1` when `Re u = 0`. -/
theorem norm_Fmap_of_re_zero {u : ℂ} (hu : u.re = 0) : ‖Fmap hℓ u‖ = 1 := by
  set L := rectPair ℓ hℓ
  set v := u - shiftC ℓ with hv
  have hvre : v.re = -ℓ := by rw [hv, sub_shiftC]; simp [hu]
  have hvL : v ∉ L.lattice := notMem_rect_of_re hℓ (k := -1) (by rw [hvre]; push_cast; linarith)
    (by rw [hvre]; push_cast; linarith)
  have hw : v + hp₁ L = -(starRingEnd ℂ) v := by
    rw [hp₁_rect hℓ]; apply Complex.ext <;> (simp [hvre]; try ring)
  have hwL : v + hp₁ L ∉ L.lattice := notMem_rect_of_re hℓ (k := 0)
    (by rw [hw]; simp [hvre]; linarith) (by rw [hw]; simp [hvre]; linarith)
  have hprod := hpi_product L hvL hwL
  rw [hw, L.weierstrassP_neg, weierstrassP_conj hℓ] at hprod
  rw [e₁_eq hℓ, e₂_eq hℓ, e₃_eq hℓ] at hprod
  have hconj : (starRingEnd ℂ) (L.weierstrassP v) - (E₁ hℓ : ℂ) =
      (starRingEnd ℂ) (L.weierstrassP v - (E₁ hℓ : ℂ)) := by
    rw [map_sub, Complex.conj_ofReal]
  rw [hconj, mul_comm, Complex.mul_conj] at hprod
  have hns : Complex.normSq (L.weierstrassP v - (E₁ hℓ : ℂ)) = C₁ hℓ := by
    have := congrArg Complex.re hprod
    simp only [Complex.ofReal_re] at this
    rw [this]; unfold C₁
    simp [Complex.mul_re]
  have hF : Fmap hℓ u = (kap hℓ : ℂ) * (L.weierstrassP v - (E₁ hℓ : ℂ)) := by
    unfold Fmap; rw [e₁_eq hℓ]
  rw [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsq : ‖L.weierstrassP v - (E₁ hℓ : ℂ)‖ ^ 2 = C₁ hℓ := by
    rw [← Complex.normSq_eq_norm_sq, hns]
  have hk := kap_sq_mul hℓ
  have h0 : 0 ≤ |kap hℓ| * ‖L.weierstrassP v - (E₁ hℓ : ℂ)‖ := by positivity
  have h1 : (|kap hℓ| * ‖L.weierstrassP v - (E₁ hℓ : ℂ)‖) ^ 2 = 1 := by
    rw [mul_pow, sq_abs, hsq, hk]
  nlinarith [h0, h1]

/-- An interval of a continuous function that avoids both endpoint values stays strictly between them. -/
theorem between_of_avoid {φ : ℝ → ℝ} (hφ : Continuous φ) {a b : ℝ} (hab : a ≤ b)
    (hlt : φ a < φ b) (hav : ∀ y ∈ Ioo a b, φ y ≠ φ a ∧ φ y ≠ φ b) :
    ∀ y ∈ Ioo a b, φ a < φ y ∧ φ y < φ b := by
  intro y hy
  have hc := hφ.continuousOn (s := Icc a y)
  have hc' := hφ.continuousOn (s := Icc y b)
  constructor
  · by_contra h
    rw [not_lt] at h
    rcases eq_or_lt_of_le h with h | h
    · exact (hav y hy).1 h
    · -- `φ y < φ a < φ b`: some point of `(y, b)` takes the value `φ a`
      obtain ⟨y', hy', hval⟩ := intermediate_value_Icc hy.2.le hc' ⟨h.le, hlt.le⟩
      have hy'1 : y' ≠ y := by rintro rfl; linarith
      have hy'2 : y' ≠ b := by rintro rfl; linarith
      exact (hav y' ⟨lt_of_lt_of_le hy.1 (lt_of_le_of_ne hy'.1 (Ne.symm hy'1)).le,
        lt_of_le_of_ne hy'.2 hy'2⟩).1 hval
  · by_contra h
    rw [not_lt] at h
    rcases eq_or_lt_of_le h with h | h
    · exact (hav y hy).2 h.symm
    · obtain ⟨y', hy', hval⟩ := intermediate_value_Icc hy.1.le hc ⟨hlt.le, h.le⟩
      have hy'1 : y' ≠ a := by rintro rfl; linarith
      have hy'2 : y' ≠ y := by rintro rfl; linarith
      exact (hav y' ⟨lt_of_le_of_ne hy'.1 (Ne.symm hy'1),
        lt_of_lt_of_le (lt_of_le_of_ne hy'.2 hy'2) hy.2.le⟩).2 hval

/-- The same with decreasing endpoint values. -/
theorem between_of_avoid' {φ : ℝ → ℝ} (hφ : Continuous φ) {a b : ℝ} (hab : a ≤ b)
    (hlt : φ b < φ a) (hav : ∀ y ∈ Ioo a b, φ y ≠ φ a ∧ φ y ≠ φ b) :
    ∀ y ∈ Ioo a b, φ b < φ y ∧ φ y < φ a := by
  intro y hy
  have := between_of_avoid (φ := fun y => -φ y) hφ.neg hab (by simpa using hlt)
    (fun y hy => ⟨fun h => (hav y hy).1 (by simpa using h), fun h => (hav y hy).2 (by simpa using h)⟩) y hy
  constructor <;> linarith [this.1, this.2]

/-- `℘` along the vertical line `Re = -2ℓ`. -/
noncomputable def phiV (y : ℝ) : ℝ :=
  ((rectPair ℓ hℓ).weierstrassP (((-2 * ℓ : ℝ) : ℂ) + (y : ℂ) * I)).re

theorem vline_notMem (y : ℝ) : (((-2 * ℓ : ℝ) : ℂ) + (y : ℂ) * I) ∉ (rectPair ℓ hℓ).lattice :=
  notMem_rect_of_re hℓ (k := -1) (by simp; linarith) (by simp; linarith)

theorem vline_real (y : ℝ) :
    (rectPair ℓ hℓ).weierstrassP (((-2 * ℓ : ℝ) : ℂ) + (y : ℂ) * I) = (phiV hℓ y : ℂ) := by
  apply Complex.ext; · simp [phiV]
  simp only [Complex.ofReal_im]
  apply im_weierstrassP_eq_zero hℓ; right
  have : (starRingEnd ℂ) (((-2 * ℓ : ℝ) : ℂ) + (y : ℂ) * I) + (((-2 * ℓ : ℝ) : ℂ) + (y : ℂ) * I) =
      (-1 : ℤ) • (rectPair ℓ hℓ).ω₁ := by
    rw [rectPair_ω₁]; apply Complex.ext <;> (simp; try ring)
  rw [this]; exact Submodule.smul_mem _ _ (rectPair ℓ hℓ).ω₁_mem_lattice

theorem continuous_phiV : Continuous (phiV hℓ) := by
  rw [continuous_iff_continuousAt]
  intro y
  have hc : ContinuousAt (fun y : ℝ => ((-2 * ℓ : ℝ) : ℂ) + (y : ℂ) * I) y := by fun_prop
  exact Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := (rectPair ℓ hℓ).weierstrassP)
    (analyticAt_weierstrassP _ (vline_notMem hℓ y)).continuousAt hc)

theorem phiV_neg (y : ℝ) : phiV hℓ (-y) = phiV hℓ y := by
  unfold phiV
  congr 1
  have hmem : ((rectPair ℓ hℓ).ω₁) ∈ (rectPair ℓ hℓ).lattice := (rectPair ℓ hℓ).ω₁_mem_lattice
  have h1 := (rectPair ℓ hℓ).weierstrassP_sub_coe
    (-(((-2 * ℓ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I)) ⟨_, hmem⟩
  simp only [(rectPair ℓ hℓ).weierstrassP_neg] at h1
  rw [← h1]; congr 1; rw [rectPair_ω₁]; push_cast; ring

theorem phiV_add_two_pi (y : ℝ) : phiV hℓ (y + 2 * Real.pi) = phiV hℓ y := by
  unfold phiV
  congr 1
  have hmem : ((rectPair ℓ hℓ).ω₂) ∈ (rectPair ℓ hℓ).lattice := (rectPair ℓ hℓ).ω₂_mem_lattice
  have h1 := (rectPair ℓ hℓ).weierstrassP_add_coe
    (((-2 * ℓ : ℝ) : ℂ) + (y : ℂ) * I) ⟨_, hmem⟩
  simp only at h1
  rw [← h1]; congr 1; rw [rectPair_ω₂]; push_cast; ring

theorem phiV_zero : phiV hℓ 0 = E₁ hℓ := by
  unfold phiV E₁ e₁
  congr 1
  rw [hp₁_rect hℓ, ← (rectPair ℓ hℓ).weierstrassP_neg]
  congr 1; push_cast; ring

theorem phiV_pi : phiV hℓ Real.pi = E₃ hℓ := by
  unfold phiV E₃ e₃
  congr 1
  have hmem : ((rectPair ℓ hℓ).ω₁) ∈ (rectPair ℓ hℓ).lattice := (rectPair ℓ hℓ).ω₁_mem_lattice
  have h1 := (rectPair ℓ hℓ).weierstrassP_sub_coe (((2 * ℓ : ℝ) : ℂ) + (Real.pi : ℂ) * I) ⟨_, hmem⟩
  simp only at h1
  rw [hp₃_rect hℓ, ← h1]
  congr 1; rw [rectPair_ω₁]; push_cast; ring

/-- On the inner line, `e₃ < ℘ < e₁` strictly inside `(0, π)`. -/
theorem phiV_mem_Ioo {y : ℝ} (hy : y ∈ Ioo 0 Real.pi) : E₃ hℓ < phiV hℓ y ∧ phiV hℓ y < E₁ hℓ := by
  have hp := Real.pi_pos
  have h := between_of_avoid' (continuous_phiV hℓ) hp.le
    (by rw [phiV_zero, phiV_pi]; exact E₃_lt_E₁ hℓ) ?_ y hy
  · rw [phiV_zero, phiV_pi] at h; exact h
  intro y hy
  rw [phiV_zero, phiV_pi]
  set L := rectPair ℓ hℓ
  have hv := vline_notMem hℓ y
  constructor
  · intro heq
    have h1 : L.weierstrassP (((-2 * ℓ : ℝ) : ℂ) + (y : ℂ) * I) = e₁ L := by
      rw [vline_real hℓ, heq, e₁_eq hℓ]
    have := add_hp₁_mem_of_eq_e₁ L hv h1
    rw [hp₁_rect hℓ] at this
    exact notMem_rect_of_im hℓ (k := 0) (by simp; linarith [hy.1]) (by simp; linarith [hy.2]) this
  · intro heq
    have h1 : L.weierstrassP (((-2 * ℓ : ℝ) : ℂ) + (y : ℂ) * I) = L.weierstrassP (hp₃ L) := by
      rw [vline_real hℓ, heq]; exact (e₃_eq hℓ).symm
    rcases eq_or_neg_of_weierstrassP_eq L hv (hp₃_notMem L) h1 with h2 | h2
    · rw [hp₃_rect hℓ] at h2
      exact notMem_rect_of_im hℓ (k := -1) (by simp; linarith [hy.1]) (by simp; linarith [hy.2]) h2
    · rw [hp₃_rect hℓ] at h2
      exact notMem_rect_of_im hℓ (k := 0) (by simp; linarith [hy.1]) (by simp; linarith [hy.2]) h2

theorem phiV_mem_Icc_of_mem (y : ℝ) (hy : y ∈ Icc 0 Real.pi) :
    E₃ hℓ ≤ phiV hℓ y ∧ phiV hℓ y ≤ E₁ hℓ := by
  rcases eq_or_lt_of_le hy.1 with h | h
  · rw [← h, phiV_zero]; exact ⟨(E₃_lt_E₁ hℓ).le, le_refl _⟩
  rcases eq_or_lt_of_le hy.2 with h' | h'
  · rw [h', phiV_pi]; exact ⟨le_refl _, (E₃_lt_E₁ hℓ).le⟩
  have := phiV_mem_Ioo hℓ ⟨h, h'⟩
  exact ⟨this.1.le, this.2.le⟩

/-- `e₃ ≤ ℘ ≤ e₁` on the whole line `Re = -2ℓ`. -/
theorem phiV_mem_Icc (y : ℝ) (hy : y ∈ Icc (-2 * Real.pi) 0) :
    E₃ hℓ ≤ phiV hℓ y ∧ phiV hℓ y ≤ E₁ hℓ := by
  have hp := Real.pi_pos
  rcases le_total (-Real.pi) y with h | h
  · rw [← phiV_neg]; exact phiV_mem_Icc_of_mem hℓ _ ⟨by linarith [hy.2], by linarith⟩
  · rw [← phiV_add_two_pi]; exact phiV_mem_Icc_of_mem hℓ _ ⟨by linarith [hy.1], by linarith⟩

/-- **Inner circle:** for `Re u = -ℓ` (and `|Im u| ≤ π`), `F(u)` is real and lies in `[0, b_ℓ]`. -/
theorem Fmap_inner {u : ℂ} (hu : u.re = -ℓ) (him : u.im ∈ Icc (-Real.pi) Real.pi) :
    Fmap hℓ u = ((kap hℓ * (phiV hℓ (u.im - Real.pi) - E₁ hℓ) : ℝ) : ℂ) ∧
      0 ≤ kap hℓ * (phiV hℓ (u.im - Real.pi) - E₁ hℓ) ∧
      kap hℓ * (phiV hℓ (u.im - Real.pi) - E₁ hℓ) ≤ bOf hℓ := by
  have hv : u - shiftC ℓ = ((-2 * ℓ : ℝ) : ℂ) + ((u.im - Real.pi : ℝ) : ℂ) * I := by
    rw [sub_shiftC, hu]; push_cast; ring
  have hbd := phiV_mem_Icc hℓ (u.im - Real.pi) ⟨by linarith [him.1], by linarith [him.2]⟩
  have hk := kap_neg hℓ
  refine ⟨?_, ?_, ?_⟩
  · unfold Fmap; rw [hv, vline_real hℓ, e₁_eq hℓ]; push_cast; ring
  · nlinarith [hbd.2]
  · unfold bOf; nlinarith [hbd.1]

end edges

end Paper1Revision36
