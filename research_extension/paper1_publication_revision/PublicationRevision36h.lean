import Mathlib
import PublicationRevision36g

/-!
# Paper 1, Revision 36h: matching the slit length (`b_ℓ` takes every value in `(0, 1)`)

Two complete elliptic integrals
  `N(b) = ∫₀^{π/2} (b² cos²φ + sin²φ)^{-1/2} dφ`,   `D(b) = ∫₀^{π/2} (1 - b² sin²φ)^{-1/2} dφ`
are computed along two edges of the period rectangle of `Ψ_ℓ` (the real segment `ζ ∈ [R, 1/R]` and the inner
circle), after the substitutions `F = b + (1/b - b) sin²θ` and `F = b sin²θ`. Both edges carry the same
constant `-1/(κ b)`, which gives the **modulus identity**

  `N(b_ℓ) / D(b_ℓ) = 2ℓ / π`.

`N` is strictly decreasing and `D` strictly increasing, so `N/D` is injective; hence for every `b ∈ (0, 1)`
the choice `ℓ = π N(b) / (2 D(b))` gives `b_ℓ = b`.
-/

namespace Paper1Revision36

open Complex Set Filter Topology PeriodPair Paper1Revision35 MeasureTheory

/-- **Substitution lemma.** If `z` runs from `p₀` to `p₁` on `[α, β]` and, with `q = (z - p₀)/(p₁ - p₀)` and
`θ = arcsin √q`, the derivative of `∫₀^θ g` has constant square `C`, then `(∫₀^{π/2} g)² = C (β - α)²`. -/
theorem theta_mvt {α β p₀ p₁ C : ℝ} {z z' g : ℝ → ℝ} (hαβ : α < β) (hp : p₀ < p₁)
    (hzc : ContinuousOn z (Icc α β)) (hz' : ∀ t ∈ Ioo α β, HasDerivAt z (z' t) t)
    (hzα : z α = p₀) (hzβ : z β = p₁) (hzI : ∀ t ∈ Ioo α β, p₀ < z t ∧ z t < p₁)
    (hg : Continuous g)
    (hC : ∀ t ∈ Ioo α β,
      (g (Real.arcsin (Real.sqrt ((z t - p₀) / (p₁ - p₀)))) *
        (1 / Real.sqrt (1 - Real.sqrt ((z t - p₀) / (p₁ - p₀)) ^ 2) *
          (1 / (2 * Real.sqrt ((z t - p₀) / (p₁ - p₀))) * (z' t / (p₁ - p₀))))) ^ 2 = C) :
    (∫ φ in (0 : ℝ)..Real.pi / 2, g φ) ^ 2 = C * (β - α) ^ 2 := by
  set q : ℝ → ℝ := fun t => (z t - p₀) / (p₁ - p₀) with hq
  set P : ℝ → ℝ := fun θ => ∫ φ in (0 : ℝ)..θ, g φ with hP
  set H : ℝ → ℝ := fun t => P (Real.arcsin (Real.sqrt (q t))) with hH
  have hd : 0 < p₁ - p₀ := by linarith
  have hPd : ∀ θ, HasDerivAt P (g θ) θ := fun θ => (hg.integral_hasStrictDerivAt 0 θ).hasDerivAt
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun θ => (hPd θ).continuousAt
  have hqI : ∀ t ∈ Ioo α β, 0 < q t ∧ q t < 1 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hzI t ht
    exact ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
  have hHc : ContinuousOn H (Icc α β) := by
    have hqc : ContinuousOn q (Icc α β) := (hzc.sub continuousOn_const).div_const _
    exact hPc.comp_continuousOn (Real.continuous_arcsin.comp_continuousOn
      (Real.continuous_sqrt.comp_continuousOn hqc))
  have hH' : ∀ t ∈ Ioo α β, HasDerivAt H
      (g (Real.arcsin (Real.sqrt (q t))) *
        (1 / Real.sqrt (1 - Real.sqrt (q t) ^ 2) * (1 / (2 * Real.sqrt (q t)) * (z' t / (p₁ - p₀))))) t := by
    intro t ht
    obtain ⟨hq0, hq1⟩ := hqI t ht
    have hs0 : 0 < Real.sqrt (q t) := Real.sqrt_pos.2 hq0
    have hs1 : Real.sqrt (q t) < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt hq0.le hq1
    have h1 : HasDerivAt q (z' t / (p₁ - p₀)) t := ((hz' t ht).sub_const p₀).div_const _
    have h2 := (Real.hasDerivAt_sqrt hq0.ne').comp t h1
    have h3 := (Real.hasDerivAt_arcsin (by linarith) hs1.ne).comp t h2
    exact (hPd _).comp t h3
  obtain ⟨ξ, hξ, hξv⟩ := exists_hasDerivAt_eq_slope H _ hαβ hHc hH'
  have hHα : H α = 0 := by
    simp only [hH, hq, hzα, sub_self, zero_div, Real.sqrt_zero, Real.arcsin_zero, hP,
      intervalIntegral.integral_same]
  have hHβ : H β = ∫ φ in (0 : ℝ)..Real.pi / 2, g φ := by
    simp only [hH, hq, hzβ, div_self hd.ne', Real.sqrt_one, Real.arcsin_one, hP]
  have hsq := hC ξ hξ
  rw [hξv, hHα, hHβ, sub_zero] at hsq
  have hβα : 0 < β - α := by linarith
  rw [div_pow] at hsq
  field_simp at hsq
  linarith

/-- The integrand of `N`. -/
noncomputable def gN (b φ : ℝ) : ℝ := 1 / Real.sqrt (b ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2)

/-- The integrand of `D`. -/
noncomputable def gD (b φ : ℝ) : ℝ := 1 / Real.sqrt (1 - b ^ 2 * Real.sin φ ^ 2)

noncomputable def Nint (b : ℝ) : ℝ := ∫ φ in (0 : ℝ)..Real.pi / 2, gN b φ
noncomputable def Dint (b : ℝ) : ℝ := ∫ φ in (0 : ℝ)..Real.pi / 2, gD b φ

theorem gN_arg_pos {b : ℝ} (hb : 0 < b) (φ : ℝ) : 0 < b ^ 2 * Real.cos φ ^ 2 + Real.sin φ ^ 2 := by
  rcases eq_or_ne (Real.cos φ) 0 with h | h
  · have := Real.sin_sq_add_cos_sq φ
    rw [h] at this ⊢; nlinarith
  · have : 0 < Real.cos φ ^ 2 := by positivity
    positivity

theorem gD_arg_pos {b : ℝ} (hb1 : b < 1) (hb : 0 < b) (φ : ℝ) : 0 < 1 - b ^ 2 * Real.sin φ ^ 2 := by
  have h1 := Real.sin_sq_le_one φ
  have h2 : b ^ 2 < 1 := by nlinarith
  nlinarith [sq_nonneg (Real.sin φ)]

theorem continuous_gN {b : ℝ} (hb : 0 < b) : Continuous (gN b) := by
  unfold gN
  exact continuous_const.div (by fun_prop) fun φ => (Real.sqrt_pos.2 (gN_arg_pos hb φ)).ne'

theorem continuous_gD {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : Continuous (gD b) := by
  unfold gD
  exact continuous_const.div (by fun_prop) fun φ => (Real.sqrt_pos.2 (gD_arg_pos hb1 hb φ)).ne'

theorem gN_mono {b₁ b₂ : ℝ} (h1 : 0 < b₁) (h12 : b₁ ≤ b₂) (φ : ℝ) : gN b₂ φ ≤ gN b₁ φ := by
  unfold gN
  apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (gN_arg_pos h1 φ))
  apply Real.sqrt_le_sqrt
  have : b₁ ^ 2 ≤ b₂ ^ 2 := pow_le_pow_left₀ h1.le h12 2
  nlinarith [sq_nonneg (Real.cos φ)]

theorem gD_mono {b₁ b₂ : ℝ} (h1 : 0 < b₁) (h12 : b₁ ≤ b₂) (h2 : b₂ < 1) (φ : ℝ) :
    gD b₁ φ ≤ gD b₂ φ := by
  unfold gD
  apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (gD_arg_pos h2 (h1.trans_le h12) φ))
  apply Real.sqrt_le_sqrt
  have : b₁ ^ 2 ≤ b₂ ^ 2 := pow_le_pow_left₀ h1.le h12 2
  nlinarith [sq_nonneg (Real.sin φ)]

theorem Nint_strictAnti {b₁ b₂ : ℝ} (h1 : 0 < b₁) (h12 : b₁ < b₂) : Nint b₂ < Nint b₁ := by
  have hp := Real.pi_pos
  unfold Nint
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
    (continuous_gN (h1.trans h12)).continuousOn (continuous_gN h1).continuousOn
    (fun φ _ => gN_mono h1 h12.le φ)
  refine ⟨0, ⟨le_refl _, by linarith⟩, ?_⟩
  unfold gN
  simp only [Real.cos_zero, Real.sin_zero, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero]
  apply one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (by positivity))
  apply Real.sqrt_lt_sqrt (by positivity)
  exact pow_lt_pow_left₀ h12 h1.le two_ne_zero

theorem Dint_strictMono {b₁ b₂ : ℝ} (h1 : 0 < b₁) (h12 : b₁ < b₂) (h2 : b₂ < 1) :
    Dint b₁ < Dint b₂ := by
  have hp := Real.pi_pos
  unfold Dint
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by linarith)
    (continuous_gD h1 (h12.trans h2)).continuousOn (continuous_gD (h1.trans h12) h2).continuousOn
    (fun φ _ => gD_mono h1 h12.le h2 φ)
  refine ⟨Real.pi / 2, ⟨by linarith, le_refl _⟩, ?_⟩
  unfold gD
  rw [Real.sin_pi_div_two, one_pow, mul_one, mul_one]
  have hb2 : b₂ ^ 2 < 1 := by nlinarith
  apply one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (by linarith))
  apply Real.sqrt_lt_sqrt (by linarith)
  have : b₁ ^ 2 < b₂ ^ 2 := pow_lt_pow_left₀ h12 h1.le two_ne_zero
  linarith

theorem Nint_pos {b : ℝ} (hb : 0 < b) : 0 < Nint b := by
  unfold Nint
  apply intervalIntegral.intervalIntegral_pos_of_pos_on ((continuous_gN hb).intervalIntegrable _ _)
    _ (by linarith [Real.pi_pos])
  intro φ _
  unfold gN; exact one_div_pos.2 (Real.sqrt_pos.2 (gN_arg_pos hb φ))

theorem Dint_pos {b : ℝ} (hb : 0 < b) (hb1 : b < 1) : 0 < Dint b := by
  unfold Dint
  apply intervalIntegral.intervalIntegral_pos_of_pos_on ((continuous_gD hb hb1).intervalIntegrable _ _)
    _ (by linarith [Real.pi_pos])
  intro φ _
  unfold gD; exact one_div_pos.2 (Real.sqrt_pos.2 (gD_arg_pos hb1 hb φ))

/-- The modulus function `b ↦ N(b)/D(b)` is injective on `(0, 1)`. -/
theorem ratio_injOn {b₁ b₂ : ℝ} (h1 : b₁ ∈ Ioo 0 1) (h2 : b₂ ∈ Ioo 0 1)
    (h : Nint b₁ / Dint b₁ = Nint b₂ / Dint b₂) : b₁ = b₂ := by
  by_contra hne
  have key : ∀ {c₁ c₂ : ℝ}, c₁ ∈ Ioo (0 : ℝ) 1 → c₂ ∈ Ioo (0 : ℝ) 1 → c₁ < c₂ →
      Nint c₂ / Dint c₂ < Nint c₁ / Dint c₁ := by
    intro c₁ c₂ hc₁ hc₂ hc
    have hN := Nint_strictAnti hc₁.1 hc
    have hD := Dint_strictMono hc₁.1 hc hc₂.2
    have hN2 := Nint_pos hc₂.1
    have hD1 := Dint_pos hc₁.1 hc₁.2
    rw [div_lt_div_iff₀ (Dint_pos hc₂.1 hc₂.2) hD1]
    nlinarith
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := key h1 h2 hlt; linarith
  · have := key h2 h1 hlt; linarith

/-- Pointwise algebra for the substitution `sin²θ = q`. -/
theorem sq_one_div_sqrt {X : ℝ} (hX : 0 < X) : (1 / Real.sqrt X) ^ 2 = 1 / X := by
  rw [div_pow, one_pow, Real.sq_sqrt hX.le]

theorem sin_sq_arcsin_sqrt {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.sin (Real.arcsin (Real.sqrt q)) ^ 2 = q := by
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg q]) (by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1), Real.sq_sqrt h0]

theorem cos_sq_arcsin_sqrt {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Real.cos (Real.arcsin (Real.sqrt q)) ^ 2 = 1 - q := by
  rw [Real.cos_arcsin, Real.sq_sqrt (by rw [Real.sq_sqrt h0]; linarith), Real.sq_sqrt h0]

theorem edge1_alg (b B' k z q D : ℝ) (hb : 0 < b) (hbB : b * B' = 1) (hk : k ≠ 0) (hq0 : 0 < q)
    (hq1 : q < 1) (hBb : 0 < B' - b) (hzq : z - b = q * (B' - b)) (hden : 0 < b ^ 2 * (1 - q) + q)
    (hD : D ^ 2 = 4 / k * z * (z - B') * (z - b)) :
    1 / (b ^ 2 * (1 - q) + q) * (1 / (1 - q) * ((1 / (2 * Real.sqrt q)) ^ 2 * (D / (B' - b)) ^ 2))
      = -1 / (k * b) := by
  have hz : z = b + q * (B' - b) := by linarith
  have hB : B' = 1 / b := by field_simp; linarith
  rw [div_pow D, hD, div_pow, one_pow, mul_pow, Real.sq_sqrt hq0.le]
  subst hz
  subst hB
  have h1q : 1 - q ≠ 0 := by linarith
  have hBb' : 1 / b - b ≠ 0 := hBb.ne'
  have hb2 : 1 - b ^ 2 ≠ 0 := by
    intro h; apply hBb'; field_simp; linarith
  have hb2' : (1 - b ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hb2
  have hb4 : 1 - b ^ 2 * 2 + b ^ 4 ≠ 0 := by
    intro h; apply hb2'; linear_combination h
  field_simp
  ring

theorem edge2_alg (b B' k G q D : ℝ) (hb : 0 < b) (hbB : b * B' = 1) (hk : k ≠ 0) (hq0 : 0 < q)
    (hq1 : q < 1) (hG : G = q * b) (hden : 0 < 1 - b ^ 2 * q)
    (hD : D ^ 2 = -(4 / k) * G * (G - B') * (G - b)) :
    1 / (1 - b ^ 2 * q) * (1 / (1 - Real.sqrt q ^ 2) * ((1 / (2 * Real.sqrt q)) ^ 2 * (D / (b - 0)) ^ 2))
      = -1 / (k * b) := by
  have hB : B' = 1 / b := by field_simp; linarith
  rw [div_pow D, hD, div_pow, one_pow, mul_pow, Real.sq_sqrt hq0.le, sub_zero]
  subst hG
  subst hB
  have h1q : 1 - q ≠ 0 := by linarith
  field_simp
  ring

section matching

variable {ℓ : ℝ} (hℓ : 0 < ℓ)

/-- The constant `-1/(κ b) > 0` shared by both edges. -/
theorem edge_const_pos : 0 < -1 / (kap hℓ * bOf hℓ) := by
  have := kap_neg hℓ; have := bOf_pos hℓ
  apply div_pos_of_neg_of_neg (by norm_num); nlinarith

/-- **Edge 1** (the real segment `[R, 1/R]`): `N(b)² = (-1/(κb)) (2ℓ)²`. -/
theorem Nint_sq : Nint (bOf hℓ) ^ 2 = -1 / (kap hℓ * bOf hℓ) * (ℓ - -ℓ) ^ 2 := by
  have hb := bOf_pos hℓ
  have hb1 := bOf_lt_one hℓ
  have hbB := bOf_mul hℓ
  have hk := kap_neg hℓ
  have hBb : bOf hℓ < kap hℓ * (E₂ hℓ - E₁ hℓ) := by
    have := (Fr_mem_Ioo hℓ (s := 0) ⟨by linarith, hℓ⟩); linarith [this.1, this.2]
  apply theta_mvt (by linarith) hBb (continuous_Fr hℓ).continuousOn (fun t _ => hasDerivAt_Fr' hℓ t)
    (Fr_neg_ell hℓ) (Fr_ell hℓ) (fun t ht => Fr_mem_Ioo hℓ ht) (continuous_gN hb)
  intro t ht
  obtain ⟨hz1, hz2⟩ := Fr_mem_Ioo hℓ ht
  set B' := kap hℓ * (E₂ hℓ - E₁ hℓ)
  set z := Fr hℓ t
  set q := (z - bOf hℓ) / (B' - bOf hℓ) with hqdef
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hBb0 : B' - bOf hℓ ≠ 0 := by linarith
  have hzq : z - bOf hℓ = q * (B' - bOf hℓ) := by rw [hqdef]; field_simp
  have hden : 0 < bOf hℓ ^ 2 * (1 - q) + q := by nlinarith
  have hden' : 0 < bOf hℓ ^ 2 * Real.cos (Real.arcsin (Real.sqrt q)) ^ 2 +
      Real.sin (Real.arcsin (Real.sqrt q)) ^ 2 := by
    rw [cos_sq_arcsin_sqrt hq0.le hq1.le, sin_sq_arcsin_sqrt hq0.le hq1.le]; exact hden
  have h1q : 0 < 1 - Real.sqrt q ^ 2 := by rw [Real.sq_sqrt hq0.le]; linarith
  rw [mul_pow, mul_pow, mul_pow]
  unfold gN
  rw [sq_one_div_sqrt hden', cos_sq_arcsin_sqrt hq0.le hq1.le, sin_sq_arcsin_sqrt hq0.le hq1.le,
    sq_one_div_sqrt h1q, Real.sq_sqrt hq0.le]
  exact edge1_alg (bOf hℓ) B' (kap hℓ) z q _ hb hbB hk.ne hq0 hq1 (by linarith) hzq hden (Frd_sq hℓ t)

/-- The derivative of `℘` along the inner vertical line. -/
noncomputable def phiVd (y : ℝ) : ℝ :=
  ((rectPair ℓ hℓ).derivWeierstrassP (((-2 * ℓ : ℝ) : ℂ) + (y : ℂ) * I) * I).re

theorem hasDerivAt_phiV (y : ℝ) : HasDerivAt (phiV hℓ) (phiVd hℓ y) y := by
  have h1 : HasDerivAt (fun w : ℂ => ((-2 * ℓ : ℝ) : ℂ) + w * I) I (y : ℂ) := by
    simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (((-2 * ℓ : ℝ) : ℂ))
  have h2 := (hasDerivAt_weierstrassP (rectPair ℓ hℓ) (vline_notMem hℓ y)).comp (y : ℂ) h1
  exact h2.real_of_complex

theorem phiVd_sq (y : ℝ) :
    phiVd hℓ y ^ 2 = -4 * (phiV hℓ y - E₁ hℓ) * (phiV hℓ y - E₂ hℓ) * (phiV hℓ y - E₃ hℓ) := by
  set L := rectPair ℓ hℓ
  set v : ℂ := ((-2 * ℓ : ℝ) : ℂ) + (y : ℂ) * I with hv
  have hre0 : (L.derivWeierstrassP v).re = 0 := by
    have h1 := derivWeierstrassP_conj hℓ v
    have h2 : (starRingEnd ℂ) v = -(v + L.ω₁) := by
      rw [hv, rectPair_ω₁]; apply Complex.ext <;> (simp; try ring)
    rw [h2, L.derivWeierstrassP_neg, L.derivWeierstrassP_add_coe v ⟨_, L.ω₁_mem_lattice⟩] at h1
    have := congrArg Complex.re h1
    simp at this
    linarith
  have hfac := derivWeierstrassP_sq_factor L (vline_notMem hℓ y)
  rw [vline_real hℓ, e₁_eq hℓ, e₂_eq hℓ, e₃_eq hℓ] at hfac
  have hre := congrArg Complex.re hfac
  have hlhs : (L.derivWeierstrassP v ^ 2).re = -(phiVd hℓ y) ^ 2 := by
    have hpd : phiVd hℓ y = (L.derivWeierstrassP v * I).re := rfl
    rw [hpd]
    simp [pow_two, Complex.mul_re, hre0]
  have hrhs : (4 * ((phiV hℓ y : ℂ) - (E₁ hℓ : ℂ)) * ((phiV hℓ y : ℂ) - (E₂ hℓ : ℂ)) *
      ((phiV hℓ y : ℂ) - (E₃ hℓ : ℂ))).re =
      4 * (phiV hℓ y - E₁ hℓ) * (phiV hℓ y - E₂ hℓ) * (phiV hℓ y - E₃ hℓ) := by
    rw [show (4 * ((phiV hℓ y : ℂ) - (E₁ hℓ : ℂ)) * ((phiV hℓ y : ℂ) - (E₂ hℓ : ℂ)) *
      ((phiV hℓ y : ℂ) - (E₃ hℓ : ℂ))) = ((4 * (phiV hℓ y - E₁ hℓ) * (phiV hℓ y - E₂ hℓ) *
        (phiV hℓ y - E₃ hℓ) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  linarith

/-- **Edge 2** (the inner circle): `D(b)² = (-1/(κb)) π²`. -/
theorem Dint_sq : Dint (bOf hℓ) ^ 2 = -1 / (kap hℓ * bOf hℓ) * (Real.pi - 0) ^ 2 := by
  have hb := bOf_pos hℓ
  have hb1 := bOf_lt_one hℓ
  have hbB := bOf_mul hℓ
  have hk := kap_neg hℓ
  have hp := Real.pi_pos
  set G : ℝ → ℝ := fun y => kap hℓ * (phiV hℓ y - E₁ hℓ) with hG
  have hGI : ∀ y ∈ Ioo 0 Real.pi, 0 < G y ∧ G y < bOf hℓ := by
    intro y hy
    obtain ⟨h1, h2⟩ := phiV_mem_Ioo hℓ hy
    simp only [hG]
    constructor
    · nlinarith
    · unfold bOf; nlinarith
  apply theta_mvt (z := G) (z' := fun y => kap hℓ * phiVd hℓ y) hp hb
    ((continuous_const.mul ((continuous_phiV hℓ).sub continuous_const)).continuousOn)
    (fun y _ => ((hasDerivAt_phiV hℓ y).sub_const (E₁ hℓ)).const_mul (kap hℓ))
    (by simp [hG, phiV_zero]) (by simp only [hG, phiV_pi]; rfl)
    (fun y hy => by simpa using hGI y hy) (continuous_gD hb hb1)
  intro y hy
  obtain ⟨hG1, hG2⟩ := hGI y hy
  set q := (G y - 0) / (bOf hℓ - 0) with hqdef
  have hq0 : 0 < q := div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hb0 : bOf hℓ - 0 ≠ 0 := by linarith
  have hGq : G y = q * bOf hℓ := by rw [hqdef, sub_zero, sub_zero]; field_simp
  have hden : 0 < 1 - bOf hℓ ^ 2 * q := by nlinarith
  have hden' : 0 < 1 - bOf hℓ ^ 2 * Real.sin (Real.arcsin (Real.sqrt q)) ^ 2 := by
    rw [sin_sq_arcsin_sqrt hq0.le hq1.le]; exact hden
  have h1q : 0 < 1 - Real.sqrt q ^ 2 := by rw [Real.sq_sqrt hq0.le]; linarith
  rw [mul_pow, mul_pow, mul_pow]
  unfold gD
  rw [sq_one_div_sqrt hden', sin_sq_arcsin_sqrt hq0.le hq1.le, sq_one_div_sqrt h1q]
  have hrel : kap hℓ ^ 2 * (-4 * (phiV hℓ y - E₁ hℓ) * (phiV hℓ y - E₂ hℓ) * (phiV hℓ y - E₃ hℓ)) =
      -(4 / kap hℓ) * G y * (G y - kap hℓ * (E₂ hℓ - E₁ hℓ)) * (G y - bOf hℓ) := by
    simp only [hG]; unfold bOf; field_simp; ring
  have hD : (kap hℓ * phiVd hℓ y) ^ 2 =
      -(4 / kap hℓ) * G y * (G y - kap hℓ * (E₂ hℓ - E₁ hℓ)) * (G y - bOf hℓ) := by
    rw [mul_pow, phiVd_sq hℓ y, hrel]
  exact edge2_alg (bOf hℓ) _ (kap hℓ) (G y) q _ hb hbB hk.ne hq0 hq1 hGq hden hD

/-- **Modulus identity** `N(b_ℓ)/D(b_ℓ) = 2ℓ/π`. -/
theorem ratio_eq : Nint (bOf hℓ) / Dint (bOf hℓ) = 2 * ℓ / Real.pi := by
  have hN := Nint_sq hℓ
  have hD := Dint_sq hℓ
  have hC := edge_const_pos hℓ
  have hb := bOf_pos hℓ
  have hb1 := bOf_lt_one hℓ
  have hNp := Nint_pos hb
  have hDp := Dint_pos hb hb1
  have hp := Real.pi_pos
  rw [div_eq_div_iff hDp.ne' hp.ne']
  have h1 : (Nint (bOf hℓ) * Real.pi) ^ 2 = (2 * ℓ * Dint (bOf hℓ)) ^ 2 := by
    rw [mul_pow, mul_pow, hN, mul_pow, hD]; ring
  have h2 : 0 ≤ Nint (bOf hℓ) * Real.pi := by positivity
  have h3 : 0 ≤ 2 * ℓ * Dint (bOf hℓ) := by positivity
  nlinarith [sq_nonneg (Nint (bOf hℓ) * Real.pi - 2 * ℓ * Dint (bOf hℓ)),
    sq_nonneg (Nint (bOf hℓ) * Real.pi + 2 * ℓ * Dint (bOf hℓ))]

end matching

/-- **Every slit length is attained:** for `0 < b < 1` there is `ℓ > 0` with `b_ℓ = b`. -/
theorem exists_ell (b : ℝ) (hb : 0 < b) (hb1 : b < 1) : ∃ (ℓ : ℝ) (hℓ : 0 < ℓ), bOf hℓ = b := by
  have hN := Nint_pos hb
  have hD := Dint_pos hb hb1
  have hp := Real.pi_pos
  set ℓ := Real.pi * Nint b / (2 * Dint b) with hℓdef
  have hℓ : 0 < ℓ := by positivity
  refine ⟨ℓ, hℓ, ?_⟩
  apply ratio_injOn ⟨bOf_pos hℓ, bOf_lt_one hℓ⟩ ⟨hb, hb1⟩
  rw [ratio_eq hℓ, hℓdef]
  field_simp

end Paper1Revision36
