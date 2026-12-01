import Mathlib
import PublicationRevision36i

/-!
# Paper 1, Revision 36j: `slit_dist` for `Ψ_ℓ`

From the Joukowski coordinate `W` of Revision 36i (`4 F W = b (W + 1)²`, `|W| > 1` in the open annulus):

* `|W| = 1` on the inner line `Re u = -ℓ`;
* `|W|` is `2πi`-periodic, so it has a minimum `M > 1` on the outer line `Re u = 0`;
* Phragmén–Lindelöf on the strip: `|W(u)| ≥ exp(μ (Re u + ℓ))`, `μ = log M / ℓ`;
* `|F| + |F - b| = (b/2)(|W| + 1/|W|)`, hence for `w ∈ [0, b]`,
  `|Ψ(ζ) - w| ≥ (b μ² / 8) (|ζ| - R)²`.
-/

namespace Paper1Revision36

open Complex Set Filter Topology PeriodPair Paper1Revision35

section bound

variable {ℓ : ℝ} (hℓ : 0 < ℓ)

/-- **Slit-distance bound** for the explicit map. -/
theorem Psi_slit_dist : ∃ c : ℝ, 0 < c ∧ ∀ ζ : ℂ, Rad ℓ ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 →
    ∀ w ∈ slitSet (bOf hℓ), c * (‖ζ‖ - Rad ℓ) ^ 2 ≤ ‖Psi hℓ ζ - w‖ := by
  obtain ⟨W, hWd, hWrel, hWgt⟩ := exists_jouk hℓ
  have hb := bOf_pos hℓ
  have hb1 := bOf_lt_one hℓ
  have hbne := bOf_ne hℓ
  have hp := Real.pi_pos
  have hsub : ∀ u : ℂ, -ℓ ≤ u.re → u.re ≤ 0 → u ∈ bigStrip ℓ :=
    fun u h1 h2 => ⟨by linarith, by linarith⟩
  -- the inner line
  have hinner : ∀ u : ℂ, u.re = -ℓ → ‖W u‖ = 1 := by
    intro u hu
    obtain ⟨-, hrel⟩ := hWrel u (hsub u hu.ge (by linarith))
    have hslit : Fmap hℓ u ∈ slitSet (bOf hℓ) := by
      rw [← Psi_exp]; apply Psi_inner; rw [Complex.norm_exp, hu]; rfl
    obtain ⟨him, h0, hbb⟩ := hslit
    have hF : Fmap hℓ u = ((Fmap hℓ u).re : ℂ) := Complex.ext (by simp) (by simp [him])
    set c := (Fmap hℓ u).re with hc
    rw [hF] at hrel
    apply norm_eq_one_of_quad (c := (2 * c - bOf hℓ) / bOf hℓ)
    · constructor
      · rw [le_div_iff₀ hb]; linarith
      · rw [div_le_one hb]; linarith
    · push_cast
      field_simp
      linear_combination -hrel
  -- periodicity of `|W|`
  have hper : ∀ u : ℂ, -ℓ < u.re → u.re ≤ 0 → ∀ n : ℤ,
      ‖W (u + n * (2 * Real.pi * I))‖ = ‖W u‖ := by
    intro u h1 h2 n
    have hre : (u + n * (2 * Real.pi * I)).re = u.re := by simp
    have r1 := (hWrel u (hsub u h1.le h2)).2
    have r2 := (hWrel _ (hsub (u + n * (2 * Real.pi * I)) (by rw [hre]; exact h1.le)
      (by rw [hre]; exact h2))).2
    rw [Fmap_add_period] at r2
    rcases jouk_roots r1 r2 hbne with h | h
    · rw [h]
    · exfalso
      have g1 := hWgt u h1 h2
      have g2 := hWgt (u + n * (2 * Real.pi * I)) (by rw [hre]; exact h1) (by rw [hre]; exact h2)
      have := congrArg norm h
      rw [norm_mul, norm_one] at this
      nlinarith
  -- the minimum on the outer line
  have hmc : ContinuousOn (fun t : ℝ => ‖W ((t : ℂ) * I)‖) (Icc 0 (2 * Real.pi)) := by
    apply ContinuousOn.norm
    apply hWd.continuousOn.comp (by fun_prop)
    intro t _
    exact hsub _ (by simp; linarith) (by simp)
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by positivity)) hmc
  set M := ‖W ((t₀ : ℂ) * I)‖ with hMdef
  have hM : 1 < M := hWgt _ (by simp; linarith) (by simp)
  have hline : ∀ u : ℂ, u.re = 0 → M ≤ ‖W u‖ := by
    intro u hu
    set n : ℤ := ⌊u.im / (2 * Real.pi)⌋ with hn
    set t := u.im - n * (2 * Real.pi) with ht
    have h2p : 0 < 2 * Real.pi := by positivity
    have hfl := Int.floor_le (u.im / (2 * Real.pi))
    have hfl2 := Int.lt_floor_add_one (u.im / (2 * Real.pi))
    rw [le_div_iff₀ h2p] at hfl
    rw [div_lt_iff₀ h2p] at hfl2
    have htI : t ∈ Icc 0 (2 * Real.pi) := ⟨by rw [ht, hn]; linarith, by rw [ht, hn]; linarith⟩
    have hu' : u = (t : ℂ) * I + n * (2 * Real.pi * I) := by
      apply Complex.ext
      · simp [hu]
      · simp [ht]
    rw [hu', hper _ (by simp; linarith) (by simp) n]
    exact isMinOn_iff.1 hmin t htI
  -- Phragmén–Lindelöf
  set μ := Real.log M / ℓ with hμdef
  have hμ : 0 < μ := div_pos (Real.log_pos hM) hℓ
  have hμℓ : Real.exp (μ * ℓ) = M := by
    rw [hμdef, div_mul_cancel₀ _ hℓ.ne', Real.exp_log (by linarith)]
  set G : ℂ → ℂ := fun u => Complex.exp ((μ : ℂ) * (u + ℓ)) / W u with hG
  have hGnorm : ∀ u : ℂ, ‖G u‖ = Real.exp (μ * (u.re + ℓ)) / ‖W u‖ := by
    intro u
    simp only [hG, norm_div, Complex.norm_exp]
    congr 2
    simp
  have hWge : ∀ u : ℂ, -ℓ ≤ u.re → u.re ≤ 0 → 1 ≤ ‖W u‖ := by
    intro u h1 h2
    rcases eq_or_lt_of_le h1 with h | h
    · rw [hinner u h.symm]
    · exact (hWgt u h h2).le
  have hPL : ∀ u : ℂ, -ℓ ≤ u.re → u.re ≤ 0 → Real.exp (μ * (u.re + ℓ)) ≤ ‖W u‖ := by
    intro u hu1 hu2
    have hcl : closure (re ⁻¹' Ioo (-ℓ) 0) = re ⁻¹' Icc (-ℓ) 0 := by
      rw [closure_preimage_re, closure_Ioo (by linarith)]
    have hGd : DifferentiableOn ℂ G (re ⁻¹' Icc (-ℓ) 0) := by
      intro z hz
      have hzS := hsub z hz.1 hz.2
      have h1 : DifferentiableAt ℂ W z := hWd.differentiableAt (isOpen_bigStrip.mem_nhds hzS)
      have h2 : DifferentiableAt ℂ (fun u : ℂ => Complex.exp ((μ : ℂ) * (u + ℓ))) z := by fun_prop
      exact (h2.div h1 (hWrel z hzS).1).differentiableWithinAt
    have hle : ‖G u‖ ≤ 1 := by
      refine PhragmenLindelof.vertical_strip (C := 1) (a := -ℓ) (b := 0)
        (by rw [← hcl] at hGd; exact hGd.diffContOnCl) ?_ ?_ ?_ hu1 hu2
      · refine ⟨0, by
          have : 0 < Real.pi / (0 - -ℓ) := div_pos Real.pi_pos (by linarith)
          exact this, 0, ?_⟩
        refine Asymptotics.IsBigO.of_bound (Real.exp (μ * ℓ)) ?_
        rw [eventually_inf_principal]
        refine Eventually.of_forall fun z hz => ?_
        simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
        rw [hGnorm]
        have h1 := hWge z hz.1.le hz.2.le
        have h2 : Real.exp (μ * (z.re + ℓ)) ≤ Real.exp (μ * ℓ) :=
          Real.exp_le_exp.2 (by nlinarith [hz.2])
        calc Real.exp (μ * (z.re + ℓ)) / ‖W z‖ ≤ Real.exp (μ * (z.re + ℓ)) / 1 :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le one_pos h1
          _ ≤ Real.exp (μ * ℓ) := by rw [div_one]; exact h2
      · intro z hz
        rw [hGnorm, hz, hinner z hz]
        simp
      · intro z hz
        rw [hGnorm, hz, zero_add, hμℓ]
        exact (div_le_one (by linarith [hline z hz])).2 (hline z hz)
    rw [hGnorm] at hle
    have hpos : 0 < ‖W u‖ := lt_of_lt_of_le one_pos (hWge u hu1 hu2)
    exact (div_le_one hpos).1 hle
  -- the final estimate
  refine ⟨bOf hℓ * μ ^ 2 / 8, by positivity, ?_⟩
  intro ζ h1 h2 w hw
  have hR := Rad_pos (ℓ := ℓ)
  have hn : 0 < ‖ζ‖ := hR.trans_le h1
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 hn
  set u := Complex.log ζ with hu
  have hre : u.re = Real.log ‖ζ‖ := Complex.log_re ζ
  have hu1 : -ℓ ≤ u.re := by rw [hre, ← log_Rad (ℓ := ℓ)]; exact Real.log_le_log hR h1
  have hu2 : u.re ≤ 0 := by rw [hre]; exact Real.log_nonpos hn.le h2
  have hΨ : Psi hℓ ζ = Fmap hℓ u := rfl
  obtain ⟨hWne, hrel⟩ := hWrel u (hsub u hu1 hu2)
  set F := Fmap hℓ u with hFdef
  set t := ‖W u‖ with ht
  have ht0 : 0 < t := norm_pos_iff.2 hWne
  set x := μ * (u.re + ℓ) with hx
  have hx0 : 0 ≤ x := mul_nonneg hμ.le (by linarith)
  have hxt : Real.exp x ≤ t := hPL u hu1 hu2
  have hrel' : 4 * (F - (bOf hℓ : ℂ)) * W u = (bOf hℓ : ℂ) * (W u - 1) ^ 2 := by
    linear_combination hrel
  have n1 : 4 * ‖F‖ * t = bOf hℓ * ‖W u + 1‖ ^ 2 := by
    have := congrArg norm hrel
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hb, show ‖(4 : ℂ)‖ = 4 by simp] at this
    exact this
  have n2 : 4 * ‖F - (bOf hℓ : ℂ)‖ * t = bOf hℓ * ‖W u - 1‖ ^ 2 := by
    have := congrArg norm hrel'
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hb, show ‖(4 : ℂ)‖ = 4 by simp] at this
    exact this
  have par := parallelogram_law_with_norm ℂ (W u) 1
  rw [norm_one, ← ht] at par
  have hsum : ‖F‖ + ‖F - (bOf hℓ : ℂ)‖ = bOf hℓ / 2 * (t + 1 / t) := by
    have h4 : (‖F‖ + ‖F - (bOf hℓ : ℂ)‖) * (4 * t) = bOf hℓ * (2 * (t ^ 2 + 1 ^ 2)) := by
      calc (‖F‖ + ‖F - (bOf hℓ : ℂ)‖) * (4 * t)
          = 4 * ‖F‖ * t + 4 * ‖F - (bOf hℓ : ℂ)‖ * t := by ring
        _ = bOf hℓ * (‖W u + 1‖ ^ 2 + ‖W u - 1‖ ^ 2) := by rw [n1, n2]; ring
        _ = bOf hℓ * (2 * (t ^ 2 + 1 ^ 2)) := by rw [par]
    field_simp
    linarith
  have hd := slit_dist_of_sum (z := F) hw
  have hc := cosh_bound hx0 hxt
  -- `μ (r - R) ≤ x`
  have hlog : ‖ζ‖ - Rad ℓ ≤ u.re + ℓ := by
    have h := Real.log_le_sub_one_of_pos (div_pos hR hn)
    rw [Real.log_div hR.ne' hn.ne', log_Rad, ← hre] at h
    have h3 : (‖ζ‖ - Rad ℓ) * ‖ζ‖ ≤ ‖ζ‖ - Rad ℓ := by nlinarith
    have h4 : 1 - Rad ℓ / ‖ζ‖ = (‖ζ‖ - Rad ℓ) / ‖ζ‖ := by field_simp
    have h5 : ‖ζ‖ - Rad ℓ ≤ (‖ζ‖ - Rad ℓ) / ‖ζ‖ := by
      rw [le_div_iff₀ hn]; exact h3
    linarith
  have hxr : μ * (‖ζ‖ - Rad ℓ) ≤ x := mul_le_mul_of_nonneg_left hlog hμ.le
  have hxr2 : (μ * (‖ζ‖ - Rad ℓ)) ^ 2 ≤ x ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hμ.le (by linarith)) hxr 2
  rw [hΨ]
  calc bOf hℓ * μ ^ 2 / 8 * (‖ζ‖ - Rad ℓ) ^ 2
      = bOf hℓ / 8 * (μ * (‖ζ‖ - Rad ℓ)) ^ 2 := by ring
    _ ≤ bOf hℓ / 8 * x ^ 2 := mul_le_mul_of_nonneg_left hxr2 (by positivity)
    _ ≤ (‖F‖ + ‖F - (bOf hℓ : ℂ)‖ - bOf hℓ) / 2 := by rw [hsum]; nlinarith
    _ ≤ ‖F - w‖ := hd

end bound

end Paper1Revision36
