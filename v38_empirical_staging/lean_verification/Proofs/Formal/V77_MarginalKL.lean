import Proofs.Formal.V77_Bridge

/-!
# V77: exact rate of the marginal KL divergence for one observation (Technical Appendix, `thm:marginal_kl_exact`)

One observation is `Y = κ S_θ(τ Z) + σ ε`, `Z, ε` independent standard normals, `S_θ` the soft threshold of `V77_Bridge`;
`priceLaw κ σ θ τ` is its law. Two laws are compared, `τ = σ₁` and `τ = σ₂ < σ₁`. Write `z = θ/σ₁`, `s = κσ₁/σ`,
`ω = √(1+s²)` (`om s`), `a = z √((ω+1)/(ω-1))` (`aa s z`), `q = ω/(ω-1)`, `c(s) = min {1, (ω+1)/(2(ω-1))}` (`cexp s`).
All divergences are Mathlib's `klDiv` of the actual laws; the limit is `θ → ∞` with `κ, σ, σ₁, σ₂` fixed.

* `om_le_three`, `cexp_low`, `cexp_high`, `cexp_eq_one_iff`, `cexp_antitone`, `cexp_strictAnti`, `cexp_tendsto`,
  `tail_dominates_iff`: the threshold `s ≤ 2√2`, the piecewise exponent and its monotonicity.
* `kl_upper`, `hsq_lower_core`, `hsq_lower_tail`, `hsq_le_kl`: finite bounds for the normalized laws.
* `marginal_kl_sharp` (`s < 2√2`): both KL divergences are `~ 4 s⁴ z⁻⁶ φ(z)²`.
* `marginal_kl_crit` (`s ≥ 2√2`): the forward KL is `~ 2(ω-1) ω^{-q} (π/sin(π/(ω-1))) φ(a)/a`.
* `sharp_std`, `crit_std`: the same for the reverse KL and the squared Hellinger distance of the normalized laws.
* `marginal_kl_exact`: the printed theorem.

Not covered: the one-sided map, and the closed form of the Hellinger constant for `s ≥ 2√2` (it is left as an integral).
The squared Hellinger distance is stated for the laws of `Y/σ` (it is scale invariant; that remark is not formalized).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set InformationTheory Asymptotics
open scoped NNReal ENNReal

namespace V77MargKL
open V77Bridge (S)
variable {s z : ℝ}

/-- The standard normal law. -/
noncomputable abbrev gam : Measure ℝ := gaussianReal 0 1

/-- Law of one price change `Y = κ S_θ(τ Z) + σ ε`, with `Z, ε` independent standard normals. -/
noncomputable def priceLaw (κ σ θ τ : ℝ) : Measure ℝ :=
  (gam.prod gam).map (fun p => κ * S θ (τ * p.1) + σ * p.2)

/-- The normalized law: `Y = s S_z(Z) + ε`. -/
noncomputable def stdLaw (s z : ℝ) : Measure ℝ :=
  (gam.prod gam).map (fun p => s * S z p.1 + p.2)

/-- Density of `stdLaw s z` with respect to the standard normal law. -/
noncomputable def lik (s z y : ℝ) : ℝ :=
  ∫ u, Real.exp (s * S z u * y - (s * S z u) ^ 2 / 2) ∂gam

lemma S_scale {τ : ℝ} (hτ : 0 < τ) (θ u : ℝ) : S θ (τ * u) = τ * S (θ / τ) u := by
  unfold V77Bridge.S
  have h1 : Real.sign (τ * u) = Real.sign u := by
    rcases lt_trichotomy u 0 with h | h | h
    · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hτ h)]
    · simp [h]
    · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hτ h)]
  rw [h1, abs_mul, abs_of_pos hτ]
  have h2 : max (τ * |u| - θ) 0 = τ * max (|u| - θ / τ) 0 := by
    rw [mul_max_of_nonneg _ _ hτ.le, mul_zero, mul_sub, mul_div_cancel₀ _ hτ.ne']
  rw [h2]; ring

lemma S_meas {z : ℝ} (hz : 0 ≤ z) : Measurable (S z) := (V77Bridge.S_continuous hz).measurable

lemma abs_S (z u : ℝ) (hz : 0 ≤ z) : |S z u| = max (|u| - z) 0 := by
  unfold V77Bridge.S
  rcases lt_trichotomy u 0 with h | h | h
  · rw [Real.sign_of_neg h]; simp [abs_of_nonneg]
  · subst h; simp [hz]
  · rw [Real.sign_of_pos h]; simp [abs_of_nonneg]

theorem priceLaw_eq {κ σ θ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hθ : 0 ≤ θ) :
    priceLaw κ σ θ τ = (stdLaw (κ * τ / σ) (θ / τ)).map (fun x => σ * x) := by
  have hm := S_meas (div_nonneg hθ hτ.le)
  unfold priceLaw stdLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp only [Function.comp, S_scale hτ]
  field_simp

lemma lik_integrand_meas {s z : ℝ} (hz : 0 ≤ z) :
    Measurable (fun p : ℝ × ℝ => Real.exp (s * S z p.1 * p.2 - (s * S z p.1) ^ 2 / 2)) := by
  have hm := S_meas hz
  fun_prop

/-- pointwise bound that makes everything integrable -/
lemma lik_integrand_le (a y : ℝ) : Real.exp (a * y - a ^ 2 / 2) ≤ Real.exp (y ^ 2 / 2) := by
  apply Real.exp_le_exp.2; nlinarith [sq_nonneg (a - y)]

lemma lik_integrable {s z : ℝ} (hz : 0 ≤ z) (y : ℝ) :
    Integrable (fun u => Real.exp (s * S z u * y - (s * S z u) ^ 2 / 2)) gam := by
  have hm := S_meas hz
  refine Integrable.of_bound (C := Real.exp (y ^ 2 / 2)) (by fun_prop) (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact lik_integrand_le _ _

lemma lik_nonneg (s z y : ℝ) : 0 ≤ lik s z y := integral_nonneg fun _ => (Real.exp_pos _).le

lemma lik_meas {s z : ℝ} (hz : 0 ≤ z) : Measurable (lik s z) := by
  have h := (lik_integrand_meas (s := s) hz).comp measurable_swap
  exact (h.stronglyMeasurable.integral_prod_right' (ν := gam)).measurable

/-- Shifting a standard normal law by `a` multiplies it by `exp (a y - a²/2)`. -/
lemma shift_law (a : ℝ) :
    gam.map (fun x => a + x) = gam.withDensity (fun y => ENNReal.ofReal (Real.exp (a * y - a ^ 2 / 2))) := by
  have h0 : gam = volume.withDensity (gaussianPDF 0 1) := gaussianReal_of_var_ne_zero _ one_ne_zero
  rw [gaussianReal_map_const_add, gaussianReal_of_var_ne_zero _ one_ne_zero, h0, ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext y
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [mul_assoc, mul_assoc, ← Real.exp_add]
  congr 3
  simp; ring

theorem stdLaw_eq {s z : ℝ} (hz : 0 ≤ z) :
    stdLaw s z = gam.withDensity (fun y => ENNReal.ofReal (lik s z y)) := by
  have hm := S_meas hz
  ext A hA
  unfold stdLaw
  rw [Measure.map_apply (by fun_prop) hA, Measure.prod_apply (hA.preimage (by fun_prop)),
    withDensity_apply _ hA]
  have h1 : ∀ u, gam (Prod.mk u ⁻¹' ((fun p : ℝ × ℝ => s * S z p.1 + p.2) ⁻¹' A))
      = ∫⁻ y in A, ENNReal.ofReal (Real.exp (s * S z u * y - (s * S z u) ^ 2 / 2)) ∂gam := by
    intro u
    rw [← withDensity_apply _ hA, ← shift_law, Measure.map_apply (by fun_prop) hA]
    rfl
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun y => ?_
    unfold lik
    rw [ofReal_integral_eq_lintegral_ofReal (lik_integrable hz y) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  · exact (lik_integrand_meas hz).ennreal_ofReal.aemeasurable

instance (s z : ℝ) : IsFiniteMeasure (stdLaw s z) := by unfold stdLaw; infer_instance

lemma lik_pos {s z : ℝ} (hz : 0 ≤ z) (y : ℝ) : 0 < lik s z y :=
  integral_exp_pos (lik_integrable hz y)

/-- **KL divergence between two normalized price laws as an integral of densities.** -/
theorem kl_std {s z s' z' : ℝ} (hz : 0 ≤ z) (hz' : 0 ≤ z') :
    klDiv (stdLaw s z) (stdLaw s' z')
      = ∫⁻ y, ENNReal.ofReal (lik s' z' y * klFun (lik s z y / lik s' z' y)) ∂gam := by
  have m1 := lik_meas (s := s) hz
  have m2 := lik_meas (s := s') hz'
  have m3 : Measurable (fun y => ENNReal.ofReal (lik s z y / lik s' z' y)) :=
    (m1.div m2).ennreal_ofReal
  have m4 : Measurable (fun y => ENNReal.ofReal (klFun (lik s z y / lik s' z' y))) :=
    (measurable_klFun.comp (m1.div m2)).ennreal_ofReal
  have e : stdLaw s z
      = (stdLaw s' z').withDensity (fun y => ENNReal.ofReal (lik s z y / lik s' z' y)) := by
    rw [stdLaw_eq hz, stdLaw_eq hz', ← withDensity_mul _ m2.ennreal_ofReal m3]
    congr 1
    funext y
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (lik_nonneg _ _ _), mul_div_cancel₀ _ (lik_pos hz' y).ne']
  have hac : stdLaw s z ≪ stdLaw s' z' := by rw [e]; exact withDensity_absolutelyContinuous _ _
  have hrn : (stdLaw s z).rnDeriv (stdLaw s' z') =ᵐ[stdLaw s' z']
      fun y => ENNReal.ofReal (lik s z y / lik s' z' y) := by
    conv_lhs => rw [e]
    exact Measure.rnDeriv_withDensity _ m3
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have h2 : ∫⁻ x, ENNReal.ofReal (klFun ((stdLaw s z).rnDeriv (stdLaw s' z') x).toReal) ∂(stdLaw s' z')
      = ∫⁻ x, ENNReal.ofReal (klFun (lik s z x / lik s' z' x)) ∂(stdLaw s' z') := by
    refine lintegral_congr_ae (hrn.mono fun y hy => ?_)
    simp only [hy, ENNReal.toReal_ofReal (div_nonneg (lik_nonneg s z y) (lik_nonneg s' z' y))]
  rw [h2, stdLaw_eq hz', lintegral_withDensity_eq_lintegral_mul _ m2.ennreal_ofReal m4]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (lik_nonneg _ _ _)]

theorem kl_price {κ σ θ τ τ' : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (hτ' : 0 < τ') (hθ : 0 ≤ θ) :
    klDiv (priceLaw κ σ θ τ) (priceLaw κ σ θ τ')
      = klDiv (stdLaw (κ * τ / σ) (θ / τ)) (stdLaw (κ * τ' / σ) (θ / τ')) := by
  rw [priceLaw_eq hσ hτ hθ, priceLaw_eq hσ hτ' hθ]
  exact V77Bridge.klDiv_map_equiv (MeasurableEquiv.mulLeft₀ σ hσ.ne') _ _

/-- `ω = √(1+s²)`. -/
noncomputable def om (s : ℝ) : ℝ := √(1 + s ^ 2)
/-- `a = z √((ω+1)/(ω-1))`. -/
noncomputable def aa (s z : ℝ) : ℝ := z * √((om s + 1) / (om s - 1))
/-- The exponent `c(s) = min {1, (ω+1)/(2(ω-1))}`. -/
noncomputable def cexp (s : ℝ) : ℝ := min 1 ((om s + 1) / (2 * (om s - 1)))

lemma om_sq (s : ℝ) : om s ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
lemma om_pos (s : ℝ) : 0 < om s := Real.sqrt_pos.2 (by positivity)
lemma one_lt_om {s : ℝ} (hs : 0 < s) : 1 < om s := by
  have := om_sq s; have := om_pos s; nlinarith [sq_pos_of_pos hs]

/-- **Threshold.** `ω ≤ 3` iff `s ≤ 2√2`. -/
theorem om_le_three {s : ℝ} (hs : 0 < s) : om s ≤ 3 ↔ s ≤ 2 * √2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have h1 := om_sq s
  have h4 := om_pos s
  constructor
  · intro h; refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_; nlinarith
  · intro h
    have : s ^ 2 ≤ (2 * √2) ^ 2 := by gcongr
    refine (pow_le_pow_iff_left₀ h4.le (by norm_num) two_ne_zero).1 ?_; nlinarith

lemma ratio_eq {s : ℝ} (hs : 0 < s) :
    (om s + 1) / (2 * (om s - 1)) = 1 / 2 + 1 / (om s - 1) := by
  have := one_lt_om hs
  have h : om s - 1 ≠ 0 := by linarith
  field_simp; ring

/-- Piecewise form of the exponent. -/
theorem cexp_low {s : ℝ} (hs : 0 < s) (h : s ≤ 2 * √2) : cexp s = 1 := by
  have h1 := one_lt_om hs
  have h3 := (om_le_three hs).2 h
  refine min_eq_left ?_
  rw [le_div_iff₀ (by linarith)]; linarith

theorem cexp_high {s : ℝ} (hs : 0 < s) (h : 2 * √2 ≤ s) :
    cexp s = (om s + 1) / (2 * (om s - 1)) := by
  have h1 := one_lt_om hs
  have h3 : 3 ≤ om s := by
    by_contra hc; push Not at hc
    have := (om_le_three hs).1 hc.le
    have he : s = 2 * √2 := le_antisymm this h
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h4 := om_sq s
    have h5 := om_pos s
    have h6 : s ^ 2 = 8 := by rw [he, mul_pow, h2]; norm_num
    nlinarith
  refine min_eq_right ?_
  rw [div_le_iff₀ (by linarith)]; linarith

/-- `c(s) = 1` (twice the conditional exponent `1/2`) iff `s ≤ 2√2`. -/
theorem cexp_eq_one_iff {s : ℝ} (hs : 0 < s) : cexp s = 1 ↔ s ≤ 2 * √2 := by
  refine ⟨fun h => ?_, cexp_low hs⟩
  have h1 := one_lt_om hs
  rw [← om_le_three hs]
  have h2 : 1 ≤ (om s + 1) / (2 * (om s - 1)) := h.symm.le.trans (min_le_right _ _)
  rw [le_div_iff₀ (by linarith)] at h2; linarith

/-- The marginal exponent always exceeds `1/2`. -/
theorem half_lt_cexp {s : ℝ} (hs : 0 < s) : 1 / 2 < cexp s := by
  have h1 := one_lt_om hs
  refine lt_min (by norm_num) ?_
  rw [ratio_eq hs]
  have : 0 < 1 / (om s - 1) := by apply one_div_pos.2; linarith
  linarith

theorem cexp_antitone : AntitoneOn cexp (Ioi 0) := by
  intro s hs t ht hst
  have h1 := one_lt_om hs
  have h2 : om s ≤ om t := Real.sqrt_le_sqrt (by have : 0 < s := hs; nlinarith)
  refine min_le_min le_rfl ?_
  rw [ratio_eq hs, ratio_eq ht]
  have := one_div_le_one_div_of_le (by linarith : 0 < om s - 1) (by linarith : om s - 1 ≤ om t - 1)
  linarith

theorem cexp_strictAnti : StrictAntiOn cexp (Ici (2 * √2)) := by
  have h0 : 0 < 2 * √2 := by positivity
  intro s hs t ht hst
  have hs0 : 0 < s := h0.trans_le hs
  have h1 := one_lt_om hs0
  have h2 : om s < om t := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  rw [cexp_high hs0 hs, cexp_high (hs0.trans hst) ht, ratio_eq hs0, ratio_eq (hs0.trans hst)]
  have := one_div_lt_one_div_of_lt (by linarith : 0 < om s - 1) (by linarith : om s - 1 < om t - 1)
  linarith

theorem cexp_tendsto : Tendsto cexp atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto om atTop atTop := by
    refine tendsto_atTop_mono (fun s => ?_) tendsto_id
    exact Real.le_sqrt_of_sq_le (by simp)
  have h2 : Tendsto (fun s => 1 / 2 + 1 / (om s - 1)) atTop (𝓝 (1 / 2 + 0)) := by
    refine tendsto_const_nhds.add ?_
    simp only [one_div]
    exact (tendsto_atTop_add_const_right _ (-1) h1).inv_tendsto_atTop
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * √2), eventually_gt_atTop 0] with s hs hs0
  rw [cexp_high hs0 hs, ratio_eq hs0]

section

lemma aa_sq (hs : 0 < s) : aa s z ^ 2 / 2 = (om s + 1) / (2 * (om s - 1)) * z ^ 2 := by
  have h1 := one_lt_om hs
  unfold aa
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
  have : om s - 1 ≠ 0 := by linarith
  field_simp

/-- `a = (ω+1) z / s = sz/(ω-1)`. -/
lemma s_mul_aa (hs : 0 < s) : s * aa s z = (om s + 1) * z := by
  have h1 := one_lt_om hs
  have h2 : √((om s + 1) / (om s - 1)) = (om s + 1) / s := by
    rw [Real.sqrt_eq_iff_mul_self_eq (div_nonneg (by linarith) (by linarith)) (by positivity)]
    have h3 : om s - 1 ≠ 0 := by linarith
    have := om_sq s
    field_simp
    nlinarith
  unfold aa; rw [h2]; field_simp

lemma aa_nonneg (hz : 0 ≤ z) : 0 ≤ aa s z := mul_nonneg hz (Real.sqrt_nonneg _)

/-- The tail wins exactly when `s ≥ 2√2`: `a²/2 ≤ z² ↔ 2√2 ≤ s`. -/
theorem tail_dominates_iff (hs : 0 < s) (hz : 0 < z) : aa s z ^ 2 / 2 ≤ z ^ 2 ↔ 2 * √2 ≤ s := by
  have h1 := one_lt_om hs
  have hz2 : 0 < z ^ 2 := by positivity
  rw [aa_sq hs]
  constructor
  · intro h
    have h2 : (om s + 1) / (2 * (om s - 1)) ≤ 1 := by
      by_contra hc; push Not at hc; nlinarith
    rw [div_le_iff₀ (by linarith)] at h2
    by_contra hc; push Not at hc
    have h3 := (om_le_three hs).2 hc.le
    have h4 : om s = 3 := by linarith
    have h5 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have := om_sq s
    rw [h4] at this
    nlinarith [Real.sqrt_nonneg 2]
  · intro h
    have h2 : (om s + 1) / (2 * (om s - 1)) ≤ 1 := by
      rw [← cexp_high hs h]; exact min_le_left _ _
    nlinarith

lemma cexp_mul_le (hs : 0 < s) : cexp s * z ^ 2 ≤ aa s z ^ 2 / 2 := by
  rw [aa_sq hs]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg z)

/-- Exponent of the density perturbation. -/
noncomputable def Lam (s z y : ℝ) : ℝ :=
  -z ^ 2 / 2 + (max (s * |y| - z) 0) ^ 2 / (2 * (1 + s ^ 2))

lemma Lam_ge (s z y : ℝ) : -z ^ 2 / 2 ≤ Lam s z y := by
  unfold Lam
  have : 0 ≤ (max (s * |y| - z) 0) ^ 2 / (2 * (1 + s ^ 2)) := by positivity
  linarith

lemma integral_tilt (c : ℝ) : ∫ u, Real.exp (c * u - c ^ 2 / 2) ∂gam = 1 := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) c
  simp only [mgf, id] at h
  have : (fun u => Real.exp (c * u - c ^ 2 / 2))
      = fun u => Real.exp (c * u) * Real.exp (-(c ^ 2 / 2)) := by
    funext u; rw [← Real.exp_add]; ring_nf
  rw [this, integral_mul_const, h, ← Real.exp_add]; simp

lemma integrable_tilt (c : ℝ) : Integrable (fun u => Real.exp (c * u - c ^ 2 / 2)) gam := by
  have : (fun u => Real.exp (c * u - c ^ 2 / 2))
      = fun u => Real.exp (c * u) * Real.exp (-(c ^ 2 / 2)) := by
    funext u; rw [← Real.exp_add]; ring_nf
  rw [this]; exact (integrable_exp_mul_gaussianReal c).mul_const _

lemma exp_abs_le (c u : ℝ) (hc : 0 ≤ c) : Real.exp (c * |u| - c ^ 2 / 2)
    ≤ Real.exp (c * u - c ^ 2 / 2) + Real.exp ((-c) * u - (-c) ^ 2 / 2) := by
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-c) * u - (-c) ^ 2 / 2)]
  · rw [abs_of_nonpos h]
    have : c * -u - c ^ 2 / 2 = (-c) * u - (-c) ^ 2 / 2 := by ring
    rw [this]; linarith [Real.exp_pos (c * u - c ^ 2 / 2)]

/-- **Pointwise bound on the likelihood ratio against pure noise.** -/
theorem lik_le (hs : 0 ≤ s) (hz : 0 ≤ z) (y : ℝ) : lik s z y - 1 ≤ 2 * Real.exp (Lam s z y) := by
  set b := max (s * |y| - z) 0 with hb
  set c := z + b / (1 + s ^ 2) with hc'
  have hb0 : 0 ≤ b := le_max_right _ _
  have hc0 : 0 ≤ c := by positivity
  have hint := lik_integrable (s := s) hz y
  have key : ∀ u, Real.exp (s * S z u * y - (s * S z u) ^ 2 / 2) - 1
      ≤ Real.exp (Lam s z y) * (Real.exp (c * u - c ^ 2 / 2) + Real.exp ((-c) * u - (-c) ^ 2 / 2)) := by
    intro u
    rcases le_or_gt |u| z with hu | hu
    · rw [V77Bridge.S_inside hu]; simp; positivity
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_abs_le c u hc0) (Real.exp_pos _).le)
      rw [← Real.exp_add]
      have : Real.exp (s * S z u * y - (s * S z u) ^ 2 / 2)
          ≤ Real.exp (Lam s z y + (c * |u| - c ^ 2 / 2)) := by
        apply Real.exp_le_exp.2
        have hS : |S z u| = |u| - z := by rw [abs_S z u hz, max_eq_left (by linarith)]
        set t := |u| - z with ht
        have ht0 : 0 < t := by linarith
        have h1 : s * S z u * y ≤ s * t * |y| := by
          rw [← hS]; calc _ ≤ |s * S z u * y| := le_abs_self _
            _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hs]
        have h2 : (s * S z u) ^ 2 = s ^ 2 * t ^ 2 := by rw [mul_pow, ← sq_abs (S z u), hS]
        have h3 : s * |y| ≤ b + z := by have := le_max_left (s * |y| - z) 0; linarith
        have h4 : s * t * |y| ≤ t * (b + z) := by nlinarith
        have hu' : |u| = z + t := by linarith
        have hw : 0 < 1 + s ^ 2 := by positivity
        have hid : Lam s z y + (c * |u| - c ^ 2 / 2) - (t * (b + z) - s ^ 2 * t ^ 2 / 2)
            = s ^ 2 * (t - b / (1 + s ^ 2)) ^ 2 / 2 := by
          unfold Lam; rw [← hb, hu', hc']; field_simp; ring
        have : 0 ≤ s ^ 2 * (t - b / (1 + s ^ 2)) ^ 2 / 2 := by positivity
        rw [h2]; linarith
      linarith
  have h1 : lik s z y - 1 = ∫ u, (Real.exp (s * S z u * y - (s * S z u) ^ 2 / 2) - 1) ∂gam := by
    rw [integral_sub hint (integrable_const _)]; simp [lik]
  rw [h1]
  refine (integral_mono (hint.sub (integrable_const _))
    (((integrable_tilt c).add (integrable_tilt (-c))).const_mul _) key).trans ?_
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_tilt c) (integrable_tilt (-c)), integral_tilt, integral_tilt]
  linarith

theorem lik_ge (hz : 0 ≤ z) (y : ℝ) : 1 - 2 * Real.exp (-z ^ 2 / 2) ≤ lik s z y := by
  have hint := lik_integrable (s := s) hz y
  have key : ∀ u, 1 - Real.exp (-z ^ 2 / 2)
        * (Real.exp (z * u - z ^ 2 / 2) + Real.exp ((-z) * u - (-z) ^ 2 / 2))
      ≤ Real.exp (s * S z u * y - (s * S z u) ^ 2 / 2) := by
    intro u
    rcases le_or_gt |u| z with hu | hu
    · rw [V77Bridge.S_inside hu]; simp; positivity
    · have h1 := mul_le_mul_of_nonneg_left (exp_abs_le z u hz) (Real.exp_pos (-z ^ 2 / 2)).le
      rw [← Real.exp_add] at h1
      have h2 : 1 ≤ Real.exp (-z ^ 2 / 2 + (z * |u| - z ^ 2 / 2)) :=
        Real.one_le_exp (by nlinarith)
      linarith [Real.exp_pos (s * S z u * y - (s * S z u) ^ 2 / 2)]
  have hGi : Integrable (fun u => Real.exp (z * u - z ^ 2 / 2) + Real.exp ((-z) * u - (-z) ^ 2 / 2)) gam :=
    (integrable_tilt z).add (integrable_tilt (-z))
  have hG : ∫ u, (Real.exp (z * u - z ^ 2 / 2) + Real.exp ((-z) * u - (-z) ^ 2 / 2)) ∂gam = 2 := by
    rw [integral_add (integrable_tilt z) (integrable_tilt (-z)), integral_tilt, integral_tilt]; norm_num
  have h2 := integral_mono ((integrable_const (1 : ℝ)).sub
    (hGi.const_mul (Real.exp (-z ^ 2 / 2)))) hint key
  refine le_trans (le_of_eq ?_) h2
  rw [integral_sub' (integrable_const _) (hGi.const_mul _), integral_const_mul, hG]
  simp; ring
end

/-- `Λ` is monotone: the second hypothesis (`s₂ = r s`, `z₂ = z/r`) is dominated by the first. -/
lemma Lam_second_le (hs : 0 < s) (hz : 0 ≤ z) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (y : ℝ) :
    Lam (r * s) (z / r) y ≤ Lam s z y := by
  unfold Lam
  have hzr : z ≤ z / r := by rw [le_div_iff₀ hr]; nlinarith
  have h1 : -(z / r) ^ 2 / 2 ≤ -z ^ 2 / 2 := by nlinarith
  have h2 : max (r * s * |y| - z / r) 0 ≤ r * max (s * |y| - z) 0 := by
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero]
    refine max_le_max ?_ le_rfl
    nlinarith
  have h3 : (max (r * s * |y| - z / r) 0) ^ 2 ≤ r ^ 2 * (max (s * |y| - z) 0) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (le_max_right _ _) h2 2
  set B := (max (s * |y| - z) 0) ^ 2 with hB
  have hB0 : 0 ≤ B := sq_nonneg _
  have h4 : (max (r * s * |y| - z / r) 0) ^ 2 / (2 * (1 + (r * s) ^ 2)) ≤ B / (2 * (1 + s ^ 2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    calc _ ≤ r ^ 2 * B * (2 * (1 + s ^ 2)) := by gcongr
      _ ≤ B * (2 * (1 + (r * s) ^ 2)) := by nlinarith [mul_nonneg hB0 (sub_nonneg.2 hr2)]
  linarith

/-- In the core `|y| ≤ a` the squared perturbation, weighted by the normal density, has exponent at least `c(s)`. -/
lemma core_exponent (hs : 0 < s) (hz : 0 ≤ z) {y : ℝ} (hy : |y| ≤ aa s z) :
    2 * Lam s z y ≤ y ^ 2 / 2 - cexp s * z ^ 2 := by
  have hw := one_lt_om hs
  have hw2 := om_sq s
  have hsa := s_mul_aa (z := z) hs
  have hc1 : cexp s ≤ 1 := min_le_left _ _
  have hc2 := cexp_mul_le (z := z) hs
  unfold Lam
  rcases le_total (s * |y| - z) 0 with h | h
  · have h00 : (0 : ℝ) ^ 2 / (2 * (1 + s ^ 2)) = 0 := by simp
    rw [max_eq_right h, h00]; nlinarith [sq_nonneg y, mul_nonneg (sub_nonneg.2 hc1) (sq_nonneg z)]
  · rw [max_eq_left h]
    set b := (s * |y| - z) / om s with hb
    have hb0 : 0 ≤ b := div_nonneg h (by linarith)
    have hbz : b ≤ z := by
      rw [hb, div_le_iff₀ (by linarith)]
      have : s * |y| ≤ s * aa s z := mul_le_mul_of_nonneg_left hy hs.le
      linarith
    have hyb : s * |y| = om s * b + z := by rw [hb]; field_simp; ring
    have h1 : (s * |y| - z) ^ 2 / (2 * (1 + s ^ 2)) = b ^ 2 / 2 := by
      rw [hb, div_pow, hw2]; field_simp
    rw [h1]
    -- `y² s² = (ω b + z)² ≥ (ω+1)² b²`, `s² a² = (ω+1)² z²`
    have h2 : s ^ 2 * y ^ 2 = (om s * b + z) ^ 2 := by rw [← hyb, mul_pow, sq_abs]
    have h3 : s ^ 2 * aa s z ^ 2 = (om s + 1) ^ 2 * z ^ 2 := by rw [← mul_pow, hsa, mul_pow]
    have h4 : ((om s + 1) * b) ^ 2 ≤ (om s * b + z) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity); linarith
    rcases hz.eq_or_lt with h0 | hz0
    · have : b = 0 := by linarith
      rw [this, ← h0]; nlinarith [sq_nonneg y]
    · -- with `x = b/z`: `y²/2 ≥ x² a²/2 ≥ x² c z²`
      have h5 : b ^ 2 * aa s z ^ 2 ≤ z ^ 2 * y ^ 2 := by
        have hs2 : 0 < s ^ 2 := by positivity
        have : s ^ 2 * (b ^ 2 * aa s z ^ 2) ≤ s ^ 2 * (z ^ 2 * y ^ 2) := by
          calc _ = z ^ 2 * ((om s + 1) * b) ^ 2 := by linear_combination b ^ 2 * h3
            _ ≤ z ^ 2 * (om s * b + z) ^ 2 := by gcongr
            _ = _ := by rw [← h2]; ring
        exact le_of_mul_le_mul_left this hs2
      have h6 : cexp s * b ^ 2 ≤ y ^ 2 / 2 := by
        have hz2 : 0 < z ^ 2 := by positivity
        have : z ^ 2 * (cexp s * b ^ 2) ≤ z ^ 2 * (y ^ 2 / 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hc2 (sq_nonneg b)]
        exact le_of_mul_le_mul_left this hz2
      have h7 : b ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hb0 hbz 2
      nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 h7)]

/-- In the tail `|y| ≥ a`: `0 ≤ Λ`, `Λ ≤ y²/2`, and the weighted likelihood ratio is a normal density of variance `ω²`. -/
lemma tail_exponent (hs : 0 < s) (hz : 0 ≤ z) {y : ℝ} (hy : aa s z ≤ |y|) :
    0 ≤ Lam s z y ∧ Lam s z y ≤ y ^ 2 / 2 ∧
    Lam s z y ≤ -(aa s z) ^ 2 / 2 + (y ^ 2 / 2 - (|y| - aa s z) ^ 2 / (2 * (1 + s ^ 2))) := by
  have hw := one_lt_om hs
  have hw2 := om_sq s
  have hsa := s_mul_aa (z := z) hs
  have hsy : s * aa s z ≤ s * |y| := mul_le_mul_of_nonneg_left hy hs.le
  have h : z * om s ≤ s * |y| - z := by linarith
  have h0 : 0 ≤ s * |y| - z := le_trans (by positivity) h
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hid : Lam s z y = y ^ 2 / 2 - (|y| + s * z) ^ 2 / (2 * (1 + s ^ 2)) := by
    unfold Lam; rw [max_eq_left h0, ← sq_abs y]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold Lam; rw [max_eq_left h0]
    have : (z * om s) ^ 2 ≤ (s * |y| - z) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, hw2] at this
    have : z ^ 2 / 2 ≤ (s * |y| - z) ^ 2 / (2 * (1 + s ^ 2)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  · rw [hid]
    have : 0 ≤ (|y| + s * z) ^ 2 / (2 * (1 + s ^ 2)) := by positivity
    linarith
  · rw [hid]
    -- `a + s z = ω a`
    have ha0 := aa_nonneg (s := s) hz
    have h1 : aa s z + s * z = om s * aa s z := by
      have : s * (aa s z + s * z) = s * (om s * aa s z) := by
        linear_combination (1 - om s) * hsa - z * hw2
      exact mul_left_cancel₀ hs.ne' this
    have h2 : (1 + s ^ 2) * aa s z ^ 2 + (|y| - aa s z) ^ 2 ≤ (|y| + s * z) ^ 2 := by
      have : |y| + s * z = om s * aa s z + (|y| - aa s z) := by linarith
      rw [this, ← hw2]
      have h3 : 0 ≤ om s * aa s z * (|y| - aa s z) :=
        mul_nonneg (mul_nonneg (om_pos s).le ha0) (by linarith)
      nlinarith
    have h3 : aa s z ^ 2 / 2 + (|y| - aa s z) ^ 2 / (2 * (1 + s ^ 2))
        ≤ (|y| + s * z) ^ 2 / (2 * (1 + s ^ 2)) := by
      rw [div_add_div _ _ two_ne_zero (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma q_klFun {p q : ℝ} (hq : 0 < q) (_hp : 0 < p) :
    q * klFun (p / q) = p * Real.log (p / q) + q - p := by
  rw [klFun_apply]; field_simp

lemma q_klFun_le_sq {p q : ℝ} (hq : 0 < q) (hp : 0 < p) : q * klFun (p / q) ≤ (p - q) ^ 2 / q := by
  rw [q_klFun hq hp]
  have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
  have h2 := mul_le_mul_of_nonneg_left h hp.le
  have : (p - q) ^ 2 / q = p * (p / q - 1) + q - p := by field_simp; ring
  linarith

/-- Weighted normal integral used in both regions. -/
lemma lintegral_ratio (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) (_hf0 : ∀ y, 0 ≤ f y) :
    ∫⁻ y, ENNReal.ofReal (f y * Real.exp (y ^ 2 / 2 - (y - a) ^ 2 / (2 * v))) ∂gam
      = ENNReal.ofReal (√v) * ∫⁻ y, ENNReal.ofReal (f y) ∂(gaussianReal a v) := by
  have hv0 : (0 : ℝ) < v := by positivity
  rw [show gam = volume.withDensity (gaussianPDF 0 1) from gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    ← lintegral_const_mul _ (by have := measurable_gaussianPDF a v; fun_prop)]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : √(2 * Real.pi * v) = √(2 * Real.pi) * √v := Real.sqrt_mul (by positivity) _
  have h2 : Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) * Real.exp (y ^ 2 / 2 - (y - a) ^ 2 / (2 * v))
      = Real.exp (-(y - a) ^ 2 / (2 * v)) := by
    rw [← Real.exp_add]; congr 1; simp; ring
  have h3 : √(v : ℝ) ≠ 0 := (Real.sqrt_pos.2 hv0).ne'
  rw [h1]
  simp only [NNReal.coe_one, mul_one] at h2 ⊢
  calc _ = (√(2 * Real.pi))⁻¹ * f y * (Real.exp (-(y - 0) ^ 2 / 2) * Real.exp (y ^ 2 / 2 - (y - a) ^ 2 / (2 * v))) := by ring
    _ = _ := by rw [h2]; field_simp

lemma lintegral_quad (a : ℝ) (v : ℝ≥0) :
    ∫⁻ y, ENNReal.ofReal (3 + y ^ 2 / 2) ∂(gaussianReal a v) = ENNReal.ofReal (3 + (a ^ 2 + v) / 2) := by
  have h2 : MemLp id 2 (gaussianReal a v) := memLp_id_gaussianReal 2
  have hi : Integrable (fun y : ℝ => y ^ 2) (gaussianReal a v) := h2.integrable_sq
  have hi3 : Integrable (fun y : ℝ => 3 + y ^ 2 / 2) (gaussianReal a v) :=
    (integrable_const (3 : ℝ)).add (hi.div_const 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi3 (ae_of_all _ fun y => by positivity)]
  congr 1
  rw [integral_add (integrable_const _) (hi.div_const 2), integral_div]
  have hvar := variance_eq_sub h2
  rw [variance_id_gaussianReal] at hvar
  simp only [Pi.pow_apply, id] at hvar
  rw [integral_id_gaussianReal] at hvar
  rw [show ∫ y, y ^ 2 ∂gaussianReal a v = a ^ 2 + v by linarith]
  simp

/-- Weighted Gaussian integral bound behind the upper bounds, for a general exponent `c`. -/
theorem kl_integral_gen (hs : 0 < s) (hz : 0 ≤ z) {p q : ℝ → ℝ} {c : ℝ} (hca : c * z ^ 2 ≤ aa s z ^ 2 / 2)
    (hcore : ∀ y, |y| ≤ aa s z → (p y = 1 ∧ q y = 1) ∨ 2 * Lam s z y ≤ y ^ 2 / 2 - c * z ^ 2)
    (hp : ∀ y, |p y - 1| ≤ 2 * Real.exp (Lam s z y)) (hq : ∀ y, |q y - 1| ≤ 2 * Real.exp (Lam s z y))
    (hp2 : ∀ y, 1 / 2 ≤ p y) (hq2 : ∀ y, 1 / 2 ≤ q y) :
    ∫⁻ y, ENNReal.ofReal (q y * klFun (p y / q y)) ∂gam
      ≤ ENNReal.ofReal ((64 * aa s z + 6 * om s * (3 + (aa s z ^ 2 + (1 + s ^ 2)) / 2))
          * Real.exp (-c * z ^ 2)) := by
  set a := aa s z with ha
  have ha0 : 0 ≤ a := aa_nonneg hz
  set v : ℝ≥0 := ⟨1 + s ^ 2, by positivity⟩ with hv
  have hvc : (v : ℝ) = 1 + s ^ 2 := rfl
  have hv0 : v ≠ 0 := by intro h; have := congrArg NNReal.toReal h; rw [hvc] at this; simp at this; nlinarith [sq_nonneg s]
  set E := Real.exp (-c * z ^ 2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  let T : ℝ → ℝ → ℝ := fun b y => (3 + y ^ 2 / 2) * Real.exp (y ^ 2 / 2 - (y - b) ^ 2 / (2 * v))
  have hT0 : ∀ b y, 0 ≤ T b y := fun b y => by positivity
  have hTm : ∀ b, Measurable (T b) := fun b => by fun_prop
  -- pointwise
  have key : ∀ y, ENNReal.ofReal (q y * klFun (p y / q y))
      ≤ (Icc (-a) a).indicator (fun y => ENNReal.ofReal (32 * E * Real.exp (y ^ 2 / 2))) y
        + (ENNReal.ofReal (3 * E * T a y) + ENNReal.ofReal (3 * E * T (-a) y)) := by
    intro y
    have hpy : 0 < p y := by linarith [hp2 y]
    have hqy : 0 < q y := by linarith [hq2 y]
    have h1 := abs_le.1 (hp y)
    have h2 := abs_le.1 (hq y)
    rcases le_or_gt |y| a with hy | hy
    · rw [indicator_of_mem (show y ∈ Icc (-a) a from abs_le.1 hy)]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_add_of_nonneg_right zero_le)
      rcases hcore y hy with ⟨e1, e2⟩ | hcy
      · rw [e1, e2]; simp only [div_one, klFun_one, mul_zero]; positivity
      refine (q_klFun_le_sq hqy hpy).trans ?_
      have h3 : (p y - q y) ^ 2 ≤ 16 * Real.exp (2 * Lam s z y) := by
        have : Real.exp (2 * Lam s z y) = Real.exp (Lam s z y) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        have h4 : |p y - q y| ≤ 4 * Real.exp (Lam s z y) := abs_le.2 ⟨by linarith, by linarith⟩
        calc _ = |p y - q y| ^ 2 := (sq_abs _).symm
          _ ≤ (4 * Real.exp (Lam s z y)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
          _ = _ := by ring
      have h5 : Real.exp (2 * Lam s z y) ≤ E * Real.exp (y ^ 2 / 2) := by
        rw [hE, ← Real.exp_add]; apply Real.exp_le_exp.2
        linarith
      rw [div_le_iff₀ hqy]
      have h6 : 0 < E * Real.exp (y ^ 2 / 2) := by positivity
      nlinarith [hq2 y]
    · rw [indicator_of_notMem (show y ∉ Icc (-a) a from fun h => absurd (abs_le.2 h) (not_le.2 hy)), zero_add]
      obtain ⟨t1, t2, t3⟩ := tail_exponent hs hz hy.le
      have hexp : 1 ≤ Real.exp (Lam s z y) := Real.one_le_exp t1
      have hp3 : p y ≤ 3 * Real.exp (Lam s z y) := by linarith
      have hq3 : q y ≤ 3 * Real.exp (Lam s z y) := by linarith
      have hlog : Real.log (p y / q y) ≤ 2 + Lam s z y := by
        have h7 : p y / q y ≤ 6 * Real.exp (Lam s z y) := by
          rw [div_le_iff₀ hqy]; nlinarith [hq2 y]
        have h8 : (6 : ℝ) ≤ Real.exp 2 := by
          have := Real.exp_one_gt_d9
          have h9 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h9]; nlinarith
        rw [Real.log_le_iff_le_exp (div_pos hpy hqy), Real.exp_add]
        nlinarith
      have hmain : q y * klFun (p y / q y) ≤ 3 * Real.exp (Lam s z y) * (3 + y ^ 2 / 2) := by
        rw [q_klFun hqy hpy]
        have h10 : p y * Real.log (p y / q y) ≤ 3 * Real.exp (Lam s z y) * (2 + Lam s z y) :=
          (mul_le_mul_of_nonneg_left hlog hpy.le).trans
            (mul_le_mul_of_nonneg_right hp3 (by linarith))
        nlinarith
      have hE' : Real.exp (Lam s z y) ≤ E * Real.exp (y ^ 2 / 2 - (|y| - a) ^ 2 / (2 * v)) := by
        rw [hE, ← Real.exp_add, hvc]; apply Real.exp_le_exp.2; linarith
      have hfin : q y * klFun (p y / q y)
          ≤ 3 * E * ((3 + y ^ 2 / 2) * Real.exp (y ^ 2 / 2 - (|y| - a) ^ 2 / (2 * v))) := by
        refine hmain.trans ?_
        have : (0 : ℝ) ≤ 3 + y ^ 2 / 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hE' this]
      rcases le_total 0 y with h | h
      · rw [abs_of_nonneg h] at hfin
        exact (ENNReal.ofReal_le_ofReal hfin).trans (le_add_of_nonneg_right zero_le)
      · rw [abs_of_nonpos h] at hfin
        have : (-y - a) ^ 2 = (y - -a) ^ 2 := by ring
        rw [this] at hfin
        exact (ENNReal.ofReal_le_ofReal hfin).trans (le_add_of_nonneg_left zero_le)
  -- integrate
  have hI1 : ∫⁻ y, (Icc (-a) a).indicator (fun y => ENNReal.ofReal (32 * E * Real.exp (y ^ 2 / 2))) y ∂gam
      ≤ ENNReal.ofReal (64 * a * E) := by
    rw [lintegral_indicator measurableSet_Icc,
      show gam = volume.withDensity (gaussianPDF 0 1) from gaussianReal_of_var_ne_zero _ one_ne_zero,
      restrict_withDensity measurableSet_Icc,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
    calc _ ≤ ∫⁻ y in Icc (-a) a, ENNReal.ofReal (32 * E) := by
          refine lintegral_mono fun y => ?_
          simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h2 : Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) * Real.exp (y ^ 2 / 2) = 1 := by
            rw [← Real.exp_add]; simp; ring
          have h3 : (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := by
            apply inv_le_one_of_one_le₀
            apply Real.one_le_sqrt.2
            have := Real.pi_gt_three; simp; linarith
          calc _ = (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * (32 * E)
                * (Real.exp (-(y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) * Real.exp (y ^ 2 / 2)) := by ring
            _ ≤ 1 * (32 * E) * 1 := by rw [h2]; gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal (64 * a * E) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hI2 : ∀ b, b ^ 2 = a ^ 2 → ∫⁻ y, ENNReal.ofReal (3 * E * T b y) ∂gam
      = ENNReal.ofReal (3 * E * (om s * (3 + (a ^ 2 + (1 + s ^ 2)) / 2))) := by
    intro b hb
    have e : ∀ y, ENNReal.ofReal (3 * E * T b y) = ENNReal.ofReal (3 * E) * ENNReal.ofReal (T b y) :=
      fun y => ENNReal.ofReal_mul (by positivity)
    simp_rw [e]
    rw [lintegral_const_mul _ (hTm b).ennreal_ofReal]
    have h := lintegral_ratio b hv0 (f := fun y => 3 + y ^ 2 / 2) (by fun_prop) (fun y => by positivity)
    rw [lintegral_quad, hb, hvc] at h
    change _ * ∫⁻ y, ENNReal.ofReal ((3 + y ^ 2 / 2) * Real.exp (y ^ 2 / 2 - (y - b) ^ 2 / (2 * v))) ∂gam = _
    rw [hvc, h, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    rfl
  calc _ ≤ ∫⁻ y, ((Icc (-a) a).indicator (fun y => ENNReal.ofReal (32 * E * Real.exp (y ^ 2 / 2))) y
        + (ENNReal.ofReal (3 * E * T a y) + ENNReal.ofReal (3 * E * T (-a) y))) ∂gam := lintegral_mono key
    _ = ∫⁻ y, (Icc (-a) a).indicator (fun y => ENNReal.ofReal (32 * E * Real.exp (y ^ 2 / 2))) y ∂gam
        + (∫⁻ y, ENNReal.ofReal (3 * E * T a y) ∂gam + ∫⁻ y, ENNReal.ofReal (3 * E * T (-a) y) ∂gam) := by
          rw [lintegral_add_left ((by fun_prop : Measurable fun y : ℝ => ENNReal.ofReal
              (32 * E * Real.exp (y ^ 2 / 2))).indicator measurableSet_Icc),
            lintegral_add_left ((hTm a).const_mul _).ennreal_ofReal]
    _ ≤ ENNReal.ofReal (64 * a * E) + (ENNReal.ofReal (3 * E * (om s * (3 + (a ^ 2 + (1 + s ^ 2)) / 2)))
        + ENNReal.ofReal (3 * E * (om s * (3 + (a ^ 2 + (1 + s ^ 2)) / 2)))) := by
          rw [hI2 a rfl, hI2 (-a) (by ring)]; gcongr
    _ = _ := by
          have := om_pos s
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

/-- **Master upper bound.** Two densities `p, q` that are both within `2 e^Λ` of one and at least `1/2`. -/
theorem kl_integral_le (hs : 0 < s) (hz : 0 ≤ z) {p q : ℝ → ℝ}
    (hp : ∀ y, |p y - 1| ≤ 2 * Real.exp (Lam s z y)) (hq : ∀ y, |q y - 1| ≤ 2 * Real.exp (Lam s z y))
    (hp2 : ∀ y, 1 / 2 ≤ p y) (hq2 : ∀ y, 1 / 2 ≤ q y) :
    ∫⁻ y, ENNReal.ofReal (q y * klFun (p y / q y)) ∂gam
      ≤ ENNReal.ofReal ((64 * aa s z + 6 * om s * (3 + (aa s z ^ 2 + (1 + s ^ 2)) / 2))
          * Real.exp (-cexp s * z ^ 2)) := by
  exact kl_integral_gen hs hz (cexp_mul_le hs) (fun _ hy => Or.inr (core_exponent hs hz hy)) hp hq hp2 hq2

/-- **Finite upper bound on the marginal KL, both directions.** Valid for all `z` with `e^{-z²/2} ≤ 1/4`. -/
theorem kl_upper (hs : 0 < s) (hz : 0 ≤ z) (hz4 : Real.exp (-z ^ 2 / 2) ≤ 1 / 4) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    klDiv (stdLaw s z) (stdLaw (r * s) (z / r))
        ≤ ENNReal.ofReal ((64 * aa s z + 6 * om s * (3 + (aa s z ^ 2 + (1 + s ^ 2)) / 2))
          * Real.exp (-cexp s * z ^ 2)) ∧
    klDiv (stdLaw (r * s) (z / r)) (stdLaw s z)
        ≤ ENNReal.ofReal ((64 * aa s z + 6 * om s * (3 + (aa s z ^ 2 + (1 + s ^ 2)) / 2))
          * Real.exp (-cexp s * z ^ 2)) := by
  have hzr : 0 ≤ z / r := by positivity
  have hzr' : z ≤ z / r := by rw [le_div_iff₀ hr]; nlinarith
  have he : Real.exp (-(z / r) ^ 2 / 2) ≤ Real.exp (-z ^ 2 / 2) := by
    apply Real.exp_le_exp.2; nlinarith
  have hp : ∀ y, |lik s z y - 1| ≤ 2 * Real.exp (Lam s z y) := fun y => by
    have h1 := lik_le hs.le hz y
    have h2 := lik_ge (s := s) hz y
    have h3 := Real.exp_le_exp.2 (Lam_ge s z y)
    exact abs_le.2 ⟨by linarith, h1⟩
  have hq : ∀ y, |lik (r * s) (z / r) y - 1| ≤ 2 * Real.exp (Lam s z y) := fun y => by
    have h1 := lik_le (mul_pos hr hs).le hzr y
    have h2 := lik_ge (s := r * s) hzr y
    have h3 := Real.exp_le_exp.2 (Lam_ge s z y)
    have h4 := Real.exp_le_exp.2 (Lam_second_le hs hz hr hr1 y)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hp2 : ∀ y, 1 / 2 ≤ lik s z y := fun y => by linarith [lik_ge (s := s) hz y]
  have hq2 : ∀ y, 1 / 2 ≤ lik (r * s) (z / r) y := fun y => by linarith [lik_ge (s := r * s) hzr y]
  rw [kl_std hz hzr, kl_std hzr hz]
  exact ⟨kl_integral_le hs hz hp hq hp2 hq2, kl_integral_le hs hz hq hp hq2 hp2⟩

/-- The standard normal density. -/
noncomputable def phi (x : ℝ) : ℝ := (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
lemma phi_pos (x : ℝ) : 0 < phi x := by unfold phi; positivity

lemma integral_gam (f : ℝ → ℝ) : ∫ x, f x ∂gam = ∫ x, phi x * f x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [gaussianPDFReal, phi]

/-! ### Gamma-type integrals on the half line -/

lemma gamma_int {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ n * Real.exp (-(p * t)) = n.factorial / p ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := p) (by positivity) hp
  rw [Real.Gamma_nat_eq_factorial] at h
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [h, one_div, Real.inv_rpow hp.le]
  have : p ^ ((n : ℝ) + 1) = p ^ (n + 1) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [this]; ring

lemma gamma_integrable {p : ℝ} (hp : 0 < p) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(p * t))) (Ioi 0) :=
  Integrable.of_integral_ne_zero (by rw [gamma_int hp n]; positivity)

/-- `J(p,q) = ∫₀^∞ t² e^{-pt-qt²} dt`. -/
noncomputable def J (p q : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ 2 * Real.exp (-(p * t) - q * t ^ 2)

lemma J_integrable {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(p * t) - q * t ^ 2)) (Ioi 0) := by
  refine (gamma_integrable hp 2).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg t)
  nlinarith [mul_nonneg hq (sq_nonneg t)]

lemma J_le {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) : J p q ≤ 2 / p ^ 3 := by
  have h := gamma_int hp 2
  norm_num at h
  rw [← h]
  refine setIntegral_mono (J_integrable hp hq) (gamma_integrable hp 2) fun t => ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg t)
  nlinarith [mul_nonneg hq (sq_nonneg t)]

/-- Jensen's inequality for the Gamma(3) law, by the tangent line. -/
lemma J_ge {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    2 / p ^ 3 * Real.exp (-(12 * q / p ^ 2)) ≤ J p q := by
  set m := 12 / p ^ 2 with hm
  have h2 := gamma_int hp 2
  have h4 := gamma_int hp 4
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-(q * m)) *
      ((1 + q * m) * (t ^ 2 * Real.exp (-(p * t))) - q * (t ^ 4 * Real.exp (-(p * t))))) (Ioi 0) :=
    (((gamma_integrable hp 2).const_mul _).sub ((gamma_integrable hp 4).const_mul _)).const_mul _
  have hval : ∫ t in Ioi (0 : ℝ), Real.exp (-(q * m)) *
      ((1 + q * m) * (t ^ 2 * Real.exp (-(p * t))) - q * (t ^ 4 * Real.exp (-(p * t))))
      = 2 / p ^ 3 * Real.exp (-(12 * q / p ^ 2)) := by
    rw [integral_const_mul, integral_sub ((gamma_integrable hp 2).const_mul _)
      ((gamma_integrable hp 4).const_mul _), integral_const_mul, integral_const_mul, h2, h4]
    have e : q * m = 12 * q / p ^ 2 := by rw [hm]; ring
    rw [e]
    have : (1 + 12 * q / p ^ 2) * (((2 : ℕ).factorial : ℝ) / p ^ (2 + 1))
        - q * (((4 : ℕ).factorial : ℝ) / p ^ (4 + 1)) = 2 / p ^ 3 := by
      simp only [Nat.factorial]; push_cast; field_simp; ring
    rw [this]; ring
  rw [← hval]
  refine setIntegral_mono hi (J_integrable hp hq) fun t => ?_
  have h5 : -(p * t) - q * t ^ 2 = -(q * m) + (-(p * t)) + q * (m - t ^ 2) := by ring
  have h6 := Real.add_one_le_exp (q * (m - t ^ 2))
  change _ ≤ t ^ 2 * Real.exp (-(p * t) - q * t ^ 2)
  rw [h5, Real.exp_add, Real.exp_add]
  have : 0 ≤ t ^ 2 * (Real.exp (-(q * m)) * Real.exp (-(p * t))) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h6 this]

/-- Excess-over-threshold integrals of the normal law. -/
lemma excess_int (hz : 0 ≤ z) (b k : ℝ) :
    ∫ u, |S z u| ^ 2 * Real.exp (b * |S z u| - k * |S z u| ^ 2) ∂gam
      = 2 * phi z * J (z - b) (k + 1 / 2) := by
  rw [integral_gam]
  let F : ℝ → ℝ := fun x => phi x * ((max (x - z) 0) ^ 2 * Real.exp (b * max (x - z) 0 - k * (max (x - z) 0) ^ 2))
  have h1 : (fun u => phi u * (|S z u| ^ 2 * Real.exp (b * |S z u| - k * |S z u| ^ 2))) = fun u => F |u| := by
    funext u; simp only [F, abs_S z u hz, phi, sq_abs]
  rw [h1, integral_comp_abs]
  have h2 : ∫ x in Ioi (0 : ℝ), F x = ∫ x, (Ioi z).indicator F x := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [indicator, mem_Ioi]
    by_cases hx : z < x
    · rw [ite_eq_left hx, ite_eq_left (hz.trans_lt hx)]
    · rw [ite_eq_right hx]
      have : F x = 0 := by simp only [F]; rw [max_eq_right (by linarith)]; simp
      simp [this]
  have h3 : ∫ x, (Ioi z).indicator F x = ∫ t, (Ioi z).indicator F (t + z) :=
    (integral_add_right_eq_self _ z).symm
  have h4 : ∫ t, (Ioi z).indicator F (t + z) = ∫ t in Ioi (0 : ℝ), F (t + z) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [indicator, mem_Ioi]
    by_cases ht : 0 < t
    · rw [ite_eq_left ht, ite_eq_left (by linarith)]
    · rw [ite_eq_right ht, ite_eq_right (by linarith)]
  rw [h2, h3, h4, mul_assoc]
  congr 1
  unfold J
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 ≤ t := le_of_lt ht
  simp only [F, add_sub_cancel_right, max_eq_left ht0, phi]
  have : Real.exp (-(t + z) ^ 2 / 2) * Real.exp (b * t - k * t ^ 2)
      = Real.exp (-z ^ 2 / 2) * Real.exp (-((z - b) * t) - (k + 1 / 2) * t ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination (√(2 * Real.pi))⁻¹ * t ^ 2 * this

/-- `Π = 4 s² φ(z) / z³`. -/
noncomputable def Pii (s z : ℝ) : ℝ := 4 * s ^ 2 * phi z / z ^ 3

lemma Pii_pos (hs : 0 < s) (hz : 0 < z) : 0 < Pii s z := by
  have := phi_pos z; unfold Pii; positivity

/-- **Two-sided Mills bound** (`thm:marginal_kl_lb` (b)): `Π e^{-6/z²} ≤ E S₁² ≤ Π`. -/
theorem excess_sandwich (hz : 0 < z) :
    Pii s z * Real.exp (-(6 / z ^ 2)) ≤ ∫ u, (s * S z u) ^ 2 ∂gam ∧ ∫ u, (s * S z u) ^ 2 ∂gam ≤ Pii s z := by
  have h := excess_int hz.le 0 0
  simp only [zero_mul, sub_zero, Real.exp_zero, mul_one, zero_add, sq_abs] at h
  have e : ∫ u, (s * S z u) ^ 2 ∂gam = s ^ 2 * (2 * phi z * J z (1 / 2)) := by
    rw [← h, ← integral_const_mul]; simp_rw [mul_pow]
  have p := phi_pos z
  have hP : Pii s z = s ^ 2 * (2 * phi z * (2 / z ^ 3)) := by unfold Pii; ring
  rw [e, hP]
  have h1 := J_le hz (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h2 := J_ge hz (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [show 12 * (1 / 2 : ℝ) / z ^ 2 = 6 / z ^ 2 by ring] at h2
  constructor
  · calc _ = s ^ 2 * (2 * phi z * (2 / z ^ 3 * Real.exp (-(6 / z ^ 2)))) := by ring
      _ ≤ _ := by gcongr
  · gcongr

/-! ### Squared Hellinger distance -/

/-- `H² = ∫ (√p₁ - √p₂)²` for the two normalized laws, written with densities against the normal law. -/
noncomputable def hsq (s z s' z' : ℝ) : ℝ := ∫ y, (√(lik s z y) - √(lik s' z' y)) ^ 2 ∂gam

lemma lik_int_one (hz : 0 ≤ z) : Integrable (lik s z) gam ∧ ∫ y, lik s z y ∂gam = 1 := by
  have h1 : stdLaw s z univ = 1 := by
    have hm := S_meas hz
    unfold stdLaw
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp
  rw [stdLaw_eq hz, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hi : Integrable (lik s z) gam :=
    ⟨(lik_meas hz).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (lik_nonneg s z)), h1]; exact ENNReal.one_lt_top⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (lik_nonneg s z)) hi.1, h1]; simp

lemma hsq_integrable {s' z' : ℝ} (hz : 0 ≤ z) (hz' : 0 ≤ z') :
    Integrable (fun y => (√(lik s z y) - √(lik s' z' y)) ^ 2) gam := by
  have m1 := lik_meas (s := s) hz
  have m2 := lik_meas (s := s') hz'
  refine ((lik_int_one (s := s) hz).1.add (lik_int_one (s := s') hz').1).mono' (by fun_prop)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := Real.sq_sqrt (lik_nonneg s z y)
  have h2 := Real.sq_sqrt (lik_nonneg s' z' y)
  simp only [Pi.add_apply]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (lik s z y)) (Real.sqrt_nonneg (lik s' z' y))]

lemma sq_le_klFun {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : (√p - √q) ^ 2 ≤ q * klFun (p / q) := by
  rw [q_klFun hq hp]
  have hp' := Real.sqrt_pos.2 hp
  have hq' := Real.sqrt_pos.2 hq
  have h1 := Real.sq_sqrt hp.le
  have h2 := Real.sq_sqrt hq.le
  have h3 : Real.log (p / q) = -2 * Real.log (√q / √p) := by
    have e1 : p / q = (√p / √q) ^ 2 := by rw [div_pow, h1, h2]
    have e2 : √q / √p = (√p / √q)⁻¹ := (inv_div _ _).symm
    rw [e1, e2, Real.log_pow, Real.log_inv]; push_cast; ring
  have h4 := Real.log_le_sub_one_of_pos (div_pos hq' hp')
  have h5 : p * (√q / √p) = √p * √q := by
    nth_rewrite 1 [← h1]; field_simp
  rw [h3]
  nlinarith [mul_le_mul_of_nonneg_left h4 hp.le]

/-- `H² ≤ KL`. -/
theorem hsq_le_kl {s' z' : ℝ} (hz : 0 ≤ z) (hz' : 0 ≤ z') :
    ENNReal.ofReal (hsq s z s' z') ≤ klDiv (stdLaw s z) (stdLaw s' z') := by
  rw [kl_std hz hz', hsq, ofReal_integral_eq_lintegral_ofReal (hsq_integrable hz hz')
    (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_mono fun y => ENNReal.ofReal_le_ofReal (sq_le_klFun (lik_pos hz y) (lik_pos hz' y))

lemma hsq_symm (s z s' z' : ℝ) : hsq s z s' z' = hsq s' z' s z := by
  unfold hsq; congr 1; funext y; ring

/-- Exact Gaussian integral behind the closed form of the likelihood ratio. -/
lemma integral_ratio (a : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun y => Real.exp (y ^ 2 / 2 - (y - a) ^ 2 / (2 * v))) gam ∧
    ∫ y, Real.exp (y ^ 2 / 2 - (y - a) ^ 2 / (2 * v)) ∂gam = √v := by
  have h := lintegral_ratio a hv (f := fun _ => 1) measurable_const (fun _ => zero_le_one)
  simp only [one_mul, ENNReal.ofReal_one, lintegral_const, measure_univ, mul_one] at h
  have hi : Integrable (fun y => Real.exp (y ^ 2 / 2 - (y - a) ^ 2 / (2 * v))) gam :=
    ⟨by fun_prop, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le), h]
      exact ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) hi.1, h,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- `E e^{-Y²/2} = 2^{-1/2} E e^{-S²/4}`. -/
lemma test_mean (hz : 0 ≤ z) :
    ∫ y, Real.exp (-y ^ 2 / 2) * lik s z y ∂gam
      = (√2)⁻¹ * ∫ u, Real.exp (-(s * S z u) ^ 2 / 4) ∂gam := by
  have hm := S_meas hz
  have hin : Integrable (Function.uncurry fun (y u : ℝ) =>
      Real.exp (-y ^ 2 / 2) * Real.exp (s * S z u * y - (s * S z u) ^ 2 / 2)) (gam.prod gam) := by
    refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry]
    rw [← Real.exp_add, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.2
    nlinarith [sq_nonneg (s * S z p.2 - p.1)]
  unfold lik
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hin]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have h := (integral_ratio (s * S z u / 2) hv).2
  have h2 : √((1 / 2 : ℝ≥0) : ℝ) = (√2)⁻¹ := by
    rw [← Real.sqrt_inv]; congr 1; push_cast; norm_num
  rw [h2] at h
  simp only
  rw [mul_comm ((√2)⁻¹), ← h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring

/-- **Finite lower bound** on `H²`, valid for every `z > 0`: twice the conditional exponent. -/
theorem hsq_lower_core (hs : 0 < s) (hz : 0 < z) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (1 - r ^ 2) ^ 2 / 32 * Pii s z ^ 2 * Real.exp (-((12 + 6 * s ^ 2) / z ^ 2))
      ≤ hsq s z (r * s) (z / r) := by
  have hzr : 0 ≤ z / r := by positivity
  have hm1 := S_meas hz.le
  have hm2 := S_meas hzr
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  set p := lik s z with hp
  set q := lik (r * s) (z / r) with hq
  obtain ⟨ip, ip1⟩ := lik_int_one (s := s) hz.le
  obtain ⟨iq, iq1⟩ := lik_int_one (s := r * s) hzr
  have mp := lik_meas (s := s) hz.le
  have mq := lik_meas (s := r * s) hzr
  set D := (1 - r ^ 2) / (4 * √2) * (Pii s z * Real.exp (-((6 + 3 * s ^ 2) / z ^ 2))) with hD
  have hDpos : 0 < D := by have := Pii_pos hs hz; positivity
  have hgb : ∀ y : ℝ, Real.exp (-y ^ 2 / 2) ≤ 1 := fun y => Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg y])
  have ig : ∀ f : ℝ → ℝ, Integrable f gam → Integrable (fun y => Real.exp (-y ^ 2 / 2) * f y) gam := by
    intro f hf
    refine hf.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hgb y
  -- lower bound of the mean gap
  have hgap : D ≤ ∫ y, Real.exp (-y ^ 2 / 2) * q y ∂gam - ∫ y, Real.exp (-y ^ 2 / 2) * p y ∂gam := by
    rw [hq, hp, test_mean hzr, test_mean hz.le, ← mul_sub]
    have ie : ∀ (s z : ℝ), 0 ≤ z → Integrable (fun u => Real.exp (-(s * S z u) ^ 2 / 4)) gam := by
      intro s z hz
      have := S_meas hz
      refine Integrable.of_bound (C := 1) (by fun_prop) (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (s * S z u)])
    rw [← integral_sub (ie _ _ hzr) (ie _ _ hz.le)]
    have hx := excess_int hz.le 0 (s ^ 2 / 4)
    simp only [zero_mul, zero_sub, sub_zero, sq_abs] at hx
    have hpt : ∀ u, (1 - r ^ 2) * s ^ 2 / 4 * (S z u ^ 2 * Real.exp (-(s ^ 2 / 4 * S z u ^ 2)))
        ≤ Real.exp (-(r * s * S (z / r) u) ^ 2 / 4) - Real.exp (-(s * S z u) ^ 2 / 4) := by
      intro u
      have h1 : S (z / r) u ^ 2 ≤ S z u ^ 2 := by
        rw [← sq_abs, ← sq_abs (S z u), abs_S _ _ hzr, abs_S _ _ hz.le]
        refine pow_le_pow_left₀ (le_max_right _ _) (max_le_max ?_ le_rfl) 2
        have : z ≤ z / r := by rw [le_div_iff₀ hr]; nlinarith
        linarith
      have h2 : Real.exp (-(s * S z u) ^ 2 / 4 + (1 - r ^ 2) * s ^ 2 / 4 * S z u ^ 2)
          ≤ Real.exp (-(r * s * S (z / r) u) ^ 2 / 4) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (r * s) ^ 2)
        nlinarith
      rw [Real.exp_add] at h2
      have h3 := Real.add_one_le_exp ((1 - r ^ 2) * s ^ 2 / 4 * S z u ^ 2)
      have h4 : Real.exp (-(s ^ 2 / 4 * S z u ^ 2)) = Real.exp (-(s * S z u) ^ 2 / 4) := by
        congr 1; ring
      rw [h4]
      nlinarith [mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(s * S z u) ^ 2 / 4)).le]
    have hxi : Integrable (fun u => S z u ^ 2 * Real.exp (-(s ^ 2 / 4 * S z u ^ 2))) gam := by
      refine Integrable.of_bound (C := 4 / s ^ 2) (by fun_prop) (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
      have h3 := Real.add_one_le_exp (s ^ 2 / 4 * S z u ^ 2)
      have h5 : Real.exp (-(s ^ 2 / 4 * S z u ^ 2)) * Real.exp (s ^ 2 / 4 * S z u ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-(s ^ 2 / 4 * S z u ^ 2))]
    have hmono := integral_mono (hxi.const_mul ((1 - r ^ 2) * s ^ 2 / 4))
      ((ie (r * s) (z / r) hzr).sub (ie s z hz.le)) hpt
    rw [integral_const_mul, hx] at hmono
    have hJ := J_ge hz (by positivity : 0 ≤ s ^ 2 / 4 + 1 / 2)
    have hph := phi_pos z
    have : D ≤ (√2)⁻¹ * ((1 - r ^ 2) * s ^ 2 / 4 * (2 * phi z * J z (s ^ 2 / 4 + 1 / 2))) := by
      calc D = (√2)⁻¹ * ((1 - r ^ 2) * s ^ 2 / 4 * (2 * phi z *
            (2 / z ^ 3 * Real.exp (-(12 * (s ^ 2 / 4 + 1 / 2) / z ^ 2))))) := by
              rw [hD, Pii, show 12 * (s ^ 2 / 4 + 1 / 2) / z ^ 2 = (6 + 3 * s ^ 2) / z ^ 2 by ring]
              field_simp; norm_num
        _ ≤ _ := by gcongr
    exact this.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  -- Cauchy–Schwarz with the centred test function
  have hcs : D ≤ hsq s z (r * s) (z / r) / (2 * D) + D / 2 := by
    refine hgap.trans ?_
    have e1 : ∫ y, Real.exp (-y ^ 2 / 2) * q y ∂gam - ∫ y, Real.exp (-y ^ 2 / 2) * p y ∂gam
        = ∫ y, (Real.exp (-y ^ 2 / 2) - 1 / 2) * (q y - p y) ∂gam := by
      have : (fun y => (Real.exp (-y ^ 2 / 2) - 1 / 2) * (q y - p y))
          = fun y => (Real.exp (-y ^ 2 / 2) * q y - Real.exp (-y ^ 2 / 2) * p y) - 1 / 2 * (q y - p y) := by
        funext y; ring
      have k1 : Integrable (fun y => q y - p y) gam := iq.sub ip
      have k2 : Integrable (fun y => Real.exp (-y ^ 2 / 2) * q y - Real.exp (-y ^ 2 / 2) * p y) gam :=
        (ig _ iq).sub (ig _ ip)
      rw [this, integral_sub k2 (k1.const_mul _),
        integral_sub (ig _ iq) (ig _ ip), integral_const_mul, integral_sub iq ip, ip1, iq1]
      ring
    rw [e1]
    have i2 := hsq_integrable (s := s) (s' := r * s) hz.le hzr
    have hpt : ∀ y, (Real.exp (-y ^ 2 / 2) - 1 / 2) * (q y - p y)
        ≤ (2 * D)⁻¹ * (√(p y) - √(q y)) ^ 2 + D / 4 * (p y + q y) := by
      intro y
      have a1 := Real.sq_sqrt (lik_nonneg s z y)
      have a2 := Real.sq_sqrt (lik_nonneg (r * s) (z / r) y)
      rw [← hp] at a1; rw [← hq] at a2
      set A := √(p y); set B := √(q y)
      have hA : 0 ≤ A := Real.sqrt_nonneg _
      have hB : 0 ≤ B := Real.sqrt_nonneg _
      rw [← a1, ← a2]
      have g1 : |Real.exp (-y ^ 2 / 2) - 1 / 2| ≤ 1 / 2 :=
        abs_le.2 ⟨by linarith [Real.exp_pos (-y ^ 2 / 2)], by linarith [hgb y]⟩
      have g2 : (Real.exp (-y ^ 2 / 2) - 1 / 2) * (B ^ 2 - A ^ 2) ≤ 1 / 2 * (|A - B| * (A + B)) := by
        calc _ ≤ |(Real.exp (-y ^ 2 / 2) - 1 / 2) * (B ^ 2 - A ^ 2)| := le_abs_self _
          _ = |Real.exp (-y ^ 2 / 2) - 1 / 2| * (|A - B| * (A + B)) := by
              rw [abs_mul, show B ^ 2 - A ^ 2 = -((A - B) * (A + B)) by ring, abs_neg, abs_mul,
                abs_of_nonneg (add_nonneg hA hB)]
          _ ≤ _ := mul_le_mul_of_nonneg_right g1 (by positivity)
      refine g2.trans ?_
      have g3 : (2 * D)⁻¹ * (A - B) ^ 2 + D / 8 * (A + B) ^ 2 - 1 / 2 * (|A - B| * (A + B))
          = (2 * D)⁻¹ * (|A - B| - D / 2 * (A + B)) ^ 2 := by
        rw [← sq_abs (A - B)]; field_simp; ring
      have g4 : 0 ≤ (2 * D)⁻¹ * (|A - B| - D / 2 * (A + B)) ^ 2 := by positivity
      nlinarith [mul_nonneg hDpos.le (sq_nonneg (A - B))]
    have ibd : Integrable (fun y => (Real.exp (-y ^ 2 / 2) - 1 / 2) * (q y - p y)) gam := by
      refine (iq.sub ip).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs]
      exact abs_le.2 ⟨by linarith [Real.exp_pos (-y ^ 2 / 2)], by linarith [hgb y]⟩
    have k3 : Integrable (fun y => p y + q y) gam := ip.add iq
    refine (integral_mono ibd ((i2.const_mul _).add (k3.const_mul _)) hpt).trans ?_
    rw [integral_add' (i2.const_mul _) (k3.const_mul _), integral_const_mul, integral_const_mul]
    rw [integral_add ip iq, ip1, iq1]
    rw [div_eq_inv_mul (hsq s z (r * s) (z / r)) (2 * D)]
    unfold hsq
    linarith
  have h5 : D ^ 2 ≤ hsq s z (r * s) (z / r) := by
    have : D / 2 ≤ hsq s z (r * s) (z / r) / (2 * D) := by linarith
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  refine le_trans (le_of_eq ?_) h5
  have h6 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h7 : Real.exp (-((6 + 3 * s ^ 2) / z ^ 2)) ^ 2 = Real.exp (-((12 + 6 * s ^ 2) / z ^ 2)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hD, mul_pow, mul_pow, h7, div_pow, mul_pow, h6]; ring

/-- Beyond `y = z/s` the likelihood ratio is at least `e^Λ/ω`. -/
lemma lik_ge_tail (hs : 0 < s) (hz : 0 ≤ z) {y : ℝ} (hy : z ≤ s * y) :
    Real.exp (Lam s z y) / om s ≤ lik s z y := by
  have hw := om_pos s
  have hw2 := om_sq s
  have hy0 : 0 ≤ y := by by_contra h; push Not at h; nlinarith
  set v : ℝ≥0 := ⟨(1 + s ^ 2)⁻¹, by positivity⟩ with hv
  have hvc : (v : ℝ) = (1 + s ^ 2)⁻¹ := rfl
  have hv0 : v ≠ 0 := by
    intro h; have h1 := congrArg NNReal.toReal h
    rw [hvc] at h1; have : 0 < (1 + s ^ 2)⁻¹ := by positivity
    simp at h1; nlinarith [sq_nonneg s]
  set c := z + (s * y - z) / (1 + s ^ 2) with hc
  obtain ⟨i1, i2⟩ := integral_ratio c hv0
  have hLam : Lam s z y = -z ^ 2 / 2 + (s * y - z) ^ 2 / (2 * (1 + s ^ 2)) := by
    unfold Lam; rw [abs_of_nonneg hy0, max_eq_left (by linarith)]
  have key : ∀ u, Real.exp (Lam s z y) * Real.exp (u ^ 2 / 2 - (u - c) ^ 2 / (2 * v))
      ≤ Real.exp (s * S z u * y - (s * S z u) ^ 2 / 2) := by
    intro u
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have e : Lam s z y + (u ^ 2 / 2 - (u - c) ^ 2 / (2 * v)) = s * (u - z) * y - (s * (u - z)) ^ 2 / 2 := by
      rw [hLam, hvc, hc]; field_simp; ring
    rw [e]
    rcases le_or_gt |u| z with hu | hu
    · rw [V77Bridge.S_inside hu]
      have h1 := (abs_le.1 hu).2
      have h2 : s * (u - z) * y ≤ 0 := by
        have := mul_nonneg (mul_nonneg hs.le (sub_nonneg.2 h1)) hy0; nlinarith
      nlinarith [sq_nonneg (s * (u - z))]
    · rcases lt_abs.1 hu with h | h
      · rw [V77Bridge.S_above hz h]
      · have h' : u < -z := by linarith
        rw [V77Bridge.S_below hz h']
        have hu0 : u < 0 := by linarith
        have h3 : 0 ≤ s * z * y := by positivity
        have h4 : 0 ≤ s ^ 2 * (z * -u) := mul_nonneg (sq_nonneg s) (mul_nonneg hz (by linarith))
        nlinarith
  have h5 := integral_mono (i1.const_mul _) (lik_integrable (s := s) hz y) key
  rw [integral_const_mul, i2, hvc, Real.sqrt_inv] at h5
  rw [div_eq_mul_inv]; exact h5

lemma aa_eq (hs : 0 < s) : aa s z = (om s + 1) / s * z := by
  have := s_mul_aa (z := z) hs
  field_simp; linarith

/-- **Tail lower bound on `H²`.** Under three explicit largeness conditions on `z`. -/
theorem hsq_lower_tail (hs : 0 < s) (hz : 0 < z) {r : ℝ} (hr : 0 < r)
    (h1 : 12 * om s ≤ Real.exp (s * z / om s))
    (h2 : r * s * (aa s z + 2) - z / r ≤ om (r * s) * (z / r)) :
    phi (aa s z + 2) ≤ hsq s z (r * s) (z / r) := by
  have hzr : 0 < z / r := by positivity
  have hrs : 0 < r * s := by positivity
  have hw := one_lt_om hs
  have hw2 := om_sq s
  have ha := aa_nonneg (s := s) hz.le
  have hsa := s_mul_aa (z := z) hs
  set a := aa s z with haa
  have hpt : ∀ y ∈ Icc (a + 1) (a + 2), 1 ≤ (√(lik s z y) - √(lik (r * s) (z / r) y)) ^ 2 := by
    intro y hy
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hsy : z ≤ s * y := by nlinarith [mul_le_mul_of_nonneg_left hy.1 hs.le]
    have g1 : 12 ≤ lik s z y := by
      refine le_trans ?_ (lik_ge_tail hs hz.le hsy)
      rw [le_div_iff₀ (om_pos s)]
      refine h1.trans (Real.exp_le_exp.2 ?_)
      unfold Lam
      rw [abs_of_nonneg hy0, max_eq_left (by linarith), ← hw2]
      have g2 : om s * z + s ≤ s * y - z := by nlinarith [mul_le_mul_of_nonneg_left hy.1 hs.le]
      have g3 : (om s * z + s) ^ 2 ≤ (s * y - z) ^ 2 := pow_le_pow_left₀ (by positivity) g2 2
      have g4 : (om s * z + s) ^ 2 / (2 * om s ^ 2) ≤ (s * y - z) ^ 2 / (2 * om s ^ 2) := by gcongr
      have g5 : (om s * z + s) ^ 2 / (2 * om s ^ 2) = z ^ 2 / 2 + s * z / om s + s ^ 2 / (2 * om s ^ 2) := by
        have := (om_pos s).ne'; field_simp; ring
      have g6 : 0 ≤ s ^ 2 / (2 * om s ^ 2) := by positivity
      linarith
    have g7 : lik (r * s) (z / r) y ≤ 3 := by
      have g8 := lik_le hrs.le hzr.le y
      have g9 : Lam (r * s) (z / r) y ≤ 0 := by
        unfold Lam
        rw [abs_of_nonneg hy0]
        have g10 : max (r * s * y - z / r) 0 ≤ om (r * s) * (z / r) := by
          refine max_le (le_trans ?_ h2) (mul_nonneg (om_pos _).le hzr.le)
          have := mul_le_mul_of_nonneg_left hy.2 hrs.le; linarith
        have g11 := pow_le_pow_left₀ (le_max_right _ _) g10 2
        rw [mul_pow, om_sq] at g11
        have : (max (r * s * y - z / r) 0) ^ 2 / (2 * (1 + (r * s) ^ 2)) ≤ (z / r) ^ 2 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith
      have := Real.exp_le_one_iff.2 g9; linarith
    have g12 : √12 ≤ √(lik s z y) := Real.sqrt_le_sqrt g1
    have g13 : √(lik (r * s) (z / r) y) ≤ √3 := Real.sqrt_le_sqrt g7
    have g14 : √12 = 2 * √3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have g15 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
    nlinarith
  have hi := hsq_integrable (s := s) (s' := r * s) hz.le hzr.le
  have k1 : ∫ y in Icc (a + 1) (a + 2), (1 : ℝ) ∂gam ≤ hsq s z (r * s) (z / r) :=
    (setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn measurableSet_Icc hpt).trans
      (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _))
  refine le_trans ?_ k1
  rw [← integral_indicator measurableSet_Icc, integral_gam]
  have k2 : (fun x => phi x * (Icc (a + 1) (a + 2)).indicator (fun _ => (1 : ℝ)) x)
      = (Icc (a + 1) (a + 2)).indicator phi := by
    funext x; by_cases hx : x ∈ Icc (a + 1) (a + 2) <;> simp [hx]
  have hphc : Continuous phi := by unfold phi; fun_prop
  rw [k2, integral_indicator measurableSet_Icc]
  have k3 : ∫ x in Icc (a + 1) (a + 2), phi (a + 2) = phi (a + 2) := by
    rw [setIntegral_const]; simp [measureReal_def]; norm_num
  rw [← k3]
  refine setIntegral_mono_on (integrable_const _) hphc.continuousOn.integrableOn_Icc measurableSet_Icc
    fun x hx => ?_
  unfold phi
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith [hx.1, hx.2]

/-! ### The exponent -/

lemma log_div_sq : Tendsto (fun z : ℝ => Real.log z / z ^ 2) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop (r := 2) (by norm_num)).tendsto_div_nhds_zero.congr fun z => by simp

lemma const_div_sq (C : ℝ) : Tendsto (fun z : ℝ => C / z ^ 2) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)

/-- Everything between `H²` and the explicit upper bound has exponent `c(s)`. -/
theorem exponent_of_sandwich (hs : 0 < s) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {D : ℝ → ℝ}
    (hlo : ∀ᶠ z in atTop, hsq s z (r * s) (z / r) ≤ D z)
    (hup : ∀ᶠ z in atTop, D z ≤ (64 * aa s z + 6 * om s * (3 + (aa s z ^ 2 + (1 + s ^ 2)) / 2))
          * Real.exp (-cexp s * z ^ 2)) :
    Tendsto (fun z => -Real.log (D z) / z ^ 2) atTop (𝓝 (cexp s)) := by
  have hw := one_lt_om hs
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith
  set α := (om s + 1) / s with hα
  have hα0 : 0 < α := by positivity
  -- lower side of `-log D / z²`
  set K := 64 * α + 6 * om s * (3 + (α ^ 2 + (1 + s ^ 2)) / 2) with hK
  have hK0 : 0 < K := by have := om_pos s; positivity
  have L1 : Tendsto (fun z : ℝ => cexp s - (Real.log K / z ^ 2 + 2 * (Real.log z / z ^ 2))) atTop
      (𝓝 (cexp s - (0 + 2 * 0))) :=
    tendsto_const_nhds.sub ((const_div_sq _).add (log_div_sq.const_mul 2))
  simp only [mul_zero, add_zero, sub_zero] at L1
  have hpos : ∀ᶠ z in atTop, 0 < D z := by
    filter_upwards [hlo, eventually_gt_atTop 0] with z h hz
    refine lt_of_lt_of_le ?_ h
    refine lt_of_lt_of_le ?_ (hsq_lower_core hs hz hr hr1)
    have := Pii_pos hs hz; positivity
  have hL : ∀ᶠ z in atTop, cexp s - (Real.log K / z ^ 2 + 2 * (Real.log z / z ^ 2)) ≤ -Real.log (D z) / z ^ 2 := by
    filter_upwards [hup, hpos, eventually_ge_atTop 1] with z h h0 hz
    have hz0 : 0 < z := by linarith
    have h1 : D z ≤ K * z ^ 2 * Real.exp (-cexp s * z ^ 2) := by
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      rw [aa_eq hs, ← hα]
      have h2 : z ≤ z ^ 2 := by nlinarith
      have h3 : 1 ≤ z ^ 2 := by nlinarith
      have h4 : 64 * (α * z) ≤ 64 * α * z ^ 2 := by nlinarith
      have h5 : 3 + ((α * z) ^ 2 + (1 + s ^ 2)) / 2 ≤ (3 + (α ^ 2 + (1 + s ^ 2)) / 2) * z ^ 2 := by
        nlinarith [sq_nonneg s]
      have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 6 * om s)
      rw [hK]; linarith
    have h2 := Real.log_le_log h0 h1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hK0.ne' (by positivity),
      Real.log_exp, Real.log_pow] at h2
    push_cast at h2
    rw [le_div_iff₀ (by positivity)]
    have e : (cexp s - (Real.log K / z ^ 2 + 2 * (Real.log z / z ^ 2))) * z ^ 2
        = cexp s * z ^ 2 - (Real.log K + 2 * Real.log z) := by field_simp
    rw [e]; linarith
  -- upper side
  have hmono : ∀ᶠ z in atTop, -Real.log (D z) / z ^ 2 ≤ -Real.log (hsq s z (r * s) (z / r)) / z ^ 2 := by
    filter_upwards [hlo, eventually_gt_atTop 0] with z h hz
    have h0 : 0 < hsq s z (r * s) (z / r) := by
      refine lt_of_lt_of_le ?_ (hsq_lower_core hs hz hr hr1)
      have := Pii_pos hs hz; positivity
    gcongr
  rcases le_total s (2 * √2) with hcase | hcase
  · rw [cexp_low hs hcase] at *
    set C := (1 - r ^ 2) ^ 2 / 32 * (4 * s ^ 2 * (√(2 * Real.pi))⁻¹) ^ 2 * Real.exp (-(12 + 6 * s ^ 2)) with hC
    have hC0 : 0 < C := by positivity
    have U : Tendsto (fun z : ℝ => 1 + (6 * (Real.log z / z ^ 2) - Real.log C / z ^ 2)) atTop
        (𝓝 (1 + (6 * 0 - 0))) :=
      tendsto_const_nhds.add ((log_div_sq.const_mul 6).sub (const_div_sq _))
    simp only [mul_zero, add_zero, sub_zero] at U
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' L1 U hL ?_
    filter_upwards [hmono, eventually_ge_atTop 1] with z hmz hz
    refine hmz.trans ?_
    have hz0 : 0 < z := by linarith
    have h1 : C * (z ^ 6)⁻¹ * Real.exp (-z ^ 2) ≤ hsq s z (r * s) (z / r) := by
      refine le_trans ?_ (hsq_lower_core hs hz0 hr hr1)
      have e1 : Real.exp (-z ^ 2 / 2) ^ 2 = Real.exp (-z ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : Pii s z ^ 2 = (4 * s ^ 2 * (√(2 * Real.pi))⁻¹) ^ 2 * (z ^ 6)⁻¹ * Real.exp (-z ^ 2) := by
        rw [← e1]; unfold Pii phi; field_simp
      have e3 : Real.exp (-(12 + 6 * s ^ 2)) ≤ Real.exp (-((12 + 6 * s ^ 2) / z ^ 2)) := by
        apply Real.exp_le_exp.2; apply neg_le_neg
        exact div_le_self (by positivity) (by nlinarith)
      rw [e2, hC]
      calc _ = (1 - r ^ 2) ^ 2 / 32 * ((4 * s ^ 2 * (√(2 * Real.pi))⁻¹) ^ 2 * (z ^ 6)⁻¹ * Real.exp (-z ^ 2))
            * Real.exp (-(12 + 6 * s ^ 2)) := by ring
        _ ≤ _ := by gcongr
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hC0.ne' (by positivity),
      Real.log_exp, Real.log_inv, Real.log_pow] at h2
    push_cast at h2
    rw [div_le_iff₀ (by positivity)]
    have e : (1 + (6 * (Real.log z / z ^ 2) - Real.log C / z ^ 2)) * z ^ 2
        = z ^ 2 + (6 * Real.log z - Real.log C) := by field_simp
    rw [e]; linarith
  · set C := (√(2 * Real.pi))⁻¹ with hC
    have hC0 : 0 < C := by positivity
    have hinv : Tendsto (fun z : ℝ => 2 / z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have U : Tendsto (fun z : ℝ => (α + 2 / z) ^ 2 / 2 - Real.log C / z ^ 2) atTop
        (𝓝 ((α + 0) ^ 2 / 2 - 0)) :=
      (((tendsto_const_nhds.add hinv).pow 2).div_const 2).sub (const_div_sq _)
    have hc : (α + 0) ^ 2 / 2 - 0 = cexp s := by
      have h1 := aa_sq (z := 1) hs
      rw [aa_eq hs, ← hα] at h1
      rw [cexp_high hs hcase]
      simp only [mul_one, one_pow] at h1
      rw [add_zero, sub_zero, h1]
    rw [hc] at U
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' L1 U hL ?_
    -- largeness conditions
    have c1 : ∀ᶠ z in atTop, 12 * om s ≤ Real.exp (s * z / om s) := by
      have : Tendsto (fun z : ℝ => Real.exp (s * z / om s)) atTop atTop :=
        Real.tendsto_exp_atTop.comp
          ((tendsto_id.const_mul_atTop hs).atTop_div_const (om_pos s))
      exact this.eventually_ge_atTop _
    have c2 : ∀ᶠ z in atTop, r * s * (aa s z + 2) - z / r ≤ om (r * s) * (z / r) := by
      set g := (om (r * s) + 1) / r - r * (om s + 1) with hg
      have hg0 : 0 < g := by
        rw [hg, sub_pos, lt_div_iff₀ hr]
        have h3 : r * om s ≤ om (r * s) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [mul_pow, om_sq]; nlinarith
        have h8 := om_pos (r * s)
        have h9 := mul_le_mul_of_nonneg_left h3 hr.le
        have h10 : r * om (r * s) ≤ om (r * s) := by nlinarith
        nlinarith
      filter_upwards [eventually_ge_atTop (2 * r * s / g)] with z hz
      rw [div_le_iff₀ hg0] at hz
      have h4 := s_mul_aa (z := z) hs
      have h5 : g * z = om (r * s) * (z / r) + z / r - r * ((om s + 1) * z) := by rw [hg]; ring
      have h6 : r * s * (aa s z + 2) = r * ((om s + 1) * z) + 2 * r * s := by rw [← h4]; ring
      rw [h6]; linarith
    filter_upwards [hmono, c1, c2, eventually_gt_atTop 0] with z hmz g1 g2 hz
    refine hmz.trans ?_
    have h1 := hsq_lower_tail hs hz hr g1 g2
    have h2 := Real.log_le_log (phi_pos _) h1
    unfold phi at h2
    rw [Real.log_mul hC0.ne' (Real.exp_pos _).ne', Real.log_exp, aa_eq hs, ← hα] at h2
    rw [div_le_iff₀ (by positivity)]
    have e : ((α + 2 / z) ^ 2 / 2 - Real.log C / z ^ 2) * z ^ 2
        = (α * z + 2) ^ 2 / 2 - Real.log C := by field_simp
    rw [e]; linarith

/-- The two marginal divergences are finite and sandwiched, for all large `z`. -/
theorem kl_sandwich (hs : 0 < s) (hz : 0 < z) (hz4 : Real.exp (-z ^ 2 / 2) ≤ 1 / 4) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    let UB := (64 * aa s z + 6 * om s * (3 + (aa s z ^ 2 + (1 + s ^ 2)) / 2)) * Real.exp (-cexp s * z ^ 2)
    (hsq s z (r * s) (z / r) ≤ (klDiv (stdLaw s z) (stdLaw (r * s) (z / r))).toReal ∧
      (klDiv (stdLaw s z) (stdLaw (r * s) (z / r))).toReal ≤ UB) ∧
    (hsq s z (r * s) (z / r) ≤ (klDiv (stdLaw (r * s) (z / r)) (stdLaw s z)).toReal ∧
      (klDiv (stdLaw (r * s) (z / r)) (stdLaw s z)).toReal ≤ UB) := by
  intro UB
  have hzr : 0 ≤ z / r := by positivity
  have hUB : 0 ≤ UB := by
    have := om_pos s; have := aa_nonneg (s := s) hz.le; positivity
  obtain ⟨u1, u2⟩ := kl_upper hs hz.le hz4 hr hr1
  have l1 := hsq_le_kl (s := s) (s' := r * s) hz.le hzr
  have l2 := hsq_le_kl (s := r * s) (s' := s) hzr hz.le
  rw [hsq_symm] at l2
  have f1 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top u1
  have f2 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top u2
  exact ⟨⟨(ENNReal.ofReal_le_iff_le_toReal f1).1 l1, ENNReal.toReal_le_of_le_ofReal hUB u1⟩,
    ⟨(ENNReal.ofReal_le_iff_le_toReal f2).1 l2, ENNReal.toReal_le_of_le_ofReal hUB u2⟩⟩

lemma ev_quarter : ∀ᶠ z : ℝ in atTop, Real.exp (-z ^ 2 / 2) ≤ 1 / 4 := by
  have h : Tendsto (fun z : ℝ => Real.exp (-z ^ 2 / 2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have : Tendsto (fun z : ℝ => z ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
    exact (tendsto_neg_atTop_atBot.comp this).congr fun z => by simp; ring
  exact h.eventually_le_const (by norm_num)

/-- **Exact exponent, normalized form**, for both divergences and `H²`. -/
theorem exponent_std (hs : 0 < s) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun z => -Real.log (klDiv (stdLaw s z) (stdLaw (r * s) (z / r))).toReal / z ^ 2) atTop (𝓝 (cexp s)) ∧
    Tendsto (fun z => -Real.log (klDiv (stdLaw (r * s) (z / r)) (stdLaw s z)).toReal / z ^ 2) atTop (𝓝 (cexp s)) ∧
    Tendsto (fun z => -Real.log (hsq s z (r * s) (z / r)) / z ^ 2) atTop (𝓝 (cexp s)) := by
  have h : ∀ᶠ z in atTop, (0 : ℝ) < z ∧ Real.exp (-z ^ 2 / 2) ≤ 1 / 4 :=
    (eventually_gt_atTop 0).and ev_quarter
  refine ⟨exponent_of_sandwich hs hr hr1 ?_ ?_, exponent_of_sandwich hs hr hr1 ?_ ?_,
    exponent_of_sandwich hs hr hr1 (Eventually.of_forall fun _ => le_rfl) ?_⟩
  · filter_upwards [h] with z hz; exact (kl_sandwich hs hz.1 hz.2 hr hr1.le).1.1
  · filter_upwards [h] with z hz; exact (kl_sandwich hs hz.1 hz.2 hr hr1.le).1.2
  · filter_upwards [h] with z hz; exact (kl_sandwich hs hz.1 hz.2 hr hr1.le).2.1
  · filter_upwards [h] with z hz; exact (kl_sandwich hs hz.1 hz.2 hr hr1.le).2.2
  · filter_upwards [h] with z hz
    have := (kl_sandwich hs hz.1 hz.2 hr hr1.le).1
    exact this.1.trans this.2

/-! ### The conditional divergence -/

lemma S_sq_diff (hs : 0 < s) (hz : 0 < z) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (u : ℝ) :
    (s * S z u - r * s * S (z / r) u) ^ 2 ≤ (s * S z u) ^ 2 ∧
    (s * S z u) ^ 2 - Real.exp (-((1 / r - 1) * z ^ 2 / 2)) *
        (s ^ 2 * (|S z u| ^ 2 * Real.exp (z / 2 * |S z u| - 0 * |S z u| ^ 2)))
      ≤ (s * S z u - r * s * S (z / r) u) ^ 2 := by
  have hzr : 0 < z / r := by positivity
  have hzz : z < z / r := by rw [lt_div_iff₀ hr]; nlinarith
  have hrs : r * s * (z / r) = s * z := by field_simp
  have hsS : (s * S z u) ^ 2 = (s * |S z u|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  set E := Real.exp (-((1 / r - 1) * z ^ 2 / 2)) *
        (s ^ 2 * (|S z u| ^ 2 * Real.exp (z / 2 * |S z u| - 0 * |S z u| ^ 2))) with hE
  have hE0 : 0 ≤ E := by positivity
  rcases le_or_gt |u| (z / r) with hu | hu
  · rw [V77Bridge.S_inside hu, mul_zero, sub_zero]
    exact ⟨le_rfl, by linarith⟩
  · have hzu : z < |u| := hzz.trans hu
    have hab : |S z u| = |u| - z := by rw [abs_S z u hz.le, max_eq_left (by linarith)]
    have hd : (s * S z u - r * s * S (z / r) u) ^ 2 = (s * (|u| - z) - r * s * (|u| - z / r)) ^ 2 := by
      rcases lt_abs.1 hzu with h | h
      · have h0 : 0 < u := by linarith
        rw [abs_of_pos h0] at hu ⊢
        rw [V77Bridge.S_above hz.le h, V77Bridge.S_above hzr.le hu]
      · have h0 : u < 0 := by linarith
        rw [abs_of_neg h0] at hu ⊢
        rw [V77Bridge.S_below hz.le (by linarith), V77Bridge.S_below hzr.le (by linarith)]; ring
    have h1 : 0 ≤ r * s * (|u| - z / r) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 ≤ s * (|u| - z) - r * s * (|u| - z / r) := by
      have : s * (|u| - z) - r * s * (|u| - z / r) = (1 - r) * s * |u| := by linear_combination hrs
      rw [this]; have : 0 < 1 - r := by linarith
      positivity
    refine ⟨?_, ?_⟩
    · rw [hd, hsS, hab]; exact pow_le_pow_left₀ h2 (by linarith) 2
    · refine le_trans ?_ (sq_nonneg _)
      rw [hsS]
      have h3 : (1 : ℝ) ≤ Real.exp (-((1 / r - 1) * z ^ 2 / 2)) * Real.exp (z / 2 * |S z u| - 0 * |S z u| ^ 2) := by
        rw [← Real.exp_add]; apply Real.one_le_exp
        rw [hab]
        have : (1 / r - 1) * z ≤ |u| - z := by
          have : (1 / r - 1) * z = z / r - z := by ring
          linarith
        nlinarith
      have h4 : 0 ≤ s ^ 2 * |S z u| ^ 2 := by positivity
      have h5 : E = s ^ 2 * |S z u| ^ 2 * (Real.exp (-((1 / r - 1) * z ^ 2 / 2)) * Real.exp (z / 2 * |S z u| - 0 * |S z u| ^ 2)) := by
        rw [hE]; ring
      rw [h5, mul_pow]; nlinarith

/-- Finite two-sided bound on `E (S₁ - S₂)²`. -/
theorem cond_sandwich (hs : 0 < s) (hz : 0 < z) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Pii s z * (Real.exp (-(6 / z ^ 2)) - 8 * Real.exp (-((1 / r - 1) * z ^ 2 / 2)))
      ≤ ∫ u, (s * S z u - r * s * S (z / r) u) ^ 2 ∂gam ∧
    ∫ u, (s * S z u - r * s * S (z / r) u) ^ 2 ∂gam ≤ Pii s z := by
  have hzr : 0 < z / r := by positivity
  have m1 := S_meas hz.le
  have m2 := S_meas hzr.le
  have hph := phi_pos z
  obtain ⟨b1, b2⟩ := excess_sandwich (s := s) hz
  have i1 : Integrable (fun u => (s * S z u) ^ 2) gam :=
    Integrable.of_integral_ne_zero (by
      have : 0 < Pii s z * Real.exp (-(6 / z ^ 2)) := by have := Pii_pos hs hz; positivity
      linarith)
  have i2 : Integrable (fun u => (s * S z u - r * s * S (z / r) u) ^ 2) gam := by
    refine i1.mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact (S_sq_diff hs hz hr hr1 u).1
  have hx := excess_int hz.le (z / 2) 0
  rw [show z - z / 2 = z / 2 by ring, zero_add] at hx
  have hz2 : 0 < z / 2 := by positivity
  have i3 : Integrable (fun u => |S z u| ^ 2 * Real.exp (z / 2 * |S z u| - 0 * |S z u| ^ 2)) gam :=
    Integrable.of_integral_ne_zero (by
      rw [hx]
      have := J_ge hz2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h0 : 0 < 2 / (z / 2) ^ 3 * Real.exp (-(12 * (1 / 2) / (z / 2) ^ 2)) := by positivity
      have : 0 < J (z / 2) (1 / 2) := by linarith
      positivity)
  refine ⟨?_, (integral_mono i2 i1 fun u => (S_sq_diff hs hz hr hr1 u).1).trans b2⟩
  have h := integral_mono (i1.sub ((i3.const_mul (s ^ 2)).const_mul (Real.exp (-((1 / r - 1) * z ^ 2 / 2))))) i2
    fun u => (S_sq_diff hs hz hr hr1 u).2
  rw [integral_sub' i1 ((i3.const_mul (s ^ 2)).const_mul _), integral_const_mul, integral_const_mul, hx] at h
  refine le_trans ?_ h
  have h1 : s ^ 2 * (2 * phi z * J (z / 2) (1 / 2)) ≤ 8 * Pii s z := by
    calc _ ≤ s ^ 2 * (2 * phi z * (2 / (z / 2) ^ 3)) := by
            have := J_le hz2 (by norm_num : (0 : ℝ) ≤ 1 / 2); gcongr
      _ = _ := by unfold Pii; field_simp; ring
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-((1 / r - 1) * z ^ 2 / 2))).le
  linarith

/-- The conditional KL in the original parameters: `Z` observed, `κ, σ, σ₁, σ₂, θ` as printed. -/
noncomputable def condKL (κ σ σ₁ σ₂ θ : ℝ) : ℝ :=
  V77Bridge.dKL gam κ (Real.toNNReal (σ ^ 2)) (fun _ => 0) (fun u => σ₁ * u) (fun u => σ₂ * u) θ

lemma condKL_eq {κ σ σ₁ σ₂ θ : ℝ} (hσ : 0 < σ) (h1 : 0 < σ₁) (h2 : 0 < σ₂) :
    condKL κ σ σ₁ σ₂ θ = 1 / 2 * ∫ u, (κ * σ₁ / σ * S (θ / σ₁) u
      - σ₂ / σ₁ * (κ * σ₁ / σ) * S (θ / σ₁ / (σ₂ / σ₁)) u) ^ 2 ∂gam := by
  have hv : Real.toNNReal (σ ^ 2) ≠ 0 := by simp; positivity
  unfold condKL V77Bridge.dKL
  simp_rw [V77Bridge.klDiv_gaussian _ _ hv, S_scale h1, S_scale h2]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have e : θ / σ₁ / (σ₂ / σ₁) = θ / σ₂ := by field_simp
  simp only [e, Real.coe_toNNReal _ (sq_nonneg σ)]
  field_simp; ring

lemma ratio_tendsto {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun z : ℝ => Real.exp (-(6 / z ^ 2)) - 8 * Real.exp (-((1 / r - 1) * z ^ 2 / 2))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun z : ℝ => Real.exp (-(6 / z ^ 2))) atTop (𝓝 (Real.exp (-0))) :=
    (Real.continuous_exp.tendsto _).comp (const_div_sq 6).neg
  have hd : 0 < 1 / r - 1 := by rw [sub_pos, lt_div_iff₀ hr]; linarith
  have h2 : Tendsto (fun z : ℝ => Real.exp (-((1 / r - 1) * z ^ 2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_pow_atTop two_ne_zero).const_mul_atTop hd).atTop_div_const (by norm_num))
  have := h1.sub (h2.const_mul 8)
  simpa using this

/-- **Conditional KL**: `d_KL^cond ~ 2 s² z⁻³ φ(z)`, `z = θ/σ₁`, `s = κσ₁/σ`. -/
theorem cond_kl_equiv {κ σ σ₁ σ₂ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (h2 : 0 < σ₂) (h12 : σ₂ < σ₁) :
    (fun θ => condKL κ σ σ₁ σ₂ θ) ~[atTop]
      fun θ => 2 * (κ * σ₁ / σ) ^ 2 * phi (θ / σ₁) / (θ / σ₁) ^ 3 := by
  have h1 : 0 < σ₁ := h2.trans h12
  have hs : 0 < κ * σ₁ / σ := by positivity
  have hr : 0 < σ₂ / σ₁ := by positivity
  have hr1 : σ₂ / σ₁ < 1 := (div_lt_one h1).2 h12
  have hz : Tendsto (fun θ : ℝ => θ / σ₁) atTop atTop := tendsto_id.atTop_div_const h1
  have hP : ∀ z, 2 * (κ * σ₁ / σ) ^ 2 * phi z / z ^ 3 = 1 / 2 * Pii (κ * σ₁ / σ) z := fun z => by
    unfold Pii; ring
  simp_rw [hP]
  refine isEquivalent_of_tendsto_one ?_
  have hlim := (ratio_tendsto hr hr1).comp hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [hz.eventually_gt_atTop 0] with θ hθ
    have := (cond_sandwich hs hθ hr hr1).1
    have p := Pii_pos hs hθ
    simp only [Pi.div_apply, Function.comp, condKL_eq hσ h1 h2]
    rw [le_div_iff₀ (by positivity)]; linarith
  · filter_upwards [hz.eventually_gt_atTop 0] with θ hθ
    have := (cond_sandwich hs hθ hr hr1).2
    have p := Pii_pos hs hθ
    simp only [Pi.div_apply, condKL_eq hσ h1 h2]
    rw [div_le_iff₀ (by positivity)]; linarith

/-- The conditional exponent is `1/2`. -/
theorem cond_kl_exponent {κ σ σ₁ σ₂ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (h2 : 0 < σ₂) (h12 : σ₂ < σ₁) :
    Tendsto (fun θ => -Real.log (condKL κ σ σ₁ σ₂ θ) / (θ / σ₁) ^ 2) atTop (𝓝 (1 / 2)) := by
  have h1 : 0 < σ₁ := h2.trans h12
  have hs : 0 < κ * σ₁ / σ := by positivity
  have hr : 0 < σ₂ / σ₁ := by positivity
  have hr1 : σ₂ / σ₁ < 1 := (div_lt_one h1).2 h12
  have hz : Tendsto (fun θ : ℝ => θ / σ₁) atTop atTop := tendsto_id.atTop_div_const h1
  set s := κ * σ₁ / σ with hsd
  set C := 2 * s ^ 2 * (√(2 * Real.pi))⁻¹ with hC
  have hC0 : 0 < C := by positivity
  -- lower and upper envelopes in `z`
  have T : ∀ c : ℝ, Tendsto (fun z : ℝ => 1 / 2 + (3 * (Real.log z / z ^ 2) - Real.log c / z ^ 2)) atTop (𝓝 (1 / 2)) := by
    intro c
    have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add ((log_div_sq.const_mul 3).sub (const_div_sq (Real.log c)))
    simpa using this
  have hlog : ∀ c z : ℝ, 0 < c → 0 < z → -Real.log (c * (z ^ 3)⁻¹ * Real.exp (-z ^ 2 / 2)) / z ^ 2
      = 1 / 2 + (3 * (Real.log z / z ^ 2) - Real.log c / z ^ 2) := by
    intro c z hc hz
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hc.ne' (by positivity),
      Real.log_exp, Real.log_inv, Real.log_pow]
    push_cast; field_simp; ring
  have hPe : ∀ z, 1 / 2 * Pii s z = C * (z ^ 3)⁻¹ * Real.exp (-z ^ 2 / 2) := fun z => by
    rw [hC]; unfold Pii phi; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((T C).comp hz) ((T (C / 2)).comp hz) ?_ ?_
  · filter_upwards [hz.eventually_gt_atTop 0,
      ((ratio_tendsto hr hr1).comp hz).eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)] with θ hθ h3
    obtain ⟨a1, a2⟩ := cond_sandwich hs hθ hr hr1
    have p := Pii_pos hs hθ
    simp only [Function.comp] at h3 ⊢
    rw [← hlog C _ hC0 hθ, ← hPe, condKL_eq hσ h1 h2]
    have : 0 < ∫ u, (s * S (θ / σ₁) u - σ₂ / σ₁ * s * S (θ / σ₁ / (σ₂ / σ₁)) u) ^ 2 ∂gam :=
      lt_of_lt_of_le (mul_pos p (by linarith)) a1
    gcongr
  · filter_upwards [hz.eventually_gt_atTop 0,
      ((ratio_tendsto hr hr1).comp hz).eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)] with θ hθ h3
    obtain ⟨a1, a2⟩ := cond_sandwich hs hθ hr hr1
    have p := Pii_pos hs hθ
    simp only [Function.comp] at h3 ⊢
    rw [← hlog (C / 2) _ (by positivity) hθ, condKL_eq hσ h1 h2]
    have e : C / 2 * ((θ / σ₁) ^ 3)⁻¹ * Real.exp (-(θ / σ₁) ^ 2 / 2) = 1 / 2 * (Pii s (θ / σ₁) * (1 / 2)) := by
      rw [show 1 / 2 * (Pii s (θ / σ₁) * (1 / 2)) = (1 / 2 * Pii s (θ / σ₁)) / 2 by ring, hPe]; ring
    rw [e]
    have : Pii s (θ / σ₁) * (1 / 2) ≤ ∫ u, (s * S (θ / σ₁) u - σ₂ / σ₁ * s * S (θ / σ₁ / (σ₂ / σ₁)) u) ^ 2 ∂gam :=
      le_trans (mul_le_mul_of_nonneg_left h3.le p.le) a1
    gcongr

/-- **`thm:marginal_kl_exact`, exponents and threshold.** `Y⁽ʲ⁾ = κ S_θ(σ_j Z) + σ ε`, `σ₁ > σ₂ > 0`, `θ → ∞`. -/
theorem marginal_kl_exponent {κ σ σ₁ σ₂ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (h2 : 0 < σ₂) (h12 : σ₂ < σ₁) :
    Tendsto (fun θ => -Real.log (klDiv (priceLaw κ σ θ σ₁) (priceLaw κ σ θ σ₂)).toReal / (θ / σ₁) ^ 2)
      atTop (𝓝 (cexp (κ * σ₁ / σ))) ∧
    Tendsto (fun θ => -Real.log (klDiv (priceLaw κ σ θ σ₂) (priceLaw κ σ θ σ₁)).toReal / (θ / σ₁) ^ 2)
      atTop (𝓝 (cexp (κ * σ₁ / σ))) ∧
    Tendsto (fun θ => -Real.log (condKL κ σ σ₁ σ₂ θ) / (θ / σ₁) ^ 2) atTop (𝓝 (1 / 2)) ∧
    1 / 2 < cexp (κ * σ₁ / σ) ∧
    (cexp (κ * σ₁ / σ) = 2 * (1 / 2) ↔ κ * σ₁ / σ ≤ 2 * √2) := by
  have h1 : 0 < σ₁ := h2.trans h12
  have hs : 0 < κ * σ₁ / σ := by positivity
  have hr : 0 < σ₂ / σ₁ := by positivity
  have hr1 : σ₂ / σ₁ < 1 := (div_lt_one h1).2 h12
  have hz : Tendsto (fun θ : ℝ => θ / σ₁) atTop atTop := tendsto_id.atTop_div_const h1
  obtain ⟨e1, e2, -⟩ := exponent_std hs hr hr1
  have es : σ₂ / σ₁ * (κ * σ₁ / σ) = κ * σ₂ / σ := by field_simp
  have ez : ∀ θ : ℝ, θ / σ₁ / (σ₂ / σ₁) = θ / σ₂ := fun θ => by field_simp
  refine ⟨(e1.comp hz).congr' ?_, (e2.comp hz).congr' ?_, cond_kl_exponent hκ hσ h2 h12,
    half_lt_cexp hs, by rw [mul_one_div_cancel two_ne_zero]; exact cexp_eq_one_iff hs⟩
  · filter_upwards [eventually_ge_atTop 0] with θ hθ
    simp only [Function.comp, es, ez]; rw [kl_price hσ h1 h2 hθ]
  · filter_upwards [eventually_ge_atTop 0] with θ hθ
    simp only [Function.comp, es, ez]; rw [kl_price hσ h2 h1 hθ]

/-! ### Sharp constant, `s < 2√2` -/

/-- Symmetrized likelihood ratio (Lemma `lem:kl_h`, first formula). -/
lemma lik_cosh (hz : 0 ≤ z) (y : ℝ) :
    Integrable (fun u => Real.exp (-(s * S z u) ^ 2 / 2) * Real.cosh (s * S z u * y)) gam ∧
    lik s z y = ∫ u, Real.exp (-(s * S z u) ^ 2 / 2) * Real.cosh (s * S z u * y) ∂gam := by
  have h1 := lik_integrable (s := s) hz y
  have h2 := lik_integrable (s := s) hz (-y)
  have hodd : ∀ u, S z (-u) = -S z u := fun u => by
    rw [V77Bridge.S_eq hz, V77Bridge.S_eq hz]; simp
  have hneg : gam.map (fun x => -x) = gam := by rw [gaussianReal_map_neg]; simp
  have hm := S_meas hz
  have h3 : ∫ u, Real.exp (s * S z u * (-y) - (s * S z u) ^ 2 / 2) ∂gam = lik s z y := by
    unfold lik
    conv_rhs => rw [← hneg]
    rw [integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [hodd]; congr 1; ring
  have e : ∀ u, Real.exp (-(s * S z u) ^ 2 / 2) * Real.cosh (s * S z u * y)
      = 1 / 2 * (Real.exp (s * S z u * y - (s * S z u) ^ 2 / 2) + Real.exp (s * S z u * (-y) - (s * S z u) ^ 2 / 2)) := by
    intro u
    rw [Real.cosh_eq, show s * S z u * y - (s * S z u) ^ 2 / 2 = -(s * S z u) ^ 2 / 2 + s * S z u * y by ring,
      show s * S z u * (-y) - (s * S z u) ^ 2 / 2 = -(s * S z u) ^ 2 / 2 + -(s * S z u * y) by ring,
      Real.exp_add, Real.exp_add]
    ring
  simp_rw [e]
  refine ⟨(h1.add h2).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add h1 h2, h3]
  unfold lik; ring

lemma cosh_rem (w : ℝ) : Real.cosh w ≤ 1 + w ^ 2 / 2 + w ^ 4 * Real.exp |w| := by
  have h : ∀ w : ℝ, |Real.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)| ≤ w ^ 4 * Real.exp |w| := by
    intro w
    have h1 := Complex.norm_exp_sub_sum_le_norm_mul_exp (w : ℂ) 4
    have h2 : Complex.exp (w : ℂ) - ∑ m ∈ Finset.range 4, (w : ℂ) ^ m / (m.factorial : ℂ)
        = ((Real.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6) : ℝ) : ℂ) := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have : |w| ^ 4 = w ^ 4 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    rwa [this] at h1
  have a := (abs_le.1 (h w)).2
  have b := (abs_le.1 (h (-w))).2
  rw [abs_neg, show (-w) ^ 4 = w ^ 4 by ring] at b
  rw [Real.cosh_eq]; nlinarith

lemma cosh_ge (w : ℝ) : 1 + w ^ 2 / 2 ≤ Real.cosh w := by
  have h1 := Real.cosh_sq (w / 2)
  have h2 : Real.cosh w = 2 * Real.sinh (w / 2) ^ 2 + 1 := by
    have := Real.cosh_two_mul (w / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, h1] at this; linarith
  have h3 : (w / 2) ^ 2 ≤ Real.sinh (w / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (Real.sinh (w / 2))]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  rw [h2]; nlinarith

/-- Second-order expansion of the symmetrized integrand with an explicit remainder. -/
lemma core_expand (x y : ℝ) :
    |Real.exp (-x ^ 2 / 2) * Real.cosh (x * y) - 1 - x ^ 2 * ((y ^ 2 - 1) / 2)|
      ≤ x ^ 4 * ((1 + y ^ 2 + y ^ 4) * Real.exp (|x| * |y|)) := by
  set A := Real.exp (-x ^ 2 / 2) with hA
  have a1 : 1 - x ^ 2 / 2 ≤ A := by have := Real.add_one_le_exp (-x ^ 2 / 2); linarith
  have a2 : A ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  have a0 : 0 < A := Real.exp_pos _
  have a3 : A ≤ 1 - x ^ 2 / 2 + x ^ 4 / 4 := by
    -- `e^{-t} ≤ 1/(1+t) ≤ 1 - t + t²`
    have h1 := Real.add_one_le_exp (x ^ 2 / 2)
    have h2 : A * Real.exp (x ^ 2 / 2) = 1 := by rw [hA, ← Real.exp_add]; ring_nf; simp
    have h3 : A * (x ^ 2 / 2 + 1) ≤ 1 := (mul_le_mul_of_nonneg_left h1 a0.le).trans_eq h2
    have h4 : 0 < x ^ 2 / 2 + 1 := by positivity
    have h5 : 1 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 4) * (x ^ 2 / 2 + 1) := by nlinarith [pow_nonneg (sq_nonneg x) 3]
    exact le_of_mul_le_mul_right (h3.trans h5) h4
  have b1 := cosh_ge (x * y)
  have b2 := cosh_rem (x * y)
  rw [abs_mul] at b2
  set B := Real.cosh (x * y)
  set E := Real.exp (|x| * |y|)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hx4 : 0 ≤ x ^ 4 := by positivity
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have hy4 : 0 ≤ y ^ 4 := by positivity
  have k1 : x ^ 4 * (1 + y ^ 2) ≤ x ^ 4 * (1 + y ^ 2) * E := le_mul_of_one_le_right (by positivity) hE
  have k2 : 0 ≤ x ^ 4 * y ^ 4 * E := by positivity
  have k0 : x ^ 4 * ((1 + y ^ 2 + y ^ 4) * E) = x ^ 4 * (1 + y ^ 2) * E + x ^ 4 * y ^ 4 * E := by ring
  have hw : (x * y) ^ 2 = x ^ 2 * y ^ 2 := mul_pow _ _ _
  have hw4 : (x * y) ^ 4 = x ^ 4 * y ^ 4 := mul_pow _ _ _
  rw [hw] at b1; rw [hw, hw4] at b2
  have hxy : 0 ≤ x ^ 2 * y ^ 2 := by positivity
  rw [k0, abs_le]
  constructor
  · have h1 : A * (1 + x ^ 2 * y ^ 2 / 2) ≤ A * B := mul_le_mul_of_nonneg_left b1 a0.le
    have h2 : (1 - x ^ 2 / 2) * (1 + x ^ 2 * y ^ 2 / 2) ≤ A * (1 + x ^ 2 * y ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right a1 (by positivity)
    nlinarith [mul_nonneg hx4 hy2]
  · have h1 : A * B ≤ A * (1 + x ^ 2 * y ^ 2 / 2 + x ^ 4 * y ^ 4 * E) := mul_le_mul_of_nonneg_left b2 a0.le
    have h2 : A * (x ^ 2 * y ^ 2 / 2 + x ^ 4 * y ^ 4 * E) ≤ 1 * (x ^ 2 * y ^ 2 / 2 + x ^ 4 * y ^ 4 * E) :=
      mul_le_mul_of_nonneg_right a2 (by positivity)
    nlinarith [mul_nonneg hx4 hy2]

lemma abs_sS (hs : 0 ≤ s) (u : ℝ) : |s * S z u| = s * |S z u| := by rw [abs_mul, abs_of_nonneg hs]

lemma excess_integrable (hz : 0 < z) {b : ℝ} (hb : b < z) :
    Integrable (fun u => |S z u| ^ 2 * Real.exp (b * |S z u|)) gam ∧
    ∫ u, |S z u| ^ 2 * Real.exp (b * |S z u|) ∂gam ≤ 4 * phi z / (z - b) ^ 3 := by
  have hx := excess_int hz.le b 0
  simp only [zero_mul, sub_zero, zero_add] at hx
  have hzb : 0 < z - b := by linarith
  have hph := phi_pos z
  have h1 := J_ge hzb (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h2 := J_le hzb (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h0 : 0 < 2 / (z - b) ^ 3 * Real.exp (-(12 * (1 / 2) / (z - b) ^ 2)) := by positivity
  refine ⟨Integrable.of_integral_ne_zero (by rw [hx]; have : 0 < J (z - b) (1 / 2) := by linarith
                                             positivity), ?_⟩
  rw [hx]
  calc _ ≤ 2 * phi z * (2 / (z - b) ^ 3) := by gcongr
    _ = _ := by ring

/-- **Region I bound**: `|h(y)| ≤ (1/2 + 4y²) Π` when `s|y| ≤ z/2`. -/
lemma lik_core_bound (hs : 0 < s) (hz : 0 < z) {y : ℝ} (hy : s * |y| ≤ z / 2) :
    |lik s z y - 1| ≤ (1 / 2 + 4 * y ^ 2) * Pii s z := by
  obtain ⟨ic, ec⟩ := lik_cosh (s := s) hz.le y
  have hph := phi_pos z
  have hP := Pii_pos hs hz
  obtain ⟨i2, b2⟩ := excess_integrable hz (b := s * |y|) (by linarith)
  have hsub : Integrable (fun u => Real.exp (-(s * S z u) ^ 2 / 2) * Real.cosh (s * S z u * y) - 1) gam :=
    ic.sub (integrable_const _)
  have e1 : lik s z y - 1 = ∫ u, (Real.exp (-(s * S z u) ^ 2 / 2) * Real.cosh (s * S z u * y) - 1) ∂gam := by
    rw [integral_sub ic (integrable_const _), ← ec]; simp
  have i0 : Integrable (fun u => (s * S z u) ^ 2) gam := by
    refine ((excess_integrable hz (b := 0) hz).1.const_mul (s ^ 2)).congr (ae_of_all _ fun u => ?_)
    simp [mul_pow]
  rw [e1, abs_le]
  constructor
  · have hpt : ∀ u, -(1 / 2) * (s * S z u) ^ 2 ≤ Real.exp (-(s * S z u) ^ 2 / 2) * Real.cosh (s * S z u * y) - 1 := by
      intro u
      have h1 := Real.add_one_le_exp (-(s * S z u) ^ 2 / 2)
      have h2 := mul_le_mul_of_nonneg_left (Real.one_le_cosh (s * S z u * y)) (Real.exp_pos (-(s * S z u) ^ 2 / 2)).le
      linarith
    have h3 := integral_mono (i0.const_mul _) hsub hpt
    rw [integral_const_mul] at h3
    have := (excess_sandwich (s := s) hz).2
    nlinarith [mul_nonneg (sq_nonneg y) hP.le]
  · have hpt : ∀ u, Real.exp (-(s * S z u) ^ 2 / 2) * Real.cosh (s * S z u * y) - 1
        ≤ s ^ 2 * y ^ 2 / 2 * (|S z u| ^ 2 * Real.exp (s * |y| * |S z u|)) := by
      intro u
      have h1 : Real.exp (-(s * S z u) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (s * S z u)])
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.cosh_pos (s * S z u * y)).le
      -- cosh w - 1 ≤ w²/2 e^{|w|}
      have h3 : Real.cosh (s * S z u * y) - 1 ≤ (s * S z u * y) ^ 2 / 2 * Real.exp |s * S z u * y| := by
        set w := s * S z u * y
        have g1 : Real.cosh w - 1 = 2 * Real.sinh (|w| / 2) ^ 2 := by
          have h1 := Real.cosh_sq (|w| / 2)
          have := Real.cosh_two_mul (|w| / 2)
          rw [mul_div_cancel₀ _ two_ne_zero, h1, Real.cosh_abs] at this; linarith
        have g2 : Real.sinh (|w| / 2) ≤ |w| / 2 * Real.exp (|w| / 2) := by
          rw [Real.sinh_eq]
          have h4 := Real.add_one_le_exp (-|w|)
          have h5 : Real.exp (-(|w| / 2)) = Real.exp (|w| / 2) * Real.exp (-|w|) := by rw [← Real.exp_add]; ring_nf
          rw [h5]; nlinarith [Real.exp_pos (|w| / 2)]
        have g3 : 0 ≤ Real.sinh (|w| / 2) := Real.sinh_nonneg_iff.2 (by positivity)
        have g4 := pow_le_pow_left₀ g3 g2 2
        have g5 : Real.exp (|w| / 2) ^ 2 = Real.exp |w| := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [mul_pow, g5, div_pow, sq_abs] at g4
        rw [g1]; linarith
      have h4 : |s * S z u * y| = s * |y| * |S z u| := by rw [abs_mul, abs_sS hs.le]; ring
      rw [h4] at h3
      have h5 : (s * S z u * y) ^ 2 = s ^ 2 * y ^ 2 * |S z u| ^ 2 := by rw [sq_abs]; ring
      rw [h5] at h3
      linarith
    have h3 := integral_mono hsub (i2.const_mul _) hpt
    rw [integral_const_mul] at h3
    refine h3.trans ?_
    have hzb : z / 2 ≤ z - s * |y| := by linarith
    have h4 : 4 * phi z / (z - s * |y|) ^ 3 ≤ 4 * phi z / (z / 2) ^ 3 := by gcongr
    have h5 : s ^ 2 * y ^ 2 / 2 * (4 * phi z / (z / 2) ^ 3) = 4 * y ^ 2 * Pii s z := by
      unfold Pii; field_simp; ring
    have h6 := mul_le_mul_of_nonneg_left (b2.trans h4) (by positivity : 0 ≤ s ^ 2 * y ^ 2 / 2)
    rw [h5] at h6
    nlinarith

/-- **Pointwise limit** `h₁(y)/Π → (y²-1)/2`. -/
lemma lik_core_tendsto (hs : 0 < s) (y : ℝ) :
    Tendsto (fun z => (lik s z y - 1) / Pii s z) atTop (𝓝 ((y ^ 2 - 1) / 2)) := by
  set ℓ := (y ^ 2 - 1) / 2 with hℓ
  set K := s ^ 2 * 32 * 64 * (1 + y ^ 2 + y ^ 4) with hK
  -- quantitative version
  have quant : ∀ᶠ z in atTop, |(lik s z y - 1) / Pii s z - ℓ| ≤ |ℓ| * (1 - Real.exp (-(6 / z ^ 2))) + K / z ^ 2 := by
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (4 * (s * |y|))] with z hz hzy
    obtain ⟨ic, ec⟩ := lik_cosh (s := s) hz.le y
    have hph := phi_pos z
    have hP := Pii_pos hs hz
    obtain ⟨m1, m2⟩ := excess_sandwich (s := s) hz
    set m := ∫ u, (s * S z u) ^ 2 ∂gam with hm
    have i0 : Integrable (fun u => (s * S z u) ^ 2) gam := by
      refine ((excess_integrable hz (b := 0) hz).1.const_mul (s ^ 2)).congr (ae_of_all _ fun u => ?_)
      simp [mul_pow]
    obtain ⟨i2, b2⟩ := excess_integrable hz (b := z / 2) (by linarith)
    have hsub : Integrable (fun u => Real.exp (-(s * S z u) ^ 2 / 2) * Real.cosh (s * S z u * y) - 1) gam :=
      ic.sub (integrable_const _)
    have e1 : lik s z y - 1 - ℓ * m
        = ∫ u, (Real.exp (-(s * S z u) ^ 2 / 2) * Real.cosh (s * S z u * y) - 1 - (s * S z u) ^ 2 * ℓ) ∂gam := by
      rw [integral_sub hsub (i0.mul_const _), integral_sub ic (integrable_const _), ← ec, integral_mul_const]
      simp; ring
    have hpt : ∀ u, ‖Real.exp (-(s * S z u) ^ 2 / 2) * Real.cosh (s * S z u * y) - 1 - (s * S z u) ^ 2 * ℓ‖
        ≤ s ^ 4 * (1 + y ^ 2 + y ^ 4) * (32 / z ^ 2) * (|S z u| ^ 2 * Real.exp (z / 2 * |S z u|)) := by
      intro u
      rw [Real.norm_eq_abs]
      refine (core_expand (s * S z u) y).trans ?_
      set t := |S z u| with ht
      have ht0 : 0 ≤ t := abs_nonneg _
      have h1 : (s * S z u) ^ 4 = s ^ 4 * (t ^ 2 * t ^ 2) := by
        rw [mul_pow, ht, sq_abs]; ring
      have h2 : t ^ 2 ≤ 32 / z ^ 2 * Real.exp (z / 4 * t) := by
        have h3 := Real.quadratic_le_exp_of_nonneg (x := z / 4 * t) (by positivity)
        have h4 : (z / 4 * t) ^ 2 / 2 ≤ Real.exp (z / 4 * t) := by
          have : 0 ≤ z / 4 * t := by positivity
          linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
      have h5 : Real.exp (|s * S z u| * |y|) ≤ Real.exp (z / 4 * t) := by
        apply Real.exp_le_exp.2; rw [abs_sS hs.le]; nlinarith
      have h6 : Real.exp (z / 4 * t) * Real.exp (z / 4 * t) = Real.exp (z / 2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]
      calc _ ≤ s ^ 4 * (t ^ 2 * (32 / z ^ 2 * Real.exp (z / 4 * t))) * ((1 + y ^ 2 + y ^ 4) * Real.exp (z / 4 * t)) := by
            gcongr
        _ = s ^ 4 * (1 + y ^ 2 + y ^ 4) * (32 / z ^ 2) * (t ^ 2 * (Real.exp (z / 4 * t) * Real.exp (z / 4 * t))) := by ring
        _ = _ := by rw [h6]
    have h7 : |lik s z y - 1 - ℓ * m| ≤ K / z ^ 2 * Pii s z := by
      rw [e1, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (i2.const_mul _) (ae_of_all _ hpt)).trans ?_
      rw [integral_const_mul]
      have h8 : 4 * phi z / (z - z / 2) ^ 3 = 32 * phi z / z ^ 3 := by field_simp; ring
      rw [h8] at b2
      calc _ ≤ s ^ 4 * (1 + y ^ 2 + y ^ 4) * (32 / z ^ 2) * (32 * phi z / z ^ 3) := by gcongr
        _ ≤ _ := by
          have h9 : 0 ≤ s ^ 4 * (1 + y ^ 2 + y ^ 4) * phi z / z ^ 5 := by positivity
          have h10 : s ^ 4 * (1 + y ^ 2 + y ^ 4) * (32 / z ^ 2) * (32 * phi z / z ^ 3)
              = 1024 * (s ^ 4 * (1 + y ^ 2 + y ^ 4) * phi z / z ^ 5) := by field_simp; ring
          have h11 : K / z ^ 2 * Pii s z = 8192 * (s ^ 4 * (1 + y ^ 2 + y ^ 4) * phi z / z ^ 5) := by
            rw [hK]; unfold Pii; field_simp; ring
          rw [h10, h11]; linarith
    have h12 : |ℓ * m - ℓ * Pii s z| ≤ |ℓ| * (1 - Real.exp (-(6 / z ^ 2))) * Pii s z := by
      rw [← mul_sub, abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]; constructor <;> nlinarith
    have h13 : (lik s z y - 1) / Pii s z - ℓ = ((lik s z y - 1 - ℓ * m) + (ℓ * m - ℓ * Pii s z)) / Pii s z := by
      field_simp; ring
    rw [h13, abs_div, abs_of_pos hP, div_le_iff₀ hP]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hlim : Tendsto (fun z : ℝ => |ℓ| * (1 - Real.exp (-(6 / z ^ 2))) + K / z ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => Real.exp (-(6 / z ^ 2))) atTop (𝓝 (Real.exp (-0))) :=
      (Real.continuous_exp.tendsto _).comp (const_div_sq 6).neg
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).const_mul |ℓ| |>.add (const_div_sq K)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) quant hlim

lemma Pii_tendsto (hs : 0 < s) : Tendsto (Pii s) atTop (𝓝 0) := by
  have h1 : Tendsto (fun z : ℝ => 4 * s ^ 2 * (√(2 * Real.pi))⁻¹ / z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_gt_atTop 0] with z hz using (Pii_pos hs hz).le
  · filter_upwards [eventually_ge_atTop 1] with z hz
    have hz0 : 0 < z := by linarith
    unfold Pii phi
    have h2 : Real.exp (-z ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h3 : z ≤ z ^ 3 := by nlinarith [mul_pos hz0 hz0]
    have h4 : 0 ≤ 4 * s ^ 2 * (√(2 * Real.pi))⁻¹ := by positivity
    calc _ = 4 * s ^ 2 * (√(2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) / z ^ 3 := by ring
      _ ≤ 4 * s ^ 2 * (√(2 * Real.pi))⁻¹ * 1 / z := by gcongr
      _ = _ := by ring

/-- `Π₂/Π → 0`. -/
lemma Pii_ratio (hs : 0 < s) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun z => Pii (r * s) (z / r) / Pii s z) atTop (𝓝 0) := by
  have hd : 0 < (1 / r ^ 2 - 1) / 2 := by
    have : 1 < 1 / r ^ 2 := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  have h1 : Tendsto (fun z : ℝ => r ^ 5 * Real.exp (-((1 / r ^ 2 - 1) / 2 * z ^ 2))) atTop (𝓝 (r ^ 5 * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hd)).const_mul _
  rw [mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  have e : Real.exp (-(z / r) ^ 2 / 2) = Real.exp (-((1 / r ^ 2 - 1) / 2 * z ^ 2)) * Real.exp (-z ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  unfold Pii phi
  rw [e]
  have := (Real.exp_pos (-z ^ 2 / 2)).ne'
  field_simp

lemma lik2_core_tendsto (hs : 0 < s) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (y : ℝ) :
    Tendsto (fun z => (lik (r * s) (z / r) y - 1) / Pii s z) atTop (𝓝 0) := by
  have hrs : 0 < r * s := by positivity
  have h1 := (Pii_ratio hs hr hr1).const_mul (1 / 2 + 4 * y ^ 2)
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (r * (2 * (r * s * |y|)))] with z hz hzy
  have hzr : 0 < z / r := by positivity
  have h2 : r * s * |y| ≤ z / r / 2 := by
    have : 2 * (r * s * |y|) ≤ z / r := by rw [le_div_iff₀ hr]; linarith
    linarith
  have h3 := lik_core_bound hrs hzr h2
  have hP := Pii_pos hs hz
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hP, div_le_iff₀ hP]
  refine h3.trans (le_of_eq ?_)
  field_simp

lemma chord_quad {k t0 d D m X Y : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) (h1 : m ≤ X) (hX : X ≤ Y) (ht : 0 ≤ t0)
    (h2 : m ≤ Y + D * (t0 + k * D)) : m ≤ Y + d * (t0 + k * d) := by
  by_cases hk0 : 0 ≤ t0 + k * d
  · have := mul_nonneg hd hk0; linarith
  · push Not at hk0
    have hkn : k < 0 := by by_contra h; push Not at h; nlinarith [mul_nonneg h hd]
    have h5 : t0 + k * D ≤ t0 + k * d := by nlinarith
    have h6 : D * (t0 + k * D) ≤ D * (t0 + k * d) := mul_le_mul_of_nonneg_left h5 (hd.trans hdD)
    have h7 : D * (t0 + k * d) ≤ d * (t0 + k * d) := mul_le_mul_of_nonpos_right hdD hk0.le
    linarith

/-- Outside `|y| < z/(2s)` the exponent is strictly better than `1` when `s < 2√2` (regions II and III). -/
lemma outside_exponent (hs : 0 < s) (h : s < 2 * √2) : ∃ c : ℝ, 1 < c ∧ ∀ z : ℝ, 0 ≤ z →
    c * z ^ 2 ≤ aa s z ^ 2 / 2 ∧ ∀ y, z / (2 * s) ≤ |y| → |y| ≤ aa s z → 2 * Lam s z y ≤ y ^ 2 / 2 - c * z ^ 2 := by
  have hw := one_lt_om hs
  have hw2 := om_sq s
  set c' := (om s + 1) / (2 * (om s - 1)) with hc'
  have hc1 : 1 < c' := by
    rw [hc', lt_div_iff₀ (by linarith)]
    have h3 : om s < 3 := by
      refine lt_of_le_of_ne ((om_le_three hs).2 h.le) fun he => ?_
      rw [he] at hw2
      have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  refine ⟨min c' (1 + 1 / (8 * s ^ 2)), lt_min hc1 (by have : 0 < 1 / (8 * s ^ 2) := by positivity
                                                       linarith), fun z hz => ⟨?_, fun y hy1 hy2 => ?_⟩⟩
  · rw [aa_sq hs]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg z)
  set c := min c' (1 + 1 / (8 * s ^ 2)) with hc
  have hz2 := sq_nonneg z
  have c1 : c * z ^ 2 ≤ c' * z ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) hz2
  have c2 : c * z ^ 2 ≤ (1 + 1 / (8 * s ^ 2)) * z ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) hz2
  have hsa := s_mul_aa (z := z) hs
  have hA := aa_sq (z := z) hs
  rw [← hc'] at hA
  rw [← sq_abs y]
  set t := |y| with ht
  have ht0 : 0 ≤ t := abs_nonneg y
  unfold Lam
  rw [← ht]
  rcases le_total (s * t) z with hc | hc
  · rw [max_eq_right (by linarith)]
    have h1 : (z / (2 * s)) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) hy1 2
    have h2 : (1 + 1 / (8 * s ^ 2)) * z ^ 2 = z ^ 2 + (z / (2 * s)) ^ 2 / 2 := by field_simp; ring
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
    linarith
  · rw [max_eq_left (by linarith)]
    set t0 := z / s with ht0'
    have hst0 : s * t0 = z := by rw [ht0']; field_simp
    set k := 1 / 2 - s ^ 2 / (1 + s ^ 2) with hk
    have h1s : 0 < 1 + s ^ 2 := by positivity
    have hH : ∀ x, x ^ 2 / 2 + z ^ 2 - (s * x - z) ^ 2 / (1 + s ^ 2)
        = z ^ 2 + t0 ^ 2 / 2 + (x - t0) * (t0 + k * (x - t0)) := by
      intro x; rw [hk, ← hst0]; field_simp; ring
    have hHa : aa s z ^ 2 / 2 + z ^ 2 - (s * aa s z - z) ^ 2 / (1 + s ^ 2) = aa s z ^ 2 / 2 := by
      rw [hsa, ← hw2]; have := om_pos s; field_simp; ring
    have e0 : 2 * (-z ^ 2 / 2 + (s * t - z) ^ 2 / (2 * (1 + s ^ 2)))
        = t ^ 2 / 2 - (t ^ 2 / 2 + z ^ 2 - (s * t - z) ^ 2 / (1 + s ^ 2)) := by field_simp; ring
    rw [e0, hH]
    rw [hH] at hHa
    have hd : 0 ≤ t - t0 := by rw [sub_nonneg, ht0', div_le_iff₀ hs]; linarith
    have hdD : t - t0 ≤ aa s z - t0 := by linarith
    have ht00 : 0 ≤ t0 := by positivity
    have h8 : (1 + 1 / (8 * s ^ 2)) * z ^ 2 ≤ z ^ 2 + t0 ^ 2 / 2 := by
      have : (1 + 1 / (8 * s ^ 2)) * z ^ 2 = z ^ 2 + t0 ^ 2 / 8 := by rw [ht0']; field_simp
      rw [this]; nlinarith [sq_nonneg t0]
    have goal := chord_quad (k := k) hd hdD c2 h8 ht00 (by rw [hHa, hA]; exact c1)
    linarith only [goal]

lemma klFun_taylor {x : ℝ} (hx : |x| ≤ 1 / 2) : |klFun (1 + x) - x ^ 2 / 2| ≤ 4 * |x| ^ 3 := by
  have h1 := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, sub_neg_eq_add] at h1
  norm_num at h1
  have h0 : 0 ≤ |x| := abs_nonneg x
  have h2 : |x| ^ 3 / (1 - |x|) ≤ 2 * |x| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg h0 3]
  have h3 := h1.trans h2
  have e : klFun (1 + x) - x ^ 2 / 2 = (1 + x) * (-x + x ^ 2 / 2 + Real.log (1 + x)) - x ^ 3 / 2 := by
    rw [klFun_apply]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_div, abs_pow]
  have h4 : |1 + x| ≤ 3 / 2 := by rw [abs_le] at hx ⊢; constructor <;> linarith
  have h5 := mul_le_mul h4 h3 (abs_nonneg _) (by norm_num)
  norm_num at h5 ⊢; nlinarith [pow_nonneg h0 3]

lemma klFun_quad : Tendsto (fun x => klFun (1 + x) - x ^ 2 / 2) (𝓝 0) (𝓝 0) ∧
    ∀ {ι : Type} {l : Filter ι} {ρ P : ι → ℝ} {m : ℝ}, Tendsto ρ l (𝓝 0) → (∀ᶠ i in l, 0 < P i) →
      Tendsto (fun i => ρ i / P i) l (𝓝 m) → Tendsto (fun i => klFun (1 + ρ i) / P i ^ 2) l (𝓝 (m ^ 2 / 2)) := by
  refine ⟨?_, fun {ι l ρ P m} h1 h2 h3 => ?_⟩
  · have : Continuous fun x : ℝ => klFun (1 + x) - x ^ 2 / 2 := by
      have := continuous_klFun; fun_prop
    have h := this.tendsto 0
    simpa [klFun_one] using h
  · have hsm : ∀ᶠ i in l, |ρ i| ≤ 1 / 2 := by
      have := h1.abs; rw [abs_zero] at this
      exact this.eventually_le_const (by norm_num)
    have herr : Tendsto (fun i => klFun (1 + ρ i) / P i ^ 2 - (ρ i / P i) ^ 2 / 2) l (𝓝 0) := by
      have hb : Tendsto (fun i => 4 * |ρ i| * (ρ i / P i) ^ 2) l (𝓝 (4 * |0| * m ^ 2)) :=
        ((h1.abs).const_mul 4).mul (h3.pow 2)
      simp only [abs_zero, mul_zero, zero_mul] at hb
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [hsm, h2] with i hi hP
      have h4 := klFun_taylor hi
      have e : klFun (1 + ρ i) / P i ^ 2 - (ρ i / P i) ^ 2 / 2 = (klFun (1 + ρ i) - ρ i ^ 2 / 2) / P i ^ 2 := by
        field_simp
      rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < P i ^ 2), div_le_iff₀ (by positivity)]
      refine h4.trans (le_of_eq ?_)
      have : |ρ i| ^ 3 = |ρ i| * ρ i ^ 2 := by rw [pow_succ, sq_abs]; ring
      rw [this]; field_simp
    have := herr.add ((h3.pow 2).div_const 2)
    rw [zero_add] at this
    exact this.congr fun i => by ring

lemma gam_four : Integrable (fun y : ℝ => (1 / 2 + 4 * y ^ 2) ^ 2) gam ∧
    ∫ y : ℝ, (y ^ 2 - 1) ^ 2 ∂gam = 2 := by
  have h4 : Integrable (fun y : ℝ => y ^ 4) gam := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (p := 4) (by norm_num)
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [id, Real.norm_eq_abs]
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
  have h2 : Integrable (fun y : ℝ => y ^ 2) gam := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have e2 : ∫ y : ℝ, y ^ 2 ∂gam = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at h
    simpa using h
  have e4 : ∫ y : ℝ, y ^ 4 ∂gam = 3 := by
    rw [integral_gam]
    have g : ∀ x : ℝ, phi x * x ^ 4 = (fun x : ℝ => (√(2 * Real.pi))⁻¹ * (x ^ (4 : ℝ) * Real.exp (-(1 / 2) * x ^ (2 : ℝ)))) |x| := by
      intro x
      have a1 : |x| ^ (4 : ℝ) = x ^ 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
      have a2 : |x| ^ (2 : ℝ) = x ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      simp only [a1, a2, phi]
      rw [show -(1 / 2) * x ^ 2 = -x ^ 2 / 2 by ring]; ring
    simp_rw [g]
    rw [integral_comp_abs (f := fun x : ℝ => (√(2 * Real.pi))⁻¹ * (x ^ (4 : ℝ) * Real.exp (-(1 / 2) * x ^ (2 : ℝ)))),
      integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)]
    have G : Real.Gamma ((4 + 1) / 2) = 3 / 4 * √Real.pi := by
      rw [show ((4 : ℝ) + 1) / 2 = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    rw [G]
    have hp : (1 / 2 : ℝ) ^ (-(4 + 1) / 2 : ℝ) = 4 * √2 := by
      rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
        show -(-(4 + 1) / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast,
        ← Real.sqrt_eq_rpow]; norm_num
    rw [hp, Real.sqrt_mul (by norm_num)]
    have := Real.pi_pos
    field_simp
  constructor
  · exact ((h4.const_mul 16).add ((h2.const_mul 4).add (integrable_const (1 / 4)))).congr
      (ae_of_all _ fun y => by simp only [Pi.add_apply]; ring)
  · have e : ∀ y : ℝ, (y ^ 2 - 1) ^ 2 = y ^ 4 - (2 * y ^ 2 - 1) := fun y => by ring
    simp_rw [e]
    have i3 : Integrable (fun y : ℝ => 2 * y ^ 2 - 1) gam := (h2.const_mul 2).sub (integrable_const 1)
    rw [integral_sub h4 i3, integral_sub (h2.const_mul 2) (integrable_const 1),
      integral_const_mul, e2, e4]
    norm_num

/-- Exponentially smaller than `Π²`. -/
lemma small_vs_Pii (hs : 0 < s) {c A B : ℝ} (hc : 1 < c) :
    Tendsto (fun z => (A * z + B + A * z ^ 2) * Real.exp (-c * z ^ 2) / Pii s z ^ 2) atTop (𝓝 0) := by
  set K := (4 * s ^ 2 * (√(2 * Real.pi))⁻¹) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  have hb : 0 < c - 1 := by linarith
  have t : ∀ n : ℕ, Tendsto (fun z : ℝ => z ^ n * Real.exp (-(c - 1) * z ^ 2)) atTop (𝓝 0) := by
    intro n
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
    have h2 : Tendsto (fun z : ℝ => (z ^ n * Real.exp (-z)) * 1) atTop (𝓝 0) := by simpa using h1
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 0] with z hz; positivity
    · filter_upwards [eventually_ge_atTop (1 / (c - 1)), eventually_ge_atTop 0] with z hz hz0
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      rw [div_le_iff₀ hb] at hz
      nlinarith
  have h := (((t 7).const_mul A).add (((t 6).const_mul B).add ((t 8).const_mul A))).div_const K
  simp only [mul_zero, add_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  have e : Real.exp (-c * z ^ 2) = Real.exp (-(c - 1) * z ^ 2) * Real.exp (-z ^ 2 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have := (Real.exp_pos (-z ^ 2 / 2)).ne'
  have hp : √(2 * Real.pi) ≠ 0 := by positivity
  rw [e, hK]; unfold Pii phi
  field_simp; ring

/-- Common part of the three sharp asymptotics (`s < 2√2`): the core gives the limit by dominated convergence, the
rest is negligible. -/
lemma sharp_core (hs : 0 < s) (h : s < 2 * √2) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {k : ℝ → ℝ → ℝ} {c₀ : ℝ}
    (hkm : ∀ z, 0 < z → Measurable (k z)) (hk0 : ∀ z y, 0 < z → 0 ≤ k z y)
    (hkq : ∀ᶠ z in atTop, ∀ y, k z y ≤ 2 * (lik s z y - lik (r * s) (z / r) y) ^ 2)
    (hklim : ∀ y, Tendsto (fun z => k z y / Pii s z ^ 2) atTop (𝓝 (c₀ * (y ^ 2 - 1) ^ 2)))
    (hout : ∀ᶠ z in atTop, ∀ y, k z y ≤ lik (r * s) (z / r) y * klFun (lik s z y / lik (r * s) (z / r) y) ∨
      k z y ≤ lik s z y * klFun (lik (r * s) (z / r) y / lik s z y)) :
    (∀ᶠ z in atTop, Integrable (k z) gam) ∧
    Tendsto (fun z => (∫ y, k z y ∂gam) / Pii s z ^ 2) atTop (𝓝 (2 * c₀)) := by
  have hrs : 0 < r * s := by positivity
  obtain ⟨c, hc1, hc⟩ := outside_exponent hs h
  obtain ⟨i4, e4⟩ := gam_four
  let K : ℝ → Set ℝ := fun z => {y | |y| < z / (2 * s)}
  have hKm : ∀ z, MeasurableSet (K z) := fun z => measurableSet_lt (by fun_prop) measurable_const
  -- tail part
  let R : ℝ → ℝ := fun z => 2 * ((64 * aa s z + 6 * om s * (3 + (aa s z ^ 2 + (1 + s ^ 2)) / 2)) * Real.exp (-c * z ^ 2))
  have hR0 : ∀ z, 0 ≤ z → 0 ≤ R z := fun z hz => by
    have := aa_nonneg (s := s) hz; have := om_pos s; positivity
  have tail : ∀ᶠ z in atTop, ∫⁻ y in (K z)ᶜ, ENNReal.ofReal (k z y) ∂gam ≤ ENNReal.ofReal (R z) := by
    filter_upwards [hout, eventually_gt_atTop 0, ev_quarter] with z ho hz hz4
    have hzr : 0 ≤ z / r := by positivity
    have hzr' : z ≤ z / r := by rw [le_div_iff₀ hr]; nlinarith
    have he : Real.exp (-(z / r) ^ 2 / 2) ≤ Real.exp (-z ^ 2 / 2) := by
      apply Real.exp_le_exp.2; nlinarith
    classical
    let P : ℝ → ℝ := fun y => if y ∈ K z then 1 else lik s z y
    let Q : ℝ → ℝ := fun y => if y ∈ K z then 1 else lik (r * s) (z / r) y
    have hE0 : ∀ y, 0 ≤ 2 * Real.exp (Lam s z y) := fun y => by positivity
    have hp : ∀ y, |P y - 1| ≤ 2 * Real.exp (Lam s z y) := fun y => by
      by_cases hy : y ∈ K z
      · simp only [P, ite_eq_left hy, sub_self, abs_zero]; exact hE0 y
      · simp only [P, ite_eq_right hy]
        have h1 := lik_le hs.le hz.le y
        have h2 := lik_ge (s := s) hz.le y
        have h3 := Real.exp_le_exp.2 (Lam_ge s z y)
        exact abs_le.2 ⟨by linarith, h1⟩
    have hq : ∀ y, |Q y - 1| ≤ 2 * Real.exp (Lam s z y) := fun y => by
      by_cases hy : y ∈ K z
      · simp only [Q, ite_eq_left hy, sub_self, abs_zero]; exact hE0 y
      · simp only [Q, ite_eq_right hy]
        have h1 := lik_le hrs.le hzr y
        have h2 := lik_ge (s := r * s) hzr y
        have h3 := Real.exp_le_exp.2 (Lam_ge s z y)
        have h4 := Real.exp_le_exp.2 (Lam_second_le hs hz.le hr hr1.le y)
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have hp2 : ∀ y, 1 / 2 ≤ P y := fun y => by
      by_cases hy : y ∈ K z
      · simp only [P, ite_eq_left hy]; norm_num
      · simp only [P, ite_eq_right hy]; linarith [lik_ge (s := s) hz.le y]
    have hq2 : ∀ y, 1 / 2 ≤ Q y := fun y => by
      by_cases hy : y ∈ K z
      · simp only [Q, ite_eq_left hy]; norm_num
      · simp only [Q, ite_eq_right hy]; linarith [lik_ge (s := r * s) hzr y]
    have hcor : ∀ y, |y| ≤ aa s z → (P y = 1 ∧ Q y = 1) ∨ 2 * Lam s z y ≤ y ^ 2 / 2 - c * z ^ 2 := fun y hy => by
      by_cases hyK : y ∈ K z
      · exact Or.inl ⟨by simp only [P, ite_eq_left hyK], by simp only [Q, ite_eq_left hyK]⟩
      · exact Or.inr ((hc z hz.le).2 y (not_lt.1 hyK) hy)
    have b1 := kl_integral_gen hs hz.le (hc z hz.le).1 hcor hp hq hp2 hq2
    have b2 := kl_integral_gen hs hz.le (hc z hz.le).1 (fun y hy => (hcor y hy).imp And.symm id) hq hp hq2 hp2
    have mP : Measurable P := Measurable.ite (hKm z) measurable_const (lik_meas hz.le)
    have mQ : Measurable Q := Measurable.ite (hKm z) measurable_const (lik_meas hzr)
    have mk := measurable_klFun
    calc ∫⁻ y in (K z)ᶜ, ENNReal.ofReal (k z y) ∂gam
        ≤ ∫⁻ y in (K z)ᶜ, (ENNReal.ofReal (Q y * klFun (P y / Q y)) + ENNReal.ofReal (P y * klFun (Q y / P y))) ∂gam := by
          refine setLIntegral_mono (by fun_prop) fun y hy => ?_
          have hy' : y ∉ K z := hy
          simp only [P, Q, ite_eq_right hy']
          rcases ho y with h | h
          · exact (ENNReal.ofReal_le_ofReal h).trans (le_add_of_nonneg_right zero_le)
          · exact (ENNReal.ofReal_le_ofReal h).trans (le_add_of_nonneg_left zero_le)
      _ ≤ ∫⁻ y, (ENNReal.ofReal (Q y * klFun (P y / Q y)) + ENNReal.ofReal (P y * klFun (Q y / P y))) ∂gam :=
          setLIntegral_le_lintegral _ _
      _ = _ := lintegral_add_left (by fun_prop) _
      _ ≤ _ := add_le_add b1 b2
      _ = ENNReal.ofReal (R z) := by
          have := aa_nonneg (s := s) hz.le; have := om_pos s
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; simp only [R]; ring
  have hratio : ∀ᶠ z in atTop, Pii (r * s) (z / r) ≤ Pii s z := by
    filter_upwards [(Pii_ratio hs hr hr1).eventually_le_const zero_lt_one, eventually_gt_atTop 0] with z h1 hz
    rwa [div_le_one (Pii_pos hs hz)] at h1
  -- pointwise core bound
  have cb : ∀ᶠ z in atTop, ∀ y ∈ K z, k z y ≤ 8 * (1 / 2 + 4 * y ^ 2) ^ 2 * Pii s z ^ 2 := by
    filter_upwards [hkq, hratio, eventually_gt_atTop 0] with z hq hPr hz y hy
    have hy' : |y| < z / (2 * s) := hy
    have hzr : 0 < z / r := by positivity
    have g1 : s * |y| ≤ z / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hy'; linarith
    have g2 : r * s * |y| ≤ z / r / 2 := by
      have hzr' : z ≤ z / r := by rw [le_div_iff₀ hr]; nlinarith
      have : r * (s * |y|) ≤ 1 * (s * |y|) := mul_le_mul_of_nonneg_right hr1.le (by positivity)
      linarith
    have b1 := lik_core_bound hs hz g1
    have b2 := lik_core_bound hrs hzr g2
    have hP := Pii_pos hs hz
    have hn : 0 ≤ 1 / 2 + 4 * y ^ 2 := by positivity
    have b3 := b2.trans (mul_le_mul_of_nonneg_left hPr hn)
    have b4 : |lik s z y - lik (r * s) (z / r) y| ≤ 2 * ((1 / 2 + 4 * y ^ 2) * Pii s z) := by
      rw [abs_le] at b1 b3 ⊢; constructor <;> linarith [b1.1, b1.2, b3.1, b3.2]
    refine (hq y).trans ?_
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) b4 2
    nlinarith
  have hint : ∀ᶠ z in atTop, Integrable (k z) gam := by
    filter_upwards [tail, cb, eventually_gt_atTop 0] with z ht hb hz
    have hkmz := hkm z hz
    have I1 : IntegrableOn (k z) (K z) gam := by
      refine Integrable.mono' ((i4.const_mul (8 * Pii s z ^ 2)).integrableOn) hkmz.aestronglyMeasurable ?_
      refine (ae_restrict_iff' (hKm z)).2 (ae_of_all _ fun y hy => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hk0 z y hz)]
      exact (hb y hy).trans (le_of_eq (by ring))
    have I2 : IntegrableOn (k z) (K z)ᶜ gam := by
      refine ⟨hkmz.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => hk0 z y hz)]
      exact ht.trans_lt ENNReal.ofReal_lt_top
    rw [← integrableOn_univ, ← union_compl_self (K z)]
    exact I1.union I2
  refine ⟨hint, ?_⟩
  -- core limit
  have L1 : Tendsto (fun z => ∫ y, (K z).indicator (fun y => k z y / Pii s z ^ 2) y ∂gam) atTop
      (𝓝 (∫ y, c₀ * (y ^ 2 - 1) ^ 2 ∂gam)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => 8 * (1 / 2 + 4 * y ^ 2) ^ 2) ?_ ?_
      (i4.const_mul 8) (ae_of_all _ fun y => ?_)
    · filter_upwards [eventually_gt_atTop 0] with z hz
      exact (((hkm z hz).div_const _).indicator (hKm z)).aestronglyMeasurable
    · filter_upwards [cb, eventually_gt_atTop 0] with z hb hz
      refine ae_of_all _ fun y => ?_
      have hP := Pii_pos hs hz
      by_cases hy : y ∈ K z
      · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hk0 z y hz) (by positivity)),
          div_le_iff₀ (by positivity)]
        exact hb y hy
      · rw [indicator_of_notMem hy, norm_zero]; positivity
    · refine (hklim y).congr' ?_
      filter_upwards [eventually_gt_atTop (2 * s * |y|)] with z hz
      rw [indicator_of_mem]
      change |y| < z / (2 * s)
      rw [lt_div_iff₀ (by positivity)]; linarith
  rw [integral_const_mul, e4] at L1
  -- tail limit
  have L2 : Tendsto (fun z => (∫ y in (K z)ᶜ, k z y ∂gam) / Pii s z ^ 2) atTop (𝓝 0) := by
    set α := √((om s + 1) / (om s - 1))
    have hw := om_pos s
    have hα : 0 ≤ α := Real.sqrt_nonneg _
    have haz : ∀ z, aa s z = z * α := fun z => rfl
    set A := 2 * (64 * α + 3 * om s * α ^ 2) with hA
    set B := 2 * (6 * om s * (3 + (1 + s ^ 2) / 2)) with hB
    have hsm := small_vs_Pii (A := A) (B := B) hs hc1
    refine squeeze_zero' ?_ ?_ hsm
    · filter_upwards [eventually_gt_atTop 0] with z hz
      exact div_nonneg (integral_nonneg fun y => hk0 z y hz) (sq_nonneg _)
    · filter_upwards [tail, hint, eventually_gt_atTop 0] with z ht hi hz
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : ∫ y in (K z)ᶜ, k z y ∂gam ≤ R z := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => hk0 z y hz) (hkm z hz).aestronglyMeasurable]
        exact ENNReal.toReal_le_of_le_ofReal (hR0 z hz.le) ht
      refine h1.trans ?_
      simp only [R]
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [haz, hA, hB]
      nlinarith [mul_nonneg hz.le (mul_nonneg hw.le (sq_nonneg α)), mul_nonneg (sq_nonneg z) hα]
  have := L1.add L2
  rw [add_zero, mul_comm c₀] at this
  refine this.congr' ?_
  filter_upwards [hint, eventually_gt_atTop 0] with z hi hz
  rw [integral_indicator (hKm z), integral_div, ← add_div, integral_add_compl (hKm z) hi]

/-- **Sharp asymptotics below the threshold.** For `s < 2√2`, with `Π = 4 s² φ(z)/z³`: both KL divergences divided by
`Π²` tend to `1/4`, and the squared Hellinger distance divided by `Π²` tends to `1/8`. -/
theorem sharp_std (hs : 0 < s) (h : s < 2 * √2) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun z => (klDiv (stdLaw s z) (stdLaw (r * s) (z / r))).toReal / Pii s z ^ 2) atTop (𝓝 (1 / 4)) ∧
    Tendsto (fun z => (klDiv (stdLaw (r * s) (z / r)) (stdLaw s z)).toReal / Pii s z ^ 2) atTop (𝓝 (1 / 4)) ∧
    Tendsto (fun z => hsq s z (r * s) (z / r) / Pii s z ^ 2) atTop (𝓝 (1 / 8)) := by
  have hrs : 0 < r * s := by positivity
  have mk := measurable_klFun
  have ev : ∀ᶠ z in atTop, 0 < z ∧ ∀ y, 1 / 2 ≤ lik s z y ∧ 1 / 2 ≤ lik (r * s) (z / r) y := by
    filter_upwards [eventually_gt_atTop 0, ev_quarter] with z hz hz4
    have hzr : 0 ≤ z / r := by positivity
    have hzr' : z ≤ z / r := by rw [le_div_iff₀ hr]; nlinarith
    have he : Real.exp (-(z / r) ^ 2 / 2) ≤ Real.exp (-z ^ 2 / 2) := by apply Real.exp_le_exp.2; nlinarith
    exact ⟨hz, fun y => ⟨by linarith [lik_ge (s := s) hz.le y], by linarith [lik_ge (s := r * s) hzr y]⟩⟩
  have hPpos : ∀ᶠ z in atTop, 0 < Pii s z := by
    filter_upwards [eventually_gt_atTop 0] with z hz using Pii_pos hs hz
  have hP0 := Pii_tendsto hs
  have one : ∀ {f : ℝ → ℝ} {m : ℝ}, Tendsto (fun z => (f z - 1) / Pii s z) atTop (𝓝 m) → Tendsto f atTop (𝓝 1) := by
    intro f m hf
    have := (hf.mul hP0).add_const 1
    rw [mul_zero, zero_add] at this
    refine this.congr' ?_
    filter_upwards [hPpos] with z hz
    field_simp; ring
  -- limit of `Q klFun(P/Q)/Π²`
  have lim : ∀ {P Q : ℝ → ℝ} {α β : ℝ}, Tendsto (fun z => (P z - 1) / Pii s z) atTop (𝓝 α) →
      Tendsto (fun z => (Q z - 1) / Pii s z) atTop (𝓝 β) → (∀ᶠ z in atTop, 0 < Q z) →
      Tendsto (fun z => Q z * klFun (P z / Q z) / Pii s z ^ 2) atTop (𝓝 ((α - β) ^ 2 / 2)) := by
    intro P Q α β hP hQ hQ0
    have q1 := one hQ
    have p1 := one hP
    have h1 : Tendsto (fun z => P z / Q z - 1) atTop (𝓝 0) := by
      have := (p1.div q1 one_ne_zero).sub_const 1; simpa using this
    have h2 : Tendsto (fun z => (P z / Q z - 1) / Pii s z) atTop (𝓝 (α - β)) := by
      have := (hP.sub hQ).div q1 one_ne_zero
      rw [div_one] at this
      refine this.congr' ?_
      filter_upwards [hQ0, hPpos] with z hz hz'
      simp only [Pi.div_apply]
      field_simp; ring
    have h3 := q1.mul (klFun_quad.2 h1 hPpos h2)
    rw [one_mul] at h3
    refine h3.congr fun z => ?_
    rw [add_sub_cancel, mul_div_assoc]
  have l1 := fun y => lik_core_tendsto hs y
  have l2 := fun y => lik2_core_tendsto hs hr hr1 y
  have posP : ∀ y, ∀ᶠ z in atTop, 0 < lik s z y := fun y => by
    filter_upwards [ev] with z hz; linarith [(hz.2 y).1]
  have posQ : ∀ y, ∀ᶠ z in atTop, 0 < lik (r * s) (z / r) y := fun y => by
    filter_upwards [ev] with z hz; linarith [(hz.2 y).2]
  have quadb : ∀ {p q : ℝ}, 1 / 2 ≤ p → 1 / 2 ≤ q → q * klFun (p / q) ≤ 2 * (p - q) ^ 2 := by
    intro p q hp hq
    refine (q_klFun_le_sq (by linarith) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (p - q)]
  have KL1 := sharp_core hs h hr hr1 (c₀ := 1 / 8)
    (k := fun z y => lik (r * s) (z / r) y * klFun (lik s z y / lik (r * s) (z / r) y))
    (fun z hz => by
      have m1 := lik_meas (s := s) hz.le
      have m2 := lik_meas (s := r * s) (z := z / r) (by positivity)
      fun_prop)
    (fun z y hz => mul_nonneg (lik_pos (by positivity) y).le
      (klFun_nonneg (div_nonneg (lik_pos hz.le y).le (lik_pos (by positivity) y).le)))
    (by filter_upwards [ev] with z hz y; exact quadb (hz.2 y).1 (hz.2 y).2)
    (fun y => by
      have := lim (l1 y) (l2 y) (posQ y)
      convert this using 2; ring)
    (Eventually.of_forall fun z y => Or.inl le_rfl)
  have KL2 := sharp_core hs h hr hr1 (c₀ := 1 / 8)
    (k := fun z y => lik s z y * klFun (lik (r * s) (z / r) y / lik s z y))
    (fun z hz => by
      have m1 := lik_meas (s := s) hz.le
      have m2 := lik_meas (s := r * s) (z := z / r) (by positivity)
      fun_prop)
    (fun z y hz => mul_nonneg (lik_pos hz.le y).le
      (klFun_nonneg (div_nonneg (lik_pos (by positivity) y).le (lik_pos hz.le y).le)))
    (by filter_upwards [ev] with z hz y
        refine (quadb (hz.2 y).2 (hz.2 y).1).trans (le_of_eq (by ring)))
    (fun y => by
      have := lim (l2 y) (l1 y) (posP y)
      convert this using 2; ring)
    (Eventually.of_forall fun z y => Or.inr le_rfl)
  have H := sharp_core hs h hr hr1 (c₀ := 1 / 16)
    (k := fun z y => (√(lik s z y) - √(lik (r * s) (z / r) y)) ^ 2)
    (fun z hz => by
      have m1 := lik_meas (s := s) hz.le
      have m2 := lik_meas (s := r * s) (z := z / r) (by positivity)
      fun_prop)
    (fun z y _ => sq_nonneg _)
    (by filter_upwards [ev] with z hz y
        exact (sq_le_klFun (by linarith [(hz.2 y).1]) (by linarith [(hz.2 y).2])).trans
          (quadb (hz.2 y).1 (hz.2 y).2))
    (fun y => by
      have p1 := one (l1 y)
      have q1 := one (l2 y)
      have hs1 : Tendsto (fun z => √(lik s z y) + √(lik (r * s) (z / r) y)) atTop (𝓝 (√1 + √1)) :=
        ((Real.continuous_sqrt.tendsto 1).comp p1).add ((Real.continuous_sqrt.tendsto 1).comp q1)
      have := (((l1 y).sub (l2 y)).pow 2).div (hs1.pow 2) (by norm_num)
      have e : (((y ^ 2 - 1) / 2 - 0) ^ 2 / (√1 + √1) ^ 2 : ℝ) = 1 / 16 * (y ^ 2 - 1) ^ 2 := by
        rw [Real.sqrt_one]; ring
      rw [e] at this
      refine this.congr' ?_
      filter_upwards [posP y, posQ y, hPpos] with z hp hq hP
      have hp' := Real.sqrt_pos.2 hp
      have hq' := Real.sqrt_pos.2 hq
      have e1 : lik s z y - lik (r * s) (z / r) y = (√(lik s z y) - √(lik (r * s) (z / r) y))
          * (√(lik s z y) + √(lik (r * s) (z / r) y)) := by
        nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
      simp only [Pi.div_apply]
      rw [← sub_div, sub_sub_sub_cancel_right, e1]
      field_simp)
    (by filter_upwards [ev] with z hz y
        exact Or.inl (sq_le_klFun (by linarith [(hz.2 y).1]) (by linarith [(hz.2 y).2])))
  have toR : ∀ {f : ℝ → ℝ}, (∀ y, 0 ≤ f y) → Integrable f gam →
      (∫⁻ y, ENNReal.ofReal (f y) ∂gam).toReal = ∫ y, f y ∂gam := by
    intro f h0 hi
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), ENNReal.toReal_ofReal (integral_nonneg h0)]
  refine ⟨?_, ?_, ?_⟩
  · have := KL1.2
    norm_num at this
    rw [show (1 / 4 : ℝ) = 1 / 4 from rfl]
    refine this.congr' ?_
    filter_upwards [KL1.1, eventually_gt_atTop 0] with z hi hz
    have hzr : 0 < z / r := by positivity
    rw [kl_std hz.le hzr.le, toR (fun y => mul_nonneg (lik_pos hzr.le y).le
      (klFun_nonneg (div_nonneg (lik_pos hz.le y).le (lik_pos hzr.le y).le))) hi]
  · have := KL2.2
    norm_num at this
    refine this.congr' ?_
    filter_upwards [KL2.1, eventually_gt_atTop 0] with z hi hz
    have hzr : 0 < z / r := by positivity
    rw [kl_std hzr.le hz.le, toR (fun y => mul_nonneg (lik_pos hz.le y).le
      (klFun_nonneg (div_nonneg (lik_pos hzr.le y).le (lik_pos hz.le y).le))) hi]
  · have := H.2
    norm_num at this
    exact this

/-- **Sharp asymptotics below the threshold, original parameters** (first line of `thm:marginal_kl_exact`): if
`κσ₁/σ < 2√2`, both marginal KL divergences are `~ 4 s⁴ z⁻⁶ φ(z)²`, `s = κσ₁/σ`, `z = θ/σ₁`. -/
theorem marginal_kl_sharp {κ σ σ₁ σ₂ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (h2 : 0 < σ₂) (h12 : σ₂ < σ₁)
    (hlt : κ * σ₁ / σ < 2 * √2) :
    (fun θ => (klDiv (priceLaw κ σ θ σ₁) (priceLaw κ σ θ σ₂)).toReal) ~[atTop]
      (fun θ => 4 * (κ * σ₁ / σ) ^ 4 * phi (θ / σ₁) ^ 2 / (θ / σ₁) ^ 6) ∧
    (fun θ => (klDiv (priceLaw κ σ θ σ₂) (priceLaw κ σ θ σ₁)).toReal) ~[atTop]
      (fun θ => 4 * (κ * σ₁ / σ) ^ 4 * phi (θ / σ₁) ^ 2 / (θ / σ₁) ^ 6) := by
  have h1 : 0 < σ₁ := h2.trans h12
  have hs : 0 < κ * σ₁ / σ := by positivity
  have hr : 0 < σ₂ / σ₁ := by positivity
  have hr1 : σ₂ / σ₁ < 1 := (div_lt_one h1).2 h12
  have hz : Tendsto (fun θ : ℝ => θ / σ₁) atTop atTop := tendsto_id.atTop_div_const h1
  obtain ⟨e1, e2, -⟩ := sharp_std hs hlt hr hr1
  have es : σ₂ / σ₁ * (κ * σ₁ / σ) = κ * σ₂ / σ := by field_simp
  have ez : ∀ θ : ℝ, θ / σ₁ / (σ₂ / σ₁) = θ / σ₂ := fun θ => by field_simp
  have eP : ∀ z, 4 * (κ * σ₁ / σ) ^ 4 * phi z ^ 2 / z ^ 6 = 1 / 4 * Pii (κ * σ₁ / σ) z ^ 2 := fun z => by
    unfold Pii; ring
  have hne : ∀ᶠ θ in atTop, 4 * (κ * σ₁ / σ) ^ 4 * phi (θ / σ₁) ^ 2 / (θ / σ₁) ^ 6 ≠ 0 := by
    filter_upwards [hz.eventually_gt_atTop 0] with θ hθ
    have := phi_pos (θ / σ₁); positivity
  constructor
  · rw [isEquivalent_iff_tendsto_one hne]
    have := (e1.comp hz).const_mul 4
    norm_num at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with θ hθ
    simp only [Pi.div_apply, es, ez, eP]; rw [kl_price hσ h1 h2 hθ]; ring
  · rw [isEquivalent_iff_tendsto_one hne]
    have := (e2.comp hz).const_mul 4
    norm_num at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with θ hθ
    simp only [Pi.div_apply, es, ez, eP]; rw [kl_price hσ h2 h1 hθ]; ring

/-! ### The constant at and above the threshold: two integrals -/

/-- `∫₀^∞ ζ^{-b}/(1+ζ) dζ = π / sin (π b)`, `0 < b < 1`, in `[0,∞]` form. -/
lemma beta_sin {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-b) * (1 + x)⁻¹) = ENNReal.ofReal (Real.pi / Real.sin (Real.pi * b)) := by
  have hG : ∀ t : ℝ, 0 < t → ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-b) * Real.exp (-((1 + x) * t)))
      = ENNReal.ofReal (Real.Gamma (1 - b) * (t ^ (b - 1) * Real.exp (-(1 * t)))) := by
    intro t ht
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - b) (r := t) (by linarith) ht
    have e : ∀ x : ℝ, x ^ (-b) * Real.exp (-((1 + x) * t)) = Real.exp (-t) * (x ^ (1 - b - 1) * Real.exp (-(t * x))) := by
      intro x; rw [show 1 - b - 1 = -b by ring, show -((1 + x) * t) = -t + -(t * x) by ring, Real.exp_add]; ring
    have hg : 0 < Real.Gamma (1 - b) := Real.Gamma_pos_of_pos (by linarith)
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal, integral_const_mul, h]
    · congr 1
      rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, show -(1 - b) = b - 1 by ring, one_mul]; ring
    · refine Integrable.const_mul ?_ _
      exact Integrable.of_integral_ne_zero (by rw [h]; positivity)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
      have : 0 < x := hx
      positivity
  have hE : ∀ x : ℝ, 0 < x → ENNReal.ofReal (x ^ (-b) * (1 + x)⁻¹)
      = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-b) * Real.exp (-((1 + x) * t))) := by
    intro x hx
    have h1 : 0 < 1 + x := by linarith
    have h := gamma_int h1 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one] at h
    have hi := gamma_integrable h1 0
    simp only [pow_zero, one_mul] at hi
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (ae_of_all _ fun t => by positivity), integral_const_mul, h,
      one_div]
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun x hx => hE x hx),
    lintegral_lintegral_swap (by fun_prop), setLIntegral_congr_fun measurableSet_Ioi (fun t ht => hG t ht)]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := b) (r := 1) hb one_pos
  have hg : 0 < Real.Gamma (1 - b) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  rw [← ofReal_integral_eq_lintegral_ofReal, integral_const_mul, h, ← Real.Gamma_mul_Gamma_one_sub]
  · congr 1; simp; ring
  · refine Integrable.const_mul ?_ _
    exact Integrable.of_integral_ne_zero (by rw [h]; positivity)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_)
    have : 0 < x := hx
    positivity

/-- Integration by parts for `ζ^{-c-1} F(ζ)`, `F(ζ) = ∫₀^ζ f`, `f ≥ 0`, in `[0,∞]` (by Tonelli). -/
lemma tonelli_rpow {c : ℝ} (hc : 0 < c) {F f : ℝ → ℝ} (hfm : Measurable f)
    (hF : ∀ x, 0 < x → ENNReal.ofReal (F x) = ∫⁻ t in Ioo 0 x, ENNReal.ofReal (f t)) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-c - 1) * F x)
      = ENNReal.ofReal (1 / c) * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-c) * f t) := by
  let g : ℝ → ℝ → ℝ≥0∞ := fun x t => {p : ℝ × ℝ | p.2 < p.1}.indicator
    (fun p => ENNReal.ofReal (p.1 ^ (-c - 1)) * ENNReal.ofReal (f p.2)) (x, t)
  have gm : Measurable (Function.uncurry g) := by
    have : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ (-c - 1)) * ENNReal.ofReal (f p.2) := by fun_prop
    exact this.indicator (measurableSet_lt measurable_snd measurable_fst)
  have e1 : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-c - 1) * F x) = ∫⁻ t in Ioi (0 : ℝ), g x t := by
    intro x hx
    have hx0 : 0 < x := hx
    rw [ENNReal.ofReal_mul (by positivity), hF x hx0, ← lintegral_const_mul _ (by fun_prop),
      ← Ioi_inter_Iio, inter_comm, ← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun t => ?_
    simp only [g, indicator, mem_Iio, mem_ofPred_eq]
  have e2 : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ), g x t = ENNReal.ofReal (1 / c) * ENNReal.ofReal (t ^ (-c) * f t) := by
    intro t ht
    have ht0 : 0 < t := ht
    have h1 : ∀ x, g x t = (Ioi t).indicator (fun x => ENNReal.ofReal (f t) * ENNReal.ofReal (x ^ (-c - 1))) x := by
      intro x; simp only [g, indicator, mem_Ioi, mem_ofPred_eq, mul_comm]
    simp_rw [h1]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi ht0.le), lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) ht0)
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => by
          have : 0 < x := ht0.trans hx
          positivity)),
      integral_Ioi_rpow_of_lt (by linarith) ht0, mul_comm (ENNReal.ofReal (f t)),
      ENNReal.ofReal_mul (p := t ^ (-c)) (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (p := 1 / c) (by positivity)]
    congr 2
    rw [show -c - 1 + 1 = -c by ring]; field_simp
  rw [setLIntegral_congr_fun measurableSet_Ioi e1, lintegral_lintegral_swap gm.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi e2, lintegral_const_mul _ (by fun_prop)]

lemma ofReal_ftc {F f : ℝ → ℝ} (hd : ∀ x, 0 ≤ x → HasDerivAt F (f x) x) (hc : ContinuousOn f (Ici 0)) (h0 : F 0 = 0)
    (hf0 : ∀ x, 0 ≤ x → 0 ≤ f x) (x : ℝ) (hx : 0 < x) :
    ENNReal.ofReal (F x) = ∫⁻ t in Ioo 0 x, ENNReal.ofReal (f t) := by
  have hci : ContinuousOn f (uIcc 0 x) := hc.mono (by rw [uIcc_of_le hx.le]; exact Icc_subset_Ici_self)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun y hy => hd y (by rw [uIcc_of_le hx.le] at hy; exact hy.1)) hci.intervalIntegrable
  rw [h0, sub_zero, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo] at h1
  rw [← h1]
  refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
  · exact (hci.mono (by rw [uIcc_of_le hx.le])).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => hf0 t ht.1.le)

/-- The two limit integrands: `f(ζ) = (1+ζ) log(1+ζ) - ζ` and `ζ - log(1+ζ)`. -/
noncomputable def fF (x : ℝ) : ℝ := (1 + x) * Real.log (1 + x) - x
noncomputable def fR (x : ℝ) : ℝ := x - Real.log (1 + x)

lemma mellin_fR {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-(b + 1) - 1) * fR x)
      = ENNReal.ofReal (1 / (b + 1) * (Real.pi / Real.sin (Real.pi * b))) := by
  rw [tonelli_rpow (F := fR) (f := fun x => x * (1 + x)⁻¹) (by linarith) (by fun_prop)
    (ofReal_ftc (fun x hx => ?_) ?_ (by simp [fR]) (fun x hx => by positivity)),
    ENNReal.ofReal_mul (by positivity), ← beta_sin hb hb1]
  · congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    rw [← mul_assoc, ← Real.rpow_add_one hx0.ne']; congr 3; ring
  · intro x hx
    have h1 : (1 : ℝ) + x ≠ 0 := by have : (0 : ℝ) ≤ x := hx; positivity
    exact (continuousAt_id.mul ((continuousAt_const.add continuousAt_id).inv₀ h1)).continuousWithinAt
  · have h1 : (1 : ℝ) + x ≠ 0 := by positivity
    have := (hasDerivAt_id x).sub (((hasDerivAt_id x).const_add 1).log h1)
    refine this.congr_deriv ?_
    simp only [id]; field_simp; ring

lemma mellin_fF {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-(b + 1) - 1) * fF x)
      = ENNReal.ofReal (1 / (b + 1) * (1 / b * (Real.pi / Real.sin (Real.pi * b)))) := by
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt (fun x => Real.log (1 + x)) ((1 + x)⁻¹) x := fun x hx => by
    have h1 : (1 : ℝ) + x ≠ 0 := by positivity
    refine (((hasDerivAt_id x).const_add 1).log h1).congr_deriv (by simp)
  rw [tonelli_rpow (F := fF) (f := fun x => Real.log (1 + x)) (by linarith) (by fun_prop)
    (ofReal_ftc (fun x hx => ?_) ?_ (by simp [fF]) (fun x hx => Real.log_nonneg (by linarith))),
    ENNReal.ofReal_mul (by positivity)]
  · congr 1
    have := tonelli_rpow (F := fun x => Real.log (1 + x)) (f := fun x => (1 + x)⁻¹) hb (by fun_prop)
      (ofReal_ftc hd ?_ (by simp) (fun x hx => by positivity))
    · rw [ENNReal.ofReal_mul (by positivity), ← beta_sin hb hb1, ← this, show -(b + 1) = -b - 1 by ring]
    · intro x hx
      have h1 : (1 : ℝ) + x ≠ 0 := by have : (0 : ℝ) ≤ x := hx; positivity
      exact ((continuousAt_const.add continuousAt_id).inv₀ h1).continuousWithinAt
  · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
  · have h1 : (1 : ℝ) + x ≠ 0 := by positivity
    have := ((((hasDerivAt_id x).const_add 1).mul (hd x hx))).sub (hasDerivAt_id x)
    refine this.congr_deriv ?_
    simp only [id]; field_simp; ring

/-- Change of variable `ζ = ω⁻¹ e^{x/q}`. -/
lemma exp_subst {q w : ℝ} (hq : 0 < q) (hw : 0 < w) {F : ℝ → ℝ} {I : ℝ} (hI0 : 0 ≤ I) (hF0 : ∀ x, 0 < x → 0 ≤ F x)
    (hFm : Measurable F)
    (h : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-q - 1) * F x) = ENNReal.ofReal I) :
    ∫ x, Real.exp (-x) * F (w⁻¹ * Real.exp (x / q)) = q * w ^ (-q) * I := by
  have hr : ∫ x in Ioi (0 : ℝ), x ^ (-q - 1) * F x = I := by
    rw [integral_eq_lintegral_of_nonneg_ae, h, ENNReal.toReal_ofReal hI0]
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => by
        have h1 : 0 < x := hx
        have := hF0 x h1
        positivity)
    · exact (by fun_prop : Measurable fun x : ℝ => x ^ (-q - 1) * F x).aestronglyMeasurable
  have him : (fun x => w⁻¹ * Real.exp (x / q)) '' univ = Ioi 0 := by
    ext y; simp only [image_univ, mem_range, mem_Ioi]
    constructor
    · rintro ⟨x, rfl⟩; positivity
    · intro hy
      refine ⟨q * Real.log (w * y), ?_⟩
      rw [mul_div_cancel_left₀ _ hq.ne', Real.exp_log (by positivity)]; field_simp
  have hs := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := fun x => w⁻¹ * Real.exp (x / q))
    (f' := fun x => w⁻¹ * (Real.exp (x / q) * (1 / q))) MeasurableSet.univ
    (fun x _ => (((hasDerivAt_id x).div_const q).exp.const_mul w⁻¹).hasDerivWithinAt)
    (fun x _ y _ hxy => by
      have h1 := mul_left_cancel₀ (inv_ne_zero hw.ne') hxy
      have h2 := Real.exp_injective h1
      field_simp at h2; exact h2) (fun x => x ^ (-q - 1) * F x)
  rw [him, hr, setIntegral_univ] at hs
  rw [hs, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  have h0 : 0 < w⁻¹ * Real.exp (x / q) := by positivity
  rw [abs_of_pos (by positivity)]
  have e : (w⁻¹ * Real.exp (x / q)) ^ (-q - 1) * (w⁻¹ * Real.exp (x / q)) = w ^ q * Real.exp (-x) := by
    rw [← Real.rpow_add_one h0.ne', show -q - 1 + 1 = -q by ring, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hw.le, ← Real.rpow_neg hw.le, neg_neg, ← Real.exp_mul]
    congr 2; field_simp
  have e2 : w ^ (-q) * w ^ q = 1 := by rw [← Real.rpow_add hw]; simp
  calc _ = (w ^ (-q) * w ^ q) * (Real.exp (-x) * F (w⁻¹ * Real.exp (x / q))) := by rw [e2, one_mul]
    _ = w ^ (-q) * (w ^ q * Real.exp (-x)) * F (w⁻¹ * Real.exp (x / q)) := by ring
    _ = _ := by rw [← e]; field_simp

lemma fF_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ fF x := by
  have := klFun_nonneg (by linarith : (0 : ℝ) ≤ 1 + x)
  rw [klFun_apply] at this; unfold fF; linarith
lemma fR_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ fR x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
  unfold fR; linarith

/-- The constants of `thm:marginal_kl_exact`, `s ≥ 2√2` (`w = ω ≥ 3`, `q = ω/(ω-1)`). -/
lemma crit_constants {w : ℝ} (hw : 2 < w) :
    ∫ x, Real.exp (-x) * fF (w⁻¹ * Real.exp (x * (1 - w⁻¹)))
      = (w - 1) * w ^ (-(w / (w - 1))) * (Real.pi / Real.sin (Real.pi / (w - 1))) ∧
    ∫ x, Real.exp (-x) * fR (w⁻¹ * Real.exp (x * (1 - w⁻¹)))
      = w ^ (-(w / (w - 1))) * (Real.pi / Real.sin (Real.pi / (w - 1))) := by
  have hw0 : 0 < w := by linarith
  have hw1 : 0 < w - 1 := by linarith
  set b := 1 / (w - 1) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b < 1 := by rw [hb, div_lt_one hw1]; linarith
  have hq : w / (w - 1) = b + 1 := by rw [hb]; field_simp; ring
  have hsin : 0 < Real.sin (Real.pi * b) :=
    Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) (by nlinarith [Real.pi_pos])
  have hpi := Real.pi_pos
  have e : ∀ x : ℝ, x * (1 - w⁻¹) = x / (b + 1) := fun x => by rw [← hq]; field_simp
  have e2 : Real.pi / (w - 1) = Real.pi * b := by rw [hb]; ring
  have e3 : w - 1 = 1 / b := by rw [hb]; field_simp
  simp_rw [e]
  rw [e2, hq, exp_subst (F := fF) (by linarith) hw0 (by positivity) (fun x hx => fF_nonneg hx) (by unfold fF; fun_prop)
      (mellin_fF hb0 hb1),
    exp_subst (F := fR) (by linarith) hw0 (by positivity) (fun x hx => fR_nonneg hx) (by unfold fR; fun_prop)
      (mellin_fR hb0 hb1), e3]
  constructor <;> field_simp

/-! ### Sharp constant, `s ≥ 2√2` -/

lemma lik_even (hz : 0 ≤ z) (y : ℝ) : lik s z (-y) = lik s z y := by
  rw [(lik_cosh hz (-y)).2, (lik_cosh hz y).2]
  congr 1; funext u; rw [mul_neg, Real.cosh_neg]

lemma phi_le_one (x : ℝ) : phi x ≤ 1 := by
  unfold phi
  have h1 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    apply Real.one_le_sqrt.2
    have := Real.pi_gt_three; linarith
  have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
    _ = 1 := one_mul 1

/-- Beyond `z/s`: `lik = 1 + e^Λ/ω` up to an explicit small error. -/
lemma lik_approx (hs : 0 < s) (hz : 0 < z) {y : ℝ} (hy0 : 0 < y) (hy : z ≤ s * y) :
    |lik s z y - 1 - Real.exp (Lam s z y) / om s| ≤ 1 / z ^ 2 + 1 / (s * y) := by
  have hw := om_pos s
  set v : ℝ≥0 := ⟨(1 + s ^ 2)⁻¹, by positivity⟩ with hv
  have hvc : (v : ℝ) = (1 + s ^ 2)⁻¹ := rfl
  have hv0 : v ≠ 0 := by
    intro h; have h1 := congrArg NNReal.toReal h
    rw [hvc] at h1; have : 0 < (1 + s ^ 2)⁻¹ := by positivity
    simp at h1; nlinarith [sq_nonneg s]
  set c := z + (s * y - z) / (1 + s ^ 2) with hc
  obtain ⟨i1, i2⟩ := integral_ratio c hv0
  have hLam : Lam s z y = -z ^ 2 / 2 + (s * y - z) ^ 2 / (2 * (1 + s ^ 2)) := by
    unfold Lam; rw [abs_of_nonneg hy0.le, max_eq_left (by linarith)]
  have eT : ∀ u, Real.exp (Lam s z y) * Real.exp (u ^ 2 / 2 - (u - c) ^ 2 / (2 * v))
      = Real.exp (s * (u - z) * y - (s * (u - z)) ^ 2 / 2) := by
    intro u; rw [← Real.exp_add]; congr 1; rw [hLam, hvc, hc]; field_simp; ring
  have iT : Integrable (fun u => Real.exp (s * (u - z) * y - (s * (u - z)) ^ 2 / 2)) gam :=
    (i1.const_mul (Real.exp (Lam s z y))).congr (ae_of_all _ eT)
  have eT2 : ∫ u, Real.exp (s * (u - z) * y - (s * (u - z)) ^ 2 / 2) ∂gam = Real.exp (Lam s z y) / om s := by
    simp_rw [← eT]
    rw [integral_const_mul, i2, hvc, Real.sqrt_inv, div_eq_mul_inv]; rfl
  have iL := lik_integrable (s := s) hz.le y
  have hsy : 0 < s * y := by positivity
  -- pointwise error
  let e2 : ℝ → ℝ := fun u => (Iic z).indicator (fun u => Real.exp (s * y * u) * Real.exp (-(s * y * z))) u
  have hpt : ∀ u, ‖Real.exp (s * S z u * y - (s * S z u) ^ 2 / 2) - 1 - Real.exp (s * (u - z) * y - (s * (u - z)) ^ 2 / 2)‖
      ≤ 1 / z ^ 2 * u ^ 2 + e2 u := by
    intro u
    have hE := Real.exp_pos (s * (u - z) * y - (s * (u - z)) ^ 2 / 2)
    have hle : Real.exp (s * (u - z) * y - (s * (u - z)) ^ 2 / 2) ≤ Real.exp (s * y * u) * Real.exp (-(s * y * z)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith [sq_nonneg (s * (u - z))]
    have hu2 : z < |u| → 1 ≤ 1 / z ^ 2 * u ^ 2 := by
      intro h
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul, ← sq_abs u]
      exact pow_le_pow_left₀ hz.le h.le 2
    have hu0 : 0 ≤ 1 / z ^ 2 * u ^ 2 := by positivity
    rw [Real.norm_eq_abs]
    rcases le_or_gt |u| z with hu | hu
    · rw [V77Bridge.S_inside hu]
      have h1 := (abs_le.1 hu).2
      simp only [e2, indicator_of_mem (show u ∈ Iic z from h1)]
      simp only [mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        Real.exp_zero, sub_self, zero_sub, abs_neg, abs_of_pos hE]
      linarith
    · have h3 := hu2 hu
      rcases lt_abs.1 hu with h | h
      · rw [V77Bridge.S_above hz.le h]
        simp only [e2, indicator_of_notMem (show u ∉ Iic z from not_le.2 h)]
        rw [show ∀ A : ℝ, A - 1 - A = -1 by intro A; ring]; norm_num; simpa using h3
      · have h' : u < -z := by linarith
        rw [V77Bridge.S_below hz.le h']
        simp only [e2, indicator_of_mem (show u ∈ Iic z from by simp only [mem_Iic]; linarith)]
        have h4 : Real.exp (s * (u + z) * y - (s * (u + z)) ^ 2 / 2) ≤ 1 := by
          apply Real.exp_le_one_iff.2
          have : s * (u + z) * y ≤ 0 := by
            have := mul_nonneg hsy.le (by linarith : 0 ≤ -(u + z)); nlinarith
          nlinarith [sq_nonneg (s * (u + z))]
        have h5 := Real.exp_pos (s * (u + z) * y - (s * (u + z)) ^ 2 / 2)
        rw [abs_le]; constructor <;> linarith
  have h2i : Integrable (fun y : ℝ => y ^ 2) gam := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h2e : ∫ y : ℝ, y ^ 2 ∂gam = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at h
    simpa using h
  have j1 : Integrable e2 volume :=
    (integrable_indicator_iff measurableSet_Iic).2 ((integrableOn_exp_mul_Iic hsy z).mul_const _)
  have j2 : ∫ u, e2 u = 1 / (s * y) := by
    simp only [e2]
    rw [integral_indicator measurableSet_Iic, integral_mul_const, integral_exp_mul_Iic hsy, div_mul_eq_mul_div,
      ← Real.exp_add]; simp
  have e20 : ∀ u, 0 ≤ e2 u := fun u => indicator_nonneg (fun _ _ => by positivity) _
  have e2m : Measurable e2 := Measurable.indicator (by fun_prop) measurableSet_Iic
  have j3 : Integrable e2 gam := by
    refine Integrable.of_bound (C := 1) e2m.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (e20 u)]
    refine indicator_le' (fun u hu => ?_) (fun _ _ => zero_le_one) u
    rw [← Real.exp_add]; apply Real.exp_le_one_iff.2
    have : s * y * u ≤ s * y * z := mul_le_mul_of_nonneg_left hu hsy.le
    linarith
  have j4 : ∫ u, e2 u ∂gam ≤ 1 / (s * y) := by
    rw [integral_gam, ← j2]
    refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (phi_pos u).le (e20 u)) j1 (ae_of_all _ fun u => ?_)
    exact mul_le_of_le_one_left (e20 u) (phi_le_one u)
  have i1' : Integrable (fun u => Real.exp (s * S z u * y - (s * S z u) ^ 2 / 2) - 1) gam := iL.sub (integrable_const _)
  have e1 : lik s z y - 1 - Real.exp (Lam s z y) / om s = ∫ u, (Real.exp (s * S z u * y - (s * S z u) ^ 2 / 2) - 1
      - Real.exp (s * (u - z) * y - (s * (u - z)) ^ 2 / 2)) ∂gam := by
    rw [integral_sub i1' iT, integral_sub iL (integrable_const _), eT2]; simp [lik]
  rw [e1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((h2i.const_mul _).add j3) (ae_of_all _ hpt)).trans ?_
  rw [integral_add' (h2i.const_mul _) j3, integral_const_mul, h2e]; linarith

lemma aa_pos (hs : 0 < s) (hz : 0 < z) : 0 < aa s z := by
  have h1 := s_mul_aa (z := z) hs
  have h2 := om_pos s
  by_contra h; push Not at h
  have : 0 < (om s + 1) * z := by positivity
  nlinarith

/-- `Λ` along `y = a + x/a`. -/
lemma Lam_shift (hs : 0 < s) (hz : 0 < z) {x : ℝ} (h0 : 0 ≤ aa s z + x / aa s z) (h : z ≤ s * (aa s z + x / aa s z)) :
    Lam s z (aa s z + x / aa s z) = x * (1 - (om s)⁻¹) + s ^ 2 * x ^ 2 / (2 * aa s z ^ 2 * om s ^ 2) := by
  have ha := aa_pos hs hz
  have hsa := s_mul_aa (z := z) hs
  have hw := om_pos s
  have hw1 := one_lt_om hs
  have hw2 := om_sq s
  unfold Lam
  rw [abs_of_nonneg h0, max_eq_left (by linarith), ← hw2]
  set a := aa s z
  have e : s * (a + x / a) - z = om s * z + s * x / a := by
    rw [mul_add, hsa]; ring
  have e2 : s * z / a = om s - 1 := by
    rw [div_eq_iff ha.ne']
    have : (om s + 1) * (s * z) = (om s + 1) * ((om s - 1) * a) := by
      linear_combination (-s) * hsa - a * hw2
    exact mul_left_cancel₀ (by linarith) this
  rw [e]
  have e3 : -z ^ 2 / 2 + (om s * z + s * x / a) ^ 2 / (2 * om s ^ 2)
      = x * (s * z / a) / om s + s ^ 2 * x ^ 2 / (2 * a ^ 2 * om s ^ 2) := by field_simp; ring
  rw [e3, e2]; field_simp

/-- Along `y ∈ [z/(2s), a]` the integrand decays at a linear rate away from `a` when `s ≥ 2√2` (region III). -/
lemma steep_exponent (hs : 0 < s) (h : 2 * √2 ≤ s) (hz : 0 < z) {y : ℝ} (hy1 : z / (2 * s) ≤ y) (hy2 : y ≤ aa s z) :
    2 * Lam s z y ≤ y ^ 2 / 2 - aa s z ^ 2 / 2 - 1 / (8 * (om s + 1) ^ 2) * (aa s z * (aa s z - y)) := by
  have ha := aa_pos hs hz
  have hsa := s_mul_aa (z := z) hs
  have hw := one_lt_om hs
  have hw2 := om_sq s
  have hdom := (tail_dominates_iff hs hz).2 h
  have hw3 : 3 ≤ om s := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, h2] at this
    nlinarith
  have hy0 : 0 ≤ y := le_trans (by positivity) hy1
  set a := aa s z with haa
  set t0 := z / s with ht0
  have hst0 : s * t0 = z := by rw [ht0]; field_simp
  have hat : a = (om s + 1) * t0 := by
    have : s * a = s * ((om s + 1) * t0) := by linear_combination hsa - (om s + 1) * hst0
    exact mul_left_cancel₀ hs.ne' this
  have ht00 : 0 < t0 := by positivity
  have e1 : 1 / (8 * (om s + 1) ^ 2) * (a * (a - y)) = t0 ^ 2 / 8 * ((a - y) / a) := by
    have : om s + 1 ≠ 0 := by linarith
    rw [show 1 / (8 * (om s + 1) ^ 2) * (a * (a - y)) = a ^ 2 / (8 * (om s + 1) ^ 2) * ((a - y) / a) by field_simp]
    congr 1; rw [hat]; field_simp
  rw [e1]
  have hfr0 : 0 ≤ (a - y) / a := div_nonneg (by linarith) ha.le
  have hfr1 : (a - y) / a ≤ 1 := by rw [div_le_one ha]; linarith
  have ht2 : 0 < t0 ^ 2 := by positivity
  unfold Lam
  rw [abs_of_nonneg hy0]
  rcases le_total (s * y) z with hc | hc
  · rw [max_eq_right (by linarith)]
    have h1 : (z / (2 * s)) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hy1 2
    have h2 : (z / (2 * s)) ^ 2 = t0 ^ 2 / 4 := by rw [ht0]; field_simp; norm_num
    rw [h2] at h1
    have h3 : t0 ^ 2 / 8 * ((a - y) / a) ≤ t0 ^ 2 / 8 * 1 := by gcongr
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
    linarith
  · rw [max_eq_left (by linarith)]
    set k := 1 / 2 - s ^ 2 / (1 + s ^ 2) with hk
    have h1s : 0 < 1 + s ^ 2 := by positivity
    have hk0 : k ≤ 0 := by
      have : 1 / 2 ≤ s ^ 2 / (1 + s ^ 2) := by rw [div_le_div_iff₀ (by norm_num) h1s]; nlinarith
      linarith
    have hH : ∀ x, x ^ 2 / 2 + z ^ 2 - (s * x - z) ^ 2 / (1 + s ^ 2)
        = z ^ 2 + t0 ^ 2 / 2 + (x - t0) * (t0 + k * (x - t0)) := by
      intro x; rw [hk, ← hst0]; field_simp; ring
    have hHa : a ^ 2 / 2 + z ^ 2 - (s * a - z) ^ 2 / (1 + s ^ 2) = a ^ 2 / 2 := by
      rw [hsa, ← hw2]; have := om_pos s; field_simp; ring
    have e0 : 2 * (-z ^ 2 / 2 + (s * y - z) ^ 2 / (2 * (1 + s ^ 2)))
        = y ^ 2 / 2 - (y ^ 2 / 2 + z ^ 2 - (s * y - z) ^ 2 / (1 + s ^ 2)) := by field_simp; ring
    rw [e0, hH]
    rw [hH] at hHa
    have hd : 0 ≤ y - t0 := by rw [sub_nonneg, ht0, div_le_iff₀ hs]; linarith
    have hD : 0 < a - t0 := by rw [hat]; nlinarith
    set X := z ^ 2 + t0 ^ 2 / 2 - a ^ 2 / 2 with hX
    have hX0 : t0 ^ 2 / 2 ≤ X := by linarith
    have h5 : (a - t0) * (t0 + k * (a - t0)) = -X := by linarith
    have h6 : t0 + k * (a - t0) ≤ t0 + k * (y - t0) := by nlinarith
    have h7 : (y - t0) * (t0 + k * (a - t0)) ≤ (y - t0) * (t0 + k * (y - t0)) := mul_le_mul_of_nonneg_left h6 hd
    have h8 : (y - t0) * (t0 + k * (a - t0)) = X * ((a - y) / (a - t0)) - X := by
      have : t0 + k * (a - t0) = -X / (a - t0) := by rw [eq_div_iff hD.ne']; linarith
      rw [this]; field_simp; ring
    have h9 : t0 ^ 2 / 8 * ((a - y) / a) ≤ X * ((a - y) / (a - t0)) := by
      have h10 : (a - y) / a ≤ (a - y) / (a - t0) :=
        div_le_div_of_nonneg_left (by linarith) hD (by linarith)
      exact mul_le_mul (by linarith) h10 hfr0 (by linarith)
    linarith

lemma y_ratio (hs : 0 < s) (x : ℝ) :
    Tendsto (fun z => (aa s z + x / aa s z) / z) atTop (𝓝 ((om s + 1) / s)) := by
  have hp : 0 < (om s + 1) / s := by have := om_pos s; positivity
  have h := (const_div_sq (x / ((om s + 1) / s))).const_add ((om s + 1) / s)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with z hz
  rw [aa_eq hs]; field_simp

lemma ev_region (hs : 0 < s) (x : ℝ) {m : ℝ} (hm : m < (om s + 1) / s) :
    ∀ᶠ z in atTop, 0 < z ∧ m * z ≤ aa s z + x / aa s z := by
  filter_upwards [(y_ratio hs x).eventually_const_le hm, eventually_gt_atTop 0] with z h hz
  exact ⟨hz, by rwa [le_div_iff₀ hz] at h⟩

lemma aa_atTop (hs : 0 < s) : Tendsto (aa s) atTop atTop := by
  have hp : 0 < (om s + 1) / s := by have := om_pos s; positivity
  exact (tendsto_id.const_mul_atTop hp).congr fun z => (aa_eq hs).symm

lemma lik_shift_lim (hs : 0 < s) (x : ℝ) :
    Tendsto (fun z => lik s z (aa s z + x / aa s z)) atTop (𝓝 (1 + (om s)⁻¹ * Real.exp (x * (1 - (om s)⁻¹)))) := by
  have hw := om_pos s
  have hev := ev_region hs x (m := 1 / s) (by gcongr; linarith)
  have h1 : Tendsto (fun z : ℝ => 1 / z ^ 2 + 1 / z) atTop (𝓝 0) := by
    have := (const_div_sq 1).add (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun z : ℝ => 1 / id z) atTop (𝓝 0))
    simpa using this
  have h2 : Tendsto (fun z => lik s z (aa s z + x / aa s z) - 1 - Real.exp (Lam s z (aa s z + x / aa s z)) / om s)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hev] with z ⟨hz, h⟩
    have h0 : 0 < aa s z + x / aa s z := lt_of_lt_of_le (by positivity) h
    have h3 : z ≤ s * (aa s z + x / aa s z) := by
      have := mul_le_mul_of_nonneg_left h hs.le
      rwa [← mul_assoc, mul_one_div_cancel hs.ne', one_mul] at this
    refine (lik_approx hs hz h0 h3).trans ?_
    gcongr
  have h4 : Tendsto (fun z => Lam s z (aa s z + x / aa s z)) atTop (𝓝 (x * (1 - (om s)⁻¹))) := by
    have := ((const_div_sq (s ^ 2 * x ^ 2 / (2 * om s ^ 2))).comp (aa_atTop hs)).const_add (x * (1 - (om s)⁻¹))
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [hev] with z ⟨hz, h⟩
    have h0 : 0 < aa s z + x / aa s z := lt_of_lt_of_le (by positivity) h
    have h3 : z ≤ s * (aa s z + x / aa s z) := by
      have := mul_le_mul_of_nonneg_left h hs.le
      rwa [← mul_assoc, mul_one_div_cancel hs.ne', one_mul] at this
    rw [Lam_shift hs hz h0.le h3]
    simp only [Function.comp]
    have := aa_pos hs hz
    congr 1; field_simp
  have h5 := (h2.add (((Real.continuous_exp.tendsto _).comp h4).div_const (om s))).const_add 1
  have e : 1 + (0 + Real.exp (x * (1 - (om s)⁻¹)) / om s) = 1 + (om s)⁻¹ * Real.exp (x * (1 - (om s)⁻¹)) := by
    rw [zero_add]; ring
  rw [e] at h5
  exact h5.congr fun z => by simp only [Function.comp]; ring

lemma lik2_shift_lim (hs : 0 < s) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (x : ℝ) :
    Tendsto (fun z => lik (r * s) (z / r) (aa s z + x / aa s z)) atTop (𝓝 1) := by
  have hw := one_lt_om hs
  have hw2 := om_sq s
  have hrs : 0 < r * s := by positivity
  let L : ℝ → ℝ := fun t => -(1 / r) ^ 2 / 2 + (max (r * s * t - 1 / r) 0) ^ 2 / (2 * (1 + (r * s) ^ 2))
  have hLc : Continuous L := by fun_prop
  set α := (om s + 1) / s with hα
  have hsα : s * α = om s + 1 := by rw [hα]; field_simp
  have hL : L α < 0 := by
    simp only [L]
    have h1 : r * s * α = r * (om s + 1) := by rw [mul_assoc, hsα]
    rw [h1]
    have h1s : 0 < 1 + (r * s) ^ 2 := by positivity
    have h2 : (max (r * (om s + 1) - 1 / r) 0) ^ 2 < (1 + (r * s) ^ 2) / r ^ 2 := by
      rcases le_total (r * (om s + 1) - 1 / r) 0 with h | h
      · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
      · rw [max_eq_left h, lt_div_iff₀ (by positivity)]
        have e : (r * (om s + 1) - 1 / r) ^ 2 * r ^ 2 = (r ^ 2 * (om s + 1) - 1) ^ 2 := by field_simp
        have e3 : (r * s) ^ 2 = r ^ 2 * (om s ^ 2 - 1) := by rw [hw2]; ring
        rw [e, e3]
        have hr2 : 0 < r ^ 2 := by positivity
        have hr3 : r ^ 2 < 1 := by nlinarith
        have h4 : 1 + r ^ 2 * (om s ^ 2 - 1) - (r ^ 2 * (om s + 1) - 1) ^ 2 = r ^ 2 * (om s + 1) ^ 2 * (1 - r ^ 2) := by
          ring
        have h5 : 0 < r ^ 2 * (om s + 1) ^ 2 * (1 - r ^ 2) := by
          have : 0 < om s + 1 := by linarith
          have : 0 < 1 - r ^ 2 := by linarith
          positivity
        linarith
    have h3 : (max (r * (om s + 1) - 1 / r) 0) ^ 2 / (2 * (1 + (r * s) ^ 2)) < (1 / r) ^ 2 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      calc _ < _ := h2
        _ = _ := by field_simp
    linarith
  have hy : Tendsto (fun z => |aa s z + x / aa s z| / z) atTop (𝓝 α) := by
    refine (y_ratio hs x).congr' ?_
    filter_upwards [ev_region hs x (m := 0) (by have := om_pos s; positivity)] with z ⟨_, h⟩
    rw [abs_of_nonneg (by linarith)]
  have h1 := ((hLc.tendsto α).comp hy).eventually_le_const (by linarith : L α < L α / 2)
  have h2 : Tendsto (fun z : ℝ => 2 * Real.exp (-(-(L α / 2) * z ^ 2))) atTop (𝓝 (2 * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by linarith))).const_mul 2
  rw [mul_zero] at h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [h1, eventually_gt_atTop 0] with z hz1 hz
  have hzr : 0 ≤ z / r := by positivity
  set y := aa s z + x / aa s z
  have e : Lam (r * s) (z / r) y = z ^ 2 * L (|y| / z) := by
    simp only [L, Lam]
    have : r * s * |y| - z / r = z * (r * s * (|y| / z) - 1 / r) := by field_simp
    rw [this]
    have h3 : max (z * (r * s * (|y| / z) - 1 / r)) 0 = z * max (r * s * (|y| / z) - 1 / r) 0 := by
      rw [mul_max_of_nonneg _ _ hz.le, mul_zero]
    rw [h3]; ring
  have h3 : Real.exp (Lam (r * s) (z / r) y) ≤ Real.exp (-(-(L α / 2) * z ^ 2)) := by
    apply Real.exp_le_exp.2; rw [e]
    have := mul_le_mul_of_nonneg_left hz1 (sq_nonneg z)
    simp only [Function.comp] at this; linarith
  have h4 := lik_le hrs.le hzr y
  have h5 := lik_ge (s := r * s) hzr y
  have h6 := Real.exp_le_exp.2 (Lam_ge (r * s) (z / r) y)
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

lemma poly_exp_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => 32 * (3 + |x| + |x| ^ 2) * Real.exp (-(c * |x|))) := by
  have h : ∀ n : ℕ, Integrable (fun x : ℝ => |x| ^ n * Real.exp (-(c * |x|))) := fun n => by
    refine Integrable.of_integral_ne_zero ?_
    rw [integral_comp_abs (f := fun x : ℝ => x ^ n * Real.exp (-(c * x))), gamma_int hc n]; positivity
  refine (((h 0).const_mul 96).add (((h 1).const_mul 32).add ((h 2).const_mul 32))).congr (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply]; ring

lemma phi_shift {a : ℝ} (ha : 0 < a) (x : ℝ) : phi (a + x / a) = phi a * Real.exp (-x - x ^ 2 / (2 * a ^ 2)) := by
  unfold phi; rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring

set_option maxHeartbeats 1000000 in
/-- Domination of the rescaled integrand near `y = a` (regions III and IV). -/
lemma crit_dom (hs : 0 < s) (h : 2 * √2 ≤ s) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hz : 0 < z)
    (ha1 : 1 ≤ aa s z) {k : ℝ → ℝ} (hk0 : ∀ y, 0 ≤ k y)
    (hq : ∀ y, k y ≤ 2 * (lik s z y - lik (r * s) (z / r) y) ^ 2)
    (ht : ∀ y, aa s z ≤ y → k y ≤ 3 * Real.exp (Lam s z y) * (3 + Lam s z y)) (x : ℝ) :
    ‖{y : ℝ | z / (2 * s) ≤ y}.indicator k (aa s z + x / aa s z) * Real.exp (-x - x ^ 2 / (2 * aa s z ^ 2))‖
      ≤ 32 * (3 + |x| + |x| ^ 2) * Real.exp (-(min (1 / (8 * (om s + 1) ^ 2)) (om s)⁻¹ * |x|)) := by
  have hrs : 0 < r * s := by positivity
  have hw := one_lt_om hs
  have hw2 := om_sq s
  set c₁ := 1 / (8 * (om s + 1) ^ 2) with hc1
  have hc10 : 0 < c₁ := by have : 0 < om s + 1 := by linarith
                           positivity
  set c := min c₁ (om s)⁻¹ with hc
  have hc0 : 0 < c := lt_min hc10 (by positivity)
  have ha := aa_pos hs hz
  by_cases hy : z / (2 * s) ≤ aa s z + x / aa s z
  swap
  · rw [indicator_of_notMem (by simpa using hy), zero_mul, norm_zero]; positivity
  rw [indicator_of_mem (show aa s z + x / aa s z ∈ {y : ℝ | z / (2 * s) ≤ y} from hy), Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hk0 _) (Real.exp_pos _).le)]
  have hy0 : 0 ≤ aa s z + x / aa s z := le_trans (by positivity) hy
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hya : aa s z ≤ aa s z + x / aa s z := by have := div_nonneg hx ha.le; linarith
    have hzy : z ≤ s * (aa s z + x / aa s z) := by
      have h1 := mul_le_mul_of_nonneg_left hya hs.le
      rw [s_mul_aa hs] at h1; nlinarith
    have hL := Lam_shift hs hz hy0 hzy
    have ht' := ht _ hya
    set Λ := Lam s z (aa s z + x / aa s z) with hΛ
    have hsw : s ^ 2 ≤ om s ^ 2 := by rw [hw2]; linarith
    have q1 : s ^ 2 * x ^ 2 / (2 * aa s z ^ 2 * om s ^ 2) ≤ x ^ 2 / (2 * aa s z ^ 2) := by
      have hw0 := om_pos s
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ x ^ 2 * (2 * aa s z ^ 2) := by positivity
      nlinarith
    have q2 : x ^ 2 / (2 * aa s z ^ 2) ≤ x ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ aa s z ^ 2 := one_le_pow₀ ha1
      nlinarith [sq_nonneg x]
    have hinv : 0 < (om s)⁻¹ := by have := om_pos s; positivity
    have hinv1 : (om s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw
    have q3 : Λ ≤ x + x ^ 2 := by rw [hL]; nlinarith [mul_nonneg hx hinv.le]
    have q0 : 0 ≤ Λ := by
      rw [hL]; have : 0 ≤ x * (1 - (om s)⁻¹) := mul_nonneg hx (by linarith)
      positivity
    have q4 : Λ + (-x - x ^ 2 / (2 * aa s z ^ 2)) ≤ -(c * x) := by
      have : c * x ≤ (om s)⁻¹ * x := mul_le_mul_of_nonneg_right (min_le_right _ _) hx
      rw [hL]; nlinarith
    calc _ ≤ 3 * Real.exp Λ * (3 + Λ) * Real.exp (-x - x ^ 2 / (2 * aa s z ^ 2)) :=
          mul_le_mul_of_nonneg_right ht' (Real.exp_pos _).le
      _ = 3 * (3 + Λ) * Real.exp (Λ + (-x - x ^ 2 / (2 * aa s z ^ 2))) := by rw [Real.exp_add]; ring
      _ ≤ 32 * (3 + x + x ^ 2) * Real.exp (-(c * x)) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 q4) (Real.exp_pos _).le (by positivity)
          nlinarith [sq_nonneg x]
  · rw [abs_of_nonpos hx]
    have hya : aa s z + x / aa s z ≤ aa s z := by have := div_nonpos_of_nonpos_of_nonneg hx ha.le; linarith
    have hst := steep_exponent hs h hz hy hya
    set y := aa s z + x / aa s z with hyd
    set Λ := Lam s z y with hΛ
    have e1 : aa s z * (aa s z - y) = -x := by rw [hyd]; field_simp; ring
    have e3 : y ^ 2 / 2 - aa s z ^ 2 / 2 = -(-x - x ^ 2 / (2 * aa s z ^ 2)) := by rw [hyd]; field_simp; ring
    rw [e1, e3] at hst
    have hzr : 0 ≤ z / r := by positivity
    have hzr' : z ≤ z / r := by rw [le_div_iff₀ hr]; nlinarith
    have h4 : |lik s z y - lik (r * s) (z / r) y| ≤ 4 * Real.exp Λ := by
      have h1 := lik_le hs.le hz.le y
      have h2 := lik_ge (s := s) hz.le y
      have h3 := Real.exp_le_exp.2 (Lam_ge s z y)
      have g1 := lik_le hrs.le hzr y
      have g2 := lik_ge (s := r * s) hzr y
      have g3 : Real.exp (-(z / r) ^ 2 / 2) ≤ Real.exp (-z ^ 2 / 2) := by
        apply Real.exp_le_exp.2; nlinarith
      have g4 := Real.exp_le_exp.2 (Lam_second_le hs hz.le hr hr1.le y)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
    rw [sq_abs] at h5
    have h6 : (4 * Real.exp Λ) ^ 2 = 16 * Real.exp (2 * Λ) := by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num
    rw [h6] at h5
    have h7 : k y ≤ 32 * Real.exp (2 * Λ) := (hq y).trans (by linarith)
    have h8 : 2 * Λ + (-x - x ^ 2 / (2 * aa s z ^ 2)) ≤ -(c * -x) := by
      have : c * -x ≤ c₁ * -x := mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      linarith
    calc _ ≤ 32 * Real.exp (2 * Λ) * Real.exp (-x - x ^ 2 / (2 * aa s z ^ 2)) :=
          mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
      _ = 32 * Real.exp (2 * Λ + (-x - x ^ 2 / (2 * aa s z ^ 2))) := by rw [Real.exp_add]; ring
      _ ≤ 32 * (3 + -x + (-x) ^ 2) * Real.exp (-(c * -x)) := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 h8) (Real.exp_pos _).le (by nlinarith [sq_nonneg x])
          nlinarith [sq_nonneg x]

/-- The core `|y| < z/(2s)` is negligible at and above the threshold. -/
lemma crit_core_small (hs : 0 < s) (h : 2 * √2 ≤ s) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {k : ℝ → ℝ → ℝ}
    (hk0 : ∀ z y, 0 < z → 0 ≤ k z y) (hint : ∀ᶠ z in atTop, Integrable (k z) gam)
    (hkq : ∀ᶠ z in atTop, ∀ y, k z y ≤ 2 * (lik s z y - lik (r * s) (z / r) y) ^ 2) :
    Tendsto (fun z => (∫ y in {y : ℝ | |y| < z / (2 * s)}, k z y ∂gam) / (phi (aa s z) / aa s z)) atTop (𝓝 0) := by
  have hrs : 0 < r * s := by positivity
  have hw := one_lt_om hs
  have hw2 := om_sq s
  obtain ⟨i4, -⟩ := gam_four
  let K : ℝ → Set ℝ := fun z => {y | |y| < z / (2 * s)}
  have hKm : ∀ z, MeasurableSet (K z) := fun z => measurableSet_lt (by fun_prop) measurable_const
  have hratio : ∀ᶠ z in atTop, Pii (r * s) (z / r) ≤ Pii s z := by
    filter_upwards [(Pii_ratio hs hr hr1).eventually_le_const zero_lt_one, eventually_gt_atTop 0] with z h1 hz
    rwa [div_le_one (Pii_pos hs hz)] at h1
  have cb : ∀ᶠ z in atTop, ∀ y ∈ K z, k z y ≤ 8 * (1 / 2 + 4 * y ^ 2) ^ 2 * Pii s z ^ 2 := by
    filter_upwards [hkq, hratio, eventually_gt_atTop 0] with z hq hPr hz y hy
    have hy' : |y| < z / (2 * s) := hy
    have hzr : 0 < z / r := by positivity
    have g1 : s * |y| ≤ z / 2 := by rw [lt_div_iff₀ (by positivity)] at hy'; linarith
    have g2 : r * s * |y| ≤ z / r / 2 := by
      have hzr' : z ≤ z / r := by rw [le_div_iff₀ hr]; nlinarith
      have : r * (s * |y|) ≤ 1 * (s * |y|) := mul_le_mul_of_nonneg_right hr1.le (by positivity)
      linarith
    have b1 := lik_core_bound hs hz g1
    have b2 := lik_core_bound hrs hzr g2
    have hP := Pii_pos hs hz
    have hn : 0 ≤ 1 / 2 + 4 * y ^ 2 := by positivity
    have b3 := b2.trans (mul_le_mul_of_nonneg_left hPr hn)
    have b4 : |lik s z y - lik (r * s) (z / r) y| ≤ 2 * ((1 / 2 + 4 * y ^ 2) * Pii s z) := by
      rw [abs_le] at b1 b3 ⊢; constructor <;> linarith [b1.1, b1.2, b3.1, b3.2]
    refine (hq y).trans ?_
    rw [← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) b4 2
    nlinarith
  -- the core is negligible
  set M := ∫ y : ℝ, 8 * (1 / 2 + 4 * y ^ 2) ^ 2 ∂gam with hM
  have hM0 : 0 ≤ M := integral_nonneg fun y => by positivity
  have hlim0 : Tendsto (fun z : ℝ => M * (16 * s ^ 4 * ((om s + 1) / s)) / z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ hlim0
  · filter_upwards [eventually_gt_atTop 0] with z hz
    have := aa_pos hs hz; have := phi_pos (aa s z)
    exact div_nonneg (integral_nonneg fun y => hk0 z y hz) (by positivity)
  · filter_upwards [cb, hint, eventually_ge_atTop 1] with z hb hi hz1
    have hz : 0 < z := by linarith
    have ha := aa_pos hs hz
    have hph := phi_pos (aa s z)
    have hph1 := phi_pos z
    have h1 : ∫ y in K z, k z y ∂gam ≤ M * Pii s z ^ 2 := by
      rw [hM, ← integral_mul_const]
      refine (setIntegral_mono_on hi.integrableOn ((i4.const_mul 8).mul_const _).integrableOn (hKm z) hb).trans ?_
      exact setIntegral_le_integral ((i4.const_mul 8).mul_const _) (ae_of_all _ fun y => by positivity)
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    have h2 : phi z ^ 2 ≤ phi (aa s z) := by
      have hd := (tail_dominates_iff hs hz).2 h
      have e1 : Real.exp (-z ^ 2 / 2) ^ 2 ≤ Real.exp (-(aa s z) ^ 2 / 2) := by
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.2; push_cast; linarith
      have e2 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
        have := phi_le_one 0; simpa [phi] using this
      have e3 : 0 < (√(2 * Real.pi))⁻¹ := by positivity
      unfold phi; rw [mul_pow]
      exact mul_le_mul (by nlinarith) e1 (by positivity) e3.le
    have h3 : M * (16 * s ^ 4 * ((om s + 1) / s)) / z * (phi (aa s z) / aa s z) = M * (16 * s ^ 4 * phi (aa s z) / z ^ 2) := by
      rw [aa_eq hs]; have : 0 < om s + 1 := by linarith
      field_simp
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    have h4 : Pii s z ^ 2 = 16 * s ^ 4 * phi z ^ 2 / z ^ 6 := by unfold Pii; ring
    rw [h4]
    have h5 : z ^ 2 ≤ z ^ 6 := pow_le_pow_right₀ hz1 (by norm_num)
    gcongr

/-- Common part of the sharp asymptotics at and above the threshold. -/
lemma crit_core (hs : 0 < s) (h : 2 * √2 ≤ s) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {k : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    (hkm : ∀ z, 0 < z → Measurable (k z)) (hk0 : ∀ z y, 0 < z → 0 ≤ k z y) (hke : ∀ z y, 0 < z → k z (-y) = k z y)
    (hint : ∀ᶠ z in atTop, Integrable (k z) gam)
    (hkq : ∀ᶠ z in atTop, ∀ y, k z y ≤ 2 * (lik s z y - lik (r * s) (z / r) y) ^ 2)
    (htail : ∀ᶠ z in atTop, ∀ y, aa s z ≤ y → k z y ≤ 3 * Real.exp (Lam s z y) * (3 + Lam s z y))
    (hlim : ∀ x, Tendsto (fun z => k z (aa s z + x / aa s z)) atTop (𝓝 (F x))) :
    Tendsto (fun z => (∫ y, k z y ∂gam) / (phi (aa s z) / aa s z)) atTop (𝓝 (2 * ∫ x, Real.exp (-x) * F x)) := by
  have hrs : 0 < r * s := by positivity
  have hw := one_lt_om hs
  have hw2 := om_sq s
  obtain ⟨i4, -⟩ := gam_four
  let K : ℝ → Set ℝ := fun z => {y | |y| < z / (2 * s)}
  have hKm : ∀ z, MeasurableSet (K z) := fun z => measurableSet_lt (by fun_prop) measurable_const
  have L1 := crit_core_small hs h hr hr1 hk0 hint hkq
  -- the part near `a`
  let g : ℝ → ℝ → ℝ := fun z x => {y : ℝ | z / (2 * s) ≤ y}.indicator (k z) (aa s z + x / aa s z)
    * Real.exp (-x - x ^ 2 / (2 * aa s z ^ 2))
  have hHm : ∀ z : ℝ, MeasurableSet {y : ℝ | z / (2 * s) ≤ y} := fun z => measurableSet_Ici
  have e2 : ∀ z, 0 < z → (∫ y in (K z)ᶜ, k z y ∂gam) / (phi (aa s z) / aa s z) = 2 * ∫ x, g z x := by
    intro z hz
    have ha := aa_pos hs hz
    have hph := phi_pos (aa s z)
    have hz2 : 0 < z / (2 * s) := by positivity
    let Φ : ℝ → ℝ := fun y => phi y * {y : ℝ | z / (2 * s) ≤ y}.indicator (k z) y
    have a1 : ∫ y in (K z)ᶜ, k z y ∂gam = ∫ y, Φ |y| := by
      rw [← integral_indicator (hKm z).compl, integral_gam]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have b1 : phi |y| = phi y := by unfold phi; rw [sq_abs]
      have b2 : k z |y| = k z y := by
        rcases abs_choice y with h | h <;> rw [h]
        exact hke z y hz
      simp only [Φ, b1]
      by_cases hy : y ∈ K z
      · rw [indicator_of_notMem (by simpa using hy), indicator_of_notMem (by
          have : |y| < z / (2 * s) := hy
          simpa using this)]
      · rw [indicator_of_mem (by simpa using hy), indicator_of_mem (by
          have : ¬ |y| < z / (2 * s) := hy
          simpa using this), b2]
    have a2 : ∫ y in Ioi (0 : ℝ), Φ y = ∫ y, Φ y := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      have : y ≤ 0 := by simpa using hy
      simp only [Φ]; rw [indicator_of_notMem (by simp; linarith), mul_zero]
    have a3 : ∫ y, Φ y = (aa s z)⁻¹ * ∫ x, Φ (aa s z + x / aa s z) := by
      have b1 := integral_add_left_eq_self (μ := volume) (fun y => Φ y) (aa s z)
      have b2 := Measure.integral_comp_div (fun y => Φ (aa s z + y)) (aa s z)
      rw [b2, b1, abs_of_pos ha, smul_eq_mul, inv_mul_cancel_left₀ ha.ne']
    have a4 : ∀ x, Φ (aa s z + x / aa s z) = phi (aa s z) * g z x := fun x => by
      simp only [Φ, g]; rw [phi_shift ha]; ring
    rw [a1, integral_comp_abs, a2, a3]
    simp_rw [a4]
    rw [integral_const_mul]; field_simp
  set c₁ := 1 / (8 * (om s + 1) ^ 2) with hc1
  have hc10 : 0 < c₁ := by have : 0 < om s + 1 := by linarith
                           positivity
  set c := min c₁ (om s)⁻¹ with hc
  have hc0 : 0 < c := lt_min hc10 (by positivity)
  have L2 : Tendsto (fun z => ∫ x, g z x) atTop (𝓝 (∫ x, Real.exp (-x) * F x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ => 32 * (3 + |x| + |x| ^ 2) * Real.exp (-(c * |x|))) ?_ ?_ (poly_exp_abs hc0) (ae_of_all _ fun x => ?_)
    · filter_upwards [eventually_gt_atTop 0] with z hz
      have m1 : Measurable ({y : ℝ | z / (2 * s) ≤ y}.indicator (k z)) := (hkm z hz).indicator (hHm z)
      have m2 : Measurable fun x : ℝ => aa s z + x / aa s z := by fun_prop
      exact ((m1.comp m2).mul (by fun_prop)).aestronglyMeasurable
    · filter_upwards [hkq, htail, ev_quarter, eventually_gt_atTop 0, (aa_atTop hs).eventually_ge_atTop 1] with
        z hq ht hz4 hz ha1
      exact ae_of_all _ fun x => crit_dom hs h hr hr1 hz ha1 (fun y => hk0 z y hz) hq ht x
    · have h1 : Tendsto (fun z => Real.exp (-x - x ^ 2 / (2 * aa s z ^ 2))) atTop (𝓝 (Real.exp (-x - 0))) := by
        refine (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.sub ?_)
        refine ((const_div_sq (x ^ 2 / 2)).comp (aa_atTop hs)).congr fun z => ?_
        simp only [Function.comp]; rw [div_div]
      have h2 := (hlim x).mul h1
      rw [sub_zero, mul_comm] at h2
      refine h2.congr' ?_
      filter_upwards [ev_region hs x (m := 1 / (2 * s)) (by
        rw [div_lt_div_iff₀ (by positivity) hs]; nlinarith)] with z ⟨hz, h3⟩
      simp only [g]
      rw [indicator_of_mem]
      change z / (2 * s) ≤ _
      rw [div_eq_inv_mul, ← one_div]; exact h3
  have L3 := L1.add (L2.const_mul 2)
  rw [zero_add] at L3
  refine L3.congr' ?_
  filter_upwards [hint, eventually_gt_atTop 0] with z hi hz
  rw [← e2 z hz, ← add_div, integral_add_compl (hKm z) hi]

/-- Upper bound for `q klFun(p/q)` where `Λ ≥ 0`. -/
lemma kl_tail_pt {p q L : ℝ} (hL : 0 ≤ L) (hp : p ≤ 3 * Real.exp L) (hq : q ≤ 3 * Real.exp L) (hp2 : 1 / 2 ≤ p)
    (hq2 : 1 / 2 ≤ q) : q * klFun (p / q) ≤ 3 * Real.exp L * (3 + L) := by
  have hpy : 0 < p := by linarith
  have hqy : 0 < q := by linarith
  have hE := Real.exp_pos L
  have hlog : Real.log (p / q) ≤ 2 + L := by
    have h7 : p / q ≤ 6 * Real.exp L := by rw [div_le_iff₀ hqy]; nlinarith
    have h8 : (6 : ℝ) ≤ Real.exp 2 := by
      have := Real.exp_one_gt_d9
      have h9 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h9]; nlinarith
    rw [Real.log_le_iff_le_exp (div_pos hpy hqy), Real.exp_add]
    nlinarith
  rw [q_klFun hqy hpy]
  have h10 : p * Real.log (p / q) ≤ 3 * Real.exp L * (2 + L) :=
    (mul_le_mul_of_nonneg_left hlog hpy.le).trans (mul_le_mul_of_nonneg_right hp (by linarith))
  nlinarith

/-- **Sharp asymptotics at and above the threshold.** For `s ≥ 2√2`, with `a = z√((ω+1)/(ω-1))` and
`q = ω/(ω-1)`: the forward divergence is `~ 2(ω-1) ω^{-q} π/sin(π/(ω-1)) φ(a)/a`, the reverse one is `1/(ω-1)` times
that, and `H²` is `~ 2 ∫ e^{-x} (√(1+ω⁻¹e^{x/q}) - 1)² dx · φ(a)/a`. -/
theorem crit_std (hs : 0 < s) (h : 2 * √2 ≤ s) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Tendsto (fun z => (klDiv (stdLaw s z) (stdLaw (r * s) (z / r))).toReal / (phi (aa s z) / aa s z)) atTop
      (𝓝 (2 * ((om s - 1) * om s ^ (-(om s / (om s - 1))) * (Real.pi / Real.sin (Real.pi / (om s - 1)))))) ∧
    Tendsto (fun z => (klDiv (stdLaw (r * s) (z / r)) (stdLaw s z)).toReal / (phi (aa s z) / aa s z)) atTop
      (𝓝 (2 * (om s ^ (-(om s / (om s - 1))) * (Real.pi / Real.sin (Real.pi / (om s - 1)))))) ∧
    Tendsto (fun z => hsq s z (r * s) (z / r) / (phi (aa s z) / aa s z)) atTop
      (𝓝 (2 * ∫ x, Real.exp (-x) * (√(1 + (om s)⁻¹ * Real.exp (x * (1 - (om s)⁻¹))) - 1) ^ 2)) := by
  have hrs : 0 < r * s := by positivity
  have mk := measurable_klFun
  have ck := continuous_klFun
  have hw0 := om_pos s
  have hw2 := om_sq s
  have hw3 : 2 < om s := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, h2] at this
    nlinarith
  obtain ⟨C1, C2⟩ := crit_constants hw3
  have ev : ∀ᶠ z in atTop, 0 < z ∧ ∀ y, 1 / 2 ≤ lik s z y ∧ 1 / 2 ≤ lik (r * s) (z / r) y := by
    filter_upwards [eventually_gt_atTop 0, ev_quarter] with z hz hz4
    have hzr : 0 ≤ z / r := by positivity
    have hzr' : z ≤ z / r := by rw [le_div_iff₀ hr]; nlinarith
    have he : Real.exp (-(z / r) ^ 2 / 2) ≤ Real.exp (-z ^ 2 / 2) := by apply Real.exp_le_exp.2; nlinarith
    exact ⟨hz, fun y => ⟨by linarith [lik_ge (s := s) hz.le y], by linarith [lik_ge (s := r * s) hzr y]⟩⟩
  have three : ∀ z, 0 < z → ∀ y, aa s z ≤ y → 0 ≤ Lam s z y ∧ lik s z y ≤ 3 * Real.exp (Lam s z y) ∧
      lik (r * s) (z / r) y ≤ 3 * Real.exp (Lam s z y) := by
    intro z hz y hy
    have hzr : 0 ≤ z / r := by positivity
    have t1 := (tail_exponent hs hz.le (hy.trans (le_abs_self y))).1
    have h0 := Real.one_le_exp t1
    have h1 := lik_le hs.le hz.le y
    have h2 := lik_le hrs.le hzr y
    have h3 := Real.exp_le_exp.2 (Lam_second_le hs hz.le hr hr1.le y)
    exact ⟨t1, by linarith, by linarith⟩
  have quadb : ∀ {p q : ℝ}, 1 / 2 ≤ p → 1 / 2 ≤ q → q * klFun (p / q) ≤ 2 * (p - q) ^ 2 := by
    intro p q hp hq
    refine (q_klFun_le_sq (by linarith) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg (p - q)]
  have toR : ∀ {f : ℝ → ℝ}, (∀ y, 0 ≤ f y) → Integrable f gam →
      (∫⁻ y, ENNReal.ofReal (f y) ∂gam).toReal = ∫ y, f y ∂gam := by
    intro f h0 hi
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), ENNReal.toReal_ofReal (integral_nonneg h0)]
  let k1 : ℝ → ℝ → ℝ := fun z y => lik (r * s) (z / r) y * klFun (lik s z y / lik (r * s) (z / r) y)
  let k2 : ℝ → ℝ → ℝ := fun z y => lik s z y * klFun (lik (r * s) (z / r) y / lik s z y)
  let k3 : ℝ → ℝ → ℝ := fun z y => (√(lik s z y) - √(lik (r * s) (z / r) y)) ^ 2
  have m1 : ∀ z, 0 < z → Measurable (k1 z) := fun z hz => by
    have m1 := lik_meas (s := s) hz.le
    have m2 := lik_meas (s := r * s) (z := z / r) (by positivity)
    simp only [k1]; fun_prop
  have m2 : ∀ z, 0 < z → Measurable (k2 z) := fun z hz => by
    have m1 := lik_meas (s := s) hz.le
    have m2 := lik_meas (s := r * s) (z := z / r) (by positivity)
    simp only [k2]; fun_prop
  have m3 : ∀ z, 0 < z → Measurable (k3 z) := fun z hz => by
    have m1 := lik_meas (s := s) hz.le
    have m2 := lik_meas (s := r * s) (z := z / r) (by positivity)
    simp only [k3]; fun_prop
  have p1 : ∀ z y, 0 < z → 0 ≤ k1 z y := fun z y hz => mul_nonneg (lik_pos (by positivity) y).le
      (klFun_nonneg (div_nonneg (lik_pos hz.le y).le (lik_pos (by positivity) y).le))
  have p2 : ∀ z y, 0 < z → 0 ≤ k2 z y := fun z y hz => mul_nonneg (lik_pos hz.le y).le
      (klFun_nonneg (div_nonneg (lik_pos (by positivity) y).le (lik_pos hz.le y).le))
  have even : ∀ z y, 0 < z → lik s z (-y) = lik s z y ∧ lik (r * s) (z / r) (-y) = lik (r * s) (z / r) y :=
    fun z y hz => ⟨lik_even hz.le y, lik_even (by positivity) y⟩
  have i12 : ∀ᶠ z in atTop, Integrable (k1 z) gam ∧ Integrable (k2 z) gam := by
    filter_upwards [eventually_gt_atTop 0, ev_quarter] with z hz hz4
    have hzr : 0 < z / r := by positivity
    obtain ⟨u1, u2⟩ := kl_upper hs hz.le hz4 hr hr1.le
    rw [kl_std hz.le hzr.le] at u1
    rw [kl_std hzr.le hz.le] at u2
    refine ⟨⟨(m1 z hz).aestronglyMeasurable, ?_⟩, ⟨(m2 z hz).aestronglyMeasurable, ?_⟩⟩
    · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => p1 z y hz)]; exact u1.trans_lt ENNReal.ofReal_lt_top
    · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => p2 z y hz)]; exact u2.trans_lt ENNReal.ofReal_lt_top
  have l1 := fun x => lik_shift_lim hs x
  have l2 := fun x => lik2_shift_lim hs hr hr1 x
  have zpos : ∀ x : ℝ, 0 < (om s)⁻¹ * Real.exp (x * (1 - (om s)⁻¹)) := fun x => by positivity
  have T1 := crit_core hs h hr hr1 (k := k1)
    (F := fun x => fF ((om s)⁻¹ * Real.exp (x * (1 - (om s)⁻¹)))) m1 p1
    (fun z y hz => by simp only [k1, (even z y hz).1, (even z y hz).2])
    (i12.mono fun _ h => h.1)
    (by filter_upwards [ev] with z hz y; exact quadb (hz.2 y).1 (hz.2 y).2)
    (by filter_upwards [ev] with z hz y hy
        obtain ⟨a, b, c⟩ := three z hz.1 y hy
        exact kl_tail_pt a b c (hz.2 y).1 (hz.2 y).2)
    (fun x => by
      have := (l2 x).mul ((ck.tendsto _).comp ((l1 x).div (l2 x) one_ne_zero))
      have e : 1 * klFun ((1 + (om s)⁻¹ * Real.exp (x * (1 - (om s)⁻¹))) / 1) = fF ((om s)⁻¹ * Real.exp (x * (1 - (om s)⁻¹))) := by
        rw [div_one, one_mul, klFun_apply]; unfold fF; ring
      rw [e] at this; exact this)
  have T2 := crit_core hs h hr hr1 (k := k2)
    (F := fun x => fR ((om s)⁻¹ * Real.exp (x * (1 - (om s)⁻¹)))) m2 p2
    (fun z y hz => by simp only [k2, (even z y hz).1, (even z y hz).2])
    (i12.mono fun _ h => h.2)
    (by filter_upwards [ev] with z hz y
        exact (quadb (hz.2 y).2 (hz.2 y).1).trans (le_of_eq (by ring)))
    (by filter_upwards [ev] with z hz y hy
        obtain ⟨a, b, c⟩ := three z hz.1 y hy
        exact kl_tail_pt a c b (hz.2 y).2 (hz.2 y).1)
    (fun x => by
      have hz0 := zpos x
      set ζ := (om s)⁻¹ * Real.exp (x * (1 - (om s)⁻¹))
      have := (l1 x).mul ((ck.tendsto _).comp ((l2 x).div (l1 x) (by positivity)))
      have e : (1 + ζ) * klFun (1 / (1 + ζ)) = fR ζ := by
        rw [klFun_apply, one_div, Real.log_inv]; unfold fR; field_simp; ring
      rw [e] at this; exact this)
  have T3 := crit_core hs h hr hr1 (k := k3)
    (F := fun x => (√(1 + (om s)⁻¹ * Real.exp (x * (1 - (om s)⁻¹))) - 1) ^ 2) m3 (fun _ _ _ => sq_nonneg _)
    (fun z y hz => by simp only [k3, (even z y hz).1, (even z y hz).2])
    (by filter_upwards [eventually_gt_atTop 0] with z hz; exact hsq_integrable hz.le (by positivity))
    (by filter_upwards [ev] with z hz y
        exact (sq_le_klFun (by linarith [(hz.2 y).1]) (by linarith [(hz.2 y).2])).trans (quadb (hz.2 y).1 (hz.2 y).2))
    (by filter_upwards [ev] with z hz y hy
        obtain ⟨a, b, c⟩ := three z hz.1 y hy
        exact (sq_le_klFun (by linarith [(hz.2 y).1]) (by linarith [(hz.2 y).2])).trans
          (kl_tail_pt a b c (hz.2 y).1 (hz.2 y).2))
    (fun x => by
      have := (((Real.continuous_sqrt.tendsto _).comp (l1 x)).sub ((Real.continuous_sqrt.tendsto _).comp (l2 x))).pow 2
      rw [Real.sqrt_one] at this; exact this)
  rw [C1] at T1
  rw [C2] at T2
  refine ⟨T1.congr' ?_, T2.congr' ?_, T3⟩
  · filter_upwards [i12, eventually_gt_atTop 0] with z hi hz
    have hzr : 0 < z / r := by positivity
    rw [kl_std hz.le hzr.le, toR (fun y => p1 z y hz) hi.1]
  · filter_upwards [i12, eventually_gt_atTop 0] with z hi hz
    have hzr : 0 < z / r := by positivity
    rw [kl_std hzr.le hz.le, toR (fun y => p2 z y hz) hi.2]

/-- **Second line of `thm:marginal_kl_exact`, original parameters**, `κσ₁/σ ≥ 2√2`. -/
theorem marginal_kl_crit {κ σ σ₁ σ₂ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (h2 : 0 < σ₂) (h12 : σ₂ < σ₁)
    (hge : 2 * √2 ≤ κ * σ₁ / σ) :
    (fun θ => (klDiv (priceLaw κ σ θ σ₁) (priceLaw κ σ θ σ₂)).toReal) ~[atTop]
      (fun θ => 2 * (om (κ * σ₁ / σ) - 1) * om (κ * σ₁ / σ) ^ (-(om (κ * σ₁ / σ) / (om (κ * σ₁ / σ) - 1)))
        * (Real.pi / Real.sin (Real.pi / (om (κ * σ₁ / σ) - 1)))
        * (phi (aa (κ * σ₁ / σ) (θ / σ₁)) / aa (κ * σ₁ / σ) (θ / σ₁))) := by
  have h1 : 0 < σ₁ := h2.trans h12
  have hs : 0 < κ * σ₁ / σ := by positivity
  have hr : 0 < σ₂ / σ₁ := by positivity
  have hr1 : σ₂ / σ₁ < 1 := (div_lt_one h1).2 h12
  have hz : Tendsto (fun θ : ℝ => θ / σ₁) atTop atTop := tendsto_id.atTop_div_const h1
  obtain ⟨e1, -, -⟩ := crit_std hs hge hr hr1
  have es : σ₂ / σ₁ * (κ * σ₁ / σ) = κ * σ₂ / σ := by field_simp
  have ez : ∀ θ : ℝ, θ / σ₁ / (σ₂ / σ₁) = θ / σ₂ := fun θ => by field_simp
  set s := κ * σ₁ / σ
  have hw0 := om_pos s
  have hw3 : 2 < om s := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 := pow_le_pow_left₀ (by positivity) hge 2
    have := om_sq s
    rw [mul_pow, h2] at h3
    nlinarith
  have hsin : 0 < Real.sin (Real.pi / (om s - 1)) := by
    have hpi := Real.pi_pos
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos hpi (by linarith)) ?_
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hw1 : 0 < om s - 1 := by linarith
  have hC : 0 < 2 * (om s - 1) * om s ^ (-(om s / (om s - 1))) * (Real.pi / Real.sin (Real.pi / (om s - 1))) := by
    have := Real.pi_pos; positivity
  set C := 2 * (om s - 1) * om s ^ (-(om s / (om s - 1))) * (Real.pi / Real.sin (Real.pi / (om s - 1)))
  have hpos : ∀ᶠ θ in atTop, 0 < phi (aa s (θ / σ₁)) / aa s (θ / σ₁) := by
    filter_upwards [hz.eventually_gt_atTop 0] with θ hθ
    exact div_pos (phi_pos _) (aa_pos hs hθ)
  rw [isEquivalent_iff_tendsto_one (by filter_upwards [hpos] with θ h; positivity)]
  have := (e1.comp hz).div_const C
  have eC : 2 * ((om s - 1) * om s ^ (-(om s / (om s - 1))) * (Real.pi / Real.sin (Real.pi / (om s - 1)))) / C = 1 := by
    rw [div_eq_one_iff_eq hC.ne']; ring
  rw [eC] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0, hpos] with θ hθ hp
  simp only [Function.comp, Pi.div_apply, es, ez]; rw [kl_price hσ h1 h2 hθ, div_div, mul_comm C]

/-- **`thm:marginal_kl_exact`.** With `z = θ/σ₁`, `s = κσ₁/σ`, `θ → ∞`: the conditional KL is `~ 2 s² z⁻³ φ(z)`; the marginal
KL is `~ 4 s⁴ z⁻⁶ φ(z)²` if `s < 2√2` and `~ 2(ω-1) ω^{-q} (π/sin(π/(ω-1))) φ(a)/a` if `s ≥ 2√2`; both marginal KL divergences
and the squared Hellinger distance have exponent `c(s)`, the conditional KL has exponent `1/2`; `c(s) > 1/2`, and
`c(s) = 2·(1/2)` exactly when `s ≤ 2√2`. -/
theorem marginal_kl_exact {κ σ σ₁ σ₂ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ) (h2 : 0 < σ₂) (h12 : σ₂ < σ₁) :
    ((fun θ => condKL κ σ σ₁ σ₂ θ) ~[atTop] fun θ => 2 * (κ * σ₁ / σ) ^ 2 * phi (θ / σ₁) / (θ / σ₁) ^ 3) ∧
    (κ * σ₁ / σ < 2 * √2 → (fun θ => (klDiv (priceLaw κ σ θ σ₁) (priceLaw κ σ θ σ₂)).toReal) ~[atTop]
      (fun θ => 4 * (κ * σ₁ / σ) ^ 4 * phi (θ / σ₁) ^ 2 / (θ / σ₁) ^ 6)) ∧
    (2 * √2 ≤ κ * σ₁ / σ → (fun θ => (klDiv (priceLaw κ σ θ σ₁) (priceLaw κ σ θ σ₂)).toReal) ~[atTop]
      (fun θ => 2 * (om (κ * σ₁ / σ) - 1) * om (κ * σ₁ / σ) ^ (-(om (κ * σ₁ / σ) / (om (κ * σ₁ / σ) - 1)))
        * (Real.pi / Real.sin (Real.pi / (om (κ * σ₁ / σ) - 1)))
        * (phi (aa (κ * σ₁ / σ) (θ / σ₁)) / aa (κ * σ₁ / σ) (θ / σ₁)))) ∧
    Tendsto (fun θ => -Real.log (klDiv (priceLaw κ σ θ σ₁) (priceLaw κ σ θ σ₂)).toReal / (θ / σ₁) ^ 2)
      atTop (𝓝 (cexp (κ * σ₁ / σ))) ∧
    Tendsto (fun θ => -Real.log (klDiv (priceLaw κ σ θ σ₂) (priceLaw κ σ θ σ₁)).toReal / (θ / σ₁) ^ 2)
      atTop (𝓝 (cexp (κ * σ₁ / σ))) ∧
    Tendsto (fun θ => -Real.log (hsq (κ * σ₁ / σ) (θ / σ₁) (κ * σ₂ / σ) (θ / σ₂)) / (θ / σ₁) ^ 2)
      atTop (𝓝 (cexp (κ * σ₁ / σ))) ∧
    Tendsto (fun θ => -Real.log (condKL κ σ σ₁ σ₂ θ) / (θ / σ₁) ^ 2) atTop (𝓝 (1 / 2)) ∧
    1 / 2 < cexp (κ * σ₁ / σ) ∧
    (cexp (κ * σ₁ / σ) = 2 * (1 / 2) ↔ κ * σ₁ / σ ≤ 2 * √2) := by
  have h1 : 0 < σ₁ := h2.trans h12
  have hs : 0 < κ * σ₁ / σ := by positivity
  have hz : Tendsto (fun θ : ℝ => θ / σ₁) atTop atTop := tendsto_id.atTop_div_const h1
  obtain ⟨e1, e2, e3, e4, e5⟩ := marginal_kl_exponent hκ hσ h2 h12
  have e6 := (exponent_std hs (by positivity : 0 < σ₂ / σ₁) ((div_lt_one h1).2 h12)).2.2.comp hz
  refine ⟨cond_kl_equiv hκ hσ h2 h12, fun h => (marginal_kl_sharp hκ hσ h2 h12 h).1,
    fun h => marginal_kl_crit hκ hσ h2 h12 h, e1, e2, e6.congr fun θ => ?_, e3, e4, e5⟩
  have es : σ₂ / σ₁ * (κ * σ₁ / σ) = κ * σ₂ / σ := by field_simp
  have ez : θ / σ₁ / (σ₂ / σ₁) = θ / σ₂ := by field_simp
  simp only [Function.comp, es, ez]

end V77MargKL

#print axioms V77MargKL.marginal_kl_exact
#print axioms V77MargKL.om_le_three
#print axioms V77MargKL.cexp_low
#print axioms V77MargKL.cexp_high
#print axioms V77MargKL.cexp_eq_one_iff
#print axioms V77MargKL.half_lt_cexp
#print axioms V77MargKL.cexp_antitone
#print axioms V77MargKL.cexp_strictAnti
#print axioms V77MargKL.cexp_tendsto
#print axioms V77MargKL.tail_dominates_iff
#print axioms V77MargKL.kl_upper
#print axioms V77MargKL.hsq_le_kl
#print axioms V77MargKL.hsq_lower_core
#print axioms V77MargKL.hsq_lower_tail
#print axioms V77MargKL.excess_sandwich
#print axioms V77MargKL.exponent_std
#print axioms V77MargKL.cond_kl_equiv
#print axioms V77MargKL.marginal_kl_exponent
#print axioms V77MargKL.sharp_std
#print axioms V77MargKL.marginal_kl_sharp
#print axioms V77MargKL.crit_constants
#print axioms V77MargKL.crit_std
#print axioms V77MargKL.marginal_kl_crit
