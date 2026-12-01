import PublicationRevision39b

/-!
# Revision 39c: two-sided bounds on the stationary Whittle rate

For two stable causal autoregressions with tap budget `∑|φ_j| ≤ 1 - m` and a
common news variance, the stationary divergence rate
`I = lim n⁻¹ KL(P₁⁽ⁿ⁾ ‖ P₀⁽ⁿ⁾) = ½ ∫ (ρ - 1 - log ρ)` satisfies

* `I ≤ (512/m¹⁰) ∑_j (φ₁ⱼ - φ₀ⱼ)²`, and
* `I ≥ (m²/64) (φ₁_{J-1} - φ₀_{J-1})²` whenever the taps agree below `J - 1`
  and `(∑|φ₁ⱼ - φ₀ⱼ|)² ≤ m² |φ₁_{J-1} - φ₀_{J-1}| / 2`.

The lower bound is the Fourier form of the harmonic-function argument: with
`D = (Φ₁ - Φ₀) H₁`, `ρ = |1 + D|²`, so `ρ - 1 = 2 Re D + |D|²`; the `J`-th
Fourier coefficient of `2 Re D` is the leading tap gap (the negative-frequency
part of `D` vanishes because `D` is causal), and `|D|²` is of second order.
-/

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped BigOperators Topology Matrix ComplexConjugate NNReal ENNReal

namespace Paper1Revision39

open Paper1Revision27 Paper1Revision29 Paper1Revision30 Paper1Revision31

/-- Quadratic lower bound for the Whittle integrand on `(0, B]`, `B ≥ 1`. -/
theorem whittle_integrand_quadratic_lower (v B : ℝ) (hv : 0 < v) (hvB : v ≤ B) (hB : 1 ≤ B) :
    (v - 1)^2 / (2 * B) ≤ v - 1 - Real.log v := by
  have hB0 : 0 < B := by linarith
  let g : ℝ → ℝ := fun x => x - 1 - Real.log x - (x - 1)^2 / (2 * B)
  have hg1 : g 1 = 0 := by simp [g]
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt g (1 - x⁻¹ - (x - 1) / B) x := by
    intro x hx
    have h1 : HasDerivAt (fun z : ℝ => z - 1 - Real.log z) (1 - x⁻¹) x :=
      ((hasDerivAt_id' x).sub_const 1).sub (Real.hasDerivAt_log hx.ne')
    have h2 : HasDerivAt (fun z : ℝ => (z - 1)^2 / (2 * B)) ((x - 1) / B) x := by
      have := (((hasDerivAt_id' x).sub_const 1).pow 2).div_const (2 * B)
      convert this using 1
      field_simp
      norm_num
      try ring
    exact h1.sub h2
  have hfac (x : ℝ) (hx : 0 < x) : 1 - x⁻¹ - (x - 1) / B = (x - 1) * (x⁻¹ - B⁻¹) := by
    field_simp
    try ring
  suffices h : 0 ≤ g v by
    simp only [g] at h
    linarith
  rcases le_total 1 v with h1v | hv1
  · have hmono : MonotoneOn g (Set.Icc 1 v) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 1 v)
      · exact fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt
      · exact fun x hx => (hd x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        rw [(hd x hx0).deriv, hfac x hx0]
        apply mul_nonneg (by linarith [hx.1])
        rw [sub_nonneg]
        exact inv_anti₀ hx0 (by linarith [hx.2])
    have := hmono ⟨le_rfl, h1v⟩ ⟨h1v, le_rfl⟩ h1v
    linarith
  · have hanti : AntitoneOn g (Set.Icc v 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc v 1)
      · exact fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt
      · exact fun x hx => (hd x (by linarith [(interior_subset hx).1])).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        rw [(hd x hx0).deriv, hfac x hx0]
        apply mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2])
        rw [sub_nonneg]
        have : x⁻¹ ≥ 1 := one_le_inv₀ hx0 |>.mpr hx.2.le
        have : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
        linarith
    have := hanti ⟨le_rfl, hv1⟩ ⟨hv1, le_rfl⟩ hv1
    linarith

section ARRate

variable {T : ℝ} [Fact (0 < T)]

/-- The stationary AR Whittle limit, with spectral ratio of the two filter symbols. -/
theorem ar_whittle_limit (φ₀ ψ₀ φ₁ ψ₁ : ℕ → ℝ) (m σ : ℝ) (hm : 0 < m) (hσ : 0 < σ)
    (hφ₀ : Summable fun j => ‖φ₀ j‖) (hψ₀ : Summable fun j => ‖ψ₀ j‖)
    (hφ₁ : Summable fun j => ‖φ₁ j‖) (hψ₁ : Summable fun j => ‖ψ₁ j‖)
    (hb₀ : (∑' j, ‖φ₀ j‖) ≤ 1 - m) (hb₁ : (∑' j, ‖φ₁ j‖) ≤ 1 - m)
    (hψ₀0 : ψ₀ 0 = 1) (hψ₁0 : ψ₁ 0 = 1)
    (hrec₀ : ∀ k, ψ₀ (k+1) = ∑ j ∈ Finset.range (k+1), φ₀ j * ψ₀ (k-j))
    (hrec₁ : ∀ k, ψ₁ (k+1) = ∑ j ∈ Finset.range (k+1), φ₁ j * ψ₁ (k-j)) :
    Tendsto (fun n : ℕ => (klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψ₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance ψ₀ σ)))).toReal /
        (n : ℝ)) atTop
      (𝓝 ((1 / 2) * ∫ x, (filterSymbol ψ₁ σ x / filterSymbol ψ₀ σ x - 1 -
        Real.log (filterSymbol ψ₁ σ x / filterSymbol ψ₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T)))) := by
  have hband₀ x := (ar_record_symbol (T := T) φ₀ ψ₀ m σ hm hσ hφ₀ hψ₀ hb₀ hψ₀0 hrec₀ x).2.2.2
  have hband₁ x := (ar_record_symbol (T := T) φ₁ ψ₁ m σ hm hσ hφ₁ hψ₁ hb₁ hψ₁0 hrec₁ x).2.2.2
  have h := continuous_whittle_kl_limit (filterSymbol (T := T) ψ₀ σ) (filterSymbol ψ₁ σ)
    (filterSymbol_even ψ₀ σ hψ₀) (filterSymbol_even ψ₁ σ hψ₁) (by positivity : 0 < σ / 4)
    hband₀ hband₁
  simpa only [filter_toeplitzSection ψ₀ σ hψ₀, filter_toeplitzSection ψ₁ σ hψ₁] using h

private theorem cont_int {f : AddCircle T → ℝ} (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem cont_intC {f : AddCircle T → ℂ} (hf : Continuous f) :
    Integrable f AddCircle.haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `(∫ |f|)² ≤ ∫ f²` on the circle's probability measure. -/
private theorem sq_integral_abs_le {f : AddCircle T → ℝ} (hf : Continuous f) :
    (∫ x, |f x| ∂AddCircle.haarAddCircle)^2 ≤ ∫ x, (f x)^2 ∂AddCircle.haarAddCircle := by
  set c := ∫ x, |f x| ∂AddCircle.haarAddCircle
  have h0 : 0 ≤ ∫ x, (|f x| - c)^2 ∂AddCircle.haarAddCircle :=
    integral_nonneg (fun x => sq_nonneg _)
  have hexp : (fun x => (|f x| - c)^2) = fun x => ((f x)^2 - 2 * c * |f x|) + c^2 := by
    funext x
    rw [sub_sq, sq_abs]
    ring
  have hfa : Continuous fun x => |f x| := hf.abs
  have i1 : Integrable (fun x => (f x)^2 - 2 * c * |f x|) AddCircle.haarAddCircle :=
    cont_int ((hf.pow 2).sub (continuous_const.mul hfa))
  have i2 : Integrable (fun x => (f x)^2) AddCircle.haarAddCircle := cont_int (hf.pow 2)
  have i3 : Integrable (fun x => 2 * c * |f x|) AddCircle.haarAddCircle :=
    cont_int (continuous_const.mul hfa)
  have i4 : Integrable (fun _ : AddCircle T => c^2) AddCircle.haarAddCircle :=
    cont_int continuous_const
  rw [hexp, integral_add i1 i4, integral_sub i2 i3, integral_const_mul] at h0
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
  nlinarith [h0]

/-- **Two-sided bounds on the stationary Whittle rate.** -/
theorem ar_whittle_rate_bounds (φ₀ ψ₀ φ₁ ψ₁ : ℕ → ℝ) (m σ : ℝ) (hm : 0 < m) (hσ : 0 < σ)
    (hφ₀ : Summable fun j => ‖φ₀ j‖) (hψ₀ : Summable fun j => ‖ψ₀ j‖)
    (hφ₁ : Summable fun j => ‖φ₁ j‖) (hψ₁ : Summable fun j => ‖ψ₁ j‖)
    (hb₀ : (∑' j, ‖φ₀ j‖) ≤ 1 - m) (hb₁ : (∑' j, ‖φ₁ j‖) ≤ 1 - m)
    (hψ₀0 : ψ₀ 0 = 1) (hψ₁0 : ψ₁ 0 = 1)
    (hrec₀ : ∀ k, ψ₀ (k+1) = ∑ j ∈ Finset.range (k+1), φ₀ j * ψ₀ (k-j))
    (hrec₁ : ∀ k, ψ₁ (k+1) = ∑ j ∈ Finset.range (k+1), φ₁ j * ψ₁ (k-j))
    (J : ℕ) (hJ : 1 ≤ J) (hzero : ∀ i, i + 1 < J → φ₁ i = φ₀ i) :
    let rate := (1 / 2) * ∫ x, (filterSymbol ψ₁ σ x / filterSymbol ψ₀ σ x - 1 -
        Real.log (filterSymbol ψ₁ σ x / filterSymbol ψ₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    Tendsto (fun n : ℕ => (klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψ₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance ψ₀ σ)))).toReal /
        (n : ℝ)) atTop (𝓝 rate) ∧
      ((∑' j, ‖φ₁ j - φ₀ j‖)^2 ≤ m^2 * |φ₁ (J-1) - φ₀ (J-1)| / 2 →
        m^2 / 64 * (φ₁ (J-1) - φ₀ (J-1))^2 ≤ rate) ∧
      rate ≤ 512 / m^10 * ∑' j, (φ₁ j - φ₀ j)^2 := by
  intro rate
  have hlim := ar_whittle_limit (T := T) φ₀ ψ₀ φ₁ ψ₁ m σ hm hσ hφ₀ hψ₀ hφ₁ hψ₁ hb₀ hb₁
    hψ₀0 hψ₁0 hrec₀ hrec₁
  refine ⟨hlim, ?_, ?_⟩
  swap
  · -- upper bound from the uniform finite-record bound
    apply le_of_tendsto' hlim
    intro n
    have hk := stationary_ar_record_kl_le φ₁ ψ₁ φ₀ ψ₀ m σ hm hσ hφ₁ hψ₁ hφ₀ hψ₀ hb₁ hb₀
      hψ₁0 hψ₀0 hrec₁ hrec₀ n
    have hS : 0 ≤ 512 / m^10 * ∑' j, (φ₁ j - φ₀ j)^2 :=
      mul_nonneg (by positivity) (tsum_nonneg fun _ => sq_nonneg _)
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
    rw [ENNReal.toReal_ofReal (by positivity)] at ht
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simpa using hS
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ hn']
      linarith [ht, show 512 / m ^ 10 * (n : ℝ) * ∑' j, (φ₁ j - φ₀ j) ^ 2 =
        512 / m ^ 10 * (∑' j, (φ₁ j - φ₀ j) ^ 2) * n by ring]
  · -- lower bound by the leading Fourier coefficient
    intro hsmall
    set dφ : ℕ → ℝ := fun j => φ₁ j - φ₀ j with hdφdef
    set L := ∑' j, ‖dφ j‖ with hLdef
    set δ := φ₁ (J-1) - φ₀ (J-1) with hδdef
    have hm1 : m ≤ 1 := by
      have h0 : (0 : ℝ) ≤ ∑' j, ‖φ₀ j‖ := tsum_nonneg (fun j => norm_nonneg _)
      linarith
    have hdφ : Summable (fun j => ‖dφ j‖) :=
      (hφ₁.add hφ₀).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
    let e : ℕ → ℝ := fun n => ∑ i ∈ Finset.range (n+1), dφ i * ψ₁ (n - i)
    have he : Summable (fun n => ‖e n‖) := summable_norm_sum_mul_range_of_summable_norm hdφ hψ₁
    let D : C(AddCircle T, ℂ) := covarianceFourier T (shiftedLag e)
    have hnw (f : ℕ → ℝ) (x : AddCircle T) (j : ℕ) :
        ‖(f j : ℂ) * (fourier 1 x)^j‖ = ‖f j‖ := by
      rw [norm_mul, norm_pow, fourier_apply, Circle.norm_coe, one_pow, mul_one, Complex.norm_real]
    have hnw1 (f : ℕ → ℝ) (x : AddCircle T) (j : ℕ) :
        ‖(f j : ℂ) * (fourier 1 x)^(j+1)‖ = ‖f j‖ := by
      rw [norm_mul, norm_pow, fourier_apply, Circle.norm_coe, one_pow, mul_one, Complex.norm_real]
    have hsumw (f : ℕ → ℝ) (hf : Summable fun j => ‖f j‖) (x : AddCircle T) :
        Summable fun j => ‖(f j : ℂ) * (fourier 1 x)^j‖ := by simpa only [hnw] using hf
    have hsumw1 (f : ℕ → ℝ) (hf : Summable fun j => ‖f j‖) (x : AddCircle T) :
        Summable fun j => ‖(f j : ℂ) * (fourier 1 x)^(j+1)‖ := by simpa only [hnw1] using hf
    have htr (x : AddCircle T) : transfer ψ₁ x = ∑' j : ℕ, (ψ₁ j : ℂ) * (fourier 1 x) ^ j := by
      simp only [transfer, fourier_nat_pow]
    have hdiff (x : AddCircle T) : arSymbol φ₁ x - arSymbol φ₀ x =
        ∑' j : ℕ, (dφ j : ℂ) * (fourier 1 x)^(j+1) := by
      rw [arSymbol, arSymbol, ← (hsumw1 φ₁ hφ₁ x).of_norm.tsum_sub (hsumw1 φ₀ hφ₀ x).of_norm]
      apply tsum_congr
      intro j
      simp only [dφ]
      push_cast
      ring
    have hD (x : AddCircle T) : D x = (arSymbol φ₁ x - arSymbol φ₀ x) * transfer ψ₁ x := by
      have h1 : arSymbol φ₁ x - arSymbol φ₀ x =
          fourier 1 x * ∑' j : ℕ, (dφ j : ℂ) * (fourier 1 x)^j := by
        rw [hdiff, ← tsum_mul_left]
        apply tsum_congr
        intro j
        ring
      rw [h1, htr, mul_assoc,
        tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hsumw dφ hdφ x) (hsumw ψ₁ hψ₁ x),
        ← tsum_mul_left]
      change covarianceFourier T (shiftedLag e) x = _
      rw [shiftedLag_fourier e he x]
      apply tsum_congr
      intro n
      simp only [e]
      push_cast
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hpow : (fourier 1 x)^(n+1) = fourier 1 x * ((fourier 1 x)^i * (fourier 1 x)^(n-i)) := by
        rw [← pow_add, Nat.add_sub_cancel' hle, pow_succ]
        ring
      rw [hpow]
      ring
    have hcoef (k : ℤ) : (∫ x, fourier (-k) x * D x ∂AddCircle.haarAddCircle) =
        (shiftedLag e k : ℂ) :=
      covariance_fourier_coefficient (shiftedLag e) (shiftedLag_summable e he) k
    have hJc : shiftedLag e (J : ℤ) = δ := by
      have hJ' : (J : ℤ) = ((J - 1 : ℕ) : ℤ) + 1 := by omega
      rw [hJ', shiftedLag_comp]
      simp only [e]
      rw [Finset.sum_eq_single (J - 1)]
      · simp [hψ₁0, δ, dφ]
      · intro i hi hne
        have hi' : i < J - 1 := by
          have := Finset.mem_range.mp hi
          omega
        simp [dφ, hzero i (by omega)]
      · simp
    have hnegc : shiftedLag e (-(J : ℤ)) = 0 := by
      unfold shiftedLag
      split_ifs with h
      · omega
      · rfl
    -- spectral ratio
    have hsym₀ x := ar_record_symbol (T := T) φ₀ ψ₀ m σ hm hσ hφ₀ hψ₀ hb₀ hψ₀0 hrec₀ x
    have hsym₁ x := ar_record_symbol (T := T) φ₁ ψ₁ m σ hm hσ hφ₁ hψ₁ hb₁ hψ₁0 hrec₁ x
    let ρ := fun x : AddCircle T => filterSymbol ψ₁ σ x / filterSymbol ψ₀ σ x
    have hid (x : AddCircle T) : (1 - arSymbol φ₁ x) * transfer ψ₁ x = 1 := by
      have hw : ‖fourier 1 x‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
      rw [htr]
      exact (Paper1Revision33.causal_transfer_identity φ₁ ψ₁ (fourier 1 x) hw hφ₁ hψ₁
        hψ₁0 hrec₁).1
    have hlo (i : Fin 2) (Φ : ℂ) (hΦ : ‖Φ‖ ≤ 1 - m) : m ≤ ‖1 - Φ‖ := by
      have h := norm_sub_norm_le (1 : ℂ) Φ
      rw [norm_one] at h
      linarith
    have hhi (Φ : ℂ) (hΦ : ‖Φ‖ ≤ 1 - m) : ‖1 - Φ‖ ≤ 2 := by
      have h := norm_sub_le (1 : ℂ) Φ
      rw [norm_one] at h
      linarith [norm_nonneg Φ]
    have hH (x : AddCircle T) : ‖transfer ψ₁ x‖ = ‖1 - arSymbol φ₁ x‖⁻¹ := by
      have h := congrArg norm (hid x)
      rw [norm_mul, norm_one] at h
      have hp : 0 < ‖1 - arSymbol φ₁ x‖ := hm.trans_le (hlo 0 _ (hsym₁ x).1)
      field_simp
      linarith
    have hρ (x : AddCircle T) : ρ x = ‖1 + D x‖^2 := by
      have h1 : 1 + D x = (1 - arSymbol φ₀ x) * transfer ψ₁ x := by
        rw [hD]
        linear_combination -(hid x)
      have hp1 : 0 < ‖1 - arSymbol φ₁ x‖ := hm.trans_le (hlo 0 _ (hsym₁ x).1)
      have hp0 : 0 < ‖1 - arSymbol φ₀ x‖ := hm.trans_le (hlo 0 _ (hsym₀ x).1)
      simp only [ρ]
      rw [(hsym₁ x).2.2.1, (hsym₀ x).2.2.1, h1, norm_mul, hH]
      field_simp
    have hρ1 (x : AddCircle T) : ρ x - 1 = 2 * (D x).re + ‖D x‖^2 := by
      rw [hρ]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]
      ring
    have hDb (x : AddCircle T) : ‖D x‖ ≤ L / m := by
      rw [hD, norm_mul, hH, hdiff]
      have hp1 : m ≤ ‖1 - arSymbol φ₁ x‖ := hlo 0 _ (hsym₁ x).1
      have hn : ‖∑' j : ℕ, (dφ j : ℂ) * (fourier 1 x)^(j+1)‖ ≤ L := by
        refine (norm_tsum_le_tsum_norm (hsumw1 dφ hdφ x)).trans (le_of_eq ?_)
        simp only [hnw1]
        exact hLdef.symm
      calc _ ≤ L * ‖1 - arSymbol φ₁ x‖⁻¹ :=
            mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr (norm_nonneg _))
        _ ≤ L * m⁻¹ := mul_le_mul_of_nonneg_left
            (inv_anti₀ hm hp1) (tsum_nonneg fun _ => norm_nonneg _)
        _ = L / m := by rw [div_eq_mul_inv]
    have hρpos (x : AddCircle T) : 0 < ρ x := by
      simp only [ρ]
      exact div_pos (by linarith [(hsym₁ x).2.2.2.1, show 0 < σ / 4 by positivity])
        (by linarith [(hsym₀ x).2.2.2.1, show 0 < σ / 4 by positivity])
    have hρB (x : AddCircle T) : ρ x ≤ 4 / m^2 := by
      rw [hρ, ← (hρ x)]
      simp only [ρ]
      rw [(hsym₁ x).2.2.1, (hsym₀ x).2.2.1]
      have hp1 : m ≤ ‖1 - arSymbol φ₁ x‖ := hlo 0 _ (hsym₁ x).1
      have hp0 : ‖1 - arSymbol φ₀ x‖ ≤ 2 := hhi _ (hsym₀ x).1
      have hq0 : 0 < ‖1 - arSymbol φ₀ x‖ := hm.trans_le (hlo 0 _ (hsym₀ x).1)
      rw [div_div_div_cancel_left' _ _ hσ.ne']
      apply div_le_div₀ (by norm_num) (by nlinarith) (by positivity) (by nlinarith)
    -- continuity
    have hρc : Continuous ρ := (filterSymbol ψ₁ σ).continuous.div (filterSymbol ψ₀ σ).continuous
      (fun x => by linarith [(hsym₀ x).2.2.2.1, show 0 < σ / 4 by positivity])
    have hDc : Continuous fun x => D x := D.continuous
    -- the Fourier coefficient identity
    let E := fun x : AddCircle T => fourier (-(J : ℤ)) x
    have hEc : Continuous E := (fourier (-(J : ℤ))).continuous
    have hEn (x : AddCircle T) : ‖E x‖ = 1 := by
      simp only [E, fourier_apply, Circle.norm_coe]
    have hsplit : (∫ x, ((ρ x - 1 : ℝ) : ℂ) * E x ∂AddCircle.haarAddCircle) =
        (∫ x, D x * E x ∂AddCircle.haarAddCircle) +
        (∫ x, conj (D x) * E x ∂AddCircle.haarAddCircle) +
        ∫ x, ((‖D x‖^2 : ℝ) : ℂ) * E x ∂AddCircle.haarAddCircle := by
      have hpt : (fun x => ((ρ x - 1 : ℝ) : ℂ) * E x) =
          fun x => (D x * E x + conj (D x) * E x) + ((‖D x‖^2 : ℝ) : ℂ) * E x := by
        funext x
        rw [hρ1]
        have h2 : ((2 * (D x).re : ℝ) : ℂ) = D x + conj (D x) := by
          rw [Complex.add_conj]
        push_cast at h2 ⊢
        rw [h2]
        try ring
      have i1 : Integrable (fun x => D x * E x + conj (D x) * E x) AddCircle.haarAddCircle :=
        cont_intC ((hDc.mul hEc).add ((Complex.continuous_conj.comp hDc).mul hEc))
      have i2 : Integrable (fun x => ((‖D x‖^2 : ℝ) : ℂ) * E x) AddCircle.haarAddCircle :=
        cont_intC ((Complex.continuous_ofReal.comp (hDc.norm.pow 2)).mul hEc)
      have i3 : Integrable (fun x => D x * E x) AddCircle.haarAddCircle :=
        cont_intC (hDc.mul hEc)
      have i4 : Integrable (fun x => conj (D x) * E x) AddCircle.haarAddCircle :=
        cont_intC ((Complex.continuous_conj.comp hDc).mul hEc)
      rw [hpt, integral_add i1 i2, integral_add i3 i4]
    have hfirst : (∫ x, D x * E x ∂AddCircle.haarAddCircle) = (δ : ℂ) := by
      rw [← hJc, ← hcoef]
      congr 1
      funext x
      ring
    have hsecond : (∫ x, conj (D x) * E x ∂AddCircle.haarAddCircle) = 0 := by
      have h := hcoef (-(J : ℤ))
      rw [neg_neg, hnegc, Complex.ofReal_zero] at h
      have hc : (fun x => conj (D x) * E x) = fun x => conj (fourier (J : ℤ) x * D x) := by
        funext x
        simp only [E, fourier_neg, map_mul]
        ring
      rw [hc, integral_conj, h, map_zero]
    rw [hfirst, hsecond, add_zero] at hsplit
    -- size of the second-order term
    have hthird : ‖∫ x, ((‖D x‖^2 : ℝ) : ℂ) * E x ∂AddCircle.haarAddCircle‖ ≤ (L / m)^2 := by
      refine (norm_integral_le_of_norm_le_const (C := (L / m)^2)
        (Filter.Eventually.of_forall fun x => ?_)).trans (by simp)
      rw [norm_mul, hEn, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hDb x) 2
    have hfourth : ‖∫ x, ((ρ x - 1 : ℝ) : ℂ) * E x ∂AddCircle.haarAddCircle‖ ≤
        ∫ x, |ρ x - 1| ∂AddCircle.haarAddCircle := by
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1
      funext x
      rw [norm_mul, hEn, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hδb : |δ| ≤ (∫ x, |ρ x - 1| ∂AddCircle.haarAddCircle) + (L / m)^2 := by
      have heq : (δ : ℂ) = (∫ x, ((ρ x - 1 : ℝ) : ℂ) * E x ∂AddCircle.haarAddCircle) -
          ∫ x, ((‖D x‖^2 : ℝ) : ℂ) * E x ∂AddCircle.haarAddCircle := by
        rw [hsplit]; ring
      have h := norm_sub_le (∫ x, ((ρ x - 1 : ℝ) : ℂ) * E x ∂AddCircle.haarAddCircle)
        (∫ x, ((‖D x‖^2 : ℝ) : ℂ) * E x ∂AddCircle.haarAddCircle)
      rw [← heq, Complex.norm_real, Real.norm_eq_abs] at h
      linarith
    have hLm : (L / m)^2 ≤ |δ| / 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith [hsmall]
    have habs : |δ| / 2 ≤ ∫ x, |ρ x - 1| ∂AddCircle.haarAddCircle := by linarith
    have hsq : δ^2 / 4 ≤ ∫ x, (ρ x - 1)^2 ∂AddCircle.haarAddCircle := by
      have h := sq_integral_abs_le (f := fun x => ρ x - 1) (hρc.sub continuous_const)
      have h2 : (|δ| / 2)^2 ≤ (∫ x, |ρ x - 1| ∂AddCircle.haarAddCircle)^2 :=
        pow_le_pow_left₀ (by positivity) habs 2
      rw [div_pow, sq_abs] at h2
      linarith
    -- integrand comparison
    have hB1 : 1 ≤ 4 / m^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hint : (∫ x, (ρ x - 1)^2 / (2 * (4 / m^2)) ∂AddCircle.haarAddCircle) ≤
        ∫ x, (ρ x - 1 - Real.log (ρ x)) ∂AddCircle.haarAddCircle := by
      apply integral_mono (cont_int (((hρc.sub continuous_const).pow 2).div_const _))
        (cont_int ((hρc.sub continuous_const).sub (hρc.log fun x => (hρpos x).ne')))
      intro x
      exact whittle_integrand_quadratic_lower (ρ x) (4 / m^2) (hρpos x) (hρB x) hB1
    rw [integral_div] at hint
    change m^2 / 64 * δ^2 ≤ (1 / 2) * ∫ x, (ρ x - 1 - Real.log (ρ x)) ∂AddCircle.haarAddCircle
    have hm2 : 0 < m^2 := by positivity
    have : (∫ x, (ρ x - 1)^2 ∂AddCircle.haarAddCircle) / (2 * (4 / m^2)) =
        m^2 / 8 * ∫ x, (ρ x - 1)^2 ∂AddCircle.haarAddCircle := by
      field_simp
      ring
    nlinarith [hint, hsq, this]

end ARRate

section CohortOrder

open CurrentMM

/-- The closed-loop impulse response of a cohort economy, normalized by impact,
is the causal solution of the autoregression with taps `a·[j=0] + κ k_j`. -/
theorem cohort_ar_form {n : ℕ} (a κ K1 s : ℝ) (hκ : 0 < κ) (q rate : Fin n → ℝ)
    (hK1 : ∀ N, ∑ m ∈ Finset.range N, |cohortKernel q rate m| ≤ K1)
    (hs : |a| + κ * K1 ≤ s) (hs1 : s < 1) :
    let φ := fun j : ℕ => (if j = 0 then a else 0) + κ * cohortKernel q rate j
    let ψ := fun j => actualCohortImpulse a κ q rate j / κ
    Summable (fun j => ‖φ j‖) ∧ (∑' j, ‖φ j‖) ≤ s ∧ Summable (fun j => ‖ψ j‖) ∧ ψ 0 = 1 ∧
      ∀ k, ψ (k+1) = ∑ j ∈ Finset.range (k+1), φ j * ψ (k-j) := by
  intro φ ψ
  have hpart : ∀ N, ∑ j ∈ Finset.range N, ‖φ j‖ ≤ s := by
    intro N
    have hb : ∀ j, ‖φ j‖ ≤ ‖(if j = 0 then a else 0)‖ + κ * |cohortKernel q rate j| := by
      intro j
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [Real.norm_eq_abs (κ * _), abs_mul, abs_of_pos hκ]
    calc _ ≤ ∑ j ∈ Finset.range N, (‖(if j = 0 then a else 0)‖ + κ * |cohortKernel q rate j|) :=
          Finset.sum_le_sum fun j _ => hb j
      _ = (∑ j ∈ Finset.range N, ‖(if j = 0 then a else 0)‖) +
            κ * ∑ j ∈ Finset.range N, |cohortKernel q rate j| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ |a| + κ * K1 := by
          apply add_le_add
          · rcases Nat.eq_zero_or_pos N with hN | hN
            · subst hN; simp
            · rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (fun h => absurd
                (Finset.mem_range.mpr hN) h)]
              simp
          · exact mul_le_mul_of_nonneg_left (hK1 N) hκ.le
      _ ≤ s := hs
  have hsum : Summable (fun j => ‖φ j‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hpart
  obtain ⟨_, _, hψs, hrecip⟩ := Paper1Revision39.cohort_filter_hypotheses a κ K1 s hκ q rate hK1 hs hs1
  have hκ0 : κ ≠ 0 := hκ.ne'
  refine ⟨hsum, Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hpart, hψs,
    by simp [ψ, p1_impulse_zero, hκ0], fun k => ?_⟩
  simp only [ψ, φ]
  have h0 : (0 : ℕ) ∈ Finset.range (k + 1) := by simp
  rw [p1_impulse_closed_loop_recursion]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (Finset.range (k+1)) 0, ite_eq_left h0, Nat.sub_zero, add_div,
    Finset.mul_sum, Finset.sum_div]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro j _
    field_simp

private theorem tsum_sq_le_sq_tsum (x : ℕ → ℝ) (hx : Summable fun j => ‖x j‖) :
    Summable (fun j => (x j)^2) ∧ (∑' j, (x j)^2) ≤ (∑' j, ‖x j‖)^2 := by
  have hb (j : ℕ) : (x j)^2 ≤ (∑' i, ‖x i‖) * ‖x j‖ := by
    have h1 : ‖x j‖ ≤ ∑' i, ‖x i‖ := hx.le_tsum j (fun i _ => norm_nonneg _)
    have h2 : (x j)^2 = ‖x j‖^2 := by rw [Real.norm_eq_abs, sq_abs]
    rw [h2]
    nlinarith [norm_nonneg (x j)]
  have hs : Summable (fun j => (x j)^2) :=
    (hx.mul_left _).of_nonneg_of_le (fun _ => sq_nonneg _) hb
  refine ⟨hs, (hs.tsum_le_tsum hb (hx.mul_left _)).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, sq]

variable {T : ℝ} [Fact (0 < T)]

/-- **Theorem 6.1(i), exact order, model class.** Two cohort economies in the
class of Theorem 6.1 whose merged weight moments agree below order `J` and
differ by `G` at order `J`. With `m = 1 - s` and `E = 2 W d^J/(1-c-d)^{J+1}`,
the stationary divergence rate `I = lim n⁻¹ KL` exists, equals the Whittle
integral, and satisfies `I ≤ 512 κ² E² / m¹⁰`; when `(κE)² ≤ m² κ d^J |G| / 2`
it also satisfies `I ≥ m² κ² d^{2J} G² / 64`. -/
theorem passive_class_whittle_order {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1)
    (J : ℕ) (hmom : ∀ j, j < J → ∑ i, w i * sn i ^ j = ∑ i, w' i * sn' i ^ j) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let G := ∑ i, w i * sn i ^ J - ∑ i, w' i * sn' i ^ J
    let E := 2 * W * d ^ J * (1 / (1 - (c + d)) ^ (J + 1))
    let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
        Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
          ∂(AddCircle.haarAddCircle (T := T))
    Tendsto (fun n : ℕ => (klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ)))).toReal /
        (n : ℝ)) atTop (𝓝 I) ∧
      I ≤ 512 / (1 - s)^10 * (κ * E)^2 ∧
      ((κ * E)^2 ≤ (1 - s)^2 * (κ * d ^ J * |G|) / 2 →
        (1 - s)^2 / 64 * (κ * d ^ J * G)^2 ≤ I) := by
  intro g₁ g₀ G E I
  have hk : ∀ m, cohortKernel q rate m = ∑ i, w i * (c + d * sn i) ^ m := fun m => by
    simp only [cohortKernel]
    exact Finset.sum_congr rfl (fun i _ => by rw [hq i, hr i])
  have hk' : ∀ m, cohortKernel q' rate' m = ∑ i, w' i * (c + d * sn' i) ^ m := fun m => by
    simp only [cohortKernel]
    exact Finset.sum_congr rfl (fun i _ => by rw [hq' i, hr' i])
  have hK1 : ∀ N, ∑ m ∈ Finset.range N, |cohortKernel q rate m| ≤ W / (1 - (c + d)) :=
    fun N => by simp only [hk]; exact p1_population_kernel_l1 w sn c d W hc hd hcd hw hsum hsn N
  have hK1' : ∀ N, ∑ m ∈ Finset.range N, |cohortKernel q' rate' m| ≤ W / (1 - (c + d)) :=
    fun N => by
      simp only [hk']; exact p1_population_kernel_l1 w' sn' c d W hc hd hcd hw' hsum' hsn' N
  obtain ⟨hφ₁, hb₁, hψ₁, hψ₁0, hrec₁⟩ := cohort_ar_form a κ _ s hκ q rate hK1 hs hs1
  obtain ⟨hφ₀, hb₀, hψ₀, hψ₀0, hrec₀⟩ := cohort_ar_form a κ _ s hκ q' rate' hK1' hs hs1
  set φ₁ := fun j : ℕ => (if j = 0 then a else 0) + κ * cohortKernel q rate j
  set φ₀ := fun j : ℕ => (if j = 0 then a else 0) + κ * cohortKernel q' rate' j
  have hm : 0 < 1 - s := by linarith
  have hdiff (j : ℕ) : φ₁ j - φ₀ j = κ * (∑ i, w i * (c + d * sn i) ^ j -
      ∑ i, w' i * (c + d * sn' i) ^ j) := by
    simp only [φ₁, φ₀, hk, hk']
    ring
  have hcd' : |c| + d < 1 := by rw [abs_of_nonneg hc]; exact hcd
  have hL : (∑' j, ‖φ₁ j - φ₀ j‖) ≤ κ * E := by
    apply Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
    intro N
    have h := p1_matched_kernel_gap_l1 w sn w' sn' c d W J hd hcd' hw hw' hsum hsum' hsn hsn'
      hmom N
    rw [abs_of_nonneg hc] at h
    simp only [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos hκ, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h hκ.le
  have hdsum : Summable (fun j => ‖φ₁ j - φ₀ j‖) :=
    (hφ₁.add hφ₀).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  have hzero : ∀ i, i + 1 < J + 1 → φ₁ i = φ₀ i := by
    intro i hi
    have h := p1_matched_kernel_gap w sn w' sn' c d W J hd hw hw' hsum hsum' hsn hsn' hmom i
    rw [ite_eq_right (by omega), abs_nonpos_iff, sub_eq_zero] at h
    have := hdiff i
    rw [h, sub_self, mul_zero] at this
    linarith
  have hlead : φ₁ J - φ₀ J = κ * d ^ J * G := by
    rw [hdiff, p1_population_kernel_expand, p1_population_kernel_expand, ← Finset.sum_sub_distrib,
      Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk => by
        rw [← mul_sub, hmom k (Finset.mem_range.mp hk), sub_self, mul_zero])]
    simp only [G, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero]
    ring
  have hb := ar_whittle_rate_bounds (T := T) φ₀ g₀ φ₁ g₁ (1 - s) σ hm hσ hφ₀ hψ₀ hφ₁ hψ₁
    (by linarith) (by linarith) hψ₀0 hψ₁0 hrec₀ hrec₁ (J + 1) (by omega) hzero
  simp only [Nat.add_sub_cancel] at hb
  obtain ⟨hsq, hsq'⟩ := tsum_sq_le_sq_tsum (fun j => φ₁ j - φ₀ j) hdsum
  have hL0 : 0 ≤ ∑' j, ‖φ₁ j - φ₀ j‖ := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨hb.1, ?_, fun hsmall => ?_⟩
  · refine hb.2.2.trans (mul_le_mul_of_nonneg_left (hsq'.trans ?_) (by positivity))
    exact pow_le_pow_left₀ hL0 hL 2
  · have h := hb.2.1 (by
      rw [hlead]
      calc _ ≤ (κ * E)^2 := pow_le_pow_left₀ hL0 hL 2
        _ ≤ _ := by
          rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_nonneg (pow_nonneg hd _)]
          linarith [hsmall])
    rw [hlead] at h
    exact h

/-- **Theorem 6.1(i): the divergence rate of the Gauss/Gauss–Radau pair has
exact order `(Δη)^{4K-2}`.** Here `d = Δη` is the spacing, `m = 1 - s` the
stability margin and `C = 2W/(1-c-d)^{2K}`. The stationary divergence rate
`I` exists, is the Whittle integral, `I ≤ 512 κ² C² (d^{2K-1})² / m¹⁰`, and,
once `κ C² d^{2K-1} ≤ m² W g_K / 2`, `I ≥ m² κ² W² g_K² (d^{2K-1})² / 64`,
where `g_K > 0` is the leading moment gap of the two normalized rules. -/
theorem passive_gauss_radau_exact_order (K : ℕ) (hK : 2 ≤ K)
    (a κ c d W s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d < 1) (hW0 : 0 ≤ W) (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hσ : 0 < σ) :
    ∃ (sG wG sR wR : Fin K → ℝ) (gK : ℝ),
      StrictMono sG ∧ StrictMono sR ∧ (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧
      (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j) ∧ 0 < gK ∧
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = c + d * sG i) → (∀ i, 1 - rate' i = c + d * sR i) →
        (∀ i, q i * rate i = W * wG i) → (∀ i, q' i * rate' i = W * wR i) →
        let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
        let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
        let C := 2 * W * (1 / (1 - (c + d)) ^ (2 * K))
        let I := (1 / 2) * ∫ x, (filterSymbol g₁ σ x / filterSymbol g₀ σ x - 1 -
            Real.log (filterSymbol g₁ σ x / filterSymbol g₀ σ x))
              ∂(AddCircle.haarAddCircle (T := T))
        Tendsto (fun n : ℕ => (klDiv
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₁ σ)))
          (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ)))).toReal /
            (n : ℝ)) atTop (𝓝 I) ∧
          I ≤ 512 / (1 - s)^10 * κ^2 * C^2 * (d ^ (2 * K - 1))^2 ∧
          (κ * C^2 * d ^ (2 * K - 1) ≤ (1 - s)^2 * W * gK / 2 →
            (1 - s)^2 / 64 * κ^2 * W^2 * gK^2 * (d ^ (2 * K - 1))^2 ≤ I) := by
  obtain ⟨sG, wG, sR, wR, hsGm, hsRm, _, _, hsGb, hsRb, hwGp, hwRp, hwGs, hwRs, hmom, hgap⟩ :=
    p1_gauss_radau_general_K_exists K hK
  refine ⟨sG, wG, sR, wR, |∑ i, wG i * sG i ^ (2 * K - 1) - ∑ i, wR i * sR i ^ (2 * K - 1)|,
    hsGm, hsRm, hwGp, hwRp, hwGs, hwRs, hmom, abs_pos.mpr (sub_ne_zero.mpr hgap), ?_⟩
  intro q rate q' rate' hr hr' hq hq' g₁ g₀ C I
  have hJ : 2 * K - 1 + 1 = 2 * K := by omega
  have h := passive_class_whittle_order (T := T) a κ c d W s σ hκ hc hd hcd hs hs1 hσ
    q rate q' rate' (fun i => W * wG i) sG (fun i => W * wR i) sR hr hr' hq hq'
    (fun i => mul_nonneg hW0 (hwGp i).le) (fun i => mul_nonneg hW0 (hwRp i).le)
    (by rw [← Finset.mul_sum, hwGs, mul_one]) (by rw [← Finset.mul_sum, hwRs, mul_one])
    hsGb hsRb (2 * K - 1) (fun j hj => by simp_rw [mul_assoc, ← Finset.mul_sum]; rw [hmom j hj])
  simp only [hJ] at h
  obtain ⟨hlim, hup, hlow⟩ := h
  set gK := |∑ i, wG i * sG i ^ (2 * K - 1) - ∑ i, wR i * sR i ^ (2 * K - 1)|
  have hG : (∑ i, W * wG i * sG i ^ (2 * K - 1) - ∑ i, W * wR i * sR i ^ (2 * K - 1)) =
      W * (∑ i, wG i * sG i ^ (2 * K - 1) - ∑ i, wR i * sR i ^ (2 * K - 1)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring
  have hE : κ * (2 * W * d ^ (2 * K - 1) * (1 / (1 - (c + d)) ^ (2 * K))) =
      κ * C * d ^ (2 * K - 1) := by simp only [C]; ring
  rw [hG, hE] at hlow
  rw [hE] at hup
  refine ⟨hlim, hup.trans_eq (by ring), fun hsmall => ?_⟩
  have hdp : 0 ≤ d ^ (2 * K - 1) := pow_nonneg hd _
  have h1 := hlow (by
    have := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hκ.le hdp)
    rw [abs_mul, abs_of_nonneg hW0]
    calc (κ * C * d ^ (2 * K - 1))^2 = (κ * d ^ (2 * K - 1)) * (κ * C^2 * d ^ (2 * K - 1)) := by
          ring
      _ ≤ (κ * d ^ (2 * K - 1)) * ((1 - s)^2 * W * gK / 2) := this
      _ = _ := by simp only [gK]; ring)
  have e : (κ * d ^ (2 * K - 1) * (W * (∑ i, wG i * sG i ^ (2 * K - 1) -
      ∑ i, wR i * sR i ^ (2 * K - 1))))^2 = κ^2 * W^2 * gK^2 * (d ^ (2 * K - 1))^2 := by
    simp only [gK, sq_abs]
    ring
  rw [e] at h1
  calc _ = (1 - s)^2 / 64 * (κ^2 * W^2 * gK^2 * (d ^ (2 * K - 1))^2) := by ring
    _ ≤ _ := h1

end CohortOrder

end Paper1Revision39
