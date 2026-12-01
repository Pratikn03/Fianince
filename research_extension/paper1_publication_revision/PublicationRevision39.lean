import PublicationRevision39a
import CurrentProofs.Paper1PassiveKCohort
import CurrentProofs.Paper1MergedSeparation
import CurrentProofs.Paper1PassiveCost
import CurrentProofs.Paper1MergedModel
import CurrentProofs.Paper1MatchedPair
import CurrentProofs.Paper1EquilibriumAndMinimalityClosure
import CurrentProofs.Paper1QuadratureAndStatisticalClosure

/-!
# Revision 39: the stationary Whittle KL limit for Theorems 5.4 and 6.1

Revision 39a proves the continuous-symbol Toeplitz trace, log-determinant and
Gaussian KL limits. This file instantiates them on the stationary passive
records used by Theorem 6.1 (`n:cost`, Supplement `prop:passive`) and by the
reduced-form equilibrium records of Theorem 5.4 (`n:thm_eqreduced`).

* A causal filter `x_t = ∑ ψ_j ξ_{t-j}` of i.i.d. `N(0, σ)` news whose taps
  have a reciprocal `c` with `c₀ = 1` and `∑_{j ≥ 1} |c_j| ≤ s < 1` (the closed
  loop's stability margin) has continuous, even spectral symbol
  `σ |Ψ|²` in `[σ/(1+s)², σ/(1-s)²]`, and its record law is the Toeplitz
  Gaussian of that symbol.
* For two such filters the normalized KL divergence of the record laws
  converges to the Whittle integral with ratio `|Ψ₁/Ψ₀|²`.
* The cohort economies of Theorem 6.1 (impulse response of the closed loop,
  normalized by the impact) satisfy these hypotheses under the theorem's
  uniform stability condition; the Gauss/Gauss–Radau grid pair and the
  equilibrium reduced forms of Theorem 5.4(iv) are instances.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Matrix ComplexConjugate NNReal

namespace Paper1Revision39

open Paper1Revision27 Paper1Revision29 Paper1Revision30 Paper1Revision31

section StableFilter

variable {T : ℝ} [Fact (0 < T)]

/-- Transfer function of a causal filter on the circle. -/
noncomputable def transfer (ψ : ℕ → ℝ) (x : AddCircle T) : ℂ :=
  ∑' j : ℕ, (ψ j : ℂ) * fourier (j : ℤ) x

/-- Spectral symbol (`2π` times the spectral density) of the stationary filter output. -/
noncomputable def filterSymbol (ψ : ℕ → ℝ) (σ : ℝ) : C(AddCircle T, ℝ) :=
  ⟨fun x => (covarianceFourier T (innovationCovariance ψ σ) x).re,
    Complex.continuous_re.comp (covarianceFourier T _).continuous⟩

theorem filterSymbol_complex (ψ : ℕ → ℝ) (σ : ℝ) (hψ : Summable (fun j => ‖ψ j‖))
    (x : AddCircle T) :
    covarianceFourier T (innovationCovariance ψ σ) x = (filterSymbol ψ σ x : ℂ) ∧
      filterSymbol ψ σ x = σ * ‖transfer ψ x‖ ^ 2 := by
  have h := innovation_covariance_fourier ψ σ hψ x
  have e : (σ : ℂ) * (‖∑' j : ℕ, (ψ j : ℂ) * fourier (j : ℤ) x‖ : ℂ) ^ 2 =
      ((σ * ‖transfer ψ x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [transfer]
    push_cast
    ring
  have hv : filterSymbol ψ σ x = σ * ‖transfer ψ x‖ ^ 2 := by
    change (covarianceFourier T (innovationCovariance ψ σ) x).re = _
    rw [h, e, Complex.ofReal_re]
  exact ⟨by rw [h, e, hv], hv⟩

/-- The continuous-symbol section of the filter symbol is the actual
stationary covariance section. -/
theorem filter_toeplitzSection (ψ : ℕ → ℝ) (σ : ℝ) (hψ : Summable (fun j => ‖ψ j‖)) (n : ℕ) :
    toeplitzSection n (filterSymbol (T := T) ψ σ) =
      covarianceSection n (innovationCovariance ψ σ) := by
  have hc : toComplexMap (filterSymbol (T := T) ψ σ) =
      covarianceFourier T (innovationCovariance ψ σ) := by
    ext x
    rw [(filterSymbol_complex ψ σ hψ x).1]
    rfl
  have hk (k : ℤ) : symbolCoeff (filterSymbol (T := T) ψ σ) k = innovationCovariance ψ σ k := by
    have h := covariance_fourier_coefficient (T := T) (innovationCovariance ψ σ)
      (innovation_covariance_summable ψ σ hψ) k
    simp only [symbolCoeff, cCoeff, hc, h, Complex.ofReal_re]
  ext i j
  simp [toeplitzSection, covarianceSection, hk]

omit [Fact (0 < T)] in
theorem transfer_neg (ψ : ℕ → ℝ) (x : AddCircle T) :
    transfer ψ (-x) = conj (transfer ψ x) := by
  rw [transfer, transfer, Complex.conj_tsum]
  congr 1
  funext j
  rw [map_mul, Complex.conj_ofReal, ← fourier_neg, fourier_apply, fourier_apply, smul_neg,
    neg_smul]

theorem filterSymbol_even (ψ : ℕ → ℝ) (σ : ℝ) (hψ : Summable (fun j => ‖ψ j‖))
    (x : AddCircle T) : filterSymbol ψ σ (-x) = filterSymbol ψ σ x := by
  rw [(filterSymbol_complex ψ σ hψ x).2, (filterSymbol_complex ψ σ hψ (-x)).2, transfer_neg,
    Complex.norm_conj]

omit [Fact (0 < T)] in
/-- A reciprocal sequence with leading coefficient one and tail mass at most
`s` inverts the transfer function on the circle, which is then bounded
above and below. -/
theorem transfer_band (c ψ : ℕ → ℝ) (s : ℝ) (hc0 : c 0 = 1)
    (hc : ∀ N, ∑ j ∈ Finset.range N, |c (j + 1)| ≤ s)
    (hψ : Summable (fun j => ‖ψ j‖)) (hrec : CurrentMM.IsReciprocal c ψ) (x : AddCircle T) :
    transfer c x * transfer ψ x = 1 ∧ 1 - s ≤ ‖transfer c x‖ ∧ ‖transfer c x‖ ≤ 1 + s := by
  have htail : Summable (fun j => ‖c (j + 1)‖) := by
    simpa only [Real.norm_eq_abs] using
      summable_of_sum_range_le (fun j => abs_nonneg (c (j + 1))) hc
  have hcs : Summable (fun j => ‖c j‖) := (summable_nat_add_iff 1).1 htail
  have hnorm (f : ℕ → ℝ) (j : ℕ) : ‖(f j : ℂ) * fourier (j : ℤ) x‖ = ‖f j‖ := by
    rw [norm_mul, Complex.norm_real, fourier_apply, Circle.norm_coe, mul_one]
  have hu : Summable (fun j => ‖(c j : ℂ) * fourier (j : ℤ) x‖) := by
    simpa only [hnorm] using hcs
  have hv : Summable (fun j => ‖(ψ j : ℂ) * fourier (j : ℤ) x‖) := by
    simpa only [hnorm] using hψ
  refine ⟨?_, ?_⟩
  · rw [transfer, transfer, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hu hv]
    have hterm (n : ℕ) : ∑ k ∈ Finset.range (n + 1),
        (c k : ℂ) * fourier (k : ℤ) x * ((ψ (n - k) : ℂ) * fourier ((n - k : ℕ) : ℤ) x) =
        if n = 0 then 1 else 0 := by
      have he (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
          (c k : ℂ) * fourier (k : ℤ) x * ((ψ (n - k) : ℂ) * fourier ((n - k : ℕ) : ℤ) x) =
            ((c k * ψ (n - k) : ℝ) : ℂ) * fourier (n : ℤ) x := by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hidx : (n : ℤ) = (k : ℤ) + ((n - k : ℕ) : ℤ) := by push_cast [hkn]; ring
        rw [hidx, fourier_add]
        push_cast
        ring
      rw [Finset.sum_congr rfl he, ← Finset.sum_mul, ← Complex.ofReal_sum, hrec n]
      by_cases hn : n = 0
      · subst hn
        simp
      · simp [hn]
    simp_rw [hterm]
    rw [tsum_ite_eq]
  · have hsplit := (Complex.summable_ofReal.mpr hcs.of_norm |> fun _ =>
      (hu.of_norm.tsum_eq_zero_add))
    have hzero : (c 0 : ℂ) * fourier ((0 : ℕ) : ℤ) x = 1 := by simp [hc0]
    have hrest : ‖∑' j : ℕ, (c (j + 1) : ℂ) * fourier ((j + 1 : ℕ) : ℤ) x‖ ≤ s := by
      have hs' : Summable (fun j : ℕ => ‖(c (j + 1) : ℂ) * fourier ((j + 1 : ℕ) : ℤ) x‖) := by
        simpa only [hnorm] using htail
      refine (norm_tsum_le_tsum_norm hs').trans ?_
      simp only [hnorm, Real.norm_eq_abs]
      exact Real.tsum_le_of_sum_range_le (fun j => abs_nonneg _) hc
    have htr : transfer c x = 1 + ∑' j : ℕ, (c (j + 1) : ℂ) * fourier ((j + 1 : ℕ) : ℤ) x := by
      rw [transfer, hsplit, hzero]
    rw [htr]
    constructor
    · have := norm_sub_norm_le (1 : ℂ) (-∑' j : ℕ, (c (j + 1) : ℂ) * fourier ((j + 1 : ℕ) : ℤ) x)
      rw [sub_neg_eq_add, norm_neg, norm_one] at this
      linarith
    · have := norm_add_le (1 : ℂ) (∑' j : ℕ, (c (j + 1) : ℂ) * fourier ((j + 1 : ℕ) : ℤ) x)
      rw [norm_one] at this
      linarith

/-- The filter symbol lies in a positive band fixed by the stability margin. -/
theorem filterSymbol_band (c ψ : ℕ → ℝ) (s σ : ℝ) (hs1 : s < 1) (hσ : 0 < σ) (hc0 : c 0 = 1)
    (hc : ∀ N, ∑ j ∈ Finset.range N, |c (j + 1)| ≤ s)
    (hψ : Summable (fun j => ‖ψ j‖)) (hrec : CurrentMM.IsReciprocal c ψ) (x : AddCircle T) :
    filterSymbol ψ σ x ∈ Icc (σ / (1 + s) ^ 2) (σ / (1 - s) ^ 2) ∧
      ‖transfer ψ x‖ = ‖transfer c x‖⁻¹ := by
  obtain ⟨hinv, hlo, hhi⟩ := transfer_band c ψ s hc0 hc hψ hrec x
  have hs0 : 0 ≤ s := by simpa using hc 0
  have hpos : 0 < ‖transfer c x‖ := by linarith
  have hG : ‖transfer ψ x‖ = ‖transfer c x‖⁻¹ := by
    have h := congrArg norm hinv
    rw [norm_mul, norm_one] at h
    field_simp
    linarith
  refine ⟨?_, hG⟩
  rw [(filterSymbol_complex ψ σ hψ x).2, hG, inv_pow, ← div_eq_mul_inv]
  constructor
  · apply div_le_div_of_nonneg_left hσ.le (by positivity)
    exact pow_le_pow_left₀ hpos.le hhi 2
  · apply div_le_div_of_nonneg_left hσ.le (by nlinarith)
    exact pow_le_pow_left₀ (by linarith) hlo 2

/-- **Stationary Whittle limit for two stable causal filters.** The record
laws are the Gaussian Toeplitz laws of the actual covariance convolutions. -/
theorem stable_filter_whittle_limit (c₀ ψ₀ c₁ ψ₁ : ℕ → ℝ) (s σ : ℝ) (hs1 : s < 1)
    (hσ : 0 < σ) (hc₀0 : c₀ 0 = 1) (hc₁0 : c₁ 0 = 1)
    (hc₀ : ∀ N, ∑ j ∈ Finset.range N, |c₀ (j + 1)| ≤ s)
    (hc₁ : ∀ N, ∑ j ∈ Finset.range N, |c₁ (j + 1)| ≤ s)
    (hψ₀ : Summable (fun j => ‖ψ₀ j‖)) (hψ₁ : Summable (fun j => ‖ψ₁ j‖))
    (hrec₀ : CurrentMM.IsReciprocal c₀ ψ₀) (hrec₁ : CurrentMM.IsReciprocal c₁ ψ₁) :
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψ₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance ψ₀ σ)))).toReal /
        (n : ℝ)) atTop
      (𝓝 ((1 / 2) * ∫ x, (‖transfer ψ₁ x‖ ^ 2 / ‖transfer ψ₀ x‖ ^ 2 - 1 -
        Real.log (‖transfer ψ₁ x‖ ^ 2 / ‖transfer ψ₀ x‖ ^ 2))
          ∂(AddCircle.haarAddCircle (T := T)))) := by
  have hb₀ x := (filterSymbol_band (T := T) c₀ ψ₀ s σ hs1 hσ hc₀0 hc₀ hψ₀ hrec₀ x).1
  have hb₁ x := (filterSymbol_band (T := T) c₁ ψ₁ s σ hs1 hσ hc₁0 hc₁ hψ₁ hrec₁ x).1
  have hm : 0 < σ / (1 + s) ^ 2 := by
    have hs0 : 0 ≤ s := by simpa using hc₀ 0
    positivity
  have h := continuous_whittle_kl_limit (filterSymbol (T := T) ψ₀ σ) (filterSymbol ψ₁ σ)
    (filterSymbol_even ψ₀ σ hψ₀) (filterSymbol_even ψ₁ σ hψ₁) hm hb₀ hb₁
  simp only [filter_toeplitzSection ψ₀ σ hψ₀, filter_toeplitzSection ψ₁ σ hψ₁] at h
  convert h using 4
  funext x
  rw [(filterSymbol_complex ψ₀ σ hψ₀ x).2, (filterSymbol_complex ψ₁ σ hψ₁ x).2,
    mul_div_mul_left _ _ hσ.ne']

end StableFilter

section RecordLaw

/-- The record of the stationary causal filter of i.i.d. `N(0, σ)` news is the
centered Gaussian with the Toeplitz covariance of the convolution, at every
starting date. No Gaussian or covariance premise is placed on the output. -/
theorem stationary_filter_record_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (innov : ℤ → Lp ℝ 2 μ) (σ : ℝ≥0)
    (hind : iIndepFun (fun t => (innov t : Ω → ℝ)) μ)
    (hLaw : ∀ t, HasLaw (innov t : Ω → ℝ) (gaussianReal 0 σ) μ)
    (ψ : ℕ → ℝ) (hψ : Summable (fun j => ‖ψ j‖)) (n : ℕ) (offset : ℤ)
    (hS : (covarianceSection n (innovationCovariance ψ σ)).PosSemidef) :
    let X := fun t : ℤ => ((∑' j : ℕ, ψ j • innov (t - (j : ℤ)) : Lp ℝ 2 μ) : Ω → ℝ)
    μ.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X (offset + i.val) ω)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψ σ)) := by
  intro X
  have hX := centered_gaussian_filter_law μ innov σ hind hLaw ψ hψ
  let Y := fun i : Fin n => X (offset + i.val)
  have hY (i : Fin n) : MemLp (Y i) 2 μ := Lp.memLp _
  have hg : HasGaussianLaw (fun ω => WithLp.toLp 2 (fun i : Fin n => Y i ω)) μ := by
    classical
    let t : Fin n → ℤ := fun i => offset + i.val
    let L : ((Finset.univ.image t) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun x := WithLp.toLp 2 (fun i => x ⟨t i, by simp⟩)
        map_add' x y := by ext; simp
        map_smul' m x := by ext; simp }
    exact (hX.1.hasGaussianLaw _).map L
  have hMean : (∫ ω, WithLp.toLp 2 (fun i : Fin n => Y i ω) ∂μ :
      EuclideanSpace ℝ (Fin n)) = 0 := by
    ext i
    let ev : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
    change ev (∫ ω, WithLp.toLp 2 (fun i => Y i ω) ∂μ) = 0
    rw [← ev.integral_comp_comm hg.integrable]
    exact hX.2.1 (offset + i.val)
  have hc (i j : Fin n) : cov[Y i, Y j; μ] =
      covarianceSection n (innovationCovariance ψ σ) i j := by
    have h := hX.2.2 (offset + i.val) (offset + j.val)
    rw [show offset + (i.val : ℤ) - (offset + j.val) = (i.val : ℤ) - j.val by ring] at h
    exact h
  exact centered_gaussian_record_law_of_covariance μ Y hY hg hMean _ hS hc

end RecordLaw

section Cohort

open CurrentMM

/-- The normalized closed-loop impulse response of a cohort economy satisfies
the stable-filter hypotheses: its reciprocal is the explicit closed-loop
polynomial, with tail mass bounded by the stability index. -/
theorem cohort_filter_hypotheses {n : ℕ} (a κ K1 s : ℝ) (hκ : 0 < κ) (q rate : Fin n → ℝ)
    (hK1 : ∀ N, ∑ m ∈ Finset.range N, |cohortKernel q rate m| ≤ K1)
    (hs : |a| + κ * K1 ≤ s) (hs1 : s < 1) :
    clRecip a κ (cohortKernel q rate) 0 = 1 ∧
      (∀ N, ∑ j ∈ Finset.range N, |clRecip a κ (cohortKernel q rate) (j + 1)| ≤ s) ∧
      Summable (fun j => ‖actualCohortImpulse a κ q rate j / κ‖) ∧
      IsReciprocal (clRecip a κ (cohortKernel q rate))
        (fun j => actualCohortImpulse a κ q rate j / κ) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  refine ⟨rfl, fun N => ?_, ?_, ?_⟩
  · have h := p1_clRecip_l1 a κ K1 (cohortKernel q rate) hK1 (N + 1)
    rw [Finset.sum_range_succ'] at h
    have h0 : |clRecip a κ (cohortKernel q rate) 0| = 1 := by simp [clRecip]
    rw [h0, abs_of_pos hκ] at h
    linarith
  · have hl := p1_response_l1 a κ K1 s (cohortKernel q rate) (actualCohortImpulse a κ q rate)
      (p1_impulse_zero a κ q rate) (p1_impulse_closed_loop_recursion a κ q rate) hK1
      (by rwa [abs_of_pos hκ]) hs1
    have hsum : Summable (fun j => |actualCohortImpulse a κ q rate j|) :=
      summable_of_sum_range_le (fun _ => abs_nonneg _) hl
    simpa [Real.norm_eq_abs, abs_div, abs_of_pos hκ] using hsum.div_const κ
  · set g : ℕ → ℝ := fun j => actualCohortImpulse a κ q rate j / κ
    have hg0 : g 0 = 1 := by simp [g, p1_impulse_zero, hκ0]
    have hrec : ∀ t, g (t + 1) = a * g t +
        κ * ∑ j ∈ Finset.range (t + 1), cohortKernel q rate j * g (t - j) := by
      intro t
      simp only [g]
      rw [p1_impulse_closed_loop_recursion, add_div, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_div]
      congr 1
      · ring
      · exact Finset.sum_congr rfl (fun j _ => by field_simp)
    exact p1_closed_loop_reciprocal a κ _ g hg0 hrec

variable {T : ℝ} [Fact (0 < T)]

/-- **Theorem 6.1, stationary passive record.** For two cohort economies in the
model class of Theorem 6.1 (rates `1 - r_i = c + d s_i` with `|s_i| ≤ 1`,
nonnegative merged weights of total at most `W`, and the uniform stability
condition `|a| + κ W/(1-c-d) ≤ s < 1`), the normalized KL divergence between
the stationary passive price records (closed-loop impulse response normalized
by impact, i.i.d. `N(0, σ)` news) converges to the Whittle integral with
spectral ratio `|Ψ₁/Ψ₀|²`. -/
theorem passive_class_whittle_limit {K K' : ℕ} (a κ c d W s σ : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ)))).toReal /
        (n : ℝ)) atTop
      (𝓝 ((1 / 2) * ∫ x, (‖transfer g₁ x‖ ^ 2 / ‖transfer g₀ x‖ ^ 2 - 1 -
        Real.log (‖transfer g₁ x‖ ^ 2 / ‖transfer g₀ x‖ ^ 2))
          ∂(AddCircle.haarAddCircle (T := T)))) := by
  intro g₁ g₀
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
  obtain ⟨h₁0, h₁c, h₁s, h₁r⟩ := cohort_filter_hypotheses a κ _ s hκ q rate hK1 hs hs1
  obtain ⟨h₀0, h₀c, h₀s, h₀r⟩ := cohort_filter_hypotheses a κ _ s hκ q' rate' hK1' hs hs1
  exact stable_filter_whittle_limit _ g₀ _ g₁ s σ hs1 hσ h₀0 h₁0 h₀c h₁c h₀s h₁s h₀r h₁r

/-- **Theorem 6.1(i) hard pair, every `K ≥ 2`.** The Gauss and Gauss–Radau
economies of the existing passive-cost theorem have a stationary Whittle
divergence rate given by the spectral integral. -/
theorem passive_gauss_radau_whittle_limit (K : ℕ) (hK : 2 ≤ K)
    (a κ c d W s σ : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d < 1) (hW0 : 0 ≤ W) (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hσ : 0 < σ) :
    ∃ (sG wG sR wR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧
      (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j) ∧
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = c + d * sG i) → (∀ i, 1 - rate' i = c + d * sR i) →
        (∀ i, q i * rate i = W * wG i) → (∀ i, q' i * rate' i = W * wR i) →
        let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
        let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
        Tendsto (fun n : ℕ => (InformationTheory.klDiv
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
            (covarianceSection n (innovationCovariance g₁ σ)))
          (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ)))).toReal /
            (n : ℝ)) atTop
          (𝓝 ((1 / 2) * ∫ x, (‖transfer g₁ x‖ ^ 2 / ‖transfer g₀ x‖ ^ 2 - 1 -
            Real.log (‖transfer g₁ x‖ ^ 2 / ‖transfer g₀ x‖ ^ 2))
              ∂(AddCircle.haarAddCircle (T := T)))) := by
  obtain ⟨sG, wG, sR, wR, hsGm, hsRm, _, _, hsGb, hsRb, hwGp, hwRp, hwGs, hwRs, hmom, _⟩ :=
    p1_gauss_radau_general_K_exists K hK
  refine ⟨sG, wG, sR, wR, hsGm, hsRm, hwGp, hwRp, hwGs, hwRs, hmom, ?_⟩
  intro q rate q' rate' hr hr' hq hq'
  exact passive_class_whittle_limit a κ c d W s σ hκ hc hd hcd hs hs1 hσ q rate q' rate'
    (fun i => W * wG i) sG (fun i => W * wR i) sR hr hr' hq hq'
    (fun i => mul_nonneg hW0 (hwGp i).le) (fun i => mul_nonneg hW0 (hwRp i).le)
    (by rw [← Finset.mul_sum, hwGs, mul_one]) (by rw [← Finset.mul_sum, hwRs, mul_one])
    hsGb hsRb

/-- **Theorem 5.4(iv), passive record.** Under the hypotheses of the existing
uniform equilibrium lower bound (two inventory equilibria with identical
primitives and the grid compositions), the conclusions of that theorem hold
and, in addition, the stationary passive records of the two reduced-form
equilibria have the Whittle divergence rate given by the spectral integral. -/
theorem eqreduced_passive_whittle_limit
    (L : ℕ) (as ks c d W s sF2 sX2 : ℝ) (N Tr : ℕ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (variance : NNReal) (hv : variance ≠ 0)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1),
      qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1),
      qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (σ : ℝ) (hσ : 0 < σ) :
    (let D := 1 - ks * W / (1 - as)
    let ab := as * D
    let κ := ks * D
    let V := sF2 + ks ^ 2 * sX2
    let A := ks * D * (1 - as) / V
    let w := fun i => (qtilde i * rate i) * (D - (1 - rate i)) / (D - ab)
    let w' := fun i => (qtilde' i * rate' i) * (D - (1 - rate' i)) / (D - ab)
    0 < D ∧ (∀ i, 1 - rate i < D) ∧ (∀ i, 1 - rate' i < D) ∧
    (∀ i, 0 < w i) ∧ (∀ i, 0 < w' i) ∧
    D + κ * ∑ i, w i / (D - (1 - rate i)) = 1 ∧
    D + κ * ∑ i, w' i / (D - (1 - rate' i)) = 1 ∧
    κ * (D - ab) = A * V * D ∧
    (∀ (α₀ β₀ : ℝ), α₀ + β₀ ≤ 1 →
      ∀ (Ev : Set (ObservationRecord (N * Tr))), MeasurableSet Ev →
        (gaussianRecordLaw (N * Tr) (p1RepeatedMean N Tr (actualCohortImpulse as ks qtilde rate))
          variance).real Ev ≤ α₀ →
        (gaussianRecordLaw (N * Tr) (p1RepeatedMean N Tr (actualCohortImpulse as ks qtilde' rate'))
          variance).real Evᶜ ≤ β₀ →
        4 * (variance : ℝ) * (1 - α₀ - β₀) ^ 2 ≤
          N * (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2) * d ^ (2 * L + 1)) ^ 2)) ∧
    (let g₁ := fun j => actualCohortImpulse as ks qtilde rate j / ks
    let g₀ := fun j => actualCohortImpulse as ks qtilde' rate' j / ks
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance g₁ σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance g₀ σ)))).toReal /
        (n : ℝ)) atTop
      (𝓝 ((1 / 2) * ∫ x, (‖transfer g₁ x‖ ^ 2 / ‖transfer g₀ x‖ ^ 2 - 1 -
        Real.log (‖transfer g₁ x‖ ^ 2 / ‖transfer g₀ x‖ ^ 2))
          ∂(AddCircle.haarAddCircle (T := T))))) := by
  refine ⟨p1_eqreduced_minimax_lower_bound_uniform L as ks c d W s sF2 sX2 N Tr qtilde rate
    qtilde' rate' variance hv has0 has1 hks hsF2 hsX2 hc hd hcd hW hs hs1 hr hr' hq hq', ?_⟩
  have hpow : (0 : ℝ) < 2 ^ (2 * L) := by positivity
  obtain ⟨hodd, heven⟩ := p1_grid_half_weight L
  have hsum : ∑ i : Fin (L + 1), qtilde i * rate i ≤ W := by
    simp only [hq]
    rw [Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i + 1) : ℝ) / 2 ^ (2 * L)),
      ← Finset.sum_div, ← Finset.mul_sum, hodd, mul_div_assoc, div_self hpow.ne', mul_one]
  have hsum' : ∑ i : Fin (L + 1), qtilde' i * rate' i ≤ W := by
    simp only [hq']
    rw [Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i) : ℝ) / 2 ^ (2 * L)),
      ← Finset.sum_div, ← Finset.mul_sum, heven, mul_div_assoc, div_self hpow.ne', mul_one]
  exact passive_class_whittle_limit as ks c d W s σ hks hc hd.le hcd
    (by rwa [abs_of_pos hks] at hs) hs1 hσ qtilde rate qtilde' rate'
    (fun i => qtilde i * rate i) (fun i => gridNode L (2 * (i : ℕ) + 1))
    (fun i => qtilde' i * rate' i) (fun i => gridNode L (2 * (i : ℕ))) hr hr'
    (fun _ => rfl) (fun _ => rfl)
    (fun i => by rw [hq i]; positivity) (fun i => by rw [hq' i]; positivity) hsum hsum'
    (fun i => p1_gridNode_abs_le L _ (by omega)) (fun i => p1_gridNode_abs_le L _ (by omega))

end Cohort

section ActualLaws

variable {T : ℝ} [Fact (0 < T)]

/-- **Stationary Whittle limit for the actual record laws.** Each economy's
pricing-error record is built from its own i.i.d. `N(0, σ)` news on its own
probability space; the normalized divergence between the laws of the two
length-`n` records converges to the Whittle integral. -/
theorem stable_filter_whittle_limit_actual {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω₁] (μ₀ : Measure Ω₀) (μ₁ : Measure Ω₁)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (innov₀ : ℤ → Lp ℝ 2 μ₀) (innov₁ : ℤ → Lp ℝ 2 μ₁) (σ : ℝ≥0) (hσ : 0 < (σ : ℝ))
    (hind₀ : iIndepFun (fun t => (innov₀ t : Ω₀ → ℝ)) μ₀)
    (hind₁ : iIndepFun (fun t => (innov₁ t : Ω₁ → ℝ)) μ₁)
    (hLaw₀ : ∀ t, HasLaw (innov₀ t : Ω₀ → ℝ) (gaussianReal 0 σ) μ₀)
    (hLaw₁ : ∀ t, HasLaw (innov₁ t : Ω₁ → ℝ) (gaussianReal 0 σ) μ₁)
    (c₀ ψ₀ c₁ ψ₁ : ℕ → ℝ) (s : ℝ) (hs1 : s < 1) (hc₀0 : c₀ 0 = 1) (hc₁0 : c₁ 0 = 1)
    (hc₀ : ∀ N, ∑ j ∈ Finset.range N, |c₀ (j + 1)| ≤ s)
    (hc₁ : ∀ N, ∑ j ∈ Finset.range N, |c₁ (j + 1)| ≤ s)
    (hψ₀ : Summable (fun j => ‖ψ₀ j‖)) (hψ₁ : Summable (fun j => ‖ψ₁ j‖))
    (hrec₀ : CurrentMM.IsReciprocal c₀ ψ₀) (hrec₁ : CurrentMM.IsReciprocal c₁ ψ₁)
    (offset₀ offset₁ : ℤ) :
    let X₀ := fun t : ℤ => ((∑' j : ℕ, ψ₀ j • innov₀ (t - (j : ℤ)) : Lp ℝ 2 μ₀) : Ω₀ → ℝ)
    let X₁ := fun t : ℤ => ((∑' j : ℕ, ψ₁ j • innov₁ (t - (j : ℤ)) : Lp ℝ 2 μ₁) : Ω₁ → ℝ)
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (μ₁.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X₁ (offset₁ + i.val) ω)))
      (μ₀.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X₀ (offset₀ + i.val) ω)))).toReal /
        (n : ℝ)) atTop
      (𝓝 ((1 / 2) * ∫ x, (‖transfer ψ₁ x‖ ^ 2 / ‖transfer ψ₀ x‖ ^ 2 - 1 -
        Real.log (‖transfer ψ₁ x‖ ^ 2 / ‖transfer ψ₀ x‖ ^ 2))
          ∂(AddCircle.haarAddCircle (T := T)))) := by
  intro X₀ X₁
  have hs0 : 0 ≤ s := by simpa using hc₀ 0
  have hm : 0 < (σ : ℝ) / (1 + s) ^ 2 := by positivity
  have hpsd (c ψ : ℕ → ℝ) (hc0 : c 0 = 1) (hc : ∀ N, ∑ j ∈ Finset.range N, |c (j + 1)| ≤ s)
      (hψ : Summable (fun j => ‖ψ j‖)) (hrec : CurrentMM.IsReciprocal c ψ) (n : ℕ) :
      (covarianceSection n (innovationCovariance ψ σ)).PosSemidef := by
    rw [← filter_toeplitzSection (T := T) ψ σ hψ n]
    exact (toeplitzSection_posDef n _ hm
      (fun x => (filterSymbol_band (T := T) c ψ s σ hs1 hσ hc0 hc hψ hrec x).1)).posSemidef
  refine (stable_filter_whittle_limit (T := T) c₀ ψ₀ c₁ ψ₁ s σ hs1 hσ hc₀0 hc₁0 hc₀ hc₁ hψ₀ hψ₁
    hrec₀ hrec₁).congr (fun n => ?_)
  rw [stationary_filter_record_law μ₀ innov₀ σ hind₀ hLaw₀ ψ₀ hψ₀ n offset₀
      (hpsd c₀ ψ₀ hc₀0 hc₀ hψ₀ hrec₀ n),
    stationary_filter_record_law μ₁ innov₁ σ hind₁ hLaw₁ ψ₁ hψ₁ n offset₁
      (hpsd c₁ ψ₁ hc₁0 hc₁ hψ₁ hrec₁ n)]

end ActualLaws

section PaperForm

open CurrentMM

/-- Half the Haar mean on the circle of length `2π` is the paper's
`(4π)⁻¹ ∫_{-π}^{π} dω`. -/
theorem half_haar_eq_paper (g : AddCircle (2 * Real.pi) → ℝ) :
    (1 / 2) * (∫ x, g x ∂AddCircle.haarAddCircle) =
      (4 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, g (ω : AddCircle (2 * Real.pi)) := by
  rw [haar_integral_eq_interval g, ← mul_assoc]
  congr 1
  field_simp
  ring

/-- **Theorem 6.1 in the paper's form.** For two cohort economies in the model
class of Theorem 6.1, with stationary passive pricing-error records driven by
i.i.d. `N(0, σ)` news, the actual divergence per observation converges to
`I = (4π)⁻¹ ∫_{-π}^{π} [ρ - 1 - log ρ] dω` with `ρ = f₁/f₀ = |H₁/H₀|²`. -/
theorem passive_class_whittle_rate_paper {K K' : ℕ} {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω₁] (μ₀ : Measure Ω₀) (μ₁ : Measure Ω₁)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (innov₀ : ℤ → Lp ℝ 2 μ₀) (innov₁ : ℤ → Lp ℝ 2 μ₁) (σ : ℝ≥0) (hσ : 0 < (σ : ℝ))
    (hind₀ : iIndepFun (fun t => (innov₀ t : Ω₀ → ℝ)) μ₀)
    (hind₁ : iIndepFun (fun t => (innov₁ t : Ω₁ → ℝ)) μ₁)
    (hLaw₀ : ∀ t, HasLaw (innov₀ t : Ω₀ → ℝ) (gaussianReal 0 σ) μ₀)
    (hLaw₁ : ∀ t, HasLaw (innov₁ t : Ω₁ → ℝ) (gaussianReal 0 σ) μ₁)
    (a κ c d W s : ℝ) (hκ : 0 < κ)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d < 1)
    (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (w sn : Fin K → ℝ) (w' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + d * sn i) (hr' : ∀ i, 1 - rate' i = c + d * sn' i)
    (hq : ∀ i, q i * rate i = w i) (hq' : ∀ i, q' i * rate' i = w' i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hsum : ∑ i, w i ≤ W) (hsum' : ∑ i, w' i ≤ W)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1) (offset₀ offset₁ : ℤ) :
    let g₁ := fun j => actualCohortImpulse a κ q rate j / κ
    let g₀ := fun j => actualCohortImpulse a κ q' rate' j / κ
    let X₀ := fun t : ℤ => ((∑' j : ℕ, g₀ j • innov₀ (t - (j : ℤ)) : Lp ℝ 2 μ₀) : Ω₀ → ℝ)
    let X₁ := fun t : ℤ => ((∑' j : ℕ, g₁ j • innov₁ (t - (j : ℤ)) : Lp ℝ 2 μ₁) : Ω₁ → ℝ)
    let ρ := fun ω : ℝ => ‖transfer (T := 2 * Real.pi) g₁ ω‖ ^ 2 /
      ‖transfer (T := 2 * Real.pi) g₀ ω‖ ^ 2
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (μ₁.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X₁ (offset₁ + i.val) ω)))
      (μ₀.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X₀ (offset₀ + i.val) ω)))).toReal /
        (n : ℝ)) atTop
      (𝓝 ((4 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, (ρ ω - 1 - Real.log (ρ ω)))) := by
  intro g₁ g₀ X₀ X₁ ρ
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
  obtain ⟨h₁0, h₁c, h₁s, h₁r⟩ := cohort_filter_hypotheses a κ _ s hκ q rate hK1 hs hs1
  obtain ⟨h₀0, h₀c, h₀s, h₀r⟩ := cohort_filter_hypotheses a κ _ s hκ q' rate' hK1' hs hs1
  have h := stable_filter_whittle_limit_actual (T := 2 * Real.pi) μ₀ μ₁ innov₀ innov₁ σ hσ
    hind₀ hind₁ hLaw₀ hLaw₁ _ g₀ _ g₁ s hs1 h₀0 h₁0 h₀c h₁c h₀s h₁s h₀r h₁r offset₀ offset₁
  rw [half_haar_eq_paper] at h
  exact h

/-- **Theorem 5.4(iv) in the paper's form.** For the two inventory equilibria
of the uniform equilibrium lower bound (grid compositions, uniform stability
of the reduced form), the actual stationary passive records of the two
reduced-form equilibria have divergence per observation converging to
`(4π)⁻¹ ∫_{-π}^{π} [ρ - 1 - log ρ] dω` with `ρ = |H₁/H₀|²`. -/
theorem eqreduced_passive_whittle_rate_paper {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ω₁] (μ₀ : Measure Ω₀) (μ₁ : Measure Ω₁)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (innov₀ : ℤ → Lp ℝ 2 μ₀) (innov₁ : ℤ → Lp ℝ 2 μ₁) (σ : ℝ≥0) (hσ : 0 < (σ : ℝ))
    (hind₀ : iIndepFun (fun t => (innov₀ t : Ω₀ → ℝ)) μ₀)
    (hind₁ : iIndepFun (fun t => (innov₁ t : Ω₁ → ℝ)) μ₁)
    (hLaw₀ : ∀ t, HasLaw (innov₀ t : Ω₀ → ℝ) (gaussianReal 0 σ) μ₀)
    (hLaw₁ : ∀ t, HasLaw (innov₁ t : Ω₁ → ℝ) (gaussianReal 0 σ) μ₁)
    (L : ℕ) (as ks c d W s : ℝ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ) (hks : 0 < ks)
    (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d < 1)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) (hW : 0 < W)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1),
      qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1),
      qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (offset₀ offset₁ : ℤ) :
    let g₁ := fun j => actualCohortImpulse as ks qtilde rate j / ks
    let g₀ := fun j => actualCohortImpulse as ks qtilde' rate' j / ks
    let X₀ := fun t : ℤ => ((∑' j : ℕ, g₀ j • innov₀ (t - (j : ℤ)) : Lp ℝ 2 μ₀) : Ω₀ → ℝ)
    let X₁ := fun t : ℤ => ((∑' j : ℕ, g₁ j • innov₁ (t - (j : ℤ)) : Lp ℝ 2 μ₁) : Ω₁ → ℝ)
    let ρ := fun ω : ℝ => ‖transfer (T := 2 * Real.pi) g₁ ω‖ ^ 2 /
      ‖transfer (T := 2 * Real.pi) g₀ ω‖ ^ 2
    Tendsto (fun n : ℕ => (InformationTheory.klDiv
      (μ₁.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X₁ (offset₁ + i.val) ω)))
      (μ₀.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X₀ (offset₀ + i.val) ω)))).toReal /
        (n : ℝ)) atTop
      (𝓝 ((4 * Real.pi)⁻¹ * ∫ ω in (-Real.pi)..Real.pi, (ρ ω - 1 - Real.log (ρ ω)))) := by
  have hpow : (0 : ℝ) < 2 ^ (2 * L) := by positivity
  obtain ⟨hodd, heven⟩ := p1_grid_half_weight L
  have hsum : ∑ i : Fin (L + 1), qtilde i * rate i ≤ W := by
    simp only [hq]
    rw [Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i + 1) : ℝ) / 2 ^ (2 * L)),
      ← Finset.sum_div, ← Finset.mul_sum, hodd, mul_div_assoc, div_self hpow.ne', mul_one]
  have hsum' : ∑ i : Fin (L + 1), qtilde' i * rate' i ≤ W := by
    simp only [hq']
    rw [Fin.sum_univ_eq_sum_range (fun i => W * ((2 * L + 1).choose (2 * i) : ℝ) / 2 ^ (2 * L)),
      ← Finset.sum_div, ← Finset.mul_sum, heven, mul_div_assoc, div_self hpow.ne', mul_one]
  exact passive_class_whittle_rate_paper μ₀ μ₁ innov₀ innov₁ σ hσ hind₀ hind₁ hLaw₀ hLaw₁
    as ks c d W s hks hc hd.le hcd (by rwa [abs_of_pos hks] at hs) hs1 qtilde rate qtilde' rate'
    (fun i => qtilde i * rate i) (fun i => gridNode L (2 * (i : ℕ) + 1))
    (fun i => qtilde' i * rate' i) (fun i => gridNode L (2 * (i : ℕ))) hr hr'
    (fun _ => rfl) (fun _ => rfl)
    (fun i => by rw [hq i]; positivity) (fun i => by rw [hq' i]; positivity) hsum hsum'
    (fun i => p1_gridNode_abs_le L _ (by omega)) (fun i => p1_gridNode_abs_le L _ (by omega))
    offset₀ offset₁

end PaperForm

end Paper1Revision39
