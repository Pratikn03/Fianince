import CurrentProofs.Paper1NearCritical
import PublicationRevision95a10

/-!
# Paper 1, Revision 95a12: Supplement Proposition S4.5 and Appendix Proposition T1.7 (near instability)

The economies are `A`, the Gauss economy, and `B`, the Gauss-Radau economy with its weights multiplied by `1 + c`; both
have feedback budget `1 - ε` at the persistence `a(ε) = 1 - ε - κ ∑ w_i/(1 - r_i)`.

* `kl_le_of_relative`: a relative bound between two covariance matrices bounds the Gaussian divergence.
* `denominator_lower`: `|1 - Φ(z)| ≥ c |1 - z|` on the unit circle, with `c` free of the margin `ε`. This replaces Step
  2 of the printed proof: no Perron argument and no limit economy are needed, and `a(ε) ≥ 0` is enough.
* `budget_matched_records`: the divergence of `n` observations is at most `16 n ρ²`, for every `n` and every `ε`.
* `supp_S4_5`, `appendix_T1_7`.
-/

open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Topology NNReal ENNReal Matrix

namespace Paper1Revision95A

universe u v

open Paper1Revision27 Paper1Revision31 Paper1Revision39 Paper1Revision40 Paper1Revision41 Paper1Revision45
  Paper1Revision82 Paper1Revision84 Paper1Revision85 Paper1Revision86 CurrentMM

section Matrix

theorem sandwich_quad {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((A*S*star A)*ᵥx) = (star A *ᵥ x) ⬝ᵥ (S*ᵥ (star A*ᵥx)) := by
  have hA : star A = Aᵀ := by ext i j; simp
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hAx : x ᵥ* A = star A *ᵥ x := by rw [hA, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rw [Matrix.dotProduct_mulVec, hAx]

/-- If `|xᵀ T x - xᵀ S x| ≤ θ xᵀ S x` for all `x`, with `θ ≤ 1/2`, then `KL(N(0, T) ‖ N(0, S)) ≤ n θ²`. -/
theorem kl_le_of_relative (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) (hT : T.PosDef) (θ : ℝ)
    (hθ : θ ≤ 1/2) (h : ∀ x : Fin n → ℝ, |x ⬝ᵥ (T*ᵥx)-x ⬝ᵥ (S*ᵥx)| ≤ θ*(x ⬝ᵥ (S*ᵥx))) :
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T) (multivariateGaussian 0 S) ≤
      ENNReal.ofReal (n*θ^2) := by
  obtain ⟨v, _, ⟨A, _, hI, hD⟩, hKL⟩ := Paper1Revision25.positive_definite_gaussian_record_kl n S T hS hT
  have hv (i : Fin n) : |(v i:ℝ)-1| ≤ θ := by
    let x : Fin n → ℝ := Pi.single i 1
    have h1 := h (star A*ᵥx)
    rw [← sandwich_quad, ← sandwich_quad, hD, hI] at h1
    simpa [x, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, ite_mul, Matrix.one_apply] using h1
  rw [hKL]
  calc _ ≤ ∑ _i : Fin n, ENNReal.ofReal (θ^2) := by
        refine Finset.sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal ?_
        have h1 := p1_kl_integrand_le (v i) ((hv i).trans hθ)
        have h2 : ((v i:ℝ)-1)^2 ≤ θ^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
        linarith
    _ = ENNReal.ofReal (n*θ^2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg n),
          ENNReal.ofReal_natCast]

/-- A pointwise relative bound between two spectra gives the same bound between the quadratic forms of their records. -/
theorem toeplitz_relative {T : ℝ} [Fact (0 < T)] (n : ℕ) (f g : C(AddCircle T, ℝ)) (θ : ℝ)
    (h : ∀ x, |g x-f x| ≤ θ*f x) (x : Fin n → ℝ) :
    |x ⬝ᵥ (toeplitzSection n g*ᵥx)-x ⬝ᵥ (toeplitzSection n f*ᵥx)| ≤ θ*(x ⬝ᵥ (toeplitzSection n f*ᵥx)) := by
  have key (a : C(AddCircle T, ℝ)) (ha : ∀ y, 0 ≤ a y) : 0 ≤ x ⬝ᵥ (toeplitzSection n a*ᵥx) := by
    have h1 := (toeplitz_quadratic_bounds (n := n) a 0 ‖a‖ (fun y => ⟨ha y,
        (le_abs_self _).trans (a.norm_coe_le_norm y)⟩) x).1
    simpa using h1
  have h1 := key (θ • f+(1:ℝ) • (f-g)) fun y => by
    have := (abs_le.mp (h y)).2
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul,
        one_mul]; linarith
  have h2 := key (θ • f+(1:ℝ) • (g-f)) fun y => by
    have := (abs_le.mp (h y)).1
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul,
        one_mul]; linarith
  rw [toeplitzSection_lincomb, toeplitzSection_sub, one_smul, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub, smul_eq_mul] at h1 h2
  rw [abs_le]; constructor <;> linarith

end Matrix

section Denominator

/-- On the unit circle, `1 - z^n` is at most `n |1 - z|`, and it differs from `n (1 - z)` by at most `n(n-1)/2 |1 -
z|²`. -/
theorem one_sub_pow_bounds {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖1-z^n‖ ≤ n*‖1-z‖ ∧ ‖1-z^n-n*(1-z)‖ ≤ (n.choose 2:ℝ)*‖1-z‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : ‖z^n‖ = 1 := by rw [norm_pow, hz, one_pow]
    constructor
    · rw [show 1-z^(n+1) = (1-z^n)+z^n*(1-z) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hn, one_mul]; push_cast; linarith [ih.1]
    · rw [show 1-z^(n+1)-((n+1:ℕ):ℂ)*(1-z) = (1-z^n-n*(1-z))-(1-z^n)*(1-z) by push_cast; ring]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Nat.choose_succ_succ' n 1, Nat.choose_one_right]; push_cast
      nlinarith [ih.1, ih.2, norm_nonneg (1-z), mul_le_mul_of_nonneg_right ih.1 (norm_nonneg (1-z))]

/-- **The denominator near the unit root.** Nonnegative coefficients `φ_j` with sum `1 - ε`, `ε ≥ 0`, first coefficient
at least `p > 0` and `∑ binom(j+1, 2) φ_j ≤ M`. Then `|1 - ∑ φ_j z^{j+1}| ≥ c |1 - z|` on the unit circle, with
`c = min(p/2, p²/(4M))`, whatever `ε` is. -/
theorem denominator_lower (φ : ℕ → ℝ) (hφ : ∀ j, 0 ≤ φ j) (ε p M : ℝ) (hε : 0 ≤ ε) (hp : 0 < p) (hM : 0 < M)
    (h0 : p ≤ φ 0) (hsum : HasSum φ (1-ε)) (hmom : Summable fun j => ((j+1).choose 2:ℝ)*φ j)
    (hM2 : ∑' j, ((j+1).choose 2:ℝ)*φ j ≤ M) (z : ℂ) (hz : ‖z‖ = 1) :
    min (p/2) (p^2/(4*M))*‖1-z‖ ≤ ‖1-∑' j, (φ j:ℂ)*z^(j+1)‖ := by
  have hzs : Summable fun j => (φ j:ℂ)*z^(j+1) := by
    refine Summable.of_norm ?_
    simpa [norm_mul, norm_pow, hz, abs_of_nonneg (hφ _)] using hsum.summable
  have hφc : HasSum (fun j => (φ j:ℂ)) ((1-ε:ℝ):ℂ) := Complex.hasSum_ofReal.mpr hsum
  have hmain : HasSum (fun j => (φ j:ℂ)*(1-z^(j+1))) ((1-ε:ℝ)-∑' j, (φ j:ℂ)*z^(j+1)) := by
    simpa only [mul_sub, mul_one] using hφc.sub hzs.hasSum
  set t := ‖1-z‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hre : (1-z).re = t^2/2 := by
    have h1 : t^2 = (1-z).re^2+(1-z).im^2 := by rw [ht, Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : z.re^2+z.im^2 = 1 := by
      have : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [← this, hz]; norm_num
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at h1 ⊢
    linarith
  have hrepow (n : ℕ) : 0 ≤ (1-z^n).re := by
    have : (z^n).re ≤ 1 := (Complex.re_le_norm _).trans (by rw [norm_pow, hz, one_pow])
    simp only [Complex.sub_re, Complex.one_re]; linarith
  set D := 1-∑' j, (φ j:ℂ)*z^(j+1) with hD
  have hDe : D = (ε:ℂ)+∑' j, (φ j:ℂ)*(1-z^(j+1)) := by rw [hmain.tsum_eq, hD]; push_cast; ring
  -- far from one: the real part of the first term
  have hfar : p*(t^2/2) ≤ ‖D‖ := by
    have h1 : HasSum (fun j => φ j*(1-z^(j+1)).re) (∑' j, (φ j:ℂ)*(1-z^(j+1))).re := by
      have := Complex.hasSum_re hmain.summable.hasSum
      simpa only [Complex.re_ofReal_mul] using this
    have h2 : φ 0*(1-z^(0+1)).re ≤ (∑' j, (φ j:ℂ)*(1-z^(j+1))).re := by
      rw [← h1.tsum_eq]; exact h1.summable.le_tsum 0 fun j _ => mul_nonneg (hφ j) (hrepow _)
    rw [zero_add, pow_one, hre] at h2
    calc p*(t^2/2) ≤ φ 0*(t^2/2) := mul_le_mul_of_nonneg_right h0 (by positivity)
      _ ≤ D.re := by rw [hDe, Complex.add_re, Complex.ofReal_re]; linarith
      _ ≤ ‖D‖ := Complex.re_le_norm _
  -- near one: the linear term
  have hnear : p*t-M*t^2 ≤ ‖D‖ := by
    have hch (j : ℕ) : ((j+1:ℕ):ℝ) ≤ 1+((j+1).choose 2:ℝ) := by
      have : j+1 ≤ 1+(j+1).choose 2 := by
        rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]; omega
      exact_mod_cast this
    have hlin : Summable fun j => ((j+1:ℕ):ℝ)*φ j :=
      (hsum.summable.add hmom).of_nonneg_of_le (fun j => mul_nonneg (Nat.cast_nonneg _) (hφ j)) fun j => by
        have := mul_le_mul_of_nonneg_right (hch j) (hφ j); linarith
    set M1 := ∑' j, ((j+1:ℕ):ℝ)*φ j with hM1
    have hM1p : p ≤ M1 := by
      have h2 : ((0+1:ℕ):ℝ)*φ 0 ≤ M1 := hlin.le_tsum 0 fun j _ => mul_nonneg (Nat.cast_nonneg _) (hφ j)
      rw [zero_add, Nat.cast_one, one_mul] at h2; linarith
    have hlinc : HasSum (fun j => (φ j:ℂ)*(((j+1:ℕ):ℂ)*(1-z))) ((M1:ℂ)*(1-z)) := by
      have h2 := (Complex.hasSum_ofReal.mpr hlin.hasSum).mul_right (1-z)
      refine h2.congr_fun ?_
      intro j; push_cast; ring
    have hR : ‖(∑' j, (φ j:ℂ)*(1-z^(j+1)))-(M1:ℂ)*(1-z)‖ ≤ M*t^2 := by
      have h3 := hmain.summable.hasSum.sub hlinc
      rw [← h3.tsum_eq]
      have hb (j : ℕ) : ‖(φ j:ℂ)*(1-z^(j+1))-(φ j:ℂ)*(((j+1:ℕ):ℂ)*(1-z))‖ ≤ ((j+1).choose 2:ℝ)*φ j*t^2 := by
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ j)]
        calc _ ≤ φ j*(((j+1).choose 2:ℝ)*t^2) := mul_le_mul_of_nonneg_left (one_sub_pow_bounds hz (j+1)).2 (hφ j)
          _ = _ := by ring
      refine (tsum_of_norm_bounded (hmom.mul_right (t^2)).hasSum hb).trans ?_
      rw [tsum_mul_right]; exact mul_le_mul_of_nonneg_right hM2 (sq_nonneg t)
    have hlead : M1*t ≤ ‖(ε:ℂ)+(M1:ℂ)*(1-z)‖ := by
      have hM10 : 0 ≤ M1 := hp.le.trans hM1p
      have h4 : (M1*t)^2 ≤ ‖(ε:ℂ)+(M1:ℂ)*(1-z)‖^2 := by
        have h5 : t^2 = (1-z).re^2+(1-z).im^2 := by rw [ht, Complex.sq_norm, Complex.normSq_apply]; ring
        rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, h5]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.add_im, Complex.ofReal_im,
          Complex.im_ofReal_mul, zero_add]
        have h6 : 0 ≤ (1-z).re := by rw [hre]; positivity
        nlinarith [mul_nonneg hε (mul_nonneg hM10 h6), sq_nonneg ε]
      exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h4
    have h7 : ‖(ε:ℂ)+(M1:ℂ)*(1-z)‖ ≤ ‖D‖+M*t^2 := by
      have e : (ε:ℂ)+(M1:ℂ)*(1-z) = D-((∑' j, (φ j:ℂ)*(1-z^(j+1)))-(M1:ℂ)*(1-z)) := by rw [hDe]; ring
      rw [e]; exact (norm_sub_le _ _).trans (by linarith)
    have h8 := mul_le_mul_of_nonneg_right hM1p ht0
    linarith
  rcases le_total t (p/(2*M)) with h1 | h1
  · rw [le_div_iff₀ (by positivity)] at h1
    calc min (p/2) (p^2/(4*M))*t ≤ p/2*t := mul_le_mul_of_nonneg_right (min_le_left _ _) ht0
      _ ≤ p*t-M*t^2 := by nlinarith
      _ ≤ _ := hnear
  · calc min (p/2) (p^2/(4*M))*t ≤ p^2/(4*M)*t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht0
      _ = p*(p/(2*M)*t/2) := by field_simp; ring
      _ ≤ p*(t*t/2) := by gcongr
      _ = p*(t^2/2) := by ring
      _ ≤ _ := hfar

end Denominator

section Records

/-- **Two autoregressions with the same coefficient sum.** If both have coefficients with sum `1 - ε`, `ε > 0`, the
first satisfies the hypotheses of `denominator_lower` and `∑ (j+1) |φ₁ - φ₀| ≤ G`, then with `ρ = G/c ≤ 1/8` the
divergence of `n` stationary observations is at most `16 n ρ²`. -/
theorem budget_matched_kl (φ₀ ψ₀ φ₁ ψ₁ : ℕ → ℝ) (hφ₀ : ∀ j, 0 ≤ φ₀ j) (ε p M G : ℝ) (hε : 0 < ε)
    (hp : 0 < p) (hM : 0 < M) (h0 : p ≤ φ₀ 0) (hsum₀ : HasSum φ₀ (1-ε)) (hsum₁ : HasSum φ₁ (1-ε))
    (hmom : Summable fun j => ((j+1).choose 2:ℝ)*φ₀ j) (hM2 : ∑' j, ((j+1).choose 2:ℝ)*φ₀ j ≤ M)
    (hG : ∀ N, ∑ j ∈ Finset.range N, ((j+1:ℕ):ℝ)*|φ₁ j-φ₀ j| ≤ G)
    (hst₀ : StableTaps φ₀ ψ₀ ε) (hst₁ : StableTaps φ₁ ψ₁ ε) (σ : ℝ) (hσ : 0 < σ)
    (hρ : G/min (p/2) (p^2/(4*M)) ≤ 1/8) (n : ℕ) :
    klDiv (recordLaw n ψ₁ σ) (recordLaw n ψ₀ σ) ≤ ENNReal.ofReal (16*n*(G/min (p/2) (p^2/(4*M)))^2) := by
  set c := min (p/2) (p^2/(4*M)) with hc
  have hc0 : 0 < c := by positivity
  have hG0 : 0 ≤ G := by simpa using hG 0
  set ρ := G/c with hρd
  have hρ0 : 0 ≤ ρ := by positivity
  have hsym₀ x := ar_record_symbol (T := 2*Real.pi) φ₀ ψ₀ ε σ hε hσ hst₀.summable hst₀.response hst₀.budget hst₀.zero
      hst₀.step x
  have hsym₁ x := ar_record_symbol (T := 2*Real.pi) φ₁ ψ₁ ε σ hε hσ hst₁.summable hst₁.response hst₁.budget hst₁.zero
      hst₁.step x
  have hrel : ∀ x, |filterSymbol (T := 2*Real.pi) ψ₁ σ x-filterSymbol ψ₀ σ x| ≤ 4*ρ*filterSymbol ψ₀ σ x := by
    intro x
    set z : ℂ := fourier 1 x with hzd
    have hz : ‖z‖ = 1 := by rw [hzd, fourier_apply]; exact Circle.norm_coe _
    set D₀ := 1-Paper1Revision39.arSymbol φ₀ x
    set D₁ := 1-Paper1Revision39.arSymbol φ₁ x
    have hl₀ : 0 < ‖D₀‖ := by
      have h1 := norm_sub_norm_le (1:ℂ) (Paper1Revision39.arSymbol φ₀ x)
      rw [norm_one] at h1; linarith [(hsym₀ x).1]
    have hlow : c*‖1-z‖ ≤ ‖D₀‖ := denominator_lower φ₀ hφ₀ ε p M hε.le hp hM h0 hsum₀ hmom hM2 z hz
    have hs (φ : ℕ → ℝ) (h : Summable fun j => ‖φ j‖) : Summable fun j => (φ j:ℂ)*z^(j+1) :=
      Summable.of_norm (by simpa [norm_mul, norm_pow, hz] using h)
    have hdiff : ‖D₁-D₀‖ ≤ G*‖1-z‖ := by
      have h1 : HasSum (fun j => ((φ₁ j-φ₀ j:ℝ):ℂ)*(1-z^(j+1))) (D₁-D₀) := by
        have h2 := (Complex.hasSum_ofReal.mpr (hsum₁.sub hsum₀)).sub
          ((hs φ₁ hst₁.summable).hasSum.sub (hs φ₀ hst₀.summable).hasSum)
        rw [sub_self, Complex.ofReal_zero] at h2
        have e : D₁-D₀ = 0-((∑' j, (φ₁ j:ℂ)*z^(j+1))-∑' j, (φ₀ j:ℂ)*z^(j+1)) := by
          simp only [D₁, D₀, Paper1Revision39.arSymbol]; ring
        rw [e]
        refine h2.congr_fun ?_
        intro j; push_cast; ring
      have hb (j : ℕ) : ‖((φ₁ j-φ₀ j:ℝ):ℂ)*(1-z^(j+1))‖ ≤ ((j+1:ℕ):ℝ)*|φ₁ j-φ₀ j| * ‖1-z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ |φ₁ j-φ₀ j| * (((j+1:ℕ):ℝ)*‖1-z‖) :=
              mul_le_mul_of_nonneg_left (one_sub_pow_bounds hz (j+1)).1 (abs_nonneg _)
          _ = _ := by ring
      have hsG : Summable fun j => ((j+1:ℕ):ℝ)*|φ₁ j-φ₀ j| :=
        summable_of_sum_range_le (fun j => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hG
      rw [← h1.tsum_eq]
      refine (tsum_of_norm_bounded (hsG.mul_right ‖1-z‖).hasSum hb).trans ?_
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right
        (Real.tsum_le_of_sum_range_le (fun j => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) hG) (norm_nonneg _)
    have hw : ‖(D₁-D₀)/D₀‖ ≤ ρ := by
      rw [norm_div, div_le_iff₀ hl₀]
      calc ‖D₁-D₀‖ ≤ G*‖1-z‖ := hdiff
        _ = ρ*(c*‖1-z‖) := by rw [hρd]; field_simp
        _ ≤ ρ*‖D₀‖ := mul_le_mul_of_nonneg_left hlow hρ0
    have hD₀ : D₀ ≠ 0 := norm_pos_iff.mp hl₀
    have hratio := p1_spectral_ratio_close ((D₁-D₀)/D₀) (hw.trans hρ)
    have e1 : 1+(D₁-D₀)/D₀ = D₁/D₀ := by field_simp; ring
    rw [e1, norm_div] at hratio
    have e2 : filterSymbol (T := 2*Real.pi) ψ₁ σ x-filterSymbol ψ₀ σ x =
        (((‖D₁‖/‖D₀‖)^2)⁻¹-1)*filterSymbol (T := 2*Real.pi) ψ₀ σ x := by
      rw [(hsym₁ x).2.2.1, (hsym₀ x).2.2.1]
      change σ/‖D₁‖^2-σ/‖D₀‖^2 = (((‖D₁‖/‖D₀‖)^2)⁻¹-1)*(σ/‖D₀‖^2)
      rw [div_pow, inv_div]; field_simp
    have hpos : 0 ≤ filterSymbol (T := 2*Real.pi) ψ₀ σ x := by
      rw [(hsym₀ x).2.2.1]; positivity
    rw [e2, abs_mul, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_right (hratio.trans (by linarith)) hpos
  have hpd (ψ : ℕ → ℝ) (h : ∀ x, filterSymbol (T := 2*Real.pi) ψ σ x ∈ Icc (σ/4) (σ/ε^2)) :
      (toeplitzSection n (filterSymbol (T := 2*Real.pi) ψ σ)).PosDef := toeplitzSection_posDef n _ (by positivity) h
  have hfin := kl_le_of_relative n _ _ (hpd ψ₀ fun x => (hsym₀ x).2.2.2) (hpd ψ₁ fun x => (hsym₁ x).2.2.2) (4*ρ)
    (by linarith) (toeplitz_relative n _ _ _ hrel)
  rw [filter_toeplitzSection ψ₁ σ hst₁.response, filter_toeplitzSection ψ₀ σ hst₀.response] at hfin
  exact hfin.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))

end Records

section Economies

variable {K : ℕ}

/-- Negative-binomial sums with the index shifted by one. -/
theorem shifted_geom (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1) (n N : ℕ) :
    ∑ j ∈ Finset.range N, ((j+1).choose (n+1):ℝ)*R^j ≤ R^n/(1-R)^(n+2) := by
  have h := p1_choose_geom_sum_le R hR0.le hR1 (n+1) (N+1)
  rw [Finset.sum_range_succ', Nat.choose_zero_succ, Nat.cast_zero, zero_mul, add_zero] at h
  have e : ∑ j ∈ Finset.range N, ((j+1).choose (n+1):ℝ)*R^(j+1) =
      R*∑ j ∈ Finset.range N, ((j+1).choose (n+1):ℝ)*R^j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, show R^(n+1)/(1-R)^(n+1+1) = R*(R^n/(1-R)^(n+2)) by ring] at h
  exact le_of_mul_le_mul_left h hR0

/-- `∑ w_i/(1 - r_i)`, the part of the budget that comes from the groups. -/
noncomputable def load (w r : Fin K → ℝ) : ℝ := ∑ i, w i/(1-r i)

theorem kernel_hasSum {w r : Fin K → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    HasSum (kernelTap Finset.univ w r) (load w r) := by
  have h := passive_ar_hasSum Finset.univ w r 0 1 fun i _ => ⟨⟨(hr i).1, (hr i).2.le⟩, (hr i).2⟩
  have e : passiveAR Finset.univ w r 0 1 = kernelTap Finset.univ w r := by
    funext j; unfold passiveAR; simp
  rw [e, zero_add, one_mul] at h; exact h

/-- The constants of the proof. `μ = (1 - r_c)/2` keeps the memory rates below one. -/
noncomputable def lowD (κ W μ : ℝ) : ℝ := min (κ*W/2) ((κ*W)^2/(4*(κ*(W/μ^3))))
noncomputable def gapD (κ W μ : ℝ) (J : ℕ) : ℝ := κ*(2*W*(J+1)/μ^(J+2)+2/μ^(J+1)*(W/μ^2))

/-- The difference of the loads of the two unscaled economies, with its leading term. -/
theorem load_gap {s₁ ω₁ s₂ ω₂ : Fin K → ℝ} (h₁ : UnitRule s₁ ω₁) (h₂ : UnitRule s₂ ω₂) (J : ℕ)
    (hmom : ∀ j < J, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) {W rc Δ μ : ℝ} (hW : 0 < W) (hμ : 0 < μ)
    (hd : 2*μ = 1-rc) (hΔ : 0 < Δ) (hΔμ : Δ ≤ μ) :
    |load (fun i => W*ω₁ i) (fun i => rc+Δ*s₁ i)-load (fun i => W*ω₂ i) (fun i => rc+Δ*s₂ i)-
      W*(∑ i, ω₁ i*s₁ i^J-∑ i, ω₂ i*s₂ i^J)*Δ^J/(2*μ)^(J+1)| ≤ 2*W*Δ^(J+1)/((2*μ)^(J+1)*μ) := by
  have hden {s ω : Fin K → ℝ} (h : UnitRule s ω) (i : Fin K) : μ ≤ 2*μ-Δ*s i := by
    have := (abs_le.mp (h.node i)).2; nlinarith
  have hexp {s ω : Fin K → ℝ} (h : UnitRule s ω) : load (fun i => W*ω i) (fun i => rc+Δ*s i) =
      W*(∑ j ∈ Finset.range (J+1), Δ^j/(2*μ)^(j+1)*∑ i, ω i*s i^j)+
        W*∑ i, ω i*((Δ*s i)^(J+1)/((2*μ)^(J+1)*(2*μ-Δ*s i))) := by
    have e (i : Fin K) : W*ω i/(1-(rc+Δ*s i)) = W*(∑ j ∈ Finset.range (J+1), Δ^j/(2*μ)^(j+1)*(ω i*s i^j))+
        W*(ω i*((Δ*s i)^(J+1)/((2*μ)^(J+1)*(2*μ-Δ*s i)))) := by
      have h2 := p1_inv_sub_expansion (d := 2*μ) (e := Δ*s i) (by positivity) (by linarith [hden h i]) (J+1)
      rw [show 1-(rc+Δ*s i) = 2*μ-Δ*s i by linarith, div_eq_mul_inv, ← one_div, h2, mul_add, Finset.mul_sum,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring
      · ring
    unfold load
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_comm]
    simp only [← Finset.mul_sum]
  have hrem {s ω : Fin K → ℝ} (h : UnitRule s ω) :
      |∑ i, ω i*((Δ*s i)^(J+1)/((2*μ)^(J+1)*(2*μ-Δ*s i)))| ≤ Δ^(J+1)/((2*μ)^(J+1)*μ) := by
    calc _ ≤ ∑ i, |ω i*((Δ*s i)^(J+1)/((2*μ)^(J+1)*(2*μ-Δ*s i)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ω i*(Δ^(J+1)/((2*μ)^(J+1)*μ)) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (h.weight i)]
          refine mul_le_mul_of_nonneg_left ?_ (h.weight i)
          have h3 := hden h i
          rw [abs_div, abs_pow, abs_mul, abs_of_pos hΔ, abs_of_pos (mul_pos (by positivity) (by linarith)
              : 0 < (2*μ)^(J+1)*(2*μ-Δ*s i))]
          have h4 : (Δ*|s i|)^(J+1) ≤ Δ^(J+1) :=
            pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hΔ.le (h.node i)) _
          exact div_le_div₀ (by positivity) h4 (by positivity) (mul_le_mul_of_nonneg_left h3 (by positivity))
      _ = _ := by rw [← Finset.sum_mul, h.mass, one_mul]
  have hlow : ∑ j ∈ Finset.range (J+1), Δ^j/(2*μ)^(j+1)*∑ i, ω₁ i*s₁ i^j-
      ∑ j ∈ Finset.range (J+1), Δ^j/(2*μ)^(j+1)*∑ i, ω₂ i*s₂ i^j =
      Δ^J/(2*μ)^(J+1)*(∑ i, ω₁ i*s₁ i^J-∑ i, ω₂ i*s₂ i^J) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
      rw [hmom j (Finset.mem_range.mp hj), sub_self], zero_add, mul_sub]
  have r1 := abs_le.mp (hrem h₁)
  have r2 := abs_le.mp (hrem h₂)
  rw [hexp h₁, hexp h₂]
  set S₁ := ∑ j ∈ Finset.range (J+1), Δ^j/(2*μ)^(j+1)*∑ i, ω₁ i*s₁ i^j
  set S₂ := ∑ j ∈ Finset.range (J+1), Δ^j/(2*μ)^(j+1)*∑ i, ω₂ i*s₂ i^j
  set T₁ := ∑ i, ω₁ i*((Δ*s₁ i)^(J+1)/((2*μ)^(J+1)*(2*μ-Δ*s₁ i)))
  set T₂ := ∑ i, ω₂ i*((Δ*s₂ i)^(J+1)/((2*μ)^(J+1)*(2*μ-Δ*s₂ i)))
  set B := Δ^(J+1)/((2*μ)^(J+1)*μ)
  have e : W*S₁+W*T₁-(W*S₂+W*T₂)-W*(∑ i, ω₁ i*s₁ i^J-∑ i, ω₂ i*s₂ i^J)*Δ^J/(2*μ)^(J+1) = W*(T₁-T₂) := by
    linear_combination W*hlow
  rw [e, abs_mul, abs_of_pos hW, show 2*W*Δ^(J+1)/((2*μ)^(J+1)*μ) = W*(2*B) by simp only [B]; ring]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [r1.1, r2.2], by linarith [r1.2, r2.1]⟩) hW.le

/-- The weighted gap of the two kernels after the second economy is rescaled. -/
theorem scaled_gap {s₁ ω₁ s₂ ω₂ : Fin K → ℝ} (h₁ : UnitRule s₁ ω₁) (h₂ : UnitRule s₂ ω₂) (J : ℕ)
    (hmom : ∀ j < J, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) {κ W rc Δ μ c : ℝ} (hκ : 0 < κ) (hW : 0 < W) (hμ : 0 < μ)
    (hd : 2*μ = 1-rc) (hΔ : 0 < Δ) (h0 : Δ < rc) (hΔμ : Δ ≤ μ) (hc : |c| ≤ 2/μ^(J+1)*Δ^J) (a : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j+1:ℕ):ℝ)*|passiveAR Finset.univ (fun i => (1+c)*(W*ω₂ i)) (fun i => rc+Δ*s₂ i) a κ j-
      passiveAR Finset.univ (fun i => W*ω₁ i) (fun i => rc+Δ*s₁ i) a κ j| ≤ gapD κ W μ J*Δ^J := by
  set R := rc+Δ with hR
  have hrc : 0 < rc := hΔ.trans h0
  have hR0 : 0 < R := by positivity
  have hR1 : μ ≤ 1-R := by linarith
  have hR1' : R < 1 := by linarith
  set kA : ℕ → ℝ := fun j => ∑ i, W*ω₁ i*(rc+Δ*s₁ i)^j
  set kB : ℕ → ℝ := fun j => ∑ i, W*ω₂ i*(rc+Δ*s₂ i)^j
  have hdiff (j : ℕ) : passiveAR Finset.univ (fun i => (1+c)*(W*ω₂ i)) (fun i => rc+Δ*s₂ i) a κ j-
      passiveAR Finset.univ (fun i => W*ω₁ i) (fun i => rc+Δ*s₁ i) a κ j = κ*((kB j-kA j)+c*kB j) := by
    rw [ar_gap]; unfold kernelTap
    have e : ∑ i, (1+c)*(W*ω₂ i)*(rc+Δ*s₂ i)^j = (1+c)*kB j := by
      simp only [kB, Finset.mul_sum, mul_assoc]
    rw [e]; simp only [kA]; ring
  have hg (j : ℕ) : ((j+1:ℕ):ℝ)*|kB j-kA j| ≤ 2*W*Δ^J*(J+1)/R^J*(((j+1).choose (J+1):ℝ)*R^j) := by
    have h := p1_matched_kernel_gap (fun i => W*ω₁ i) s₁ (fun i => W*ω₂ i) s₂ rc Δ W J hΔ.le
      (fun i => mul_nonneg hW.le (h₁.weight i)) (fun i => mul_nonneg hW.le (h₂.weight i))
      (by rw [← Finset.mul_sum, h₁.mass, mul_one]) (by rw [← Finset.mul_sum, h₂.mass, mul_one]) h₁.node h₂.node
      (fun j hj => by simp only [mul_assoc, ← Finset.mul_sum]; rw [hmom j hj]) j
    rw [abs_of_pos hrc, ← hR, abs_sub_comm] at h
    split_ifs at h with hj
    · obtain ⟨n, rfl⟩ : ∃ n, j = J+n := ⟨j-J, by omega⟩
      rw [Nat.add_sub_cancel_left] at h
      have hch : ((J+n+1:ℕ):ℝ)*((J+n).choose J:ℝ) = ((J+n+1).choose (J+1):ℝ)*(J+1) := by
        have := Nat.add_one_mul_choose_eq (J+n) J
        exact_mod_cast this
      calc ((J+n+1:ℕ):ℝ)*|kB (J+n)-kA (J+n)| ≤ ((J+n+1:ℕ):ℝ)*(2*W*((J+n).choose J:ℝ)*Δ^J*R^n) :=
            mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = (((J+n+1:ℕ):ℝ)*((J+n).choose J:ℝ))*(2*W*Δ^J*R^n) := by ring
        _ = _ := by rw [hch, pow_add]; field_simp
    · rw [abs_nonpos_iff.mp h, abs_zero, mul_zero]; positivity
  have hB (j : ℕ) : 0 ≤ kB j ∧ kB j ≤ W*R^j := by
    have hn (i : Fin K) := window_rate (rc := rc) hΔ h0.le h₂.node i
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg hW.le (h₂.weight i)) (pow_nonneg (hn i).1 _), ?_⟩
    calc kB j ≤ ∑ i, W*ω₂ i*R^j := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn i).1 (hn i).2 _) (mul_nonneg hW.le (h₂.weight i))
      _ = W*R^j := by rw [← Finset.sum_mul, ← Finset.mul_sum, h₂.mass, mul_one]
  have hs1 := shifted_geom R hR0 hR1' J N
  have hs2 := shifted_geom R hR0 hR1' 0 N
  simp only [zero_add, Nat.choose_one_right, pow_zero] at hs2
  have hinv (n : ℕ) : 1/(1-R)^n ≤ 1/μ^n := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hμ.le hR1 _)
  calc _ ≤ ∑ j ∈ Finset.range N, κ*(2*W*Δ^J*(J+1)/R^J*(((j+1).choose (J+1):ℝ)*R^j)+|c| * W*(((j+1:ℕ):ℝ)*R^j)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hdiff, abs_mul, abs_of_pos hκ, ← mul_assoc, mul_comm _ κ, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hκ.le
        calc ((j+1:ℕ):ℝ)*|kB j-kA j+c*kB j| ≤ ((j+1:ℕ):ℝ)*(|kB j-kA j|+|c| * (W*R^j)) := by
              refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (Nat.cast_nonneg _)
              rw [abs_mul, abs_of_nonneg (hB j).1]
              exact mul_le_mul_of_nonneg_left (hB j).2 (abs_nonneg _)
          _ = ((j+1:ℕ):ℝ)*|kB j-kA j|+|c| * W*(((j+1:ℕ):ℝ)*R^j) := by ring
          _ ≤ _ := add_le_add (hg j) le_rfl
    _ = κ*(2*W*Δ^J*(J+1)/R^J*(∑ j ∈ Finset.range N, ((j+1).choose (J+1):ℝ)*R^j)+
          |c| * W*∑ j ∈ Finset.range N, ((j+1:ℕ):ℝ)*R^j) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ κ*(2*W*Δ^J*(J+1)/R^J*(R^J*(1/μ^(J+2)))+(2/μ^(J+1)*Δ^J)*W*(1/μ^2)) := by
        have h1 : ∑ j ∈ Finset.range N, ((j+1).choose (J+1):ℝ)*R^j ≤ R^J*(1/μ^(J+2)) :=
          hs1.trans (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (hinv _) (by positivity))
        have h2 : ∑ j ∈ Finset.range N, ((j+1:ℕ):ℝ)*R^j ≤ 1/μ^2 := by
          refine le_trans (le_of_eq ?_) (hs2.trans (hinv 2))
          exact Finset.sum_congr rfl fun j _ => by push_cast; ring
        have h3 : 0 ≤ ∑ j ∈ Finset.range N, ((j+1:ℕ):ℝ)*R^j := Finset.sum_nonneg fun j _ => by positivity
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_) hκ.le
        exact mul_le_mul (mul_le_mul_of_nonneg_right hc hW.le) h2 h3 (by positivity)
    _ = _ := by unfold gapD; field_simp

set_option maxHeartbeats 1600000 in
/-- **Supplement Proposition S4.5 and Appendix Proposition T1.7.** `A` is the Gauss economy and `B` the Gauss-Radau
economy with its weights multiplied by `1 + c = load A/load B`, so that both have the same feedback budget at every
common persistence. There are constants `C₃, c₁, C₁, δ > 0`, free of the margin `ε` and of `Δ`, such that for `Δ ≤ δ`:
`c₁ Δ^{2K-1} ≤ c ≤ C₁ Δ^{2K-1}`; the largest weights still differ by at least `W (max ω^R - max ω^G)`; and for every
margin `ε > 0` with `a(ε) = 1 - ε - κ ∑ w_i/(1 - r_i) ≥ 0`, the divergence rate of the stationary price processes is at
most `16 C₃² Δ^{4K-2}`, the divergence of `n` consecutive observations at most `16 n C₃² Δ^{4K-2}`, and `C₃ Δ^{2K-1} ≤
1/8`. The range `0 < ε ≤ ε₀` of the statement is the one on which `a(ε) > 0`. -/
theorem supp_S4_5 (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR) (κ W rc : ℝ)
    (hκ : 0 < κ) (hW : 0 < W) (hrc0 : 0 < rc) (hrc1 : rc < 1) :
    ∃ C₃ > 0, ∃ c₁ > 0, ∃ C₁ > 0, ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ δ →
      let wA := fun i => W*ωG i
      let rA := fun i => rc+Δ*sG i
      let rB := fun i => rc+Δ*sR i
      let c := load wA rA/load (fun i => W*ωR i) rB-1
      let wB := fun i => (1+c)*(W*ωR i)
      (∀ i, rA i ∈ Ioo 0 1) ∧ (∀ i, rB i ∈ Ioo 0 1) ∧ (∀ i, 0 < wA i) ∧ (∀ i, 0 < wB i) ∧ load wB rB = load wA rA ∧
      c₁*Δ^(2*K-1) ≤ c ∧ c ≤ C₁*Δ^(2*K-1) ∧ 0 < weightGap hK ωG ωR ∧
      W*weightGap hK ωG ωR ≤ largest hK wB-largest hK wA ∧ C₃*Δ^(2*K-1) ≤ 1/8 ∧
      ∀ ε : ℝ, 0 < ε → 0 ≤ 1-ε-κ*load wA rA → ∀ (σ : ℝ≥0), 0 < σ → ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω]
        [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
        (x : ℤ → Ω → ℝ) (x' : ℤ → Ω' → ℝ) (o o' : ℤ),
        PassiveEconomy P Finset.univ wB rB (1-ε-κ*load wA rA) κ σ x →
        PassiveEconomy P' Finset.univ wA rA (1-ε-κ*load wA rA) κ σ x' →
        (∃ I, Tendsto (fun n : ℕ => (klDiv (P.map (errorRecord x n o)) (P'.map (errorRecord x' n o'))).toReal/(n:ℝ))
          atTop (𝓝 I) ∧ I ≤ 16*C₃^2*Δ^(4*K-2)) ∧
        ∀ n : ℕ, klDiv (P.map (errorRecord x n o)) (P'.map (errorRecord x' n o')) ≤
          ENNReal.ofReal (16*n*C₃^2*Δ^(4*K-2)) := by
  have hK1 : 1 ≤ K := by omega
  have hg := momentGap_pos hK1
  have hmom := rules_match hK1 hG hR
  have hgap := (appendix_T2_1_gap hK1 hG hR).2
  have uG := hG.unit hK
  have uR := hR.unit hK
  have gp := (hG.facts hK).2.2.1
  have rp := (hR.facts hK).2.2.2.1
  set J := 2*K-1 with hJ
  have hJ1 : 1 ≤ J := by omega
  have h2J : 2*J = 4*K-2 := by omega
  set μ := (1-rc)/2 with hμd
  have hμ : 0 < μ := by rw [hμd]; linarith
  have hμ1 : μ < 1 := by rw [hμd]; linarith
  have hd : 2*μ = 1-rc := by rw [hμd]; ring
  have hκW : 0 < κ*W := mul_pos hκ hW
  have hlowD : 0 < lowD κ W μ := by unfold lowD; positivity
  have hgapD : 0 < gapD κ W μ J := by unfold gapD; positivity
  set g := momentGap K with hgd
  refine ⟨gapD κ W μ J/lowD κ W μ, by positivity, g*μ/(2*(2*μ)^(J+1)), by positivity, 2/μ^(J+1), by positivity,
    min (min μ (rc/2)) (min (g*μ/4) (lowD κ W μ/(8*gapD κ W μ J))), by positivity, fun Δ hΔ hΔδ => ?_⟩
  obtain ⟨hδ1, hδ2⟩ := le_min_iff.mp hΔδ
  obtain ⟨hΔμ, hΔrc⟩ := le_min_iff.mp hδ1
  obtain ⟨hΔg, hΔρ⟩ := le_min_iff.mp hδ2
  intro wA rA rB c wB
  have h0 : Δ < rc := by linarith
  have h1 : rc+Δ < 1 := by linarith
  have hΔ1 : Δ ≤ 1 := by linarith
  have hDJ : 0 < Δ^J := pow_pos hΔ _
  have hΔJ : Δ^J ≤ Δ := pow_le_of_le_one hΔ.le hΔ1 (by omega)
  have hrA (i : Fin K) : rA i ∈ Ioo 0 1 := by
    have := abs_le.mp (uG.node i); constructor <;> simp only [rA] <;> nlinarith
  have hrB (i : Fin K) : rB i ∈ Ioo 0 1 := by
    have := abs_le.mp (uR.node i); constructor <;> simp only [rB] <;> nlinarith
  have hwA (i : Fin K) : 0 < wA i := mul_pos hW (gp i)
  have hrBΔ (i : Fin K) : μ ≤ 1-rB i := by have := (window_rate hΔ h0.le uR.node i).2; simp only [rB]; linarith
  set QA := load wA rA with hQA
  set QB := load (fun i => W*ωR i) rB with hQB
  have hQBl : W ≤ QB := by
    calc W = ∑ i, W*ωR i := by rw [← Finset.mul_sum, uR.mass, mul_one]
      _ ≤ QB := Finset.sum_le_sum fun i _ => by
          rw [le_div_iff₀ (by linarith [(hrB i).2])]
          nlinarith [mul_pos hW (rp i), (hrB i).1]
  have hQBu : QB ≤ W/μ := by
    calc QB ≤ ∑ i, W*ωR i/μ := Finset.sum_le_sum fun i _ =>
          div_le_div_of_nonneg_left (mul_pos hW (rp i)).le hμ (hrBΔ i)
      _ = W/μ := by rw [← Finset.sum_div, ← Finset.mul_sum, uR.mass, mul_one]
  have hQB0 : 0 < QB := hW.trans_le hQBl
  have hload := load_gap uG uR J hmom hW hμ hd hΔ hΔμ
  rw [hgap] at hload
  change |QA-QB-W*g*Δ^J/(2*μ)^(J+1)| ≤ _ at hload
  obtain ⟨hl1, hl2⟩ := abs_le.mp hload
  have hrem : 2*W*Δ^(J+1)/((2*μ)^(J+1)*μ) ≤ W*g*Δ^J/(2*μ)^(J+1)/2 := by
    rw [pow_succ, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ W*Δ^J*(2*μ)^(J+1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hΔg this]
  have hcl : g*μ/(2*(2*μ)^(J+1))*Δ^J ≤ c := by
    simp only [c]
    rw [le_sub_iff_add_le, le_div_iff₀ hQB0]
    have h3 : g*μ/(2*(2*μ)^(J+1))*Δ^J*QB ≤ W*g*Δ^J/(2*μ)^(J+1)/2 := by
      calc _ ≤ g*μ/(2*(2*μ)^(J+1))*Δ^J*(W/μ) := mul_le_mul_of_nonneg_left hQBu (by positivity)
        _ = _ := by field_simp
    linarith
  have hc0 : 0 ≤ c := le_trans (by positivity) hcl
  have hcu : c ≤ 2/μ^(J+1)*Δ^J := by
    simp only [c]
    rw [sub_le_iff_le_add, div_le_iff₀ hQB0]
    have hdiffL : QA-QB ≤ 2*W*Δ^J*(1/(1-(rc+Δ))^(J+1)) := by
      have s1 := kernel_hasSum (w := wA) (r := rA) fun i => ⟨(hrA i).1.le, (hrA i).2⟩
      have s2 := kernel_hasSum (w := fun i => W*ωR i) (r := rB) fun i => ⟨(hrB i).1.le, (hrB i).2⟩
      refine le_of_tendsto (s1.sub s2).tendsto_sum_nat (Eventually.of_forall fun N => ?_)
      exact (Finset.sum_le_sum fun j _ => le_abs_self _).trans (window_gap hW hΔ h0.le h1 uG uR J hmom N)
    have h4 : 1/(1-(rc+Δ))^(J+1) ≤ 1/μ^(J+1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hμ.le (by linarith) _)
    have h5 : 2*W*Δ^J*(1/(1-(rc+Δ))^(J+1)) ≤ 2/μ^(J+1)*Δ^J*W := by
      calc _ ≤ 2*W*Δ^J*(1/μ^(J+1)) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    have h6 : 2/μ^(J+1)*Δ^J*W ≤ 2/μ^(J+1)*Δ^J*QB := mul_le_mul_of_nonneg_left hQBl (by positivity)
    linarith
  have hwB (i : Fin K) : 0 < wB i := mul_pos (by linarith) (mul_pos hW (rp i))
  have hloadB : load wB rB = QA := by
    have e : load wB rB = (1+c)*QB := by
      simp only [load, wB, hQB, Finset.mul_sum, mul_div_assoc]
    have e2 : 1+c = QA/QB := by simp only [c]; ring
    rw [e, e2, div_mul_cancel₀ _ hQB0.ne']
  have hρ : gapD κ W μ J/lowD κ W μ*Δ^J ≤ 1/8 := by
    rw [le_div_iff₀ (by positivity)] at hΔρ
    rw [div_mul_eq_mul_div, div_le_iff₀ hlowD]
    linarith [mul_le_mul_of_nonneg_left hΔJ hgapD.le]
  have hwg : 0 < weightGap hK ωG ωR := sub_pos.mpr (appendix_T2_2 hK hG hR)
  refine ⟨hrA, hrB, hwA, hwB, hloadB, hcl, hcu, hwg, ?_, hρ, ?_⟩
  · have e1 : largest hK wB = (1+c)*(W*largest hK ωR) := by
      simp only [wB]; rw [largest_smul hK (fun i => W*ωR i) (by linarith), largest_smul hK ωR hW.le]
    have e2 : largest hK wA = W*largest hK ωG := largest_smul hK ωG hW.le
    rw [e1, e2]; unfold weightGap
    obtain ⟨i, hi⟩ := largest_mem hK ωR
    have : 0 ≤ c*(W*largest hK ωR) := mul_nonneg hc0 (mul_nonneg hW.le (by rw [hi]; exact (rp i).le))
    linarith
  intro ε hε ha σ hσ Ω Ω' _ _ P P' _ _ x x' o o' hx hx'
  set a := 1-ε-κ*QA with had
  have hσ' : (0:ℝ) < σ := by exact_mod_cast hσ
  have hcA : InClass Finset.univ wA rA a κ (rc+Δ) ε :=
    ⟨fun i _ => (hwA i).le, fun i _ => window_rate hΔ h0.le uG.node i, by change a+κ*QA ≤ _; linarith⟩
  have hcB : InClass Finset.univ wB rB a κ (rc+Δ) ε :=
    ⟨fun i _ => (hwB i).le, fun i _ => window_rate hΔ h0.le uR.node i, by
      change a+κ*load wB rB ≤ _; rw [hloadB]; linarith⟩
  have stA := class_stable ha hκ.le hε h1 hcA
  have stB := class_stable ha hκ.le hε h1 hcB
  have nnA := passive_ar_nonneg Finset.univ wA rA a κ ha hκ.le hcA.1 fun i hi => (hcA.2.1 i hi).1
  have sumA : HasSum (passiveAR Finset.univ wA rA a κ) (1-ε) := by
    have := passive_ar_hasSum Finset.univ wA rA a κ fun i _ => ⟨⟨(hrA i).1.le, (hrA i).2.le⟩, (hrA i).2⟩
    convert this using 1; change 1-ε = a+κ*QA; rw [had]; ring
  have sumB : HasSum (passiveAR Finset.univ wB rB a κ) (1-ε) := by
    have := passive_ar_hasSum Finset.univ wB rB a κ fun i _ => ⟨⟨(hrB i).1.le, (hrB i).2.le⟩, (hrB i).2⟩
    convert this using 1; change 1-ε = a+κ*load wB rB; rw [hloadB, had]; ring
  have hφ0 : κ*W ≤ passiveAR Finset.univ wA rA a κ 0 := by
    have : kernelTap Finset.univ wA rA 0 = W := by
      simp only [kernelTap, wA, pow_zero, mul_one, ← Finset.mul_sum, uG.mass]
    unfold passiveAR; rw [this, ite_eq_left rfl]; linarith
  have hmomb : ∀ N, ∑ j ∈ Finset.range N, ((j+1).choose 2:ℝ)*passiveAR Finset.univ wA rA a κ j ≤ κ*(W/μ^3) := by
    intro N
    have hR0 : 0 < rc+Δ := by linarith
    have h3 := shifted_geom (rc+Δ) hR0 h1 1 N
    have hterm (j : ℕ) : ((j+1).choose 2:ℝ)*passiveAR Finset.univ wA rA a κ j ≤
        κ*W*(((j+1).choose (1+1):ℝ)*(rc+Δ)^j) := by
      have hk : kernelTap Finset.univ wA rA j ≤ W*(rc+Δ)^j := by
        calc _ ≤ ∑ i, wA i*(rc+Δ)^j := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hrA i).1.le (window_rate hΔ h0.le uG.node i).2 _) (hwA i).le
          _ = _ := by rw [← Finset.sum_mul]; simp only [wA]; rw [← Finset.mul_sum, uG.mass, mul_one]
      rcases j with _ | j
      · simp
      · unfold passiveAR; rw [ite_eq_right (by omega), zero_add]
        calc _ ≤ ((j+1+1).choose 2:ℝ)*(κ*(W*(rc+Δ)^(j+1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hκ.le) (Nat.cast_nonneg _)
          _ = _ := by ring
    calc _ ≤ ∑ j ∈ Finset.range N, κ*W*(((j+1).choose (1+1):ℝ)*(rc+Δ)^j) := Finset.sum_le_sum fun j _ => hterm j
      _ = κ*W*∑ j ∈ Finset.range N, ((j+1).choose (1+1):ℝ)*(rc+Δ)^j := by rw [Finset.mul_sum]
      _ ≤ κ*W*(1/μ^3) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) hκW.le
          exact div_le_div₀ zero_le_one (by rw [pow_one]; linarith) (by positivity)
            (pow_le_pow_left₀ hμ.le (by linarith) _)
      _ = _ := by ring
  have hmoms : Summable fun j => ((j+1).choose 2:ℝ)*passiveAR Finset.univ wA rA a κ j :=
    summable_of_sum_range_le (fun j => mul_nonneg (Nat.cast_nonneg _) (nnA j)) hmomb
  have hG' := scaled_gap uG uR J hmom hκ hW hμ hd hΔ h0 hΔμ (by rw [abs_of_nonneg hc0]; exact hcu) a
  have hfin (n : ℕ) : klDiv (P.map (errorRecord x n o)) (P'.map (errorRecord x' n o')) ≤
      ENNReal.ofReal (16*n*(gapD κ W μ J/lowD κ W μ)^2*Δ^(4*K-2)) := by
    rw [economy_law hx hσ ha hκ.le hε h1 hcB n o, economy_law hx' hσ ha hκ.le hε h1 hcA n o']
    have e : gapD κ W μ J*Δ^J/lowD κ W μ = gapD κ W μ J/lowD κ W μ*Δ^J := by ring
    have h := budget_matched_kl _ _ _ _ nnA ε (κ*W) (κ*(W/μ^3)) (gapD κ W μ J*Δ^J) hε hκW (by positivity) hφ0 sumA sumB
      hmoms (Real.tsum_le_of_sum_range_le (fun j => mul_nonneg (Nat.cast_nonneg _) (nnA j)) hmomb) hG' stA stB σ hσ'
      (by change gapD κ W μ J*Δ^J/lowD κ W μ ≤ _; rw [e]; exact hρ) n
    change _ ≤ ENNReal.ofReal (16*n*(gapD κ W μ J*Δ^J/lowD κ W μ)^2) at h
    refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [e, mul_pow, ← pow_mul, mul_comm J 2, h2J]; ring
  refine ⟨?_, hfin⟩
  obtain ⟨L, hL⟩ : ∃ L, ∀ N, ∑ j ∈ Finset.range N, |kernelTap Finset.univ wB rB j-kernelTap Finset.univ wA rA j| ≤ L :=
      by
    have s1 := (kernel_hasSum (w := wB) (r := rB) fun i => ⟨(hrB i).1.le, (hrB i).2⟩).summable
    have s2 := (kernel_hasSum (w := wA) (r := rA) fun i => ⟨(hrA i).1.le, (hrA i).2⟩).summable
    exact ⟨_, fun N => (s1.sub s2).abs.sum_le_tsum _ fun _ _ => abs_nonneg _⟩
  have hrate := (pair_rate ha hκ hε h1 h1 hcB hcA hσ' 0 (by simp) L hL).1
  simp_rw [← fun n => economy_law hx hσ ha hκ.le hε h1 hcB n o, ← fun n => economy_law hx' hσ ha hκ.le hε h1 hcA n o']
    at hrate
  refine ⟨_, hrate, le_of_tendsto hrate ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (hfin n)).trans (le_of_eq ?_)
  ring


/-- **Appendix Proposition T1.7**: the last clause of `supp_S4_5`, in the notation of the proposition. `A` is the Gauss
economy, `B` the rescaled Gauss-Radau economy, `a(ε) = 1 - ε - κ ∑ w_i/(1 - r_i)`. -/
theorem appendix_T1_7 (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (κ W rc : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hrc0 : 0 < rc) (hrc1 : rc < 1) :
    ∃ C₃ > 0, ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ δ →
      let wA := fun i => W*ωG i
      let rA := fun i => rc+Δ*sG i
      let rB := fun i => rc+Δ*sR i
      let wB := fun i => (1+(load wA rA/load (fun i => W*ωR i) rB-1))*(W*ωR i)
      C₃*Δ^(2*K-1) ≤ 1/8 ∧ ∀ ε : ℝ, 0 < ε → 0 ≤ 1-ε-κ*load wA rA → ∀ (σ : ℝ≥0), 0 < σ →
        ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
          [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (x : ℤ → Ω → ℝ) (x' : ℤ → Ω' → ℝ) (o o' : ℤ),
        PassiveEconomy P Finset.univ wB rB (1-ε-κ*load wA rA) κ σ x →
        PassiveEconomy P' Finset.univ wA rA (1-ε-κ*load wA rA) κ σ x' →
        ∀ n : ℕ, klDiv (P.map (errorRecord x n o)) (P'.map (errorRecord x' n o')) ≤
          ENNReal.ofReal (16*n*C₃^2*Δ^(4*K-2)) := by
  obtain ⟨C₃, hC₃, _, _, _, _, δ, hδ, h⟩ := supp_S4_5.{u, v} hK hG hR κ W rc hκ hW hrc0 hrc1
  refine ⟨C₃, hC₃, δ, hδ, fun Δ hΔ hΔδ => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, h1, h2⟩ := h Δ hΔ hΔδ
  exact ⟨h1, fun ε hε ha σ hσ _ _ _ _ P P' _ _ x x' o o' hx hx' => (h2 ε hε ha σ hσ P P' x x' o o' hx hx').2⟩

end Economies

end Paper1Revision95A
