import PublicationRevision39
import PublicationRevision33

/-!
# Revision 39b: the stationary finite-record KL bound

For two stable causal autoregressions `x_t = ∑_j φ_j x_{t-j-1} + ξ_t` with
i.i.d. `N(0, σ)` news, tap budget `∑ |φ_j| ≤ 1 - m`, and the causal
stationary solutions `ψ` (`ψ₀ = 1`, `ψ_{n+1} = ∑_{j ≤ n} φ_j ψ_{n-j}`), the
exact Gaussian laws of the stationary records `(x₁, …, x_n)` satisfy

  `KL(P₊⁽ⁿ⁾ ‖ P₋⁽ⁿ⁾) ≤ (512 / m¹⁰) · n · ‖φ₊ - φ₋‖₂²`.

The general matrix step is `KL ≤ M/(2 m³) · ‖Σ₊ - Σ₋‖_F²` for covariances
with quadratic bands `[m, M]`; the symbol of each record lies in
`[σ/4, σ/m²]`. Adding an independent common component (for example the
fundamental random walk, so that prices are `p = F + x`) cannot increase
the divergence.
-/

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped BigOperators Topology Matrix ComplexConjugate NNReal ENNReal

namespace Paper1Revision39

open Paper1Revision27 Paper1Revision29 Paper1Revision30 Paper1Revision31

section FrobeniusKL

open scoped Matrix.Norms.L2Operator

private def frobSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j)^2

private theorem frobSq_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobSq Aᵀ = frobSq A := by
  simp only [frobSq, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem frobSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ frobSq A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frobSq_left_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (A*B) ≤ ‖A‖^2*frobSq B := by
  have hc (j : Fin n) : ∑ i, ((A*B) i j)^2 ≤ ‖A‖^2 * ∑ i, (B i j)^2 := by
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => B i j)
    have h := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h
    simpa only [x, EuclideanSpace.equiv, PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp,
      Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  unfold frobSq
  rw [Finset.sum_comm (f := fun i j => ((A*B) i j)^2),
    Finset.sum_comm (f := fun i j => (B i j)^2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hc j

private theorem frobSq_right_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (A*B) ≤ ‖B‖^2*frobSq A := by
  have h := frobSq_left_mul Bᵀ Aᵀ
  rw [← Matrix.transpose_mul, frobSq_transpose, frobSq_transpose] at h
  have he : Bᵀ = Bᴴ := by ext i j; simp
  simpa only [he, Matrix.l2_opNorm_conjTranspose] using h

private theorem quadratic_sandwich {n : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ ((A*S*star A)*ᵥx) = (star A *ᵥ x) ⬝ᵥ (S*ᵥ (star A*ᵥx)) := by
  have hA : star A = Aᵀ := by ext i j; simp
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hAx : x ᵥ* A = star A *ᵥ x := by
    rw [hA, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  rw [Matrix.dotProduct_mulVec, hAx]

/-- **Finite Gaussian KL from a Frobenius gap.** If both covariances have
quadratic forms in `[m, M]` (the reference from both sides, the alternative
from below), then `KL ≤ M/(2 m³) · ∑ᵢⱼ (T - S)ᵢⱼ²`. -/
theorem gaussian_kl_le_frobenius (n : ℕ) (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) (m M : ℝ) (hm : 0 < m) (hM : 0 < M)
    (hSl : ∀ x : Fin n → ℝ, m*(∑ i, (x i)^2) ≤ x ⬝ᵥ (S*ᵥx))
    (hSu : ∀ x : Fin n → ℝ, x ⬝ᵥ (S*ᵥx) ≤ M*(∑ i, (x i)^2))
    (hTl : ∀ x : Fin n → ℝ, m*(∑ i, (x i)^2) ≤ x ⬝ᵥ (T*ᵥx)) :
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T)
      (multivariateGaussian 0 S) ≤
        ENNReal.ofReal (M / (2 * m^3) * ∑ i, ∑ j, (T i j - S i j)^2) := by
  obtain ⟨v, _, ⟨A, _, hI, hD⟩, hKL⟩ :=
    Paper1Revision25.positive_definite_gaussian_record_kl n S T hS hT
  have hlo (i : Fin n) : m / M ≤ (v i : ℝ) := by
    let x : Fin n → ℝ := Pi.single i 1
    have hLo := hTl (star A*ᵥx)
    have hHi := hSu (star A*ᵥx)
    rw [← quadratic_sandwich, hD] at hLo
    rw [← quadratic_sandwich, hI] at hHi
    have h₁ : m*(∑ j, (star A*ᵥx) j^2) ≤ (v i : ℝ) := by
      simpa [x, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, ite_mul] using hLo
    have h₂ : 1 ≤ M*(∑ j, (star A*ᵥx) j^2) := by
      simpa [x, dotProduct, Pi.single_apply, mul_ite, ite_mul, Matrix.one_mulVec] using hHi
    apply (div_le_iff₀ hM).2
    have hlow := mul_le_mul_of_nonneg_left h₂ hm.le
    have hhigh := mul_le_mul_of_nonneg_right h₁ hM.le
    nlinarith only [hlow, hhigh]
  have hsum : (∑ i, ((v i : ℝ)-1)^2) ≤ m⁻¹ * (m⁻¹ * frobSq (T - S)) := by
    have hA := Paper1Revision32.whitening_operator_bound A S m hm hSl hI
    have hA2 : ‖A‖^2 ≤ m⁻¹ := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hA 2
      simpa [inv_pow, Real.sq_sqrt hm.le] using h
    have hid : A*(T-S)*star A = Matrix.diagonal (fun i => (v i : ℝ)-1) := by
      rw [mul_sub, sub_mul, hD, hI, ← Matrix.diagonal_one, ← Matrix.diagonal_sub]
    have hf : frobSq (Matrix.diagonal (fun i => (v i : ℝ)-1)) = ∑ i, ((v i : ℝ)-1)^2 := by
      unfold frobSq
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h
        simp [Matrix.diagonal_apply_ne _ (Ne.symm h)]
      · simp
    rw [← hf, ← hid]
    calc
      _ ≤ ‖star A‖^2*frobSq (A*(T-S)) := frobSq_right_mul _ _
      _ ≤ ‖A‖^2*(‖A‖^2*frobSq (T-S)) := by
        rw [norm_star]
        exact mul_le_mul_of_nonneg_left (frobSq_left_mul A _) (sq_nonneg _)
      _ ≤ m⁻¹*(m⁻¹*frobSq (T-S)) :=
        mul_le_mul hA2 (mul_le_mul_of_nonneg_right hA2 (frobSq_nonneg _))
          (mul_nonneg (sq_nonneg _) (frobSq_nonneg _)) (by positivity)
  have hmM : 0 < m / M := div_pos hm hM
  rw [hKL]
  calc
    _ ≤ ∑ i, ENNReal.ofReal (((v i : ℝ)-1)^2 * (M / (2 * m))) := by
      apply Finset.sum_le_sum
      intro i _
      apply ENNReal.ofReal_le_ofReal
      have h := gaussian_log_contrast_quadratic (v i) (m / M) hmM (hlo i)
      have e : ((v i : ℝ)-1)^2 / (m / M) / 2 = ((v i : ℝ)-1)^2 * (M / (2 * m)) := by
        field_simp
      linarith only [h, e]
    _ = ENNReal.ofReal ((∑ i, ((v i : ℝ)-1)^2) * (M / (2 * m))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), Finset.sum_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hF : frobSq (T - S) = ∑ i, ∑ j, (T i j - S i j)^2 := rfl
      calc
        _ ≤ (m⁻¹ * (m⁻¹ * frobSq (T - S))) * (M / (2 * m)) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
        _ = _ := by rw [hF]; field_simp

end FrobeniusKL

section ARRecord

theorem fourier_nat_pow {T : ℝ} (k : ℕ) (x : AddCircle T) :
    fourier (k : ℤ) x = (fourier 1 x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, fourier_add, ih, pow_succ]

/-- Lag sequence of the AR-polynomial difference: coefficient `d_{k-1}` at
positive lag `k`, zero otherwise. -/
def shiftedLag (d : ℕ → ℝ) (k : ℤ) : ℝ := if 0 < k then d (k - 1).toNat else 0

theorem shiftedLag_comp (d : ℕ → ℝ) (j : ℕ) : shiftedLag d ((j : ℤ) + 1) = d j := by
  simp only [shiftedLag, show (0 : ℤ) < (j : ℤ) + 1 by omega, ite_true]
  congr 1
  omega

theorem shiftedLag_support (d : ℕ → ℝ) :
    Function.support (shiftedLag d) ⊆ Set.range (fun j : ℕ => (j : ℤ) + 1) := by
  intro k hk
  by_cases h : 0 < k
  · exact ⟨(k - 1).toNat, by simp; omega⟩
  · exact absurd (by simp [shiftedLag, h]) hk

theorem shiftedLag_inj : Function.Injective (fun j : ℕ => (j : ℤ) + 1) := by
  intro a b h
  simp only [add_left_inj, Nat.cast_inj] at h
  exact h

theorem shiftedLag_summable (d : ℕ → ℝ) (hd : Summable (fun j => ‖d j‖)) :
    Summable (fun k => ‖shiftedLag d k‖) := by
  have hsupp : Function.support (fun k => ‖shiftedLag d k‖) ⊆
      Set.range (fun j : ℕ => (j : ℤ) + 1) := by
    intro k hk
    apply shiftedLag_support d
    intro h0
    exact hk (by simp [h0])
  rw [← shiftedLag_inj.summable_iff (fun k hk => by
    by_contra h
    exact hk (hsupp h))]
  simpa [Function.comp_def, shiftedLag_comp] using hd

theorem shiftedLag_sq_tsum (d : ℕ → ℝ) :
    (∑' k : ℤ, (shiftedLag d k)^2) = ∑' j : ℕ, (d j)^2 := by
  rw [← shiftedLag_inj.tsum_eq (fun k hk => shiftedLag_support d (by
    intro h0
    exact hk (by simp [h0])))]
  simp [shiftedLag_comp]

theorem shiftedLag_fourier {T : ℝ} [Fact (0 < T)] (d : ℕ → ℝ)
    (hd : Summable (fun j => ‖d j‖)) (x : AddCircle T) :
    covarianceFourier T (shiftedLag d) x =
      ∑' j : ℕ, (d j : ℂ) * (fourier 1 x) ^ (j + 1) := by
  have hs : Summable (fun k : ℤ =>
      (shiftedLag d k : ℂ) • (fourier k : C(AddCircle T, ℂ))) :=
    .of_norm (by simpa [norm_smul, fourier_norm] using shiftedLag_summable d hd)
  change ContinuousMap.evalCLM ℂ x
    (∑' k : ℤ, (shiftedLag d k : ℂ) • (fourier k : C(AddCircle T, ℂ))) = _
  rw [← (hs.hasSum.mapL (ContinuousMap.evalCLM ℂ x)).tsum_eq]
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [← shiftedLag_inj.tsum_eq (fun k hk => shiftedLag_support d (by
    intro h0
    exact hk (by simp [h0])))]
  apply tsum_congr
  intro j
  simp only [shiftedLag_comp]
  rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring, fourier_nat_pow]

/-- The AR symbol `Φ(w) = ∑ φ_j w^{j+1}` on the circle. -/
noncomputable def arSymbol (φ : ℕ → ℝ) {T : ℝ} (x : AddCircle T) : ℂ :=
  ∑' j : ℕ, (φ j : ℂ) * (fourier 1 x) ^ (j + 1)

/-- The stationary record symbol is `σ/|1 - Φ|²` and lies in `[σ/4, σ/m²]`. -/
theorem ar_record_symbol {T : ℝ} [Fact (0 < T)] (φ ψ : ℕ → ℝ) (m σ : ℝ)
    (hm : 0 < m) (hσ : 0 < σ)
    (hφ : Summable fun j => ‖φ j‖) (hψ : Summable fun j => ‖ψ j‖)
    (hbudget : (∑' j, ‖φ j‖) ≤ 1 - m) (hψ0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k+1) = ∑ j ∈ Finset.range (k+1), φ j * ψ (k-j)) (x : AddCircle T) :
    ‖arSymbol φ x‖ ≤ 1 - m ∧
      covarianceFourier T (innovationCovariance ψ σ) x =
        ((σ / ‖1 - arSymbol φ x‖^2 : ℝ) : ℂ) ∧
      filterSymbol ψ σ x = σ / ‖1 - arSymbol φ x‖^2 ∧
      filterSymbol ψ σ x ∈ Icc (σ / 4) (σ / m^2) := by
  have hw : ‖fourier 1 x‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  obtain ⟨hid, hnorm⟩ := Paper1Revision33.causal_transfer_identity φ ψ (fourier 1 x) hw hφ hψ hψ0 hrec
  have hΦ : ‖arSymbol φ x‖ ≤ 1 - m := hnorm.trans hbudget
  have htr : transfer ψ x = ∑' j : ℕ, (ψ j : ℂ) * (fourier 1 x) ^ j := by
    simp only [transfer, fourier_nat_pow]
  have hlo : m ≤ ‖1 - arSymbol φ x‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (arSymbol φ x)
    rw [norm_one] at h
    linarith
  have hhi : ‖1 - arSymbol φ x‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) (arSymbol φ x)
    rw [norm_one] at h
    linarith [norm_nonneg (arSymbol φ x)]
  have hpos : 0 < ‖1 - arSymbol φ x‖ := hm.trans_le hlo
  have hG : ‖transfer ψ x‖ = ‖1 - arSymbol φ x‖⁻¹ := by
    have h := congrArg norm hid
    rw [norm_mul, norm_one, ← htr] at h
    change ‖1 - arSymbol φ x‖ * ‖transfer ψ x‖ = 1 at h
    field_simp
    linarith
  obtain ⟨hc, hv⟩ := filterSymbol_complex ψ σ hψ x
  have hval : filterSymbol ψ σ x = σ / ‖1 - arSymbol φ x‖^2 := by
    rw [hv, hG, inv_pow, div_eq_mul_inv]
  refine ⟨hΦ, by rw [hc, hval], hval, ?_⟩
  rw [hval]
  constructor
  · apply div_le_div_of_nonneg_left hσ.le (by positivity)
    nlinarith
  · apply div_le_div_of_nonneg_left hσ.le (by positivity)
    nlinarith

/-- **Stationary finite-record KL bound.** For two stable causal AR records with
common news variance `σ` and tap budget `∑|φ_j| ≤ 1 - m`, the exact stationary
Gaussian laws of `(x₁, …, x_n)` satisfy
`KL(P₊⁽ⁿ⁾ ‖ P₋⁽ⁿ⁾) ≤ (512/m¹⁰) · n · ∑_j (φ₊_j - φ₋_j)²`. The constant
depends only on the stability margin, through the spectral band `[σ/4, σ/m²]`. -/
theorem stationary_ar_record_kl_le (φp ψp φm ψm : ℕ → ℝ) (m σ : ℝ)
    (hm : 0 < m) (hσ : 0 < σ)
    (hφp : Summable fun j => ‖φp j‖) (hψp : Summable fun j => ‖ψp j‖)
    (hφm : Summable fun j => ‖φm j‖) (hψm : Summable fun j => ‖ψm j‖)
    (hbp : (∑' j, ‖φp j‖) ≤ 1 - m) (hbm : (∑' j, ‖φm j‖) ≤ 1 - m)
    (hψp0 : ψp 0 = 1) (hψm0 : ψm 0 = 1)
    (hrecp : ∀ k, ψp (k+1) = ∑ j ∈ Finset.range (k+1), φp j * ψp (k-j))
    (hrecm : ∀ k, ψm (k+1) = ∑ j ∈ Finset.range (k+1), φm j * ψm (k-j)) (n : ℕ) :
    klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψp σ)))
      (multivariateGaussian 0 (covarianceSection n (innovationCovariance ψm σ))) ≤
      ENNReal.ofReal (512 / m^10 * n * ∑' j, (φp j - φm j)^2) := by
  let T := 2 * Real.pi
  let ap := filterSymbol (T := T) ψp σ
  let am := filterSymbol (T := T) ψm σ
  have hbandp x := (ar_record_symbol (T := T) φp ψp m σ hm hσ hφp hψp hbp hψp0 hrecp x).2.2.2
  have hbandm x := (ar_record_symbol (T := T) φm ψm m σ hm hσ hφm hψm hbm hψm0 hrecm x).2.2.2
  have hsecp := filter_toeplitzSection (T := T) ψp σ hψp n
  have hsecm := filter_toeplitzSection (T := T) ψm σ hψm n
  have hσ4 : 0 < σ / 4 := by positivity
  have hM : 0 < σ / m^2 := by positivity
  have hk := gaussian_kl_le_frobenius n (covarianceSection n (innovationCovariance ψm σ))
    (covarianceSection n (innovationCovariance ψp σ))
    (by rw [← hsecm]; exact toeplitzSection_posDef n am hσ4 hbandm)
    (by rw [← hsecp]; exact toeplitzSection_posDef n ap hσ4 hbandp)
    (σ / 4) (σ / m^2) hσ4 hM
    (fun x => by rw [← hsecm]; exact (toeplitz_quadratic_bounds am _ _ hbandm x).1)
    (fun x => by rw [← hsecm]; exact (toeplitz_quadratic_bounds am _ _ hbandm x).2)
    (fun x => by rw [← hsecp]; exact (toeplitz_quadratic_bounds ap _ _ hbandp x).1)
  refine hk.trans (ENNReal.ofReal_le_ofReal ?_)
  -- Frobenius norm of the section difference by the full lag sequence.
  let γ := innovationCovariance ψm σ
  let η := innovationCovariance ψp σ
  have hγ := innovation_covariance_summable ψm σ hψm
  have hη := innovation_covariance_summable ψp σ hψp
  have hpar := Paper1Revision32.covariance_lag_gap_parseval T γ η hγ hη
  have hsq : Summable (fun k => (η k - γ k)^2) := hpar.summable
  have hfrob : (∑ i : Fin n, ∑ j : Fin n,
      (covarianceSection n η i j - covarianceSection n γ i j)^2) ≤
      n * ∑' k : ℤ, (η k - γ k)^2 := by
    have h := toeplitz_section_frobenius_bound n (fun k => η k - γ k) hsq
    simpa only [covarianceSection] using h
  let d : ℕ → ℝ := fun j => φm j - φp j
  have hd : Summable (fun j => ‖d j‖) :=
    (hφm.add hφp).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  have hwnorm (φ : ℕ → ℝ) (x : AddCircle T) (j : ℕ) :
      ‖(φ j : ℂ) * (fourier 1 x) ^ (j + 1)‖ = ‖φ j‖ := by
    rw [norm_mul, norm_pow, fourier_apply, Circle.norm_coe, one_pow, mul_one, Complex.norm_real]
  have hδeq (x : AddCircle T) : arSymbol φm x - arSymbol φp x =
      covarianceFourier T (shiftedLag d) x := by
    rw [shiftedLag_fourier d hd x, arSymbol, arSymbol,
      ← (Summable.of_norm (by simpa only [hwnorm] using hφm)).tsum_sub
        (Summable.of_norm (by simpa only [hwnorm] using hφp))]
    apply tsum_congr
    intro j
    simp only [d]
    push_cast
    ring
  have hlag := Paper1Revision32.stable_price_lag_gap_control T γ η (shiftedLag d) hγ hη
    (shiftedLag_summable d hd) (arSymbol φm) (arSymbol φp) σ m hm hσ.le
    (fun x => (ar_record_symbol (T := T) φm ψm m σ hm hσ hφm hψm hbm hψm0 hrecm x).1)
    (fun x => (ar_record_symbol (T := T) φp ψp m σ hm hσ hφp hψp hbp hψp0 hrecp x).1)
    hδeq
    (fun x => (ar_record_symbol (T := T) φm ψm m σ hm hσ hφm hψm hbm hψm0 hrecm x).2.1)
    (fun x => (ar_record_symbol (T := T) φp ψp m σ hm hσ hφp hψp hbp hψp0 hrecp x).2.1)
  rw [shiftedLag_sq_tsum] at hlag
  have hdd : (∑' j : ℕ, (d j)^2) = ∑' j, (φp j - φm j)^2 := by
    apply tsum_congr
    intro j
    simp only [d]
    ring
  rw [hdd] at hlag
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hC : 0 ≤ σ / m^2 / (2 * (σ / 4)^3) := by positivity
  calc
    _ ≤ σ / m^2 / (2 * (σ / 4)^3) * (n * ∑' k : ℤ, (η k - γ k)^2) :=
        mul_le_mul_of_nonneg_left hfrob hC
    _ ≤ σ / m^2 / (2 * (σ / 4)^3) * (n * ((4*σ/m^4)^2 * ∑' j, (φp j - φm j)^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlag hn) hC
    _ = _ := by field_simp; ring

/-- **Data processing to observed records.** Joining an independent common
component of any law `R` and applying any measurable observation map cannot
increase the stationary bound. -/
theorem stationary_ar_observed_kl_le {F Y : Type*} [MeasurableSpace F] [MeasurableSpace Y]
    (φp ψp φm ψm : ℕ → ℝ) (m σ : ℝ)
    (hm : 0 < m) (hσ : 0 < σ)
    (hφp : Summable fun j => ‖φp j‖) (hψp : Summable fun j => ‖ψp j‖)
    (hφm : Summable fun j => ‖φm j‖) (hψm : Summable fun j => ‖ψm j‖)
    (hbp : (∑' j, ‖φp j‖) ≤ 1 - m) (hbm : (∑' j, ‖φm j‖) ≤ 1 - m)
    (hψp0 : ψp 0 = 1) (hψm0 : ψm 0 = 1)
    (hrecp : ∀ k, ψp (k+1) = ∑ j ∈ Finset.range (k+1), φp j * ψp (k-j))
    (hrecm : ∀ k, ψm (k+1) = ∑ j ∈ Finset.range (k+1), φm j * ψm (k-j)) (n : ℕ)
    (R : Measure F) [IsProbabilityMeasure R]
    (observe : EuclideanSpace ℝ (Fin n) × F → Y) (ho : Measurable observe) :
    klDiv (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψp σ))).prod R).map observe)
      (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψm σ))).prod R).map observe) ≤
      ENNReal.ofReal (512 / m^10 * n * ∑' j, (φp j - φm j)^2) := by
  have h := stationary_ar_record_kl_le φp ψp φm ψm m σ hm hσ hφp hψp hφm hψm hbp hbm
    hψp0 hψm0 hrecp hrecm n
  exact (Paper1Revision24.common_fundamental_observation_kl_le _ _ R
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) observe ho).trans h

/-- **Price records `p = F + x`.** With the fundamental component `F` (for
example the random-walk segment `(F₁, …, F_n)`) independent of the pricing
error and of common law `R` in both models, the price-record divergence obeys
the same bound. -/
theorem stationary_ar_price_kl_le (φp ψp φm ψm : ℕ → ℝ) (m σ : ℝ)
    (hm : 0 < m) (hσ : 0 < σ)
    (hφp : Summable fun j => ‖φp j‖) (hψp : Summable fun j => ‖ψp j‖)
    (hφm : Summable fun j => ‖φm j‖) (hψm : Summable fun j => ‖ψm j‖)
    (hbp : (∑' j, ‖φp j‖) ≤ 1 - m) (hbm : (∑' j, ‖φm j‖) ≤ 1 - m)
    (hψp0 : ψp 0 = 1) (hψm0 : ψm 0 = 1)
    (hrecp : ∀ k, ψp (k+1) = ∑ j ∈ Finset.range (k+1), φp j * ψp (k-j))
    (hrecm : ∀ k, ψm (k+1) = ∑ j ∈ Finset.range (k+1), φm j * ψm (k-j)) (n : ℕ)
    (R : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure R] :
    klDiv (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψp σ))).prod R).map (fun p => p.1 + p.2))
      (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψm σ))).prod R).map (fun p => p.1 + p.2)) ≤
      ENNReal.ofReal (512 / m^10 * n * ∑' j, (φp j - φm j)^2) :=
  stationary_ar_observed_kl_le φp ψp φm ψm m σ hm hσ hφp hψp hφm hψm hbp hbm hψp0 hψm0
    hrecp hrecm n R _ measurable_add

end ARRecord

end Paper1Revision39
