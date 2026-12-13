import PublicationRevision95a1
import PublicationRevision95f17
import PublicationRevision95f19

/-!
# Paper 1, Revision 95f24: the divergence rate is half the mean square of the difference of the one-step predictors

* Part 1: for two stable autoregressions with the same news variance, the divergence per observation of the first from
  the
  second is `(1/2) ∑ e_n²`, where `e` is the impulse response, under the first economy, of the difference of the two
  one-step predictors (exact value of `Paper1Revision95A.whittleRate`).
* Part 2: for a finite-dimensional recursion this sum is `cᵀ M c` at the stationary covariance `M`.
* Part 3: the last column of Main Table tab:stakes as `1/(2I)` with `I` the divergence rate of the two price records.
-/

namespace Paper1Revision95F

open Set Filter MeasureTheory ProbabilityTheory InformationTheory Matrix
open Paper1Revision30 Paper1Revision31 Paper1Revision39 Paper1Revision40 Paper1Revision41 Paper1Revision82
    Paper1Revision84
    Paper1Revision86
  Paper1Revision95A
open scoped BigOperators Topology NNReal ENNReal

universe u v

/-! ## Part 1: the rate -/

section Circle

local notation "TT" => (2 * Real.pi)
local notation "haar" => (AddCircle.haarAddCircle (T := 2 * Real.pi))

theorem circle_int {f : AddCircle TT → ℂ} (hf : Continuous f) : Integrable f haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem circle_intR {f : AddCircle TT → ℝ} (hf : Continuous f) : Integrable f haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- All Fourier coefficients at nonpositive frequencies vanish. -/
def Causal (f : AddCircle TT → ℂ) : Prop := ∀ k : ℕ, ∫ x, (fourier 1 x) ^ k * f x ∂haar = 0

theorem causal_symbol {φ : ℕ → ℝ} (hφ : Summable fun j => ‖φ j‖) : Causal (arSymbol φ) := by
  intro k
  have h := covariance_fourier_coefficient (T := TT) (shiftedLag φ) (shiftedLag_summable φ hφ) (-(k : ℤ))
  have z : shiftedLag φ (-(k : ℤ)) = 0 := by unfold shiftedLag; rw [ite_eq_right (by omega)]
  rw [z, neg_neg, Complex.ofReal_zero] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [shiftedLag_fourier φ hφ x, ← fourier_nat_pow]
  rfl

theorem continuous_symbol {φ : ℕ → ℝ} (hφ : Summable fun j => ‖φ j‖) : Continuous (arSymbol φ : AddCircle TT → ℂ) := by
  have e : (arSymbol φ : AddCircle TT → ℂ) = covarianceFourier TT (shiftedLag φ) := by
    funext x
    exact (shiftedLag_fourier φ hφ x).symm
  rw [e]
  exact (covarianceFourier TT (shiftedLag φ)).continuous

theorem norm_fourier_one (x : AddCircle TT) : ‖fourier 1 x‖ = 1 := by rw [fourier_apply, Circle.norm_coe]

theorem causal_mul {φ : ℕ → ℝ} (hφ : Summable fun j => ‖φ j‖) {f : AddCircle TT → ℂ} (hf : Continuous f)
    (h : Causal f) : Causal fun x => arSymbol φ x * f x := by
  intro k
  have cont : ∀ j : ℕ, Continuous fun x : AddCircle TT => (φ j : ℂ) * ((fourier 1 x) ^ (k + j + 1) * f x) := fun j => by
    fun_prop
  have nrm : ∀ (j : ℕ) (x : AddCircle TT), ‖(φ j : ℂ) * ((fourier 1 x) ^ (k + j + 1) * f x)‖ = ‖φ j‖ * ‖f x‖ := by
    intro j x
    rw [norm_mul, norm_mul, norm_pow, norm_fourier_one, one_pow, one_mul, Complex.norm_real]
  have key := hasSum_integral_of_summable_integral_norm (μ := haar) (fun j => circle_int (cont j)) (by
    simp only [nrm, integral_const_mul]
    exact hφ.mul_right _)
  have zero : ∀ j : ℕ, ∫ x, (φ j : ℂ) * ((fourier 1 x) ^ (k + j + 1) * f x) ∂haar = 0 := fun j => by
    rw [integral_const_mul, show k + j + 1 = (k + j + 1 : ℕ) from rfl, h (k + j + 1), mul_zero]
  simp only [zero] at key
  have e : (fun x : AddCircle TT => (fourier 1 x) ^ k * (arSymbol φ x * f x)) =
      fun x => ∑' j : ℕ, (φ j : ℂ) * ((fourier 1 x) ^ (k + j + 1) * f x) := by
    funext x
    rw [arSymbol, ← tsum_mul_right, ← tsum_mul_left]
    exact tsum_congr fun j => by ring
  rw [e]
  exact key.unique hasSum_zero |>.symm ▸ rfl

theorem causal_pow {φ : ℕ → ℝ} (hφ : Summable fun j => ‖φ j‖) : ∀ n : ℕ, Causal fun x => arSymbol φ x ^ (n + 1) := by
  intro n
  induction n with
  | zero => simpa using causal_symbol hφ
  | succ n ih =>
    have k := causal_mul hφ ((continuous_symbol hφ).pow (n + 1)) ih
    have e : (fun x : AddCircle TT => arSymbol φ x ^ (n + 1 + 1)) = fun x => arSymbol φ x * arSymbol φ x ^ (n + 1) := by
      funext x
      ring
    rw [e]
    exact k

/-- The mean of `log |1 - Φ|` over the circle is zero. -/
theorem mean_log {φ : ℕ → ℝ} {m : ℝ} (hm : 0 < m) (hφ : Summable fun j => ‖φ j‖) (hb : (∑' j, ‖φ j‖) ≤ 1 - m) :
    Continuous (fun x : AddCircle TT => Real.log ‖1 - arSymbol φ x‖) ∧
      ∫ x, Real.log ‖1 - arSymbol φ x‖ ∂haar = 0 := by
  have hm1 : 0 ≤ 1 - m := (tsum_nonneg fun _ => norm_nonneg _).trans hb
  have hn : ∀ x : AddCircle TT, ‖arSymbol φ x‖ ≤ 1 - m := by
    intro x
    unfold arSymbol
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq_of_le (tsum_congr fun j => ?_) hb)
    · simpa only [norm_mul, norm_pow, norm_fourier_one, one_pow, mul_one, Complex.norm_real] using hφ
    · rw [norm_mul, norm_pow, norm_fourier_one, one_pow, mul_one, Complex.norm_real]
  have hc := continuous_symbol hφ
  have slit : ∀ x : AddCircle TT, 1 - arSymbol φ x ∈ Complex.slitPlane := fun x => by
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; linarith [hn x])
  have cl : Continuous fun x : AddCircle TT => Complex.log (1 - arSymbol φ x) := (continuous_const.sub hc).clog slit
  have re : (fun x : AddCircle TT => Real.log ‖1 - arSymbol φ x‖) = fun x => (Complex.log (1 - arSymbol φ x)).re := by
    funext x
    rw [Complex.log_re]
  have cn : ∀ n : ℕ, Continuous fun x : AddCircle TT => arSymbol φ x ^ n / (n : ℂ) := fun n => (hc.pow n).div_const _
  have key := hasSum_integral_of_summable_integral_norm (μ := haar) (fun n => circle_int (cn n)) (by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one hm1 (by linarith))
    refine (integral_mono (circle_intR (cn n).norm) (integrable_const ((1 - m) ^ n)) fun x => ?_).trans (by simp)
    simp only
    rw [norm_div, norm_pow]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0]
      simp
    · refine (div_le_self (by positivity) ?_).trans (pow_le_pow_left₀ (norm_nonneg _) (hn x) n)
      rw [Complex.norm_natCast]
      exact_mod_cast h0)
  have zero : ∀ n : ℕ, ∫ x, arSymbol φ x ^ n / (n : ℂ) ∂haar = 0 := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [integral_div]
      have k := causal_pow hφ n 0
      simp only [pow_zero, one_mul] at k
      rw [k, zero_div]
  simp only [zero] at key
  have e : (fun x : AddCircle TT => ∑' n : ℕ, arSymbol φ x ^ n / (n : ℂ)) = fun x => -Complex.log
      (1 - arSymbol φ x) := by
    funext x
    exact (Complex.hasSum_taylorSeries_neg_log (by linarith [hn x])).tsum_eq
  rw [e, integral_neg] at key
  have z : ∫ x, Complex.log (1 - arSymbol φ x) ∂haar = 0 := neg_eq_zero.1 (key.unique hasSum_zero)
  rw [re]
  refine ⟨Complex.continuous_re.comp cl, ?_⟩
  have k := integral_re (𝕜 := ℂ) (circle_int cl)
  rw [z] at k
  exact k

/-- Impulse response, under economy 1, of the difference of the one-step predictors. -/
noncomputable def predGap (φ₁ φ₀ ψ₁ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), (φ₁ i - φ₀ i) * ψ₁ (n - i)

/-- **The divergence rate is half the mean square of the difference of the one-step predictors**, in units of the news
variance: `(1/2) ∑ e_n²`. -/
theorem rate_exact {φ₁ ψ₁ φ₀ ψ₀ : ℕ → ℝ} {m σ : ℝ} (hσ : 0 < σ) (h1 : StableTaps φ₁ ψ₁ m) (h0 : StableTaps φ₀ ψ₀ m) :
    whittleRate ψ₁ ψ₀ σ = 1 / 2 * ∑' n, predGap φ₁ φ₀ ψ₁ n ^ 2 := by
  have hm := h1.pos
  set dφ : ℕ → ℝ := fun j => φ₁ j - φ₀ j with hdφ
  have sd : Summable fun j => ‖dφ j‖ :=
    (h1.summable.add h0.summable).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  set e : ℕ → ℝ := predGap φ₁ φ₀ ψ₁ with he
  have se : Summable fun n => ‖e n‖ := summable_norm_sum_mul_range_of_summable_norm sd h1.response
  set D : C(AddCircle TT, ℂ) := covarianceFourier TT (shiftedLag e) with hDdef
  have hnw (f : ℕ → ℝ) (x : AddCircle TT) (j : ℕ) : ‖(f j : ℂ) * (fourier 1 x) ^ j‖ = ‖f j‖ := by
    rw [norm_mul, norm_pow, norm_fourier_one, one_pow, mul_one, Complex.norm_real]
  have hnw1 (f : ℕ → ℝ) (x : AddCircle TT) (j : ℕ) : ‖(f j : ℂ) * (fourier 1 x) ^ (j + 1)‖ = ‖f j‖ := by
    rw [norm_mul, norm_pow, norm_fourier_one, one_pow, mul_one, Complex.norm_real]
  have hsumw (f : ℕ → ℝ) (hf : Summable fun j => ‖f j‖) (x : AddCircle TT) :
      Summable fun j => ‖(f j : ℂ) * (fourier 1 x) ^ j‖ := by simpa only [hnw] using hf
  have hsumw1 (f : ℕ → ℝ) (hf : Summable fun j => ‖f j‖) (x : AddCircle TT) :
      Summable fun j => ‖(f j : ℂ) * (fourier 1 x) ^ (j + 1)‖ := by simpa only [hnw1] using hf
  have htr (x : AddCircle TT) : transfer ψ₁ x = ∑' j : ℕ, (ψ₁ j : ℂ) * (fourier 1 x) ^ j := by
    simp only [transfer, fourier_nat_pow]
  have hdiff (x : AddCircle TT) : arSymbol φ₁ x - arSymbol φ₀ x = ∑' j : ℕ, (dφ j : ℂ) * (fourier 1 x) ^ (j + 1) := by
    rw [arSymbol, arSymbol, ← (hsumw1 φ₁ h1.summable x).of_norm.tsum_sub (hsumw1 φ₀ h0.summable x).of_norm]
    refine tsum_congr fun j => ?_
    simp only [dφ]
    push_cast
    ring
  have hD (x : AddCircle TT) : D x = (arSymbol φ₁ x - arSymbol φ₀ x) * transfer ψ₁ x := by
    have k1 : arSymbol φ₁ x - arSymbol φ₀ x = fourier 1 x * ∑' j : ℕ, (dφ j : ℂ) * (fourier 1 x) ^ j := by
      rw [hdiff, ← tsum_mul_left]
      exact tsum_congr fun j => by ring
    rw [k1, htr, mul_assoc, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hsumw dφ sd x) (hsumw ψ₁ h1.response x),
      ← tsum_mul_left]
    change covarianceFourier TT (shiftedLag e) x = _
    rw [shiftedLag_fourier e se x]
    refine tsum_congr fun n => ?_
    simp only [e, predGap]
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (fourier 1 x) ^ (n + 1) = fourier 1 x * ((fourier 1 x) ^ i * (fourier 1 x) ^ (n - i)) := by
      rw [← pow_add, Nat.add_sub_cancel' hle, pow_succ]
      ring
    rw [hpow]
    simp only [dφ]
    push_cast
    ring
  have s1 x := ar_record_symbol (T := TT) φ₁ ψ₁ m σ hm hσ h1.summable h1.response h1.budget h1.zero h1.step x
  have s0 x := ar_record_symbol (T := TT) φ₀ ψ₀ m σ hm hσ h0.summable h0.response h0.budget h0.zero h0.step x
  have hlo (Φ : ℂ) (hΦ : ‖Φ‖ ≤ 1 - m) : 0 < ‖1 - Φ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) Φ
    rw [norm_one] at h
    linarith
  have hid (x : AddCircle TT) : (1 - arSymbol φ₁ x) * transfer ψ₁ x = 1 := by
    rw [htr]
    exact (Paper1Revision33.causal_transfer_identity φ₁ ψ₁ (fourier 1 x) (norm_fourier_one x) h1.summable h1.response
      h1.zero h1.step).1
  have ratio (x : AddCircle TT) : filterSymbol ψ₁ σ x / filterSymbol ψ₀ σ x - 1 -
      Real.log (filterSymbol ψ₁ σ x / filterSymbol ψ₀ σ x) = 2 * (D x).re + ‖D x‖ ^ 2 -
        (2 * Real.log ‖1 - arSymbol φ₀ x‖ - 2 * Real.log ‖1 - arSymbol φ₁ x‖) := by
    have p1 := hlo _ (s1 x).1
    have p0 := hlo _ (s0 x).1
    have hH : ‖transfer ψ₁ x‖ = ‖1 - arSymbol φ₁ x‖⁻¹ := by
      have h := congrArg norm (hid x)
      rw [norm_mul, norm_one] at h
      field_simp
      linarith
    have k : 1 + D x = (1 - arSymbol φ₀ x) * transfer ψ₁ x := by
      rw [hD]
      linear_combination -(hid x)
    have r : filterSymbol ψ₁ σ x / filterSymbol ψ₀ σ x = (‖1 - arSymbol φ₀ x‖ / ‖1 - arSymbol φ₁ x‖) ^ 2 := by
      rw [(s1 x).2.2.1, (s0 x).2.2.1]
      field_simp
    have r' : (‖1 - arSymbol φ₀ x‖ / ‖1 - arSymbol φ₁ x‖) ^ 2 = ‖1 + D x‖ ^ 2 := by
      rw [k, norm_mul, hH, div_eq_mul_inv]
    have q : ‖1 + D x‖ ^ 2 - 1 = 2 * (D x).re + ‖D x‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
      ring
    have l : Real.log (filterSymbol ψ₁ σ x / filterSymbol ψ₀ σ x) =
        2 * Real.log ‖1 - arSymbol φ₀ x‖ - 2 * Real.log ‖1 - arSymbol φ₁ x‖ := by
      rw [r, Real.log_pow, Real.log_div p0.ne' p1.ne']
      push_cast
      ring
    rw [l, r, r', q]
  have iD : ∫ x, D x ∂haar = 0 := by
    have k := covariance_fourier_coefficient (T := TT) (shiftedLag e) (shiftedLag_summable e se) 0
    have z : shiftedLag e 0 = 0 := by unfold shiftedLag; rw [ite_eq_right (by omega)]
    rw [z, neg_zero, Complex.ofReal_zero] at k
    rw [← k]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [D])
  have iRe : ∫ x, (D x).re ∂haar = 0 := by
    have k := integral_re (𝕜 := ℂ) (circle_int D.continuous)
    rw [iD] at k
    exact k
  have iSq : ∫ x, ‖D x‖ ^ 2 ∂haar = ∑' n, e n ^ 2 := by
    have z0 : shiftedLag (fun _ => 0) = fun _ => (0 : ℝ) := by funext k; simp [shiftedLag]
    have s00 : Summable fun k : ℤ => ‖(fun _ : ℤ => (0 : ℝ)) k‖ := by simp
    have k := Paper1Revision32.covariance_lag_gap_parseval TT (fun _ => 0) (shiftedLag e) s00 (shiftedLag_summable e se)
    have c0 : ∀ x : AddCircle TT, covarianceFourier TT (fun _ => (0 : ℝ)) x = 0 := fun x => by
      rw [← z0, shiftedLag_fourier (fun _ => (0 : ℝ)) (by simp) x]
      simp
    simp only [c0, sub_zero] at k
    rw [← k.tsum_eq, shiftedLag_sq_tsum]
  obtain ⟨c1, l1⟩ := mean_log hm h1.summable h1.budget
  obtain ⟨c0, l0⟩ := mean_log hm h0.summable h0.budget
  have cD : Continuous fun x => D x := D.continuous
  unfold whittleRate
  congr 1
  rw [integral_congr_ae (ae_of_all _ ratio),
    integral_sub (circle_intR (by fun_prop)) (circle_intR (by fun_prop)),
    integral_add (circle_intR (by fun_prop)) (circle_intR (by fun_prop)),
    integral_sub (circle_intR (by fun_prop)) (circle_intR (by fun_prop)), integral_const_mul, integral_const_mul,
    integral_const_mul, iRe, l0, l1, iSq]
  ring

end Circle

/-! ## Part 2: the sum as a quadratic form in the stationary covariance -/

theorem quad_outer {n : ℕ} (q x : Fin n → ℝ) : q ⬝ᵥ vecMulVec x x *ᵥ q = (q ⬝ᵥ x) ^ 2 := by
  have e : vecMulVec x x *ᵥ q = (x ⬝ᵥ q) • x := by
    funext i
    simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, dotProduct_smul, smul_eq_mul, dotProduct_comm x q, sq]

/-- `∑ (cᵀ Fⁿ G)² = cᵀ M c` when `M = F M Fᵀ + G Gᵀ` and `F` contracts a positive weight. -/
theorem lyap_sum {n : ℕ} {F M : Matrix (Fin n) (Fin n) ℝ} {G v : Fin n → ℝ} {c : ℝ} (hF : ∀ i j, 0 ≤ F i j)
    (hv : ∀ i, 0 < v i) (hc0 : 0 ≤ c) (hc : c < 1) (hFv : ∀ i, ∑ j, F i j * v j ≤ c * v i)
    (hM : M = F * M * Fᵀ + vecMulVec G G) (q : Fin n → ℝ) :
    HasSum (fun s : ℕ => (q ⬝ᵥ F ^ s *ᵥ G) ^ 2) (q ⬝ᵥ M *ᵥ q) := by
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b, |M a b| ≤ K * (v a * v b) := by
    refine ⟨∑ a, ∑ b, |M a b| / (v a * v b), Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      div_nonneg (abs_nonneg _) (mul_pos (hv a) (hv b)).le, fun a b => ?_⟩
    rw [← div_le_iff₀ (mul_pos (hv a) (hv b))]
    have nn : ∀ a b, 0 ≤ |M a b| / (v a * v b) := fun a b => div_nonneg (abs_nonneg _) (mul_pos (hv a) (hv b)).le
    exact (Finset.single_le_sum (f := fun b => |M a b| / (v a * v b)) (fun b _ => nn a b) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, |M a b| / (v a * v b)) (fun a _ => Finset.sum_nonneg fun b _ => nn a b)
        (Finset.mem_univ a))
  have step : ∀ (D : Matrix (Fin n) (Fin n) ℝ) (N : ℝ), 0 ≤ N → (∀ a b, |D a b| ≤ N * (v a * v b)) →
      ∀ a b, |(F * D * Fᵀ) a b| ≤ N * c ^ 2 * (v a * v b) := by
    intro D N N0 up a b
    have e : (F * D * Fᵀ) a b = ∑ k, ∑ l, F a l * D l k * F b k := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      rfl
    have b1 : |∑ k, ∑ l, F a l * D l k * F b k| ≤ N * ((∑ l, F a l * v l) * ∑ k, F b k * v k) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hF _ _), abs_of_nonneg (hF _ _)]
      have := mul_le_mul_of_nonneg_left (up l k) (mul_nonneg (hF a l) (hF b k))
      linarith
    have p2 : 0 ≤ ∑ l, F b l * v l := Finset.sum_nonneg fun l _ => mul_nonneg (hF _ _) (hv l).le
    have b2 := mul_le_mul (hFv a) (hFv b) p2 (mul_nonneg hc0 (hv a).le)
    rw [e]
    refine b1.trans ((mul_le_mul_of_nonneg_left b2 N0).trans (le_of_eq ?_))
    ring
  have rem : ∀ s : ℕ, ∀ a b, |(F ^ s * M * (F ^ s)ᵀ) a b| ≤ K * (c ^ 2) ^ s * (v a * v b) := by
    intro s
    induction s with
    | zero => simpa using hK
    | succ s ih =>
      intro a b
      have e : F ^ (s + 1) * M * (F ^ (s + 1))ᵀ = F * (F ^ s * M * (F ^ s)ᵀ) * Fᵀ := by
        rw [pow_succ', Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      have k := step _ _ (mul_nonneg hK0 (pow_nonneg (sq_nonneg c) s)) ih a b
      rw [e]
      refine k.trans (le_of_eq ?_)
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg fun s => sq_nonneg _]
  have part : ∀ s : ℕ, ∑ j ∈ Finset.range s, (q ⬝ᵥ F ^ j *ᵥ G) ^ 2 =
      q ⬝ᵥ M *ᵥ q - q ⬝ᵥ (F ^ s * M * (F ^ s)ᵀ) *ᵥ q := by
    intro s
    have k := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => q ⬝ᵥ A *ᵥ q) (lyap_iter hM s)
    simp only [Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum] at k
    rw [k, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (quad_outer q _).symm
  simp only [part]
  have small : Tendsto (fun s : ℕ => q ⬝ᵥ (F ^ s * M * (F ^ s)ᵀ) *ᵥ q) atTop (𝓝 0) := by
    have g : Tendsto (fun s : ℕ => (c ^ 2) ^ s * (K * (∑ a, |q a| * v a) ^ 2)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg c) (by nlinarith)).mul_const (K * (∑ a,
          |q a| * v a) ^ 2)
      rwa [zero_mul] at this
    refine squeeze_zero_norm (fun s => ?_) g
    rw [Real.norm_eq_abs]
    have e : q ⬝ᵥ (F ^ s * M * (F ^ s)ᵀ) *ᵥ q = ∑ a, ∑ b, q a * ((F ^ s * M * (F ^ s)ᵀ) a b * q b) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [e, show (∑ a, |q a| * v a) ^ 2 = (∑ a, |q a| * v a) * ∑ a, |q a| * v a from sq _, Finset.sum_mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left (rem s a b) (mul_nonneg (abs_nonneg (q a)) (abs_nonneg (q b)))
    linarith
  simpa using tendsto_const_nhds.sub small

/-- The contraction that a certificate of `Iv.Lyap` carries. -/
theorem lyap_contract {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ} {F' : Fin n → Fin n → Iv} {G' : Fin n → Iv}
    (hF : ∀ i j, In (F i j) (F' i j)) (L : Iv.Lyap n) (h : L.ok F' G' = true) :
    (∀ i j, 0 ≤ F i j) ∧ ∃ (v : Fin n → ℝ) (c : ℝ), (∀ i, 0 < v i) ∧ 0 ≤ c ∧ c < 1 ∧ ∀ i, ∑ j,
        F i j * v j ≤ c * v i := by
  simp only [Iv.Lyap.ok, decide_eq_true_eq] at h
  obtain ⟨-, dv0, -, hc, hv, hF0, hFv, -⟩ := h
  have dvR : (0 : ℝ) < L.dv := by exact_mod_cast dv0
  have dcR : (0 : ℝ) < L.dc := by exact_mod_cast (Nat.zero_le _).trans_lt hc
  have cI : In ((L.c : ℝ) / L.dc) (Iv.frac L.c L.dc) := by simpa using In.frac (L.c : ℤ) L.dc
  refine ⟨fun i j => In.zero.le (hF i j) (hF0 i j), fun i => (L.v i : ℝ) / L.dv, (L.c : ℝ) / L.dc,
    fun i => div_pos (by exact_mod_cast hv i) dvR, by positivity, (div_lt_one dcR).2 (by exact_mod_cast hc),
        fun i => ?_⟩
  exact (In.sumI n fun j => (hF i j).mul (In.frac _ _)).le (cI.mul (In.frac _ _)) (hFv i)

/-! ## Part 3: the stakes table -/

/-- The joint recursion of the prices and filters of economy 0 and the filters of economy 1 along them gives the impulse
response of the difference of the predictors. -/
theorem predGap_system {κ w1 w2 r1 r2 v1 v2 q1 q2 a : ℝ} (ψ : ℕ → ℝ) (h0 : ψ 0 = 1)
    (hs : ∀ n, ψ (n + 1) = ∑ k ∈ Finset.range (n + 1), passiveAR Finset.univ ![w1, w2] ![r1, r2] a κ k * ψ (n - k))
    (n : ℕ) : predGap (passiveAR Finset.univ ![w1, w2] ![r1, r2] a κ) (passiveAR Finset.univ ![v1, v2] ![q1,
        q2] a κ) ψ n =
      prc κ ⬝ᵥ prF κ w1 w2 r1 r2 v1 v2 q1 q2 a ^ n *ᵥ prG w1 w2 v1 v2 := by
  let fl : ℝ → ℝ → ℕ → ℝ := fun w r n => ∑ k ∈ Finset.range (n + 1), w * r ^ k * ψ (n - k)
  have flS : ∀ w r n, fl w r (n + 1) = w * ψ (n + 1) + r * fl w r n := by
    intro w r n
    simp only [fl]
    rw [Finset.sum_range_succ', pow_zero, mul_one, Nat.sub_zero, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.add_sub_add_right, pow_succ]
    ring
  have fl0 : ∀ w r, fl w r 0 = w := fun w r => by simp [fl, h0]
  have tap : ∀ (w1 w2 r1 r2 : ℝ) n, ∑ k ∈ Finset.range (n + 1), passiveAR Finset.univ ![w1, w2] ![r1,
      r2] a κ k * ψ (n - k) =
      a * ψ n + κ * (fl w1 r1 n + fl w2 r2 n) := by
    intro w1 w2 r1 r2 n
    simp only [passiveAR, kernelTap, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, fl]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) 0, ite_eq_left (Finset.mem_range.2 (Nat.succ_pos n)), Nat.sub_zero,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have pS : ∀ n, ψ (n + 1) = a * ψ n + κ * (fl w1 r1 n + fl w2 r2 n) := fun n => (hs n).trans (tap w1 w2 r1 r2 n)
  have state : ∀ n, prF κ w1 w2 r1 r2 v1 v2 q1 q2 a ^ n *ᵥ prG w1 w2 v1 v2 =
      ![ψ n, fl w1 r1 n, fl w2 r2 n, fl v1 q1 n, fl v2 q2 n] := by
    intro n
    induction n with
    | zero => rw [pow_zero, Matrix.one_mulVec, h0, fl0, fl0, fl0, fl0]; rfl
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, flS, flS, flS, flS, pS]
      funext i
      fin_cases i <;> simp [prF, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring
  rw [state]
  unfold predGap
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [tap, tap]
  simp [prc, dotProduct, Fin.sum_univ_five]
  ring

/-- The rate of the two price records of a row. -/
theorem row_rate {S : ℝ} (h3 : 0.3 < S) (h1 : S < 1) {S' : Iv} (hS : In S S') (L : Iv.Lyap 5)
    (h : L.ok (Iv.prF (Iv.stK S') (Iv.frac (1 : ℕ) (10 ^ 1)) (Iv.frac (1 : ℕ) (10 ^ 1)) Iv.m01 Iv.m02
      (Iv.mul Iv.scale1 (Iv.frac (5 : ℕ) (10 ^ 2))) (Iv.mul Iv.scale1 (Iv.frac (15 : ℕ) (10 ^ 2))) Iv.m11 Iv.m12
      (Iv.frac (3 : ℕ) (10 ^ 1))) (Iv.prG (Iv.frac (1 : ℕ) (10 ^ 1)) (Iv.frac (1 : ℕ) (10 ^ 1))
      (Iv.mul Iv.scale1 (Iv.frac (5 : ℕ) (10 ^ 2))) (Iv.mul Iv.scale1 (Iv.frac (15 : ℕ) (10 ^ 2)))) = true)
    {p e : ℝ} (hp : ScaleRow S p e) {σ : ℝ} (hσ : 0 < σ) :
    let w₀ : Fin 2 → ℝ := ![0.1, 0.1]
    let r₀ : Fin 2 → ℝ := ![m01, m02]
    let w₁ : Fin 2 → ℝ := ![scale1 * 0.05, scale1 * 0.15]
    let r₁ : Fin 2 → ℝ := ![m11, m12]
    InClass Finset.univ w₀ r₀ 0.3 (stK S) 0.6 (1 - S) ∧ InClass Finset.univ w₁ r₁ 0.3 (stK S) 0.6 (1 - S) ∧ 0 < stK S ∧
    ∃ I, Tendsto (fun n : ℕ => (klDiv (recordLaw n (response Finset.univ w₀ r₀ 0.3 (stK S)) σ)
      (recordLaw n (response Finset.univ w₁ r₁ 0.3 (stK S)) σ)).toReal / (n : ℝ)) atTop (𝓝 I) ∧ |1 /
          (2 * I) - p| ≤ e := by
  intro w₀ r₀ w₁ r₁
  obtain ⟨i1, i2, -, -, -⟩ := stakes_identities S
  obtain ⟨a0, a1⟩ := act_pos
  have s0 : 0 < scale1 := div_pos a0 a1
  have k0 : 0 < stK S := div_pos (by linarith) a0
  have m1 : 0 ≤ m01 := In.zero.le m01_enc (by decide +kernel)
  have m1' : m01 ≤ 0.6 := m01_enc.le (In.sci 6 1) (by decide +kernel)
  have m2 : 0 ≤ m02 := In.zero.le m02_enc (by decide +kernel)
  have m2' : m02 ≤ 0.6 := m02_enc.le (In.sci 6 1) (by decide +kernel)
  have n1 : 0 ≤ m11 ∧ m11 ≤ 0.6 := by unfold m11; norm_num
  have n2 : 0 ≤ m12 ∧ m12 ≤ 0.6 := by unfold m12; norm_num
  have c₀ : InClass Finset.univ w₀ r₀ 0.3 (stK S) 0.6 (1 - S) := by
    refine ⟨fun i _ => by fin_cases i <;> norm_num [w₀], fun i _ => by fin_cases i <;> exact ⟨by assumption,
        by assumption⟩, ?_⟩
    rw [sub_sub_cancel, Fin.sum_univ_two]
    exact le_of_eq i1
  have c₁ : InClass Finset.univ w₁ r₁ 0.3 (stK S) 0.6 (1 - S) := by
    refine ⟨fun i _ => ?_, fun i _ => ?_, ?_⟩
    · fin_cases i <;> simp only [w₁, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;> positivity
    · fin_cases i
      exacts [n1, n2]
    · rw [sub_sub_cancel, Fin.sum_univ_two]
      refine le_of_eq (Eq.trans ?_ i2)
      simp only [w₁, r₁, Matrix.cons_val_zero, Matrix.cons_val_one, act1]
      ring
  refine ⟨c₀, c₁, k0, ?_⟩
  have hm : 0 < 1 - S := by linarith
  have t₀ := class_stable (by norm_num : (0 : ℝ) ≤ 0.3) k0.le hm (by norm_num) c₀
  have t₁ := class_stable (by norm_num : (0 : ℝ) ≤ 0.3) k0.le hm (by norm_num) c₁
  obtain ⟨hex, hval⟩ := hp
  obtain ⟨M, hM, -⟩ := hex
  have hF : ∀ i j, In (prF (stK S) 0.1 0.1 m01 m02 (scale1 * 0.05) (scale1 * 0.15) m11 m12 0.3 i j) (Iv.prF (Iv.stK S')
      (Iv.frac (1 : ℕ) (10 ^ 1)) (Iv.frac (1 : ℕ) (10 ^ 1)) Iv.m01 Iv.m02 (Iv.mul Iv.scale1 (Iv.frac (5 : ℕ) (10 ^ 2)))
      (Iv.mul Iv.scale1 (Iv.frac (15 : ℕ) (10 ^ 2))) Iv.m11 Iv.m12 (Iv.frac (3 : ℕ) (10 ^ 1)) i j) := by
    have a := In.sci 3 1
    have w := In.sci 1 1
    have v1 := scale1_enc.mul (In.sci 5 2)
    have v2 := scale1_enc.mul (In.sci 15 2)
    have hκ := stK_enc hS
    intro i j
    fin_cases i <;> fin_cases j
    exacts [a, hκ, hκ, In.zero, In.zero, w.mul a, m01_enc.add (w.mul hκ), w.mul hκ, In.zero, In.zero,
      w.mul a, w.mul hκ, m02_enc.add (w.mul hκ), In.zero, In.zero, v1.mul a, v1.mul hκ, v1.mul hκ, m11_enc, In.zero,
      v2.mul a, v2.mul hκ, v2.mul hκ, In.zero, m12_enc]
  obtain ⟨f0, v, c, hv, hc0, hc1, hcv⟩ := lyap_contract hF L h
  have sum := lyap_sum f0 hv hc0 hc1 hcv hM (prc (stK S))
  have rate := rate_exact hσ t₀ t₁
  have e1 : ∀ n, predGap (passiveAR Finset.univ w₀ r₀ 0.3 (stK S)) (passiveAR Finset.univ w₁ r₁ 0.3 (stK S))
      (response Finset.univ w₀ r₀ 0.3 (stK S)) n = _ := predGap_system _ response_zero response_step
  simp only [e1] at rate
  rw [sum.tsum_eq] at rate
  have lim := (ar_whittle_limit (T := 2 * Real.pi) _ _ _ _ (1 - S) σ hm hσ t₁.summable t₁.response t₀.summable
      t₀.response
    t₁.budget t₀.budget t₁.zero t₀.zero t₁.step t₀.step)
  refine ⟨_, lim, ?_⟩
  change |1 / (2 * whittleRate (response Finset.univ w₀ r₀ 0.3 (stK S)) (response Finset.univ w₁ r₁ 0.3
      (stK S)) σ) - p| ≤ e
  rw [rate, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  exact hval M hM

/-- `1/(2I)` is within `e` of `p`, where `I` is the divergence per observation of the stationary price record of
economy 0
(weights `0.1, 0.1` at `0.5 ∓ 0.05/√3`) from that of economy 1 (weights `0.05, 0.15`, scaled to the same budget, at
`0.45`
and `0.5 + 0.05/3`), at the impact for which both budgets are `S`. -/
def StakesRate (S p e : ℝ) : Prop :=
  ∀ σ : ℝ≥0, 0 < σ → ∀ {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
      (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (x : ℤ → Ω → ℝ) (x' : ℤ → Ω' → ℝ) (o o' : ℤ),
    PassiveEconomy P Finset.univ ![0.1, 0.1] ![m01, m02] 0.3 (stK S) σ x →
    PassiveEconomy P' Finset.univ ![scale1 * 0.05, scale1 * 0.15] ![m11, m12] 0.3 (stK S) σ x' →
    ∃ I, Tendsto (fun n : ℕ => (klDiv (P.map (errorRecord x n o)) (P'.map (errorRecord x' n o'))).toReal /
        (n : ℝ)) atTop
      (𝓝 I) ∧ |1 / (2 * I) - p| ≤ e

theorem stakesRate_of {S : ℝ} (h3 : 0.3 < S) (h1 : S < 1) {S' : Iv} (hS : In S S') (L : Iv.Lyap 5)
    (h : L.ok (Iv.prF (Iv.stK S') (Iv.frac (1 : ℕ) (10 ^ 1)) (Iv.frac (1 : ℕ) (10 ^ 1)) Iv.m01 Iv.m02
      (Iv.mul Iv.scale1 (Iv.frac (5 : ℕ) (10 ^ 2))) (Iv.mul Iv.scale1 (Iv.frac (15 : ℕ) (10 ^ 2))) Iv.m11 Iv.m12
      (Iv.frac (3 : ℕ) (10 ^ 1))) (Iv.prG (Iv.frac (1 : ℕ) (10 ^ 1)) (Iv.frac (1 : ℕ) (10 ^ 1))
      (Iv.mul Iv.scale1 (Iv.frac (5 : ℕ) (10 ^ 2))) (Iv.mul Iv.scale1 (Iv.frac (15 : ℕ) (10 ^ 2)))) = true)
    {p e : ℝ} (hp : ScaleRow S p e) : StakesRate.{u, v} S p e := by
  intro σ hσ Ω Ω' _ _ P P' _ _ x x' o o' hx hx'
  obtain ⟨c₀, c₁, k0, I, lim, hI⟩ := row_rate h3 h1 hS L h hp (σ := σ) (by exact_mod_cast hσ)
  refine ⟨I, ?_, hI⟩
  have hm : 0 < 1 - S := by linarith
  simpa only [economy_law hx hσ (by norm_num) k0.le hm (by norm_num) c₀,
    economy_law hx' hσ (by norm_num) k0.le hm (by norm_num) c₁] using lim

/-- **Last column of Table tab:stakes**: the scale `1/(2I)` with `I` the divergence rate of the two price records is
`7.2 × 10⁸`, `8.0 × 10⁷`, `4.9 × 10⁷`, `3.8 × 10⁷`, `3.2 × 10⁷` at the budgets `0.50, 0.80, 0.90, 0.95, 0.99`. -/
theorem stakes_rate : StakesRate.{u, v} 0.50 720000000 5000000 ∧ StakesRate.{u, v} 0.80 80000000 500000 ∧
    StakesRate.{u, v} 0.90 49000000 500000 ∧ StakesRate.{u, v} 0.95 38000000 500000 ∧
    StakesRate.{u, v} 0.99 32000000 500000 := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := stakes_scale
  exact ⟨stakesRate_of (by norm_num) (by norm_num) (In.sci 50 2) lyp50 (by decide +kernel) s1,
    stakesRate_of (by norm_num) (by norm_num) (In.sci 80 2) lyp80 (by decide +kernel) s2,
    stakesRate_of (by norm_num) (by norm_num) (In.sci 90 2) lyp90 (by decide +kernel) s3,
    stakesRate_of (by norm_num) (by norm_num) (In.sci 95 2) lyp95 (by decide +kernel) s4,
    stakesRate_of (by norm_num) (by norm_num) (In.sci 99 2) lyp99 (by decide +kernel) s5⟩

end Paper1Revision95F
