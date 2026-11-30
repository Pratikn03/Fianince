import PublicationRevision25
import PublicationRevision23

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped BigOperators NNReal ENNReal Topology Matrix InnerProductSpace

namespace Paper1Revision26

/-- The generalized variances sum to the normalized-precision trace used in
the finite-record likelihood. -/
theorem trace_of_simultaneous_whitening {n : ℕ} (S T A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A) (v : Fin n → ℝ≥0) (hbase : A * S * star A = 1)
    (hdiag : A * T * star A = Matrix.diagonal (fun i => (v i : ℝ))) :
    (S⁻¹ * T).trace = ∑ i, (v i : ℝ) := by
  have hright : star A * (star A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hA.star)
  have hAS : A * S = (star A)⁻¹ := by
    calc
      A * S = (A * S * star A) * (star A)⁻¹ := by rw [Matrix.mul_assoc, hright, mul_one]
      _ = _ := by rw [hbase, one_mul]
  have hs : S⁻¹ = star A * A := Matrix.inv_eq_left_inv (by
    rw [Matrix.mul_assoc, hAS, hright])
  calc
    (S⁻¹ * T).trace = (star A * (A * T)).trace := by rw [hs, Matrix.mul_assoc]
    _ = (A * T * star A).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [hdiag, Matrix.trace_diagonal]

/-- The generalized variances multiply to the ratio of the two covariance determinants. -/
theorem determinant_of_simultaneous_whitening {n : ℕ}
    (S T A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ≥0)
    (hbase : A * S * star A = 1)
    (hdiag : A * T * star A = Matrix.diagonal (fun i => (v i : ℝ)))
    (hS : 0 < S.det) :
    ∏ i, (v i : ℝ) = T.det / S.det := by
  have h₀ := congrArg Matrix.det hbase
  have h₁ := congrArg Matrix.det hdiag
  simp only [Matrix.det_mul, Matrix.det_one, Matrix.det_diagonal] at h₀ h₁
  apply (eq_div_iff hS.ne').2
  calc
    (∏ i, (v i : ℝ)) * S.det = T.det * (A.det * S.det * (star A).det) := by rw [← h₁]; ring
    _ = _ := by rw [h₀, mul_one]

/-- Exact finite-record real KL in trace and log-determinant form. -/
theorem gaussian_record_trace_logdet_kl {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.PosDef) (hT : T.PosDef) :
    (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) T)
      (multivariateGaussian 0 S)).toReal =
      ((S⁻¹ * T).trace - n - Real.log T.det + Real.log S.det) / 2 := by
  obtain ⟨v, hv, ⟨A, hA, hbase, hdiag⟩, hkl⟩ :=
    Paper1Revision25.positive_definite_gaussian_record_kl n S T hS hT
  have hv' (i : Fin n) : 0 < (v i : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr (hv i)
  have hnonneg (i : Fin n) : 0 ≤ ((v i : ℝ) - 1 - Real.log (v i)) / 2 :=
    div_nonneg (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hv' i))) (by norm_num)
  have hlogs : ∑ i, Real.log (v i : ℝ) = Real.log T.det - Real.log S.det := by
    rw [← Real.log_prod (fun i _ => (hv' i).ne'),
      determinant_of_simultaneous_whitening S T A v hbase hdiag hS.det_pos,
      Real.log_div hT.det_pos.ne' hS.det_pos.ne']
  rw [hkl, ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_ofReal (hnonneg _)]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hlogs,
    trace_of_simultaneous_whitening S T A hA v hbase hdiag]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- The Whittle limit follows from the actual likelihood once the three
normalized Toeplitz limits have been established. -/
theorem gaussian_whittle_limit_of_toeplitz_limits
    (S T : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ)
    (hS : ∀ n, (S n).PosDef) (hT : ∀ n, (T n).PosDef)
    (tr logT logS : ℝ)
    (htr : Tendsto (fun n : ℕ => ((S n)⁻¹ * T n).trace / (n : ℝ)) atTop (𝓝 tr))
    (hlt : Tendsto (fun n : ℕ => Real.log (T n).det / (n : ℝ)) atTop (𝓝 logT))
    (hls : Tendsto (fun n : ℕ => Real.log (S n).det / (n : ℝ)) atTop (𝓝 logS)) :
    Tendsto (fun n : ℕ =>
      (klDiv (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (T n))
        (multivariateGaussian 0 (S n))).toReal / (n : ℝ))
      atTop (𝓝 ((tr - 1 - logT + logS) / 2)) := by
  refine (((htr.sub tendsto_const_nhds).sub hlt).add hls).div_const 2 |>.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [gaussian_record_trace_logdet_kl (S n) (T n) (hS n) (hT n)]
  field_simp

/-- Yule--Walker coefficient error from a Gram margin, a perturbed covariance
matrix, an empirically estimated right-hand side, and the omitted-lag vector. -/
theorem yule_walker_error_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G Ghat : E →L[ℝ] E) (φ φhat c chat tail : E) (m u v : ℝ)
    (hm : u < m) (hG : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪G x, x⟫_ℝ)
    (hGhat : ‖Ghat - G‖ ≤ u) (hchat : ‖chat - c‖ ≤ v)
    (htrue : c = G φ + tail) (hest : Ghat φhat = chat) :
    ‖φhat - φ‖ ≤ (v + u * ‖φ‖ + ‖tail‖) / (m - u) := by
  let e := φhat - φ
  let score := chat - c - (Ghat - G) φ
  have heq : G e + (Ghat - G) e = score + tail := by
    dsimp [e, score]
    simp only [sub_apply, map_sub, hest, htrue]
    abel
  have hp : ‖(Ghat - G) e‖ ≤ u * ‖e‖ :=
    ((Ghat - G).le_opNorm e).trans (mul_le_mul_of_nonneg_right hGhat (norm_nonneg _))
  have hscore : ‖score‖ ≤ v + u * ‖φ‖ :=
    (norm_sub_le _ _).trans (add_le_add hchat
      (((Ghat - G).le_opNorm φ).trans (mul_le_mul_of_nonneg_right hGhat (norm_nonneg _))))
  refine (Paper1Revision23.normal_equation_error_le e (G e) ((Ghat - G) e)
    score tail m u hm (hG e) hp heq).trans ?_
  exact div_le_div_of_nonneg_right (add_le_add hscore le_rfl) (sub_nonneg.mpr hm.le)

/-- Recover the optimizer scale from its first-order equation and a limiting
positive derivative factor. This applies to both Gaussian power expansions. -/
theorem scaled_optimizer_limit (d scale factor loss : ℕ → ℝ) (p f L : ℝ)
    (hp : 0 < p) (hf : 0 < f)
    (hd : ∀ᶠ n in atTop, 0 ≤ d n)
    (hscale : ∀ᶠ n in atTop, 0 ≤ scale n)
    (hfac : Tendsto factor atTop (𝓝 f))
    (hloss : Tendsto loss atTop (𝓝 L))
    (hFOC : ∀ᶠ n in atTop, factor n * (scale n) ^ p * (d n) ^ p = loss n) :
    Tendsto (fun n => scale n * d n) atTop (𝓝 ((L / f) ^ p⁻¹)) := by
  have hrat := hloss.div hfac hf.ne'
  have hpow := (Real.continuousAt_rpow_const (L / f) p⁻¹ (Or.inr (by positivity))).tendsto
  refine (hpow.comp hrat).congr' ?_
  filter_upwards [hd, hscale, hFOC, (tendsto_order.1 hfac).1 0 hf] with n hd hn he hpos
  change (loss n / factor n) ^ (p⁻¹) = scale n * d n
  have hval : loss n / factor n = (scale n * d n) ^ p := by
    rw [Real.mul_rpow hn hd]
    apply (div_eq_iff hpos.ne').2
    rw [← he]
    ring
  rw [hval, ← Real.rpow_mul (mul_nonneg hn hd), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- The normalized Cauchy quotient has quantitative error on every set a
positive distance from the evaluation point. -/
theorem cauchy_quotient_error (U : ℂ → ℂ) (z w : ℂ) (t M d : ℝ)
    (ht : 0 < t) (hd : 0 < d) (hz : t ≤ ‖U z‖)
    (hw : d ≤ ‖z - w‖) (hM : ‖U w‖ ≤ M) :
    ‖(z - w)⁻¹ - (1 - U w / U z) / (z - w)‖ ≤ M / (t * d) := by
  have hz' : U z ≠ 0 := norm_pos_iff.mp (ht.trans_le hz)
  have hw' : z - w ≠ 0 := norm_pos_iff.mp (hd.trans_le hw)
  have h : (z - w)⁻¹ - (1 - U w / U z) / (z - w) = U w / (U z * (z - w)) := by
    field_simp
    ring
  rw [h, norm_div, norm_mul]
  have hb : t * d ≤ ‖U z‖ * ‖z - w‖ := mul_le_mul hz hw hd.le (norm_nonneg _)
  exact (div_le_div_of_nonneg_right hM (by positivity)).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans hM) (mul_pos ht hd) hb)

/-- A spectral density bound transfers to every finite covariance energy once
the Fourier-polynomial representation and its Parseval identity are available. -/
theorem covariance_energy_bounds {I : Type*} [MeasurableSpace I]
    (μ : Measure I) (f q : I → ℝ) (m M : ℝ)
    (hfq : Integrable (fun x => f x * q x) μ) (hq : Integrable q μ)
    (hlo : ∀ x, m ≤ f x) (hhi : ∀ x, f x ≤ M) (hn : ∀ x, 0 ≤ q x) :
    m * (∫ x, q x ∂μ) ≤ (∫ x, f x * q x ∂μ) ∧
      (∫ x, f x * q x ∂μ) ≤ M * (∫ x, q x ∂μ) := by
  simp only [← integral_const_mul]
  exact ⟨integral_mono (hq.const_mul _) hfq (fun x => mul_le_mul_of_nonneg_right (hlo x) (hn x)),
    integral_mono hfq (hq.const_mul _) (fun x => mul_le_mul_of_nonneg_right (hhi x) (hn x))⟩

/-- A coordinatewise error bound controls the Euclidean error of the covariance vector. -/
theorem euclidean_error_of_entry_bound {I : Type*} [Fintype I]
    (x : EuclideanSpace ℝ I) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ i, |x i| ≤ e) :
    ‖x‖ ≤ Real.sqrt (Fintype.card I : ℝ) * e := by
  have h₀ : (‖x‖ : ℝ) ^ 2 ≤ (Fintype.card I : ℝ) * e ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : I, e ^ 2 := Finset.sum_le_sum fun i _ => by
        nlinarith only [sq_abs (x i), mul_le_mul (hx i) (hx i) (abs_nonneg _) he]
      _ = _ := by simp
  have hcard : 0 ≤ (Fintype.card I : ℝ) := by positivity
  have hsq := Real.sq_sqrt hcard
  have hnonneg : 0 ≤ Real.sqrt (Fintype.card I : ℝ) * e := by positivity
  apply nonneg_le_nonneg_of_sq_le_sq hnonneg
  have hh : (Real.sqrt (Fintype.card I : ℝ) * e) ^ 2 =
      (Fintype.card I : ℝ) * e ^ 2 := by rw [mul_pow, hsq]
  simpa only [pow_two] using h₀.trans_eq hh.symm

/-- Every entry of a covariance-section perturbation may depend on the same
record. A uniform entry bound controls its Euclidean operator norm. -/
theorem matrix_operator_error_of_entry_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (e : ℝ) (he : 0 ≤ e) (h : ∀ i j, |A i j| ≤ e) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ (Fintype.card I : ℝ) * e := by
  let c := Real.sqrt (Fintype.card I : ℝ)
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcs : c ^ 2 = (Fintype.card I : ℝ) := Real.sq_sqrt (by positivity)
  apply L.opNorm_le_bound (by positivity)
  intro x
  have hrow (i : I) : |(L x) i| ≤ c * e * ‖x‖ := by
    let r : EuclideanSpace ℝ I := WithLp.toLp 2 (A i)
    have hr : ‖r‖ ≤ c * e := euclidean_error_of_entry_bound r e he (h i)
    have hval : (L x) i = ⟪r, x⟫_ℝ := by
      change (A *ᵥ x.ofLp) i = _
      simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, r, mul_comm]
    rw [hval, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  calc
    ‖L x‖ ≤ c * (c * e * ‖x‖) := euclidean_error_of_entry_bound _ _ (by positivity) hrow
    _ = (Fintype.card I : ℝ) * e * ‖x‖ := by rw [← hcs]; ring

/-- The stable autoregression gives a uniform spectral interval.  The
normalization is the covariance symbol, which is (2\pi) times the density. -/
theorem stable_price_symbol_interval (P : ℂ) (m σ : ℝ)
    (hm : 0 < m) (hP : ‖P‖ ≤ 1 - m) (hσ : 0 ≤ σ) :
    σ / 4 ≤ σ / ‖(1 : ℂ) - P‖ ^ 2 ∧ σ / ‖(1 : ℂ) - P‖ ^ 2 ≤ σ / m ^ 2 := by
  have hlo : m ≤ ‖(1 : ℂ) - P‖ := by
    have h := norm_sub_norm_le (1 : ℂ) P
    rw [norm_one] at h
    linarith
  have hhi : ‖(1 : ℂ) - P‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) P
    rw [norm_one] at h
    linarith
  have hn : 0 < ‖(1 : ℂ) - P‖ := hm.trans_le hlo
  refine ⟨div_le_div_of_nonneg_left hσ (by positivity) ?_,
    div_le_div_of_nonneg_left hσ (by positivity) ?_⟩
  · nlinarith only [mul_le_mul hhi hhi hn.le (by norm_num : (0 : ℝ) ≤ 2)]
  · nlinarith only [mul_le_mul hlo hlo hm.le hn.le]

/-- The lag-window event controls both the empirical Gram matrix and the
empirical right-hand side in the finite Yule--Walker system. -/
theorem finite_yule_walker_from_entry_errors {I : Type*} [Fintype I] [DecidableEq I]
    (A Ahat : Matrix I I ℝ) (φ φhat c chat tail : EuclideanSpace ℝ I)
    (m e : ℝ) (he : 0 ≤ e) (hm : (Fintype.card I : ℝ) * e < m)
    (hA : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, x⟫_ℝ)
    (hentry : ∀ i j, |Ahat i j - A i j| ≤ e)
    (hc : ∀ i, |chat i - c i| ≤ e)
    (htrue : c = Matrix.toEuclideanCLM (𝕜 := ℝ) A φ + tail)
    (hest : Matrix.toEuclideanCLM (𝕜 := ℝ) Ahat φhat = chat) :
    ‖φhat - φ‖ ≤
      (Real.sqrt (Fintype.card I : ℝ) * e + (Fintype.card I : ℝ) * e * ‖φ‖ + ‖tail‖) /
        (m - (Fintype.card I : ℝ) * e) := by
  have hg := matrix_operator_error_of_entry_bound (Ahat - A) e he hentry
  rw [map_sub] at hg
  exact yule_walker_error_bound _ _ φ φhat c chat tail m _ _ hm hA hg
    (euclidean_error_of_entry_bound (chat - c) e he hc) htrue hest

/-- Fermat's condition for an interior monitoring-response minimizer with
normal shift (k d^p), applicable to the checked one- and two-sided premiums. -/
theorem monitoring_interior_first_order
    (power : ℝ → ℝ) (d δ k p L c g : ℝ) (hd : 0 < d)
    (hpower : HasDerivAt power g (k * d ^ p))
    (hmin : IsLocalMin (fun y : ℝ => L * power (k * y ^ p) + c * (δ - y) ^ 2) d) :
    L * g * k * p * d ^ (p - 1) = 2 * c * (δ - d) := by
  have hshift : HasDerivAt (fun y : ℝ => k * y ^ p) (k * (p * d ^ (p - 1))) d := by
    simpa only [id_eq, one_mul] using
      (((hasDerivAt_id d).rpow_const (p := p) (Or.inl hd.ne')).const_mul k)
  have hcost : HasDerivAt (fun y : ℝ => c * (δ - y) ^ 2) (c * (2 * (δ - d) * (-1))) d := by
    simpa only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply] using
      ((((hasDerivAt_id d).const_sub δ).pow 2).const_mul c)
  have hder : HasDerivAt (fun y : ℝ => L * power (k * y ^ p) + c * (δ - y) ^ 2)
      (L * (g * (k * (p * d ^ (p - 1)))) + c * (2 * (δ - d) * (-1))) d :=
    (((hpower.comp d hshift).const_mul L).add hcost)
  have he := hmin.hasDerivAt_eq_zero hder
  linarith only [show L * (g * (k * (p * d ^ (p - 1)))) + c * (2 * (δ - d) * (-1)) =
      L * g * k * p * d ^ (p - 1) - 2 * c * (δ - d) by ring, he]

end Paper1Revision26
