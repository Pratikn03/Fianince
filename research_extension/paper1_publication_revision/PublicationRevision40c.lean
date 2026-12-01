import PublicationRevision40b

/-!
# Revision 40c: the stationary Gaussian pricing-error record

For a causal autoregression `x_t = ∑ φ_j x_{t-1-j} + e_t` with absolutely summable
taps of total size at most `1 - m` and causal impulse response `ψ`, the
stationary record has covariance `innovationCovariance ψ σ`. This file derives
from the causal recursion:

* the spectral floor `σ/4` and ceiling `σ/m²` of the symbol `σ|H|²`;
* positive definiteness and the operator bound `‖Γ_n‖ ≤ σ/m²` of every finite
  covariance section, and the uniform bound `|γ_k| ≤ σ/m²` on every lag;
* absolute (hence square) summability of the covariance sequence;
* the population Yule–Walker identity with an explicit tail in terms of the
  omitted tap mass `∑_{j ≥ l} |φ_j|`;

and combines them with Revision 40b into the finite-sample confidence statement
for the least-squares autoregression on the record.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Matrix NNReal ENNReal MatrixOrder InnerProductSpace

namespace Paper1Revision40c

open Paper1Revision30 Paper1Revision31 Paper1Revision33 Paper1Revision40a Paper1Revision40b

section Margins

open scoped Matrix.Norms.L2Operator

/-- **Spectral margins of the pricing-error record.** The causal recursion with
tap mass at most `1 - m` puts the symbol in `[σ/4, σ/m²]`. Every finite
covariance section is then positive definite with operator norm at most
`σ/m²`, every lag covariance is bounded by `σ/m²`, the covariance sequence is
absolutely summable, and every finite Toeplitz Gram matrix has floor `σ/4`. -/
theorem causal_error_section_margins (φ ψ : ℕ → ℝ) (n l : ℕ) (m σ : ℝ)
    (hm : 0 < m) (hσ : 0 < σ)
    (hφ : Summable fun j => ‖φ j‖) (hψ : Summable fun j => ‖ψ j‖)
    (hbudget : (∑' j, ‖φ j‖) ≤ 1-m) (hψ0 : ψ 0=1)
    (hrec : ∀ k, ψ (k+1) = ∑ j ∈ Finset.range (k+1), φ j*ψ (k-j)) :
    let γ := innovationCovariance ψ σ
    let S := Paper1Revision27.covarianceSection n γ
    S.PosDef ∧ ‖S‖ ≤ σ/m^2 ∧ (∀ k, |γ k| ≤ σ/m^2) ∧
    Summable (fun k => ‖γ k‖) ∧ Summable (fun k => (γ k)^2) ∧ (∀ k, γ (-k) = γ k) ∧
    (∀ x, (σ/4)*‖x‖^2 ≤ ⟪Matrix.toEuclideanCLM (𝕜 := ℝ)
      (lagGram l (fun k : ℕ => γ k)) x,x⟫_ℝ) := by
  intro γ S
  have : Fact ((0:ℝ) < 1) := ⟨zero_lt_one⟩
  let P := fun x : AddCircle (1:ℝ) => ∑' j : ℕ, (φ j : ℂ)*(fourier 1 x)^(j+1)
  have hpower (x : AddCircle (1:ℝ)) (j : ℕ) : fourier (j : ℤ) x = (fourier 1 x)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.cast_succ, fourier_add, ih,pow_succ]
  have hw (x : AddCircle (1:ℝ)) : ‖fourier 1 x‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
  have hP (x : AddCircle (1:ℝ)) : ‖P x‖ ≤ 1-m :=
    (causal_transfer_identity φ ψ (fourier 1 x) (hw x) hφ hψ hψ0 hrec).2.trans hbudget
  have hH (x : AddCircle (1:ℝ)) :
      (1-P x)*(∑' j : ℕ, (ψ j : ℂ)*fourier (j : ℤ) x)=1 := by
    simp_rw [hpower]
    exact (causal_transfer_identity φ ψ (fourier 1 x) (hw x) hφ hψ hψ0 hrec).1
  let a : C(AddCircle (1:ℝ), ℝ) := ⟨fun x => (covarianceFourier 1 γ x).re,
    Complex.continuous_re.comp (covarianceFourier 1 γ).continuous⟩
  have ha (x : AddCircle (1:ℝ)) : covarianceFourier 1 γ x = (a x : ℂ) := by
    change _ = ((covarianceFourier 1 γ x).re : ℂ)
    rw [innovation_covariance_fourier ψ σ hψ, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hb (x : AddCircle (1:ℝ)) : a x ∈ Icc (σ/4) (σ/m^2) := by
    change (covarianceFourier 1 γ x).re ∈ _
    rw [innovation_covariance_fourier ψ σ hψ, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    let H := ∑' j : ℕ, (ψ j : ℂ)*fourier (j : ℤ) x
    change σ*‖H‖^2 ∈ _
    have hnorm := congrArg norm (hH x)
    rw [norm_mul,norm_one] at hnorm
    change ‖1-P x‖*‖H‖ = 1 at hnorm
    have hlo : m ≤ ‖1-P x‖ := by
      have hh := norm_sub_norm_le (1:ℂ) (P x)
      rw [norm_one] at hh
      linarith [hP x]
    have hhi : ‖1-P x‖ ≤ 2 := by
      have hh := norm_sub_le (1:ℂ) (P x)
      rw [norm_one] at hh
      linarith [hP x]
    have hL : 1/2 ≤ ‖H‖ := by
      have hh := mul_le_mul_of_nonneg_right hhi (norm_nonneg H)
      rw [hnorm] at hh
      linarith
    have hU : ‖H‖ ≤ 1/m := by
      apply (le_div_iff₀ hm).2
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hlo (norm_nonneg H)).trans_eq hnorm
    constructor
    · have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hL 2
      nlinarith only [mul_le_mul_of_nonneg_left hh hσ.le]
    · have hh := pow_le_pow_left₀ (norm_nonneg H) hU 2
      rw [div_pow,one_pow] at hh
      simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hh hσ.le
  have hsum := innovation_covariance_summable ψ σ hψ
  have heven := innovation_covariance_even ψ σ hψ
  have hSh : S.IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    change γ ((j.val : ℤ)-i.val) = γ ((i.val : ℤ)-j.val)
    rw [← neg_sub]
    exact heven _
  have heig (i : Fin n) := covariance_eigenvalues_in_symbol_band γ hsum a ha (σ/4) (σ/m^2) hb hSh i
  have hγb (k : ℤ) : |γ k| ≤ σ/m^2 := by
    have hc := covariance_fourier_coefficient (T := 1) γ hsum k
    have hbound : ∀ x, ‖fourier (-k) x * covarianceFourier 1 γ x‖ ≤ σ/m^2 := by
      intro x
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, ha x, Complex.norm_real,
        Real.norm_of_nonneg ((by positivity : (0:ℝ) ≤ σ/4).trans (hb x).1)]
      exact (hb x).2
    have h := norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle (T := 1))
      (Filter.Eventually.of_forall hbound)
    rw [hc, Complex.norm_real, Real.norm_eq_abs] at h
    simpa using h
  refine ⟨hSh.posDef_iff_eigenvalues_pos.mpr (fun i => (by positivity : (0:ℝ) < σ/4).trans_le
    (heig i).1), ?_, hγb, hsum, ?_, heven, ?_⟩
  · have hspec := hSh.spectral_theorem
    rw [hspec,Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id]
    exact (Real.norm_of_nonneg ((by positivity : (0:ℝ) ≤ σ/4).trans (heig i).1)).trans_le
      (heig i).2
  · refine (hsum.mul_left (σ/m^2)).of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
    rw [pow_two, Real.norm_eq_abs]
    have := abs_nonneg (γ k)
    calc γ k * γ k ≤ |γ k| * |γ k| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ σ/m^2 * |γ k| := mul_le_mul_of_nonneg_right (hγb k) this
  · exact population_lag_gram_lower_band 1 l γ a (σ/4) (σ/m^2) hsum heven ha hb

end Margins

/-- Population Yule–Walker equations with the tail written through the omitted
tap mass. The taps need only be absolutely summable. -/
theorem yule_walker_tail_of_summable (l : ℕ) (γ : ℤ → ℝ) (φ : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hγ : ∀ k, |γ k| ≤ C) (hφ : Summable fun j => ‖φ j‖)
    (heven : ∀ k, γ (-k) = γ k)
    (hrec : ∀ i : Fin l, γ ((i.val : ℤ)+1) = ∑' j : ℕ, φ j*γ ((i.val : ℤ)-j)) :
    let taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun i => φ i.val)
    let tail : EuclideanSpace ℝ (Fin l) :=
      WithLp.toLp 2 (fun i => ∑' j : ℕ, φ (l+j)*γ ((i.val : ℤ)-(l+j : ℕ)))
    lagVector l (fun k => γ (k : ℤ)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l (fun k => γ (k : ℤ))) taps+tail ∧
      ‖tail‖ ≤ Real.sqrt l*(C*∑' j, ‖φ (l+j)‖) := by
  intro taps tail
  have hs (i : ℤ) : Summable (fun j : ℕ => φ j*γ (i-j)) :=
    (hφ.mul_right C).of_norm_bounded (fun j => by
      rw [norm_mul, Real.norm_eq_abs (γ _)]
      exact mul_le_mul_of_nonneg_left (hγ _) (norm_nonneg _))
  have hφl : Summable fun j => ‖φ (l+j)‖ := by
    simpa only [add_comm l] using (summable_nat_add_iff l).2 hφ
  constructor
  · ext i
    change γ ((i.val+1 : ℕ) : ℤ) =
      (lagGram l (fun k => γ (k : ℤ))*ᵥ (fun j => φ j.val)) i +
        ∑' j : ℕ, φ (l+j)*γ ((i.val : ℤ)-(l+j : ℕ))
    rw [Nat.cast_add, Nat.cast_one, hrec i, ← (hs (i.val : ℤ)).sum_add_tsum_nat_add l]
    congr 1
    simp only [Matrix.mulVec, dotProduct, lagGram]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => γ ((max i.val j-min i.val j : ℕ) : ℤ)*φ j)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : j ≤ i.val
    · rw [max_eq_left hij,min_eq_right hij,Nat.cast_sub hij,mul_comm]
    · have hji := (lt_of_not_ge hij).le
      rw [max_eq_right hji,min_eq_left hji,Nat.cast_sub hji,mul_comm]
      congr 1
      rw [← heven ((j : ℤ)-i.val)]
      congr 1
      ring
    all_goals simp only [Nat.add_comm]
  · have hcap : 0 ≤ C*∑' j, ‖φ (l+j)‖ := mul_nonneg hC (tsum_nonneg fun _ => norm_nonneg _)
    have ht (i : Fin l) : |tail i| ≤ C*∑' j, ‖φ (l+j)‖ := by
      have hb (j : ℕ) : ‖φ (l+j)*γ ((i.val : ℤ)-(l+j : ℕ))‖ ≤ C*‖φ (l+j)‖ := by
        rw [norm_mul, Real.norm_eq_abs (γ _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hγ _) (norm_nonneg _)
      have hsum := hφl.mul_left C
      have hc := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
      change |∑' j : ℕ, φ (l+j)*γ ((i.val : ℤ)-(l+j : ℕ))| ≤ _
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hc).trans ((hc.tsum_le_tsum hb hsum).trans_eq ?_)
      rw [tsum_mul_left]
    apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) hcap)
    rw [← pow_two, ← pow_two, EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _ : Fin l, (C*∑' j, ‖φ (l+j)‖)^2 := Finset.sum_le_sum fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ht i) 2
      _ = _ := by simp

/-- **Least-squares taps from one stationary pricing-error record.** For the
stationary Gaussian record of a causal autoregression with tap mass at most
`1 - m`, the least-squares coefficients on `l` own lags from a record of length
`n` (`T = n - l` regression rows) satisfy, except with probability at most
`128 l²/(m⁴T) + 8 l σ²/(m⁴ T u²)`,
`‖φ̂ - φ_{0:l}‖ ≤ 8 (u + √l (σ/m²) ∑_{j≥l}|φ_j|)/σ`.
The innovation variance `σ` cancels once `u` is taken proportional to `σ/m²`
(see `causal_ols_tap_rate`). -/
theorem causal_ols_tap_confidence (n l : ℕ) (hln : l < n) (φ ψ : ℕ → ℝ)
    (ρ m σ u : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hm : 0 < m) (hσ : 0 < σ) (hu : 0 < u)
    (hφ : Summable fun j => ‖φ j‖) (hbudget : (∑' j, ‖φ j‖) ≤ 1-m)
    (hψ : ∀ j, |ψ j| ≤ ρ^j) (hψ0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k+1) = ∑ j ∈ Finset.range (k+1), φ j*ψ (k-j)) :
    let taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => φ j.val)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ ((olsGram n l y).PosDef ∧
        ‖olsFit n l y - taps‖ ≤ 8*(u+Real.sqrt l*((σ/m^2)*∑' j, ‖φ (l+j)‖))/σ)} ≤
      128*(l:ℝ)^2*(σ/m^2)^2/(σ^2*((n-l : ℕ) : ℝ)) +
        8*(l:ℝ)*(σ/m^2)^2/(((n-l : ℕ) : ℝ)*u^2) := by
  intro taps
  have hψs : Summable (fun j => ‖ψ j‖) :=
    (summable_geometric_of_lt_one hρ hρ1).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => hψ j)
  have hψb (j : ℕ) : ‖ψ j‖ ≤ 1 := (hψ j).trans (pow_le_one₀ hρ hρ1.le)
  obtain ⟨hPD, hK, hγb, _, _, heven, hG⟩ :=
    causal_error_section_margins φ ψ n l m σ hm hσ hφ hψs hbudget hψ0 hrec
  let γ := innovationCovariance ψ σ
  have hY (i : Fin l) : γ ((i.val : ℤ)+1) = ∑' j : ℕ, φ j*γ ((i.val : ℤ)-j) :=
    innovation_covariance_ar_equation φ ψ σ hφ hψs hψb hrec i.val
  obtain ⟨htrue, htail⟩ := yule_walker_tail_of_summable l γ φ (σ/m^2) (by positivity)
    hγb hφ heven hY
  have hφ1 : ∑ j : Fin l, |taps j| ≤ 1 := by
    have h1 : ∑ j : Fin l, |taps j| = ∑ j ∈ Finset.range l, ‖φ j‖ := by
      simp only [taps, Real.norm_eq_abs]
      exact Fin.sum_univ_eq_sum_range (fun j => |φ j|) l
    rw [h1]
    exact (hφ.sum_le_tsum _ (fun _ _ => norm_nonneg _)).trans (by linarith)
  have h := ols_tap_confidence n l hln γ heven taps _ σ (σ/m^2) u hσ hu hPD.posSemidef hK hG
    htrue hφ1
  refine (measureReal_mono ?_).trans h
  intro y hy hgood
  apply hy
  refine ⟨hgood.1, hgood.2.trans ?_⟩
  apply div_le_div_of_nonneg_right _ hσ.le
  have := htail
  linarith

/-- **The tap rate with the variance cancelled (Theorem 6.2 and Step 1 of
Theorem 7.3(iv)).** With failure level `β` for the score and a record long
enough that `T ≥ 128 l²/(m⁴β)`, the least-squares taps are within
`8√l (2√2/(m²√(Tβ)) + ρ_l/m²)` of the true taps except with probability `2β`,
where `ρ_l = ∑_{j ≥ l}|φ_j|`. The innovation variance does not enter. -/
theorem causal_ols_tap_rate (n l : ℕ) (hl : 0 < l) (hln : l < n) (φ ψ : ℕ → ℝ)
    (ρ m σ β : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hm : 0 < m) (hσ : 0 < σ) (hβ : 0 < β)
    (hφ : Summable fun j => ‖φ j‖) (hbudget : (∑' j, ‖φ j‖) ≤ 1-m)
    (hψ : ∀ j, |ψ j| ≤ ρ^j) (hψ0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k+1) = ∑ j ∈ Finset.range (k+1), φ j*ψ (k-j))
    (hT : 128*(l:ℝ)^2/(m^4*β) ≤ ((n-l : ℕ) : ℝ)) :
    let taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => φ j.val)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ ((olsGram n l y).PosDef ∧
        ‖olsFit n l y - taps‖ ≤ 8*Real.sqrt l*(2*Real.sqrt 2/(m^2*Real.sqrt (((n-l : ℕ) : ℝ)*β)) +
          (∑' j, ‖φ (l+j)‖)/m^2))} ≤ 2*β := by
  intro taps
  let T : ℝ := ((n-l : ℕ) : ℝ)
  have hT0 : 0 < T := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hln)
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl
  let u := (σ/m^2)*Real.sqrt (8*l/(T*β))
  have hu : 0 < u := by positivity
  have h := causal_ols_tap_confidence n l hln φ ψ ρ m σ u hρ hρ1 hm hσ hu hφ hbudget hψ hψ0 hrec
  have hfirst : 128*(l:ℝ)^2*(σ/m^2)^2/(σ^2*T) ≤ β := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (by positivity : (0:ℝ) < m^4*β)).1 hT
    have h2 : 128*(l:ℝ)^2*(σ/m^2)^2 = (128*(l:ℝ)^2)*(σ^2/m^4) := by
      rw [div_pow, ← pow_mul]
    rw [h2]
    have h3 : β*(σ^2*T) = (T*(m^4*β))*(σ^2/m^4) := by
      field_simp
    rw [h3]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsecond : 8*(l:ℝ)*(σ/m^2)^2/(T*u^2) = β := by
    have hu2 : u^2 = (σ/m^2)^2*(8*l/(T*β)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [hu2]
    field_simp
  refine (measureReal_mono ?_).trans (h.trans (by rw [hsecond]; linarith))
  intro y hy hgood
  apply hy
  refine ⟨hgood.1, hgood.2.trans (le_of_eq ?_)⟩
  have hs : Real.sqrt (8*l/(T*β)) = 2*Real.sqrt 2*Real.sqrt l/Real.sqrt (T*β) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul' _ (by positivity : (0:ℝ) ≤ l),
      show (8:ℝ) = 2^2*2 by norm_num, Real.sqrt_mul' _ (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  change 8*((σ/m^2)*Real.sqrt (8*l/(T*β))+Real.sqrt l*((σ/m^2)*∑' j, ‖φ (l+j)‖))/σ =
    8*Real.sqrt l*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β)) + (∑' j, ‖φ (l+j)‖)/m^2)
  rw [hs]
  have hTb : 0 < Real.sqrt (T*β) := Real.sqrt_pos.2 (by positivity)
  field_simp

end Paper1Revision40c
