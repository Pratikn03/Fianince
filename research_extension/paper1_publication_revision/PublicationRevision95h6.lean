import PublicationRevision40
import PublicationRevision95h4
import PublicationRevision95h5

/-!
# Paper 1, Revision 95H, part 6: events of one Gaussian record

* `sieve`: the number of lags, the largest `l` with `l^10 ≤ n`; `sieve_facts`, `geom_poly`: what is used about it.
* `record_ref`: the sample covariances of a Gaussian record have mean absolute errors of order `T^{-1/2}` plus the
  omitted tail.
* `fit_events`: on one record of a stationary autoregression, with probability at least `1 - 4β`, the least-squares fit
  is close in the Euclidean norm, and one linear functional of it is close at the rate `T^{-1/2}`, without a factor for
  the lags.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Matrix NNReal ENNReal MatrixOrder InnerProductSpace

namespace Paper1Revision95H

open Paper1Revision40a Paper1Revision40b Paper1Revision40c Paper1Revision30 Paper1Revision31 Paper1Revision33

section Sieve

/-- The number of lags used with `n` observations. -/
def sieve (n : ℕ) : ℕ := Nat.findGreatest (fun l => l^10 ≤ n) n

theorem sieve_facts {n : ℕ} (hn : 2 ≤ n) : 1 ≤ sieve n ∧ sieve n < n ∧ (n:ℝ)/2 ≤ ((n-sieve n : ℕ):ℝ) ∧
    Real.sqrt n ≤ ((sieve n:ℝ)+1)^5 ∧ ((sieve n:ℝ)+1)^5 ≤ 32*Real.sqrt n := by
  set l := sieve n with hl
  have h1 : 1 ≤ l := Nat.le_findGreatest (by omega) (by simpa using by omega)
  have h2 : l^10 ≤ n := Nat.findGreatest_spec (P := fun l => l^10 ≤ n) (m := 1) (by omega) (by simpa using by omega)
  have h3 : n < (l+1)^10 := by
    by_contra hcon
    rw [not_lt] at hcon
    have h4 : l+1 ≤ n := le_trans (Nat.le_self_pow (by norm_num) (l+1)) hcon
    exact absurd hcon (Nat.findGreatest_is_greatest (P := fun l => l^10 ≤ n) (Nat.lt_succ_self _) h4)
  have h5 : 2*l ≤ n := by
    rcases Nat.lt_or_ge l 2 with h | h
    · omega
    · have : 2^9 ≤ l^9 := Nat.pow_le_pow_left h 9
      have h6 : l^10 = l^9*l := pow_succ l 9
      nlinarith
  refine ⟨h1, by omega, ?_, ?_, ?_⟩
  · have : n ≤ 2*(n-l) := by omega
    have h6 : (n:ℝ) ≤ 2*((n-l : ℕ):ℝ) := by exact_mod_cast this
    linarith
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : (n:ℝ) ≤ ((l:ℝ)+1)^10 := by exact_mod_cast h3.le
    calc (n:ℝ) ≤ ((l:ℝ)+1)^10 := this
      _ = _ := by ring
  · have h6 : (l:ℝ)^5 ≤ Real.sqrt n := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [← pow_mul]; exact_mod_cast h2
    have h7 : (1:ℝ) ≤ l := by exact_mod_cast h1
    calc ((l:ℝ)+1)^5 ≤ (2*(l:ℝ))^5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
      _ = 32*(l:ℝ)^5 := by ring
      _ ≤ _ := by linarith

theorem sieve_large (N : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, N ≤ sieve n :=
  ⟨N^10+N, fun _ hn => Nat.le_findGreatest (by omega) (show N^10 ≤ _ by omega)⟩

/-- A geometric sequence beats a polynomial. -/
theorem geom_poly {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (k : ℕ) : ∃ c > 0, ∀ l : ℕ, q^l*((l:ℝ)+1)^k ≤ c := by
  set p := max q (1/2) with hp
  have hp0 : 0 < p := lt_max_of_lt_right (by norm_num)
  have hp1 : p < 1 := max_lt h1 (by norm_num)
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rwa [abs_of_pos hp0] : |p| < 1)
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  have hB' (n : ℕ) : (n:ℝ)^k*p^n ≤ B := hB ⟨n, rfl⟩
  refine ⟨|B|/p+1, by positivity, fun l => ?_⟩
  have h2 := hB' (l+1)
  push_cast at h2
  have h3 : p^l*((l:ℝ)+1)^k ≤ |B|/p := by
    rw [le_div_iff₀ hp0]
    calc p^l*((l:ℝ)+1)^k*p = ((l:ℝ)+1)^k*p^(l+1) := by rw [pow_succ]; ring
      _ ≤ |B| := h2.trans (le_abs_self B)
  calc q^l*((l:ℝ)+1)^k ≤ p^l*((l:ℝ)+1)^k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (le_max_left _ _) l) (by positivity)
    _ ≤ _ := by linarith

end Sieve

section Record

open scoped Matrix.Norms.L2Operator

theorem windowProduct_measurable (n l : ℕ) (s s' : Fin (l+1)) : Measurable (windowProduct n l s s') := by
  unfold windowProduct; fun_prop

theorem sampleCov_measurable (n l k : ℕ) : Measurable fun y : Fin n → ℝ => sampleCov n l y k := by
  by_cases hk : k < l+1
  · have e : (fun y : Fin n → ℝ => sampleCov n l y k) = windowProduct n l 0 ⟨k, hk⟩ := by
      funext y; unfold sampleCov; rw [dite_eq_left hk]
    rw [e]; exact windowProduct_measurable n l _ _
  · have e : (fun y : Fin n → ℝ => sampleCov n l y k) = fun _ => 0 := by
      funext y; unfold sampleCov; rw [dite_eq_right hk]
    rw [e]; exact measurable_const

/-- A record law whose covariance matrix is positive semidefinite with norm at most `K`. -/
theorem record_ref {n l : ℕ} (hln : l < n) {γ : ℤ → ℝ} (heven : ∀ k, γ (-k) = γ k) {K Γ ρ : ℝ} (hK0 : 0 ≤ K)
    (hS : (Paper1Revision27.covarianceSection n γ).PosSemidef) (hK : ‖Paper1Revision27.covarianceSection n γ‖ ≤ K)
    (hΓ : 0 ≤ Γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hdecay : ∀ k : ℕ, |γ k| ≤ Γ*ρ^k) (k : ℕ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => sampleCov n l y k-γ k)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Paper1Revision27.covarianceSection n γ)) ∧
    ∫ y, |sampleCov n l y k-γ k|
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Paper1Revision27.covarianceSection n γ)) ≤
        Real.sqrt (2*K^2/((n-l : ℕ) : ℝ))+Γ*ρ^l := by
  set Q := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Paper1Revision27.covarianceSection n γ)
  have hT : 0 < ((n-l : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hln)
  have _ := hK0
  rcases Nat.lt_or_ge l k with h | h
  · have e (y : EuclideanSpace ℝ (Fin n)) : sampleCov n l y k-γ k = -γ k := by
      unfold sampleCov; rw [dite_eq_right (by omega)]; ring
    simp only [e]
    refine ⟨integrable_const _, ?_⟩
    rw [integral_const, probReal_univ, one_smul, abs_neg]
    have h1 : Γ*ρ^k ≤ Γ*ρ^l := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 h.le) hΓ
    linarith [hdecay k, Real.sqrt_nonneg (2*K^2/((n-l : ℕ) : ℝ))]
  · obtain ⟨h1, h2⟩ := sampleCov_error hln heven hS hK k h
    have hmeas : Measurable fun y : EuclideanSpace ℝ (Fin n) => sampleCov n l y k-γ k := by
      have h3 := (sampleCov_measurable n l k).comp (WithLp.measurable_ofLp (X := Fin n → ℝ) (p := 2))
      exact h3.sub_const _
    have hm : MemLp (fun y : EuclideanSpace ℝ (Fin n) => sampleCov n l y k-γ k) 2 Q :=
      (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr h1
    refine ⟨hm.integrable one_le_two, ?_⟩
    have h3 := Paper1Revision95B.abs_le_sqrt hm
    refine h3.trans ((Real.sqrt_le_sqrt h2).trans ?_)
    linarith [mul_nonneg hΓ (pow_nonneg hρ0 l)]

/-- The tail sum of the autoregression beyond lag `l`, and the radius of the least-squares fit. -/
noncomputable def fitRadius (m β τ : ℝ) (T l : ℕ) : ℝ := 8*Real.sqrt l*(2*Real.sqrt 2/(m^2*Real.sqrt ((T:ℝ)*β))+τ/m^2)

/-- **Events of one record.** `c` is a fixed vector with `‖c‖ ≤ A`. -/
theorem fit_events (n l : ℕ) (hl : 0 < l) (hln : l < n) (φ ψ : ℕ → ℝ) (ρ m σ β A : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hm : 0 < m)
    (hσ : 0 < σ) (hβ : 0 < β) (hφ : Summable fun j => ‖φ j‖) (hbudget : (∑' j, ‖φ j‖) ≤ 1-m)
    (hψ : ∀ j, |ψ j| ≤ ρ^j) (hψ0 : ψ 0 = 1) (hrec : ∀ k, ψ (k+1) = ∑ j ∈ Finset.range (k+1), φ j*ψ (k-j))
    (hT : 128*(l:ℝ)^2/(m^4*β) ≤ ((n-l : ℕ) : ℝ)) (c : EuclideanSpace ℝ (Fin l)) (hc : ‖c‖ ≤ A) :
    let taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => φ j.val)
    let τ := ∑' j, ‖φ (l+j)‖
    let E := fitRadius m β τ (n-l) l
    let T : ℝ := ((n-l : ℕ) : ℝ)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ ((olsGram n l y).PosDef ∧ ‖olsFit n l y-taps‖ ≤ E ∧ |⟪c, olsFit n l y-taps⟫_ℝ| ≤
        4*A/m^2*(Real.sqrt (8/(T*β))+Real.sqrt l*τ+Real.sqrt (2*(l:ℝ)^2/(T*β))*E))} ≤ 4*β := by
  intro taps τ E T
  have hT0 : 0 < T := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hln)
  have hψs : Summable (fun j => ‖ψ j‖) :=
    (summable_geometric_of_lt_one hρ hρ1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hψ j)
  have hψb (j : ℕ) : ‖ψ j‖ ≤ 1 := (hψ j).trans (pow_le_one₀ hρ hρ1.le)
  obtain ⟨hPD, hK, hγb, _, _, heven, hG⟩ := causal_error_section_margins φ ψ n l m σ hm hσ hφ hψs hbudget hψ0 hrec
  set γ := innovationCovariance ψ σ with hγ
  set Q := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (Paper1Revision27.covarianceSection n γ)
  set K := σ/m^2 with hKd
  have hK0 : 0 < K := by positivity
  have hY (i : Fin l) : γ ((i.val : ℤ)+1) = ∑' j : ℕ, φ j*γ ((i.val : ℤ)-j) :=
    innovation_covariance_ar_equation φ ψ σ hφ hψs hψb hrec i.val
  obtain ⟨htrue, htail⟩ := yule_walker_tail_of_summable l γ φ K hK0.le hγb hφ heven hY
  set tail : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun i : Fin l => ∑' j : ℕ, φ (l+j)*γ ((i.val:ℤ)-((l+j : ℕ):ℤ))
  have hφ1 : ∑ j : Fin l, |taps j| ≤ 1 := by
    have h1 : ∑ j : Fin l, |taps j| = ∑ j ∈ Finset.range l, ‖φ j‖ := by
      simp only [taps, Real.norm_eq_abs]
      exact Fin.sum_univ_eq_sum_range (fun j => |φ j|) l
    rw [h1]
    exact (hφ.sum_le_tsum _ (fun _ _ => norm_nonneg _)).trans (by linarith)
  set G := lagGram l (fun k : ℕ => γ k) with hGd
  have hsym : G.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hGd, lagGram, max_comm, min_comm]
  obtain ⟨v, hv, hvn⟩ := dual_vector G hsym (by positivity : 0 < σ/4) hG c
  have hvA : K*‖v‖ ≤ 4*A/m^2 := by
    calc K*‖v‖ ≤ K*(A/(σ/4)) :=
          mul_le_mul_of_nonneg_left (hvn.trans (div_le_div_of_nonneg_right hc (by positivity))) hK0.le
      _ = 4*A/m^2 := by rw [hKd]; field_simp
  -- the three events
  have p1 := causal_ols_tap_rate n l hl hln φ ψ ρ m σ β hρ hρ1 hm hσ hβ hφ hbudget hψ hψ0 hrec hT
  have s2 := score_second_moment hln heven hPD.posSemidef hK taps v tail hφ1 htrue
  have p2 := markov_abs s2.1 (fun _ => sq_nonneg _) hβ s2.2
  have s3 := gram_error hln heven hPD.posSemidef hK
  have p3 := markov_abs s3.1 (fun _ => frobSq_nonneg _) hβ s3.2
  refine real_mono_imp ((union_two (union_two p1 p2) p3).trans_eq (by ring)) fun y hy => ?_
  obtain ⟨⟨⟨y1, y2⟩, y3⟩, y4⟩ := hy
  refine ⟨y1, y2, ?_⟩
  have hfe := functional_error (olsGram n l y) G hsym y1 (olsTarget n l y) taps tail c v hv
  refine hfe.trans ?_
  have hE0 : 0 ≤ E := (norm_nonneg _).trans y2
  have hvn0 := norm_nonneg v
  -- the score
  have t1 : |⟪v, olsTarget n l y-Matrix.toEuclideanCLM (𝕜 := ℝ) (olsGram n l y) taps-tail⟫_ℝ| ≤
      K*‖v‖*Real.sqrt (8/(T*β)) := by
    have t0 := y3.trans_eq (show 8*K^2*‖v‖^2/T/β = (K*‖v‖)^2*(8/(T*β)) by field_simp)
    refine (Real.abs_le_sqrt t0).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have t2 : ‖v‖*‖tail‖ ≤ K*‖v‖*(Real.sqrt l*τ) := by
    calc ‖v‖*‖tail‖ ≤ ‖v‖*(Real.sqrt l*(K*τ)) := mul_le_mul_of_nonneg_left htail hvn0
      _ = _ := by ring
  have t3 : Real.sqrt (frobSq (olsGram n l y-G)) ≤ K*Real.sqrt (2*(l:ℝ)^2/(T*β)) := by
    have t0 := y4.trans_eq (show (l:ℝ)^2*(2*K^2/T)/β = K^2*(2*(l:ℝ)^2/(T*β)) by field_simp)
    refine (Real.sqrt_le_sqrt t0).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0.le]
  have t4 : ‖v‖*(Real.sqrt (frobSq (olsGram n l y-G))*‖olsFit n l y-taps‖) ≤
      K*‖v‖*(Real.sqrt (2*(l:ℝ)^2/(T*β))*E) := by
    calc _ ≤ ‖v‖*(K*Real.sqrt (2*(l:ℝ)^2/(T*β))*E) := mul_le_mul_of_nonneg_left
          (mul_le_mul t3 y2 (norm_nonneg _) (by positivity)) hvn0
      _ = _ := by ring
  have hτ0 : 0 ≤ τ := tsum_nonneg fun _ => norm_nonneg _
  calc _ ≤ K*‖v‖*Real.sqrt (8/(T*β))+K*‖v‖*(Real.sqrt l*τ)+K*‖v‖*(Real.sqrt (2*(l:ℝ)^2/(T*β))*E) :=
        add_le_add (add_le_add t1 t2) t4
    _ = K*‖v‖*(Real.sqrt (8/(T*β))+Real.sqrt l*τ+Real.sqrt (2*(l:ℝ)^2/(T*β))*E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hvA (by positivity)

end Record

end Paper1Revision95H
