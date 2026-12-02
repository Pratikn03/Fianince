import PublicationRevision48c

/-!
# Paper 1: Theorem 6.2 with exponential (instead of Chebyshev) failure probabilities

Revision 40b (`ols_tap_confidence`), 40c (`causal_ols_tap_confidence`, `causal_ols_tap_rate`) and 40
(`passive_record_rate`) control the least-squares autoregression on one stationary Gaussian record by Chebyshev's
inequality. This file redoes the probability step with `gaussian_quadratic_tail` (file 48c), entrywise with a union
bound, and carries the change through the same deterministic steps (copied from those files; only the probability
step and the resulting radius differ).

* `ols_tap_confidence_exp`: if `8 l K (1 + 4ℓ) ≤ σ √T`, the least-squares coefficients are defined and within
  `8(2K(1 + 4ℓ)√l/√T + ‖tail‖)/σ` except with probability `2(l² + l) e^{-ℓ}`;
* `causal_ols_tap_confidence_exp`: the same for the stationary record of a causal autoregression; radius
  `8√l (2(1 + 4ℓ)/(m²√T) + ρ_l/m²)` under `8 l (1 + 4ℓ) ≤ m² √T`;
* `passive_record_rate_exp` — **Theorem 6.2 with exponential failure probability**: for every `ℓ ≥ 0`, with
  `8 L (1 + 4ℓ) ≤ m² √T`, `‖k̂ − k‖ ≤ (8√L/κ)(2(1 + 4ℓ)/(m²√T) + ρ_L/m²)` and `|Ŝ − S| ≤ κ√L ‖k̂ − k‖ + ρ_L`
  except with probability `2(L² + L) e^{-ℓ}`. With `ℓ = log(2(L² + L)/β)` the failure probability is `β` and the
  record length needed is `T ≳ L² log²(L/β)/m⁴` instead of `128 L²/(m⁴β)`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Matrix NNReal ENNReal MatrixOrder InnerProductSpace

namespace Paper1Revision48

open Paper1Revision30 Paper1Revision31 Paper1Revision33 Paper1Revision40a Paper1Revision40b Paper1Revision40c

section Confidence

open scoped Matrix.Norms.L2Operator

/-- **Least-squares confidence with exponential failure probability** (replaces `Paper1Revision40b.
ols_tap_confidence`). Same objects as there; the Gram and score events are controlled entrywise by
`gaussian_quadratic_tail` and a union bound over the `l²` Gram entries and `l` score entries. -/
theorem ols_tap_confidence_exp (n l : ℕ) (hln : l < n) (γ : ℤ → ℝ)
    (heven : ∀ k, γ (-k) = γ k) (φ tail : EuclideanSpace ℝ (Fin l)) (σ K ℓ : ℝ)
    (hσ : 0 < σ) (hK0 : 0 < K) (hℓ : 0 ≤ ℓ)
    (hS : (Paper1Revision27.covarianceSection n γ).PosSemidef)
    (hK : ‖Paper1Revision27.covarianceSection n γ‖ ≤ K)
    (hG : ∀ x, (σ/4)*‖x‖^2 ≤
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l (fun k : ℕ => γ k)) x, x⟫_ℝ)
    (htrue : lagVector l (fun k : ℕ => γ k) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (lagGram l (fun k : ℕ => γ k)) φ + tail)
    (hφ : ∑ j, |φ j| ≤ 1)
    (hTg : 8 * l * K * (1 + 4 * ℓ) ≤ σ * Real.sqrt ((n-l : ℕ) : ℝ)) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n γ)).real
      {y | ¬ ((olsGram n l y).PosDef ∧ ‖olsFit n l y - φ‖ ≤
        8 * (2 * K * (1 + 4 * ℓ) * Real.sqrt l / Real.sqrt ((n-l : ℕ) : ℝ) + ‖tail‖) / σ)} ≤
      2 * ((l : ℝ) ^ 2 + l) * Real.exp (-ℓ) := by
  classical
  let S := Paper1Revision27.covarianceSection n γ
  let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S
  set T : ℝ := ((n-l : ℕ) : ℝ) with hTdef
  have hT : 0 < T := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hln)
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
  let Gp := lagGram l (fun k : ℕ => γ k)
  let M := Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
  -- Gram entries as centred quadratic forms
  let W := fun (i j : Fin l) => windowMatrix n l i.succ j.succ
  let gE := fun (i j : Fin l) (y : EuclideanSpace ℝ (Fin n)) => olsGram n l y i j - Gp i j
  have hgE (i j : Fin l) (y : EuclideanSpace ℝ (Fin n)) :
      gE i j y = y ⬝ᵥ W i j *ᵥ y - (S * W i j).trace := by
    simp only [gE, W, S, Gp]
    rw [window_matrix_evaluation n l hln, window_matrix_trace n l hln γ heven]
    simp only [olsGram, lagGram, Fin.val_succ]
    congr 1
    rw [← even_lag γ heven i.val j.val]
    congr 1; push_cast; ring
  -- centred scores
  let R := fun i : Fin l => residualMatrix n l φ i
  let rE := fun (i : Fin l) (y : EuclideanSpace ℝ (Fin n)) =>
    olsTarget n l y i - (M (olsGram n l y) φ) i - tail i
  have hrE (i : Fin l) (y : EuclideanSpace ℝ (Fin n)) :
      rE i y = y ⬝ᵥ R i *ᵥ y - (S * R i).trace := by
    simp only [rE, R, S]
    rw [residual_matrix_evaluation n l hln, residual_matrix_trace n l hln γ heven, htrue]
    simp only [PiLp.add_apply]
    ring
  -- Frobenius scales
  set Fg : ℝ := K / Real.sqrt T with hFgdef
  set Fr : ℝ := 2 * K / Real.sqrt T with hFrdef
  have hFg : 0 < Fg := div_pos hK0 hsT
  have hFr : 0 < Fr := by positivity
  have hFgW (i j : Fin l) : K ^ 2 * frobSq (W i j) ≤ Fg ^ 2 := by
    have h := window_matrix_frobSq_le n l hln i.succ j.succ
    calc K ^ 2 * frobSq (W i j) ≤ K ^ 2 * (1 / T) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = Fg ^ 2 := by rw [hFgdef, div_pow, hsq]; ring
  have hFrR (i : Fin l) : K ^ 2 * frobSq (R i) ≤ Fr ^ 2 := by
    have h := residual_matrix_frobSq_le n l hln φ i
    have h0 : 0 ≤ ∑ j, |φ j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h4 : (1 + ∑ j, |φ.ofLp j|) ^ 2 / T ≤ 4 / T := by
      apply div_le_div_of_nonneg_right _ hT.le; nlinarith
    calc K ^ 2 * frobSq (R i) ≤ K ^ 2 * (4 / T) :=
          mul_le_mul_of_nonneg_left (h.trans h4) (sq_nonneg _)
      _ = Fr ^ 2 := by rw [hFrdef, div_pow, hsq]; ring
  -- entrywise exponential tails
  have hgt (i j : Fin l) : P.real {y | Fg * (1 + 4 * ℓ) ≤ |gE i j y|} ≤ 2 * Real.exp (-ℓ) := by
    simp_rw [hgE]
    exact gaussian_quadratic_tail S (W i j) hS (window_matrix_hermitian n l _ _) K Fg ℓ hK hFg (hFgW i j)
  have hrt (i : Fin l) : P.real {y | Fr * (1 + 4 * ℓ) ≤ |rE i y|} ≤ 2 * Real.exp (-ℓ) := by
    simp_rw [hrE]
    exact gaussian_quadratic_tail S (R i) hS (residual_matrix_hermitian n l φ i) K Fr ℓ hK hFr (hFrR i)
  let Eg := fun p : Fin l × Fin l => {y : EuclideanSpace ℝ (Fin n) | Fg * (1 + 4 * ℓ) ≤ |gE p.1 p.2 y|}
  let Er := fun i : Fin l => {y : EuclideanSpace ℝ (Fin n) | Fr * (1 + 4 * ℓ) ≤ |rE i y|}
  have h14 : 0 ≤ 1 + 4 * ℓ := by linarith
  -- the bad event lies in the union of the entrywise tail events
  have hsub : {y : EuclideanSpace ℝ (Fin n) | ¬ ((olsGram n l y).PosDef ∧ ‖olsFit n l y - φ‖ ≤
        8 * (2 * K * (1 + 4 * ℓ) * Real.sqrt l / Real.sqrt T + ‖tail‖) / σ)} ⊆
      (⋃ p ∈ (Finset.univ : Finset (Fin l × Fin l)), Eg p) ∪
        (⋃ i ∈ (Finset.univ : Finset (Fin l)), Er i) := by
    intro y hy
    by_contra hgood
    have hg : ∀ i j, |gE i j y| < Fg * (1 + 4 * ℓ) := by
      intro i j; by_contra hc
      exact hgood (Or.inl (Set.mem_iUnion₂.2 ⟨(i, j), Finset.mem_univ _, not_lt.1 hc⟩))
    have hr : ∀ i, |rE i y| < Fr * (1 + 4 * ℓ) := by
      intro i; by_contra hc
      exact hgood (Or.inr (Set.mem_iUnion₂.2 ⟨i, Finset.mem_univ _, not_lt.1 hc⟩))
    apply hy
    have hD : frobSq (olsGram n l y - Gp) ≤ (σ/8)^2 := by
      have e : frobSq (olsGram n l y - Gp) = ∑ i, ∑ j, (gE i j y) ^ 2 := rfl
      rw [e]
      have hb : ∀ i j, (gE i j y) ^ 2 ≤ (Fg * (1 + 4 * ℓ)) ^ 2 := fun i j =>
        sq_le_sq' (abs_lt.1 (hg i j)).1.le (abs_lt.1 (hg i j)).2.le
      have hlF : (l : ℝ) * (Fg * (1 + 4 * ℓ)) ≤ σ / 8 := by
        rw [hFgdef, show (l : ℝ) * (K / Real.sqrt T * (1 + 4 * ℓ)) = (l * K * (1 + 4 * ℓ)) / Real.sqrt T by ring,
          div_le_iff₀ hsT]
        linarith
      calc ∑ i, ∑ j, (gE i j y) ^ 2 ≤ ∑ _i : Fin l, ∑ _j : Fin l, (Fg * (1 + 4 * ℓ)) ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
        _ = ((l : ℝ) * (Fg * (1 + 4 * ℓ))) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ (σ / 8) ^ 2 := pow_le_pow_left₀ (by positivity) hlF 2
    have hw : ‖olsTarget n l y - M (olsGram n l y) φ - tail‖ ≤
        2 * K * (1 + 4 * ℓ) * Real.sqrt l / Real.sqrt T := by
      apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
      rw [← pow_two, EuclideanSpace.real_norm_sq_eq]
      have e : (∑ i, ((olsTarget n l y - M (olsGram n l y) φ - tail) i)^2) = ∑ i, (rE i y)^2 := rfl
      rw [e]
      have hb : ∀ i, (rE i y) ^ 2 ≤ (Fr * (1 + 4 * ℓ)) ^ 2 := fun i =>
        sq_le_sq' (abs_lt.1 (hr i)).1.le (abs_lt.1 (hr i)).2.le
      have hl : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt (Nat.cast_nonneg _)
      calc ∑ i, (rE i y) ^ 2 ≤ ∑ _i : Fin l, (Fr * (1 + 4 * ℓ)) ^ 2 := Finset.sum_le_sum fun i _ => hb i
        _ = (l : ℝ) * (Fr * (1 + 4 * ℓ)) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (Real.sqrt l * Real.sqrt l) * (2 * K / Real.sqrt T * (1 + 4 * ℓ)) ^ 2 := by rw [hl, hFrdef]
        _ = (2 * K * (1 + 4 * ℓ) * Real.sqrt l / Real.sqrt T) *
            (2 * K * (1 + 4 * ℓ) * Real.sqrt l / Real.sqrt T) := by ring
    exact ols_error_of_events (olsGram n l y) Gp (olsTarget n l y) φ tail σ _ hσ
      (ols_gram_symm n l y) hG hD hw
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have h0 := measureReal_biUnion_finset_le (μ := P) (Finset.univ : Finset (Fin l × Fin l)) Eg
  have h1 := measureReal_biUnion_finset_le (μ := P) (Finset.univ : Finset (Fin l)) Er
  have hs0 : ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)), P.real (Eg p) ≤ (l : ℝ) ^ 2 * (2 * Real.exp (-ℓ)) := by
    refine (Finset.sum_le_sum fun p _ => hgt p.1 p.2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hs1 : ∑ i ∈ (Finset.univ : Finset (Fin l)), P.real (Er i) ≤ (l : ℝ) * (2 * Real.exp (-ℓ)) := by
    refine (Finset.sum_le_sum fun i _ => hrt i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (l : ℝ) ^ 2 * (2 * Real.exp (-ℓ)) + (l : ℝ) * (2 * Real.exp (-ℓ)) = 2 * ((l : ℝ) ^ 2 + l) * Real.exp (-ℓ) := by
    ring
  linarith

/-- **Least-squares taps from one stationary record, exponential failure probability** (replaces
`Paper1Revision40c.causal_ols_tap_confidence` and `causal_ols_tap_rate`). -/
theorem causal_ols_tap_confidence_exp (n l : ℕ) (hln : l < n) (φ ψ : ℕ → ℝ)
    (ρ m σ ℓ : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hm : 0 < m) (hσ : 0 < σ) (hℓ : 0 ≤ ℓ)
    (hφ : Summable fun j => ‖φ j‖) (hbudget : (∑' j, ‖φ j‖) ≤ 1-m)
    (hψ : ∀ j, |ψ j| ≤ ρ^j) (hψ0 : ψ 0 = 1)
    (hrec : ∀ k, ψ (k+1) = ∑ j ∈ Finset.range (k+1), φ j*ψ (k-j))
    (hTg : 8 * l * (1 + 4 * ℓ) ≤ m ^ 2 * Real.sqrt ((n-l : ℕ) : ℝ)) :
    let taps : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 (fun j => φ j.val)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ ((olsGram n l y).PosDef ∧
        ‖olsFit n l y - taps‖ ≤ 8 * Real.sqrt l * (2 * (1 + 4 * ℓ) / (m ^ 2 * Real.sqrt ((n-l : ℕ) : ℝ)) +
          (∑' j, ‖φ (l+j)‖) / m ^ 2))} ≤
      2 * ((l : ℝ) ^ 2 + l) * Real.exp (-ℓ) := by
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
  set T : ℝ := ((n-l : ℕ) : ℝ) with hTdef
  have hT : 0 < T := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hln)
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hTg' : 8 * l * (σ / m ^ 2) * (1 + 4 * ℓ) ≤ σ * Real.sqrt T := by
    have h := mul_le_mul_of_nonneg_left hTg (by positivity : (0 : ℝ) ≤ σ / m ^ 2)
    have e1 : σ / m ^ 2 * (8 * l * (1 + 4 * ℓ)) = 8 * l * (σ / m ^ 2) * (1 + 4 * ℓ) := by ring
    have e2 : σ / m ^ 2 * (m ^ 2 * Real.sqrt T) = σ * Real.sqrt T := by field_simp
    linarith
  have h := ols_tap_confidence_exp n l hln γ heven taps _ σ (σ/m^2) ℓ hσ (by positivity) hℓ hPD.posSemidef
    hK hG htrue hφ1 hTg'
  refine (measureReal_mono ?_).trans h
  intro y hy hgood
  apply hy
  refine ⟨hgood.1, hgood.2.trans ?_⟩
  have ht := htail
  have hle : 8 * (2 * (σ / m ^ 2) * (1 + 4 * ℓ) * Real.sqrt l / Real.sqrt T +
      ‖(WithLp.toLp 2 fun i : Fin l => ∑' j : ℕ, φ (l + j) * γ ((i.val : ℤ) - (l + j : ℕ)) :
        EuclideanSpace ℝ (Fin l))‖) / σ ≤
      8 * (2 * (σ / m ^ 2) * (1 + 4 * ℓ) * Real.sqrt l / Real.sqrt T +
        Real.sqrt l * ((σ / m ^ 2) * ∑' j, ‖φ (l + j)‖)) / σ := by
    apply div_le_div_of_nonneg_right _ hσ.le
    linarith
  refine hle.trans (le_of_eq ?_)
  field_simp

/-- **Theorem 6.2 with exponential failure probability** (replaces `Paper1Revision40.passive_record_rate`; the
proof is that file's, with `causal_ols_tap_confidence_exp` in place of the Chebyshev step). For every `ℓ ≥ 0`, if
`8 L (1 + 4ℓ) ≤ m² √T`, then except with probability `2(L² + L) e^{-ℓ}`
`‖k̂ − k_{0:L−1}‖ ≤ (8√L/κ)(2(1 + 4ℓ)/(m²√T) + ρ_L/m²)` and `|Ŝ − S| ≤ κ√L ‖k̂ − k_{0:L−1}‖ + ρ_L`. -/
theorem passive_record_rate_exp {ι : Type*} (s : Finset ι) (w r : ι → ℝ)
    (a κ m rbar Wbar σ ℓ : ℝ) (n L : ℕ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hσ : 0 < σ) (hℓ : 0 ≤ ℓ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, w i ≤ Wbar)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (hL : 0 < L) (hLn : L < n) (hT : 8 * L * (1 + 4 * ℓ) ≤ m ^ 2 * Real.sqrt ((n-L : ℕ) : ℝ))
    (ψ : ℕ → ℝ) (hψ0 : ψ 0 = 1)
    (hrec : ∀ j, ψ (j+1) = ∑ k ∈ Finset.range (j+1), Paper1Revision40.passiveAR s w r a κ k * ψ (j-k)) :
    let T : ℝ := ((n-L : ℕ) : ℝ)
    let ρL := κ*Wbar*rbar^L/(1-rbar)
    let S := a + κ * ∑ i ∈ s, w i / (1 - r i)
    let k : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 (fun j => Paper1Revision40.kernelTap s w r j.val)
    let khat := fun y : EuclideanSpace ℝ (Fin n) => κ⁻¹ • Paper1Revision40.passiveThetaFit n L hL a y
    let Shat := fun y : EuclideanSpace ℝ (Fin n) => a + ∑ j, Paper1Revision40.passiveThetaFit n L hL a y j
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (Paper1Revision27.covarianceSection n (innovationCovariance ψ σ))).real
      {y | ¬ (‖khat y - k‖ ≤ 8*Real.sqrt L/κ*(2*(1 + 4*ℓ)/(m^2*Real.sqrt T) + ρL/m^2) ∧
        |Shat y - S| ≤ κ*Real.sqrt L*‖khat y - k‖ + ρL)} ≤ 2 * ((L : ℝ) ^ 2 + L) * Real.exp (-ℓ) := by
  intro T ρL S k khat Shat
  let φ := Paper1Revision40.passiveAR s w r a κ
  have hφ0 : ∀ j, 0 ≤ φ j :=
    Paper1Revision40.passive_ar_nonneg s w r a κ ha hκ.le hw (fun i hi => (hr i hi).1)
  have hr' : ∀ i ∈ s, r i ∈ Icc 0 1 ∧ r i < 1 := fun i hi =>
    ⟨⟨(hr i hi).1, ((hr i hi).2.trans hrbar.le)⟩, (hr i hi).2.trans_lt hrbar⟩
  have hsum : HasSum φ S := Paper1Revision40.passive_ar_hasSum s w r a κ hr'
  have hφs : Summable (fun j => ‖φ j‖) := by
    simpa only [Real.norm_of_nonneg (hφ0 _)] using hsum.summable
  have hslack : (∑' j, ‖φ j‖) ≤ 1-m := by
    simp only [Real.norm_of_nonneg (hφ0 _)]
    rw [hsum.tsum_eq]; exact hS
  have hWbar : 0 ≤ Wbar := (Finset.sum_nonneg hw).trans hW
  let A := a + κ*Wbar
  have hgeo : ∀ j, |φ j| ≤ A*rbar^j := by
    intro j
    rw [abs_of_nonneg (hφ0 j)]
    have hk := Paper1Revision40.kernel_tap_le s w r rbar Wbar hrbar0 hw hr hW j
    simp only [φ, Paper1Revision40.passiveAR, A]
    split
    · subst j; simp only [pow_zero, mul_one] at hk ⊢
      nlinarith
    · have : 0 ≤ a*rbar^j := by positivity
      nlinarith
  obtain ⟨ρ, hρ, hweighted⟩ := uniform_weighted_ar_budget A rbar m (by positivity) hrbar0 hrbar hm
  have hψ : ∀ j, |ψ j| ≤ ρ^j :=
    causal_inverse_geometric_envelope φ ψ ρ (hrbar0.trans_lt hρ.1) hψ0 hrec
      (hweighted φ (by simpa only [Real.norm_eq_abs] using hφs)
        (by simpa only [Real.norm_eq_abs] using hslack) hgeo)
  have h := causal_ols_tap_confidence_exp n L hLn φ ψ ρ m σ ℓ (hrbar0.trans hρ.1.le) hρ.2 hm hσ hℓ
    hφs hslack hψ hψ0 hrec hT
  -- omitted tap mass
  have htailb : (∑' j, ‖φ (L+j)‖) ≤ ρL := by
    have hle (j : ℕ) : ‖φ (L+j)‖ ≤ κ*Wbar*rbar^L*rbar^j := by
      rw [Real.norm_of_nonneg (hφ0 _)]
      simp only [φ, Paper1Revision40.passiveAR, show L + j ≠ 0 by omega, ite_false, zero_add]
      have := Paper1Revision40.kernel_tap_le s w r rbar Wbar hrbar0 hw hr hW (L+j)
      calc κ * Paper1Revision40.kernelTap s w r (L+j) ≤ κ*(Wbar*rbar^(L+j)) :=
            mul_le_mul_of_nonneg_left this hκ.le
        _ = _ := by rw [pow_add]; ring
    have hg : Summable (fun j : ℕ => κ*Wbar*rbar^L*rbar^j) :=
      (summable_geometric_of_lt_one hrbar0 hrbar).mul_left _
    have hs : Summable (fun j => ‖φ (L+j)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hg
    refine (hs.tsum_le_tsum hle hg).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one hrbar0 hrbar]
    simp only [ρL]; ring
  refine (measureReal_mono ?_).trans h
  intro y hy hgood
  apply hy
  obtain ⟨hpd, hfit⟩ := hgood
  let taps : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 (fun j => φ j.val)
  have hθ : Paper1Revision40.passiveThetaFit n L hL a y - κ • k = olsFit n L y - taps := by
    rw [Paper1Revision40.passive_theta_fit_eq n L hL a y hpd]
    ext j
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, taps, k, φ, Paper1Revision40.passiveAR,
      PiLp.single_apply]
    split_ifs with h1 h2 h2
    · ring
    · exact absurd (by rw [h1]) h2
    · exact absurd (Fin.ext h2) h1
    · ring
  have hkdiff : khat y - k = κ⁻¹ • (olsFit n L y - taps) := by
    rw [← hθ, smul_sub, inv_smul_smul₀ hκ.ne']
  have hrad : ‖olsFit n L y - taps‖ ≤
      8*Real.sqrt L*(2*(1 + 4*ℓ)/(m^2*Real.sqrt T) + ρL/m^2) := by
    refine hfit.trans ?_
    gcongr
  have hk : ‖khat y - k‖ = κ⁻¹ * ‖olsFit n L y - taps‖ := by
    rw [hkdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hκ.le)]
  constructor
  · rw [hk]
    calc κ⁻¹ * ‖olsFit n L y - taps‖ ≤
          κ⁻¹ * (8*Real.sqrt L*(2*(1 + 4*ℓ)/(m^2*Real.sqrt T) + ρL/m^2)) :=
        mul_le_mul_of_nonneg_left hrad (inv_nonneg.2 hκ.le)
      _ = _ := by ring
  · -- budget step
    have hsplit : S = (∑ j ∈ Finset.range L, φ j) + ∑' j, φ (L+j) := by
      rw [← hsum.tsum_eq, ← hsum.summable.sum_add_tsum_nat_add L]
      congr 1
      exact tsum_congr fun j => by rw [add_comm]
    have he0 : ∑ j : Fin L, (a • EuclideanSpace.single (⟨0, hL⟩ : Fin L) (1:ℝ)) j = a := by
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp
    have htaps : ∑ j : Fin L, taps j = ∑ j ∈ Finset.range L, φ j :=
      Fin.sum_univ_eq_sum_range (fun j => φ j) L
    have hθs : ∑ j, Paper1Revision40.passiveThetaFit n L hL a y j =
        ∑ j, (olsFit n L y - taps) j + ∑ j ∈ Finset.range L, φ j - a := by
      rw [Paper1Revision40.passive_theta_fit_eq n L hL a y hpd, ← htaps]
      simp only [PiLp.sub_apply, Finset.sum_sub_distrib]
      rw [he0]
      ring
    have hdiff : Shat y - S = ∑ j, (olsFit n L y - taps) j - ∑' j, φ (L+j) := by
      change a + ∑ j, Paper1Revision40.passiveThetaFit n L hL a y j - S = _
      rw [hθs, hsplit]
      ring
    have hcs := Paper1Revision40.abs_sum_le_sqrt_card_norm (olsFit n L y - taps)
    have hρ0 : 0 ≤ ∑' j, φ (L+j) := tsum_nonneg fun j => hφ0 _
    have hρle : ∑' j, φ (L+j) ≤ ρL := by
      simpa only [Real.norm_of_nonneg (hφ0 _)] using htailb
    have hkk : ‖olsFit n L y - taps‖ = κ*‖khat y - k‖ := by
      rw [hk, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
    rw [hdiff]
    calc |∑ j, (olsFit n L y - taps) j - ∑' j, φ (L+j)|
        ≤ |∑ j, (olsFit n L y - taps) j| + |∑' j, φ (L+j)| := abs_sub _ _
      _ ≤ Real.sqrt L*‖olsFit n L y - taps‖ + ρL := by
        rw [abs_of_nonneg hρ0]; exact add_le_add hcs hρle
      _ = _ := by rw [hkk]; ring

end Confidence

end Paper1Revision48
