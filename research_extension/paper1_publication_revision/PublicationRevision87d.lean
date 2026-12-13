import PublicationRevision87c

/-!
# Paper 1, Revision 87d: remaining derivations of Online Supplement Section `app:revisiondecision`, and test cases

* Part 1: two Gaussian reports read without prices (`reports_alone_worthless`).
* Part 2: wrong labels (`wrong_label_risk`) and unequal priors (`prior_risk_bounds`).
* Part 3: both errors of the likelihood-ratio test from tagged measurements (`tagged_errors`).
* Part 4: the state equation of the history exhibit, its stability, and its stationary covariances.
* Part 5: the two-class construction: matched moments, the order of the price response difference, the limits of the
  budgets after the halt, and the printed pair.
* Part 6: the conditions under which records are worth nothing, and the example of that paragraph of Section 7.7.
* Part 7: exact test cases TH87-1 to TH87-5 of the plan.
-/

namespace Paper1Revision87

open MeasureTheory ProbabilityTheory Set Filter Paper1Revision81 Paper1Revision52
open scoped ENNReal NNReal Matrix Topology

/-! ## Part 1: Gaussian reports read without prices -/

section ReportsAlone

variable {n : ℕ}

/-- If `C₀ - C₁` is positive semidefinite, then `xᵀ C₀⁻¹ x ≤ xᵀ C₁⁻¹ x`. -/
theorem inv_quad_le {C0 C1 : Matrix (Fin n) (Fin n) ℝ} (h0 : C0.PosDef) (h1 : C1.PosDef)
    (hle : (C0 - C1).PosSemidef) (x : Fin n → ℝ) : x ⬝ᵥ C0⁻¹ *ᵥ x ≤ x ⬝ᵥ C1⁻¹ *ᵥ x := by
  set y := C0⁻¹ *ᵥ x with hy
  set z := C1⁻¹ *ᵥ x with hz
  have e0 : C0 *ᵥ y = x := by
    rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h0.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have e1 : C1 *ᵥ z = x := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h1.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have t1 : C1ᵀ = C1 := by
    have := h1.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have a : 0 ≤ (y - z) ⬝ᵥ C1 *ᵥ (y - z) := by simpa using h1.posSemidef.dotProduct_mulVec_nonneg (y - z)
  have b : 0 ≤ y ⬝ᵥ (C0 - C1) *ᵥ y := by simpa using hle.dotProduct_mulVec_nonneg y
  have s : z ⬝ᵥ C1 *ᵥ y = x ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, t1, e1]
  rw [Matrix.mulVec_sub, e1, dotProduct_sub, sub_dotProduct, sub_dotProduct, s] at a
  rw [Matrix.sub_mulVec, dotProduct_sub, e0] at b
  have c1 : y ⬝ᵥ x = x ⬝ᵥ y := dotProduct_comm _ _
  have c2 : z ⬝ᵥ x = x ⬝ᵥ z := dotProduct_comm _ _
  rw [c1, c2] at a
  rw [c1] at b
  linarith

/-- **Reports without prices.** Let two centered Gaussian records have covariances with `C₀ - C₁` positive
semidefinite. The density ratio `f₁ / f₀` is largest at the origin, where it is `(det C₀ / det C₁)^(1/2)`. If `b₁`
times that number is at most `b₀`, the throttle is optimal whatever the reports say, and their risk is `min (b₀, b₁) /
2`, that of having no record. -/
theorem reports_alone_worthless {C : Fin 2 → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ i, (C i).PosDef)
    (hle : (C 0 - C 1).PosSemidef) {b0 b1 : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1)
    (hb : b1 * √((C 0).det / (C 1).det) ≤ b0) :
    (∀ x, gaussDens 0 (C 1) x ≤ √((C 0).det / (C 1).det) * gaussDens 0 (C 0) x) ∧
    gaussDens 0 (C 1) 0 = √((C 0).det / (C 1).det) * gaussDens 0 (C 0) 0 ∧
    (∀ x, b1 * gaussDens 0 (C 1) x ≤ b0 * gaussDens 0 (C 0) x) ∧
    lawRisk b0 b1 (fun i => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (C i)) = min b0 b1 / 2 := by
  have d0 := (hC 0).det_pos
  have d1 := (hC 1).det_pos
  have s0 : √(C 0).det ≠ 0 := (Real.sqrt_pos.2 d0).ne'
  have s1 : √(C 1).det ≠ 0 := (Real.sqrt_pos.2 d1).ne'
  have k1 : ∀ x, gaussDens 0 (C 1) x ≤ √((C 0).det / (C 1).det) * gaussDens 0 (C 0) x := by
    intro x
    unfold gaussDens
    rw [Real.sqrt_div d0.le]
    set y := (x - 0).ofLp
    have hq := inv_quad_le (hC 0) (hC 1) hle y
    calc (√(2 * Real.pi))⁻¹ ^ n * (√(C 1).det)⁻¹ * Real.exp (-(y ⬝ᵥ (C 1)⁻¹ *ᵥ y) / 2)
        ≤ (√(2 * Real.pi))⁻¹ ^ n * (√(C 1).det)⁻¹ * Real.exp (-(y ⬝ᵥ (C 0)⁻¹ *ᵥ y) / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
      _ = _ := by field_simp
  have k3 : ∀ x, b1 * gaussDens 0 (C 1) x ≤ b0 * gaussDens 0 (C 0) x := fun x =>
    calc b1 * gaussDens 0 (C 1) x ≤ b1 * (√((C 0).det / (C 1).det) * gaussDens 0 (C 0) x) :=
          mul_le_mul_of_nonneg_left (k1 x) h1
      _ = b1 * √((C 0).det / (C 1).det) * gaussDens 0 (C 0) x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (gaussDens_nonneg _ _ _)
  refine ⟨k1, ?_, k3, ?_⟩
  · unfold gaussDens
    rw [Real.sqrt_div d0.le]
    simp only [sub_zero, WithLp.ofLp_zero, zero_dotProduct, neg_zero, zero_div, Real.exp_zero]
    field_simp
  · have h := hasDensities_gaussian (fun _ : Fin 2 => (0 : EuclideanSpace ℝ (Fin n))) hC
    have e := lawRisk_of_event h h0 h1 MeasurableSet.empty (fun x hx => absurd hx (notMem_empty x)) fun x _ => k3 x
    have e' : lawRisk b0 b1 (fun i => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (C i)) = b1 / 2 := by
      rw [e]
      simp
      ring
    have u := lawRisk_le_half_min b0 b1 fun i => multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (C i)
    rw [e'] at u ⊢
    have := min_le_right b0 b1
    linarith

end ReportsAlone

/-! ## Part 2: wrong labels and unequal priors -/

section Sensitivity

variable {Ω : Type*} [MeasurableSpace Ω]

theorem sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

theorem sqrt_four {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √((a + b) * (c + d)) ≤ √(a * c) + √(a * d) + √(b * c) + √(b * d) := by
  have e : (a + b) * (c + d) = a * c + a * d + b * c + b * d := by ring
  rw [e]
  have k1 := sqrt_add_le' (add_nonneg (add_nonneg (mul_nonneg ha hc) (mul_nonneg ha hd)) (mul_nonneg hb hc))
    (mul_nonneg hb hd)
  have k2 := sqrt_add_le' (add_nonneg (mul_nonneg ha hc) (mul_nonneg ha hd)) (mul_nonneg hb hc)
  have k3 := sqrt_add_le' (mul_nonneg ha hc) (mul_nonneg ha hd)
  linarith

/-- **Wrong label.** With probability `e`, independently of the market and unknown to the supervisor, the record has
the law `K i` in place of `J i`. The risk is at most `(1/2) √(b₀ b₁)` times the sum of the four affinities, weighted by
the square roots of the probabilities. -/
theorem wrong_label_risk {lam : Measure Ω} {f g : Fin 2 → Ω → ℝ} {J K : Fin 2 → Measure Ω}
    [∀ i, IsProbabilityMeasure (J i)] [∀ i, IsProbabilityMeasure (K i)] (hJ : HasDensities lam f J)
    (hK : HasDensities lam g K) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) {b0 b1 : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) :
    lawRisk b0 b1 (fun i => ENNReal.ofReal (1 - e) • J i + ENNReal.ofReal e • K i) ≤
      1 / 2 * (√(b0 * b1) * ((1 - e) * ∫ x, √(f 0 x * f 1 x) ∂lam +
        √(e * (1 - e)) * (∫ x, √(f 0 x * g 1 x) ∂lam + ∫ x, √(g 0 x * f 1 x) ∂lam) +
        e * ∫ x, √(g 0 x * g 1 x) ∂lam)) := by
  have he' : 0 ≤ 1 - e := sub_nonneg.2 he.2
  have hM : HasDensities lam (fun i x => (1 - e) * f i x + e * g i x)
      (fun i => ENNReal.ofReal (1 - e) • J i + ENNReal.ofReal e • K i) := by
    intro i
    have mf := (hJ i).1
    have mg := (hK i).1
    refine ⟨by fun_prop, fun x => add_nonneg (mul_nonneg he' ((hJ i).2.1 x)) (mul_nonneg he.1 ((hK i).2.1 x)), ?_⟩
    show ENNReal.ofReal (1 - e) • J i + ENNReal.ofReal e • K i = _
    rw [(hJ i).2.2, (hK i).2.2, ← withDensity_smul _ mf.ennreal_ofReal, ← withDensity_smul _ mg.ennreal_ofReal,
      ← withDensity_add_left (mf.ennreal_ofReal.const_smul _)]
    refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ENNReal.ofReal_add (mul_nonneg he' ((hJ i).2.1 x)) (mul_nonneg he.1 ((hK i).2.1 x)),
      ENNReal.ofReal_mul he', ENNReal.ofReal_mul he.1]
  have hprob : ∀ i, IsProbabilityMeasure (ENNReal.ofReal (1 - e) • J i + ENNReal.ofReal e • K i) := by
    refine fun i => ⟨?_⟩
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add he' he.1]
    simp
  have nf := fun i => ae_of_all lam (hJ i).2.1
  have ng := fun i => ae_of_all lam (hK i).2.1
  have i00 := integrable_sqrt_density (nf 0) (nf 1) (hJ.integrable 0) (hJ.integrable 1)
  have i01 := integrable_sqrt_density (nf 0) (ng 1) (hJ.integrable 0) (hK.integrable 1)
  have i10 := integrable_sqrt_density (ng 0) (nf 1) (hK.integrable 0) (hJ.integrable 1)
  have i11 := integrable_sqrt_density (ng 0) (ng 1) (hK.integrable 0) (hK.integrable 1)
  rw [lawRisk_eq hM h0 h1]
  refine (record_risk_le_affinity h0 h1 (ae_of_all _ (hM 0).2.1) (ae_of_all _ (hM 1).2.1) (hM.integrable 0)
    (hM.integrable 1)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      (by norm_num))
  have im : Integrable (fun x => √(f 0 x * g 1 x) + √(g 0 x * f 1 x)) lam := i01.add i10
  have i2 : Integrable (fun x => (1 - e) * √(f 0 x * f 1 x) +
      √(e * (1 - e)) * (√(f 0 x * g 1 x) + √(g 0 x * f 1 x))) lam := (i00.const_mul _).add (im.const_mul _)
  rw [← integral_add i01 i10, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (i00.const_mul _) (im.const_mul _), ← integral_add i2 (i11.const_mul _)]
  refine integral_mono (integrable_sqrt_density (ae_of_all _ (hM 0).2.1) (ae_of_all _ (hM 1).2.1) (hM.integrable 0)
    (hM.integrable 1)) (i2.add (i11.const_mul _)) fun x => ?_
  have f0 := (hJ 0).2.1 x
  have f1 := (hJ 1).2.1 x
  have g0 := (hK 0).2.1 x
  have g1 := (hK 1).2.1 x
  refine (sqrt_four (mul_nonneg he' f0) (mul_nonneg he.1 g0) (mul_nonneg he' f1) (mul_nonneg he.1 g1)).trans
    (le_of_eq ?_)
  have r1 : √((1 - e) * f 0 x * ((1 - e) * f 1 x)) = (1 - e) * √(f 0 x * f 1 x) := by
    rw [show (1 - e) * f 0 x * ((1 - e) * f 1 x) = (1 - e) ^ 2 * (f 0 x * f 1 x) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq he']
  have r2 : √((1 - e) * f 0 x * (e * g 1 x)) = √(e * (1 - e)) * √(f 0 x * g 1 x) := by
    rw [show (1 - e) * f 0 x * (e * g 1 x) = e * (1 - e) * (f 0 x * g 1 x) by ring,
      Real.sqrt_mul (mul_nonneg he.1 he')]
  have r3 : √(e * g 0 x * ((1 - e) * f 1 x)) = √(e * (1 - e)) * √(g 0 x * f 1 x) := by
    rw [show e * g 0 x * ((1 - e) * f 1 x) = e * (1 - e) * (g 0 x * f 1 x) by ring,
      Real.sqrt_mul (mul_nonneg he.1 he')]
  have r4 : √(e * g 0 x * (e * g 1 x)) = e * √(g 0 x * g 1 x) := by
    rw [show e * g 0 x * (e * g 1 x) = e ^ 2 * (g 0 x * g 1 x) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq he.1]
  rw [r1, r2, r3, r4]
  ring

/-- **Prior probability `q` of market 1.** The least expected excess loss is between
`min ((1 - q) b₀) (q b₁) (1 - TV)` and `√(q (1 - q) b₀ b₁)` times the affinity, and at most the loss of the better
constant action. -/
theorem prior_risk_bounds {lam : Measure Ω} {f : Fin 2 → Ω → ℝ} {P : Fin 2 → Measure Ω}
    [∀ i, IsProbabilityMeasure (P i)] (h : HasDensities lam f P) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l) (h1 : 0 ≤ gap1 l) :
    min ((1 - q) * gap0 l) (q * gap1 l) * (1 - tvDist (P 0) (P 1)) ≤ bestLoss q (excess l) P ∧
    bestLoss q (excess l) P ≤ min ((1 - q) * gap0 l) (q * gap1 l) ∧
    bestLoss q (excess l) P ≤ √(q * (1 - q) * (gap0 l * gap1 l)) * ∫ x, √(f 0 x * f 1 x) ∂lam := by
  have a0 : 0 ≤ 2 * (1 - q) * gap0 l := mul_nonneg (by linarith [hq.2]) h0
  have a1 : 0 ≤ 2 * q * gap1 l := mul_nonneg (by linarith [hq.1]) h1
  have em : min (2 * (1 - q) * gap0 l) (2 * q * gap1 l) = 2 * min ((1 - q) * gap0 l) (q * gap1 l) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1 <;> ring
  rw [bestLoss_excess_prior P hq h0 h1]
  refine ⟨?_, ?_, ?_⟩
  · have k := lawRisk_ge_tv a0 a1 P
    rw [em] at k
    linarith
  · have k := lawRisk_le_half_min (2 * (1 - q) * gap0 l) (2 * q * gap1 l) P
    rw [em] at k
    linarith
  · rw [lawRisk_eq h a0 a1]
    refine (record_risk_le_affinity a0 a1 (ae_of_all _ (h 0).2.1) (ae_of_all _ (h 1).2.1) (h.integrable 0)
      (h.integrable 1)).trans (le_of_eq ?_)
    rw [show 2 * (1 - q) * gap0 l * (2 * q * gap1 l) = 2 ^ 2 * (q * (1 - q) * (gap0 l * gap1 l)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring

end Sensitivity

/-! ## Part 3: the two errors of the likelihood-ratio test from tagged measurements -/

section TaggedErrors

/-- **Errors of the tagged test.** With `N ≥ 1` independent measurements of covariance `τ² I` and means `μ0 ≠ μ1`, the
likelihood-ratio rule halts in economy 0, and fails to halt in economy 1, with the same probability
`Φ(-√N ‖μ1 - μ0‖ / (2 τ))`. -/
theorem tagged_errors {N m : ℕ} (hN : 0 < N) {μ0 μ1 : EuclideanSpace ℝ (Fin m)} (hμ : μ0 ≠ μ1) {τ : ℝ} (hτ : 0 < τ) :
    let m0 := tagMean N m fun t => μ0 t
    let m1 := tagMean N m fun t => μ1 t
    let v := Real.toNNReal (τ ^ 2)
    (CurrentMM.gaussianRecordLaw (N * m) m0 v).real {x | 1 < CurrentMM.recordLR (N * m) m0 m1 v x} =
        stdCdf (-(√N * ‖μ1 - μ0‖ / (2 * τ))) ∧
      (CurrentMM.gaussianRecordLaw (N * m) m1 v).real {x | 1 < CurrentMM.recordLR (N * m) m0 m1 v x}ᶜ =
        stdCdf (-(√N * ‖μ1 - μ0‖ / (2 * τ))) := by
  intro m0 m1 v
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hv : (v : ℝ) = τ ^ 2 := Real.coe_toNNReal _ hτ2.le
  have hvpos : (0 : ℝ) < v := by rw [hv]; exact hτ2
  set a : Fin (N * m) → ℝ := fun i => m1 i - m0 i with ha
  set D := ‖μ1 - μ0‖ with hD
  have hDpos : 0 < D := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hμ))
  have hnorm : D ^ 2 = ∑ t, (μ1 t - μ0 t) ^ 2 := by
    rw [hD, EuclideanSpace.real_norm_sq_eq]
    rfl
  have hA : ∑ i, a i ^ 2 = N * D ^ 2 := by
    rw [hnorm]
    exact sum_finProdFinEquiv_snd N m fun t => (μ1 t - μ0 t) ^ 2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set s := √N * D * τ with hs
  have hspos : 0 < s := by positivity
  have hs2 : s ^ 2 = τ ^ 2 * (N * D ^ 2) := by
    rw [hs, mul_pow, mul_pow, Real.sq_sqrt hNpos.le]
    ring
  set B := ∑ i, a i * ((m0 i + m1 i) / 2) with hB
  have hB0 : ∑ i, a i * m0 i - B = -(N * D ^ 2 / 2) := by
    rw [hB, ← Finset.sum_sub_distrib, ← hA, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha]
    ring
  have hB1 : B - ∑ i, a i * m1 i = -(N * D ^ 2 / 2) := by
    rw [hB, ← Finset.sum_sub_distrib, ← hA, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha]
    ring
  have hE : {x | 1 < CurrentMM.recordLR (N * m) m0 m1 v x} = recordLinear (N * m) a ⁻¹' Ioi B := by
    ext x
    show 1 < CurrentMM.recordLR (N * m) m0 m1 v x ↔ B < recordLinear (N * m) a x
    rw [recordLR_eq_exp v (N * m) m0 m1 x, Real.one_lt_exp_iff, div_pos_iff_of_pos_right hvpos, sub_pos]
  have hvar : ((Real.toNNReal ((v : ℝ) * ∑ i, a i ^ 2) : ℝ≥0) : ℝ) = s ^ 2 := by
    rw [Real.coe_toNNReal _ (by rw [hA]; positivity), hv, hA, hs2]
  have hfin : -(N * D ^ 2 / 2) / s = -(√N * D / (2 * τ)) := by
    have hr : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hNpos.le
    have hrpos : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNpos
    rw [hs]
    rw [div_eq_iff (by positivity)]
    field_simp
    nlinarith
  have hm := measurable_recordLinear (N * m) a
  constructor
  · have e := map_measureReal_apply (μ := CurrentMM.gaussianRecordLaw (N * m) m0 v) hm (measurableSet_Ioi (a := B))
    rw [map_recordLinear, (gaussianReal_tails _ hspos hvar B).1, hB0, hfin] at e
    rw [hE, ← e]
  · have e := map_measureReal_apply (μ := CurrentMM.gaussianRecordLaw (N * m) m1 v) hm (measurableSet_Iic (a := B))
    rw [map_recordLinear, (gaussianReal_tails _ hspos hvar B).2, hB1, hfin] at e
    rw [hE, ← preimage_compl, compl_Ioi, ← e]

end TaggedErrors

/-! ## Part 4: the state of the history exhibit -/

section State

/-- Transition matrix of `(x_t, u_{1,t+1}, u_{2,t+1})`. -/
def transition (a κ w1 w2 r1 r2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, κ, κ; w1 * a, r1 + w1 * κ, w1 * κ; w2 * a, w2 * κ, r2 + w2 * κ]

/-- Loading of the news on the state. -/
def loading (w1 w2 : ℝ) : Fin 3 → ℝ := ![1, w1, w2]

/-- **State recursion.** The price and flow equations give `s_{t+1} = F s_t + ε_{t+1} G`. -/
theorem state_recursion {a κ w1 w2 r1 r2 : ℝ} {x u1 u2 ε : ℕ → ℝ}
    (hx : ∀ t, x (t + 1) = a * x t + κ * (u1 (t + 1) + u2 (t + 1)) + ε (t + 1))
    (h1 : ∀ t, u1 (t + 2) = r1 * u1 (t + 1) + w1 * x (t + 1))
    (h2 : ∀ t, u2 (t + 2) = r2 * u2 (t + 1) + w2 * x (t + 1)) (t : ℕ) :
    ![x (t + 1), u1 (t + 2), u2 (t + 2)] =
      transition a κ w1 w2 r1 r2 *ᵥ ![x t, u1 (t + 1), u2 (t + 1)] + ε (t + 1) • loading w1 w2 := by
  ext i
  fin_cases i
  · simp [transition, loading, hx]
    ring
  · simp [transition, loading, hx, h1]
    ring
  · simp [transition, loading, hx, h2]
    ring

/-- **Stability.** With nonnegative persistence and impact, positive weights, memories in `[0, 1)` and budget
`a + κ ∑ w_i / (1 - r_i)` below one, the powers of the transition matrix tend to zero. -/
theorem transition_stable {a κ w1 w2 r1 r2 : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hw1 : 0 < w1) (hw2 : 0 < w2)
    (hr1 : r1 ∈ Ico (0 : ℝ) 1) (hr2 : r2 ∈ Ico (0 : ℝ) 1)
    (hS : a + κ * (w1 / (1 - r1) + w2 / (1 - r2)) < 1) (i j : Fin 3) :
    Tendsto (fun h : ℕ => (transition a κ w1 w2 r1 r2 ^ h) i j) atTop (𝓝 0) := by
  set F := transition a κ w1 w2 r1 r2 with hF
  set S := a + κ * (w1 / (1 - r1) + w2 / (1 - r2)) with hSdef
  have e1 : 0 < 1 - r1 := by linarith [hr1.2]
  have e2 : 0 < 1 - r2 := by linarith [hr2.2]
  set v1 := w1 / (1 - r1) with hv1
  set v2 := w2 / (1 - r2) with hv2
  have p1 : 0 < v1 := div_pos hw1 e1
  have p2 : 0 < v2 := div_pos hw2 e2
  have q1 : w1 = v1 * (1 - r1) := (div_mul_cancel₀ _ e1.ne').symm
  have q2 : w2 = v2 * (1 - r2) := (div_mul_cancel₀ _ e2.ne').symm
  have hS0 : 0 ≤ S := add_nonneg ha (mul_nonneg hκ (add_nonneg p1.le p2.le))
  set v : Fin 3 → ℝ := ![1, v1, v2] with hv
  have hvpos : ∀ k, 0 < v k := by
    intro k
    fin_cases k
    · exact one_pos
    · exact p1
    · exact p2
  -- one step contracts the weighted vector
  set c := max S (max (S * (1 - r1) + r1) (S * (1 - r2) + r2)) with hc
  have hc0 : 0 ≤ c := hS0.trans (le_max_left _ _)
  have hc1 : c < 1 := max_lt hS (max_lt (by nlinarith) (by nlinarith))
  have hFv : ∀ k, (F *ᵥ v) k ≤ c * v k := by
    intro k
    fin_cases k
    · have : (F *ᵥ v) 0 = S := by
        simp [hF, hv, transition, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hSdef]
        ring
      show (F *ᵥ v) 0 ≤ c * 1
      rw [this, mul_one]
      exact le_max_left _ _
    · have : (F *ᵥ v) 1 = (S * (1 - r1) + r1) * v1 := by
        simp [hF, hv, transition, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hSdef]
        rw [q1]
        ring
      show (F *ᵥ v) 1 ≤ c * v1
      rw [this]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) p1.le
    · have : (F *ᵥ v) 2 = (S * (1 - r2) + r2) * v2 := by
        simp [hF, hv, transition, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hSdef]
        rw [q2]
        ring
      show (F *ᵥ v) 2 ≤ c * v2
      rw [this]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) p2.le
  have hF0 : ∀ k l, 0 ≤ F k l := by
    intro k l
    have a1 := mul_nonneg hw1.le ha
    have a2 := mul_nonneg hw2.le ha
    have a3 := mul_nonneg hw1.le hκ
    have a4 := mul_nonneg hw2.le hκ
    have a5 := add_nonneg hr1.1 a3
    have a6 := add_nonneg hr2.1 a4
    fin_cases k <;> fin_cases l <;> simp [hF, transition] <;> assumption
  have hP0 : ∀ h : ℕ, ∀ k l, 0 ≤ (F ^ h) k l := by
    intro h
    induction h with
    | zero =>
      intro k l
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ h ih =>
      intro k l
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ => mul_nonneg (ih k m) (hF0 m l)
  have hPv : ∀ h : ℕ, ∀ k, (F ^ h *ᵥ v) k ≤ c ^ h * v k := by
    intro h
    induction h with
    | zero => intro k; simp
    | succ h ih =>
      intro k
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      calc (F ^ h *ᵥ (F *ᵥ v)) k ≤ (F ^ h *ᵥ (c • v)) k := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hFv m) (hP0 h k m)
        _ = c * (F ^ h *ᵥ v) k := by rw [Matrix.mulVec_smul]; rfl
        _ ≤ c * (c ^ h * v k) := mul_le_mul_of_nonneg_left (ih k) hc0
        _ = _ := by ring
  have hub : ∀ h : ℕ, (F ^ h) i j ≤ c ^ h * (v i / v j) := by
    intro h
    have k1 : (F ^ h) i j * v j ≤ (F ^ h *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.single_le_sum (f := fun m => (F ^ h) i m * v m) (fun m _ => mul_nonneg (hP0 h i m) (hvpos m).le)
        (Finset.mem_univ j)
    rw [← mul_div_assoc, le_div_iff₀ (hvpos j)]
    exact k1.trans (hPv h i)
  refine squeeze_zero (fun h => hP0 h i j) hub ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const (v i / v j)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

/-- Matrix of second moments `E[X_i Y_j]`. -/
noncomputable def moments (μ : Measure Ω) (X Y : Fin n → Ω → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ ω, X i ω * Y j ω ∂μ

theorem moments_step {X X' Y : Fin n → Ω → ℝ} {ε : Ω → ℝ} {F : Matrix (Fin n) (Fin n) ℝ} {G : Fin n → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ i, MemLp (Y i) 2 μ) (hε : MemLp ε 2 μ)
    (hstep : ∀ i ω, X' i ω = ∑ k, F i k * X k ω + ε ω * G i) (i j : Fin n) :
    moments μ X' Y i j = (F * moments μ X Y) i j + G i * ∫ ω, ε ω * Y j ω ∂μ := by
  have iXY : ∀ k, Integrable (fun ω => X k ω * Y j ω) μ := fun k => (hX k).integrable_mul (hY j)
  have iε : Integrable (fun ω => ε ω * Y j ω) μ := hε.integrable_mul (hY j)
  have e : ∀ ω, X' i ω * Y j ω = ∑ k, F i k * (X k ω * Y j ω) + G i * (ε ω * Y j ω) := by
    intro ω
    rw [hstep, add_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · ring
  show ∫ ω, X' i ω * Y j ω ∂μ = _
  simp_rw [e]
  rw [integral_add (integrable_finsetSum _ fun k _ => (iXY k).const_mul _) (iε.const_mul _),
    integral_finsetSum _ fun k _ => (iXY k).const_mul _, integral_const_mul]
  simp_rw [integral_const_mul]
  rfl

/-- **Stationary covariance and lags.** Let `s_{t+1} = F s_t + ε_{t+1} G` with square-integrable states, news of unit
second moment uncorrelated with the current and earlier states, and second moments `E[s_t s_tᵀ] = P` that do not
depend on `t`. Then `P = F P Fᵀ + G Gᵀ` and `E[s_{t+h} s_tᵀ] = F^h P`. -/
theorem stationary_covariance {s : ℕ → Fin n → Ω → ℝ} {ε : ℕ → Ω → ℝ} {F : Matrix (Fin n) (Fin n) ℝ} {G : Fin n → ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hs : ∀ t i, MemLp (s t i) 2 μ) (hε : ∀ t, MemLp (ε t) 2 μ)
    (hstep : ∀ t i ω, s (t + 1) i ω = ∑ k, F i k * s t k ω + ε (t + 1) ω * G i)
    (hunit : ∀ t, ∫ ω, ε t ω * ε t ω ∂μ = 1) (horth : ∀ t k, k ≤ t → ∀ j, ∫ ω, ε (t + 1) ω * s k j ω ∂μ = 0)
    (hP : ∀ t, moments μ (s t) (s t) = P) :
    P = F * P * Fᵀ + Matrix.vecMulVec G G ∧ ∀ t h, moments μ (s (t + h)) (s t) = F ^ h * P := by
  have lag : ∀ t h, moments μ (s (t + h)) (s t) = F ^ h * P := by
    intro t h
    induction h with
    | zero => simpa using hP t
    | succ h ih =>
      ext i j
      have k := moments_step (hs (t + h)) (hs t) (hε (t + h + 1)) (hstep (t + h)) i j
      rw [horth (t + h) t (Nat.le_add_right _ _) j, mul_zero, add_zero, ih, ← Matrix.mul_assoc, ← pow_succ'] at k
      exact k
  refine ⟨?_, lag⟩
  ext i j
  -- second moments of the new state, one factor at a time
  have k1 := moments_step (hs 0) (hs 1) (hε 1) (hstep 0) i j
  have tr : ∀ X Y : Fin n → Ω → ℝ, ∀ a b, moments μ X Y a b = moments μ Y X b a := by
    intro X Y a b
    show ∫ ω, X a ω * Y b ω ∂μ = ∫ ω, Y b ω * X a ω ∂μ
    simp_rw [mul_comm]
  have k2 : moments μ (s 0) (s 1) = P * Fᵀ := by
    have e1 := lag 0 1
    have hPt : Pᵀ = P := by
      ext a b
      rw [Matrix.transpose_apply, ← hP 0]
      exact tr _ _ _ _
    have e2 : moments μ (s 0) (s 1) = (moments μ (s 1) (s 0))ᵀ := by
      ext a b
      exact tr _ _ _ _
    rw [zero_add, pow_one] at e1
    rw [e2, e1, Matrix.transpose_mul, hPt]
  have k3 : ∫ ω, ε 1 ω * s 1 j ω ∂μ = G j := by
    have e : ∀ ω, ε 1 ω * s 1 j ω = ∑ k, F j k * (ε 1 ω * s 0 k ω) + G j * (ε 1 ω * ε 1 ω) := by
      intro ω
      rw [hstep 0 j ω, mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · ring
    simp_rw [e]
    have i1 : ∀ k, Integrable (fun ω => ε 1 ω * s 0 k ω) μ := fun k => (hε 1).integrable_mul (hs 0 k)
    have i2 : Integrable (fun ω => ε 1 ω * ε 1 ω) μ := (hε 1).integrable_mul (hε 1)
    rw [integral_add (integrable_finsetSum _ fun k _ => (i1 k).const_mul _) (i2.const_mul _),
      integral_finsetSum _ fun k _ => (i1 k).const_mul _, integral_const_mul, hunit 1]
    simp_rw [integral_const_mul]
    rw [Finset.sum_eq_zero fun k _ => by rw [horth 0 0 le_rfl k, mul_zero], zero_add, mul_one]
  rw [zero_add] at k1
  rw [hP 1, k2, k3, ← Matrix.mul_assoc] at k1
  rw [k1]
  rfl

end State

/-! ## Part 5: the two-class construction -/

section TwoClass

/-- Budget `a + κ (w₁ / (1 - r₁) + w₂ / (1 - r₂))` of two classes. -/
noncomputable def budget2 (a κ w1 r1 w2 r2 : ℝ) : ℝ := a + κ * (w1 / (1 - r1) + w2 / (1 - r2))

/-- Moment `w₁ r₁^m + w₂ r₂^m` of two classes. -/
def moment2 (w1 r1 w2 r2 : ℝ) (m : ℕ) : ℝ := w1 * r1 ^ m + w2 * r2 ^ m

/-- **Matched moments.** The measures with nodes `r ± Δ / √3` and weights `(W / 2, W / 2)`, and with nodes
`(r - Δ, r + Δ / 3)` and weights `(W / 4, 3 W / 4)`, have the same moments of orders zero to two. Their third moments
differ by `(2 / 9) W Δ³`. -/
theorem two_class_moments (W r Δ : ℝ) :
    (∀ m ≤ 2, moment2 (W / 2) (r - Δ / √3) (W / 2) (r + Δ / √3) m =
      moment2 (W / 4) (r - Δ) (3 * W / 4) (r + Δ / 3) m) ∧
    moment2 (W / 2) (r - Δ / √3) (W / 2) (r + Δ / √3) 3 -
      moment2 (W / 4) (r - Δ) (3 * W / 4) (r + Δ / 3) 3 = 2 / 9 * W * Δ ^ 3 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : (Δ / √3) ^ 2 = Δ ^ 2 / 3 := by rw [div_pow, h3]
  set y := Δ / √3
  constructor
  · intro m hm
    unfold moment2
    interval_cases m
    · ring
    · ring
    · linear_combination W * hs
  · unfold moment2
    linear_combination 3 * W * r * hs

/-- Response of prices to a unit shock at date zero when the classes have moments `K m = ∑ w_i r_i^m`. -/
def IsResponse (a κ : ℝ) (K : ℕ → ℝ) (h : ℕ → ℝ) : Prop :=
  h 0 = 1 ∧ ∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ Finset.range (t + 1), K (t - j) * h j

/-- **Responses.** If two populations have the same moments through order two, their price responses agree at dates
zero to three, and at date four they differ by `κ` times the difference of the third moments. -/
theorem response_difference {a κ : ℝ} {K K' h h' : ℕ → ℝ} (hK : ∀ m ≤ 2, K m = K' m) (H : IsResponse a κ K h)
    (H' : IsResponse a κ K' h') : (∀ t ≤ 3, h t = h' t) ∧ h 4 - h' 4 = κ * (K 3 - K' 3) := by
  have k0 := hK 0 (by norm_num)
  have k1 := hK 1 (by norm_num)
  have k2 := hK 2 le_rfl
  have e0 : h 0 = h' 0 := H.1.trans H'.1.symm
  have e1 : h 1 = h' 1 := by
    rw [H.2 0, H'.2 0]
    simp [k0, e0]
  have e2 : h 2 = h' 2 := by
    rw [H.2 1, H'.2 1]
    simp [Finset.sum_range_succ, k0, k1, e0, e1]
  have e3 : h 3 = h' 3 := by
    rw [H.2 2, H'.2 2]
    simp [Finset.sum_range_succ, k0, k1, k2, e0, e1, e2]
  refine ⟨fun t ht => ?_, ?_⟩
  · interval_cases t <;> assumption
  · rw [H.2 3, H'.2 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, Nat.sub_self, zero_add,
      show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, k0, k1, k2, e1, e2, e3, e0, H'.1]
    ring

/-- The price response difference of the construction starts at order `Δ³`, with coefficient `(2 / 9) κ W`. -/
theorem two_class_response {a κ W r Δ : ℝ} {h h' : ℕ → ℝ}
    (H : IsResponse a κ (moment2 (W / 2) (r - Δ / √3) (W / 2) (r + Δ / √3)) h)
    (H' : IsResponse a κ (moment2 (W / 4) (r - Δ) (3 * W / 4) (r + Δ / 3)) h') :
    (∀ t ≤ 3, h t = h' t) ∧ h 4 - h' 4 = 2 / 9 * κ * W * Δ ^ 3 := by
  obtain ⟨m1, m2⟩ := two_class_moments W r Δ
  obtain ⟨k1, k2⟩ := response_difference m1 H H'
  refine ⟨k1, ?_⟩
  rw [k2, m2]
  ring

/-- **The decision margin does not vanish.** After the class with the larger memory is halted, the budgets tend to `a
+ κ W / (2 (1 - r))` and `a + κ W / (4 (1 - r))` as `Δ → 0`. The ceiling `a + 3 κ W / (8 (1 - r))` lies strictly
between the limits, and for all small positive `Δ` both budgets stay on their side of it by at least a fixed margin.
-/
theorem two_class_limits {a κ W r : ℝ} (hκ : 0 < κ) (hW : 0 < W) (hr : r < 1) :
    let post0 := fun Δ : ℝ => a + κ * (W / 2 / (1 - (r - Δ / √3)))
    let post1 := fun Δ : ℝ => a + κ * (W / 4 / (1 - (r - Δ)))
    let sbar := a + 3 * κ * W / (8 * (1 - r))
    Tendsto post0 (𝓝[>] 0) (𝓝 (a + κ * W / (2 * (1 - r)))) ∧
    Tendsto post1 (𝓝[>] 0) (𝓝 (a + κ * W / (4 * (1 - r)))) ∧
    a + κ * W / (4 * (1 - r)) < sbar ∧ sbar < a + κ * W / (2 * (1 - r)) ∧
    ∃ η > 0, ∀ᶠ Δ in 𝓝[>] (0 : ℝ), post1 Δ + η ≤ sbar ∧ sbar + η ≤ post0 Δ := by
  intro post0 post1 sbar
  have h1 : 0 < 1 - r := by linarith
  have t0 : Tendsto post0 (𝓝[>] 0) (𝓝 (a + κ * W / (2 * (1 - r)))) := by
    have c : ContinuousAt post0 0 := by
      have : (1 - (r - 0 / √3)) ≠ 0 := by simpa using h1.ne'
      fun_prop (disch := assumption)
    have e : post0 0 = a + κ * W / (2 * (1 - r)) := by
      simp only [post0, zero_div, sub_zero]
      field_simp
    rw [← e]
    exact c.tendsto.mono_left nhdsWithin_le_nhds
  have t1 : Tendsto post1 (𝓝[>] 0) (𝓝 (a + κ * W / (4 * (1 - r)))) := by
    have c : ContinuousAt post1 0 := by
      have : (1 - (r - 0)) ≠ 0 := by simpa using h1.ne'
      fun_prop (disch := assumption)
    have e : post1 0 = a + κ * W / (4 * (1 - r)) := by
      simp only [post1, sub_zero]
      field_simp
    rw [← e]
    exact c.tendsto.mono_left nhdsWithin_le_nhds
  set q := κ * W / (8 * (1 - r)) with hq
  have hqpos : 0 < q := by positivity
  have l0 : a + κ * W / (2 * (1 - r)) = sbar + q := by
    simp only [sbar, hq]
    field_simp
    ring
  have l1 : a + κ * W / (4 * (1 - r)) = sbar - q := by
    simp only [sbar, hq]
    field_simp
    ring
  refine ⟨t0, t1, by rw [l1]; linarith, by rw [l0]; linarith, q / 2, by positivity, ?_⟩
  rw [l0] at t0
  rw [l1] at t1
  filter_upwards [t0.eventually (lt_mem_nhds (show sbar + q / 2 < sbar + q by linarith)),
    t1.eventually (gt_mem_nhds (show sbar - q < sbar - q / 2 by linarith))] with Δ a0 a1
  exact ⟨by linarith, by linarith⟩

/-- **The printed pair** `a = 0.3`, `κ = 0.5`, `W = 0.2`, `r = 0.5`, `Δ = 0.05`, ceiling `0.375`. The class with the
larger memory has the larger activity `w / (1 - r)` in both economies. Both budgets are below one. Halting that class
leaves a budget above the ceiling in economy 0 and below it in economy 1; scaling all feedback by `1 / 3` meets the
ceiling in both. These are the hypotheses of `appendix_T1_2`. -/
theorem printed_pair :
    let y : ℝ := 1 / 20 / √3
    let S0 := budget2 (3 / 10) (1 / 2) (1 / 10) (1 / 2 - y) (1 / 10) (1 / 2 + y)
    let S1 := budget2 (3 / 10) (1 / 2) (1 / 20) (1 / 2 - 1 / 20) (3 / 20) (1 / 2 + 1 / 60)
    let post0 := budget2 (3 / 10) (1 / 2) (1 / 10) (1 / 2 - y) 0 (1 / 2 + y)
    let post1 := budget2 (3 / 10) (1 / 2) (1 / 20) (1 / 2 - 1 / 20) 0 (1 / 2 + 1 / 60)
    (1 / 10 / (1 - (1 / 2 - y)) < 1 / 10 / (1 - (1 / 2 + y)) ∧
      (1 / 20 : ℝ) / (1 - (1 / 2 - 1 / 20)) < 3 / 20 / (1 - (1 / 2 + 1 / 60))) ∧
    (S0 < 1 ∧ S1 < 1) ∧ (3 / 8 < post0 ∧ post1 ≤ 3 / 8) ∧
    (3 / 10 + 1 / 3 * (S0 - 3 / 10) ≤ 3 / 8 ∧ 3 / 10 + 1 / 3 * (S1 - 3 / 10) ≤ 3 / 8) ∧
    (|S0 - 5007 / 10000| ≤ 1 / 20000 ∧ |S1 - 5006 / 10000| ≤ 1 / 20000 ∧
      |post0 - 3945 / 10000| ≤ 1 / 20000 ∧ |post1 - 3455 / 10000| ≤ 1 / 20000) := by
  intro y S0 S1 post0 post1
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have l1 : (173 / 100 : ℝ) < √3 := by nlinarith
  have l2 : √3 < (1733 / 1000 : ℝ) := by nlinarith
  have y1 : (2885 / 100000 : ℝ) < y := by
    rw [lt_div_iff₀ hs0]
    nlinarith
  have y2 : y < (2891 / 100000 : ℝ) := by
    rw [div_lt_iff₀ hs0]
    nlinarith
  have d1 : 0 < 1 - (1 / 2 - y) := by linarith
  have d2 : 0 < 1 - (1 / 2 + y) := by linarith
  have u1 : 1 / 10 / (1 - (1 / 2 - y)) < (18910 / 100000 : ℝ) := by rw [div_lt_iff₀ d1]; nlinarith
  have u2 : (18906 / 100000 : ℝ) < 1 / 10 / (1 - (1 / 2 - y)) := by rw [lt_div_iff₀ d1]; nlinarith
  have u3 : 1 / 10 / (1 - (1 / 2 + y)) < (21228 / 100000 : ℝ) := by rw [div_lt_iff₀ d2]; nlinarith
  have u4 : (21224 / 100000 : ℝ) < 1 / 10 / (1 - (1 / 2 + y)) := by rw [lt_div_iff₀ d2]; nlinarith
  have hS0 : S0 = 3 / 10 + 1 / 2 * (1 / 10 / (1 - (1 / 2 - y)) + 1 / 10 / (1 - (1 / 2 + y))) := rfl
  have hp0 : post0 = 3 / 10 + 1 / 2 * (1 / 10 / (1 - (1 / 2 - y))) := by
    simp only [post0, budget2, zero_div, add_zero]
  have hS1 : S1 = 3 / 10 + 1 / 2 * (1 / 11 + 9 / 29) := by
    simp only [S1, budget2]
    norm_num
  have hp1 : post1 = 3 / 10 + 1 / 22 := by
    simp only [post1, budget2]
    norm_num
  rw [hS0, hp0, hS1, hp1]
  refine ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, by norm_num⟩, ⟨by linarith, by norm_num⟩,
    ⟨by linarith, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> norm_num
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> norm_num

end TwoClass

/-! ## Part 6: when records are worth nothing -/

section Worthless

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Loss table from opportunity costs `c`, the penalty `π` and the budgets `S` that the actions leave. -/
noncomputable def costTable (c : Fin 2 → Action → ℝ) (π sbar : ℝ) (S : Fin 2 → Action → ℝ) (i : Fin 2) (a : Action) :
    ℝ := actionLoss (c i a) π (S i a) sbar

/-- **When reports are worth nothing** (Main Section 7.7). One common cut meets the ceiling in both markets, a halt that
complies costs at least as much as the cut, and where the halt breaches, the penalty covers the opportunity cost that it
saves relative to the cut. Then the cut is at least as good in both markets and every record has excess loss zero. -/
theorem records_worth_nothing {c : Fin 2 → Action → ℝ} {π sbar : ℝ} {S : Fin 2 → Action → ℝ}
    (hcut : ∀ i, S i .throttle ≤ sbar) (hcomply : ∀ i, S i .halt ≤ sbar → c i .throttle ≤ c i .halt) (hπ : 0 ≤ π)
    (hbreach : ∀ i, sbar < S i .halt → c i .throttle - c i .halt ≤ π) (P : Fin 2 → Measure Ω)
    [∀ i, IsProbabilityMeasure (P i)] :
    (∀ i, costTable c π sbar S i .throttle ≤ costTable c π sbar S i .halt) ∧
      bestLoss (1 / 2) (excess (costTable c π sbar S)) P = 0 := by
  have h : ∀ i, costTable c π sbar S i .throttle ≤ costTable c π sbar S i .halt := by
    intro i
    rcases le_or_gt (S i .halt) sbar with hs | hs
    · exact throttle_loss_le_complying_halt (hcut i) hs (hcomply i hs)
    · exact throttle_loss_le_breaching_halt (hcut i) hs (max_le hπ (hbreach i hs))
  refine ⟨h, (bestLoss_common (by norm_num) (a := .throttle) (fun i a' => ?_) P).2⟩
  cases a'
  · exact le_rfl
  · exact h i

/-- The example of the same paragraph: budget `0.50`, ceiling `0.375`, penalty `0.01`, a cut that costs `0.125`, and
halts that remove `0.15` in one market and `0.11` in the other. Knowing the market is worth `0.0025`. -/
theorem small_penalty_example :
    let c : Fin 2 → Action → ℝ := ![fun a => if a = .halt then 15 / 100 else 1 / 8,
      fun a => if a = .halt then 11 / 100 else 1 / 8]
    let l := costTable c (1 / 100) (3 / 8) fun i a => 1 / 2 - c i a
    bestLoss (1 / 2) l (fun _ => Measure.dirac ()) -
      bestLoss (1 / 2) l (fun i : Fin 2 => Measure.dirac i) = 25 / 10000 := by
  intro c l
  have e0 : gap0 l = 25 / 1000 := by
    simp only [gap0, l, c, costTable, actionLoss]
    norm_num
  have e1 : gap1 l = 5 / 1000 := by
    simp only [gap1, l, c, costTable, actionLoss]
    norm_num
  have h0 : 0 ≤ gap0 l := by rw [e0]; norm_num
  have h1 : 0 ≤ gap1 l := by rw [e1]; norm_num
  have r0 := lawRisk_same h0 h1 (fun _ => Measure.dirac ()) rfl
  have r1 := lawRisk_revealing h0 h1 (fun i : Fin 2 => Measure.dirac i) (A := {1}) (MeasurableSet.singleton _)
    (by simp) (by simp)
  rw [bestLoss_half _ h0 h1, bestLoss_half _ h0 h1, r0, r1, e0, e1]
  norm_num

/-- Waiting does not create value either: when one action is at least as good in both markets and the fee is
nonnegative, no purchase rule does better than the prices alone. -/
theorem waiting_common {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] {l : Fin 2 → Action → ℝ} {a : Action}
    (ha : ∀ i a', l i a ≤ l i a') {ψ : ℝ} (hψ : 0 ≤ ψ) (Q : Fin 2 → Measure (X × V))
    [∀ i, IsProbabilityMeasure (Q i)] {β : X → ℝ} (hβ : Measurable β) (h01 : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    (κ0 : Kernel X Action) [IsMarkovKernel κ0] (κ1 : Kernel (X × V) Action) [IsMarkovKernel κ1] :
    bestLoss (1 / 2) l (priceLaw Q) ≤ waitingLoss (1 / 2) l ψ Q β κ0 κ1 := by
  have hq : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  rw [bestLoss_eq_excess, (bestLoss_common hq ha (priceLaw Q)).2, add_zero]
  have key : ∀ i, lowestLoss l i ≤
      ∫ z, ((1 - β z.1) * ∫ a, l i a ∂κ0 z.1 + β z.1 * (ψ + ∫ a, l i a ∂κ1 z)) ∂Q i := by
    intro i
    have m0 := measurable_haltProb κ0
    have m1 := measurable_haltProb κ1
    have hle : ∀ a', lowestLoss l i ≤ l i a' := fun a' => by
      cases a'
      · exact min_le_left _ _
      · exact min_le_right _ _
    have low : ∀ t ∈ Icc (0 : ℝ) 1, lowestLoss l i ≤ l i .halt * t + l i .throttle * (1 - t) := fun t ht => by
      have a1 := mul_le_mul_of_nonneg_right (hle .halt) ht.1
      have a2 := mul_le_mul_of_nonneg_right (hle .throttle) (sub_nonneg.2 ht.2)
      linarith
    have up : ∀ t ∈ Icc (0 : ℝ) 1, l i .halt * t + l i .throttle * (1 - t) ≤ |l i .halt| + |l i .throttle| :=
      fun t ht => by
        have a1 := mul_le_mul_of_nonneg_right (le_abs_self (l i .halt)) ht.1
        have a2 := mul_le_mul_of_nonneg_right (le_abs_self (l i .throttle)) (sub_nonneg.2 ht.2)
        have a3 := mul_le_of_le_one_right (abs_nonneg (l i .halt)) ht.2
        have a4 := mul_le_of_le_one_right (abs_nonneg (l i .throttle)) (by linarith [ht.1] : 1 - t ≤ 1)
        linarith
    simp_rw [integral_action]
    set U := |l i .halt| + |l i .throttle|
    have lo : ∀ z : X × V, lowestLoss l i ≤
        (1 - β z.1) * (l i .halt * haltProb κ0 z.1 + l i .throttle * (1 - haltProb κ0 z.1)) +
          β z.1 * (ψ + (l i .halt * haltProb κ1 z + l i .throttle * (1 - haltProb κ1 z))) := fun z => by
      have a1 := mul_le_mul_of_nonneg_left (low _ (haltProb_mem κ0 z.1)) (sub_nonneg.2 (h01 z.1).2)
      have a2 := mul_le_mul_of_nonneg_left (low _ (haltProb_mem κ1 z)) (h01 z.1).1
      have a3 := mul_nonneg (h01 z.1).1 hψ
      linarith
    have hi : ∀ z : X × V,
        (1 - β z.1) * (l i .halt * haltProb κ0 z.1 + l i .throttle * (1 - haltProb κ0 z.1)) +
          β z.1 * (ψ + (l i .halt * haltProb κ1 z + l i .throttle * (1 - haltProb κ1 z))) ≤ U + ψ := fun z => by
      have a1 := mul_le_mul_of_nonneg_left (up _ (haltProb_mem κ0 z.1)) (sub_nonneg.2 (h01 z.1).2)
      have a2 := mul_le_mul_of_nonneg_left (up _ (haltProb_mem κ1 z)) (h01 z.1).1
      have a3 := mul_le_of_le_one_left hψ (h01 z.1).2
      linarith
    have hF : Integrable (fun z : X × V =>
        (1 - β z.1) * (l i .halt * haltProb κ0 z.1 + l i .throttle * (1 - haltProb κ0 z.1)) +
          β z.1 * (ψ + (l i .halt * haltProb κ1 z + l i .throttle * (1 - haltProb κ1 z)))) (Q i) := by
      refine integrable_bdd (by fun_prop) (C := max (|lowestLoss l i|) (U + ψ)) fun z => abs_le.2 ⟨?_, ?_⟩
      · have a1 := neg_abs_le (lowestLoss l i)
        have a2 := le_max_left (|lowestLoss l i|) (U + ψ)
        linarith [lo z]
      · exact (hi z).trans (le_max_right _ _)
    have k := integral_mono (integrable_const (lowestLoss l i)) hF lo
    simpa using k
  have k0 := key 0
  have k1 := key 1
  unfold waitingLoss
  linarith

end Worthless

/-! ## Part 7: exact test cases -/

section Tests

variable {Ω : Type*} [MeasurableSpace Ω]

/-- TH87-1: with gaps `(-1, 1)`, `(0, 1)`, `(1, -1)`, `(1, 0)` and `(0, 0)` every record has excess loss zero. -/
theorem test_one_action {b : ℝ × ℝ} (hb : b ∈ ({(-1, 1), (0, 1), (1, -1), (1, 0), (0, 0)} : Set (ℝ × ℝ)))
    (P : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (P i)] :
    bestLoss (1 / 2) (excess (gapTable b.1 b.2)) P = 0 := by
  have hq : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hc : ∃ a, ∀ i a', gapTable b.1 b.2 i a ≤ gapTable b.1 b.2 i a' := by
    simp only [mem_insert_iff, mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact ⟨.halt, fun i a' => by fin_cases i <;> cases a' <;> norm_num [gapTable]⟩
    · exact ⟨.halt, fun i a' => by fin_cases i <;> cases a' <;> norm_num [gapTable]⟩
    · exact ⟨.throttle, fun i a' => by fin_cases i <;> cases a' <;> norm_num [gapTable]⟩
    · exact ⟨.throttle, fun i a' => by fin_cases i <;> cases a' <;> norm_num [gapTable]⟩
    · exact ⟨.throttle, fun i a' => by fin_cases i <;> cases a' <;> norm_num [gapTable]⟩
  obtain ⟨a, ha⟩ := hc
  exact (bestLoss_common hq ha P).2

/-- TH87-2: with gaps `(-1, -1)` (halt right in market 0, throttle right in market 1) a record that shows the market is
worth `1 / 2` at equal priors. -/
theorem test_reversed :
    bestLoss (1 / 2) (gapTable (-1) (-1)) (fun _ => Measure.dirac ()) -
      bestLoss (1 / 2) (gapTable (-1) (-1)) (fun i : Fin 2 => Measure.dirac i) = 1 / 2 := by
  have h0 : gap0 (gapTable (-1) (-1)) ≤ 0 := by rw [gap0_gapTable]; norm_num
  have h1 : gap1 (gapTable (-1) (-1)) ≤ 0 := by rw [gap1_gapTable]; norm_num
  have r0 := lawRisk_same (b0 := 1) (b1 := 1) zero_le_one zero_le_one (fun _ => Measure.dirac ()) rfl
  have r1 := lawRisk_revealing (b0 := 1) (b1 := 1) zero_le_one zero_le_one (fun i : Fin 2 => Measure.dirac i)
    (A := {1}) (MeasurableSet.singleton _) (by simp) (by simp)
  rw [bestLoss_eq_excess, bestLoss_eq_excess (fun i : Fin 2 => Measure.dirac i), bestLoss_reversed _ h0 h1,
    bestLoss_reversed _ h0 h1, gap0_gapTable, gap1_gapTable, neg_neg, r0, r1]
  norm_num

/-- TH87-3: an empty report adds nothing to any price record. (For duplicates see `duplicate_report`, for a report that
shows the market `lawRisk_revealing`.) -/
theorem test_empty_report {b0 b1 : ℝ} (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (Q : Fin 2 → Measure (Ω × Unit))
    [∀ i, IsProbabilityMeasure (Q i)] : lawRisk b0 b1 (priceLaw Q) = lawRisk b0 b1 Q :=
  lawRisk_map_leftInverse (T := Prod.fst) (G := fun x => (x, ())) measurable_fst (by fun_prop) (fun _ => rfl) h0 h1 Q

/-- TH87-4: prices that say nothing, a report that shows the market, and gaps `(1, 1)`. The break-even fee is `1 / 2`: a
fee of `1 / 4` lowers expected loss, `1 / 2` leaves it unchanged, `3 / 4` raises it. -/
theorem test_fee :
    let l := gapTable 1 1
    let Q : Fin 2 → Measure (Unit × Fin 2) := fun i => Measure.dirac ((), i)
    bestLoss (1 / 2) l Q + 1 / 4 < bestLoss (1 / 2) l (priceLaw Q) ∧
      bestLoss (1 / 2) l Q + 1 / 2 = bestLoss (1 / 2) l (priceLaw Q) ∧
      bestLoss (1 / 2) l (priceLaw Q) < bestLoss (1 / 2) l Q + 3 / 4 := by
  intro l Q
  have g0 : gap0 l = 1 := gap0_gapTable 1 1
  have g1 : gap1 l = 1 := gap1_gapTable 1 1
  have h0 : 0 ≤ gap0 l := by rw [g0]; norm_num
  have h1 : 0 ≤ gap1 l := by rw [g1]; norm_num
  have : ∀ i, IsProbabilityMeasure (Q i) := fun i => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ((), i)))
  have r0 : lawRisk (gap0 l) (gap1 l) (priceLaw Q) = min (gap0 l) (gap1 l) / 2 := by
    refine lawRisk_same h0 h1 _ ?_
    simp only [priceLaw, Q]
    rw [Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_fst]
  have r1 : lawRisk (gap0 l) (gap1 l) Q = 0 := by
    refine lawRisk_revealing h0 h1 Q (A := Prod.snd ⁻¹' {1}) (measurable_snd (MeasurableSet.singleton _)) ?_ ?_
    · simp [Q]
    · simp [Q]
  rw [bestLoss_half (priceLaw Q) h0 h1, bestLoss_half Q h0 h1, r0, r1, g0, g1]
  norm_num

/-- TH87-5: at prior probability zero or one the posterior is zero or one almost surely, whatever the record. Records
with a vanishing averaged density are covered by `posterior_eq_ratio`, which allows any value there. -/
theorem test_degenerate_prior (Q : Fin 2 → Measure Ω) [∀ i, IsProbabilityMeasure (Q i)] :
    posterior 0 Q id =ᵐ[jointLaw 0 Q] (fun _ => 0) ∧ posterior 1 Q id =ᵐ[jointLaw 1 Q] fun _ => 1 := by
  have h : HasDensities (Q 0 + Q 1) ![rdens (Q 0) (Q 0 + Q 1), rdens (Q 1) (Q 0 + Q 1)] fun i => (Q i).map id := by
    simpa [Measure.map_id] using hasDensities_sum Q
  constructor
  · filter_upwards [posterior_eq_ratio (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1) measurable_id h 0] with w hw
    rw [hw]
    unfold posteriorRatio
    split_ifs <;> simp
  · filter_upwards [posterior_eq_ratio (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1) measurable_id h 1] with w hw
    rw [hw]
    unfold posteriorRatio
    split_ifs with hm
    · rfl
    · unfold mixDensity at hm ⊢
      simp only [sub_self, zero_mul, one_mul, zero_add] at hm ⊢
      exact div_self hm

/-- The hypotheses of `appendix_T1_2` are met by the printed two-class pair. -/
theorem T1_2_hypotheses_met : ∃ (sbar : ℝ) (budget : Fin 2 → Action → ℝ), sbar < budget 0 .halt ∧
    budget 0 .throttle ≤ sbar ∧ budget 1 .halt ≤ sbar ∧ budget 1 .throttle ≤ sbar := by
  obtain ⟨-, -, ⟨h0, h1⟩, ⟨u0, u1⟩, -⟩ := printed_pair
  exact ⟨3 / 8, ![fun a => if a = .halt then _ else _, fun a => if a = .halt then _ else _], h0, u0, h1, u1⟩

end Tests

end Paper1Revision87
