import PublicationRevision95h10

/-!
# Paper 1, Revision 95H, part 11: the rate from response records and a reference sample, under their laws

* `depthOf`: the number of dates used, of order `1 + log(1/ε)` with `ε = σ/√N`; `depth_facts`.
* `tap_events`: the events of the response records.
* `tapEstimate`: the estimator; `tap_rate`: its error exceeds `C (n^{-1/2} + σ N^{-1/2})` with probability at most `δ`.
-/

open MeasureTheory ProbabilityTheory Filter Set PowerSeries
open scoped BigOperators Topology Matrix NNReal ENNReal MatrixOrder InnerProductSpace

namespace Paper1Revision95H

open Paper1Revision95B (priceResp)

section Depth

/-- The number of dates for the noise level `ε`. -/
noncomputable def depthOf (q ε : ℝ) : ℕ := ⌈Real.log (1/ε)/Real.log (1/q)⌉₊+1

theorem depth_facts {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ∃ C₂ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    q^(depthOf q ε) ≤ ε ∧ ((depthOf q ε:ℝ)+1)^2*ε ≤ C₂ ∧
      (depthOf q ε:ℝ)+1 ≤ (3+1/Real.log (1/q))*(1+Real.log (1/ε)) := by
  set lq := Real.log (1/q) with hlq
  have hlq0 : 0 < lq := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  refine ⟨4*(3+1/lq)^2, by positivity, fun ε hε hε1 => ?_⟩
  set L := Real.log (1/ε) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hεL : ε = Real.exp (-L) := by rw [hL, one_div, Real.log_inv, neg_neg, Real.exp_log hε]
  have hqL : q = Real.exp (-lq) := by rw [hlq, one_div, Real.log_inv, neg_neg, Real.exp_log hq0]
  have hd1 : L/lq ≤ (depthOf q ε:ℝ) := by
    unfold depthOf; push_cast
    linarith [Nat.le_ceil (L/lq)]
  have hd2 : (depthOf q ε:ℝ)+1 ≤ L/lq+3 := by
    unfold depthOf; push_cast
    have := (Nat.ceil_lt_add_one (div_nonneg hL0 hlq0.le)).le
    linarith
  have hd3 : (depthOf q ε:ℝ)+1 ≤ (3+1/lq)*(1+L) := by
    refine hd2.trans ?_
    have e : (3+1/lq)*(1+L) = L/lq+3+(1/lq+3*L) := by field_simp; ring
    rw [e]
    have : 0 ≤ 1/lq+3*L := by positivity
    linarith
  refine ⟨?_, ?_, hd3⟩
  · rw [div_le_iff₀ hlq0] at hd1
    have hp (k : ℕ) : q^k = Real.exp (-(k*lq)) := by
      calc q^k = (Real.exp (-lq))^k := by rw [← hqL]
        _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
    calc q^(depthOf q ε) = Real.exp (-((depthOf q ε : ℕ)*lq)) := hp _
      _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := hεL.symm
  · have h1 : 1+L ≤ 2*Real.exp (L/2) := by linarith [Real.add_one_le_exp (L/2)]
    have h2 : (1+L)^2 ≤ 4*Real.exp L := by
      calc (1+L)^2 ≤ (2*Real.exp (L/2))^2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring_nf
    have h3 : Real.exp L*ε = 1 := by rw [hεL, ← Real.exp_add]; simp
    calc ((depthOf q ε:ℝ)+1)^2*ε ≤ ((3+1/lq)*(1+L))^2*ε :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd3 2) hε.le
      _ = (3+1/lq)^2*((1+L)^2*ε) := by ring
      _ ≤ (3+1/lq)^2*(4*Real.exp L*ε) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hε.le) (by positivity)
      _ = 4*(3+1/lq)^2*(Real.exp L*ε) := by ring
      _ = _ := by rw [h3, mul_one]

end Depth

section Events

variable {ι : Type*} [Fintype ι] {Sb rb : ℝ} {w r : ι → ℝ} {a κ : ℝ}

/-- **Events of the response records.** `c` has absolute sums at most `A`; `M < T` coefficients are used. -/
theorem tap_events {N T M : ℕ} (hN : 0 < N) (hMT : M < T) (hL : LoopClass Sb rb Finset.univ w r a κ) (hSb0 : 0 ≤ Sb)
    (hSb1 : Sb < 1) (hrb0 : 0 ≤ rb) (hrb1 : rb < 1) (σ : ℝ≥0) {c : ℝ⟦X⟧} {A β : ℝ} (hc : ∀ M, pn 1 M c ≤ A)
    (hβ : 0 < β) (hsmall : ((M:ℝ)+1)*(σ/Real.sqrt N/κ)/β ≤ 1/4) :
    (tapLaw N T (priceResp a κ w r) σ).real {Y | ¬
      (|∑ m ∈ Finset.range M, coeff m c*(tapTheta κ a (tapMean N T Y) m-loopTheta Finset.univ w r κ m)| ≤
          4*A*(σ/Real.sqrt N/κ)/β+16*A*(((M:ℝ)+1)*(σ/Real.sqrt N/κ)/β)^2 ∧
        ∀ m < M, |tapTheta κ a (tapMean N T Y) m-loopTheta Finset.univ w r κ m| ≤
          8*(((M:ℝ)+1)*(σ/Real.sqrt N/κ)/β))} ≤ 2*β := by
  classical
  set Q := tapLaw N T (priceResp a κ w r) σ with hQ
  set ε := (σ:ℝ)/Real.sqrt N/κ with hε
  have hκ := hL.κ0
  have hε0 : 0 ≤ ε := by positivity
  set υ := priceResp a κ w r with hυ
  set Z := tapSeries κ υ with hZ
  let D : (Fin N × Fin T → ℝ) → ℝ⟦X⟧ := fun Y => tapSeries κ (tapMean N T Y)-Z
  have hDc (Y : Fin N × Fin T → ℝ) (t : ℕ) : coeff t (D Y) = if t = 0 then 0 else (tapMean N T Y t-υ t)/κ := by
    simp only [D, hZ]; unfold tapSeries
    rw [map_sub, coeff_mk, coeff_mk]; split_ifs
    · ring
    · rw [sub_div]
  have hDi (t : ℕ) (ht : t < T) : Integrable (fun Y => coeff t (D Y)) Q ∧ ∫ Y, |coeff t (D Y)| ∂Q ≤ ε := by
    simp only [hDc]
    split_ifs
    · refine ⟨integrable_const _, ?_⟩; simp [hε0]
    · obtain ⟨h1, h2⟩ := tapMean_error hN υ σ t ht
      refine ⟨h1.div_const κ, ?_⟩
      simp only [abs_div, abs_of_pos hκ]
      rw [integral_div]
      exact div_le_div_of_nonneg_right h2 hκ.le
  set U := Z⁻¹*Z⁻¹ with hU
  have hUpn (M : ℕ) : pn 1 M U ≤ 4 := by
    have h1 := tapInverse_pn hL hSb0 hSb1 hrb0 hrb1 M
    refine (pn_mul zero_le_one M _ _).trans ?_
    have h2 := pn_nonneg zero_le_one M Z⁻¹
    nlinarith
  -- the linear term
  have hlin (j : ℕ) (hj : j < T) : Integrable (fun Y => coeff j (U*D Y)) Q ∧ ∫ Y, |coeff j (U*D Y)| ∂Q ≤ 4*ε := by
    simp only [coeff_mul]
    have hk (p : ℕ × ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal j) : p.2 < T := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega
    have hi (p : ℕ × ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal j) :
        Integrable (fun Y => coeff p.1 U*coeff p.2 (D Y)) Q := (hDi p.2 (hk p hp)).1.const_mul _
    refine ⟨integrable_finsetSum _ hi, ?_⟩
    calc _ ≤ ∫ Y, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, |coeff p.1 U*coeff p.2 (D Y)| ∂Q :=
          integral_mono (integrable_finsetSum _ hi).abs (integrable_finsetSum _ fun p hp => (hi p hp).abs) fun Y =>
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, |coeff p.1 U| * ∫ Y, |coeff p.2 (D Y)| ∂Q := by
          rw [integral_finsetSum _ fun p hp => (hi p hp).abs]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← integral_const_mul]; simp only [abs_mul]
      _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, |coeff p.1 U| * ε := Finset.sum_le_sum fun p hp =>
          mul_le_mul_of_nonneg_left (hDi p.2 (hk p hp)).2 (abs_nonneg _)
      _ = pn 1 (j+1) U*ε := by
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          unfold pn; simp only [one_pow, mul_one]; rw [Finset.sum_mul]
      _ ≤ 4*ε := mul_le_mul_of_nonneg_right (hUpn _) hε0
  let S1 : (Fin N × Fin T → ℝ) → ℝ := fun Y => ∑ m ∈ Finset.range M, |coeff m c| * |coeff (m+1) (U*D Y)|
  have hS1i (m : ℕ) (hm : m ∈ Finset.range M) : Integrable (fun Y => |coeff m c| * |coeff (m+1) (U*D Y)|) Q :=
    (hlin (m+1) (by have := Finset.mem_range.mp hm; omega)).1.abs.const_mul _
  have hS1 : Integrable S1 Q ∧ ∫ Y, S1 Y ∂Q ≤ 4*A*ε := by
    refine ⟨integrable_finsetSum _ hS1i, ?_⟩
    simp only [S1]
    rw [integral_finsetSum _ hS1i]
    calc _ ≤ ∑ m ∈ Finset.range M, |coeff m c| * (4*ε) := Finset.sum_le_sum fun m hm => by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hlin (m+1) (by have := Finset.mem_range.mp hm; omega)).2 (abs_nonneg _)
      _ = pn 1 M c*(4*ε) := by unfold pn; simp only [one_pow, mul_one]; rw [Finset.sum_mul]
      _ ≤ A*(4*ε) := mul_le_mul_of_nonneg_right (hc M) (by positivity)
      _ = _ := by ring
  let W : (Fin N × Fin T → ℝ) → ℝ := fun Y => pn 1 (M+1) (D Y)
  have hW : Integrable W Q ∧ ∫ Y, W Y ∂Q ≤ ((M:ℝ)+1)*ε := by
    have hi (t : ℕ) (ht : t ∈ Finset.range (M+1)) : Integrable (fun Y => |coeff t (D Y)| * 1^t) Q :=
      (hDi t (by have := Finset.mem_range.mp ht; omega)).1.abs.mul_const _
    refine ⟨integrable_finsetSum _ hi, ?_⟩
    simp only [W, pn]
    rw [integral_finsetSum _ hi]
    calc _ ≤ ∑ _t ∈ Finset.range (M+1), ε := Finset.sum_le_sum fun t ht => by
          simp only [one_pow, mul_one]; exact (hDi t (by have := Finset.mem_range.mp ht; omega)).2
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have k1 := markov_abs hS1.1 (fun Y => Finset.sum_nonneg fun _ _ => by positivity) hβ hS1.2
  have k2 := markov_abs hW.1 (fun Y => pn_nonneg zero_le_one _ _) hβ hW.2
  refine real_mono_imp ((union_two k1 k2).trans_eq (by ring)) fun Y hY => ?_
  obtain ⟨y1, y2⟩ := hY
  have hc0 (g : ℕ → ℝ) : constantCoeff (tapSeries κ g) ≠ 0 := by rw [tapSeries_const]; exact one_ne_zero
  obtain ⟨hex, -, hquad⟩ := tap_expansion (Z := Z) (Z' := tapSeries κ (tapMean N T Y)) (hc0 _) (hc0 _) (M := M+1)
    (tapInverse_pn hL hSb0 hSb1 hrb0 hrb1 (M+1)) (y2.trans hsmall)
  set R := (tapSeries κ (tapMean N T Y))⁻¹*(Z⁻¹*Z⁻¹)*((tapSeries κ (tapMean N T Y)-Z)*(tapSeries κ (tapMean N T Y)-Z))
    with hR
  set ω := ((M:ℝ)+1)*ε/β with hω
  have hWY : W Y ≤ ω := y2
  have hW0 : 0 ≤ W Y := pn_nonneg zero_le_one _ _
  have hω0 : 0 ≤ ω := hW0.trans hWY
  have hR1 : pn 1 (M+1) R ≤ 16*ω^2 := hquad.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW0 hWY 2) (by norm_num))
  have hRc (m : ℕ) (hm : m < M) : |coeff (m+1) R| ≤ 16*ω^2 := by
    refine le_trans ?_ hR1
    unfold pn
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun t => |coeff t R| * 1^t) (fun t _ => by positivity)
      (Finset.mem_range.mpr (by omega : m+1 < M+1)))
    simp
  have hdiff (m : ℕ) : tapTheta κ a (tapMean N T Y) m-loopTheta Finset.univ w r κ m =
      coeff (m+1) (U*D Y)-coeff (m+1) R := by
    rw [← tapTheta_true hκ.ne' w r a m]
    unfold tapTheta
    have h1 := congrArg (coeff (m+1)) hex
    rw [map_sub, map_add, map_neg] at h1
    have h2 : coeff (m+1) (Z⁻¹*Z⁻¹*(tapSeries κ (tapMean N T Y)-Z)) = coeff (m+1) (U*D Y) := rfl
    rw [h2] at h1
    linarith
  constructor
  · have e1 : ∑ m ∈ Finset.range M, coeff m c*(tapTheta κ a (tapMean N T Y) m-loopTheta Finset.univ w r κ m) =
        (∑ m ∈ Finset.range M, coeff m c*coeff (m+1) (U*D Y))-∑ m ∈ Finset.range M, coeff m c*coeff (m+1) R := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ => by rw [hdiff m]; ring
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) y1
      exact Finset.sum_congr rfl fun m _ => abs_mul _ _
    · calc _ ≤ ∑ m ∈ Finset.range M, |coeff m c| * (16*ω^2) := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun m hm => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hRc m (Finset.mem_range.mp hm)) (abs_nonneg _))
        _ = pn 1 M c*(16*ω^2) := by unfold pn; simp only [one_pow, mul_one]; rw [Finset.sum_mul]
        _ ≤ A*(16*ω^2) := mul_le_mul_of_nonneg_right (hc M) (by positivity)
        _ = _ := by ring
  · intro m hm
    rw [hdiff m]
    have h1 : |coeff (m+1) (U*D Y)| ≤ 4*ω := by
      have h2 : pn 1 (M+1) (U*D Y) ≤ 4*ω := (pn_mul zero_le_one _ _ _).trans
        (mul_le_mul (hUpn _) hWY hW0 (by norm_num))
      refine le_trans ?_ h2
      unfold pn
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun t => |coeff t (U*D Y)| * 1^t)
          (fun t _ => by positivity)
        (Finset.mem_range.mpr (by omega : m+1 < M+1)))
      simp
    have h3 := hRc m hm
    have h4 : 16*ω^2 ≤ 4*ω := by
      have : ω ≤ 1/4 := hsmall
      nlinarith
    exact (abs_sub _ _).trans (by linarith)

end Events

section Estimator

/-- **The estimator** from the averages of the response records and the sample covariances of the reference sample. -/
noncomputable def tapEstimate (B q α α' b μ : ℝ) (h : ℕ) (κ σ a : ℝ) (n N T : ℕ) (Y : Fin N × Fin T → ℝ)
    (z : Fin n → ℝ) : ℝ :=
  clip B (∑ m ∈ Finset.range (min (depthOf q (σ/Real.sqrt N)) (sieve n)),
    coeff m (fitted α α' b μ h (sampleCov n (sieve n) z))*tapTheta κ a (tapMean N T Y) m)

theorem tapEstimate_measurable (B q α α' b μ : ℝ) (h : ℕ) (κ σ a : ℝ) (n N T : ℕ) :
    Measurable fun p : (Fin N × Fin T → ℝ) × (Fin n → ℝ) => tapEstimate B q α α' b μ h κ σ a n N T p.1 p.2 := by
  unfold tapEstimate clip
  refine measurable_const.max (measurable_const.min (Finset.measurable_fun_sum _ fun m _ => ?_))
  refine ((fitted_measurable (fun k => sampleCov_measurable n (sieve n) k) α α' b μ h m).comp measurable_snd).mul ?_
  unfold tapTheta
  have h1 (k : ℕ) : Measurable fun p : (Fin N × Fin T → ℝ) × (Fin n → ℝ) => coeff k (tapSeries κ (tapMean N T p.1)) :=
      by
    unfold tapSeries; simp only [coeff_mk]; split_ifs
    · exact measurable_const
    · exact ((tapMean_measurable N T k).comp measurable_fst).div_const κ
  exact ((coeff_inv_measurable h1 (m+1)).neg).sub_const _

set_option maxHeartbeats 4000000 in
/-- **The rate from `N` response records and a reference sample of length `n`**, for their laws on any probability
space. The two records may depend on each other. -/
theorem tap_rate {Sb rb Γ ρ f₀ b κ : ℝ} (hSb0 : 0 ≤ Sb) (hSb1 : Sb < 1) (hrb0 : 0 ≤ rb) (hrb1 : rb < 1) (hΓ : 0 < Γ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hf : 0 < f₀) (hb : 0 < b) (hκ : 0 < κ) (h : ℕ) : ∃ μ₀ > 0, ∀ α α' : ℝ, ∃ B > 0,
    ∀ δ > 0,
      ∃ C > 0, ∀ μ, 0 ≤ μ → μ ≤ μ₀ → ∀ (n N T : ℕ) (σ : ℝ≥0), 1 ≤ n → 1 ≤ N → 0 < σ →
      depthOf (max rb (1/2)) (σ/Real.sqrt N) < T → ∀ γ, RefLaw Γ ρ f₀ γ →
      let c := fitted α α' b μ h γ
      AbsSum c ∧ constantCoeff (den b μ h γ) ≠ 0 ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] (w r : ι → ℝ)
          (a : ℝ)
        (Y : Ω → Fin N × Fin T → ℝ) (Z : Ω → EuclideanSpace ℝ (Fin n)), LoopClass Sb rb Finset.univ w r a κ →
        AEMeasurable Y P → AEMeasurable Z P → P.map Y = tapLaw N T (priceResp a κ w r) σ →
        P.map Z = multivariateGaussian 0 (Paper1Revision27.covarianceSection n (evenCov γ)) →
        P.real {ω | ¬ |tapEstimate B (max rb (1/2)) α α' b μ h κ σ a n N T (Y ω) (Z ω)-κ*∑ i, w i*ev (r i) c| ≤
          C*((Real.sqrt n)⁻¹+σ/Real.sqrt N)} ≤ δ := by
  set q := max rb (1/2) with hq
  have hq0 : 0 < q := lt_max_of_lt_right (by norm_num)
  have hq1 : q < 1 := max_lt hrb1 (by norm_num)
  have hrq : rb ≤ q := le_max_left _ _
  obtain ⟨μ₀, hμ₀, hfit⟩ := fitted_error hΓ hρ0 hρ1 hf hb h
  refine ⟨μ₀, hμ₀, fun α α' => ?_⟩
  obtain ⟨A, hA, hfit⟩ := hfit α α' rb hrb0 hrb1
  refine ⟨A*Sb+1, by positivity, fun δ hδ => ?_⟩
  set B := A*Sb+1 with hB
  have hB0 : 0 < B := by positivity
  set β := δ/3 with hβd
  have hβ : 0 < β := by positivity
  have h1ρ : 0 < 1-ρ := by linarith
  set K := 2*Γ/(1-ρ) with hKd
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨C₁, hC₁, n₀, hn₀, hnum⟩ := passive_numbers (A := A) (m := 1) (β := β) (Sb := 1) (rb := rb) (K := K) (Γ := Γ)
      (ρ := ρ)
    hA.le one_pos hβ zero_le_one hrb0 hrb1 hK0 hΓ.le hρ0.le hρ1
  obtain ⟨C₂, hC₂, hdep⟩ := depth_facts hq0 hq1
  -- noise levels below this one are treated by the expansion
  set ε₀ := min 1 ((κ*β)^2/(16*C₂)) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  set C₃ := 4*A/(κ*β)+16*A*C₂/(κ*β)^2+Sb*C₁+8*C₁*C₂/(κ*β)+Sb*A+Sb*C₁ with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  refine ⟨C₃+2*B*Real.sqrt n₀+2*B/ε₀, by positivity, fun μ hμ0 hμ1 n N T σ hn hN hσ hT γ hγ => ?_⟩
  obtain ⟨hD, hcA, hprob⟩ := hfit μ hμ0 hμ1 γ hγ
  intro c
  have hcS : AbsSum c := absSum_of_pn hcA
  refine ⟨hcS, hD, ?_⟩
  intro Ω _ P _ ι _ w r a Y Z hL hYm hZm hYl hZl
  set θ := loopTheta Finset.univ w r κ with hθd
  have hθ (m : ℕ) : |θ m| ≤ Sb*rb^m := by
    rw [abs_of_nonneg (hL.theta_bound hrb0 hrb1 m).1]; exact (hL.theta_bound hrb0 hrb1 m).2
  rw [reduction_series hL hrb1 hcS]
  set t := ∑' m, coeff m c*θ m with ht
  have htB : |t| ≤ B := by
    have h1 := assembly (c := c) (c' := 0) (θ := θ) (θ' := θ) (Θ := 0) (M := 0) hcA hSb0 hrb0 hrb1.le hθ (by simp)
    simp only [Finset.range_zero, Finset.sum_empty, zero_sub, abs_neg, abs_zero, pow_zero, mul_one, zero_add, pn,
        mul_zero,
      add_zero] at h1
    exact h1.trans (by rw [hB]; linarith)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hσ' : (0:ℝ) < σ := hσ
  set ε := (σ:ℝ)/Real.sqrt N with hε
  have hε0 : 0 < ε := by positivity
  set x := (Real.sqrt n)⁻¹ with hx
  have hx0 : 0 < x := inv_pos.mpr hsn
  -- the clipped error is always at most `2B`
  have hclip (ω : Ω) : |tapEstimate B q α α' b μ h κ σ a n N T (Y ω) (Z ω)-t| ≤ 2*B := (clip_error htB).2
  have htriv (hbig : 2*B ≤ (C₃+2*B*Real.sqrt n₀+2*B/ε₀)*(x+ε)) :
      P.real {ω | ¬ |tapEstimate B q α α' b μ h κ σ a n N T (Y ω) (Z ω)-t| ≤ (C₃+2*B*Real.sqrt n₀+2*B/ε₀)*(x+ε)} ≤ δ :=
          by
    have hempty : {ω | ¬ |tapEstimate B q α α' b μ h κ σ a n N T (Y ω) (Z ω)-t| ≤
        (C₃+2*B*Real.sqrt n₀+2*B/ε₀)*(x+ε)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, not_not, Set.mem_empty_iff_false, iff_false]
      exact (hclip ω).trans hbig
    rw [hempty, measureReal_empty]; exact hδ.le
  by_cases hnn : n₀ ≤ n
  swap
  · refine htriv ?_
    have h3 : Real.sqrt n ≤ Real.sqrt n₀ := Real.sqrt_le_sqrt (by exact_mod_cast (not_le.mp hnn).le)
    have h4 : 1 ≤ Real.sqrt n₀*x := by rw [hx, ← div_eq_mul_inv, le_div_iff₀ hsn, one_mul]; exact h3
    have h5 : 0 ≤ C₃*(x+ε)+2*B*Real.sqrt n₀*ε+2*B/ε₀*(x+ε) := by positivity
    calc 2*B ≤ 2*B*(Real.sqrt n₀*x) := le_mul_of_one_le_right (by positivity) h4
      _ ≤ 2*B*(Real.sqrt n₀*x)+(C₃*(x+ε)+2*B*Real.sqrt n₀*ε+2*B/ε₀*(x+ε)) := by linarith
      _ = _ := by ring
  by_cases hεs : ε ≤ ε₀
  swap
  · refine htriv ?_
    have h4 : 1 ≤ ε/ε₀ := by rw [le_div_iff₀ hε₀0, one_mul]; exact (not_le.mp hεs).le
    have h5 : 0 ≤ C₃*(x+ε)+2*B*Real.sqrt n₀*(x+ε)+2*B/ε₀*x := by positivity
    calc 2*B ≤ 2*B*(ε/ε₀) := le_mul_of_one_le_right (by positivity) h4
      _ ≤ 2*B*(ε/ε₀)+(C₃*(x+ε)+2*B*Real.sqrt n₀*(x+ε)+2*B/ε₀*x) := by linarith
      _ = _ := by ring
  -- the main case
  have hn2 : 2 ≤ n := hn₀.trans hnn
  obtain ⟨hl1, hln, -, hu1, hu2⟩ := sieve_facts hn2
  set l := sieve n with hl
  have h1rb : 0 < 1-rb := by linarith
  obtain ⟨-, hsmall, htotal⟩ := hnum n hnn 0 le_rfl (by positivity)
  obtain ⟨hq2, hd2, -⟩ := hdep ε hε0 (hεs.trans (min_le_left _ _))
  set d := depthOf q ε with hd
  have hd1 : 1 ≤ d := by rw [hd]; unfold depthOf; omega
  set M := min d l with hM
  have hM0 : 0 < M := lt_min hd1 hl1
  have hMd : (M:ℝ) ≤ d := by exact_mod_cast min_le_left d l
  have hMl : (M:ℝ) ≤ l := by exact_mod_cast min_le_right d l
  have hMT : M < T := (min_le_left d l).trans_lt hT
  set e := Real.sqrt (2*K^2/((n-l : ℕ) : ℝ))+Γ*ρ^l with he
  have he0 : 0 ≤ e := by positivity
  -- bounds taken from the passive record
  have hfr0 : 0 ≤ fitRadius 1 β 0 (n-l) l := by unfold fitRadius; positivity
  have n1 : A*(e/β) ≤ C₁*x ∧ A*rb^l ≤ C₁*x := by
    have p1 : 0 ≤ 4*A/1^2*(Real.sqrt (8/(((n-l : ℕ) : ℝ)*β))+Real.sqrt l*0+
        Real.sqrt (2*(l:ℝ)^2/(((n-l : ℕ) : ℝ)*β))*fitRadius 1 β 0 (n-l) l) := by positivity
    have p2 : 0 ≤ A*(l*e/β)*fitRadius 1 β 0 (n-l) l := by positivity
    have p3 : 0 ≤ A*(e/β) := by positivity
    have p4 : 0 ≤ A*rb^l := by positivity
    simp only [one_mul] at htotal
    constructor <;> linarith
  have hMe : A*(M*e/β) ≤ 1 := by
    refine le_trans ?_ hsmall
    gcongr
  -- the noise term
  set ω₀ := ((M:ℝ)+1)*(ε/κ)/β with hω₀
  have hω0 : 0 ≤ ω₀ := by positivity
  have hM2 : ((M:ℝ)+1)^2*ε ≤ C₂ := le_trans (by gcongr) hd2
  have hω2 : ω₀^2 ≤ C₂/(κ*β)^2*ε := by
    calc ω₀^2 = ((M:ℝ)+1)^2*ε*(ε/(κ*β)^2) := by rw [hω₀]; field_simp
      _ ≤ C₂*(ε/(κ*β)^2) := mul_le_mul_of_nonneg_right hM2 (by positivity)
      _ = _ := by ring
  have hωs : ω₀ ≤ 1/4 := by
    have h1 : ω₀^2 ≤ (1/4)^2 := by
      refine hω2.trans ?_
      calc C₂/(κ*β)^2*ε ≤ C₂/(κ*β)^2*((κ*β)^2/(16*C₂)) :=
            mul_le_mul_of_nonneg_left (hεs.trans (min_le_right _ _)) (by positivity)
        _ = (1/4)^2 := by field_simp; norm_num
    exact (abs_le.mp (abs_le_of_sq_le_sq h1 (by norm_num))).2
  -- events
  have p1 := tap_events (by omega : 0 < N) hMT hL hSb0 hSb1 hrb0 hrb1 σ hcA hβ hωs
  have hPSD := refCov_posSemidef hf.le hγ n
  have hKn := toeplitz_norm hΓ.le hρ0.le hρ1 hγ.decay n
  have hev (k : ℕ) : evenCov γ (k:ℤ) = γ k := by unfold evenCov; simp
  have hrr := record_ref hln (evenCov_even γ) hK0 hPSD hKn hΓ.le hρ0.le hρ1.le (fun k => by rw [hev]; exact hγ.decay k)
  simp only [hev] at hrr
  have p2 := hprob (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (Paper1Revision27.covarianceSection n (evenCov γ)))
    (fun z => sampleCov n l z) e β M hM0 (fun k => (hrr k).1) (fun k => (hrr k).2) hβ hMe
  have P1 := Paper1Revision84.record_bound hYm hYl _ _ p1
  have P2 := Paper1Revision84.record_bound hZm hZl _ _ p2
  refine real_mono_imp ((union_two P1 P2).trans_eq (by rw [hβd]; ring)) fun ω hω => ?_
  obtain ⟨⟨y1, y2⟩, y3, y4⟩ := hω
  refine (clip_error htB).1.trans ?_
  have h1 := assembly (c := c) (c' := fitted α α' b μ h (sampleCov n l (Z ω))) (θ := θ)
    (θ' := tapTheta κ a (tapMean N T (Y ω))) (Θ := 8*ω₀) (M := M) hcA hSb0 hrb0 hrb1.le hθ y2
  refine h1.trans ?_
  have t1 : 4*A*(ε/κ)/β+16*A*ω₀^2 ≤ (4*A/(κ*β)+16*A*C₂/(κ*β)^2)*ε := by
    have h2 := mul_le_mul_of_nonneg_left hω2 (by positivity : 0 ≤ 16*A)
    calc _ ≤ 4*A*(ε/κ)/β+16*A*(C₂/(κ*β)^2*ε) := by linarith
      _ = _ := by field_simp
  have t2 : Sb*pn rb M (fitted α α' b μ h (sampleCov n l (Z ω))-c) ≤ Sb*C₁*x := by
    calc _ ≤ Sb*(C₁*x) := mul_le_mul_of_nonneg_left (y3.trans n1.1) hSb0
      _ = _ := by ring
  have t3 : pn 1 M (fitted α α' b μ h (sampleCov n l (Z ω))-c)*(8*ω₀) ≤ 8*C₁*C₂/(κ*β)*x := by
    have h2 : A*(M*e/β) ≤ M*(C₁*x) := by
      calc A*(M*e/β) = M*(A*(e/β)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left n1.1 (Nat.cast_nonneg M)
    have h3 : (M:ℝ)*((M:ℝ)+1)*ε ≤ C₂ := by
      refine le_trans ?_ hM2
      have : (0:ℝ) ≤ M := Nat.cast_nonneg M
      gcongr; nlinarith
    calc _ ≤ M*(C₁*x)*(8*ω₀) := mul_le_mul_of_nonneg_right (y4.trans h2) (by positivity)
      _ = 8*C₁/(κ*β)*x*(M*((M:ℝ)+1)*ε) := by rw [hω₀]; field_simp
      _ ≤ 8*C₁/(κ*β)*x*C₂ := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have t4 : A*(Sb*rb^M) ≤ Sb*A*ε+Sb*C₁*x := by
    have h2 : A*rb^M ≤ A*ε+C₁*x := by
      rcases min_choice d l with h3 | h3
      · have h4 : rb^M ≤ ε := by rw [hM, h3]; exact (pow_le_pow_left₀ hrb0 hrq d).trans hq2
        have := mul_le_mul_of_nonneg_left h4 hA.le
        have : 0 ≤ C₁*x := by positivity
        linarith
      · have h4 : A*rb^M ≤ C₁*x := by rw [hM, h3]; exact n1.2
        have : 0 ≤ A*ε := by positivity
        linarith
    calc A*(Sb*rb^M) = Sb*(A*rb^M) := by ring
      _ ≤ Sb*(A*ε+C₁*x) := mul_le_mul_of_nonneg_left h2 hSb0
      _ = _ := by ring
  have hlast : 0 ≤ (2*B*Real.sqrt n₀+2*B/ε₀)*(x+ε) := by positivity
  have hcx : 0 ≤ (4*A/(κ*β)+16*A*C₂/(κ*β)^2+Sb*A)*x+(Sb*C₁+8*C₁*C₂/(κ*β)+Sb*C₁)*ε := by positivity
  calc _ ≤ (4*A/(κ*β)+16*A*C₂/(κ*β)^2)*ε+Sb*C₁*x+8*C₁*C₂/(κ*β)*x+(Sb*A*ε+Sb*C₁*x) :=
        add_le_add (add_le_add (add_le_add (y1.trans t1) t2) t3) t4
    _ ≤ (4*A/(κ*β)+16*A*C₂/(κ*β)^2)*ε+Sb*C₁*x+8*C₁*C₂/(κ*β)*x+(Sb*A*ε+Sb*C₁*x)+
        ((4*A/(κ*β)+16*A*C₂/(κ*β)^2+Sb*A)*x+(Sb*C₁+8*C₁*C₂/(κ*β)+Sb*C₁)*ε)+(2*B*Real.sqrt
        n₀+2*B/ε₀)*(x+ε) := by linarith
    _ = _ := by rw [hC₃]; ring

end Estimator

end Paper1Revision95H
