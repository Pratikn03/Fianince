import PublicationRevision95f16

/-!
# Paper 1, Revision 95f23: buying after the prices are read, for the full price record

`PublicationRevision95f16` gives the probability `0.39` for the normalized price score. Here the observed record is the
full
record of `30 N` price responses, with two independent reports on offer. The likelihood ratio of the two price laws
depends
on the record through one normal score, so that the probability of market 1 given the record and the value of the
reports given the record are functions of that score, and the number `0.39` holds for the full record.
-/

namespace Paper1Revision95F

open MeasureTheory ProbabilityTheory Set Paper1Revision81 Paper1Revision52 Paper1Revision87
open scoped Nat Matrix

/-! ## Part 1: one normal score -/

theorem noise_posDef (n : ℕ) : ((0.01 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (by norm_num)

/-- Densities of the two laws of a record of independent measurements. -/
theorem noisy_dens {n : ℕ} (m : Fin 2 → Fin n → ℝ) : HasDensities (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (fun i => gaussDens (WithLp.toLp 2 (m i)) ((0.01 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) (fun i => noisy
        (m i)) :=
  hasDensities_gaussian (fun i => WithLp.toLp 2 (m i)) fun _ => noise_posDef n

/-- The normalized score `T`: standard normal in market 0, `N(d, 1)` in market 1, and the likelihood ratio is
`exp (d T - d² / 2)`. -/
theorem noisy_score {n : ℕ} (m : Fin 2 → Fin n → ℝ) {d : ℝ} (hd : 0 < d)
    (h : ∑ i, (m 1 i - m 0 i) ^ 2 = (d * 0.01) ^ 2) : ∃ T : EuclideanSpace ℝ (Fin n) → ℝ, Measurable T ∧
    (noisy (m 0)).map T = gaussianReal 0 1 ∧ (noisy (m 1)).map T = gaussianReal d 1 ∧
    ∀ x, gaussDens (WithLp.toLp 2 (m 1)) ((0.01 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      Real.exp (d * T x - d ^ 2 / 2) *
        gaussDens (WithLp.toLp 2 (m 0)) ((0.01 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) x := by
  set S : Matrix (Fin n) (Fin n) ℝ := (0.01 : ℝ) ^ 2 • 1 with hSdef
  have hS : S.PosDef := noise_posDef n
  set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (m 1) - WithLp.toLp 2 (m 0) with hu
  have hinv : S⁻¹ = ((0.01 : ℝ) ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hSdef, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]
  have hM : mahaSq S u = d ^ 2 := by
    rw [mahaSq, hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have e : u.ofLp ⬝ᵥ u.ofLp = (d * 0.01) ^ 2 := by
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => (sq _).symm
    rw [e]
    field_simp
  have hL : linScore S u (WithLp.toLp 2 (m 1)) - linScore S u (WithLp.toLp 2 (m 0)) = d ^ 2 := by
    rw [← hM]
    unfold linScore mahaSq
    rw [← dotProduct_sub, ← Matrix.mulVec_sub]
    rfl
  have mL : Measurable (linScore S u) := by
    have : Continuous (linScore S u) := by unfold linScore; fun_prop
    exact this.measurable
  set L0 := linScore S u (WithLp.toLp 2 (m 0)) with hL0
  have hd0 := hd.ne'
  have law : ∀ i, (noisy (m i)).map (fun x => (linScore S u x - L0) / d) =
      gaussianReal ((linScore S u (WithLp.toLp 2 (m i)) - L0) / d) 1 := by
    intro i
    have e : (fun x => (linScore S u x - L0) / d) = (· / d) ∘ (· - L0) ∘ linScore S u := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) mL]
    unfold noisy
    rw [map_linScore _ u hS, gaussianReal_map_sub_const, gaussianReal_map_div_const, hM]
    congr 1
    ext
    have k : ((d ^ 2).toNNReal : ℝ) = d ^ 2 := Real.coe_toNNReal _ (sq_nonneg d)
    rw [NNReal.coe_div, k]
    exact div_self (pow_ne_zero 2 hd0)
  refine ⟨fun x => (linScore S u x - L0) / d, (mL.sub_const _).div_const _, ?_, ?_, fun x => ?_⟩
  · rw [law 0, sub_self, zero_div]
  · rw [law 1, hL, sq, mul_div_cancel_left₀ _ hd0]
  · rw [gaussDens_ratio (WithLp.toLp 2 (m 0)) (WithLp.toLp 2 (m 1)) hS x]
    congr 2
    change linScore S u x - (L0 + linScore S u (WithLp.toLp 2 (m 1))) / 2 = _
    rw [mul_div_cancel₀ _ hd0]
    linarith

/-! ## Part 2: prices and independent reports -/

section Product

variable {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] {μ : Measure X} {ν : Measure V} [SFinite μ] [SFinite ν]
  {P : Fin 2 → Measure X} {R : Fin 2 → Measure V} [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (R i)]
  {g : Fin 2 → X → ℝ} {h : Fin 2 → V → ℝ}

omit [SFinite μ] [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (R i)] in
theorem dens_prod (hg : HasDensities μ g P) (hh : HasDensities ν h R) :
    HasDensities (μ.prod ν) (fun i z => g i z.1 * h i z.2) (fun i => (P i).prod (R i)) := by
  intro i
  refine ⟨((hg i).1.comp measurable_fst).mul ((hh i).1.comp measurable_snd),
    fun z => mul_nonneg ((hg i).2.1 _) ((hh i).2.1 _), ?_⟩
  have e : (P i).prod (R i) = (μ.withDensity fun x => ENNReal.ofReal (g i x)).prod
      (ν.withDensity fun x => ENNReal.ofReal (h i x)) := by
    conv_lhs => rw [(hg i).2.2, (hh i).2.2]
  refine e.trans ?_
  rw [prod_withDensity (hg i).1.ennreal_ofReal (hh i).1.ennreal_ofReal]
  congr 1
  funext z
  exact (ENNReal.ofReal_mul ((hg i).2.1 _)).symm

/-- **The value of independent reports given the prices** is the value at the probability of market 1 given the prices.
-/
theorem reportValue_indep (hg : HasDensities μ g P) (hh : HasDensities ν h R) {l : Fin 2 → Action → ℝ} (h0 : 0 ≤ gap0 l)
    (h1 : 0 ≤ gap1 l) : reportValue (1 / 2) l (fun i => (P i).prod (R i)) =ᵐ[jointLaw (1 / 2) fun i => (P i).prod (R i)]
      fun w => let p := g 1 w.2.1 / (g 0 w.2.1 + g 1 w.2.1)
        min ((1 - p) * gap0 l) (p * gap1 l) - bestLoss p (excess l) R := by
  have hq : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have dens := dens_prod hg hh
  have hP : ∀ i, ((P i).prod (R i)).map Prod.fst = P i := fun i => by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hgP : HasDensities μ g fun i => ((P i).prod (R i)).map Prod.fst := by simpa only [hP] using hg
  have ne := mixDensity_ne_zero_ae (Q := fun i => (P i).prod (R i)) hq measurable_fst hgP
  obtain ⟨gx, mgx, e1, e2⟩ := (reportValue_weighted dens hq h0 h1).1
  have marg : ∀ i, marginalFst ν (fun z : X × V => g i z.1 * h i z.2) = g i := by
    intro i
    funext x
    unfold marginalFst
    simp only
    rw [integral_const_mul, hh.integral_one i, mul_one]
  simp only [marg] at e2
  -- transfer of the almost sure identity from `μ` to the joint law
  set bad : Set X := {x | ¬ gx x * mixDensity (1 / 2) g x = conditionalValue ν ((1 - 1 / 2) * gap0 l) (1 / 2 * gap1 l)
    (fun z : X × V => g 0 z.1 * h 0 z.2) (fun z : X × V => g 1 z.1 * h 1 z.2) x} with hbad
  have hbad0 : μ bad = 0 := e2
  have e3 : ∀ᵐ w ∂jointLaw (1 / 2) (fun i => (P i).prod (R i)), w.2.1 ∉ bad := by
    have ac : ∀ i, P i ≪ μ := fun i => by rw [(hg i).2.2]; exact withDensity_absolutelyContinuous _ _
    set B := toMeasurable μ bad with hB
    have mB : MeasurableSet B := measurableSet_toMeasurable _ _
    have B0 : ∀ i, P i B = 0 := fun i => ac i (by rw [hB, measure_toMeasurable]; exact hbad0)
    have z : jointLaw (1 / 2) (fun i => (P i).prod (R i)) {w | w.2.1 ∈ B} = 0 := by
      have ms : MeasurableSet {w : Fin 2 × (X × V) | w.2.1 ∈ B} := (measurable_fst.comp measurable_snd) mB
      have k : ∀ i, ((P i).prod (R i)).map (Prod.mk i) {w : Fin 2 × (X × V) | w.2.1 ∈ B} = 0 := by
        intro i
        rw [Measure.map_apply measurable_prodMk_left ms]
        change ((P i).prod (R i)) (Prod.fst ⁻¹' B) = 0
        rw [← Measure.map_apply measurable_fst mB, hP, B0]
      unfold jointLaw
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, k 0, k 1]
      simp
    refine measure_mono_null (fun w hw => ?_) z
    simp only [mem_compl_iff, Set.mem_ofPred_eq, not_not] at hw
    exact subset_toMeasurable μ bad hw
  filter_upwards [e1, e3, ne] with w w1 w2 w3
  have w2' : gx w.2.1 * mixDensity (1 / 2) g w.2.1 = conditionalValue ν ((1 - 1 / 2) * gap0 l) (1 / 2 * gap1 l)
      (fun z : X × V => g 0 z.1 * h 0 z.2) (fun z : X × V => g 1 z.1 * h 1 z.2) w.2.1 := by
    by_contra hc
    exact w2 hc
  rw [w1]
  set x := w.2.1
  have n0 := (hg 0).2.1 x
  have n1 := (hg 1).2.1 x
  have hm : mixDensity (1 / 2) g x = (g 0 x + g 1 x) / 2 := by unfold mixDensity; ring
  rw [hm] at w2' w3
  have sp : 0 < g 0 x + g 1 x := lt_of_le_of_ne (add_nonneg n0 n1) fun hc => w3 (by rw [← hc]; norm_num)
  simp only
  set p := g 1 x / (g 0 x + g 1 x) with hp
  have hp1 : g 1 x = (g 0 x + g 1 x) * p := by rw [hp]; field_simp
  have hp0 : g 0 x = (g 0 x + g 1 x) * (1 - p) := by rw [hp]; field_simp; ring
  have pm : p ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one sp).2 (by linarith)⟩
  have best : bestLoss p (excess l) R = ∫ v, min ((1 - p) * gap0 l * h 0 v) (p * gap1 l * h 1 v) ∂ν := by
    have k := (least_excess_prior hh p h0 h1).csInf_eq
    change bestLoss p (excess l) R = _ at k
    rw [k, recordRisk, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1 <;> ring
  refine mul_right_cancel₀ (show (g 0 x + g 1 x) / 2 ≠ 0 by positivity) ?_
  rw [w2', best]
  unfold conditionalValue
  simp only [marg]
  have half : 0 ≤ (g 0 x + g 1 x) / 2 := by positivity
  rw [sub_mul (min ((1 - p) * gap0 l) (p * gap1 l)), mul_comm (min ((1 - p) * gap0 l) (p * gap1 l)),
    mul_min_of_nonneg _ _ half,
    mul_comm (∫ v, _ ∂ν) ((g 0 x + g 1 x) / 2), ← integral_const_mul]
  congr 1
  · congr 1
    · linear_combination (1 - 1 / 2) * gap0 l * hp0
    · linear_combination 1 / 2 * gap1 l * hp1
  · refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    rw [mul_min_of_nonneg _ _ half]
    congr 1
    · linear_combination (1 - 1 / 2) * gap0 l * h 0 v * hp0
    · linear_combination 1 / 2 * gap1 l * h 1 v * hp1

end Product

/-- Probability of an event that depends on the prices only. -/
theorem jointLaw_fst {X V : Type*} [MeasurableSpace X] [MeasurableSpace V] (P : Fin 2 → Measure X)
    (R : Fin 2 → Measure V)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (R i)] {B : Set X} (hB : MeasurableSet B) :
    (jointLaw (1 / 2) fun i => (P i).prod (R i)).real {w | w.2.1 ∈ B} = 1 / 2 * ((P 0).real B + (P 1).real B) := by
  have ms : MeasurableSet {w : Fin 2 × (X × V) | w.2.1 ∈ B} := (measurable_fst.comp measurable_snd) hB
  have k : ∀ i, ((P i).prod (R i)).map (Prod.mk i) {w : Fin 2 × (X × V) | w.2.1 ∈ B} = P i B := by
    intro i
    rw [Measure.map_apply measurable_prodMk_left ms]
    change ((P i).prod (R i)) (Prod.fst ⁻¹' B) = P i B
    rw [← Measure.map_apply measurable_fst hB, Measure.map_fst_prod, measure_univ, one_smul]
  unfold jointLaw
  rw [measureReal_def, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, k 0, k 1,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
        ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num), measureReal_def, measureReal_def]
  ring

/-! ## Part 3: the probability `0.39` -/

instance {n : ℕ} (m : Fin n → ℝ) : IsProbabilityMeasure (noisy m) := by unfold noisy; infer_instance

instance (N : ℕ) (i : Fin 2) : IsProbabilityMeasure (priceRec N i) := by unfold priceRec; infer_instance

/-- The record on offer: `N` price responses of 30 dates and two reports, independent given the market. -/
noncomputable def offer (N : ℕ) (i : Fin 2) :
    Measure (EuclideanSpace ℝ (Fin (N * 30)) × EuclideanSpace ℝ (Fin 2)) := (priceRec N i).prod (reportRec 2 i)

theorem postOf_mem (d z : ℝ) : postOf d z ∈ Ioo (0 : ℝ) 1 := by
  rw [postOf_eq]
  have := Real.exp_pos (d ^ 2 / 2 - d * z)
  exact ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩

theorem buy_measurable (d c : ℝ) : MeasurableSet {z : ℝ | c < worth (postOf d z)} := by
  have k : Continuous fun z => postOf d z := by
    simp only [postOf_eq]
    refine Continuous.div continuous_const (by fun_prop) fun z => ?_
    have := Real.exp_pos (d ^ 2 / 2 - d * z)
    exact (by linarith : 0 < 1 + Real.exp (d ^ 2 / 2 - d * z)).ne'
  exact (isOpen_lt continuous_const (worth_continuous.comp_continuous k (postOf_mem d))).measurableSet

/-- **The full price record.** Given the record of `N` price responses, the value of two reports is
`worth (postOf d T)` at
the normalized score `T` of the record, and the probability of buying at the fee `c` is that of the score. -/
theorem value_given_prices {N : ℕ} (hN : 0 < N) : let d := √(N : ℝ) * sepOne
    (∃ T : EuclideanSpace ℝ (Fin (N * 30)) → ℝ, Measurable T ∧ (priceRec N 0).map T = gaussianReal 0 1 ∧
      (priceRec N 1).map T = gaussianReal d 1 ∧
      reportValue (1 / 2) feeLoss (offer N) =ᵐ[jointLaw (1 / 2) (offer N)] fun w => worth (postOf d (T w.2.1))) ∧
    ∀ c : ℝ, (jointLaw (1 / 2) (offer N)).real {w | c < reportValue (1 / 2) feeLoss (offer N) w} =
      1 / 2 * ((gaussianReal 0 1).real {z | c < worth (postOf d z)} + (gaussianReal d 1).real {z | c < worth
          (postOf d z)})
      := by
  intro d
  have hd : 0 < d := mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hN)) sepOne_pos
  obtain ⟨T, mT, l0, l1, rat⟩ := noisy_score (fun i => tagMean N 30 fun t => pairRecord i t) hd (by
    rw [(dist_sq N 0).1, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    ring)
  have key := reportValue_indep (noisy_dens fun i => tagMean N 30 fun t => pairRecord i t)
    (noisy_dens fun (i : Fin 2) (_ : Fin 2) => contrib i) b0_pos.le b1_pos.le
  have e : reportValue (1 / 2) feeLoss (offer N) =ᵐ[jointLaw (1 / 2) (offer N)] fun w => worth (postOf d
      (T w.2.1)) := by
    have hq : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hP : ∀ i, (offer N i).map Prod.fst = priceRec N i := fun i => by
      unfold offer
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    have inst : ∀ i, IsProbabilityMeasure (offer N i) := fun i => by unfold offer; infer_instance
    have dP : HasDensities volume (fun i => gaussDens (WithLp.toLp 2 (tagMean N 30 fun t => pairRecord i t))
        ((0.01 : ℝ) ^ 2 • (1 : Matrix (Fin (N * 30)) (Fin (N * 30)) ℝ))) fun i => (offer N i).map Prod.fst := by
      rw [show (fun i => (offer N i).map Prod.fst) = priceRec N from funext hP]
      exact noisy_dens fun i => tagMean N 30 fun t => pairRecord i t
    have ne := mixDensity_ne_zero_ae (Q := offer N) (T := Prod.fst) hq measurable_fst dP
    filter_upwards [key, ne] with w w1 w3
    refine w1.trans ?_
    unfold mixDensity at w3
    beta_reduce at w3 ⊢
    simp only
    rw [rat w.2.1] at w3 ⊢
    set g0 := gaussDens (WithLp.toLp 2 (tagMean N 30 fun t => pairRecord 0 t))
      ((0.01 : ℝ) ^ 2 • (1 : Matrix (Fin (N * 30)) (Fin (N * 30)) ℝ)) w.2.1
    have g0n : g0 ≠ 0 := fun hc => w3 (by rw [hc]; ring)
    have p : Real.exp (d * T w.2.1 - d ^ 2 / 2) * g0 / (g0 + Real.exp (d * T w.2.1 - d ^ 2 / 2) * g0) =
        postOf d (T w.2.1) := by
      rw [postOf_eq, show d ^ 2 / 2 - d * T w.2.1 = -(d * T w.2.1 - d ^ 2 / 2) by ring, Real.exp_neg]
      have := Real.exp_pos (d * T w.2.1 - d ^ 2 / 2)
      have h1 : 1 + Real.exp (d * T w.2.1 - d ^ 2 / 2) ≠ 0 := by positivity
      field_simp
      ring
    rw [p]
    rfl
  refine ⟨⟨T, mT, l0, l1, e⟩, fun c => ?_⟩
  set B : Set ℝ := {z | c < worth (postOf d z)} with hBdef
  have mB : MeasurableSet B := buy_measurable d c
  have s : (jointLaw (1 / 2) (offer N)).real {w | c < reportValue (1 / 2) feeLoss (offer N) w} =
      (jointLaw (1 / 2) (offer N)).real {w | w.2.1 ∈ T ⁻¹' B} := by
    refine measureReal_congr ?_
    filter_upwards [e] with w hw
    change (c < reportValue (1 / 2) feeLoss (offer N) w) = (c < worth (postOf d (T w.2.1)))
    rw [hw]
  have j := jointLaw_fst (priceRec N) (reportRec 2) (mT mB)
  rw [s]
  refine j.trans ?_
  have m0 : (priceRec N 0).real (T ⁻¹' B) = (gaussianReal 0 1).real B := by
    rw [← l0]
    exact (map_measureReal_apply mT mB).symm
  have m1 : (priceRec N 1).real (T ⁻¹' B) = (gaussianReal d 1).real B := by
    rw [← l1]
    exact (map_measureReal_apply mT mB).symm
  rw [m0, m1]

/-- **The supervisor buys with probability `0.39`** after reading all `30 × 10⁶` prices of `10⁶` responses, at the fee
`0.0018`: the probability, over the markets and the records, that the value of two reports given the prices exceeds the
fee. -/
theorem purchase_full_record : |(jointLaw (1 / 2) (offer 1000000)).real
    {w | 0.0018 < reportValue (1 / 2) feeLoss (offer 1000000) w} - 0.39| ≤ 0.005 := by
  rw [(value_given_prices (N := 1000000) (by norm_num)).2 0.0018]
  exact purchase_probability

/-- The row of Table tab:fee labelled `2.34 × 10⁶`, at exactly `2,340,000` responses: `0.000790` and `0.000659`. (At
`2,341,065` the second entry is the printed `0.000658`, `fee_row_234e6`.) -/
theorem fee_row_at_2340000 : |lawRisk b0 b1 (priceRec 2340000) - 0.000790| ≤ 0.0000005 ∧
    |lawRisk b0 b1 (priceRec 2340000) - lawRisk b0 b1 (bothRec 2340000 2) - 0.000659| ≤ 0.0000005 := by
  have h1 := price_risk_enc (N := 2340000) (by norm_num) 50
  have h3 := both_risk_enc 2340000 50
  exact ⟨by cert, by cert⟩

end Paper1Revision95F
