import PublicationRevision94d7
import PublicationRevision94d10

/-!
# Paper 1, Revision 94d11: Brownian motion exists

A continuous modification by Gaussian tails and the Borel-Cantelli lemma on dyadic grids, and from two copies a planar
Brownian motion started at any point: `exists_planarBrownian`. This is the witness for the hypothesis of `kakutani`.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal

namespace Paper1Revision94D

/-! ## A continuous modification on the dyadic grids -/

/-- The last point of the grid of mesh `2^-n` that is at most `t`. -/
noncomputable def dpt (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌊t * 2 ^ n⌋₊ : ℕ) : ℝ≥0) * (1 / 2 ^ n)

/-- A function whose increments over the cells of the grids of mesh `2^-n` up to time `n` are eventually below
`(9/10)^n` has limits along the grids, and the limit is continuous. -/
theorem exists_continuous_limit (x : ℝ≥0 → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ k < n * 2 ^ n,
      |x (((k + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n)) - x ((k : ℝ≥0) * (1 / 2 ^ n))| < (9 / 10 : ℝ) ^ n) :
    ∃ y : ℝ≥0 → ℝ, Continuous y ∧ ∀ t, Tendsto (fun n => x (dpt n t)) atTop (𝓝 (y t)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hstep : ∀ n, N ≤ n → ∀ t : ℝ≥0, t ≤ n →
      dist (x (dpt n t)) (x (dpt (n + 1) t)) ≤ (9 / 10 : ℝ) ^ (n + 1) := by
    intro n hn t ht
    set J := ⌊t * 2 ^ (n + 1)⌋₊ with hJ
    have hj : ⌊t * 2 ^ n⌋₊ = J / 2 := by
      rw [hJ, ← Nat.floor_div_natCast]
      congr 1
      rw [pow_succ]
      push_cast
      field_simp
    have hd : dpt n t = ((2 * (J / 2) : ℕ) : ℝ≥0) * (1 / 2 ^ (n + 1)) := by
      rw [dpt, hj, pow_succ]
      push_cast
      field_simp
    have hd1 : dpt (n + 1) t = (J : ℝ≥0) * (1 / 2 ^ (n + 1)) := rfl
    have hJle : J ≤ (n + 1) * 2 ^ (n + 1) := by
      refine Nat.floor_le_of_le ?_
      push_cast
      have : t ≤ n + 1 := ht.trans (by simp)
      gcongr
    rw [hd, hd1]
    rcases Nat.mod_two_eq_zero_or_one J with h0 | h1
    · have e : 2 * (J / 2) = J := by omega
      rw [e, dist_self]; positivity
    · have e : J = 2 * (J / 2) + 1 := by omega
      have hk := hN (n + 1) (by omega) (2 * (J / 2)) (by omega)
      rw [← e] at hk
      rw [dist_comm, Real.dist_eq]
      exact hk.le
  have hclose : ∀ n, N ≤ n → ∀ s t : ℝ≥0, s ≤ t → t ≤ s + 1 / 2 ^ n → t ≤ n →
      |x (dpt n t) - x (dpt n s)| ≤ (9 / 10 : ℝ) ^ n := by
    intro n hn s t hst hts ht
    set i := ⌊s * 2 ^ n⌋₊ with hi
    set j := ⌊t * 2 ^ n⌋₊ with hj
    have h1 : i ≤ j := Nat.floor_le_floor (by gcongr)
    have h2 : j ≤ i + 1 := by
      rw [hi, ← Nat.floor_add_one zero_le]
      refine Nat.floor_le_floor ?_
      calc t * 2 ^ n ≤ (s + 1 / 2 ^ n) * 2 ^ n := by gcongr
        _ = s * 2 ^ n + 1 := by field_simp
    have h3 : j ≤ n * 2 ^ n := by
      refine Nat.floor_le_of_le ?_
      push_cast
      gcongr
    have e1 : dpt n t = (j : ℝ≥0) * (1 / 2 ^ n) := rfl
    have e2 : dpt n s = (i : ℝ≥0) * (1 / 2 ^ n) := rfl
    rw [e1, e2]
    rcases h1.eq_or_lt with h | h
    · rw [h, sub_self, abs_zero]; positivity
    · have e : j = i + 1 := by omega
      rw [e]
      exact (hN n hn i (by omega)).le
  have hgeo : ∀ n, N ≤ n → ∀ t : ℝ≥0, t ≤ n → ∀ m,
      dist (x (dpt (n + m) t)) (x (dpt (n + (m + 1)) t)) ≤ (9 / 10 : ℝ) ^ (n + 1) * (9 / 10 : ℝ) ^ m := by
    intro n hn t ht m
    have h1 := hstep (n + m) (by omega) t (ht.trans (by push_cast; simp))
    rw [← pow_add]
    convert h1 using 2
    omega
  have hlim : ∀ t : ℝ≥0, ∃ l, Tendsto (fun n => x (dpt n t)) atTop (𝓝 l) := by
    intro t
    obtain ⟨M, hM⟩ := exists_nat_ge t
    have hc := cauchySeq_of_le_geometric (9 / 10 : ℝ) _ (by norm_num)
      (hgeo (max N M) (le_max_left _ _) t (hM.trans (by exact_mod_cast le_max_right N M)))
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨l, (tendsto_add_atTop_iff_nat (max N M)).1 ?_⟩
    simpa [add_comm] using hl
  choose y hy using hlim
  have hbd : ∀ n, N ≤ n → ∀ t : ℝ≥0, t ≤ n → |x (dpt n t) - y t| ≤ 10 * (9 / 10 : ℝ) ^ n := by
    intro n hn t ht
    have hl : Tendsto (fun m => x (dpt (n + m) t)) atTop (𝓝 (y t)) := by
      have := (tendsto_add_atTop_iff_nat n).2 (hy t)
      simpa [add_comm] using this
    have := dist_le_of_le_geometric_of_tendsto₀ (9 / 10 : ℝ) _ (by norm_num) (hgeo n hn t ht) hl
    rw [add_zero, Real.dist_eq] at this
    refine this.trans ?_
    rw [pow_succ]
    have : (0:ℝ) < (9 / 10) ^ n := by positivity
    norm_num
    linarith
  refine ⟨y, ?_, hy⟩
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨M, hM⟩ := exists_nat_ge (t + 1)
  have hsmall : ∀ᶠ n : ℕ in atTop, 21 * (9 / 10 : ℝ) ^ n < ε := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num)).const_mul 21
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hε)
  obtain ⟨n, h1, h2, h3⟩ := (hsmall.and ((eventually_ge_atTop N).and (eventually_ge_atTop M))).exists
  have htn : t + 1 ≤ n := hM.trans (by exact_mod_cast h3)
  refine ⟨1 / 2 ^ n, by positivity, fun s hs => ?_⟩
  have hp : (1 : ℝ≥0) / 2 ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hs' : s ≤ t + 1 / 2 ^ n ∧ t ≤ s + 1 / 2 ^ n := by
    rw [NNReal.dist_eq] at hs
    have := abs_lt.1 hs
    constructor <;> rw [← NNReal.coe_le_coe] <;> push_cast <;> linarith [this.1, this.2]
  have hsn : s ≤ n := (hs'.1.trans (by gcongr)).trans htn
  have htn' : t ≤ n := (le_add_of_nonneg_right zero_le).trans htn
  have hmid : |x (dpt n s) - x (dpt n t)| ≤ (9 / 10 : ℝ) ^ n := by
    rcases le_total s t with h | h
    · rw [abs_sub_comm]; exact hclose n h2 s t h hs'.2 htn'
    · exact hclose n h2 t s h hs'.1 hsn
  have b1 := abs_le.1 (hbd n h2 s hsn)
  have b2 := abs_le.1 (hbd n h2 t htn')
  have b3 := abs_le.1 hmid
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]

/-! ## Borel-Cantelli -/

theorem ae_eventually_notMem_of_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {s : ℕ → Set Ω} {a : ℕ → ℝ} (h : ∀ n, P.real (s n) ≤ a n) (ha : Summable a) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ s n := by
  refine ae_eventually_notMem (ne_top_of_le_ne_top ha.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_))
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (h n)

/-- The probability that a centred Gaussian variable of variance at most `2^-n` exceeds `(9/10)^n`. -/
theorem gauss_dyadic_tail {v : ℝ≥0} (n : ℕ) (hv : v ≤ 1 / 2 ^ n) :
    (gaussianReal 0 v).real {x | (9 / 10 : ℝ) ^ n ≤ |x|} ≤ 16 * (2500 / 6561 : ℝ) ^ n := by
  have hq : (0:ℝ) < (9 / 10) ^ n := by positivity
  rcases eq_or_ne v 0 with rfl | h0
  · rw [gaussianReal_zero_var, measureReal_def,
      Measure.dirac_apply' _ (measurableSet_le measurable_const (by fun_prop))]
    rw [indicator_of_notMem (by simp)]
    simp
    positivity
  · have hv0 : (0:ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 h0
    have hv1 : (v : ℝ) * 2 ^ n ≤ 1 := by
      have : (v : ℝ) ≤ 1 / 2 ^ n := by exact_mod_cast hv
      rwa [le_div_iff₀ (by positivity)] at this
    refine (gaussianReal_tail v hq.le).trans ?_
    set y : ℝ := (81 / 50 : ℝ) ^ n with hy
    have hy0 : 0 < y := by positivity
    have hy2 : ((9 / 10 : ℝ) ^ n) ^ 2 * 2 ^ n = y := by
      rw [hy, ← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num
    have h1 : y / 2 ≤ ((9 / 10 : ℝ) ^ n) ^ 2 / (2 * v) := by
      rw [div_le_div_iff₀ two_pos (by positivity), ← hy2]
      have : 0 < ((9 / 10 : ℝ) ^ n) ^ 2 := by positivity
      nlinarith
    have h2 : Real.exp (-((9 / 10 : ℝ) ^ n) ^ 2 / (2 * v)) ≤ 8 / y ^ 2 := by
      have h3 : y ^ 2 / 8 ≤ Real.exp (((9 / 10 : ℝ) ^ n) ^ 2 / (2 * v)) := by
        have h4 := Real.pow_div_factorial_le_exp (y / 2) (by positivity) 2
        have h5 : (y / 2) ^ 2 / (Nat.factorial 2 : ℕ) = y ^ 2 / 8 := by norm_num [Nat.factorial]; ring
        rw [h5] at h4
        exact h4.trans (Real.exp_le_exp.2 h1)
      rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      exact h3
    have h6 : 16 / y ^ 2 = 16 * (2500 / 6561 : ℝ) ^ n := by
      rw [hy, ← pow_mul, mul_comm n 2, pow_mul, div_eq_mul_inv, ← inv_pow]
      norm_num
    calc 2 * Real.exp (-((9 / 10 : ℝ) ^ n) ^ 2 / (2 * v)) ≤ 2 * (8 / y ^ 2) := by gcongr
      _ = 16 / y ^ 2 := by ring
      _ = _ := h6

section modification

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

theorem increment_tail (hX : IsPreBrownianReal X P) (s t : ℝ≥0) (n : ℕ) (h : nndist s.1 t.1 ≤ 1 / 2 ^ n) :
    P.real {ω | (9 / 10 : ℝ) ^ n ≤ |X s ω - X t ω|} ≤ 16 * (2500 / 6561 : ℝ) ^ n := by
  have hl := hX.hasLaw_sub s t
  have hm : MeasurableSet {x : ℝ | (9 / 10 : ℝ) ^ n ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  have e : P.real {ω | (9 / 10 : ℝ) ^ n ≤ |X s ω - X t ω|} =
      (gaussianReal 0 (nndist s.1 t.1)).real {x | (9 / 10 : ℝ) ^ n ≤ |x|} := by
    rw [← hl.map_eq, measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hl.aemeasurable hm]
    rfl
  rw [e]
  exact gauss_dyadic_tail n h

theorem nndist_val_le {s t c : ℝ≥0} (h1 : t ≤ s) (h2 : s ≤ t + c) : nndist s.1 t.1 ≤ c := by
  rw [← NNReal.coe_le_coe, coe_nndist, Real.dist_eq]
  change |(s : ℝ) - (t : ℝ)| ≤ (c : ℝ)
  have h1' : (t : ℝ) ≤ s := h1
  have h2' : (s : ℝ) ≤ t + c := by exact_mod_cast h2
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Some increment over a cell of the grid of mesh `2^-n` before time `n` is at least `(9/10)^n`. -/
def badEvent (X : ℝ≥0 → Ω → ℝ) (n : ℕ) : Set Ω := {ω | ∃ k < n * 2 ^ n,
  (9 / 10 : ℝ) ^ n ≤ |X (((k + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n)) ω - X ((k : ℝ≥0) * (1 / 2 ^ n)) ω|}

theorem badEvent_le (hX : IsPreBrownianReal X P) (n : ℕ) :
    P.real (badEvent X n) ≤ 16 * ((n : ℝ) ^ 1 * (5000 / 6561 : ℝ) ^ n) := by
  have hP : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have hsub : badEvent X n ⊆ ⋃ k ∈ Finset.range (n * 2 ^ n),
      {ω | (9 / 10 : ℝ) ^ n ≤ |X (((k + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n)) ω - X ((k : ℝ≥0) * (1 / 2 ^ n)) ω|} := by
    rintro ω ⟨k, hk, h⟩
    exact mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, h⟩
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k _ => increment_tail hX _ _ n (nndist_val_le ?_ ?_)).trans (le_of_eq ?_)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) zero_le
  · refine le_of_eq ?_
    push_cast
    ring
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_one]
    push_cast
    have : (5000 / 6561 : ℝ) ^ n = 2 ^ n * (2500 / 6561 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    rw [this]; ring

theorem summable_nat_geometric (a : ℝ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Summable fun n : ℕ => a * ((n : ℝ) ^ 1 * q ^ n) :=
  (summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])).mul_left a

theorem ae_exists_limit (hX : IsPreBrownianReal X P) :
    ∀ᵐ ω ∂P, ∃ y : ℝ≥0 → ℝ, Continuous y ∧ ∀ t, Tendsto (fun n => X (dpt n t) ω) atTop (𝓝 (y t)) := by
  have hP : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have hAs := summable_nat_geometric 16 (q := 5000 / 6561) (by norm_num) (by norm_num)
  filter_upwards [ae_eventually_notMem_of_real (badEvent_le hX) hAs] with ω hω
  refine exists_continuous_limit (fun t => X t ω) (hω.mono fun n hn k hk => ?_)
  by_contra hc
  exact hn ⟨k, hk, not_lt.1 hc⟩

theorem ae_tendsto_dpt (hX : IsPreBrownianReal X P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X (dpt n t) ω) atTop (𝓝 (X t ω)) := by
  have hP : IsProbabilityMeasure P := hX.isGaussianProcess.isProbabilityMeasure
  have hb : ∀ n, P.real {ω | (9 / 10 : ℝ) ^ n ≤ |X t ω - X (dpt n t) ω|} ≤ 16 * (2500 / 6561 : ℝ) ^ n := fun n =>
    increment_tail hX t (dpt n t) n (nndist_val_le (dyadic_bounds t n).1 (dyadic_bounds t n).2)
  have hs : Summable fun n : ℕ => 16 * (2500 / 6561 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  filter_upwards [ae_eventually_notMem_of_real hb hs] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hω.mono fun n hn => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 / 10 : ℝ)) (by norm_num) (by norm_num))
  rw [norm_sub_rev]
  exact (not_le.1 hn).le

open Classical in
/-- The modification: the limit along the grids where it exists and is continuous, zero elsewhere. -/
noncomputable def contMod (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if h : ∃ y : ℝ≥0 → ℝ, Continuous y ∧ ∀ t, Tendsto (fun n => X (dpt n t) ω) atTop (𝓝 (y t)) then h.choose t else 0

/-- **Every pre-Brownian motion has a modification with almost surely continuous paths.** -/
theorem isBrownian_contMod (hX : IsPreBrownianReal X P) : IsBrownianReal (contMod X) P := by
  refine ⟨hX.congr fun t => ?_, ?_⟩
  · filter_upwards [ae_exists_limit hX, ae_tendsto_dpt hX t] with ω h1 h2
    have e : contMod X t ω = h1.choose t := by rw [contMod, dite_eq_left h1]
    rw [e]
    exact tendsto_nhds_unique h2 (h1.choose_spec.2 t)
  · filter_upwards [ae_exists_limit hX] with ω h1
    have e : (fun t => contMod X t ω) = h1.choose := by funext t; rw [contMod, dite_eq_left h1]
    rw [e]
    exact h1.choose_spec.1

end modification

/-- A real Brownian motion exists. -/
theorem exists_brownian : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
    IsBrownianReal B P := by
  obtain ⟨Ω, m, P, X, hX⟩ := exists_preBrownian
  exact ⟨Ω, m, P, contMod X, isBrownian_contMod hX⟩

theorem IsBrownianReal.comp_measurePreserving {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {f : Ω' → Ω} (hf : MeasurePreserving f P' P) :
    IsBrownianReal (fun t ω => B t (f ω)) P' where
  hasLaw I := (hB.hasLaw I).comp hf.hasLaw
  cont := hf.quasiMeasurePreserving.ae hB.cont

/-- **Witness**: a planar Brownian motion started at `z` exists, for every `z`. -/
theorem exists_planarBrownian (z : ℂ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℂ),
    IsPlanarBrownian W z P := by
  obtain ⟨Ω, m, P, B, hB⟩ := exists_brownian
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  refine ⟨Ω × Ω, inferInstance, P.prod P, fun t ω => z + ((B t ω.1 : ℂ) + B t ω.2 * Complex.I), ?_, ?_, ?_⟩
  · simpa using IsBrownianReal.comp_measurePreserving hB measurePreserving_fst
  · simpa using IsBrownianReal.comp_measurePreserving hB measurePreserving_snd
  · have e1 : (fun (ω : Ω × Ω) (t : ℝ≥0) => (z + ((B t ω.1 : ℂ) + B t ω.2 * Complex.I) - z).re) =
        fun ω t => B t ω.1 := by funext ω t; simp
    have e2 : (fun (ω : Ω × Ω) (t : ℝ≥0) => (z + ((B t ω.1 : ℂ) + B t ω.2 * Complex.I) - z).im) =
        fun ω t => B t ω.2 := by funext ω t; simp
    rw [e1, e2, indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    set S : Set Ω := {ω | (fun u => B u ω) ∈ s}
    set T : Set Ω := {ω | (fun u => B u ω) ∈ t}
    have h1 : (fun (ω : Ω × Ω) (u : ℝ≥0) => B u ω.1) ⁻¹' s = S ×ˢ univ := by ext ω; simp [S]
    have h2 : (fun (ω : Ω × Ω) (u : ℝ≥0) => B u ω.2) ⁻¹' t = univ ×ˢ T := by ext ω; simp [T]
    rw [h1, h2, prod_inter_prod, univ_inter, inter_univ, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    simp

end Paper1Revision94D
