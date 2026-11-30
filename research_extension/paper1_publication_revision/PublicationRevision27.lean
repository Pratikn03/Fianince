import PublicationRevision26
import PublicationRevision22

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology ProbabilityTheory Matrix Classical

namespace Paper1Revision27

/-- The covariance section of an integer-indexed stationary record. -/
def covarianceSection (n : ℕ) (γ : ℤ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => γ ((i.val : ℤ) - j.val)

theorem covariance_section_eq_of_stationary {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℤ → Ω → ℝ) (γ : ℤ → ℝ)
    (h : ∀ i j, cov[X i, X j; P] = γ (i - j)) (n : ℕ) (a : ℤ) :
    (fun i j : Fin n => cov[X (a + i.val), X (a + j.val); P]) =
      covarianceSection n γ := by
  funext i j
  rw [h]
  unfold covarianceSection
  congr 1
  ring

/-- Observed return = independent fundamental increment + differenced pricing error. -/
def observedReturn {Ω : Type*} (X F : ℤ → Ω → ℝ) (t : ℤ) : Ω → ℝ :=
  F t + (X t - X (t - 1))

/-- Derive the actual return covariance from pricing-error stationarity and
the cross-covariance conditions on fundamental increments. -/
theorem observed_return_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X F : ℤ → Ω → ℝ)
    (γ : ℤ → ℝ) (variance : ℝ) (hX : ∀ t, MemLp (X t) 2 P)
    (hF : ∀ t, MemLp (F t) 2 P)
    (hcov : ∀ i j, cov[X i, X j; P] = γ (i - j))
    (hcross : ∀ i j, cov[F i, X j; P] = 0)
    (hnews : ∀ i j, cov[F i, F j; P] = if i = j then variance else 0)
    (t s : ℤ) :
    cov[observedReturn X F t, observedReturn X F s; P] =
      (if t = s then variance else 0) +
        (2 * γ (t - s) - γ (t - s + 1) - γ (t - s - 1)) := by
  let D (t : ℤ) := X t - X (t - 1)
  have hD (i : ℤ) : MemLp (D i) 2 P := (hX i).sub (hX (i - 1))
  have hCD (i j : ℤ) : cov[F i, D j; P] = 0 := by
    dsimp only [D]
    rw [covariance_sub_right (hF i) (hX j) (hX (j - 1)), hcross, hcross, sub_zero]
  change cov[F t + D t, F s + D s; P] = _
  rw [covariance_add_left (hF t) (hD t) ((hF s).add (hD s)),
    covariance_add_right (hF t) (hF s) (hD s),
    covariance_add_right (hD t) (hF s) (hD s),
    hCD t s, covariance_comm (D t) (F s), hCD s t, hnews]
  dsimp only [D]
  rw [covariance_sub_sub (hX t) (hX (t - 1)) (hX s) (hX (s - 1))]
  simp only [hcov]
  rw [show t - (s - 1) = t - s + 1 by ring,
    show t - 1 - s = t - s - 1 by ring,
    show t - 1 - (s - 1) = t - s by ring]
  ring

/-- Every translated finite return record has the same Toeplitz covariance. -/
theorem observed_return_section {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X F : ℤ → Ω → ℝ)
    (γ : ℤ → ℝ) (ν : ℝ) (hX : ∀ t, MemLp (X t) 2 P)
    (hF : ∀ t, MemLp (F t) 2 P)
    (hcov : ∀ i j, cov[X i, X j; P] = γ (i - j))
    (hcross : ∀ i j, cov[F i, X j; P] = 0)
    (hnews : ∀ i j, cov[F i, F j; P] = if i = j then ν else 0)
    (n : ℕ) (a : ℤ) :
    (fun i j : Fin n => cov[observedReturn X F (a + i.val),
      observedReturn X F (a + j.val); P]) =
      covarianceSection n (fun h =>
        (if h = 0 then ν else 0) + (2 * γ h - γ (h + 1) - γ (h - 1))) := by
  apply covariance_section_eq_of_stationary
  intro i j
  rw [observed_return_covariance P X F γ ν hX hF hcov hcross hnews]
  simp only [sub_eq_zero]

/-- The return lag method consumes the actual return covariance sequence. -/
theorem observed_covariance_inversion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X F : ℤ → Ω → ℝ)
    (γ : ℤ → ℝ) (ν C r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (hX : ∀ t, MemLp (X t) 2 P) (hF : ∀ t, MemLp (F t) 2 P)
    (hcov : ∀ i j, cov[X i, X j; P] = γ (i - j))
    (hcross : ∀ i j, cov[F i, X j; P] = 0)
    (hnews : ∀ i j, cov[F i, F j; P] = if i = j then ν else 0)
    (hdecay : ∀ i : ℕ, |γ i| ≤ C * r ^ i) (h : ℕ) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) *
      cov[observedReturn X F (h + 1 + j : ℕ), observedReturn X F 0; P]) (-γ h) := by
  have hs := Paper1RawPrice.geometric_acov_inversion (fun i => γ (i : ℤ)) C r hr hr' hdecay h
  convert hs using 1
  funext j
  congr 1
  rw [observed_return_covariance P X F γ ν hX hF hcov hcross hnews]
  have hn : (↑(h + 1 + j) : ℤ) ≠ 0 := by exact_mod_cast (by omega : h + 1 + j ≠ 0)
  rw [ite_eq_right hn, zero_add, sub_zero]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [show (h : ℤ) + 1 + j + 1 = h + j + 2 by ring,
    show (h : ℤ) + 1 + j - 1 = h + j by ring]
  ring

/-- A finite-section shift. The entry is zero when the shifted index falls
outside the section. -/
def finiteShift (n : ℕ) (step : ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (j.val : ℤ) = (i.val : ℤ) + step then 1 else 0

def walkValid (n : ℕ) (start : ℤ) : List ℤ → Prop
  | [] => True
  | k :: rest => (0 ≤ start + k ∧ start + k < (n : ℤ)) ∧ walkValid n (start + k) rest

noncomputable def shiftProduct (n : ℕ) (steps : List ℤ) :
    Matrix (Fin n) (Fin n) ℝ := (steps.map (finiteShift n)).prod

/-- Every entry of a mixed shift product is its unique admissible walk indicator. -/
theorem shift_product_entry (n : ℕ) (steps : List ℤ) (i j : Fin n) :
    shiftProduct n steps i j =
      if (j.val : ℤ) = (i.val : ℤ) + steps.sum ∧ walkValid n i.val steps then 1 else 0 := by
  classical
  induction steps generalizing i j with
  | nil =>
    have h : (j.val : ℤ) = (i.val : ℤ) ↔ i = j := by
      exact ⟨fun h => Fin.ext (by exact_mod_cast h.symm), fun h => by rw [h]⟩
    simp [shiftProduct, Matrix.one_apply, walkValid, h]
  | cons k rest ih =>
    change (finiteShift n k * shiftProduct n rest) i j = _
    rw [Matrix.mul_apply]
    by_cases h : 0 ≤ (i.val : ℤ) + k ∧ (i.val : ℤ) + k < n
    · let q : Fin n := ⟨((i.val : ℤ) + k).toNat, by omega⟩
      have hq : (q.val : ℤ) = (i.val : ℤ) + k := by
        exact Int.toNat_of_nonneg h.1
      rw [Finset.sum_eq_single q]
      · rw [show finiteShift n k i q = 1 by simp [finiteShift, hq], one_mul, ih]
        simp only [List.sum_cons, walkValid, h, true_and, hq, add_assoc]
      · intro z _ hz
        have hneq : (z.val : ℤ) ≠ (i.val : ℤ) + k := by
          intro he
          apply hz
          apply Fin.ext
          exact_mod_cast (he.trans hq.symm)
        simp [finiteShift, hneq]
      · simp
    · have hall : ∀ z : Fin n, (z.val : ℤ) ≠ (i.val : ℤ) + k := by
        intro z hz
        apply h
        have hz' := z.isLt
        omega
      simp [finiteShift, hall, walkValid, h]

/-- A closed walk contributes to the mixed Toeplitz-shift trace exactly when
it stays within the section. An open walk contributes zero. -/
theorem mixed_toeplitz_shift_trace (n : ℕ) (steps : List ℤ) :
    (shiftProduct n steps).trace =
      if steps.sum = 0 then ∑ i : Fin n, if walkValid n i.val steps then 1 else 0 else 0 := by
  classical
  unfold Matrix.trace Matrix.diag
  simp_rw [shift_product_entry]
  by_cases h : steps.sum = 0
  · simp [h]
  · have hh (i : Fin n) : (i.val : ℤ) ≠ (i.val : ℤ) + steps.sum := by
      intro he
      apply h
      omega
    simp [h, hh]

/-- Minimum partial shift, including the initial offset zero. -/
def walkLow : List ℤ → ℤ
  | [] => 0
  | k :: rest => min 0 (k + walkLow rest)

/-- Maximum partial shift, including the initial offset zero. -/
def walkHigh : List ℤ → ℤ
  | [] => 0
  | k :: rest => max 0 (k + walkHigh rest)

private theorem walkValid_bounds (n : ℕ) (s : ℤ) (steps : List ℤ) :
    ((0 ≤ s ∧ s < (n : ℤ)) ∧ walkValid n s steps) ↔
      0 ≤ s + walkLow steps ∧ s + walkHigh steps < (n : ℤ) := by
  induction steps generalizing s with
  | nil => simp [walkValid, walkLow, walkHigh]
  | cons k rest ih =>
    simp only [walkValid, walkLow, walkHigh, ih (s + k), add_min, add_max, add_zero,
      le_min_iff, max_lt_iff, ← add_assoc]
    tauto

/-- The trace of a closed shift product counts the legal starting indices. -/
theorem closed_shift_trace_eq_width (n : ℕ) (steps : List ℤ) (h : steps.sum = 0) :
    (shiftProduct n steps).trace = ((n - (walkHigh steps - walkLow steps).toNat : ℕ) : ℝ) := by
  classical
  have hlo : walkLow steps ≤ 0 := by cases steps <;> simp [walkLow]
  have hhi : 0 ≤ walkHigh steps := by cases steps <;> simp [walkHigh]
  let S := (Finset.univ : Finset (Fin n)).filter fun i => walkValid n i.val steps
  let T := Finset.Ico (-walkLow steps) ((n : ℤ) - walkHigh steps)
  have hmem (i : Fin n) : i ∈ S ↔ (i.val : ℤ) ∈ T := by
    have hb : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) < n := by exact_mod_cast (show 0 ≤ i.val ∧ i.val < n from ⟨Nat.zero_le _, i.isLt⟩)
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    rw [← true_and (walkValid n i.val steps), ← iff_true_intro hb, walkValid_bounds]
    omega
  have hcard : S.card = T.card := by
    apply Finset.card_bij (fun i _ => (i.val : ℤ))
    · exact fun i hi => (hmem i).1 hi
    · intro i _ j _ hij
      exact Fin.ext (by exact_mod_cast hij)
    · intro j hj
      have hj' : -walkLow steps ≤ j ∧ j < (n : ℤ) - walkHigh steps := Finset.mem_Ico.mp hj
      let i : Fin n := ⟨j.toNat, by omega⟩
      have he : (i.val : ℤ) = j := Int.toNat_of_nonneg (by omega)
      exact ⟨i, (hmem i).2 (he.symm ▸ hj), he⟩
  rw [mixed_toeplitz_shift_trace, ite_eq_left h]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  change (S.card : ℝ) = _
  rw [hcard, show T.card = (n - (walkHigh steps - walkLow steps).toNat : ℕ) by
    dsimp only [T]
    rw [Int.card_Ico]
    omega]

/-- The normalized trace of a fixed shift product converges to its zero total
lag indicator. -/
theorem mixed_shift_normalized_trace_limit (steps : List ℤ) :
    Tendsto (fun n : ℕ => (shiftProduct n steps).trace / (n : ℝ)) atTop
      (𝓝 (if steps.sum = 0 then 1 else 0)) := by
  by_cases h : steps.sum = 0
  · simp only [ite_eq_left h]
    have ht := Paper1Revision24.toeplitz_closed_path_trace_limit ({()} : Finset Unit)
      (fun _ => (walkHigh steps - walkLow steps).toNat) (fun _ => 1)
    simpa only [closed_shift_trace_eq_width _ _ h, Finset.sum_singleton, mul_one] using ht
  · simpa only [mixed_toeplitz_shift_trace, ite_eq_right h, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

/-- The normalized trace of a finite weighted sum of shift products
converges to the total weight of the closed paths. -/
theorem finite_shift_expansion_normalized_trace_limit {I : Type*}
    (paths : Finset I) (steps : I → List ℤ) (weight : I → ℝ) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ paths, weight i • shiftProduct n (steps i)).trace / (n : ℝ)) atTop
      (𝓝 (∑ i ∈ paths, if (steps i).sum = 0 then weight i else 0)) := by
  classical
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  apply tendsto_finsetSum
  intro i _
  simpa only [mul_ite, mul_one, mul_zero] using
    (mixed_shift_normalized_trace_limit (steps i)).const_mul (weight i)

/-- Every real point of the centered slit has an explicit circular preimage. -/
theorem centered_slit_joukowski_preimage (a x : ℝ) (ha : 0 < a) (hx : |x| ≤ a) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (a : ℂ) / 2 * (u + u⁻¹) = (x : ℂ) := by
  let p := x / a
  let q := Real.sqrt (1 - p ^ 2)
  let u : ℂ := ⟨p, q⟩
  have hp : |p| ≤ 1 := by
    dsimp [p]
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]
    exact hx
  have hnon : 0 ≤ 1 - p ^ 2 := by
    have h := (abs_le.mp hp)
    nlinarith [mul_nonneg (show 0 ≤ 1 - p by linarith [h.2])
      (show 0 ≤ 1 + p by linarith [h.1])]
  have hq : q ^ 2 = 1 - p ^ 2 := Real.sq_sqrt hnon
  have hn : Complex.normSq u = 1 := by
    change p * p + q * q = 1
    nlinarith only [hq]
  have hu : ‖u‖ = 1 := by rw [Complex.norm_def, hn, Real.sqrt_one]
  have hi : u⁻¹ = star u := by
    simp [Complex.inv_def, hn]
  refine ⟨u, hu, ?_⟩
  rw [hi]
  apply Complex.ext
  · simp [u, p, Complex.mul_re, Complex.add_re]
    field_simp
    ring
  · simp [u, Complex.mul_im, Complex.add_im]

/-- The quantitative distance bound holds against every point of the real slit. -/
theorem distance_to_centered_slit (a x : ℝ) (ha : 0 < a) (hx : |x| ≤ a)
    (v : ℂ) (hv : 1 ≤ ‖v‖) :
    a / (2 * ‖v‖) * (‖v‖ - 1) ^ 2 ≤
      ‖(a : ℂ) / 2 * (v + v⁻¹) - (x : ℂ)‖ := by
  obtain ⟨u, hu, he⟩ := centered_slit_joukowski_preimage a x ha hx
  rw [← he]
  exact Paper1RawPrice.joukowski_slit_distance a ha.le u v hu hv

/-- A continuous monitoring loss admits a global response on the allowed compact interval. -/
theorem monitoring_best_response_exists (power : ℝ → ℝ) (k p L c δ : ℝ)
    (hp : 1 ≤ p) (hδ : 0 ≤ δ) (hpower : Continuous power) :
    ∃ d ∈ Icc 0 δ, IsMinOn (fun y : ℝ => L * power (k * y ^ p) + c * (δ - y) ^ 2) (Icc 0 δ) d := by
  have hshift : Continuous (fun y : ℝ => k * y ^ p) :=
    continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (zero_le_one.trans hp)))
  have hcont : Continuous (fun y : ℝ => L * power (k * y ^ p) + c * (δ - y) ^ 2) :=
    (continuous_const.mul (hpower.comp hshift)).add
      (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))
  exact isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hδ⟩ hcont.continuousOn

/-- The derivative of the power contribution at zero spacing vanishes for
the paper's exponent. The distortion term then excludes a zero-spacing response. -/
theorem monitoring_zero_not_minimizer (power : ℝ → ℝ) (k p L c δ g : ℝ)
    (hp : 1 < p) (hc : 0 < c) (hδ : 0 < δ) (hpower : HasDerivAt power g 0) :
    ¬ IsMinOn (fun y : ℝ => L * power (k * y ^ p) + c * (δ - y) ^ 2) (Icc 0 δ) 0 := by
  let f := fun y : ℝ => L * power (k * y ^ p) + c * (δ - y) ^ 2
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs : HasDerivAt (fun y : ℝ => k * y ^ p) 0 0 := by
    have h := (Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := p) (Or.inr hp.le)).const_mul k
    simpa [Real.zero_rpow (sub_pos.mpr hp).ne'] using h
  have hz : k * (0 : ℝ) ^ p = 0 := by rw [Real.zero_rpow hp0.ne', mul_zero]
  have ht : HasDerivAt (fun y : ℝ => power (k * y ^ p)) 0 0 := by
    have h := hpower
    rw [← hz] at h
    simpa only [Function.comp_def, mul_zero] using h.comp 0 hs
  have hcost : HasDerivAt (fun y : ℝ => c * (δ - y) ^ 2) (-2 * c * δ) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_sub δ).pow 2).const_mul c
    convert h using 1
    · simp [Pi.pow_apply]
    · simp
      ring
  have hf : HasDerivAt f (-2 * c * δ) 0 := by
    change HasDerivAt ((fun y : ℝ => L * power (k * y ^ p)) + fun y => c * (δ - y) ^ 2) _ 0
    simpa only [mul_zero, zero_add] using (ht.const_mul L).add hcost
  intro hm
  have hsl := hf.tendsto_slope_zero_right
  have he := (tendsto_order.1 hsl).2 0 (by nlinarith [mul_pos hc hδ])
  have hb : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d < δ :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)
  have he' := he.and (hb.and self_mem_nhdsWithin)
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := he'.exists
  have hfd : f 0 ≤ f d := hm (show d ∈ Icc 0 δ from ⟨hd₃.le, hd₂.le⟩)
  have hnon : 0 ≤ (f d - f 0) / d := div_nonneg (sub_nonneg.mpr hfd) hd₃.le
  rw [zero_add, smul_eq_mul, ← div_eq_inv_mul] at hd₁
  exact (not_lt_of_ge hnon) hd₁

/-- Strictly positive slope at the undistorted endpoint excludes it
from the set of global monitoring responses. -/
theorem monitoring_upper_not_minimizer (power : ℝ → ℝ) (k p L c δ g : ℝ)
    (hp : 0 < p) (hk : 0 < k) (hL : 0 < L) (hδ : 0 < δ) (hg : 0 < g)
    (hpower : HasDerivAt power g (k * δ ^ p)) :
    ¬ IsMinOn (fun y : ℝ => L * power (k * y ^ p) + c * (δ - y) ^ 2)
      (Icc 0 δ) δ := by
  let f := fun y : ℝ => L * power (k * y ^ p) + c * (δ - y) ^ 2
  have hs := (Real.hasDerivAt_rpow_const (x := δ) (p := p) (Or.inl hδ.ne')).const_mul k
  have ht := (hpower.comp δ hs).const_mul L
  have hc : HasDerivAt (fun y : ℝ => c * (δ - y) ^ 2) 0 δ := by
    simpa [Pi.pow_apply] using ((((hasDerivAt_id δ).const_sub δ).pow 2).const_mul c)
  have hf : HasDerivAt f (L * (g * (k * (p * δ ^ (p - 1))))) δ := by
    change HasDerivAt ((fun y : ℝ => L * power (k * y ^ p)) + fun y => c * (δ - y) ^ 2) _ δ
    simpa only [Function.comp_def, add_zero] using ht.add hc
  have hpos : 0 < L * (g * (k * (p * δ ^ (p - 1)))) :=
    mul_pos hL (mul_pos hg (mul_pos hk (mul_pos hp (Real.rpow_pos_of_pos hδ _))))
  intro hm
  have he := (tendsto_order.1 hf.tendsto_slope_zero_left).1 0 hpos
  have hb : ∀ᶠ d : ℝ in 𝓝[<] (0 : ℝ), -δ < d :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (neg_lt_zero.mpr hδ))
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := (he.and (hb.and self_mem_nhdsWithin)).exists
  have hfd : f δ ≤ f (δ + d) := hm (show δ + d ∈ Icc 0 δ from ⟨by linarith, by linarith⟩)
  have hnon : (f (δ + d) - f δ) / d ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hfd) hd₃.le
  rw [smul_eq_mul, ← div_eq_inv_mul] at hd₁
  exact (not_lt_of_ge hnon) hd₁

/-- A uniform power envelope and a strict high-stakes margin localize
every minimizing spacing, uniformly across the allowed monitoring levels. -/
theorem monitoring_uniform_high_stakes_localization {A : Type*}
    (levels : Set A) (size : A → ℝ) (power : ℕ → A → ℝ → ℝ)
    (L c δ maxSize : ℝ) (hL : 0 < L) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hmargin : c * δ ^ 2 < L * (1 - maxSize))
    (hsize : ∀ a ∈ levels, size a ≤ maxSize)
    (hzero : ∀ n a, power n a 0 = size a)
    (hsaturate : ∀ ε > 0, ∀ η > 0, ∀ᶠ n in atTop,
      ∀ a ∈ levels, ∀ d ∈ Icc ε δ, 1 - η ≤ power n a d)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ levels, ∀ d ∈ Icc 0 δ,
      IsMinOn (fun y => L * power n a y + c * (δ - y) ^ 2) (Icc 0 δ) d → d < ε := by
  let η := (L * (1 - maxSize) - c * δ ^ 2) / (2 * L)
  have hη : 0 < η := div_pos (sub_pos.mpr hmargin) (by positivity)
  have hbudget : L * maxSize + c * δ ^ 2 < L * (1 - η) := by
    have ht : η * (2 * L) = L * (1 - maxSize) - c * δ ^ 2 :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [hmargin, ht]
  filter_upwards [hsaturate ε hε η hη] with n hn
  intro a ha d hd hmin
  by_contra! hde
  have hb := mul_le_mul_of_nonneg_left (hn a ha d ⟨hde, hd.2⟩) hL.le
  have hs := mul_le_mul_of_nonneg_left (hsize a ha) hL.le
  have hm := hmin (show (0 : ℝ) ∈ Icc 0 δ from ⟨le_rfl, hδ⟩)
  change L * power n a d + c * (δ - d) ^ 2 ≤ L * power n a 0 + c * (δ - 0) ^ 2 at hm
  rw [hzero n a, sub_zero] at hm
  have hnneg : 0 ≤ c * (δ - d) ^ 2 := by positivity
  linarith only [hb, hs, hm, hnneg, hbudget]

/-- Comparing a minimizing spacing with zero controls the detection
premium. This bound is uniform whenever the spacing is uniformly small. -/
theorem monitoring_power_premium_bound (power : ℝ → ℝ) (L c δ d : ℝ)
    (hL : 0 < L) (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hmin : IsMinOn (fun y => L * power y + c * (δ - y) ^ 2) (Icc 0 δ) d) :
    power d - power 0 ≤ 2 * c * δ * d / L := by
  have hm := hmin (show (0 : ℝ) ∈ Icc 0 δ from ⟨le_rfl, hδ⟩)
  change L * power d + c * (δ - d) ^ 2 ≤ L * power 0 + c * (δ - 0) ^ 2 at hm
  rw [sub_zero] at hm
  apply (le_div_iff₀ hL).2
  nlinarith only [hm, mul_nonneg hc (sq_nonneg d)]

/-- Geometrically bounded stable-filter coefficients give a summable,
geometrically bounded covariance convolution. -/
theorem filter_covariance_decay (ψ : ℕ → ℝ) (C r : ℝ)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1) (hψ : ∀ j, |ψ j| ≤ C * r ^ j) (h : ℕ) :
    Summable (fun j => ‖ψ j * ψ (j + h)‖) ∧
      |∑' j, ψ j * ψ (j + h)| ≤ C ^ 2 * r ^ h / (1 - r ^ 2) := by
  have hsquare : r ^ 2 < 1 := by nlinarith
  have hb (j : ℕ) : ‖ψ j * ψ (j + h)‖ ≤ (C ^ 2 * r ^ h) * (r ^ 2) ^ j := by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (C * r ^ j) * (C * r ^ (j + h)) :=
        mul_le_mul (hψ j) (hψ (j + h)) (abs_nonneg _) (by positivity)
      _ = _ := by
        rw [pow_add, ← pow_mul, Nat.mul_comm, pow_mul]
        ring
  have hs := (summable_geometric_of_lt_one (by positivity : 0 ≤ r ^ 2) hsquare).mul_left (C ^ 2 * r ^ h)
  have hsum := hs.of_nonneg_of_le (fun j => norm_nonneg _) hb
  refine ⟨hsum, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum hb hs).trans_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity : 0 ≤ r ^ 2) hsquare, div_eq_mul_inv]

/-- The empirical inversion has a finite error bound on the lag event,
including the deterministic unobserved-lag remainder. -/
theorem truncated_return_inversion_error (c d : ℕ → ℝ) (C r e : ℝ)
    (hc : ∀ i, |c i| ≤ C * r ^ i) (h n : ℕ)
    (herror : ∀ j ∈ Finset.range n, |d (h + 1 + j) -
      (2 * c (h + 1 + j) - c (h + j) - c (h + j + 2))| ≤ e) :
    |(-∑ j ∈ Finset.range n, ((j : ℝ) + 1) * d (h + 1 + j)) - c h| ≤
      (∑ j ∈ Finset.range n, ((j : ℝ) + 1)) * e +
        C * (((n : ℝ) + 1) * r ^ (h + n) + (n : ℝ) * r ^ (h + n + 1)) := by
  have he := Paper1Revision24.weighted_record_error (Finset.range n) (fun j => (j : ℝ) + 1)
    (fun j => 2 * c (h + 1 + j) - c (h + j) - c (h + j + 2)) (fun j => d (h + 1 + j))
    (c h + ∑ j ∈ Finset.range n, ((j : ℝ) + 1) *
      (2 * c (h + 1 + j) - c (h + j) - c (h + j + 2))) e
    (C * (((n : ℝ) + 1) * r ^ (h + n) + (n : ℝ) * r ^ (h + n + 1)))
    (fun j _ => by positivity) herror (Paper1RawPrice.geometric_acov_truncation c C r hc h n)
  rw [show (-∑ j ∈ Finset.range n, ((j : ℝ) + 1) * d (h + 1 + j)) - c h =
    -(c h + ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * d (h + 1 + j)) by ring, abs_neg]
  convert he using 1
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- The estimator calls the fallback precisely when its record fails the
admissibility check, giving a single total function on observed records. -/
noncomputable def guardedEstimator {R B : Type*}
    (admissible : R → Prop) (fit : R → B) (fallback : B) (record : R) : B :=
  if admissible record then fit record else fallback

/-- A good-record event gives the desired guarantee for the total estimator
including its fallback branch. -/
theorem guarded_estimator_failure_le {R B : Type*} [MeasurableSpace R]
    (P : Measure R) (admissible : R → Prop) (fit : R → B) (fallback : B)
    (good : Set R) (success : B → Prop)
    (hgood : ∀ r ∈ good, admissible r ∧ success (fit r)) :
    P {r | ¬ success (guardedEstimator admissible fit fallback r)} ≤ P goodᶜ := by
  apply measure_mono
  intro r hr hg
  exact hr (by simpa only [guardedEstimator, ite_eq_left (hgood r hg).1] using (hgood r hg).2)

end Paper1Revision27
