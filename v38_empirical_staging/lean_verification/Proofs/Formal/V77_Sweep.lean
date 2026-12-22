import Mathlib

/-!
# prop:sweep_extrapolate — a rate sweep predicts the response to an untried charge

Buying unit `i` maximizes `m x - (b/2) x²` net of fees, `m > 0`, `b > 0`, at a fixed public history.
`rateFlow m b θ = (m-θ)₊/b` and `quadFlow m b ν = m/(b+ν)` are its orders under a proportional buy
rate `θ` and under a quadratic charge `(ν/2)x²`; `rateFlow_unique_max`, `quadFlow_unique_max` show
that they are the unique optimal orders among ALL real orders (a sell rate `θm ≥ 0` is allowed).

* `no_fee_invariant`, `rate_range`, `quad_range` — part (i);
* `curve_determines_jumps`, `curve_determines_values` — part (ii), distinct values and `Σ 1/b`;
* `curve_determines_distinct`, `quad_determined` — part (ii), distinct `m_i`;
* `curve_at_every_rate`, `tied_not_quad` — part (ii), ties;
* `sweep_extrapolate` — the whole printed proposition in one statement.

Differences from print.  (a) There is at least one unit (`[Nonempty ι]`): with none, `B₀ = 0` and
the printed interval `[0,B₀)` is empty while the flow is `0`.  (b) "Determines" is stated as: two
populations (possibly of different sizes) with the same curve on `θ > 0` have the same quantity.
(c) The tie clause is proved in the strong form: EVERY population with a tie has a partner with the
same curve at every rate and a different flow under EVERY quadratic charge `ν > 0`.
-/

open Finset

namespace V77Sweep

/-- Order under a proportional buy rate `θ`. -/
noncomputable def rateFlow (m b θ : ℝ) : ℝ := max (m - θ) 0 / b

/-- Order under a quadratic charge `(ν/2) x²`. -/
noncomputable def quadFlow (m b ν : ℝ) : ℝ := m / (b + ν)

/-- `rateFlow` is the unique maximizer of `m x - (b/2)x² - θ x₊ - θm x₋` over all real `x`. -/
theorem rateFlow_unique_max {m b θ θm : ℝ} (hm : 0 < m) (hb : 0 < b) (hθm : 0 ≤ θm) (x : ℝ)
    (hx : x ≠ rateFlow m b θ) :
    m * x - b / 2 * x ^ 2 - θ * max x 0 - θm * max (-x) 0 <
      m * rateFlow m b θ - b / 2 * rateFlow m b θ ^ 2 - θ * max (rateFlow m b θ) 0
        - θm * max (-rateFlow m b θ) 0 := by
  have h0 : 0 ≤ rateFlow m b θ := div_nonneg (le_max_right _ _) hb.le
  rw [max_eq_left h0, max_eq_right (by linarith : -rateFlow m b θ ≤ 0)]
  have hsq : 0 < b / 2 * (x - rateFlow m b θ) ^ 2 := by
    have := sub_ne_zero.2 hx; positivity
  set y := rateFlow m b θ with hy
  have hby : b * y = max (m - θ) 0 := by rw [hy]; unfold rateFlow; field_simp
  have hyy : (m - θ) * y = b * y * y := by
    rw [hby]
    rcases le_total (m - θ) 0 with h | h
    · have : y = 0 := by rw [hy]; unfold rateFlow; rw [max_eq_right h, zero_div]
      rw [this]; ring
    · rw [max_eq_left h]
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    have : (m - θ) * x ≤ b * y * x := by
      rw [hby]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) h
    nlinarith
  · rw [max_eq_right h, max_eq_left (by linarith)]
    have h2 : 0 ≤ m * (-x) := mul_nonneg hm.le (by linarith)
    have h3 : 0 ≤ θm * (-x) := mul_nonneg hθm (by linarith)
    have h4 : 0 < b / 2 * (x ^ 2 + y ^ 2) := by
      refine mul_pos (by linarith) ?_
      by_contra hc
      have hx0 : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy0 : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact hx (by rw [pow_eq_zero_iff two_ne_zero] at hx0 hy0; rw [hx0, hy0])
    have h5 : m * y - θ * y = b * y ^ 2 := by linarith
    linarith

/-- `quadFlow` is the unique maximizer of `m x - (b/2)x² - (ν/2)x²`. -/
theorem quadFlow_unique_max {m b ν : ℝ} (hb : 0 < b) (hν : 0 ≤ ν) (x : ℝ)
    (hx : x ≠ quadFlow m b ν) :
    m * x - b / 2 * x ^ 2 - ν / 2 * x ^ 2 <
      m * quadFlow m b ν - b / 2 * quadFlow m b ν ^ 2 - ν / 2 * quadFlow m b ν ^ 2 := by
  have hc : 0 < b + ν := by linarith
  have hsq : 0 < (b + ν) / 2 * (x - quadFlow m b ν) ^ 2 := by
    have := sub_ne_zero.2 hx; positivity
  have h : (b + ν) * quadFlow m b ν = m := by unfold quadFlow; field_simp
  generalize quadFlow m b ν = q at *
  subst h
  linarith

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Total buy flow under the rate `θ`. -/
noncomputable def B (m b : ι → ℝ) (θ : ℝ) : ℝ := ∑ i, rateFlow (m i) (b i) θ

/-- Total buy flow under the quadratic charge `ν`. -/
noncomputable def Q (m b : ι → ℝ) (ν : ℝ) : ℝ := ∑ i, quadFlow (m i) (b i) ν

/-! ## Part (i) -/

/-- **(i)** Every unit's no-fee flow is unchanged by `(m,b) ↦ (λm, λb)`. -/
theorem no_fee_invariant {m b l : ℝ} (hm : 0 < m) (hb : 0 < b) (hl : 0 < l) :
    rateFlow (l * m) (l * b) 0 = rateFlow m b 0 ∧ rateFlow m b 0 = m / b := by
  unfold rateFlow
  rw [sub_zero, sub_zero, max_eq_left hm.le, max_eq_left (mul_pos hl hm).le]
  exact ⟨mul_div_mul_left _ _ hl.ne', rfl⟩

lemma rate_scaled {m b l θ : ℝ} (hl : 0 < l) :
    rateFlow (l * m) (l * b) θ = max (m - θ * l⁻¹) 0 / b := by
  unfold rateFlow
  have : l * m - θ = l * (m - θ * l⁻¹) := by field_simp
  rw [this, ← mul_zero l, ← mul_max_of_nonneg _ _ hl.le, mul_zero, mul_div_mul_left _ _ hl.ne']

lemma quad_scaled {m b l ν : ℝ} (hl : 0 < l) :
    quadFlow (l * m) (l * b) ν = m / (b + ν * l⁻¹) := by
  unfold quadFlow
  have : l * b + ν = l * (b + ν * l⁻¹) := by field_simp
  rw [this, mul_div_mul_left _ _ hl.ne']

/-- **(i)** Over all scalings, total buy flow under a rate `θ > 0` takes exactly the values in
`[0, B₀)`. -/
theorem rate_range [Nonempty ι] {m b : ι → ℝ} (hm : ∀ i, 0 < m i) (hb : ∀ i, 0 < b i) {θ : ℝ}
    (hθ : 0 < θ) :
    {y | ∃ l : ι → ℝ, (∀ i, 0 < l i) ∧ y = B (fun i => l i * m i) (fun i => l i * b i) θ} =
      Set.Ico 0 (∑ i, m i / b i) := by
  ext y
  constructor
  · rintro ⟨l, hl, rfl⟩
    unfold B
    refine ⟨sum_nonneg fun i _ => div_nonneg (le_max_right _ _) (mul_pos (hl i) (hb i)).le,
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => ?_⟩
    rw [rate_scaled (hl i)]
    refine div_lt_div_of_pos_right (max_lt ?_ (hm i)) (hb i)
    have : 0 < θ * (l i)⁻¹ := mul_pos hθ (inv_pos.2 (hl i))
    linarith
  · rintro ⟨h0, h1⟩
    -- move all scalings together, `l = 1/t`
    let f : ℝ → ℝ := fun t => ∑ i, max (m i - θ * t) 0 / b i
    have hf : Continuous f := by unfold f; fun_prop
    have f0 : f 0 = ∑ i, m i / b i := by
      simp only [f, mul_zero, sub_zero]
      exact sum_congr rfl fun i _ => by rw [max_eq_left (hm i).le]
    obtain ⟨T, hT, hTm⟩ : ∃ T, 0 < T ∧ ∀ i, m i ≤ θ * T := by
      refine ⟨(∑ i, m i) / θ, div_pos (sum_pos (fun i _ => hm i) univ_nonempty) hθ, fun i => ?_⟩
      rw [mul_div_cancel₀ _ hθ.ne']
      exact single_le_sum (fun j _ => (hm j).le) (mem_univ i)
    have fT : f T = 0 := sum_eq_zero fun i _ => by
      rw [max_eq_right (by linarith [hTm i]), zero_div]
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc' hT.le hf.continuousOn
      (show y ∈ Set.Icc (f T) (f 0) by rw [fT, f0]; exact ⟨h0, h1.le⟩)
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
      rw [← h, f0] at hty; exact h1.ne hty.symm
    refine ⟨fun _ => t⁻¹, fun _ => inv_pos.2 ht0, ?_⟩
    rw [← hty]; unfold B f
    exact sum_congr rfl fun i _ => by rw [rate_scaled (inv_pos.2 ht0), inv_inv]

/-- **(i)** Over all scalings, total buy flow under a quadratic charge `ν > 0` takes exactly the
values in `(0, B₀)`. -/
theorem quad_range [Nonempty ι] {m b : ι → ℝ} (hm : ∀ i, 0 < m i) (hb : ∀ i, 0 < b i) {ν : ℝ}
    (hν : 0 < ν) :
    {y | ∃ l : ι → ℝ, (∀ i, 0 < l i) ∧ y = Q (fun i => l i * m i) (fun i => l i * b i) ν} =
      Set.Ioo 0 (∑ i, m i / b i) := by
  ext y
  constructor
  · rintro ⟨l, hl, rfl⟩
    unfold Q
    refine ⟨sum_pos (fun i _ => ?_) univ_nonempty,
      sum_lt_sum_of_nonempty univ_nonempty fun i _ => ?_⟩
    · have := hm i; have := hb i; have := hl i; unfold quadFlow; positivity
    · rw [quad_scaled (hl i)]
      have : 0 < ν * (l i)⁻¹ := mul_pos hν (inv_pos.2 (hl i))
      exact div_lt_div_of_pos_left (hm i) (hb i) (by linarith)
  · rintro ⟨h0, h1⟩
    let f : ℝ → ℝ := fun t => ∑ i, m i / (b i + ν * t)
    have hf : ContinuousOn f (Set.Ici 0) := by
      unfold f
      refine continuousOn_finset_sum _ fun i _ => ContinuousOn.div (by fun_prop) (by fun_prop)
        fun t ht => ?_
      have := mul_nonneg hν.le (Set.mem_Ici.1 ht); have := hb i; positivity
    have f0 : f 0 = ∑ i, m i / b i := by simp [f]
    -- a scaling at which the flow is below `y`
    set S := ∑ i, m i
    have hS : 0 < S := sum_pos (fun i _ => hm i) univ_nonempty
    set T := S / (ν * y)
    have hT : 0 < T := by positivity
    have fT : f T ≤ y := by
      calc f T ≤ ∑ i, m i / (ν * T) := by
            refine sum_le_sum fun i _ => ?_
            exact div_le_div_of_nonneg_left (hm i).le (by positivity) (by linarith [hb i])
        _ = S / (ν * T) := (sum_div _ _ _).symm
        _ = y := by simp only [T]; field_simp
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc' hT.le (hf.mono Set.Icc_subset_Ici_self)
      (show y ∈ Set.Icc (f T) (f 0) by rw [f0]; exact ⟨fT, h1.le⟩)
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
      rw [← h, f0] at hty; exact h1.ne hty.symm
    refine ⟨fun _ => t⁻¹, fun _ => inv_pos.2 ht0, ?_⟩
    rw [← hty]; unfold Q f
    exact sum_congr rfl fun i _ => by rw [quad_scaled (inv_pos.2 ht0), inv_inv]

/-! ## Part (ii) -/

/-- `Σ_{i : m_i = μ} 1/b_i`. -/
noncomputable def J (m b : ι → ℝ) (μ : ℝ) : ℝ := ∑ i with m i = μ, 1 / b i

/-- The second difference of the curve at `μ` is the slope jump, for all small steps. -/
lemma second_diff (m b : ι → ℝ) (μ : ℝ) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      B m b (μ - δ) - 2 * B m b μ + B m b (μ + δ) = δ * J m b μ := by
  classical
  obtain ⟨δ₀, h0, h⟩ : ∃ δ₀ > 0, ∀ i, m i ≠ μ → δ₀ ≤ |m i - μ| := by
    let S := univ.filter fun i => m i ≠ μ
    rcases S.eq_empty_or_nonempty with hS | hS
    · exact ⟨1, one_pos, fun i hi => by
        have : i ∈ S := by simp [S, hi]
        rw [hS] at this; simp at this⟩
    · obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun i => |m i - μ|) hS
      refine ⟨|m j - μ|, abs_pos.2 (sub_ne_zero.2 (mem_filter.1 hj).2), fun i hi => ?_⟩
      exact hmin i (by simp [S, hi])
  refine ⟨δ₀, h0, fun δ hδ hδ0 => ?_⟩
  unfold B J
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, sum_filter, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold rateFlow
  split_ifs with hi
  · rw [hi, max_eq_left (by linarith : 0 ≤ μ - (μ - δ)), sub_self, max_self,
      max_eq_right (by linarith : μ - (μ + δ) ≤ 0)]; ring
  · have h1 := (hδ0.trans (h i hi))
    rcases le_abs.1 h1 with h2 | h2
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- **(ii)** The curve on `θ > 0` determines `Σ_{i : m_i = μ} 1/b_i` at every `μ > 0`. -/
theorem curve_determines_jumps {m b : ι → ℝ} {m' b' : ι' → ℝ}
    (h : ∀ θ, 0 < θ → B m b θ = B m' b' θ) {μ : ℝ} (hμ : 0 < μ) : J m b μ = J m' b' μ := by
  obtain ⟨d, hd, h1⟩ := second_diff m b μ
  obtain ⟨d', hd', h2⟩ := second_diff m' b' μ
  set δ := min (min d d') (μ / 2)
  have hδ : 0 < δ := lt_min (lt_min hd hd') (by linarith)
  have hδμ : δ ≤ μ / 2 := min_le_right _ _
  have e1 := h1 δ hδ ((min_le_left _ _).trans (min_le_left _ _))
  have e2 := h2 δ hδ ((min_le_left _ _).trans (min_le_right _ _))
  rw [h _ (by linarith), h _ hμ, h _ (by linarith), e2] at e1
  exact (mul_left_cancel₀ hδ.ne' e1).symm

lemma J_pos_iff {m b : ι → ℝ} (hb : ∀ i, 0 < b i) (μ : ℝ) : 0 < J m b μ ↔ ∃ i, m i = μ := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    unfold J at h
    rw [filter_false_of_mem fun i _ => hne i, sum_empty] at h
    exact lt_irrefl _ h
  · rintro ⟨i, hi⟩
    exact sum_pos (fun j _ => one_div_pos.2 (hb j)) ⟨i, by simp [hi]⟩

/-- **(ii)** The curve on `θ > 0` determines the set of distinct values among the `m_i`. -/
theorem curve_determines_values {m b : ι → ℝ} {m' b' : ι' → ℝ} (hm : ∀ i, 0 < m i)
    (hb : ∀ i, 0 < b i) (hm' : ∀ i, 0 < m' i) (hb' : ∀ i, 0 < b' i)
    (h : ∀ θ, 0 < θ → B m b θ = B m' b' θ) : Set.range m = Set.range m' := by
  ext μ
  constructor
  · rintro ⟨i, rfl⟩
    exact (J_pos_iff hb' _).1 (curve_determines_jumps h (hm i) ▸ (J_pos_iff hb _).2 ⟨i, rfl⟩)
  · rintro ⟨i, rfl⟩
    exact (J_pos_iff hb _).1 (curve_determines_jumps h (hm' i) ▸ (J_pos_iff hb' _).2 ⟨i, rfl⟩)

lemma J_inj {m b : ι → ℝ} (hinj : Function.Injective m) (i : ι) : J m b (m i) = 1 / b i := by
  classical
  unfold J
  rw [show (univ.filter fun j => m j = m i) = {i} by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => hinj h, fun h => by rw [h]⟩, sum_singleton]

/-- **(ii)** If the `m_i` are known to be distinct, the curve determines every pair `(m_i,b_i)`,
up to the names of the units. -/
theorem curve_determines_distinct {m b : ι → ℝ} {m' b' : ι' → ℝ} (hm : ∀ i, 0 < m i)
    (hb : ∀ i, 0 < b i) (hm' : ∀ i, 0 < m' i) (hb' : ∀ i, 0 < b' i)
    (hinj : Function.Injective m) (hinj' : Function.Injective m')
    (h : ∀ θ, 0 < θ → B m b θ = B m' b' θ) :
    ∃ e : ι ≃ ι', ∀ i, m' (e i) = m i ∧ b' (e i) = b i := by
  have hr := curve_determines_values hm hb hm' hb' h
  let e : ι ≃ ι' := (Equiv.ofInjective m hinj).trans
    ((Equiv.subtypeEquivRight fun x => by rw [hr]).trans (Equiv.ofInjective m' hinj').symm)
  have he : ∀ i, m' (e i) = m i := fun i => by
    have := Equiv.apply_ofInjective_symm hinj' ((Equiv.subtypeEquivRight fun x => by rw [hr]) (Equiv.ofInjective m hinj i))
    simpa [e] using this
  refine ⟨e, fun i => ⟨he i, ?_⟩⟩
  have h1 := curve_determines_jumps h (hm i)
  rw [J_inj hinj, ← he i, J_inj hinj'] at h1
  have := hb i; have := hb' (e i)
  field_simp at h1; exact h1

/-- **(ii)** Hence it determines the flow `Σ m_i/(b_i+ν)` under a quadratic charge never levied. -/
theorem quad_determined {m b : ι → ℝ} {m' b' : ι' → ℝ} (hm : ∀ i, 0 < m i)
    (hb : ∀ i, 0 < b i) (hm' : ∀ i, 0 < m' i) (hb' : ∀ i, 0 < b' i)
    (hinj : Function.Injective m) (hinj' : Function.Injective m')
    (h : ∀ θ, 0 < θ → B m b θ = B m' b' θ) (ν : ℝ) : Q m b ν = Q m' b' ν := by
  obtain ⟨e, he⟩ := curve_determines_distinct hm hb hm' hb' hinj hinj' h
  unfold Q
  rw [← Equiv.sum_comp e]
  exact sum_congr rfl fun i _ => by rw [(he i).1, (he i).2]

/-- **(ii)** With or without ties the sweep over `θ > 0` gives the flow at every rate `θ ≥ 0`. -/
theorem curve_at_every_rate {m b : ι → ℝ} {m' b' : ι' → ℝ}
    (h : ∀ θ, 0 < θ → B m b θ = B m' b' θ) (θ : ℝ) (hθ : 0 ≤ θ) : B m b θ = B m' b' θ := by
  rcases hθ.eq_or_lt with rfl | hθ
  · have hc : ∀ {κ : Type _} [Fintype κ] (u v : κ → ℝ), Continuous (B u v) := fun u v => by
      unfold B rateFlow; fun_prop
    have hc' : Continuous (B m' b') := by unfold B rateFlow; fun_prop
    have : Set.EqOn (B m b) (B m' b') (closure (Set.Ioi 0)) :=
      Set.EqOn.closure (fun θ hθ => h θ hθ) (hc m b) hc'
    rw [closure_Ioi] at this; exact this (Set.mem_Ici.2 le_rfl)
  · exact h θ hθ

/-- Strict concavity of `y ↦ y/(1+νy)`, as used for two tied units. -/
lemma concave_pair {ν m y z : ℝ} (hν : 0 < ν) (hm : 0 < m) (hy : 0 < y) (hz : 0 < z)
    (hyz : y ≠ z) :
    m / (y⁻¹ + ν) + m / (z⁻¹ + ν) <
      m / (((y + z) / 2)⁻¹ + ν) + m / (((y + z) / 2)⁻¹ + ν) := by
  have e : ∀ x, 0 < x → m / (x⁻¹ + ν) = m / ν * (1 - 1 / (1 + ν * x)) := fun x hx => by
    have : 0 < 1 + ν * x := by positivity
    field_simp; ring
  rw [e y hy, e z hz, e _ (by positivity)]
  have hsq : 0 < (y - z) ^ 2 := by have := sub_ne_zero.2 hyz; positivity
  have key : 1 / (1 + ν * ((y + z) / 2)) + 1 / (1 + ν * ((y + z) / 2)) <
      1 / (1 + ν * y) + 1 / (1 + ν * z) := by
    have h1 : 0 < 1 + ν * y := by positivity
    have h2 : 0 < 1 + ν * z := by positivity
    have h3 : 0 < 1 + ν * ((y + z) / 2) := by positivity
    rw [← two_mul, mul_one_div, div_add_div _ _ h1.ne' h2.ne', div_lt_div_iff₀ h3 (by positivity)]
    nlinarith [mul_pos (mul_pos hν hν) hsq]
  have : 0 < m / ν := by positivity
  nlinarith

/-- **(ii), ties.** Every population with two units of equal `m` has a partner with the same `m`'s,
positive frictions, the same curve at every rate, and a different total flow under every quadratic
charge `ν > 0`. -/
theorem tied_not_quad [DecidableEq ι] {m b : ι → ℝ} (hm : ∀ i, 0 < m i) (hb : ∀ i, 0 < b i)
    {i j : ι} (hij : i ≠ j) (htie : m i = m j) :
    ∃ b' : ι → ℝ, (∀ k, 0 < b' k) ∧ (∀ θ, B m b θ = B m b' θ) ∧
      ∀ ν, 0 < ν → Q m b ν ≠ Q m b' ν := by
  -- replace `1/b_i, 1/b_j` by `y, z` with the same sum
  have gen : ∀ y z : ℝ, 0 < y → 0 < z → y + z = (b i)⁻¹ + (b j)⁻¹ →
      ∃ b' : ι → ℝ, (∀ k, 0 < b' k) ∧ (∀ θ, B m b θ = B m b' θ) ∧
        ∀ ν, Q m b' ν - Q m b ν = (m i / (y⁻¹ + ν) + m i / (z⁻¹ + ν)) -
          (m i / (b i + ν) + m i / (b j + ν)) := by
    intro y z hy hz hs
    refine ⟨Function.update (Function.update b i y⁻¹) j z⁻¹, fun k => ?_, fun θ => ?_, fun ν => ?_⟩
    · rcases eq_or_ne k j with rfl | hk
      · simpa using hz
      · rw [Function.update_of_ne hk]
        rcases eq_or_ne k i with rfl | hk'
        · simpa using hy
        · rw [Function.update_of_ne hk']; exact hb k
    all_goals
      have hji := hij.symm
      have split : ∀ f : ι → ℝ, ∑ k, f k = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := by
        intro f
        rw [← add_sum_erase univ f (mem_univ i),
          ← add_sum_erase (univ.erase i) f (mem_erase.2 ⟨hji, mem_univ j⟩)]; ring
      have rest : ∀ g : ℝ → ℝ → ℝ, ∑ k ∈ (univ.erase i).erase j,
          g (m k) (Function.update (Function.update b i y⁻¹) j z⁻¹ k) =
            ∑ k ∈ (univ.erase i).erase j, g (m k) (b k) := fun g => sum_congr rfl fun k hk => by
        rw [mem_erase, mem_erase] at hk
        rw [Function.update_of_ne hk.1, Function.update_of_ne hk.2.1]
    · unfold B
      rw [split, split (fun k => rateFlow (m k) _ θ), rest (fun u v => rateFlow u v θ),
        Function.update_self, Function.update_of_ne hij, Function.update_self]
      unfold rateFlow
      rw [← htie, div_inv_eq_mul, div_inv_eq_mul, div_eq_mul_inv, div_eq_mul_inv, ← mul_add,
        ← mul_add, hs]
    · unfold Q
      rw [split, split (fun k => quadFlow (m k) (b k) ν), rest (fun u v => quadFlow u v ν),
        Function.update_self, Function.update_of_ne hij, Function.update_self]
      unfold quadFlow
      rw [← htie]; ring
  set p := (b i)⁻¹
  set q := (b j)⁻¹
  have hp : 0 < p := inv_pos.2 (hb i)
  have hq : 0 < q := inv_pos.2 (hb j)
  have ep : b i = p⁻¹ := (inv_inv _).symm
  have eq' : b j = q⁻¹ := (inv_inv _).symm
  by_cases hpq : p = q
  · obtain ⟨b', h1, h2, h3⟩ := gen (p / 2) (3 * p / 2) (by positivity) (by positivity)
      (by rw [← hpq]; ring)
    refine ⟨b', h1, h2, fun ν hν h => ?_⟩
    have := concave_pair hν (hm i) (y := p / 2) (z := 3 * p / 2) (by positivity) (by positivity)
      (by intro h; linarith)
    have e := h3 ν
    rw [ep, eq', ← hpq, ← h, sub_self] at e
    rw [show (p / 2 + 3 * p / 2) / 2 = p by ring] at this
    linarith
  · obtain ⟨b', h1, h2, h3⟩ := gen ((p + q) / 2) ((p + q) / 2) (by positivity) (by positivity)
      (by ring)
    refine ⟨b', h1, h2, fun ν hν h => ?_⟩
    have := concave_pair hν (hm i) hp hq hpq
    have e := h3 ν
    rw [ep, eq', ← h, sub_self] at e
    linarith

/-- **prop:sweep_extrapolate**, the whole statement.  `P = (n, m, b)` is the population. -/
theorem sweep_extrapolate {n : ℕ} (hn : 0 < n) {m b : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (hb : ∀ i, 0 < b i) :
    -- (i) the no-fee record of every unit is unchanged by the scalings
    (∀ l : Fin n → ℝ, (∀ i, 0 < l i) → ∀ i,
      rateFlow (l i * m i) (l i * b i) 0 = rateFlow (m i) (b i) 0) ∧
    B m b 0 = ∑ i, m i / b i ∧
    -- (i) yet the flow under a rate, or a quadratic charge, takes every value
    (∀ θ, 0 < θ → {y | ∃ l : Fin n → ℝ, (∀ i, 0 < l i) ∧
      y = B (fun i => l i * m i) (fun i => l i * b i) θ} = Set.Ico 0 (∑ i, m i / b i)) ∧
    (∀ ν, 0 < ν → {y | ∃ l : Fin n → ℝ, (∀ i, 0 < l i) ∧
      y = Q (fun i => l i * m i) (fun i => l i * b i) ν} = Set.Ioo 0 (∑ i, m i / b i)) ∧
    -- (ii) any population with the same curve on `θ > 0`
    (∀ (n' : ℕ) (m' b' : Fin n' → ℝ), (∀ i, 0 < m' i) → (∀ i, 0 < b' i) →
      (∀ θ, 0 < θ → B m b θ = B m' b' θ) →
        Set.range m = Set.range m' ∧
        (∀ μ, 0 < μ → ∑ i with m i = μ, 1 / b i = ∑ i with m' i = μ, 1 / b' i) ∧
        (∀ θ, 0 ≤ θ → B m b θ = B m' b' θ) ∧
        (Function.Injective m → Function.Injective m' →
          (∃ e : Fin n ≃ Fin n', ∀ i, m' (e i) = m i ∧ b' (e i) = b i) ∧
          ∀ ν, 0 < ν → ∑ i, m i / (b i + ν) = ∑ i, m' i / (b' i + ν))) ∧
    -- (ii) with a tie the quadratic response is never determined
    (¬ Function.Injective m → ∃ b' : Fin n → ℝ, (∀ i, 0 < b' i) ∧
      (∀ θ, B m b θ = B m b' θ) ∧
      ∀ ν, 0 < ν → ∑ i, m i / (b i + ν) ≠ ∑ i, m i / (b' i + ν)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun l hl i => (no_fee_invariant (hm i) (hb i) (hl i)).1,
    sum_congr rfl fun i _ => (no_fee_invariant (hm i) (hb i) one_pos).2,
    fun θ hθ => rate_range hm hb hθ, fun ν hν => quad_range hm hb hν,
    fun n' m' b' hm' hb' h => ⟨curve_determines_values hm hb hm' hb' h,
      fun μ hμ => curve_determines_jumps h hμ, curve_at_every_rate h, fun hi hi' =>
        ⟨curve_determines_distinct hm hb hm' hb' hi hi' h,
          fun ν _ => quad_determined hm hb hm' hb' hi hi' h ν⟩⟩, fun hni => ?_⟩
  obtain ⟨i, j, htie, hij⟩ : ∃ i j, m i = m j ∧ i ≠ j := by
    unfold Function.Injective at hni; push Not at hni; exact hni
  exact tied_not_quad hm hb hij htie

end V77Sweep

