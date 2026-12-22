import Mathlib

/-!
# `thm:kink_reveals`: a gross (per-group) kink reveals the weights that pooled prices hide

`G θ s A = Σ_{w ∈ s} max(w A - θ, 0)` is the aggregate flow of a finite population with multiset of
weights `s` after a pulse of size `A > 0`, when each group pays its own proportional fee and hence
soft-thresholds its own flow. Weights are positive; repeated weights are allowed, so the population
is a `Multiset ℝ`.
-/

open Filter Topology Set

namespace V77KinkReveals

/-- The soft-threshold (deadband) map `sgn(z) (|z| - θ)_+` of the paper. -/
noncomputable def softThr (θ z : ℝ) : ℝ := Real.sign z * max (|z| - θ) 0

/-- Per-group (gross) kinked response. -/
noncomputable def G (θ : ℝ) (s : Multiset ℝ) (A : ℝ) : ℝ := (s.map fun w => max (w * A - θ) 0).sum

/-- Pooled kinked response, `max(W A - θ, 0)` with `W = Σ w`. -/
noncomputable def Gpool (θ : ℝ) (s : Multiset ℝ) (A : ℝ) : ℝ := max (s.sum * A - θ) 0

/-- Response without a kink, `Σ w A`. -/
noncomputable def Glin (s : Multiset ℝ) (A : ℝ) : ℝ := (s.map fun w => w * A).sum

lemma softThr_of_pos {θ z : ℝ} (hz : 0 < z) : softThr θ z = max (z - θ) 0 := by
  simp [softThr, Real.sign_of_pos hz, abs_of_pos hz]

/-- For positive weights and a positive pulse, `G` is the sum of the paper's soft-thresholded flows. -/
theorem G_eq_sum_softThr {θ A : ℝ} {s : Multiset ℝ} (hs : ∀ w ∈ s, 0 < w) (hA : 0 < A) :
    G θ s A = (s.map fun w => softThr θ (w * A)).sum := by
  unfold G
  congr 1
  exact Multiset.map_congr rfl fun w hw => (softThr_of_pos (mul_pos (hs w hw) hA)).symm

lemma G_nonneg (θ : ℝ) (s : Multiset ℝ) (A : ℝ) : 0 ≤ G θ s A := by
  refine Multiset.sum_nonneg fun x hx => ?_
  obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hx
  exact le_max_right _ _

lemma G_cons (θ a : ℝ) (s : Multiset ℝ) (A : ℝ) : G θ (a ::ₘ s) A = max (a * A - θ) 0 + G θ s A := by
  simp [G]

/-- If the largest weight `a` satisfies `a A ≤ θ`, every group is inside its deadband. -/
lemma G_eq_zero {θ a A : ℝ} {s : Multiset ℝ} (hA : 0 < A) (ha : ∀ w ∈ s, w ≤ a) (h : a * A ≤ θ) :
    G θ s A = 0 := by
  unfold G
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
  exact max_eq_right (by nlinarith [ha w hw])

lemma G_pos {θ b A : ℝ} {s : Multiset ℝ} (hb : b ∈ s) (h : θ < b * A) : 0 < G θ s A := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hb
  rw [G_cons]
  have h1 : 0 < max (b * A - θ) 0 := lt_max_of_lt_left (by linarith)
  linarith [G_nonneg θ t A]

lemma exists_max {s : Multiset ℝ} (hs : s ≠ 0) : ∃ a ∈ s, ∀ w ∈ s, w ≤ a := by
  have hne : s.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hs
    exact ⟨x, by simpa using hx⟩
  exact ⟨s.toFinset.max' hne, by simpa using s.toFinset.max'_mem hne,
    fun w hw => s.toFinset.le_max' w (by simpa using hw)⟩

/-- Comparison of largest weights: if `G_s = G_t` on `(0,∞)` then `max t ≤ max s`. -/
lemma max_le_of_G_eq {θ a b : ℝ} {s t : Multiset ℝ} (hθ : 0 < θ) (ha0 : 0 < a)
    (ha : ∀ w ∈ s, w ≤ a) (hb : b ∈ t) (h : ∀ A, 0 < A → G θ s A = G θ t A) : b ≤ a := by
  by_contra hlt
  push Not at hlt
  have hA : 0 < θ / a := by positivity
  have h1 : G θ s (θ / a) = 0 := G_eq_zero hA ha (by rw [mul_div_cancel₀ _ ha0.ne'])
  have h2 : 0 < G θ t (θ / a) := G_pos hb (by
    rw [mul_div_assoc', lt_div_iff₀ ha0]; nlinarith)
  rw [← h _ hA, h1] at h2
  exact lt_irrefl _ h2

lemma eq_zero_of_G_eq {θ : ℝ} {t : Multiset ℝ} (hθ : 0 < θ) (ht : ∀ w ∈ t, 0 < w)
    (h : ∀ A, 0 < A → 0 = G θ t A) : t = 0 := by
  by_contra hne
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hne
  have hb0 := ht b hb
  have := G_pos (θ := θ) (A := 2 * θ / b) hb (by rw [mul_div_cancel₀ _ hb0.ne']; linarith)
  rw [← h _ (by positivity)] at this
  exact lt_irrefl _ this

/-- **`thm:kink_reveals`, identification.** For `θ > 0`, the per-group kinked response on `(0, ∞)`
determines the multiset of positive weights: number of groups, every weight, every multiplicity. -/
theorem kink_identifies {θ : ℝ} (hθ : 0 < θ) :
    ∀ {s t : Multiset ℝ}, (∀ w ∈ s, 0 < w) → (∀ w ∈ t, 0 < w) →
      (∀ A, 0 < A → G θ s A = G θ t A) → s = t := by
  intro s
  induction hn : Multiset.card s generalizing s with
  | zero =>
    intro t _ ht h
    rw [Multiset.card_eq_zero] at hn
    subst hn
    exact (eq_zero_of_G_eq hθ ht fun A hA => by rw [← h A hA]; simp [G]).symm
  | succ n ih =>
    intro t hs ht h
    have hs0 : s ≠ 0 := by rintro rfl; simp at hn
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hs0 (eq_zero_of_G_eq hθ hs fun A hA => by rw [h A hA]; simp [G])
    obtain ⟨a, has, ha⟩ := exists_max hs0
    obtain ⟨b, hbt, hb⟩ := exists_max ht0
    have hab : a = b := le_antisymm
      (max_le_of_G_eq hθ (ht b hbt) hb has fun A hA => (h A hA).symm)
      (max_le_of_G_eq hθ (hs a has) ha hbt h)
    subst hab
    obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem has
    obtain ⟨t', rfl⟩ := Multiset.exists_cons_of_mem hbt
    rw [ih (s := s') (t := t') (by simpa using hn)
      (fun w hw => hs w (Multiset.mem_cons_of_mem hw))
      (fun w hw => ht w (Multiset.mem_cons_of_mem hw)) fun A hA => ?_]
    have := h A hA
    rw [G_cons, G_cons] at this
    linarith

/-- Iff form: equal kinked responses on `(0,∞)` exactly when the weight multisets are equal. -/
theorem kink_identifies_iff {θ : ℝ} (hθ : 0 < θ) {s t : Multiset ℝ} (hs : ∀ w ∈ s, 0 < w)
    (ht : ∀ w ∈ t, 0 < w) : (∀ A, 0 < A → G θ s A = G θ t A) ↔ s = t :=
  ⟨kink_identifies hθ hs ht, fun h _ _ => by rw [h]⟩

/-- Without a kink the response is `W A`: it depends only on the total weight. -/
theorem Glin_eq (s : Multiset ℝ) (A : ℝ) : Glin s A = s.sum * A := by
  simp [Glin, Multiset.sum_map_mul_right]

/-- **Pooled and no-kink responses depend only on `W`.** -/
theorem pooled_blind (θ : ℝ) {s t : Multiset ℝ} (hW : s.sum = t.sum) (A : ℝ) :
    Gpool θ s A = Gpool θ t A ∧ Glin s A = Glin t A := by
  simp [Gpool, Glin_eq, hW]

/-- Conversely each of the two determines `W` (positive weights, `θ ≥ 0`), so they reveal exactly `W`. -/
theorem pooled_reveals_exactly_total {θ : ℝ} (hθ : 0 ≤ θ) {s t : Multiset ℝ} (hs : 0 < s.sum)
    (ht : 0 < t.sum) :
    ((∀ A, 0 < A → Gpool θ s A = Gpool θ t A) ↔ s.sum = t.sum) ∧
    ((∀ A, 0 < A → Glin s A = Glin t A) ↔ s.sum = t.sum) := by
  refine ⟨⟨fun h => ?_, fun h A _ => (pooled_blind θ h A).1⟩,
    ⟨fun h => by simpa [Glin_eq] using h 1 one_pos, fun h A _ => (pooled_blind θ h A).2⟩⟩
  set A := θ / s.sum + θ / t.sum + 1 with hAdef
  have hA : 0 < A := by positivity
  have h1 : θ ≤ s.sum * A := by
    have : s.sum * (θ / s.sum) = θ := mul_div_cancel₀ _ hs.ne'
    have h2 : 0 ≤ s.sum * (θ / t.sum) := by positivity
    rw [hAdef, mul_add, mul_add, this]; linarith
  have h3 : θ ≤ t.sum * A := by
    have : t.sum * (θ / t.sum) = θ := mul_div_cancel₀ _ ht.ne'
    have h2 : 0 ≤ t.sum * (θ / s.sum) := by positivity
    rw [hAdef, mul_add, mul_add, this]; linarith
  have := h A hA
  unfold Gpool at this
  rw [max_eq_left (by linarith), max_eq_left (by linarith)] at this
  exact mul_right_cancel₀ hA.ne' (by linarith)

/-- **`thm:kink_reveals`, separation.** Two populations with the same total weight but different weight
multisets are separated by some pulse under the gross per-group kink, and by no pulse under a pooled
kink or without a kink. -/
theorem kink_reveals {θ : ℝ} (hθ : 0 < θ) {s t : Multiset ℝ} (hs : ∀ w ∈ s, 0 < w)
    (ht : ∀ w ∈ t, 0 < w) (hW : s.sum = t.sum) (hne : s ≠ t) :
    (∃ A, 0 < A ∧ G θ s A ≠ G θ t A) ∧
    (∀ A, Gpool θ s A = Gpool θ t A) ∧ (∀ A, Glin s A = Glin t A) := by
  refine ⟨?_, fun A => (pooled_blind θ hW A).1, fun A => (pooled_blind θ hW A).2⟩
  by_contra hcon
  push Not at hcon
  exact hne (kink_identifies hθ hs ht hcon)

/-- The largest weight is read off the activation threshold: `G(A) > 0 ↔ A > θ / w_max`. -/
theorem activation_threshold {θ a A : ℝ} {s : Multiset ℝ} (ha0 : 0 < a) (has : a ∈ s)
    (ha : ∀ w ∈ s, w ≤ a) (hA : 0 < A) : 0 < G θ s A ↔ θ / a < A := by
  rw [div_lt_iff₀ ha0]
  constructor
  · intro h
    by_contra hle
    push Not at hle
    rw [G_eq_zero hA ha (by linarith)] at h
    exact lt_irrefl _ h
  · intro h; exact G_pos has (by linarith)

/-- Indexed form for `K` and `K'` groups with weights `w, w'`: equal responses iff the weights agree up to
relabelling. -/
theorem kink_identifies_fin {θ : ℝ} (hθ : 0 < θ) {K K' : ℕ} (w : Fin K → ℝ) (w' : Fin K' → ℝ)
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) :
    (∀ A, 0 < A → ∑ i, max (w i * A - θ) 0 = ∑ i, max (w' i * A - θ) 0) ↔
      ∃ e : Fin K ≃ Fin K', ∀ i, w i = w' (e i) := by
  have hG : ∀ {n : ℕ} (v : Fin n → ℝ) (A : ℝ),
      G θ (Finset.univ.val.map v) A = ∑ i, max (v i * A - θ) 0 := by
    intro n v A; unfold G; rw [Multiset.map_map]; rfl
  constructor
  · intro h
    have hm : (Finset.univ.val.map w) = (Finset.univ.val.map w') :=
      kink_identifies hθ (by simpa using hw) (by simpa using hw')
        fun A hA => by rw [hG, hG]; exact h A hA
    have hc : ∀ x : ℝ, Fintype.card {i // w i = x} = Fintype.card {i // w' i = x} := by
      intro x
      have := congrArg (Multiset.count x) hm
      rw [Multiset.count_map, Multiset.count_map] at this
      rw [Fintype.card_subtype, Fintype.card_subtype]
      simpa [Finset.card, Finset.filter, eq_comm] using this
    exact ⟨Equiv.ofFiberEquiv fun x => Fintype.equivOfCardEq (hc x),
      fun i => (Equiv.ofFiberEquiv_map _ i).symm⟩
  · rintro ⟨e, he⟩ A _
    simp_rw [he]
    exact Equiv.sum_comp e fun i => max (w' i * A - θ) 0

/-! ## General flows: the bill curve `B(θ) = Σ max(f_i - θ, 0)` -/

/-- Per-group bill/response curve of arbitrary real flows, as a function of the kink `θ`. -/
noncomputable def B (s : Multiset ℝ) (θ : ℝ) : ℝ := (s.map fun f => max (f - θ) 0).sum

lemma B_cons (a : ℝ) (s : Multiset ℝ) (θ : ℝ) : B (a ::ₘ s) θ = max (a - θ) 0 + B s θ := by
  simp [B]

/-- **(a), exact increment.** If no flow lies in `(θ₁, θ₂]`, then
`B(θ₁) - B(θ₂) = (θ₂ - θ₁) · #{i : f_i > θ₁}`. -/
theorem B_increment {θ₁ θ₂ : ℝ} (h : θ₁ < θ₂) (s : Multiset ℝ)
    (hs : ∀ f ∈ s, f ≤ θ₁ ∨ θ₂ < f) :
    B s θ₁ - B s θ₂ = (θ₂ - θ₁) * (Multiset.card (s.filter fun f => θ₁ < f) : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp [B]
  | cons a s ih =>
    have ih' := ih fun f hf => hs f (Multiset.mem_cons_of_mem hf)
    rw [B_cons, B_cons]
    rcases hs a (Multiset.mem_cons_self a s) with ha | ha
    · rw [Multiset.filter_cons_of_neg _ (not_lt.2 ha), max_eq_right (by linarith),
        max_eq_right (by linarith)]
      linarith
    · rw [Multiset.filter_cons_of_pos _ (h.trans ha), max_eq_left (by linarith),
        max_eq_left (by linarith), Multiset.card_cons]
      push_cast
      linarith

lemma eventually_gap (s : Multiset ℝ) (θ : ℝ) :
    ∀ᶠ θ' in 𝓝[>] θ, ∀ f ∈ s, f ≤ θ ∨ θ' < f := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : ∀ᶠ θ' in 𝓝[>] θ, a ≤ θ ∨ θ' < a := by
      rcases le_or_gt a θ with h | h
      · exact Eventually.of_forall fun _ => Or.inl h
      · filter_upwards [Ioo_mem_nhdsGT h] with x hx using Or.inr hx.2
    filter_upwards [ha, ih] with x h1 h2 f hf
    rcases Multiset.mem_cons.1 hf with rfl | hf
    · exact h1
    · exact h2 f hf

/-- **(a), slope.** The right derivative of `B` at `θ` is minus the number of flows above `θ`: the
bill curve reveals the whole counting function of the flows. -/
theorem B_rightDeriv (s : Multiset ℝ) (θ : ℝ) :
    HasDerivWithinAt (B s) (-(Multiset.card (s.filter fun f => θ < f) : ℝ)) (Ioi θ) θ := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gap s θ, self_mem_nhdsWithin] with x hx (hθ : θ < x)
  have h := B_increment hθ s hx
  rw [slope_def_field, eq_div_iff (by linarith)]
  linarith

/-- For `θ ≥ 0` only the positive part of the multiset matters. -/
lemma B_pos_part {θ : ℝ} (hθ : 0 ≤ θ) (s : Multiset ℝ) : B (s.filter fun f => 0 < f) θ = B s θ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rcases lt_or_ge 0 a with ha | ha
    · rw [Multiset.filter_cons_of_pos _ ha, B_cons, B_cons, ih]
    · rw [Multiset.filter_cons_of_neg _ (not_lt.2 ha), B_cons, ih, max_eq_right (by linarith),
        zero_add]

/-- Scaling: `G θ s A = A · B s (θ/A)` for `A > 0`. -/
theorem G_eq_scaled_B {θ A : ℝ} (hA : 0 < A) (s : Multiset ℝ) : G θ s A = A * B s (θ / A) := by
  unfold G B
  rw [← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun w _ => ?_
  rw [mul_max_of_nonneg _ _ hA.le, mul_zero]
  congr 1; field_simp

/-- **(b), identification.** Two finite multisets of real flows with the same curve `B` on `(0, ∞)`
(in particular on `[0, ∞)`) have equal positive parts, with multiplicity; and conversely. -/
theorem B_identifies_positive_part (s t : Multiset ℝ) :
    (∀ θ, 0 < θ → B s θ = B t θ) ↔
      (s.filter fun f => 0 < f) = (t.filter fun f => 0 < f) := by
  constructor
  · intro h
    refine kink_identifies one_pos (fun w hw => (Multiset.mem_filter.1 hw).2)
      (fun w hw => (Multiset.mem_filter.1 hw).2) fun A hA => ?_
    have hA' : (0 : ℝ) < 1 / A := by positivity
    rw [G_eq_scaled_B hA, G_eq_scaled_B hA, B_pos_part hA'.le, B_pos_part hA'.le, h _ hA']
  · intro h θ hθ
    rw [← B_pos_part hθ.le s, ← B_pos_part hθ.le t, h]

/-- (b) as requested, with the hypothesis on `[0, ∞)`. -/
theorem B_identifies_on_Ici {s t : Multiset ℝ} (h : ∀ θ, 0 ≤ θ → B s θ = B t θ) :
    (s.filter fun f => 0 < f) = (t.filter fun f => 0 < f) :=
  (B_identifies_positive_part s t).1 fun θ hθ => h θ hθ.le

/-- **(c), pooled curve.** `max(Σ f - θ, 0)` on `[0,∞)` reveals exactly `(Σ f)_+`; in particular it is the same
for any two multisets with the same sum. -/
theorem pooled_curve_iff (s t : Multiset ℝ) :
    (∀ θ, 0 ≤ θ → max (s.sum - θ) 0 = max (t.sum - θ) 0) ↔ max s.sum 0 = max t.sum 0 := by
  constructor
  · intro h; simpa using h 0 le_rfl
  · intro h θ hθ
    have e : ∀ x : ℝ, max (x - θ) 0 = max (max x 0 - θ) 0 := by
      intro x
      rcases le_total x 0 with hx | hx
      · rw [max_eq_right hx, max_eq_right (by linarith), max_eq_right (by linarith)]
      · rw [max_eq_left hx]
    rw [e, h, ← e]

theorem pooled_curve_of_sum_eq {s t : Multiset ℝ} (h : s.sum = t.sum) (θ : ℝ) :
    max (s.sum - θ) 0 = max (t.sum - θ) 0 := by rw [h]

lemma softThr_neg (θ z : ℝ) : softThr θ (-z) = -softThr θ z := by
  simp [softThr, Real.sign_neg]

/-- **(d), two-sided sums do not identify.** `{a, -a}` with `a ≠ 0` and the empty population are different
multisets with the same (zero) soft-threshold sum at every `θ`. -/
theorem two_sided_not_identified {a : ℝ} (ha : a ≠ 0) :
    ({a, -a} : Multiset ℝ) ≠ 0 ∧
    (({a, -a} : Multiset ℝ).filter fun f => 0 < f) ≠ (0 : Multiset ℝ).filter (fun f => 0 < f) ∧
    ∀ θ, (({a, -a} : Multiset ℝ).map (softThr θ)).sum = ((0 : Multiset ℝ).map (softThr θ)).sum := by
  refine ⟨by simp, fun h => ?_, fun θ => by simp [softThr_neg]⟩
  simp only [Multiset.filter_zero, Multiset.filter_eq_nil] at h
  rcases lt_or_gt_of_ne ha with h' | h'
  · exact h (-a) (by simp) (by linarith)
  · exact h a (by simp) h'

/-- Worked example: weights `{1/2,1/2}` and `{1/4,3/4}`, `θ = 5`, pulse `A = 8`: responses `0` and `1`. -/
theorem kink_example :
    G 5 {1 / 2, 1 / 2} 8 = 0 ∧ G 5 {1 / 4, 3 / 4} 8 = 1 ∧
    ∀ A, Glin {1 / 2, 1 / 2} A = Glin {1 / 4, 3 / 4} A := by
  refine ⟨?_, ?_, fun A => ?_⟩
  · simp [G]; norm_num
  · simp [G]; norm_num
  · simp [Glin]; ring

end V77KinkReveals
