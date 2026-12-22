import Proofs.Formal.V77_KinkReveals

/-!
# thm:kink_reveals, two-sided version as printed

`s : Multiset ℝ` lists the units' no-fee flows `f_i(h)` at a fixed history; the number of units is
not bounded.  `F s θ₊ θ₋ = B_h(θ₊) - B_h⁻(θ₋)`.

* `B_convex`, `B_rightDeriv` (in `V77_KinkReveals`), `buy_curve_identifies`,
  `buy_curve_identifies_truncated` — part (i);
* `unit_response`, `curve_iff`, `tape_law_eq` — the soft threshold solves the unit's problem, and
  part (ii);
* `two_sided_rightDeriv`, `two_sided_iff`, `two_sided_cancel` — part (iii);
* `slope_sandwich`, `count_estimate`, `count_exact` — part (iv), non-asymptotic;
* `zero_flow_unseen` — part (v).

Not formalized as separate sentences: "second derivative is a unit point mass" (stated here as the
jump of the right derivative, i.e. through the count `N`).
-/

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace V77KinkCurve
open V77KinkReveals

/-- `N_h(θ)`. -/
noncomputable def N (s : Multiset ℝ) (θ : ℝ) : ℕ := Multiset.card (s.filter fun f => θ < f)

/-- Flows with the sign reversed (sell side). -/
def neg (s : Multiset ℝ) : Multiset ℝ := s.map fun f => -f

/-- Total flow `F_h(θ₊,θ₋)`. -/
noncomputable def F (s : Multiset ℝ) (p m : ℝ) : ℝ := B s p - B (neg s) m

/-- The unit's response `(f-θ₊)₊ - (-f-θ₋)₊`. -/
noncomputable def resp (f p m : ℝ) : ℝ := max (f - p) 0 - max (-f - m) 0

/-- `F` is the sum of the units' responses. -/
theorem F_eq_sum (s : Multiset ℝ) (p m : ℝ) : F s p m = (s.map fun f => resp f p m).sum := by
  unfold F B neg resp
  rw [Multiset.map_map, ← Multiset.sum_map_sub]; rfl

/-- The response is the unique minimizer of `½(x-f)² + θ₊x₊ + θ₋x₋`. -/
theorem unit_response {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) (f x : ℝ) (hx : x ≠ resp f p m) :
    (resp f p m - f) ^ 2 / 2 + p * max (resp f p m) 0 + m * max (-resp f p m) 0 <
      (x - f) ^ 2 / 2 + p * max x 0 + m * max (-x) 0 := by
  have hsq : 0 < (x - resp f p m) ^ 2 := by
    have := sub_ne_zero.2 hx; positivity
  unfold resp at *
  rcases le_or_gt f p with h1 | h1
  · rcases le_or_gt (-f) m with h2 | h2
    · rw [max_eq_right (by linarith : f - p ≤ 0), max_eq_right (by linarith : -f - m ≤ 0)] at *
      simp only [sub_zero, neg_zero, max_self, mul_zero, add_zero, zero_sub, neg_sq] at *
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]
        nlinarith [mul_nonneg h (sub_nonneg.2 h1)]
      · rw [max_eq_right h, max_eq_left (by linarith)]
        nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 h2)]
    · rw [max_eq_right (by linarith : f - p ≤ 0), max_eq_left (by linarith : 0 ≤ -f - m)] at *
      rw [max_eq_right (by linarith : 0 - (-f - m) ≤ 0),
        max_eq_left (by linarith : 0 ≤ -(0 - (-f - m)))]
      rcases le_total 0 x with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]
        nlinarith [mul_nonneg h hp, mul_nonneg h hm]
      · rw [max_eq_right h, max_eq_left (by linarith)]; nlinarith
  · rw [max_eq_left (by linarith : 0 ≤ f - p), max_eq_right (by linarith : -f - m ≤ 0)] at *
    rw [sub_zero] at *
    rw [max_eq_left (by linarith : 0 ≤ f - p), max_eq_right (by linarith : -(f - p) ≤ 0)]
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_right h, max_eq_left (by linarith)]
      nlinarith [mul_nonneg (neg_nonneg.2 h) hp, mul_nonneg (neg_nonneg.2 h) hm]

lemma B_eventually_zero (s : Multiset ℝ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ θ, R ≤ θ → B s θ = 0 := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, fun θ _ => by simp [B]⟩
  | cons a s ih =>
    obtain ⟨R, hR, h⟩ := ih
    refine ⟨max R a, hR.trans (le_max_left _ _), fun θ hθ => ?_⟩
    rw [B_cons, h θ ((le_max_left _ _).trans hθ),
      max_eq_right (by linarith [(le_max_right R a).trans hθ]), add_zero]

/-- `B_h` is convex. -/
theorem B_convex (s : Multiset ℝ) : ConvexOn ℝ univ (B s) := by
  induction s using Multiset.induction_on with
  | empty => exact (convexOn_const (0 : ℝ) convex_univ).congr fun θ _ => by simp [B]
  | cons a s ih =>
    have h1 : ConvexOn ℝ univ fun θ : ℝ => max (a - θ) 0 :=
      ((convexOn_const a convex_univ).sub (concaveOn_id convex_univ)).sup
        (convexOn_const (0 : ℝ) convex_univ)
    exact (h1.add ih).congr fun θ _ => (B_cons a s θ).symm

lemma B_continuous (s : Multiset ℝ) : Continuous (B s) :=
  continuousOn_univ.1 ((B_convex s).continuousOn isOpen_univ)

/-- **(i), whole curve.**  For any fixed sell rates (they may even differ between the two
populations), equality of the buy curves on `[0,∞)` forces the same positive flows with the same
multiplicities. -/
theorem buy_curve_identifies {s t : Multiset ℝ} (m m' : ℝ)
    (h : ∀ θ, 0 ≤ θ → F s θ m = F t θ m') :
    (s.filter fun f => 0 < f) = (t.filter fun f => 0 < f) := by
  obtain ⟨R, hR, hs⟩ := B_eventually_zero s
  obtain ⟨R', _, ht⟩ := B_eventually_zero t
  have hc := h (max R R') (hR.trans (le_max_left _ _))
  unfold F at hc h
  rw [hs _ (le_max_left _ _), ht _ (le_max_right _ _)] at hc
  exact B_identifies_on_Ici fun θ hθ => by linarith [h θ hθ]

lemma B_trunc (s : Multiset ℝ) {θ Θ : ℝ} (h : θ ≤ Θ) :
    B (s.map fun f => min f Θ) θ = B s θ - B s Θ := by
  induction s using Multiset.induction_on with
  | empty => simp [B]
  | cons a s ih =>
    rw [Multiset.map_cons, B_cons, B_cons, B_cons, ih]
    rcases le_total a Θ with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith : a - Θ ≤ 0)]; ring
    · rw [min_eq_right h1, max_eq_left (by linarith : 0 ≤ Θ - θ),
        max_eq_left (by linarith : 0 ≤ a - θ), max_eq_left (by linarith : 0 ≤ a - Θ)]; ring

/-- **(i), bounded rates.**  The curve on `[0,Θ]` determines every size below `Θ`, with
multiplicity, and the number of units of size at least `Θ`. -/
theorem buy_curve_identifies_truncated {s t : Multiset ℝ} {Θ : ℝ} (hΘ : 0 < Θ) (m m' : ℝ)
    (h : ∀ θ, 0 ≤ θ → θ ≤ Θ → F s θ m = F t θ m') :
    (s.filter fun f => 0 < f ∧ f < Θ) = (t.filter fun f => 0 < f ∧ f < Θ) ∧
      Multiset.card (s.filter fun f => Θ ≤ f) = Multiset.card (t.filter fun f => Θ ≤ f) := by
  have key : ((s.map fun f => min f Θ).filter fun f => 0 < f) =
      ((t.map fun f => min f Θ).filter fun f => 0 < f) := by
    refine B_identifies_on_Ici fun θ hθ => ?_
    rcases le_total θ Θ with h1 | h1
    · rw [B_trunc s h1, B_trunc t h1]
      have a := h θ hθ h1
      have b := h Θ hΘ.le le_rfl
      unfold F at a b; linarith
    · have z : ∀ u : Multiset ℝ, B (u.map fun f => min f Θ) θ = 0 := by
        intro u
        induction u using Multiset.induction_on with
        | empty => simp [B]
        | cons a u ih =>
          rw [Multiset.map_cons, B_cons, ih,
            max_eq_right (by linarith [min_le_right a Θ]), add_zero]
      rw [z, z]
  have low : ∀ u : Multiset ℝ, (u.filter fun f => 0 < f ∧ f < Θ) =
      ((u.map fun f => min f Θ).filter fun f => 0 < f).filter fun f => f < Θ := by
    intro u
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a u ih =>
      rw [Multiset.map_cons, Multiset.filter_cons, ih]
      rw [Multiset.filter_cons (p := fun f => 0 < f), Multiset.filter_add]
      congr 1
      by_cases h1 : a < Θ
      · rw [min_eq_left h1.le]
        by_cases h0 : 0 < a <;> simp [h0, h1, Multiset.filter_singleton]
      · rw [min_eq_right (not_lt.1 h1)]
        simp [h1, hΘ, Multiset.filter_singleton]
  have high : ∀ u : Multiset ℝ, Multiset.card (u.filter fun f => Θ ≤ f) =
      Multiset.card (((u.map fun f => min f Θ).filter fun f => 0 < f).filter fun f => Θ ≤ f) := by
    intro u
    induction u using Multiset.induction_on with
    | empty => simp
    | cons a u ih =>
      rw [Multiset.map_cons, Multiset.filter_cons, Multiset.card_add, ih]
      rw [Multiset.filter_cons (p := fun f => 0 < f), Multiset.filter_add, Multiset.card_add]
      congr 1
      by_cases h1 : a < Θ
      · rw [min_eq_left h1.le]
        by_cases h0 : 0 < a <;> simp [h0, not_le.2 h1, Multiset.filter_singleton]
      · rw [min_eq_right (not_lt.1 h1)]
        simp [not_lt.1 h1, hΘ, Multiset.filter_singleton]
  exact ⟨by rw [low s, low t, key], by rw [high s, high t, key]⟩

lemma count_neg (s : Multiset ℝ) (x : ℝ) : (neg s).count (-x) = s.count x :=
  Multiset.count_map_eq_count' _ _ neg_injective x

lemma B_drop_zero {θ : ℝ} (hθ : 0 ≤ θ) (s : Multiset ℝ) :
    B (s.filter fun f => f ≠ 0) θ = B s θ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : a = 0
    · subst h; rw [Multiset.filter_cons_of_neg _ (by simp), ih, B_cons,
        max_eq_right (by linarith), zero_add]
    · rw [Multiset.filter_cons_of_pos (p := fun f : ℝ => f ≠ 0) _ h, B_cons, B_cons, ih]

lemma neg_filter (s : Multiset ℝ) :
    neg (s.filter fun f => f ≠ 0) = (neg s).filter fun f => f ≠ 0 := by
  unfold neg
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases h : a = 0 <;> simp [h, ih]

/-- **(ii) Exactly the nonzero unit flows.**  Two populations have the same total flow at every
pair of nonnegative rates iff their nonzero unit flows form the same multiset. -/
theorem curve_iff (s t : Multiset ℝ) :
    (∀ p m, 0 ≤ p → 0 ≤ m → F s p m = F t p m) ↔
      (s.filter fun f => f ≠ 0) = (t.filter fun f => f ≠ 0) := by
  constructor
  · intro h
    have hp := buy_curve_identifies (s := s) (t := t) 0 0 fun θ hθ => h θ 0 hθ le_rfl
    have hn := buy_curve_identifies (s := neg s) (t := neg t) 0 0 fun θ hθ => by
      have := h 0 θ le_rfl hθ
      have h2 : ∀ u : Multiset ℝ, neg (neg u) = u := fun u => by
        unfold neg; rw [Multiset.map_map]; simp
      unfold F at this ⊢; rw [h2, h2]; linarith
    ext x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have := congrArg (Multiset.count (-x)) hn
      rw [Multiset.count_filter_of_pos (by linarith), Multiset.count_filter_of_pos (by linarith),
        count_neg, count_neg] at this
      rwa [Multiset.count_filter_of_pos (p := fun f : ℝ => f ≠ 0) hx.ne,
        Multiset.count_filter_of_pos (p := fun f : ℝ => f ≠ 0) hx.ne]
    · simp
    · have := congrArg (Multiset.count x) hp
      rw [Multiset.count_filter_of_pos hx, Multiset.count_filter_of_pos hx] at this
      rwa [Multiset.count_filter_of_pos (p := fun f : ℝ => f ≠ 0) hx.ne',
        Multiset.count_filter_of_pos (p := fun f : ℝ => f ≠ 0) hx.ne']
  · intro h p m hp hm
    unfold F
    rw [← B_drop_zero hp s, ← B_drop_zero hp t, ← B_drop_zero hm (neg s), ← B_drop_zero hm (neg t),
      ← neg_filter, ← neg_filter, h]

/-- The public tape when unit flows `f` are functions of the public history, rates are set by a
policy `(p, m)` from the public history, and `Φ` is the price map (which may use the shocks `ω`). -/
noncomputable def tape {Ω Y : Type*} (Φ : ℕ → Ω → (ℕ → Y) → ℝ → Y) (y0 : ℕ → Y)
    (p m : ℕ → (ℕ → Y) → ℝ) (f : ℕ → (ℕ → Y) → Multiset ℝ) : ℕ → Ω → ℕ → Y
  | 0, _ => y0
  | t + 1, ω => Function.update (tape Φ y0 p m f t ω) (t + 1)
      (Φ t ω (tape Φ y0 p m f t ω)
        (F (f t (tape Φ y0 p m f t ω)) (p t (tape Φ y0 p m f t ω)) (m t (tape Φ y0 p m f t ω))))

/-- **(ii) The tape.**  If the nonzero unit flows agree at every history, the two populations
generate the same public tape in law (indeed path by path in the shocks) under every policy that
sets nonnegative rates from the public history. -/
theorem tape_law_eq {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] (P : Measure Ω)
    (Φ : ℕ → Ω → (ℕ → Y) → ℝ → Y) (y0 : ℕ → Y) (p m : ℕ → (ℕ → Y) → ℝ)
    (hp : ∀ t h, 0 ≤ p t h) (hm : ∀ t h, 0 ≤ m t h) (f f' : ℕ → (ℕ → Y) → Multiset ℝ)
    (h : ∀ t h, ((f t h).filter fun x => x ≠ 0) = (f' t h).filter fun x => x ≠ 0) (T : ℕ) :
    P.map (tape Φ y0 p m f T) = P.map (tape Φ y0 p m f' T) := by
  congr 1; funext ω
  induction T with
  | zero => rfl
  | succ t ih =>
    simp only [tape]
    rw [ih, (curve_iff _ _).2 (h t _) _ _ (hp _ _) (hm _ _)]

/-- **(iii)** Right derivative of the two-sided curve. -/
theorem two_sided_rightDeriv (s : Multiset ℝ) (θ : ℝ) :
    HasDerivWithinAt (fun θ => F s θ θ) (-((N s θ : ℝ) - N (neg s) θ)) (Ioi θ) θ := by
  have := (B_rightDeriv s θ).sub (B_rightDeriv (neg s) θ)
  have e : -((N s θ : ℝ) - N (neg s) θ) = -(Multiset.card (s.filter fun f => θ < f) : ℝ) -
      -(Multiset.card ((neg s).filter fun f => θ < f) : ℝ) := by unfold N; ring
  rw [e]; exact this

/-- **(iii)** The two-sided curve determines exactly the difference `N_h - N_h⁻`. -/
theorem two_sided_iff (s t : Multiset ℝ) :
    (∀ θ, 0 ≤ θ → F s θ θ = F t θ θ) ↔
      ∀ θ, 0 ≤ θ → (N s θ : ℝ) - N (neg s) θ = N t θ - N (neg t) θ := by
  constructor
  · intro h θ hθ
    have h1 := two_sided_rightDeriv s θ
    have h2 := (two_sided_rightDeriv t θ).congr (f₁ := fun θ => F s θ θ)
      (fun x hx => h x (hθ.trans (le_of_lt hx))) (h θ hθ)
    have := (uniqueDiffWithinAt_Ioi θ).eq_deriv _ h1 h2
    linarith
  · intro h θ hθ
    obtain ⟨R, h1⟩ : ∃ R, θ ≤ R ∧ F s R R = 0 ∧ F t R R = 0 := by
      obtain ⟨R1, _, a1⟩ := B_eventually_zero s
      obtain ⟨R2, _, a2⟩ := B_eventually_zero t
      obtain ⟨R3, _, a3⟩ := B_eventually_zero (neg s)
      obtain ⟨R4, _, a4⟩ := B_eventually_zero (neg t)
      refine ⟨max θ (max (max R1 R2) (max R3 R4)), le_max_left _ _, ?_, ?_⟩ <;> unfold F
      · rw [a1 _ (by simp), a3 _ (by simp), sub_zero]
      · rw [a2 _ (by simp), a4 _ (by simp), sub_zero]
    have hc : ContinuousOn (fun θ => F s θ θ - F t θ θ) (Icc θ R) := by
      unfold F
      exact (((B_continuous s).sub (B_continuous (neg s))).sub
        ((B_continuous t).sub (B_continuous (neg t)))).continuousOn
    have := constant_of_has_deriv_right_zero hc (fun x hx => by
      have := (two_sided_rightDeriv s x).sub (two_sided_rightDeriv t x)
      rw [h x (hθ.trans hx.1), sub_self] at this
      exact hasDerivWithinAt_Ioi_iff_Ici.1 this) R ⟨h1.1, le_rfl⟩
    simp only [h1.2.1, h1.2.2, sub_self] at this
    linarith

/-- **(iii)** Units with flows `f` and `-f` cancel at every two-sided rate. -/
theorem two_sided_cancel (f θ : ℝ) : F {f, -f} θ θ = 0 := by
  rw [F_eq_sum]; simp [resp]

lemma B_diff_bounds (s : Multiset ℝ) {θ δ : ℝ} (hδ : 0 < δ) :
    N s (θ + δ) * δ ≤ B s θ - B s (θ + δ) ∧ B s θ - B s (θ + δ) ≤ N s θ * δ := by
  induction s using Multiset.induction_on with
  | empty => simp [B, N]
  | cons a s ih =>
    have hN : ∀ x, (N (a ::ₘ s) x : ℝ) = (if x < a then 1 else 0) + N s x := by
      intro x; unfold N; rw [Multiset.filter_cons]; split_ifs <;> simp [add_comm]
    rw [hN, hN, B_cons, B_cons]
    have : (if θ + δ < a then (1 : ℝ) else 0) * δ ≤ max (a - θ) 0 - max (a - (θ + δ)) 0 ∧
        max (a - θ) 0 - max (a - (θ + δ)) 0 ≤ (if θ < a then (1 : ℝ) else 0) * δ := by
      split_ifs with h1 h2 h2
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; constructor <;> linarith
      · linarith
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; constructor <;> linarith
    constructor <;> nlinarith [ih.1, ih.2, this.1, this.2]

/-- **(iv)** The secant slope of the buy curve lies between the two counts. -/
theorem slope_sandwich (s : Multiset ℝ) (m : ℝ) {θ δ : ℝ} (hδ : 0 < δ) :
    (N s (θ + δ) : ℝ) ≤ (F s θ m - F s (θ + δ) m) / δ ∧
      (F s θ m - F s (θ + δ) m) / δ ≤ N s θ := by
  have h := B_diff_bounds s (θ := θ) hδ
  have e : F s θ m - F s (θ + δ) m = B s θ - B s (θ + δ) := by unfold F; ring
  rw [e, le_div_iff₀ hδ, div_le_iff₀ hδ]; exact h

section noise
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Record `j` at rate `b` (`true`: buy rate `θ`; `false`: `θ+δ`). -/
noncomputable def record (c κ : ℝ) (s : Multiset ℝ) (m θ δ : ℝ) {n : ℕ} (ε : Bool × Fin n → Ω → ℝ)
    (b : Bool) (j : Fin n) (ω : Ω) : ℝ :=
  c + κ * F s (if b then θ else θ + δ) m + ε (b, j) ω

/-- `N̂ = (ȳ(θ) - ȳ(θ+δ))/(κδ)`. -/
noncomputable def Nhat (c κ : ℝ) (s : Multiset ℝ) (m θ δ : ℝ) {n : ℕ} (ε : Bool × Fin n → Ω → ℝ)
    (ω : Ω) : ℝ :=
  ((∑ j, record c κ s m θ δ ε true j ω) / n - (∑ j, record c κ s m θ δ ε false j ω) / n) / (κ * δ)

/-- `e = (2σ/(κδ)) √(log(2/β)/n₀)`. -/
noncomputable def err (σ κ δ β : ℝ) (n : ℕ) : ℝ := 2 * σ / (κ * δ) * √(Real.log (2 / β) / n)

lemma gaussian_subG {X : Ω → ℝ} {v : ℝ≥0} (hX : AEMeasurable X P) (h : P.map X = gaussianReal 0 v) :
    HasSubgaussianMGF X v P := by
  have h0 : HasSubgaussianMGF id v (gaussianReal 0 v) :=
    { integrable_exp_mul := fun t => integrable_exp_mul_gaussianReal t
      mgf_le := fun t => by rw [mgf_id_gaussianReal]; simp }
  rw [← h] at h0
  exact (HasSubgaussianMGF.id_map_iff hX).1 h0

lemma noise_bound {n : ℕ} (hn : 0 < n) {σ κ δ β : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hδ : 0 < δ)
    (hβ : 0 < β) (hβ1 : β ≤ 1) {ε : Bool × Fin n → Ω → ℝ} (hind : iIndepFun ε P)
    (hm : ∀ i, AEMeasurable (ε i) P) (hlaw : ∀ i, P.map (ε i) = gaussianReal 0 (σ ^ 2).toNNReal) :
    1 - β ≤ P.real {ω | |(∑ j, ε (true, j) ω - ∑ j, ε (false, j) ω) / n / (κ * δ)| ≤
      err σ κ δ β n} := by
  set v : ℝ≥0 := (σ ^ 2).toNNReal
  have hv : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal _ (by positivity)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set l := Real.log (2 / β)
  have hl : 0 ≤ l := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  set X : Bool × Fin n → Ω → ℝ := fun i ω => (if i.1 then 1 else -1) * ε i ω
  have hsum : ∀ ω, ∑ i, X i ω = ∑ j, ε (true, j) ω - ∑ j, ε (false, j) ω := fun ω => by
    rw [Fintype.sum_prod_type]; simp [X, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hXsub : ∀ i, HasSubgaussianMGF (X i) v P := by
    intro i
    have h := gaussian_subG (hm i) (hlaw i)
    rcases i with ⟨b, j⟩
    cases b
    · have := h.neg; simpa [X, Pi.neg_def] using this
    · simpa [X] using h
  have hXind : iIndepFun X P :=
    hind.comp (fun i x => (if i.1 then 1 else -1) * x) fun i => by fun_prop
  have hXn : iIndepFun (fun i => -X i) P := hXind.comp (fun _ x => -x) fun _ => measurable_neg
  set r : ℝ := 2 * σ * √(l * n)
  have hr : 0 ≤ r := by positivity
  have hexp : Real.exp (-r ^ 2 / (2 * ∑ _i : Bool × Fin n, (v : ℝ))) = β / 2 := by
    have : -r ^ 2 / (2 * ∑ _i : Bool × Fin n, (v : ℝ)) = -l := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, hv]
      simp only [r]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      push_cast; field_simp
    rw [this, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have b1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hXind (c := fun _ => v)
    (s := Finset.univ) (fun i _ => hXsub i) hr
  have b2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hXn (c := fun _ => v)
    (s := Finset.univ) (fun i _ => (hXsub i).neg) hr
  rw [NNReal.coe_sum, hexp] at b1 b2
  set A := {ω | |(∑ j, ε (true, j) ω - ∑ j, ε (false, j) ω) / n / (κ * δ)| ≤ err σ κ δ β n}
  have herr : err σ κ δ β n = r / n / (κ * δ) := by
    unfold err; simp only [r]
    have : √(l / n) = √(l * n) / n := by
      rw [show l / n = l * n / (n : ℝ) ^ 2 by field_simp, Real.sqrt_div (by positivity),
        Real.sqrt_sq hn0.le]
    rw [this]; field_simp
  have hsub : Aᶜ ⊆ {ω | r ≤ ∑ i, X i ω} ∪ {ω | r ≤ ∑ i, (-X i) ω} := by
    intro ω hω
    have h1 : err σ κ δ β n < |(∑ j, ε (true, j) ω - ∑ j, ε (false, j) ω) / n / (κ * δ)| :=
      not_le.1 hω
    rw [herr, ← hsum, abs_div, abs_div, abs_of_pos hn0, abs_of_pos (by positivity : 0 < κ * δ),
      div_lt_div_iff_of_pos_right (by positivity), div_lt_div_iff_of_pos_right hn0] at h1
    rcases lt_abs.1 h1 with h2 | h2
    · exact Or.inl h2.le
    · refine Or.inr ?_
      show r ≤ ∑ i, (-X i) ω
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]; exact h2.le
  have hc : P.real Aᶜ ≤ β := by
    calc _ ≤ _ := measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ β / 2 + β / 2 := add_le_add b1 b2
      _ = β := by ring
  have h1 : (1 : ℝ) ≤ P.real A + P.real Aᶜ := by
    rw [← probReal_univ (μ := P), ← union_compl_self A]; exact measureReal_union_le _ _
  linarith

lemma Nhat_eq {n : ℕ} (hn : 0 < n) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (c : ℝ) (s : Multiset ℝ)
    (m θ : ℝ) (ε : Bool × Fin n → Ω → ℝ) (ω : Ω) :
    Nhat c κ s m θ δ ε ω = (F s θ m - F s (θ + δ) m) / δ +
      (∑ j, ε (true, j) ω - ∑ j, ε (false, j) ω) / n / (κ * δ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Nhat record
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, if_true, Bool.false_eq_true, if_false]
  field_simp; ring

/-- **(iv) Counting units from noisy records.**  With `n₀` independent `N(c + κF, σ²)` records at
each of the buy rates `θ` and `θ+δ`: with probability at least `1-β`,
`N(θ+δ) - e ≤ N̂ ≤ N(θ) + e`. -/
theorem count_estimate {n : ℕ} (hn : 0 < n) {σ κ δ β : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hδ : 0 < δ)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (c : ℝ) (s : Multiset ℝ) (m θ : ℝ) {ε : Bool × Fin n → Ω → ℝ}
    (hind : iIndepFun ε P) (hm : ∀ i, AEMeasurable (ε i) P)
    (hlaw : ∀ i, P.map (ε i) = gaussianReal 0 (σ ^ 2).toNNReal) :
    1 - β ≤ P.real {ω | N s (θ + δ) - err σ κ δ β n ≤ Nhat c κ s m θ δ ε ω ∧
      Nhat c κ s m θ δ ε ω ≤ N s θ + err σ κ δ β n} := by
  refine (noise_bound hn hσ hκ hδ hβ hβ1 hind hm hlaw).trans (measureReal_mono fun ω hω => ?_)
  have h := abs_le.1 (show |_| ≤ err σ κ δ β n from hω)
  have h2 := slope_sandwich s m (θ := θ) hδ
  show _ ∧ _
  rw [Nhat_eq hn hκ hδ]
  constructor <;> linarith [h.1, h.2, h2.1, h2.2]

/-- **(iv) Exact count.**  If no unit's size lies in `(θ, θ+δ]` and
`n₀ > 16σ² log(2/β)/(κδ)²`, then with probability at least `1-β` both the bracket above holds and
rounding `N̂` gives `N_h(θ)`. -/
theorem count_exact {n : ℕ} {σ κ δ β : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hδ : 0 < δ)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hn : 16 * σ ^ 2 * Real.log (2 / β) / (κ * δ) ^ 2 < n) (c : ℝ)
    (s : Multiset ℝ) (m θ : ℝ) (hgap : ∀ f ∈ s, f ≤ θ ∨ θ + δ < f) {ε : Bool × Fin n → Ω → ℝ}
    (hind : iIndepFun ε P) (hm : ∀ i, AEMeasurable (ε i) P)
    (hlaw : ∀ i, P.map (ε i) = gaussianReal 0 (σ ^ 2).toNNReal) :
    1 - β ≤ P.real {ω | N s (θ + δ) - err σ κ δ β n ≤ Nhat c κ s m θ δ ε ω ∧
      Nhat c κ s m θ δ ε ω ≤ N s θ + err σ κ δ β n ∧
      round (Nhat c κ s m θ δ ε ω) = (N s θ : ℤ)} := by
  have hl : 0 ≤ Real.log (2 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hN : N s (θ + δ) = N s θ := by
    unfold N; congr 1
    refine Multiset.filter_congr fun f hf => ?_
    rcases hgap f hf with h | h <;> constructor <;> intro _ <;> linarith
  have he : err σ κ δ β n < 1 / 2 := by
    unfold err
    have h1 : √(Real.log (2 / β) / n) < κ * δ / (4 * σ) := by
      rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ hn0]
      rw [div_lt_iff₀ (by positivity)] at hn
      rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      nlinarith
    calc _ < 2 * σ / (κ * δ) * (κ * δ / (4 * σ)) := by gcongr
      _ = 1 / 2 := by field_simp; norm_num
  refine (count_estimate (by exact_mod_cast hn0) hσ hκ hδ hβ hβ1 c s m θ hind hm hlaw).trans
    (measureReal_mono fun ω hω => ?_)
  obtain ⟨h1, h2⟩ := hω
  refine ⟨h1, h2, ?_⟩
  rw [hN] at h1
  rw [round_eq, Int.floor_eq_iff]
  push_cast
  constructor <;> linarith

end noise

/-- **(v)** A unit with zero flow adds nothing to the curve at any rates. -/
theorem zero_flow_unseen (s : Multiset ℝ) {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) :
    F (0 ::ₘ s) p m = F s p m := by
  rw [F_eq_sum, F_eq_sum, Multiset.map_cons, Multiset.sum_cons]
  simp [resp, hp, hm]

end V77KinkCurve
