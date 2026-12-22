import Mathlib

/-!
# Supplement S11: a fixed cost of entry, and what records under a fee show

* prop:wid_level: `level_iff`, `level_iSup`, `least_fee`, `least_fee_flat`, `least_fee_no_kink`,
  `level_zero_convex`.
* prop:wid_netF: `netF_iff`; `unique_median_iff` is the step from "zero is the unique median" to
  the two tail inequalities; `netF_fails` gives the size of the failure (`F < ḡ y₀`).
* prop:wid_ident (i): `ident_sizes` (entry and sizes recorded), `ident_entry` (entry only),
  `ident_interval` (the set is `(L, U]`).
* prop:wid_ident (ii): `ident_concave`, `ident_convex`, `ident_quadratic`; `power_friction`.

Expected fees are lower Lebesgue integrals in the first part, so that a strategy whose expected
fee is infinite stays out; `staysOut_iff` is the usual form when the fee is integrable.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace V77EntryCost

/-! ## prop:wid_level -/

/-- A strategy: signal `s` on a probability space, profit `G w` before fees, fixed cost `c`. -/
structure Strat where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  s : Ω → ℝ
  int : Integrable s P
  G : ℝ → ℝ
  c : ℝ

attribute [instance] Strat.mΩ Strat.prob

/-- `Π(w) ≤ ḡ E|s| w` for all `w`, and fixed cost at least `F`. -/
def InClass (g F : ℝ) (S : Strat) : Prop :=
  (∀ w, 0 < w → S.G w ≤ g * (∫ ω, |S.s ω| ∂S.P) * w) ∧ F ≤ S.c

/-- `Π(w) - E τ(ws) ≤ c` for every `w > 0`. -/
def StaysOut (τ : ℝ → ℝ) (S : Strat) : Prop :=
  ∀ w, 0 < w → ENNReal.ofReal (S.G w - S.c) ≤ ∫⁻ ω, ENNReal.ofReal (τ (w * S.s ω)) ∂S.P

lemma staysOut_iff {τ : ℝ → ℝ} (hnn : ∀ x, 0 ≤ τ x) {S : Strat}
    (hi : ∀ w, 0 < w → Integrable (fun ω => τ (w * S.s ω)) S.P) :
    StaysOut τ S ↔ ∀ w, 0 < w → S.G w - ∫ ω, τ (w * S.s ω) ∂S.P ≤ S.c := by
  refine forall₂_congr fun w hw => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hi w hw) (ae_of_all _ fun _ => hnn _),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => hnn _)]
  constructor <;> intro h <;> linarith

/-- The strategy with `s ≡ ε`, `Π(w) = ḡ w`, cost `F`. -/
noncomputable def constant (g F ε : ℝ) : Strat where
  Ω := Unit
  P := Measure.dirac ()
  s := fun _ => ε
  int := integrable_const _
  G := fun w => g * w
  c := F

lemma constant_out {τ : ℝ → ℝ} (hnn : ∀ x, 0 ≤ τ x) {g F ε : ℝ} :
    StaysOut τ (constant g F ε) ↔ ∀ w, 0 < w → g * w - F ≤ τ (w * ε) := by
  refine forall₂_congr fun w _ => ?_
  have e : ∫⁻ ω : Unit, ENNReal.ofReal (τ (w * ε)) ∂Measure.dirac () = ENNReal.ofReal (τ (w * ε)) := by
    simp
  change ENNReal.ofReal (g * w - F) ≤ (∫⁻ ω : Unit, ENNReal.ofReal (τ (w * ε)) ∂Measure.dirac ()) ↔ _
  rw [e]
  exact ENNReal.ofReal_le_ofReal_iff (hnn _)

lemma ofReal_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : Integrable f P) : ENNReal.ofReal (∫ ω, f ω ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
  have h1 : ∫ ω, f ω ∂P ≤ ∫ ω, max (f ω) 0 ∂P :=
    integral_mono hf hf.pos_part fun ω => le_max_left _ _
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun _ => le_max_right _ _)]
  refine lintegral_mono fun ω => ?_
  rcases le_total (f ω) 0 with h | h
  · simp [max_eq_right h]
  · rw [max_eq_left h]

/-- **prop:wid_level**.  `𝒞` is any class inside `Π(w) ≤ ḡ E|s| w`, cost `≥ F`, that contains the
two constant strategies at the bound. -/
theorem level_iff {τ : ℝ → ℝ} (hnn : ∀ x, 0 ≤ τ x) (h0 : τ 0 = 0) {g F : ℝ} (hF : 0 ≤ F)
    {𝒞 : Set Strat} (hC : ∀ S ∈ 𝒞, InClass g F S) (hb : constant g F 1 ∈ 𝒞)
    (hs : constant g F (-1) ∈ 𝒞) :
    (∀ S ∈ 𝒞, StaysOut τ S) ↔ ∀ x, g * |x| - F ≤ τ x := by
  constructor
  · intro h x
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have := (constant_out hnn).1 (h _ hs) (-x) (by linarith)
      rw [abs_of_neg hx]; simpa using this
    · rw [hx, h0]; simpa using hF
    · have := (constant_out hnn).1 (h _ hb) x hx
      rw [abs_of_pos hx]; simpa using this
  · intro h S hS w hw
    obtain ⟨h1, h2⟩ := hC S hS
    have hi : Integrable (fun ω => g * |w * S.s ω| - F) S.P :=
      (((S.int.const_mul w).abs).const_mul g).sub (integrable_const F)
    have e : ∫ ω, (g * |w * S.s ω| - F) ∂S.P = g * (∫ ω, |S.s ω| ∂S.P) * w - F := by
      rw [integral_sub (((S.int.const_mul w).abs).const_mul g) (integrable_const F)]
      simp only [abs_mul, abs_of_pos hw, integral_const_mul]
      simp; ring
    calc ENNReal.ofReal (S.G w - S.c) ≤ ENNReal.ofReal (∫ ω, (g * |w * S.s ω| - F) ∂S.P) := by
          rw [e]; exact ENNReal.ofReal_le_ofReal (by linarith [h1 w hw])
      _ ≤ _ := ofReal_integral_le hi
      _ ≤ _ := lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (h _)

/-- The condition as `sup_x {± ḡ x - τ(x)} ≤ F` (the conjugate at `± ḡ`). -/
theorem level_iSup {τ : ℝ → ℝ} {g F : ℝ} (hg : 0 ≤ g) :
    (∀ x, g * |x| - F ≤ τ x) ↔
      (⨆ x, ((g * x - τ x : ℝ) : EReal)) ≤ F ∧ (⨆ x, ((-g * x - τ x : ℝ) : EReal)) ≤ F := by
  simp only [iSup_le_iff, EReal.coe_le_coe_iff]
  constructor
  · intro h
    exact ⟨fun x => by nlinarith [h x, le_abs_self x],
      fun x => by nlinarith [h x, neg_abs_le x]⟩
  · rintro ⟨a, b⟩ x
    rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · linarith [a x]
    · linarith [b x]

/-- `(ḡ|x| - F)_+` is the least fee that keeps the class out. -/
theorem least_fee {g F : ℝ} (hF : 0 ≤ F) :
    IsLeast {τ : ℝ → ℝ | Measurable τ ∧ (∀ x, 0 ≤ τ x) ∧ τ 0 = 0 ∧ ∀ x, g * |x| - F ≤ τ x}
      (fun x => max (g * |x| - F) 0) := by
  refine ⟨⟨by fun_prop, fun _ => le_max_right _ _, by simp [hF], fun _ => le_max_left _ _⟩, ?_⟩
  rintro τ ⟨_, h1, _, h2⟩ x
  exact max_le (h2 x) (h1 x)

/-- For `F > 0` the least fee is zero on small trades. -/
theorem least_fee_flat {g F x : ℝ} (hg : 0 < g) (hx : |x| ≤ F / g) :
    max (g * |x| - F) 0 = 0 := by
  rw [le_div_iff₀ hg] at hx; exact max_eq_right (by linarith)

/-- For `F > 0` it has no kink at zero: it is differentiable there, with derivative zero. -/
theorem least_fee_no_kink {g F : ℝ} (hg : 0 < g) (hF : 0 < F) :
    HasDerivAt (fun x : ℝ => max (g * |x| - F) 0) 0 0 := by
  refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
  have h : ∀ᶠ x : ℝ in 𝓝 0, |x| < F / g := by
    have : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0 : ℝ))
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h] with x hx using least_fee_flat hg hx.le

/-- For `F = 0` the condition is `τ ≥ ḡ|x|`, that is `[-ḡ, ḡ] ⊆ ∂τ(0)` (no convexity needed when
`∂τ(0)` is read as the set of global subgradients). -/
theorem level_zero_convex {τ : ℝ → ℝ} (h0 : τ 0 = 0) {g : ℝ} (hg : 0 ≤ g) :
    (∀ x, g * |x| - 0 ≤ τ x) ↔ Icc (-g) g ⊆ {m | ∀ x, τ 0 + m * (x - 0) ≤ τ x} := by
  simp only [h0, sub_zero, zero_add]
  constructor
  · intro h m hm x
    refine le_trans ?_ (h x)
    calc m * x ≤ |m * x| := le_abs_self _
      _ = |m| * |x| := abs_mul _ _
      _ ≤ g * |x| := mul_le_mul_of_nonneg_right (abs_le.2 hm) (abs_nonneg _)
  · intro h x
    rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · exact h (right_mem_Icc.2 (by linarith)) x
    · have := h (left_mem_Icc.2 (by linarith : -g ≤ g)) x
      have h2 : -g * x ≤ τ x := this
      linarith

/-! ## prop:wid_netF -/

/-- `x ↦ E|u₀ + x| - E|u₀|`, `μ` the law of `u₀`. -/
noncomputable def φ (μ : Measure ℝ) (x : ℝ) : ℝ := ∫ u, (|u + x| - |u|) ∂μ

/-- `m` is a median of `μ`. -/
def IsMedian (μ : Measure ℝ) (m : ℝ) : Prop := 1 / 2 ≤ μ.real (Iic m) ∧ 1 / 2 ≤ μ.real (Ici m)

section Net
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma inc_int (a b : ℝ) : Integrable (fun u : ℝ => |u + a| - |u + b|) μ :=
  Integrable.of_bound (by fun_prop) |a - b| (ae_of_all _ fun u => by
    rw [Real.norm_eq_abs]
    refine (abs_abs_sub_abs_le _ _).trans (by rw [add_sub_add_left_eq_sub]))

lemma φ_int (x : ℝ) : Integrable (fun u : ℝ => |u + x| - |u|) μ := by
  simpa using inc_int (μ := μ) x 0

omit [IsProbabilityMeasure μ] in
lemma φ_zero : φ μ 0 = 0 := by simp [φ]

lemma φ_sub (y z : ℝ) : φ μ y - φ μ z = ∫ u, (|u + y| - |u + z|) ∂μ := by
  rw [φ, φ, ← integral_sub (φ_int y) (φ_int z)]; congr 1; ext u; ring

lemma φ_convex : ConvexOn ℝ univ (φ μ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, φ]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((φ_int x).const_mul a) ((φ_int y).const_mul b)]
  refine integral_mono (φ_int _) (((φ_int x).const_mul a).add ((φ_int y).const_mul b)) fun u => ?_
  have h1 : u + (a * x + b * y) = a * (u + x) + b * (u + y) := by linear_combination (-u) * hab
  have h2 := abs_add_le (a * (u + x)) (b * (u + y))
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h2
  simp only
  rw [h1]
  have h3 : |u| = a * |u| + b * |u| := by rw [← add_mul, hab, one_mul]
  linarith

lemma two_value (S : Set ℝ) (hS : MeasurableSet S) (d : ℝ) :
    ∫ u, (d - 2 * d * S.indicator (fun _ => (1 : ℝ)) u) ∂μ = d * (1 - 2 * μ.real S) := by
  have hi : Integrable (S.indicator fun _ => (1 : ℝ)) μ := (integrable_const _).indicator hS
  rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul,
    integral_indicator_const _ hS]
  simp; ring

/-- Increments of `φ` to the right of zero. -/
lemma φ_inc_ge {y z : ℝ} (hzy : z ≤ y) :
    (y - z) * (1 - 2 * μ.real (Iio (-z))) ≤ φ μ y - φ μ z := by
  rw [φ_sub, ← two_value _ measurableSet_Iio]
  refine integral_mono ((integrable_const _).sub
    (((integrable_const _).indicator measurableSet_Iio).const_mul _)) (inc_int y z) fun u => ?_
  by_cases h : u < -z
  · simp only [indicator_of_mem (mem_Iio.2 h)]
    rw [abs_of_neg (by linarith : u + z < 0)]; linarith [neg_abs_le (u + y)]
  · simp only [indicator_of_notMem (fun h' => h (mem_Iio.1 h'))]
    push Not at h
    rw [abs_of_nonneg (by linarith : 0 ≤ u + z), abs_of_nonneg (by linarith : 0 ≤ u + y)]; linarith

lemma φ_inc_le {y z : ℝ} (hzy : z ≤ y) :
    φ μ y - φ μ z ≤ (y - z) * (1 - 2 * μ.real (Iic (-y))) := by
  rw [φ_sub, ← two_value _ measurableSet_Iic]
  refine integral_mono (inc_int y z) ((integrable_const _).sub
    (((integrable_const _).indicator measurableSet_Iic).const_mul _)) fun u => ?_
  by_cases h : u ≤ -y
  · simp only [indicator_of_mem (mem_Iic.2 h)]
    rw [abs_of_nonpos (by linarith : u + y ≤ 0), abs_of_nonpos (by linarith : u + z ≤ 0)]; linarith
  · simp only [indicator_of_notMem (fun h' => h (mem_Iic.1 h'))]
    push Not at h
    rw [abs_of_nonneg (by linarith : 0 ≤ u + y)]; linarith [le_abs_self (u + z)]

lemma tail_zero {S : ℕ → Set ℝ} {T : Set ℝ} (hm : Monotone S) (hU : ⋃ n, S n = T)
    (h : ∀ n, μ.real (S n) ≤ 1 / 2) : μ.real T ≤ 1 / 2 := by
  have h1 := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [hU] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ T)).comp h1
  exact le_of_tendsto' h2 h

/-- Both open tails at zero have mass at most `1/2` if all tails beyond `±y`, `y > 0`, do. -/
lemma left_half (h : ∀ y, 0 < y → μ.real (Iio (-y)) < 1 / 2) : μ.real (Iio 0) ≤ 1 / 2 := by
  refine tail_zero (S := fun n : ℕ => Iio (-(1 / ((n : ℝ) + 1)))) ?_ ?_ fun n =>
    (h _ (by positivity)).le
  · intro a b hab
    exact Iio_subset_Iio (neg_le_neg (one_div_le_one_div_of_le (by positivity)
      (by have : (a : ℝ) ≤ b := by exact_mod_cast hab
          linarith)))
  · ext x
    simp only [mem_iUnion, mem_Iio]
    constructor
    · rintro ⟨n, hn⟩; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 hx)
      exact ⟨n, by linarith⟩

lemma right_half (h : ∀ y, 0 < y → μ.real (Ioi y) < 1 / 2) : μ.real (Ioi 0) ≤ 1 / 2 := by
  refine tail_zero (S := fun n : ℕ => Ioi (1 / ((n : ℝ) + 1))) ?_ ?_ fun n =>
    (h _ (by positivity)).le
  · intro a b hab
    exact Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity)
      (by have : (a : ℝ) ≤ b := by exact_mod_cast hab
          linarith))
  · ext x
    simp only [mem_iUnion, mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hx; exact exists_nat_one_div_lt hx

lemma compl_Iio (x : ℝ) : μ.real (Ici x) = 1 - μ.real (Iio x) := by
  rw [← probReal_compl_eq_one_sub measurableSet_Iio, Set.compl_Iio]

lemma compl_Iic (x : ℝ) : μ.real (Ioi x) = 1 - μ.real (Iic x) := by
  rw [← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]

/-- Zero is the unique median iff every tail strictly beyond zero has mass below one half. -/
theorem unique_median_iff : (∀ m, IsMedian μ m ↔ m = 0) ↔
    ∀ y, 0 < y → μ.real (Iio (-y)) < 1 / 2 ∧ μ.real (Ioi y) < 1 / 2 := by
  constructor
  · intro h y hy
    have h0 := (h 0).2 rfl
    constructor
    · by_contra hc
      push Not at hc
      -- `-y` or a point below it would be a median
      have h1 : IsMedian μ (-y) := by
        refine ⟨hc.trans (measureReal_mono Iio_subset_Iic_self), ?_⟩
        exact h0.2.trans (measureReal_mono (Ici_subset_Ici.2 (by linarith)))
      linarith [(h _).1 h1]
    · by_contra hc
      push Not at hc
      have h1 : IsMedian μ y := by
        refine ⟨h0.1.trans (measureReal_mono (Iic_subset_Iic.2 hy.le)), ?_⟩
        exact hc.trans (measureReal_mono Ioi_subset_Ici_self)
      linarith [(h _).1 h1]
  · intro h m
    constructor
    · intro hm
      rcases lt_trichotomy m 0 with c | c | c
      · have h1 := (h (-m / 2) (by linarith)).1
        have h2 : μ.real (Iic m) ≤ μ.real (Iio (-(-m / 2))) :=
          measureReal_mono fun x hx => mem_Iio.2 (by linarith [mem_Iic.1 hx])
        linarith [hm.1]
      · exact c
      · have h1 := (h (m / 2) (by linarith)).2
        have h2 : μ.real (Ici m) ≤ μ.real (Ioi (m / 2)) :=
          measureReal_mono fun x hx => mem_Ioi.2 (by linarith [mem_Ici.1 hx])
        linarith [hm.2]
    · rintro rfl
      have h1 := left_half fun y hy => (h y hy).1
      have h2 := right_half fun y hy => (h y hy).2
      have h3 := compl_Iio (μ := μ) 0
      have h4 := compl_Iic (μ := μ) 0
      exact ⟨by linarith, by linarith⟩

omit [IsProbabilityMeasure μ] in
/-- Mirror image: `φ` at `-x` is `φ` at `x` for the law of `-u₀`. -/
lemma φ_neg (x : ℝ) : φ μ (-x) = φ (μ.map Neg.neg) x := by
  rw [φ, φ, integral_map measurable_neg.aemeasurable (by fun_prop)]
  congr 1; ext u
  rw [abs_neg, ← abs_neg (u + -x)]; congr 2; ring

lemma φ_pos_right (h : ∀ y, 0 < y → μ.real (Iio (-y)) < 1 / 2) {x : ℝ} (hx : 0 < x) :
    0 < φ μ x := by
  have h1 := φ_inc_ge (μ := μ) (by linarith : (0 : ℝ) ≤ x / 2)
  have h2 := φ_inc_ge (μ := μ) (by linarith : x / 2 ≤ x)
  rw [φ_zero, neg_zero] at h1
  have h3 := left_half h
  have h4 := h (x / 2) (by linarith)
  have h5 : 0 < (x - x / 2) * (1 - 2 * μ.real (Iio (-(x / 2)))) :=
    mul_pos (by linarith) (by linarith)
  have h6 : 0 ≤ (x / 2 - 0) * (1 - 2 * μ.real (Iio 0)) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- On `[ε, ∞)`, `φ(x) ≥ x φ(ε)/ε`. -/
lemma φ_ray {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) : x * φ μ ε ≤ φ μ x * ε := by
  have hxp : 0 < x := hε.trans_le hx
  have := (φ_convex (μ := μ)).2 (mem_univ x) (mem_univ 0)
    (div_pos hε hxp).le (sub_nonneg.2 ((div_le_one hxp).2 hx)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, φ_zero] at this
  rw [div_mul_cancel₀ _ hxp.ne'] at this
  calc x * φ μ ε ≤ x * (ε / x * φ μ x) := mul_le_mul_of_nonneg_left this hxp.le
    _ = _ := by field_simp

/-- A rate that works for buyers. -/
lemma rate_right (h : ∀ y, 0 < y → μ.real (Iio (-y)) < 1 / 2) {g F : ℝ} (hg : 0 < g) (hF : 0 < F) :
    ∃ r0, 0 ≤ r0 ∧ ∀ r, r0 ≤ r → ∀ x, 0 ≤ x → g * x - r * φ μ x ≤ F := by
  set ε := F / g with hε
  have he : 0 < ε := by positivity
  have hp := φ_pos_right h he
  refine ⟨g * ε / φ μ ε, by positivity, fun r hr x hx => ?_⟩
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  rcases le_total x ε with c | c
  · have h1 : 0 ≤ φ μ x := by
      rcases hx.eq_or_lt with e | e
      · rw [← e, φ_zero]
      · exact (φ_pos_right h e).le
    have h2 : g * x ≤ F := by
      calc g * x ≤ g * ε := by gcongr
        _ = F := by rw [hε]; field_simp
    nlinarith [mul_nonneg hr0 h1]
  · have h1 := φ_ray (μ := μ) he c
    rw [div_le_iff₀ hp] at hr
    have h2 : g * x * (ε * φ μ ε) ≤ r * φ μ x * (ε * φ μ ε) := by
      calc g * x * (ε * φ μ ε) = g * ε * (x * φ μ ε) := by ring
        _ ≤ r * φ μ ε * (φ μ x * ε) := by
          apply mul_le_mul hr h1 (by nlinarith) (by positivity)
        _ = _ := by ring
    have := le_of_mul_le_mul_right h2 (by positivity)
    linarith

end Net

/-- All strategies with `Π(w) ≤ ḡ E|s| w` and cost at least `F`, signal independent of the other
flow `u` of law `μ`, billed `r|u + x|`, stay out. -/
def NetLock (μ : Measure ℝ) (g F r : ℝ) : Prop :=
  ∀ (S : Strat) (u : S.Ω → ℝ), Measurable u → S.P.map u = μ → IndepFun S.s u S.P → InClass g F S →
    ∀ w, 0 < w → S.G w - r * ∫ ω, (|u ω + w * S.s ω| - |u ω|) ∂S.P ≤ S.c

/-- For an independent signal the added bill is an average of `φ`. -/
lemma added_bill {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s u : Ω → ℝ} (hs : Integrable s P) (hu : Measurable u) (hi : IndepFun s u P) (w : ℝ) :
    ∫ ω, (|u ω + w * s ω| - |u ω|) ∂P = ∫ ω, φ (P.map u) (w * s ω) ∂P ∧
      Integrable (fun ω => φ (P.map u) (w * s ω)) P := by
  have : IsProbabilityMeasure (P.map u) := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map s) := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  have hj := (indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hu.aemeasurable).1 hi
  have hint : Integrable (fun p : ℝ × ℝ => |p.2 + w * p.1| - |p.2|)
      ((P.map s).prod (P.map u)) := by
    rw [← hj, integrable_map_measure (by fun_prop) (hs.aemeasurable.prodMk hu.aemeasurable)]
    refine (hs.const_mul w).abs.mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact ((hu.aestronglyMeasurable.add (hs.aestronglyMeasurable.const_mul w)).norm.sub
        hu.aestronglyMeasurable.norm)
    · simp only [Function.comp, Real.norm_eq_abs]
      refine (abs_abs_sub_abs_le _ _).trans (by rw [add_sub_cancel_left])
  have h1 : ∫ ω, (|u ω + w * s ω| - |u ω|) ∂P =
      ∫ p, (|p.2 + w * p.1| - |p.2|) ∂((P.map s).prod (P.map u)) := by
    rw [← hj, integral_map (hs.aemeasurable.prodMk hu.aemeasurable) (by fun_prop)]
  have h2 := hint.integral_prod_left
  refine ⟨?_, ?_⟩
  · rw [h1, integral_prod _ hint, integral_map hs.aemeasurable h2.aestronglyMeasurable]; rfl
  · exact (integrable_map_measure h2.aestronglyMeasurable hs.aemeasurable).1 h2

/-- The lock under netting is the pair of one-line conditions on constant trades. -/
theorem netLock_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {g F r : ℝ} (hF : 0 ≤ F) :
    NetLock μ g F r ↔ ∀ x, g * |x| - r * φ μ x ≤ F := by
  constructor
  · intro h x
    have key : ∀ ε : ℝ, |ε| = 1 → ∀ w, 0 < w → g * w - r * φ μ (w * ε) ≤ F := by
      intro ε hε w hw
      let S : Strat := ⟨ℝ, μ, fun _ => ε, integrable_const _, fun w => g * w, F⟩
      have := h S id measurable_id Measure.map_id (indepFun_const_left _ _)
        ⟨fun w _ => by simp [S, hε], le_rfl⟩ w hw
      simpa [S, φ] using this
    rcases lt_trichotomy x 0 with c | c | c
    · have := key (-1) (by simp) (-x) (by linarith)
      rw [abs_of_neg c]; simpa using this
    · rw [c, φ_zero]; simpa using hF
    · have := key 1 (by simp) x c
      rw [abs_of_pos c]; simpa using this
  · intro h S u hu hμ hi ⟨h1, h2⟩ w hw
    obtain ⟨e, hint⟩ := added_bill S.int hu hi w
    rw [hμ] at e hint
    rw [e]
    have h3 : ∫ ω, (g * |w * S.s ω| - r * φ μ (w * S.s ω)) ∂S.P ≤ ∫ _, F ∂S.P :=
      integral_mono ((((S.int.const_mul w).abs).const_mul g).sub (hint.const_mul r))
        (integrable_const _) fun ω => h _
    rw [integral_sub (((S.int.const_mul w).abs).const_mul g) (hint.const_mul r)] at h3
    simp only [abs_mul, abs_of_pos hw, integral_const_mul, integral_const, probReal_univ,
      one_smul] at h3
    have := h1 w hw
    nlinarith

/-- If `-y₀ < 0` is a median, no rate `r ≥ 0` works for a fixed cost `F < ḡ y₀`. -/
theorem netF_fails {μ : Measure ℝ} [IsProbabilityMeasure μ] {g F r y0 : ℝ} (hF : 0 ≤ F)
    (hy : 0 < y0) (hm : IsMedian μ (-y0)) (hr : 0 ≤ r) (hlt : F < g * y0) : ¬ NetLock μ g F r := by
  rw [netLock_iff hF]
  intro h
  have h1 := φ_inc_le (μ := μ) hy.le
  rw [φ_zero, sub_zero, sub_zero] at h1
  have h2 : φ μ y0 ≤ 0 := h1.trans (mul_nonpos_of_nonneg_of_nonpos hy.le (by linarith [hm.1]))
  have h3 := h y0
  rw [abs_of_pos hy] at h3
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hr h2]

/-- **prop:wid_netF**: for every `F > 0` some finite rate keeps the class out iff zero is the unique
median of `u₀`.  (`E|u₀| < ∞` is not used: only differences `|u₀+x| - |u₀|` enter.) -/
theorem netF_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] {g : ℝ} (hg : 0 < g) :
    (∀ F, 0 < F → ∃ r, 0 ≤ r ∧ NetLock μ g F r) ↔ ∀ m, IsMedian μ m ↔ m = 0 := by
  have hneg : IsProbabilityMeasure (μ.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  have mir : ∀ y, (μ.map Neg.neg).real (Iio (-y)) = μ.real (Ioi y) := fun y => by
    rw [map_measureReal_apply measurable_neg measurableSet_Iio]
    congr 1; ext x; simp
  have mir2 : ∀ y, (μ.map Neg.neg).real (Iic (-y)) = μ.real (Ici y) := fun y => by
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp
  constructor
  · intro H
    -- no median other than zero
    have hno : ∀ y, 0 < y → μ.real (Iic (-y)) < 1 / 2 ∧ μ.real (Ici y) < 1 / 2 := by
      intro y hy
      obtain ⟨r, hr, hl⟩ := H (g * y / 2) (by positivity)
      rw [netLock_iff (by positivity)] at hl
      constructor
      · by_contra hc
        push Not at hc
        have h1 := φ_inc_le (μ := μ) hy.le
        rw [φ_zero, sub_zero, sub_zero] at h1
        have h2 := h1.trans (mul_nonpos_of_nonneg_of_nonpos hy.le (by linarith))
        have h3 := hl y
        rw [abs_of_pos hy] at h3
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hr h2, mul_pos hg hy]
      · by_contra hc
        push Not at hc
        rw [← mir2] at hc
        have h1 := φ_inc_le (μ := μ.map Neg.neg) hy.le
        rw [φ_zero, sub_zero, sub_zero, ← φ_neg] at h1
        have h2 := h1.trans (mul_nonpos_of_nonneg_of_nonpos hy.le (by linarith))
        have h3 := hl (-y)
        rw [abs_neg, abs_of_pos hy] at h3
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hr h2, mul_pos hg hy]
    exact unique_median_iff.2 fun y hy =>
      ⟨(measureReal_mono Iio_subset_Iic_self).trans_lt (hno y hy).1,
        (measureReal_mono Ioi_subset_Ici_self).trans_lt (hno y hy).2⟩
  · intro h F hF
    have h' := unique_median_iff.1 h
    obtain ⟨r1, a1, b1⟩ := rate_right (fun y hy => (h' y hy).1) hg hF
    obtain ⟨r2, a2, b2⟩ := rate_right (μ := μ.map Neg.neg)
      (fun y hy => by rw [mir]; exact (h' y hy).2) hg hF
    refine ⟨max r1 r2, a1.trans (le_max_left _ _), (netLock_iff hF.le).2 fun x => ?_⟩
    rcases le_total 0 x with c | c
    · rw [abs_of_nonneg c]; exact b1 _ (le_max_left _ _) x c
    · have := b2 (max r1 r2) (le_max_right _ _) (-x) (by linarith)
      rw [← φ_neg, neg_neg] at this
      rwa [abs_of_nonpos c]

/-! ## prop:wid_ident -/

/-- The least maximizer of `G(x) - τ x` over `x ≥ 0`. -/
def IsTrade (G : ℝ → ℝ) (τ x : ℝ) : Prop :=
  IsLeast {x | 0 ≤ x ∧ ∀ y, 0 ≤ y → G y - τ * y ≤ G x - τ * x} x

/-- Concave gross profit with `G(0) = 0` and `G'(0+) = v`. -/
structure Adm (G : ℝ → ℝ) (v : ℝ) : Prop where
  conc : ConcaveOn ℝ (Ici 0) G
  zero : G 0 = 0
  deriv : HasDerivWithinAt G v (Ioi 0) 0

lemma Adm.slope {G : ℝ → ℝ} {v : ℝ} (h : Adm G v) :
    Tendsto (fun t => G t / t) (𝓝[>] 0) (𝓝 v) := by
  have := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h.deriv
  refine this.congr fun t => ?_
  simp [slope_def_field, h.zero]

lemma Adm.le {G : ℝ → ℝ} {v : ℝ} (h : Adm G v) {y : ℝ} (hy : 0 ≤ y) : G y ≤ v * y := by
  rcases hy.eq_or_lt with e | hy
  · rw [← e, h.zero]; simp
  rw [← div_le_iff₀ hy]
  refine ge_of_tendsto h.slope ?_
  filter_upwards [Ioo_mem_nhdsGT hy] with t ht
  have h1 : t / y ≤ 1 := (div_le_one hy).2 ht.2.le
  have h2 := h.conc.2 (mem_Ici.2 hy.le) (mem_Ici.2 le_rfl)
    (div_pos ht.1 hy).le (sub_nonneg.2 h1) (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, h.zero] at h2
  rw [div_mul_cancel₀ _ hy.ne'] at h2
  rw [le_div_iff₀ ht.1]
  calc G y / y * t = t / y * G y := by ring
    _ ≤ G t := h2

/-- Entry at rate `τ` is `v > τ`. -/
theorem entry_iff {G : ℝ → ℝ} {v τ x : ℝ} (h : Adm G v) (hx : IsTrade G τ x) : 0 < x ↔ τ < v := by
  constructor
  · intro hp
    by_contra hc
    push Not at hc
    have : (0 : ℝ) ∈ {x | 0 ≤ x ∧ ∀ y, 0 ≤ y → G y - τ * y ≤ G x - τ * x} :=
      ⟨le_rfl, fun y hy => by rw [h.zero]; nlinarith [h.le hy, mul_le_mul_of_nonneg_right hc hy]⟩
    exact absurd (hx.2 this) (not_le.2 hp)
  · intro hτ
    rcases hx.1.1.eq_or_lt with e | e
    · exfalso
      obtain ⟨t, ht, ht0⟩ := ((h.slope.eventually (lt_mem_nhds hτ)).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      have ht0' : 0 < t := ht0
      have h1 := hx.1.2 t ht0'.le
      rw [← e, h.zero] at h1
      rw [lt_div_iff₀ ht0'] at ht
      linarith
    · exact e

/-- Recorded sizes are nonincreasing in the rate. -/
lemma trade_mono {G : ℝ → ℝ} {τ τ' x x' : ℝ} (hx : IsTrade G τ x) (hx' : IsTrade G τ' x')
    (h : x' < x) : τ < τ' := by
  have h1 := hx.1.2 x' hx'.1.1
  have h2 := hx'.1.2 x hx.1.1
  have h3 : 0 ≤ (τ' - τ) * (x - x') := by nlinarith
  have h4 : τ ≤ τ' := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 hc) (sub_pos.2 h)]
  refine lt_of_le_of_ne h4 fun e => ?_
  subst e
  exact h.ne (hx'.unique hx)

section Build
variable {ι : Type*} [Fintype ι] (τ x : ι → ℝ) (v m : ℝ)

open Classical in
/-- Rates of the recorded sizes beyond `y`. -/
noncomputable def up (y : ℝ) : Finset ℝ := insert m ((Finset.univ.filter fun i => y < x i).image τ)

open Classical in
/-- Rates of the positive recorded sizes up to `y`. -/
noncomputable def dn (y : ℝ) : Finset ℝ :=
  insert v ((Finset.univ.filter fun i => 0 < x i ∧ x i ≤ y).image τ)

lemma up_ne (y : ℝ) : (up τ x m y).Nonempty := ⟨m, by simp [up]⟩
lemma dn_ne (y : ℝ) : (dn τ x v y).Nonempty := ⟨v, by simp [dn]⟩

noncomputable def A (y : ℝ) : ℝ := (up τ x m y).max' (up_ne τ x m y)
noncomputable def B (y : ℝ) : ℝ := (dn τ x v y).min' (dn_ne τ x v y)

/-- The marginal profit used for the converse: between the recorded rates on the two sides of `y`,
strictly above the lower one. -/
noncomputable def mp (y : ℝ) : ℝ :=
  A τ x m (max y 0) + (B τ x v (max y 0) - A τ x m (max y 0)) / (1 + max y 0)

variable {τ x v m}

lemma A_anti : Antitone (A τ x m) := fun a b hab => by
  classical
  refine Finset.max'_subset _ fun t ht => ?_
  simp only [up, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at ht ⊢
  rcases ht with h | ⟨i, h, e⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, hab.trans_lt h, e⟩

lemma B_anti : Antitone (B τ x v) := fun a b hab => by
  classical
  refine Finset.min'_subset _ fun t ht => ?_
  simp only [dn, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at ht ⊢
  rcases ht with h | ⟨i, h, e⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, ⟨h.1, h.2.trans hab⟩, e⟩

lemma le_A {i : ι} {y : ℝ} (h : y < x i) : τ i ≤ A τ x m y := by
  classical
  exact Finset.le_max' _ _ (by simp only [up, Finset.mem_insert, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr ⟨i, h, rfl⟩)

lemma B_le {i : ι} {y : ℝ} (h0 : 0 < x i) (h : x i ≤ y) : B τ x v y ≤ τ i := by
  classical
  exact Finset.min'_le _ _ (by simp only [dn, Finset.mem_insert, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr ⟨i, ⟨h0, h⟩, rfl⟩)

lemma B_le_v (y : ℝ) : B τ x v y ≤ v := Finset.min'_le _ _ (by simp [dn])
lemma m_le_A (y : ℝ) : m ≤ A τ x m y := Finset.le_max' _ _ (by simp [up])

lemma A_lt_B (hmv : m < v) (hmτ : ∀ i, m < τ i) (hv : ∀ i, 0 < x i → τ i < v)
    (hmon : ∀ i j, x j < x i → τ i < τ j) {y : ℝ} (hy : 0 ≤ y) : A τ x m y < B τ x v y := by
  classical
  have h1 := Finset.max'_mem _ (up_ne τ x m y)
  have h2 := Finset.min'_mem _ (dn_ne τ x v y)
  change A τ x m y ∈ _ at h1
  change B τ x v y ∈ _ at h2
  simp only [up, dn, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and] at h1 h2
  rcases h1 with e | ⟨i, hi, e⟩ <;> rcases h2 with e' | ⟨j, hj, e'⟩
  · rw [e, e']; exact hmv
  · rw [e, ← e']; exact hmτ j
  · rw [← e, e']; exact hv i (hy.trans_lt hi)
  · rw [← e, ← e']; exact hmon i j (hj.2.trans_lt hi)

end Build

/-- `G(y) = ∫₀^y g` for a nonincreasing `g`: supporting lines, hence concavity. -/
lemma int_support {g : ℝ → ℝ} (hg : Antitone g) (y z : ℝ) :
    ∫ t in (0 : ℝ)..y, g t ≤ (∫ t in (0 : ℝ)..z, g t) + g z * (y - z) := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
  have e : (∫ t in (0 : ℝ)..y, g t) = (∫ t in (0 : ℝ)..z, g t) + ∫ t in z..y, g t :=
    (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
  rw [e]
  gcongr
  rcases le_total z y with h | h
  · have := intervalIntegral.integral_mono_on h (hi z y)
      (intervalIntegrable_const (c := g z)) fun t ht => hg ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · have := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := g z)) (hi y z)
      fun t ht => hg ht.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [intervalIntegral.integral_symm]
    linarith

lemma int_concave {g : ℝ → ℝ} (hg : Antitone g) :
    ConcaveOn ℝ (Ici 0) fun y => ∫ t in (0 : ℝ)..y, g t := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  set z := a * x + b * y with hz
  have h1 := mul_le_mul_of_nonneg_left (int_support hg x z) ha
  have h2 := mul_le_mul_of_nonneg_left (int_support hg y z) hb
  have e : a * (∫ t in (0 : ℝ)..z, g t) + b * (∫ t in (0 : ℝ)..z, g t) = ∫ t in (0 : ℝ)..z, g t := by
    rw [← add_mul, hab, one_mul]
  have e2 : a * (g z * (x - z)) + b * (g z * (y - z)) = 0 := by
    have : a * (x - z) + b * (y - z) = 0 := by rw [hz]; linear_combination (-(a * x + b * y)) * hab
    linear_combination g z * this
  linarith

/-- **prop:wid_ident (i)**, sizes recorded.  The record `(τ i, x i)` comes from some admissible
strategy.  The unit profits `v` that fit it are exactly those above every rate with entry and not
above any rate without. -/
theorem ident_sizes {ι : Type*} [Fintype ι] {τ x : ι → ℝ} {G0 : ℝ → ℝ}
    (h0 : ∀ i, IsTrade G0 (τ i) (x i)) :
    {v | 0 < v ∧ ∃ G, Adm G v ∧ ∀ i, IsTrade G (τ i) (x i)} =
      {v | 0 < v ∧ ∀ i, (0 < x i → τ i < v) ∧ (x i = 0 → v ≤ τ i)} := by
  ext v
  constructor
  · rintro ⟨hv, G, hG, h⟩
    refine ⟨hv, fun i => ⟨(entry_iff hG (h i)).1, fun e => ?_⟩⟩
    by_contra hc
    have := (entry_iff hG (h i)).2 (not_le.1 hc)
    linarith
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    have hx0 : ∀ i, 0 ≤ x i := fun i => (h0 i).1.1
    have hmon : ∀ i j, x j < x i → τ i < τ j := fun i j hij => trade_mono (h0 i) (h0 j) hij
    set m : ℝ := -1 - ∑ i, |τ i| with hm
    have hs : 0 ≤ ∑ i, |τ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hmv : m < v := by linarith
    have hmτ : ∀ i, m < τ i := fun i => by
      have := Finset.single_le_sum (f := fun i => |τ i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
      linarith [neg_abs_le (τ i)]
    have hAB : ∀ y, 0 ≤ y → A τ x m y < B τ x v y := fun y hy =>
      A_lt_B hmv hmτ (fun i => (h i).1) hmon hy
    set g := mp τ x v m with hgdef
    have hgval : ∀ y, 0 ≤ y → g y = A τ x m y + (B τ x v y - A τ x m y) / (1 + y) := fun y hy => by
      simp only [hgdef, mp, max_eq_left hy]
    have hg : Antitone g := by
      intro a b hab
      simp only [hgdef, mp]
      set a' := max a 0
      set b' := max b 0
      have ha' : 0 ≤ a' := le_max_right _ _
      have hab' : a' ≤ b' := max_le_max hab le_rfl
      have hb' : 0 ≤ b' := ha'.trans hab'
      have h1 : A τ x m b' ≤ A τ x m a' := A_anti hab'
      have h2 : B τ x v b' ≤ B τ x v a' := B_anti hab'
      have h3 := hAB b' hb'
      set θ := 1 / (1 + a') with hθ
      have ht0 : 0 ≤ θ := by positivity
      have ht1 : θ ≤ 1 := by rw [hθ, div_le_one (by linarith)]; linarith
      calc _ ≤ A τ x m b' + (B τ x v b' - A τ x m b') / (1 + a') := by
            have : 0 ≤ B τ x v b' - A τ x m b' := by linarith
            gcongr
        _ = (1 - θ) * A τ x m b' + θ * B τ x v b' := by rw [hθ]; ring
        _ ≤ (1 - θ) * A τ x m a' + θ * B τ x v a' := by
            have : 0 ≤ 1 - θ := by linarith
            gcongr
        _ = _ := by rw [hθ]; ring
    have g_gt : ∀ y, 0 ≤ y → A τ x m y < g y := fun y hy => by
      rw [hgval y hy]
      have : 0 < (B τ x v y - A τ x m y) / (1 + y) :=
        div_pos (by linarith [hAB y hy]) (by linarith)
      linarith
    have g_le : ∀ y, 0 ≤ y → g y ≤ B τ x v y := fun y hy => by
      rw [hgval y hy]
      have : (B τ x v y - A τ x m y) / (1 + y) ≤ B τ x v y - A τ x m y :=
        div_le_self (by linarith [hAB y hy]) (by linarith)
      linarith
    -- behaviour at zero
    have hg0 : g 0 = v := by
      rw [hgval 0 le_rfl]
      have : B τ x v 0 = v := by
        classical
        refine le_antisymm (B_le_v 0) (Finset.le_min' _ _ _ fun t ht => ?_)
        simp only [dn, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at ht
        rcases ht with e | ⟨i, hi, _⟩
        · exact e.ge
        · linarith [hi.1, hi.2]
      rw [this]; ring
    have hBnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), B τ x v y = v := by
      classical
      have : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ i, 0 < x i → y < x i := by
        refine Filter.eventually_all.2 fun i => ?_
        by_cases hi : 0 < x i
        · filter_upwards [Ioo_mem_nhdsGT hi] with y hy _ using hy.2
        · exact Filter.Eventually.of_forall fun y hi' => absurd hi' hi
      filter_upwards [this] with y hy
      refine le_antisymm (B_le_v y) (Finset.le_min' _ _ _ fun t ht => ?_)
      simp only [dn, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at ht
      rcases ht with e | ⟨i, hi, _⟩
      · exact e.ge
      · exact absurd (hy i hi.1) (not_lt.2 hi.2)
    have hcont : ContinuousWithinAt g (Ioi 0) 0 := by
      unfold ContinuousWithinAt
      rw [hg0]
      have t1 : Tendsto (fun y : ℝ => v - (v - m) * y) (𝓝[>] 0) (𝓝 v) := by
        have : Tendsto (fun y : ℝ => v - (v - m) * y) (𝓝 0) (𝓝 (v - (v - m) * 0)) :=
          (by fun_prop : Continuous fun y : ℝ => v - (v - m) * y).tendsto 0
        simp only [mul_zero, sub_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 tendsto_const_nhds ?_ ?_
      · filter_upwards [hBnear, self_mem_nhdsWithin] with y h1 h2
        have h2' : 0 < y := h2
        rw [hgval y h2'.le, h1]
        have h3 : m ≤ A τ x m y := m_le_A y
        have h4 : A τ x m y < v := h1 ▸ hAB y h2'.le
        have h5 : A τ x m y + (v - A τ x m y) / (1 + y) = v - (v - A τ x m y) * (y / (1 + y)) := by
          field_simp; ring
        rw [h5]
        have h6 : y / (1 + y) ≤ y := div_le_self h2'.le (by linarith)
        have h7 : (v - A τ x m y) * (y / (1 + y)) ≤ (v - m) * y :=
          mul_le_mul (by linarith) h6 (by positivity) (by linarith)
        linarith
      · filter_upwards [self_mem_nhdsWithin] with y h2
        exact (hg (le_of_lt h2)).trans hg0.le
    refine ⟨fun y => ∫ t in (0 : ℝ)..y, g t, ⟨int_concave hg, by simp, ?_⟩, fun i => ?_⟩
    · have := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := 0) (f := g)
        hg.intervalIntegrable (s := Ici 0) (t := Ioi 0)
        (hg.measurable.stronglyMeasurable.stronglyMeasurableAtFilter) hcont
      rw [hg0] at this
      exact this.mono Ioi_subset_Ici_self
    · rcases (hx0 i).eq_or_lt with e | hpos
      · -- no entry
        rw [← e]
        refine ⟨⟨le_rfl, fun y hy => ?_⟩, fun w hw => hw.1⟩
        have h1 := int_support hg y 0
        have h2 := (h i).2 e.symm
        rw [hg0] at h1
        simp only [intervalIntegral.integral_same, sub_zero, zero_add, mul_zero] at h1 ⊢
        nlinarith
      · have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
        have below : ∀ y, 0 ≤ y → y < x i →
            (∫ t in (0 : ℝ)..y, g t) - τ i * y < (∫ t in (0 : ℝ)..x i, g t) - τ i * x i := by
          intro y hy hyx
          set z := (y + x i) / 2 with hz
          have hyz : y < z := by rw [hz]; linarith
          have hzx : z < x i := by rw [hz]; linarith
          have h1 := int_support hg y z
          have h2 : τ i < g z := (le_A hzx).trans_lt (g_gt z (hy.trans hyz.le))
          have h3 : τ i * (x i - z) ≤ ∫ t in z..x i, g t := by
            have := intervalIntegral.integral_mono_on_of_le_Ioo hzx.le
              (intervalIntegrable_const (c := τ i)) (hi z (x i)) fun t ht =>
                ((le_A ht.2).trans_lt (g_gt t (hy.trans (hyz.le.trans ht.1.le)))).le
            rw [intervalIntegral.integral_const, smul_eq_mul] at this
            linarith
          have h4 : (∫ t in (0 : ℝ)..x i, g t) = (∫ t in (0 : ℝ)..z, g t) + ∫ t in z..x i, g t :=
            (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
          nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 hyz)]
        refine ⟨⟨hpos.le, fun y hy => ?_⟩, fun w hw => ?_⟩
        · rcases lt_or_ge y (x i) with c | c
          · exact (below y hy c).le
          · have h1 := int_support hg y (x i)
            have h2 : g (x i) ≤ τ i := (g_le _ hpos.le).trans (B_le hpos le_rfl)
            nlinarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 c)]
        · by_contra hc
          exact absurd (hw.2 (x i) hpos.le) (not_le.2 (below w hw.1 (not_le.1 hc)))

/-- The trade of `G(x) = v x - x²`. -/
lemma quad_adm (v : ℝ) : Adm (fun x => v * x - x ^ 2) v where
  conc := by
    refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  zero := by simp
  deriv := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul v).sub (hasDerivAt_pow 2 (0 : ℝ))
    have e : v * 1 - (2 : ℕ) * (0 : ℝ) ^ (2 - 1) = v := by norm_num
    rw [e] at this
    exact this.hasDerivWithinAt

lemma quad_trade (v τ : ℝ) : IsTrade (fun x => v * x - x ^ 2) τ (max ((v - τ) / 2) 0) := by
  rcases le_total ((v - τ) / 2) 0 with c | c
  · rw [max_eq_right c]
    exact ⟨⟨le_rfl, fun y hy => by nlinarith [mul_nonneg hy (by linarith : 0 ≤ τ - v)]⟩,
      fun w hw => hw.1⟩
  · rw [max_eq_left c]
    refine ⟨⟨c, fun y _ => by nlinarith [sq_nonneg (y - (v - τ) / 2)]⟩, fun w hw => ?_⟩
    have := hw.2 _ c
    have h2 : (w - (v - τ) / 2) ^ 2 ≤ 0 := by nlinarith
    nlinarith [pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h2 (sq_nonneg _))]

/-- **prop:wid_ident (i)**, only entry recorded: `e i` says whether there was entry at `τ i`. -/
theorem ident_entry {ι : Type*} (τ : ι → ℝ) (e : ι → Prop) :
    {v | 0 < v ∧ ∃ G, Adm G v ∧ ∀ i, ∃ x, IsTrade G (τ i) x ∧ (0 < x ↔ e i)} =
      {v | 0 < v ∧ ∀ i, (e i → τ i < v) ∧ (¬ e i → v ≤ τ i)} := by
  ext v
  constructor
  · rintro ⟨hv, G, hG, h⟩
    refine ⟨hv, fun i => ?_⟩
    obtain ⟨x, h1, h2⟩ := h i
    have h3 := entry_iff hG h1
    exact ⟨fun he => h3.1 (h2.2 he), fun he => not_lt.1 fun hc => he (h2.1 (h3.2 hc))⟩
  · rintro ⟨hv, h⟩
    refine ⟨hv, _, quad_adm v, fun i => ⟨_, quad_trade v (τ i), ?_⟩⟩
    rw [entry_iff (quad_adm v) (quad_trade v (τ i))]
    exact ⟨fun h1 => by_contra fun h2 => absurd ((h i).2 h2) (not_le.2 h1), (h i).1⟩

/-- The set above is `(L, U]`: `L` the largest rate with entry (`0` if none), `U` the least without
(`∞` if none). -/
theorem ident_interval {ι : Type*} (τ : ι → ℝ) (e : ι → Prop) {L : ℝ}
    (hL : IsGreatest (insert 0 {t | ∃ i, e i ∧ τ i = t}) L) :
    (∀ U, IsLeast {t | ∃ i, ¬ e i ∧ τ i = t} U →
      {v | 0 < v ∧ ∀ i, (e i → τ i < v) ∧ (¬ e i → v ≤ τ i)} = Ioc L U) ∧
    ((∀ i, e i) → {v | 0 < v ∧ ∀ i, (e i → τ i < v) ∧ (¬ e i → v ≤ τ i)} = Ioi L) := by
  have low : ∀ v, (0 < v ∧ ∀ i, e i → τ i < v) ↔ L < v := fun v => by
    constructor
    · rintro ⟨h1, h2⟩
      rcases hL.1 with h | ⟨i, h, h'⟩
      · rw [h]; exact h1
      · rw [← h']; exact h2 i h
    · intro h
      exact ⟨(hL.2 (mem_insert _ _)).trans_lt h,
        fun i hi => (hL.2 (mem_insert_of_mem _ ⟨i, hi, rfl⟩)).trans_lt h⟩
  constructor
  · intro U hU
    ext v
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi, hi'⟩ := hU.1
      exact ⟨(low v).1 ⟨h1, fun i => (h2 i).1⟩, hi' ▸ (h2 i).2 hi⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4⟩ := (low v).2 h1
      exact ⟨h3, fun i => ⟨h4 i, fun hi => h2.trans (hU.2 ⟨i, hi, rfl⟩)⟩⟩
  · intro hall
    ext v
    constructor
    · rintro ⟨h1, h2⟩; exact (low v).1 ⟨h1, fun i => (h2 i).1⟩
    · intro h1
      obtain ⟨h3, h4⟩ := (low v).2 h1
      exact ⟨h3, fun i => ⟨h4 i, fun hi => absurd (hall i) hi⟩⟩

/-- `G` has marginal profit `γ`, continuous and strictly decreasing on `[0, ∞)`. -/
structure Smooth (G γ : ℝ → ℝ) : Prop where
  zero : G 0 = 0
  cont : ContinuousOn γ (Ici 0)
  anti : StrictAntiOn γ (Ici 0)
  deriv0 : HasDerivWithinAt G (γ 0) (Ici 0) 0
  deriv : ∀ x, 0 < x → HasDerivAt G (γ x) x

/-- At a positive size the first-order condition is exact. -/
theorem trade_iff {G γ : ℝ → ℝ} (h : Smooth G γ) {τ x : ℝ} (hx : 0 < x) :
    IsTrade G τ x ↔ γ x = τ := by
  have hd : ∀ y, 0 < y → HasDerivAt (fun y => G y - τ * y) (γ y - τ) y := fun y hy => by
    have := (h.deriv y hy).sub ((hasDerivAt_id y).const_mul τ)
    rw [mul_one] at this
    exact this
  constructor
  · intro ht
    have hm : IsLocalMax (fun y => G y - τ * y) x := by
      filter_upwards [lt_mem_nhds hx] with y hy using ht.1.2 y hy.le
    linarith [hm.hasDerivAt_eq_zero (hd x hx)]
  · intro e
    have hc : ContinuousOn (fun y => G y - τ * y) (Ici 0) := by
      refine ContinuousOn.sub (fun y hy => ?_) (by fun_prop)
      rcases (mem_Ici.1 hy).eq_or_lt with e0 | hy'
      · rw [← e0]; exact h.deriv0.continuousWithinAt
      · exact (h.deriv y hy').continuousAt.continuousWithinAt
    have up : StrictMonoOn (fun y => G y - τ * y) (Icc 0 x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) (hc.mono Icc_subset_Ici_self) fun y hy => ?_
      rw [interior_Icc] at hy
      rw [(hd y hy.1).deriv]
      linarith [h.anti (mem_Ici.2 hy.1.le) (mem_Ici.2 hx.le) hy.2]
    have down : StrictAntiOn (fun y => G y - τ * y) (Ici x) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici x) (hc.mono (Ici_subset_Ici.2 hx.le)) fun y hy => ?_
      rw [interior_Ici] at hy
      have hy' : x < y := hy
      rw [(hd y (hx.trans hy')).deriv]
      linarith [h.anti (mem_Ici.2 hx.le) (mem_Ici.2 (hx.trans hy').le) hy']
    refine ⟨⟨hx.le, fun y hy => ?_⟩, fun w hw => ?_⟩
    · rcases le_total y x with c | c
      · exact up.monotoneOn ⟨hy, c⟩ ⟨hx.le, le_rfl⟩ c
      · exact down.antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 c) c
    · by_contra hlt
      push Not at hlt
      exact absurd (hw.2 x hx.le) (not_le.2 (up ⟨hw.1, hlt.le⟩ ⟨hx.le, le_rfl⟩ hlt))

/-- Every continuous strictly decreasing `γ` is the marginal profit of some `G`. -/
lemma smooth_of {γ : ℝ → ℝ} (hc : Continuous γ) (ha : StrictAntiOn γ (Ici 0)) :
    Smooth (fun y => ∫ t in (0 : ℝ)..y, γ t) γ where
  zero := by simp
  cont := hc.continuousOn
  anti := ha
  deriv0 := (hc.integral_hasStrictDerivAt 0 0).hasDerivAt.hasDerivWithinAt
  deriv := fun x _ => (hc.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- `v̂`, the value at zero of the line through `(x₁, τ₁)` and `(x₂, τ₂)`. -/
noncomputable def vhat (τ1 τ2 x1 x2 : ℝ) : ℝ := τ2 + x2 * (τ2 - τ1) / (x1 - x2)

lemma vhat_chord {τ1 τ2 x1 x2 : ℝ} (h1 : 0 < x1) (h12 : x2 < x1) :
    τ2 = (1 - x2 / x1) * vhat τ1 τ2 x1 x2 + x2 / x1 * τ1 := by
  have : x1 - x2 ≠ 0 := by linarith
  unfold vhat; field_simp; ring

/-- **prop:wid_ident (ii)**, concave marginal profit: `v` is any number in `(τ₂, v̂]`, no other. -/
theorem ident_concave {τ1 τ2 x1 x2 : ℝ} (h2 : 0 < x2) (h12 : x2 < x1) (hτ : τ1 < τ2) :
    {v | ∃ G γ, Smooth G γ ∧ ConcaveOn ℝ (Ici 0) γ ∧ γ 0 = v ∧ IsTrade G τ1 x1 ∧ IsTrade G τ2 x2} =
      Ioc τ2 (vhat τ1 τ2 x1 x2) := by
  have h1 : 0 < x1 := h2.trans h12
  have ht0 : 0 < x2 / x1 := by positivity
  have ht1 : 0 < 1 - x2 / x1 := by rw [sub_pos, div_lt_one h1]; exact h12
  ext v
  constructor
  · rintro ⟨G, γ, hS, hcv, rfl, a, b⟩
    rw [trade_iff hS h1] at a
    rw [trade_iff hS h2] at b
    refine ⟨b ▸ hS.anti (mem_Ici.2 le_rfl) (mem_Ici.2 h2.le) h2, ?_⟩
    have := hcv.2 (mem_Ici.2 le_rfl) (mem_Ici.2 h1.le) ht1.le ht0.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at this
    rw [div_mul_cancel₀ _ h1.ne', a, b] at this
    have e := vhat_chord (τ1 := τ1) (τ2 := τ2) h1 h12
    have h3 : (1 - x2 / x1) * γ 0 ≤ (1 - x2 / x1) * vhat τ1 τ2 x1 x2 := by linarith
    exact le_of_mul_le_mul_left h3 ht1
  · rintro ⟨hv1, hv2⟩
    set k := (τ2 - τ1) / (x1 - x2) with hk
    set l := (v - τ2) / x2 with hl
    have hk0 : 0 < k := div_pos (by linarith) (by linarith)
    have hl0 : 0 < l := div_pos (by linarith) h2
    have hvk : vhat τ1 τ2 x1 x2 = τ2 + k * x2 := by rw [vhat, hk]; ring
    have hlk : l ≤ k := by rw [hl, div_le_iff₀ h2]; linarith
    have hlx : l * x2 = v - τ2 := by rw [hl]; field_simp
    have hkx : k * (x1 - x2) = τ2 - τ1 := by
      rw [hk]; exact div_mul_cancel₀ _ (by linarith)
    let γ : ℝ → ℝ := fun y => min (v - l * y) (τ2 - k * (y - x2))
    have hc : Continuous γ := by fun_prop
    have ha : StrictAnti γ := fun a b hab =>
      min_lt_min (by nlinarith) (by nlinarith)
    have hS := smooth_of hc (ha.strictAntiOn _)
    refine ⟨_, γ, hS, ?_, ?_, (trade_iff hS h1).2 ?_, (trade_iff hS h2).2 ?_⟩
    · have c1 : ConcaveOn ℝ (Ici 0) fun y : ℝ => v - l * y :=
        ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => by
          simp only [smul_eq_mul]; apply le_of_eq; linear_combination v * hab⟩
      have c2 : ConcaveOn ℝ (Ici 0) fun y : ℝ => τ2 - k * (y - x2) :=
        ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => by
          simp only [smul_eq_mul]; apply le_of_eq; linear_combination (τ2 + k * x2) * hab⟩
      exact c1.inf c2
    · show min (v - l * 0) (τ2 - k * (0 - x2)) = v
      rw [min_eq_left (by linarith)]; ring
    · show min (v - l * x1) (τ2 - k * (x1 - x2)) = τ1
      rw [hkx, min_eq_right]
      · ring
      · have : l * (x1 - x2) ≤ k * (x1 - x2) := mul_le_mul_of_nonneg_right hlk (by linarith)
        nlinarith
    · show min (v - l * x2) (τ2 - k * (x2 - x2)) = τ2
      rw [hlx]; simp

/-- **prop:wid_ident (ii)**, convex marginal profit: `v ≥ v̂`. -/
theorem ident_convex {G γ : ℝ → ℝ} {τ1 τ2 x1 x2 : ℝ} (h2 : 0 < x2) (h12 : x2 < x1)
    (hS : Smooth G γ) (hcv : ConvexOn ℝ (Ici 0) γ) (a : IsTrade G τ1 x1) (b : IsTrade G τ2 x2) :
    vhat τ1 τ2 x1 x2 ≤ γ 0 := by
  have h1 : 0 < x1 := h2.trans h12
  have ht0 : 0 < x2 / x1 := by positivity
  have ht1 : 0 < 1 - x2 / x1 := by rw [sub_pos, div_lt_one h1]; exact h12
  rw [trade_iff hS h1] at a
  rw [trade_iff hS h2] at b
  have := hcv.2 (mem_Ici.2 le_rfl) (mem_Ici.2 h1.le) ht1.le ht0.le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add] at this
  rw [div_mul_cancel₀ _ h1.ne', a, b] at this
  have e := vhat_chord (τ1 := τ1) (τ2 := τ2) h1 h12
  exact le_of_mul_le_mul_left (by linarith :
    (1 - x2 / x1) * vhat τ1 τ2 x1 x2 ≤ (1 - x2 / x1) * γ 0) ht1

/-- **prop:wid_ident (ii)**, quadratic friction: `v = v̂`. -/
theorem ident_quadratic {G : ℝ → ℝ} {v c τ1 τ2 x1 x2 : ℝ} (h2 : 0 < x2) (h12 : x2 < x1)
    (hS : Smooth G fun y => v - c * y) (a : IsTrade G τ1 x1) (b : IsTrade G τ2 x2) :
    v = vhat τ1 τ2 x1 x2 := by
  rw [trade_iff hS (h2.trans h12)] at a
  rw [trade_iff hS h2] at b
  have : x1 - x2 ≠ 0 := by linarith
  unfold vhat
  field_simp
  rw [← a, ← b]; ring

/-- Marginal friction `c x^p`: `v - c x^p` is concave for `p ≥ 1` and convex for `0 ≤ p ≤ 1`. -/
theorem power_friction {v c p : ℝ} (hc : 0 ≤ c) :
    (1 ≤ p → ConcaveOn ℝ (Ici 0) fun x : ℝ => v - c * x ^ p) ∧
      (0 ≤ p → p ≤ 1 → ConvexOn ℝ (Ici 0) fun x : ℝ => v - c * x ^ p) := by
  constructor
  · intro hp
    have := (concaveOn_const v (convex_Ici (0 : ℝ))).sub ((convexOn_rpow hp).smul hc)
    exact this
  · intro h0 h1
    have := (convexOn_const v (convex_Ici (0 : ℝ))).sub ((Real.concaveOn_rpow h0 h1).smul hc)
    exact this

end V77EntryCost

#print axioms V77EntryCost.level_iff
#print axioms V77EntryCost.level_iSup
#print axioms V77EntryCost.least_fee
#print axioms V77EntryCost.least_fee_no_kink
#print axioms V77EntryCost.level_zero_convex
#print axioms V77EntryCost.unique_median_iff
#print axioms V77EntryCost.netF_iff
#print axioms V77EntryCost.netF_fails
#print axioms V77EntryCost.ident_sizes
#print axioms V77EntryCost.ident_entry
#print axioms V77EntryCost.ident_interval
#print axioms V77EntryCost.ident_concave
#print axioms V77EntryCost.ident_convex
#print axioms V77EntryCost.ident_quadratic
#print axioms V77EntryCost.power_friction
