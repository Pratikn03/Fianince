import Proofs.Formal.V77_BillingUnits
import Proofs.Formal.V77_LeastKink

/-!
# thm:duality_bahadur (i), intrinsic half-spread kinks

`κ` is the sleeve's own convex trading cost, `κ 0 = 0`, with slopes `c₊ = κ'₊(0)`, `c₋ = -κ'₋(0)`.

* `separate_margin` — separate execution, gross fee: kinks add linearly.
* `spread_locks_iff` — under `(R_∞)` the class is locked iff `τ'₊(0) ≥ ḡ-c₊` and `-τ'₋(0) ≥ ḡ-c₋`.
* `spread_least_fee`, `spread_least_fee_locks` — the least locking fee is
  `(ḡ-c₊)₊u₊ + (ḡ-c₋)₊u₋`.
* `crossing_margin`, `crossing_spread` — internal crossing against `u₀`: the kink part of the cost is
  carried only by the event `u₀ = 0`, i.e. by the share `p_atom` for spread twins, and vanishes when
  `p_atom = 0`, leaving `E[κ'(u₀)s]`.

`(R_∞)` is stated for the class itself: for each sign and each `ε > 0` there is a twin with
wrong-sign share of `E|s|` at most `ε` and normalized profit at least `ḡ - ε`.
-/

open MeasureTheory Filter Topology Set V77BillingUnits V77BangBang MFNettingAtom
open MFSmoothClarke (lim0 marginalFee tendsto_convex_fee_quotient integral_pos_add_neg)

namespace V77Intrinsic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- An admissible twin: signal and gross marginal profit, `|g| ≤ ḡ E|s|`. -/
structure Adm (P : Measure Ω) (gbar : ℝ) (s : Ω → ℝ) (g : ℝ) : Prop where
  int : Integrable s P
  pos : 0 < ∫ ω, |s ω| ∂P
  bound : |g| ≤ gbar * ∫ ω, |s ω| ∂P

/-- Slopes of the sum of two convex costs add. -/
lemma slope_add {τ κ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) (hκ : ConvexOn ℝ univ κ) :
    derivWithin (fun x => τ x + κ x) (Ioi 0) 0 = derivWithin τ (Ioi 0) 0 + derivWithin κ (Ioi 0) 0 ∧
    derivWithin (fun x => τ x + κ x) (Iio 0) 0 =
      derivWithin τ (Iio 0) 0 + derivWithin κ (Iio 0) 0 :=
  ⟨((hτ.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)).add
      (hκ.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))).derivWithin (uniqueDiffWithinAt_Ioi _),
    ((hτ.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)).add
      (hκ.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp))).derivWithin (uniqueDiffWithinAt_Iio _)⟩

/-- **Separate execution.**  The marginal cost at zero exposure of the fee plus the intrinsic cost is
`E[(τ'₊+c₊) s₊ + (-τ'₋+c₋) s₋]`. -/
theorem separate_margin {τ κ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) (hκ : ConvexOn ℝ univ κ)
    (h0 : τ 0 = 0) (k0 : κ 0 = 0) {s : Ω → ℝ} (hs : Integrable s P) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hint : Integrable (fun ω => τ (δ0 * s ω) + κ (δ0 * s ω)) P) :
    Tendsto (fun w => (∫ ω, (τ (w * s ω) + κ (w * s ω)) ∂P) / w) (𝓝[>] 0)
      (𝓝 ((derivWithin τ (Ioi 0) 0 + derivWithin κ (Ioi 0) 0) * ∫ ω, max (s ω) 0 ∂P +
        (-derivWithin τ (Iio 0) 0 + -derivWithin κ (Iio 0) 0) * ∫ ω, max (-s ω) 0 ∂P)) := by
  have h := tendsto_convex_fee_quotient (τ := fun x => τ x + κ x) (hτ.add hκ) (by simp [h0, k0])
    hs hδ0 hint
  unfold marginalFee at h
  rw [(slope_add hτ hκ).1, (slope_add hτ hκ).2] at h
  convert h using 2; ring

/-- A twin is locked when its gross marginal profit does not exceed the marginal cost above, with
fee slopes `a, b` and intrinsic slopes `cp, cm`. -/
def LockedAt (P : Measure Ω) (a b cp cm : ℝ) (s : Ω → ℝ) (g : ℝ) : Prop :=
  g ≤ (a + cp) * ∫ ω, max (s ω) 0 ∂P + (b + cm) * ∫ ω, max (-s ω) 0 ∂P

/-- `(R_∞)` for a class `𝒞` of pairs `(s, g)`. -/
def RInf (P : Measure Ω) (gbar : ℝ) (𝒞 : Set ((Ω → ℝ) × ℝ)) : Prop :=
  ∀ ε > 0,
    (∃ x ∈ 𝒞, ∫ ω, max (-x.1 ω) 0 ∂P ≤ ε * ∫ ω, |x.1 ω| ∂P ∧ (gbar - ε) * ∫ ω, |x.1 ω| ∂P ≤ x.2) ∧
    (∃ x ∈ 𝒞, ∫ ω, max (x.1 ω) 0 ∂P ≤ ε * ∫ ω, |x.1 ω| ∂P ∧ (gbar - ε) * ∫ ω, |x.1 ω| ∂P ≤ x.2)

omit [IsProbabilityMeasure P] in
lemma limit_step {gbar A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ε > 0, gbar - ε ≤ A + ε * (|A| + B)) : gbar ≤ A := by
  by_contra hc
  push Not at hc
  have hp : 0 < 1 + |A| + B := by positivity
  have := h ((gbar - A) / (2 * (1 + |A| + B))) (by
    have : 0 < gbar - A := by linarith
    positivity)
  have e : (gbar - A) / (2 * (1 + |A| + B)) * (1 + |A| + B) = (gbar - A) / 2 := by field_simp
  nlinarith

/-- **Least locking fee, slope form.**  Under `(R_∞)` a fee with slopes `a, b ≥ 0` locks the whole
class iff `a ≥ ḡ - c₊` and `b ≥ ḡ - c₋`. -/
theorem spread_locks_iff {gbar a b cp cm : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hcp : 0 ≤ cp)
    (hcm : 0 ≤ cm) {𝒞 : Set ((Ω → ℝ) × ℝ)} (hC : ∀ x ∈ 𝒞, Adm P gbar x.1 x.2)
    (hR : RInf P gbar 𝒞) :
    (∀ x ∈ 𝒞, LockedAt P a b cp cm x.1 x.2) ↔ gbar - cp ≤ a ∧ gbar - cm ≤ b := by
  constructor
  · intro h
    constructor
    · refine (sub_le_iff_le_add).2 (limit_step (A := a + cp) (B := b + cm) (by linarith) ?_)
      intro ε hε
      obtain ⟨x, hx, h1, h2⟩ := (hR ε hε).1
      have hl : x.2 ≤ _ := h x hx
      have hs := integral_pos_add_neg (hC x hx).int
      have hp := (hC x hx).pos
      set M := ∫ ω, |x.1 ω| ∂P
      set p := ∫ ω, max (x.1 ω) 0 ∂P
      set n := ∫ ω, max (-x.1 ω) 0 ∂P
      have hn : 0 ≤ n := integral_nonneg fun _ => le_max_right _ _
      rw [abs_of_nonneg (by linarith : 0 ≤ a + cp)]
      refine le_of_mul_le_mul_right (a := M) ?_ hp
      calc (gbar - ε) * M ≤ (a + cp) * p + (b + cm) * n := h2.trans hl
        _ ≤ (a + cp) * M + (b + cm) * (ε * M) := by
            gcongr; linarith
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hε.le (by linarith : 0 ≤ a + cp)) hp.le]
    · refine (sub_le_iff_le_add).2 (limit_step (A := b + cm) (B := a + cp) (by linarith) ?_)
      intro ε hε
      obtain ⟨x, hx, h1, h2⟩ := (hR ε hε).2
      have hl : x.2 ≤ _ := h x hx
      have hs := integral_pos_add_neg (hC x hx).int
      have hp := (hC x hx).pos
      set M := ∫ ω, |x.1 ω| ∂P
      set p := ∫ ω, max (x.1 ω) 0 ∂P
      set n := ∫ ω, max (-x.1 ω) 0 ∂P
      have hn : 0 ≤ p := integral_nonneg fun _ => le_max_right _ _
      rw [abs_of_nonneg (by linarith : 0 ≤ b + cm)]
      refine le_of_mul_le_mul_right (a := M) ?_ hp
      calc (gbar - ε) * M ≤ (a + cp) * p + (b + cm) * n := h2.trans hl
        _ ≤ (a + cp) * (ε * M) + (b + cm) * M := by
            gcongr; linarith
        _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hε.le (by linarith : 0 ≤ b + cm)) hp.le]
  · rintro ⟨h1, h2⟩ x hx
    have hs := integral_pos_add_neg (hC x hx).int
    have hp : 0 ≤ ∫ ω, max (x.1 ω) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
    have hn : 0 ≤ ∫ ω, max (-x.1 ω) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
    refine ((le_abs_self _).trans (hC x hx).bound).trans ?_
    rw [← hs, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hp)
      (mul_le_mul_of_nonneg_right (by linarith) hn)

/-- The candidate least fee. -/
noncomputable def least (gbar cp cm u : ℝ) : ℝ :=
  max (gbar - cp) 0 * max u 0 + max (gbar - cm) 0 * max (-u) 0

/-- **Least locking fee, pointwise.**  Every convex nonnegative fee with `τ 0 = 0` that locks the
class lies above `(ḡ-c₊)₊u₊ + (ḡ-c₋)₊u₋`. -/
theorem spread_least_fee {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) (hnn : ∀ x, 0 ≤ τ x) (h0 : τ 0 = 0)
    {gbar cp cm : ℝ} (hcp : 0 ≤ cp) (hcm : 0 ≤ cm) {𝒞 : Set ((Ω → ℝ) × ℝ)}
    (hC : ∀ x ∈ 𝒞, Adm P gbar x.1 x.2) (hR : RInf P gbar 𝒞)
    (hlock : ∀ x ∈ 𝒞, LockedAt P (derivWithin τ (Ioi 0) 0) (-derivWithin τ (Iio 0) 0) cp cm x.1 x.2)
    (u : ℝ) : least gbar cp cm u ≤ τ u := by
  have hr : HasDerivWithinAt τ (derivWithin τ (Ioi 0) 0) (Ioi 0) 0 :=
    hτ.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  have hl : HasDerivWithinAt τ (derivWithin τ (Iio 0) 0) (Iio 0) 0 :=
    hτ.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)
  have ha : 0 ≤ derivWithin τ (Ioi 0) 0 := by
    refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope' (by simp) |>.1 hr) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field, h0, sub_zero, sub_zero]
    exact div_nonneg (hnn x) (le_of_lt hx)
  have hb : 0 ≤ -derivWithin τ (Iio 0) 0 := by
    rw [neg_nonneg]
    refine le_of_tendsto (hasDerivWithinAt_iff_tendsto_slope' (by simp) |>.1 hl) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field, h0, sub_zero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hnn x) (le_of_lt hx)
  obtain ⟨h1, h2⟩ := (spread_locks_iff ha hb hcp hcm hC hR).1 hlock
  unfold least
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [max_eq_right hu.le, max_eq_left (by linarith : 0 ≤ -u), mul_zero, zero_add]
    have := V77LeastKink.left_line hτ h0 hu
    nlinarith [mul_le_mul_of_nonneg_right (max_le h2 hb) (neg_nonneg.2 hu.le)]
  · simp [h0]
  · rw [max_eq_left hu.le, max_eq_right (by linarith : -u ≤ 0), mul_zero, add_zero]
    have := V77LeastKink.right_line hτ h0 hu
    nlinarith [mul_le_mul_of_nonneg_right (max_le h1 ha) hu.le]

/-- That fee is convex, nonnegative, zero at zero, has slopes `(ḡ-c₊)₊`, `(ḡ-c₋)₊`, and locks. -/
theorem spread_least_fee_locks {gbar cp cm : ℝ} (hcp : 0 ≤ cp) (hcm : 0 ≤ cm)
    {𝒞 : Set ((Ω → ℝ) × ℝ)} (hC : ∀ x ∈ 𝒞, Adm P gbar x.1 x.2) :
    ConvexOn ℝ univ (least gbar cp cm) ∧ (∀ u, 0 ≤ least gbar cp cm u) ∧ least gbar cp cm 0 = 0 ∧
      derivWithin (least gbar cp cm) (Ioi 0) 0 = max (gbar - cp) 0 ∧
      -derivWithin (least gbar cp cm) (Iio 0) 0 = max (gbar - cm) 0 ∧
      ∀ x ∈ 𝒞, LockedAt P (derivWithin (least gbar cp cm) (Ioi 0) 0)
        (-derivWithin (least gbar cp cm) (Iio 0) 0) cp cm x.1 x.2 := by
  have d1 : derivWithin (least gbar cp cm) (Ioi 0) 0 = max (gbar - cp) 0 := by
    have h := ((hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).const_mul (max (gbar - cp) 0)).congr
      (f₁ := least gbar cp cm) (fun x hx => by
        have hx : (0 : ℝ) < x := hx
        unfold least
        rw [max_eq_left hx.le, max_eq_right (by linarith : -x ≤ 0), mul_zero, add_zero]; rfl)
      (by simp [least])
    rw [mul_one] at h
    exact h.derivWithin (uniqueDiffWithinAt_Ioi _)
  have d2 : -derivWithin (least gbar cp cm) (Iio 0) 0 = max (gbar - cm) 0 := by
    have h := ((hasDerivWithinAt_id (0 : ℝ) (Iio 0)).const_mul (-max (gbar - cm) 0)).congr
      (f₁ := least gbar cp cm) (fun x hx => by
        have hx : x < (0 : ℝ) := hx
        unfold least
        rw [max_eq_right hx.le, max_eq_left (by linarith : 0 ≤ -x), mul_zero, zero_add]
        show _ = -_ * x; ring)
      (by simp [least])
    rw [mul_one] at h
    rw [h.derivWithin (uniqueDiffWithinAt_Iio _), neg_neg]
  refine ⟨?_, fun u => by unfold least; positivity, by simp [least], d1, d2, ?_⟩
  · have c1 : ConvexOn ℝ univ fun u : ℝ => max u 0 :=
      (convexOn_id convex_univ).sup (convexOn_const (0 : ℝ) convex_univ)
    have c2 : ConvexOn ℝ univ fun u : ℝ => max (-u) 0 :=
      ((concaveOn_id convex_univ).neg).sup (convexOn_const (0 : ℝ) convex_univ)
    exact (c1.smul (le_max_right (gbar - cp) 0)).add (c2.smul (le_max_right (gbar - cm) 0))
  · intro x hx
    rw [d1, d2]
    have hs := integral_pos_add_neg (hC x hx).int
    have hp : 0 ≤ ∫ ω, max (x.1 ω) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
    have hn : 0 ≤ ∫ ω, max (-x.1 ω) 0 ∂P := integral_nonneg fun _ => le_max_right _ _
    refine ((le_abs_self _).trans (hC x hx).bound).trans ?_
    rw [← hs, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (by linarith [le_max_left (gbar - cp) 0]) hp)
      (mul_le_mul_of_nonneg_right (by linarith [le_max_left (gbar - cm) 0]) hn)

/-! ## Internal crossing -/

/-- **Internal crossing.**  If the desk's own cost `κ` applies to `u₀ + w s`, with `κ`
differentiable at `u₀` a.s. on `{u₀ ≠ 0}`, the marginal cost at `w = 0` is
`E[κ'(u₀) s; u₀ ≠ 0] + E[c₊ s₊ + c₋ s₋; u₀ = 0]`.  No independence is assumed. -/
theorem crossing_margin {κ : ℝ → ℝ} (hκ : ConvexOn ℝ univ κ) (k0 : κ 0 = 0) {u0 s : Ω → ℝ}
    (hum : Measurable u0) (hsm : Measurable s)
    (hd : ∀ᵐ ω ∂P, u0 ω ≠ 0 → DifferentiableAt ℝ κ (u0 ω))
    (hu : Integrable (fun ω => κ (u0 ω)) P) (hs : Integrable s P) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hp : Integrable (fun ω => κ (u0 ω + δ0 * s ω)) P)
    (hm : Integrable (fun ω => κ (u0 ω - δ0 * s ω)) P) :
    HasDerivWithinAt (mergeFee P u0 κ s)
      ((∫ ω in {ω | u0 ω ≠ 0}, deriv κ (u0 ω) * s ω ∂P) +
        ∫ ω in {ω | u0 ω = 0}, (derivWithin κ (Ioi 0) 0 * max (s ω) 0 -
          derivWithin κ (Iio 0) 0 * max (-s ω) 0) ∂P) (Ioi 0) 0 := by
  classical
  have hcont : Continuous κ := continuousOn_univ.mp (hκ.continuousOn isOpen_univ)
  have hE : MeasurableSet {ω | u0 ω = 0} := hum (measurableSet_singleton 0)
  set L : Ω → ℝ := fun ω => if u0 ω = 0 then derivWithin κ (Ioi 0) 0 * max (s ω) 0 -
    derivWithin κ (Iio 0) 0 * max (-s ω) 0 else deriv κ (u0 ω) * s ω
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun w => dq κ (u0 ω) (s ω) w) (𝓝[>] 0) (𝓝 (L ω)) := by
    filter_upwards [hd] with ω hω
    by_cases h : u0 ω = 0
    · simp only [L, h, if_true]
      have h1 := tendsto_convex_fee_quotient (P := Measure.dirac ω) (s := fun _ => s ω) hκ k0
        (integrable_const _) one_pos (integrable_const _)
      unfold marginalFee at h1
      simp only [integral_const, probReal_univ, one_smul] at h1
      refine h1.congr fun w => ?_
      unfold dq; rw [zero_add, k0, sub_zero, div_eq_inv_mul]
    · simp only [L, h, if_false]
      have h1 : HasDerivAt (fun w : ℝ => u0 ω + w * s ω) (s ω) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (s ω)).const_add (u0 ω)
      have h2 : HasDerivAt κ (deriv κ (u0 ω)) (u0 ω + 0 * s ω) := by simpa using (hω h).hasDerivAt
      have h3 := (h2.comp (0 : ℝ) h1).tendsto_slope_zero_right
      simpa [dq, Function.comp_def] using h3
  set b : Ω → ℝ := fun ω => |dq κ (u0 ω) (s ω) δ0| + |dq κ (u0 ω) (s ω) (-δ0)|
  have hbi : Integrable b P := by
    refine Integrable.add ?_ ?_
    · exact ((hp.sub hu).const_mul δ0⁻¹).abs
    · have : Integrable (fun ω => κ (u0 ω + -δ0 * s ω)) P :=
        hm.congr (Eventually.of_forall fun ω => by
          show κ (u0 ω - δ0 * s ω) = κ (u0 ω + -δ0 * s ω)
          congr 1; ring)
      exact ((this.sub hu).const_mul (-δ0)⁻¹).abs
  have hbd : ∀ w ∈ Ioc (0 : ℝ) δ0, ∀ ω, |dq κ (u0 ω) (s ω) w| ≤ b ω := fun w hw ω =>
    dq_bounds hκ (u0 ω) (s ω) hδ0 hw.1.ne' ⟨by linarith [hw.1], hw.2⟩
  have hLm : Measurable L := Measurable.ite hE
    (((hsm.max measurable_const).const_mul _).sub ((hsm.neg.max measurable_const).const_mul _))
    (((measurable_deriv κ).comp hum).mul hsm)
  have hLi : Integrable L P := by
    refine Integrable.mono' hbi hLm.aestronglyMeasurable ?_
    filter_upwards [hlim] with ω hω
    refine le_of_tendsto hω.abs ?_
    filter_upwards [Ioc_mem_nhdsGT hδ0] with w hw using hbd w hw ω
  have hval : (∫ ω in {ω | u0 ω ≠ 0}, deriv κ (u0 ω) * s ω ∂P) +
      ∫ ω in {ω | u0 ω = 0}, (derivWithin κ (Ioi 0) 0 * max (s ω) 0 -
        derivWithin κ (Iio 0) 0 * max (-s ω) 0) ∂P = ∫ ω, L ω ∂P := by
    rw [← integral_add_compl hE hLi, add_comm]
    congr 1
    · exact setIntegral_congr_fun hE fun ω hω => by
        have : u0 ω = 0 := hω
        simp only [L, this, if_true]
    · exact setIntegral_congr_fun hE.compl fun ω hω => by
        have : u0 ω ≠ 0 := hω
        simp only [L, this, if_false]
  rw [hval]
  refine deriv_of_tendsto (by simp [mergeFee]) ?_
  have e : (fun w => mergeFee P u0 κ s w / w) = fun w => ∫ ω, dq κ (u0 ω) (s ω) w ∂P := by
    funext w; unfold mergeFee dq; rw [integral_const_mul]; ring
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hbi hlim
  · refine Eventually.of_forall fun w => ?_
    exact (((hcont.measurable.comp (hum.add (hsm.const_mul w))).sub
      (hcont.measurable.comp hum)).const_mul w⁻¹).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT hδ0] with w hw
    exact Eventually.of_forall fun ω => hbd w hw ω

/-- **Share `p_atom` for spread twins.**  For a symmetric half-spread, `c₊ = c₋ = c`, and a twin with
`E[|s|; u₀=0] = p_atom E|s|` (the condition `E[|s| | u₀=0] = E|s|`), the kink part of the crossing
cost is `p_atom` times the stand-alone deadband `c E|s|`; it is zero when `p_atom = 0`. -/
theorem crossing_spread {κ : ℝ → ℝ} {c : ℝ} (hcp : derivWithin κ (Ioi 0) 0 = c)
    (hcm : derivWithin κ (Iio 0) 0 = -c) {u0 s : Ω → ℝ}
    (hspread : ∫ ω in {ω | u0 ω = 0}, |s ω| ∂P = P.real {ω | u0 ω = 0} * ∫ ω, |s ω| ∂P) :
    ∫ ω in {ω | u0 ω = 0}, (derivWithin κ (Ioi 0) 0 * max (s ω) 0 -
        derivWithin κ (Iio 0) 0 * max (-s ω) 0) ∂P =
      P.real {ω | u0 ω = 0} * (c * ∫ ω, |s ω| ∂P) := by
  have : ∀ ω, derivWithin κ (Ioi 0) 0 * max (s ω) 0 - derivWithin κ (Iio 0) 0 * max (-s ω) 0 =
      c * |s ω| := fun ω => by
    rw [hcp, hcm]
    rcases le_total 0 (s ω) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  simp only [this]
  rw [integral_const_mul, hspread]; ring

end V77Intrinsic
