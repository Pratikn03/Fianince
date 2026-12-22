import Mathlib
import Proofs.Formal.V77_GaussianNetting

/-!
# Supplement S11: two limits of the lock

* prop:wid_feedback: `Entrant` is the market with one entrant in its own stationary law.
  `profit_eq`, `traded_eq`, `net_eq` compute its profit; `marginal_iff`, `no_size_iff`,
  `second_larger_iff`, `reverse_never_pays` are the four claims; `gamma_at_star`, `number_margin`,
  `number_all_sizes`, `universal_kink` the numbers after it.
* prop:wid_surcharge: `surcharge_iff` (any inner-product space), `price_taking_iff`,
  `surcharge_suff` (in `L²`, with `ω`), `no_active_flow`.
* The four-state example: `ex_*`.
* rem:wid_compete: `nash_unique`, `nash_no_entry_iff`, `nash_kink_locks`.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace V77FeedbackCoord

/-! ## prop:wid_feedback -/

/-- Profit per unit traded before the fee, as a function of `A = a - λ w`. -/
noncomputable def γ (σ A : ℝ) : ℝ := σ * √(Real.pi / 2) * (A * √((1 - A) / (1 + A)))

/-- One entrant trades `q = -w X` (`w` of either sign), where `X` is last period's pricing error.
`ε, ε'` are this and next period's news, `D` the next increment of the fundamental.  `stat` says
that the law of the pricing error is stationary under the entrant's own trades. -/
structure Entrant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X ε ε' D : Ω → ℝ)
    (a l w σ : ℝ) (v : ℝ≥0) : Prop where
  σpos : 0 < σ
  mX : AEMeasurable X P
  mε : AEMeasurable ε P
  mε' : AEMeasurable ε' P
  lawX : P.map X = gaussianReal 0 v
  lawε : P.map ε = gaussianReal 0 (Real.toNNReal (σ ^ 2))
  lawε' : P.map ε' = gaussianReal 0 (Real.toNNReal (σ ^ 2))
  iε : IndepFun X ε P
  iε' : IndepFun X ε' P
  iD : IndepFun X D P
  Dint : Integrable D P
  Dmean : ∫ ω, D ω ∂P = 0
  stab : |a - l * w| < 1
  stat : P.map (fun ω => a * X ω + l * (-w * X ω) + ε ω) = P.map X

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X ε ε' D : Ω → ℝ} {a l w σ : ℝ} {v : ℝ≥0}

lemma gauss_mom {Y : Ω → ℝ} {u : ℝ≥0} (hm : AEMeasurable Y P) (h : P.map Y = gaussianReal 0 u) :
    MemLp Y 2 P ∧ ∫ ω, Y ω ∂P = 0 ∧ ∫ ω, Y ω ^ 2 ∂P = u := by
  have h1 : MemLp Y 2 P := by
    have := memLp_id_gaussianReal (μ := 0) (v := u) 2
    rw [← h] at this
    exact (memLp_map_measure_iff aestronglyMeasurable_id hm).1 (by simpa using this)
  have h2 : ∫ ω, Y ω ∂P = 0 := by
    have : ∫ x, x ∂(P.map Y) = 0 := by rw [h]; simp
    rwa [integral_map hm (by fun_prop)] at this
  refine ⟨h1, h2, ?_⟩
  have h3 : Var[fun x : ℝ => x; P.map Y] = u := by rw [h]; simp
  rw [variance_eq_sub (by rw [h]; exact memLp_id_gaussianReal (μ := 0) (v := u) 2)] at h3
  have h4 : ∫ x, x ∂(P.map Y) = 0 := by rw [h]; simp
  have h5 : ∫ x, x ^ 2 ∂(P.map Y) = u := by simpa [h4] using h3
  rwa [integral_map hm (by fun_prop)] at h5

lemma cross {Y Z : Ω → ℝ} (hY : MemLp Y 2 P) (h0 : ∫ ω, Y ω ∂P = 0) (hZ : Integrable Z P)
    (hi : IndepFun Y Z P) :
    Integrable (fun ω => Y ω * Z ω) P ∧ ∫ ω, Y ω * Z ω ∂P = 0 := by
  have hYi : Integrable Y P := hY.integrable (by norm_num)
  refine ⟨hi.integrable_mul hYi hZ, ?_⟩
  rw [hi.integral_fun_mul_eq_mul_integral hYi.aestronglyMeasurable hZ.aestronglyMeasurable, h0,
    zero_mul]

omit [IsProbabilityMeasure P] in
lemma iadd {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun ω => f ω + g ω) P ∧
      ∫ ω, (f ω + g ω) ∂P = ∫ ω, f ω ∂P + ∫ ω, g ω ∂P := ⟨hf.add hg, integral_add hf hg⟩

/-- The stationary variance is `σ²/(1-A²)`. -/
theorem var_eq (h : Entrant P X ε ε' D a l w σ v) : (v : ℝ) * (1 - (a - l * w) ^ 2) = σ ^ 2 := by
  obtain ⟨X2, X0, XX⟩ := gauss_mom h.mX h.lawX
  obtain ⟨E2, E0, EE⟩ := gauss_mom h.mε h.lawε
  obtain ⟨ci, c0⟩ := cross X2 X0 (E2.integrable (by norm_num)) h.iε
  have hm : AEMeasurable (fun ω => a * X ω + l * (-w * X ω) + ε ω) P :=
    ((h.mX.const_mul a).add ((h.mX.const_mul (-w)).const_mul l)).add h.mε
  obtain ⟨_, _, YY⟩ := gauss_mom hm (h.stat.trans h.lawX)
  have e : (fun ω => (a * X ω + l * (-w * X ω) + ε ω) ^ 2) = fun ω =>
      (a - l * w) ^ 2 * X ω ^ 2 + 2 * (a - l * w) * (X ω * ε ω) + ε ω ^ 2 := by ext ω; ring
  have i1 := X2.integrable_sq.const_mul ((a - l * w) ^ 2)
  have i2 := ci.const_mul (2 * (a - l * w))
  rw [e, (iadd (iadd i1 i2).1 E2.integrable_sq).2, (iadd i1 i2).2, integral_const_mul,
    integral_const_mul, XX, c0, EE, Real.coe_toNNReal _ (sq_nonneg σ)] at YY
  linarith

omit [IsProbabilityMeasure P] in
/-- Conversely the Gaussian law with that variance is stationary. -/
theorem stationary_law {A : ℝ} (hA : |A| < 1) (hmX : AEMeasurable X P)
    (hmε : AEMeasurable ε P) (hX : P.map X = gaussianReal 0 (Real.toNNReal (σ ^ 2 / (1 - A ^ 2))))
    (hε : P.map ε = gaussianReal 0 (Real.toNNReal (σ ^ 2))) (hi : IndepFun X ε P) :
    P.map (fun ω => A * X ω + ε ω) = P.map X := by
  have hA2 : 0 < 1 - A ^ 2 := by rw [abs_lt] at hA; nlinarith
  have h1 : P.map (fun ω => A * X ω) =
      gaussianReal (A * 0) (NNReal.mk (A ^ 2) (sq_nonneg A) *
        Real.toNNReal (σ ^ 2 / (1 - A ^ 2))) := by
    rw [← gaussianReal_map_const_mul, ← hX, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hmX]
    rfl
  have h2 : IndepFun (fun ω => A * X ω) ε P := hi.comp (measurable_const_mul A) measurable_id
  have h3 := (gaussianReal_add_gaussianReal_of_indepFun h2 ⟨hmX.const_mul A, h1⟩ ⟨hmε, hε⟩)
  have h4 : P.map (fun ω => A * X ω + ε ω) = P.map ((fun ω => A * X ω) + ε) := rfl
  rw [h4, h3, hX]
  congr 1
  · ring
  · ext
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (sq_nonneg σ)]
    show A ^ 2 * (σ ^ 2 / (1 - A ^ 2)) + σ ^ 2 = _
    field_simp; ring

/-- `E[q (p' - p)] = w A σ²/(1+A)`; `p' - p` is the increment of the fundamental plus that of the
pricing error, both errors computed with the entrant trading. -/
theorem profit_eq (h : Entrant P X ε ε' D a l w σ v) :
    ∫ ω, (-w * X ω) * (D ω +
      ((a * (a * X ω + l * (-w * X ω) + ε ω) + l * (-w * (a * X ω + l * (-w * X ω) + ε ω)) + ε' ω)
        - (a * X ω + l * (-w * X ω) + ε ω))) ∂P =
      w * (a - l * w) * σ ^ 2 / (1 + (a - l * w)) := by
  obtain ⟨X2, X0, XX⟩ := gauss_mom h.mX h.lawX
  obtain ⟨ci, c0⟩ := cross X2 X0 ((gauss_mom h.mε h.lawε).1.integrable (by norm_num)) h.iε
  obtain ⟨ci', c0'⟩ := cross X2 X0 ((gauss_mom h.mε' h.lawε').1.integrable (by norm_num)) h.iε'
  obtain ⟨di, d0⟩ := cross X2 X0 h.Dint h.iD
  have hv := var_eq h
  have hA := abs_lt.1 h.stab
  set A := a - l * w with hAdef
  have e : (fun ω => (-w * X ω) * (D ω +
      ((a * (a * X ω + l * (-w * X ω) + ε ω) + l * (-w * (a * X ω + l * (-w * X ω) + ε ω)) + ε' ω)
        - (a * X ω + l * (-w * X ω) + ε ω)))) = fun ω =>
      (w * (1 - A) * A) * X ω ^ 2 + (w * (1 - A)) * (X ω * ε ω) + (-w) * (X ω * ε' ω) +
        (-w) * (X ω * D ω) := by ext ω; rw [hAdef]; ring
  have i1 := X2.integrable_sq.const_mul (w * (1 - A) * A)
  have i2 := ci.const_mul (w * (1 - A))
  have i3 := ci'.const_mul (-w)
  have i4 := di.const_mul (-w)
  rw [e, (iadd (iadd (iadd i1 i2).1 i3).1 i4).2, (iadd (iadd i1 i2).1 i3).2, (iadd i1 i2).2]
  simp only [integral_const_mul, XX, c0, c0', d0, mul_zero, add_zero]
  rw [eq_div_iff (by linarith), ← hv]; ring

omit [IsProbabilityMeasure P] in
/-- `E|q| = |w| √(2v/π)`. -/
theorem traded_eq (h : Entrant P X ε ε' D a l w σ v) :
    ∫ ω, |-w * X ω| ∂P = |w| * √(2 * v / Real.pi) := by
  have h1 : ∫ ω, |X ω| ∂P = √(2 * v / Real.pi) := by
    rw [← V77Gaussian.integral_abs_gaussianReal v, ← h.lawX, integral_map h.mX (by fun_prop)]
  simp only [abs_mul, abs_neg, integral_const_mul, h1]

end

/-- `E|q|` per unit of `w`. -/
noncomputable def M (σ A : ℝ) : ℝ := √(2 / Real.pi) * σ / √(1 - A ^ 2)

/-- Net profit of size `w ≥ 0` at fee `τ|q|`. -/
noncomputable def net (a l σ τ w : ℝ) : ℝ := w * (M σ (a - l * w) * (γ σ (a - l * w) - τ))

lemma M_pos {σ A : ℝ} (hσ : 0 < σ) (hA : |A| < 1) : 0 < M σ A := by
  have : 0 < 1 - A ^ 2 := by rw [abs_lt] at hA; nlinarith
  unfold M; positivity

lemma M_γ {σ A : ℝ} (hσ : 0 < σ) (hA : |A| < 1) : M σ A * γ σ A = A * σ ^ 2 / (1 + A) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hA
  have p1 : 0 < 1 + A := by linarith
  have p2 : 0 < 1 - A := by linarith
  have e1 : √(2 / Real.pi) * √(Real.pi / 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp, Real.sqrt_one]
  have e2 : √((1 - A) / (1 + A)) = √(1 - A ^ 2) / (1 + A) := by
    rw [show (1 - A) / (1 + A) = (1 - A ^ 2) / (1 + A) ^ 2 by field_simp; ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq p1.le]
  have p3 : 0 < √(1 - A ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  unfold M γ
  rw [e2]
  calc _ = (√(2 / Real.pi) * √(Real.pi / 2)) * (A * σ ^ 2 / (1 + A)) := by field_simp
    _ = _ := by rw [e1, one_mul]

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X ε ε' D : Ω → ℝ} {a l w σ : ℝ} {v : ℝ≥0}

/-- Profit net of the fee is `E|q| (γ(A) - τ)`, and it is the function `net`. -/
theorem net_eq (h : Entrant P X ε ε' D a l w σ v) (hw : 0 ≤ w) (τ : ℝ) :
    ∫ ω, (-w * X ω) * (D ω +
      ((a * (a * X ω + l * (-w * X ω) + ε ω) + l * (-w * (a * X ω + l * (-w * X ω) + ε ω)) + ε' ω)
        - (a * X ω + l * (-w * X ω) + ε ω))) ∂P - τ * ∫ ω, |-w * X ω| ∂P = net a l σ τ w ∧
      net a l σ τ w = (∫ ω, |-w * X ω| ∂P) * (γ σ (a - l * w) - τ) := by
  have hA := abs_lt.1 h.stab
  have p : 0 < 1 - (a - l * w) ^ 2 := by nlinarith
  have hv := var_eq h
  have e : √(2 * v / Real.pi) = M σ (a - l * w) := by
    have : (2 * v / Real.pi : ℝ) = 2 / Real.pi * (σ ^ 2 / (1 - (a - l * w) ^ 2)) := by
      rw [← hv]; field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq h.σpos.le]
    unfold M; ring
  rw [profit_eq h, traded_eq h, abs_of_nonneg hw, e]
  have h1 := M_γ h.σpos h.stab
  refine ⟨?_, by unfold net; ring⟩
  unfold net
  rw [mul_sub (M σ (a - l * w)), h1]; ring

/-- Trading with the pricing error, `q = +w' X`, `w' > 0`, loses money before any fee. -/
theorem reverse_never_pays (h : Entrant P X ε ε' D a l w σ v) (ha : 0 < a) (hl : 0 < l)
    (hw : w < 0) :
    ∫ ω, (-w * X ω) * (D ω +
      ((a * (a * X ω + l * (-w * X ω) + ε ω) + l * (-w * (a * X ω + l * (-w * X ω) + ε ω)) + ε' ω)
        - (a * X ω + l * (-w * X ω) + ε ω))) ∂P < 0 := by
  rw [profit_eq h]
  have hA : 0 < a - l * w := by nlinarith [mul_neg_of_pos_of_neg hl hw]
  have := h.σpos
  apply div_neg_of_neg_of_pos _ (by linarith)
  have : 0 < (a - l * w) * σ ^ 2 := by positivity
  nlinarith

end

/-- Marginal net profit at zero size is a positive multiple of `γ(a) - τ`. -/
theorem marginal {a l σ τ : ℝ} (ha : |a| < 1) :
    HasDerivAt (net a l σ τ) (M σ a * (γ σ a - τ)) 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ha
  have p : (1 : ℝ) - a ^ 2 ≠ 0 := by nlinarith
  have hc : ContinuousAt (fun w => M σ (a - l * w) * (γ σ (a - l * w) - τ)) 0 := by
    have hA : ContinuousAt (fun w : ℝ => a - l * w) 0 := by fun_prop
    have c1 : ContinuousAt (fun A => M σ A * (γ σ A - τ)) a := by
      unfold M γ
      have q1 : √(1 - a ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith)).ne'
      have q2 : 1 + a ≠ 0 := by linarith
      fun_prop (disch := assumption)
    exact ContinuousAt.comp (f := fun w : ℝ => a - l * w) (by simpa using c1) hA
  rw [hasDerivAt_iff_tendsto_slope]
  have h3 : Tendsto (fun w => M σ (a - l * w) * (γ σ (a - l * w) - τ)) (𝓝[≠] 0)
      (𝓝 (M σ a * (γ σ a - τ))) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using this
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w ≠ 0 := hw
  simp [slope_def_field, net, hw']

/-- **prop:wid_feedback**, first claim. -/
theorem marginal_iff {a l σ τ : ℝ} (hσ : 0 < σ) (ha : |a| < 1) :
    0 < deriv (net a l σ τ) 0 ↔ τ < γ σ a := by
  rw [(marginal ha).deriv, mul_pos_iff_of_pos_left (M_pos hσ ha), sub_pos]

/-- `A* = (√5 - 1)/2`. -/
noncomputable def star : ℝ := (√5 - 1) / 2

lemma star_sq : star ^ 2 = 1 - star := by
  unfold star
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith

lemma sqrt5_bounds : 2.236067 < √5 ∧ √5 < 2.236068 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

lemma star_pos : 0 < star := by unfold star; linarith [sqrt5_bounds.1]
lemma star_lt : star < 1 := by unfold star; linarith [sqrt5_bounds.2]

/-- `A²(1-A)/(1+A)`, the square of the shape of `γ`. -/
noncomputable def hh (A : ℝ) : ℝ := A ^ 2 * ((1 - A) / (1 + A))

lemma γ_sq_form {σ A : ℝ} (hA : 0 ≤ A) : γ σ A = σ * √(Real.pi / 2) * √(hh A) := by
  unfold γ hh
  rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA]

lemma hh_sub {A B : ℝ} (hA : 0 < 1 + A) (hB : 0 < 1 + B) : hh B - hh A =
    (B - A) * (A * (1 - A - B ^ 2) + B * (1 - B - A ^ 2)) / ((1 + A) * (1 + B)) := by
  unfold hh; field_simp; ring

lemma hh_up {A B : ℝ} (hA : 0 < A) (hAB : A < B) (hB : B ≤ star) : hh A < hh B := by
  rw [← sub_pos, hh_sub (by linarith) (by linarith)]
  have s := star_sq
  have b1 : B ^ 2 ≤ 1 - B := by nlinarith [star_pos]
  have a1 : A ^ 2 < B ^ 2 := by nlinarith
  have k1 : 0 < A * (1 - A - B ^ 2) := mul_pos hA (by linarith)
  have k2 : 0 < B * (1 - B - A ^ 2) := mul_pos (by linarith) (by linarith)
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

lemma hh_down {A B : ℝ} (hA : star ≤ A) (hAB : A < B) : hh B < hh A := by
  have p := star_pos
  rw [← sub_neg, hh_sub (by linarith) (by linarith)]
  have s := star_sq
  have a1 : 1 - A ≤ A ^ 2 := by nlinarith
  have b1 : A ^ 2 < B ^ 2 := by nlinarith
  have k1 : 0 < A * (B ^ 2 - (1 - A)) := mul_pos (by linarith) (by linarith)
  have k2 : 0 < B * (A ^ 2 - (1 - B)) := mul_pos (by linarith) (by linarith)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith))

lemma hh_nonneg {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ 1) : 0 ≤ hh A := by
  have : 0 ≤ 1 - A := by linarith
  unfold hh; positivity

lemma γ_lt {σ A B : ℝ} (hσ : 0 < σ) (hA : 0 ≤ A) (hA1 : A ≤ 1) (hB : 0 ≤ B) (h : hh A < hh B) :
    γ σ A < γ σ B := by
  rw [γ_sq_form hA, γ_sq_form hB]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (hh_nonneg hA hA1) h) (by positivity)

/-- `γ` is increasing up to `A*` and decreasing after it, so on `(-1, a]` its largest value is
`γ(min {a, A*})`. -/
theorem γ_le {σ a A : ℝ} (hσ : 0 < σ) (ha : 0 < a) (ha1 : a < 1) (hA : A ≤ a) :
    γ σ A ≤ γ σ (min a star) := by
  have p := star_pos
  have hm : 0 < min a star := lt_min ha p
  have hm1 : min a star ≤ 1 := (min_le_left _ _).trans ha1.le
  rcases le_or_gt A 0 with c | c
  · have h1 : γ σ A ≤ 0 := by
      unfold γ
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg c (Real.sqrt_nonneg _))
    refine h1.trans ?_
    rw [γ_sq_form hm.le]; positivity
  rcases lt_trichotomy A (min a star) with d | d | d
  · exact (γ_lt hσ c.le (d.le.trans hm1) hm.le (hh_up c d (min_le_right _ _))).le
  · rw [d]
  · have : min a star = star := min_eq_right (by
      by_contra hc
      rw [min_eq_left (le_of_not_ge hc)] at d; linarith)
    rw [this] at d ⊢
    exact (γ_lt hσ c.le (hA.trans ha1.le) p.le (hh_down le_rfl d)).le

/-- **prop:wid_feedback**, second claim: no size pays iff `τ ≥ γ(min {a, A*})`. -/
theorem no_size_iff {a l σ τ : ℝ} (hσ : 0 < σ) (ha : 0 < a) (ha1 : a < 1) (hl : 0 < l) :
    (∀ w, 0 < w → |a - l * w| < 1 → net a l σ τ w ≤ 0) ↔ γ σ (min a star) ≤ τ := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have haa : |a| < 1 := by rw [abs_of_pos ha]; exact ha1
    rcases le_or_gt a star with c | c
    · rw [min_eq_left c] at hc
      have hd := marginal (l := l) (σ := σ) (τ := τ) haa
      have hpos : 0 < M σ a * (γ σ a - τ) := mul_pos (M_pos hσ haa) (by linarith)
      have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hpos)
      have h2 : ∀ᶠ w in 𝓝 (0 : ℝ), |a - l * w| < 1 := by
        have : ContinuousAt (fun w : ℝ => |a - l * w|) 0 := by fun_prop
        exact this.eventually (gt_mem_nhds (by simpa using haa))
      obtain ⟨w, ⟨w1, w2⟩, w3⟩ := (((h1.filter_mono (nhdsWithin_mono (0 : ℝ)
          (fun x (hx : x ∈ Ioi (0 : ℝ)) => (ne_of_gt hx : x ≠ 0)))).and
        (h2.filter_mono nhdsWithin_le_nhds)).and
          (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      have w3' : 0 < w := w3
      have h4 := h w w3' w2
      have h5 : slope (net a l σ τ) 0 w = net a l σ τ w / w := by simp [slope_def_field, net]
      rw [h5] at w1
      exact absurd (div_nonpos_of_nonpos_of_nonneg h4 w3'.le) (not_le.2 w1)
    · rw [min_eq_right c.le] at hc
      have hw : 0 < (a - star) / l := div_pos (by linarith) hl
      have e : a - l * ((a - star) / l) = star := by field_simp; ring
      have hs : |star| < 1 := by rw [abs_of_pos star_pos]; exact star_lt
      have := h _ hw (by rw [e]; exact hs)
      unfold net at this
      rw [e] at this
      exact absurd this (not_le.2 (mul_pos hw (mul_pos (M_pos hσ hs) (by linarith))))
  · intro h w hw hA
    have h1 := γ_le hσ ha ha1 (by nlinarith [mul_pos hl hw] : a - l * w ≤ a)
    exact mul_nonpos_of_nonneg_of_nonpos hw.le
      (mul_nonpos_of_nonneg_of_nonpos (M_pos hσ hA).le (by linarith))

/-- **prop:wid_feedback**, third claim. -/
theorem second_larger_iff {a σ : ℝ} (hσ : 0 < σ) (ha1 : a < 1) :
    γ σ a < γ σ (min a star) ↔ star < a := by
  constructor
  · intro h
    by_contra hc
    rw [min_eq_left (not_lt.1 hc)] at h; exact lt_irrefl _ h
  · intro h
    have p := star_pos
    rw [min_eq_right h.le]
    exact γ_lt hσ (by linarith) ha1.le p.le (hh_down le_rfl h)

/-- `γ(A*) = σ √(π/2) A*^{5/2}`: the square is `σ² (π/2) (5√5 - 11)/2`. -/
theorem gamma_at_star (σ : ℝ) :
    γ σ star = σ * √(Real.pi / 2 * ((5 * √5 - 11) / 2)) ∧ γ σ star =
      σ * √(Real.pi / 2) * (star ^ 2 * √star) := by
  have p := star_pos
  have s := star_sq
  have h1 : (1 - star) / (1 + star) = star ^ 3 := by
    rw [div_eq_iff (by linarith)]; nlinarith
  have h2 : hh star = (5 * √5 - 11) / 2 := by
    unfold hh; rw [h1]
    have e : star ^ 2 * star ^ 3 = 5 * star - 3 := by
      have : star ^ 2 * star ^ 3 = (star ^ 2) ^ 2 * star := by ring
      rw [this, s]; nlinarith
    rw [e]; unfold star; ring
  refine ⟨?_, ?_⟩
  · rw [γ_sq_form p.le, h2, mul_assoc, ← Real.sqrt_mul (by positivity)]
  · unfold γ; rw [h1]
    have : √(star ^ 3) = star * √star := by
      rw [show star ^ 3 = star ^ 2 * star by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p.le]
    rw [this]; ring

/-- At `a = 0.95`, `σ = 1` the kink that stops entry at the margin is `0.95 √(π/78) ≈ 0.1907`. -/
theorem number_margin : γ 1 0.95 = √(Real.pi / 2 * (0.95 ^ 2 / 39)) ∧
    0.1906 < γ 1 0.95 ∧ γ 1 0.95 < 0.1907 := by
  have e : γ 1 0.95 = √(Real.pi / 2 * (0.95 ^ 2 / 39)) := by
    rw [γ_sq_form (by norm_num), one_mul, ← Real.sqrt_mul (by positivity)]
    congr 2; unfold hh; norm_num
  refine ⟨e, ?_, ?_⟩ <;> rw [e]
  · exact Real.lt_sqrt_of_sq_lt (by nlinarith [Real.pi_gt_d4])
  · exact (Real.sqrt_lt' (by norm_num)).2 (by nlinarith [Real.pi_lt_d4])

/-- At `a = 0.95`, `σ = 1` the kink that stops every size is `γ(A*) ≈ 0.3763`. -/
theorem number_all_sizes : γ 1 (min 0.95 star) = √(Real.pi / 2 * ((5 * √5 - 11) / 2)) ∧
    0.3763 < γ 1 (min 0.95 star) ∧ γ 1 (min 0.95 star) < 0.3764 := by
  obtain ⟨s1, s2⟩ := sqrt5_bounds
  have hm : min 0.95 star = star := min_eq_right (by unfold star; linarith)
  have e := (gamma_at_star 1).1
  rw [one_mul] at e
  rw [hm]
  refine ⟨e, ?_, ?_⟩ <;> rw [e]
  · apply Real.lt_sqrt_of_sq_lt
    calc (0.3763 : ℝ) ^ 2 < 3.1415 / 2 * ((5 * 2.236067 - 11) / 2) := by norm_num
      _ ≤ _ := by
        have := Real.pi_gt_d4
        gcongr
  · apply (Real.sqrt_lt' (by norm_num)).2
    calc Real.pi / 2 * ((5 * √5 - 11) / 2) ≤ 3.1416 / 2 * ((5 * 2.236068 - 11) / 2) := by
          have := Real.pi_lt_d4
          have h5 : 0 ≤ (5 * √5 - 11) / 2 := by linarith
          gcongr
      _ < 0.3764 ^ 2 := by norm_num

/-- At any `a ∈ (0,1)` the kink `0.377 σ` stops every size. -/
theorem universal_kink {a l σ : ℝ} (hσ : 0 < σ) (ha : 0 < a) (ha1 : a < 1) (hl : 0 < l) :
    ∀ w, 0 < w → |a - l * w| < 1 → net a l σ (0.377 * σ) w ≤ 0 := by
  refine (no_size_iff hσ ha ha1 hl).2 ?_
  have h1 : γ σ (min a star) ≤ γ σ (min star star) :=
    γ_le hσ star_pos star_lt (min_le_right _ _)
  rw [min_self, (gamma_at_star σ).1] at h1
  have h2 := number_all_sizes
  rw [h2.1] at h2
  nlinarith [h2.2.2]

/-! ## prop:wid_surcharge -/

section Firm
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]

/-- Flow of the exposures `w`. -/
def flow (s : ι → E) (w : ι → ℝ) : E := ∑ k, w k • s k

/-- The firm's payoff: `⟨v, μ - λ v⟩ - κ Σ w_k m_k`, with `m_k = E|s_k|`. -/
noncomputable def payoff (s : ι → E) (m : ι → ℝ) (μ : E) (l κ : ℝ) (w : ι → ℝ) : ℝ :=
  ⟪flow s w, μ - l • flow s w⟫ - κ * ∑ k, w k * m k

/-- Derivative of the payoff in `w_k` at `w`. -/
noncomputable def grad (s : ι → E) (m : ι → ℝ) (μ : E) (l κ : ℝ) (w : ι → ℝ) (k : ι) : ℝ :=
  ⟪s k, μ - l • flow s w⟫ - l * ⟪s k, flow s w⟫ - κ * m k

lemma payoff_sub (s : ι → E) (m : ι → ℝ) (μ : E) (l κ : ℝ) (w w' : ι → ℝ) :
    payoff s m μ l κ w' - payoff s m μ l κ w =
      ∑ k, (w' k - w k) * grad s m μ l κ w k - l * ‖flow s w' - flow s w‖ ^ 2 := by
  set v := flow s w with hv
  set v' := flow s w' with hv'
  have e1 : v' - v = ∑ k, (w' k - w k) • s k := by
    rw [hv, hv', flow, flow, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (sub_smul _ _ _).symm
  have e2 : ∑ k, (w' k - w k) * grad s m μ l κ w k =
      ⟪v' - v, μ - l • v⟫ - l * ⟪v' - v, v⟫ - κ * ∑ k, (w' k - w k) * m k := by
    rw [e1, sum_inner, sum_inner, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]; unfold grad; ring
  have e3 : ∑ k, (w' k - w k) * m k = ∑ k, w' k * m k - ∑ k, w k * m k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e2, e3, ← real_inner_self_eq_norm_sq]
  unfold payoff
  rw [← hv, ← hv']
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm v v']; ring

open Classical in
lemma payoff_dir (s : ι → E) (m : ι → ℝ) (μ : E) (l κ : ℝ) (w : ι → ℝ) (k : ι) (t : ℝ) :
    payoff s m μ l κ (Function.update w k (w k + t)) - payoff s m μ l κ w =
      t * grad s m μ l κ w k - l * t ^ 2 * ‖s k‖ ^ 2 := by
  have h1 : ∀ j, Function.update w k (w k + t) j - w j = if j = k then t else 0 := fun j => by
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  have h2 : flow s (Function.update w k (w k + t)) - flow s w = t • s k := by
    rw [flow, flow, ← Finset.sum_sub_distrib]
    simp only [← sub_smul, h1, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [payoff_sub, h2]
  simp only [h1, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

/-- If small steps `t > 0` never gain, the slope is nonpositive. -/
lemma slope_nonpos {g c T : ℝ} (hT : 0 < T) (h : ∀ t, 0 < t → t ≤ T → t * g - c * t ^ 2 ≤ 0) :
    g ≤ 0 := by
  have h1 : Tendsto (fun t : ℝ => c * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 (c * 0)) :=
      (continuous_const_mul c).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioc_mem_nhdsGT hT] with t ht
  have := h t ht.1 ht.2
  by_contra hc
  push Not at hc
  nlinarith [mul_pos ht.1 (sub_pos.2 hc)]

/-- **prop:wid_surcharge**.  `D` is the set of dormant strategies; `w0` is optimal for the firm when
it uses only the others.  Leaving all of `D` at zero is optimal for the firm iff
`κ E|s_k| ≥ ⟨s_k, ρ⟩ - λ ⟨s_k, v_J⟩` for each `k ∈ D`, where `ρ = μ - λ v_J`. -/
theorem surcharge_iff (s : ι → E) (m : ι → ℝ) (μ : E) {l κ : ℝ} (hl : 0 ≤ l) (D : Set ι)
    {w0 : ι → ℝ} (h0 : ∀ k, 0 ≤ w0 k) (hD : ∀ k ∈ D, w0 k = 0)
    (hopt : ∀ w, (∀ k, 0 ≤ w k) → (∀ k ∈ D, w k = 0) →
      payoff s m μ l κ w ≤ payoff s m μ l κ w0) :
    (∀ w, (∀ k, 0 ≤ w k) → payoff s m μ l κ w ≤ payoff s m μ l κ w0) ↔
      ∀ k ∈ D, ⟪s k, μ - l • flow s w0⟫ - l * ⟪s k, flow s w0⟫ ≤ κ * m k := by
  classical
  have up_nonneg : ∀ k t, 0 ≤ w0 k + t → ∀ j, 0 ≤ Function.update w0 k (w0 k + t) j := by
    intro k t ht j
    by_cases h : j = k
    · subst h; simpa using ht
    · simpa [h] using h0 j
  constructor
  · intro h k _
    have : grad s m μ l κ w0 k ≤ 0 := by
      refine slope_nonpos (c := l * ‖s k‖ ^ 2) one_pos fun t ht _ => ?_
      have h1 := h _ (up_nonneg k t (by linarith [h0 k]))
      have h2 := payoff_dir s m μ l κ w0 k t
      linarith
    unfold grad at this; linarith
  · intro h w hw
    have hterm : ∀ k, (w k - w0 k) * grad s m μ l κ w0 k ≤ 0 := by
      intro k
      by_cases hk : k ∈ D
      · rw [hD k hk, sub_zero]
        refine mul_nonpos_of_nonneg_of_nonpos (hw k) ?_
        have := h k hk
        unfold grad; linarith
      · have upD : ∀ t, ∀ j ∈ D, Function.update w0 k (w0 k + t) j = 0 := fun t j hj => by
          have : j ≠ k := fun e => hk (e ▸ hj)
          simpa [this] using hD j hj
        have g1 : grad s m μ l κ w0 k ≤ 0 := by
          refine slope_nonpos (c := l * ‖s k‖ ^ 2) one_pos fun t ht _ => ?_
          have h1 := hopt _ (up_nonneg k t (by linarith [h0 k])) (upD t)
          have h2 := payoff_dir s m μ l κ w0 k t
          linarith
        rcases (h0 k).eq_or_lt with e | hp
        · rw [← e, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos (hw k) g1
        · have g2 : -grad s m μ l κ w0 k ≤ 0 := by
            refine slope_nonpos (c := l * ‖s k‖ ^ 2) hp fun t ht htw => ?_
            have h1 := hopt _ (up_nonneg k (-t) (by linarith)) (upD (-t))
            have h2 := payoff_dir s m μ l κ w0 k (-t)
            nlinarith
          have : grad s m μ l κ w0 k = 0 := by linarith
          rw [this, mul_zero]
    have h1 := payoff_sub s m μ l κ w0 w
    have h2 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => hterm k
    have h3 : 0 ≤ l * ‖flow s w - flow s w0‖ ^ 2 := by positivity
    linarith

/-- **prop:wid_surcharge**, last sentence: a firm that takes the return `ρ` as given. -/
theorem price_taking_iff (s : ι → E) (m : ι → ℝ) (ρ : E) {κ : ℝ} (D : Set ι)
    {w0 : ι → ℝ} (h0 : ∀ k, 0 ≤ w0 k) (hD : ∀ k ∈ D, w0 k = 0)
    (hopt : ∀ w, (∀ k, 0 ≤ w k) → (∀ k ∈ D, w k = 0) →
      ⟪flow s w, ρ⟫ - κ * ∑ k, w k * m k ≤ ⟪flow s w0, ρ⟫ - κ * ∑ k, w0 k * m k) :
    (∀ w, (∀ k, 0 ≤ w k) →
      ⟪flow s w, ρ⟫ - κ * ∑ k, w k * m k ≤ ⟪flow s w0, ρ⟫ - κ * ∑ k, w0 k * m k) ↔
      ∀ k ∈ D, ⟪s k, ρ⟫ ≤ κ * m k := by
  have := surcharge_iff s m ρ (κ := κ) le_rfl D h0 hD (by simpa [payoff] using hopt)
  simpa [payoff] using this

/-- A firm with no active flow needs no more than the unit-profit bound. -/
theorem no_active_flow (s : ι → E) (m : ι → ℝ) (μ : E) {l κ g : ℝ} (hl : 0 ≤ l) (D : Set ι)
    {w0 : ι → ℝ} (h0 : ∀ k, 0 ≤ w0 k) (hD : ∀ k ∈ D, w0 k = 0) (hm : ∀ k, 0 ≤ m k)
    (hopt : ∀ w, (∀ k, 0 ≤ w k) → (∀ k ∈ D, w k = 0) →
      payoff s m μ l κ w ≤ payoff s m μ l κ w0) (hv : flow s w0 = 0)
    (hg : ∀ k ∈ D, ⟪s k, μ - l • flow s w0⟫ ≤ g * m k) (hκ : g ≤ κ) :
    ∀ w, (∀ k, 0 ≤ w k) → payoff s m μ l κ w ≤ payoff s m μ l κ w0 := by
  refine (surcharge_iff s m μ hl D h0 hD hopt).2 fun k hk => ?_
  have h1 := hg k hk
  have h2 := mul_le_mul_of_nonneg_right hκ (hm k)
  rw [hv, inner_zero_right] at *
  linarith

end Firm

section L2
open scoped RealInnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι]

/-- `ω(v) = (ess sup v - ess inf v)/2`. -/
noncomputable def osc (P : Measure Ω) (v : Ω → ℝ) : ℝ := (essSup v P - essInf v P) / 2

/-- `-E[s v] ≤ ω(v) E|s|` for a mean-zero `s` and an essentially bounded `v`. -/
lemma cross_bound {s v : Ω → ℝ} (hs : MemLp s 2 P) (hv : MemLp v 2 P) (h0 : ∫ ω, s ω ∂P = 0)
    {B : ℝ} (hB : ∀ᵐ ω ∂P, |v ω| ≤ B) : -∫ ω, s ω * v ω ∂P ≤ osc P v * ∫ ω, |s ω| ∂P := by
  have hsi : Integrable s P := hs.integrable (by norm_num)
  have up : ∀ᵐ ω ∂P, v ω ≤ essSup v P := ae_le_essSup
    ⟨B, eventually_map.2 (hB.mono fun ω h => (abs_le.1 h).2)⟩
  have lo : ∀ᵐ ω ∂P, essInf v P ≤ v ω := ae_essInf_le
    ⟨-B, eventually_map.2 (hB.mono fun ω h => (abs_le.1 h).1)⟩
  set c := (essSup v P + essInf v P) / 2
  have hsv : Integrable (fun ω => s ω * v ω) P := hs.integrable_mul hv
  have e : -∫ ω, s ω * v ω ∂P = ∫ ω, -(s ω * v ω - c * s ω) ∂P := by
    rw [integral_neg, integral_sub hsv (hsi.const_mul c), integral_const_mul, h0]; ring
  rw [e, ← integral_const_mul]
  refine integral_mono_ae (hsv.sub (hsi.const_mul c)).neg (hsi.abs.const_mul _) ?_
  filter_upwards [up, lo] with ω h1 h2
  have h3 : |v ω - c| ≤ osc P v := by
    unfold osc; rw [abs_le]; constructor <;> simp only [c] <;> linarith
  calc -(s ω * v ω - c * s ω) = -(s ω * (v ω - c)) := by ring
    _ ≤ |s ω * (v ω - c)| := neg_le_abs _
    _ = |v ω - c| * |s ω| := by rw [abs_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

/-- **prop:wid_surcharge**, sufficient kink `κ ≥ ḡ + λ ω(v_J)` in `L²`, for mean-zero signals with
unit profits at most `ḡ` and essentially bounded `v_J`. -/
theorem surcharge_suff (s : ι → Lp ℝ 2 P) (μ : Lp ℝ 2 P) {l κ g : ℝ} (hl : 0 ≤ l) (D : Set ι)
    {w0 : ι → ℝ} (h0 : ∀ k, 0 ≤ w0 k) (hD : ∀ k ∈ D, w0 k = 0)
    (hmean : ∀ k ∈ D, ∫ ω, s k ω ∂P = 0)
    (hopt : ∀ w, (∀ k, 0 ≤ w k) → (∀ k ∈ D, w k = 0) →
      payoff s (fun k => ∫ ω, |s k ω| ∂P) μ l κ w ≤ payoff s (fun k => ∫ ω, |s k ω| ∂P) μ l κ w0)
    (hg : ∀ k ∈ D, ⟪s k, μ - l • flow s w0⟫ ≤ g * ∫ ω, |s k ω| ∂P)
    {B : ℝ} (hB : ∀ᵐ ω ∂P, |(flow s w0 : Lp ℝ 2 P) ω| ≤ B) (hκ : g + l * osc P (flow s w0 : Lp ℝ 2 P) ≤ κ) :
    ∀ w, (∀ k, 0 ≤ w k) →
      payoff s (fun k => ∫ ω, |s k ω| ∂P) μ l κ w ≤ payoff s (fun k => ∫ ω, |s k ω| ∂P) μ l κ w0 := by
  refine (surcharge_iff s _ μ hl D h0 hD hopt).2 fun k hk => ?_
  have h1 := cross_bound (Lp.memLp (s k)) (Lp.memLp (flow s w0 : Lp ℝ 2 P)) (hmean k hk) hB
  have h2 : ⟪s k, flow s w0⟫ = ∫ ω, s k ω * (flow s w0 : Lp ℝ 2 P) ω ∂P := by
    rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun ω => by simp [mul_comm])
  have h3 : 0 ≤ ∫ ω, |s k ω| ∂P := integral_nonneg fun _ => abs_nonneg _
  have h4 := mul_le_mul_of_nonneg_right hκ h3
  have h5 := mul_le_mul_of_nonneg_left h1 hl
  have h6 := hg k hk
  rw [h2]; nlinarith

end L2

/-! ## The four-state example -/

/-- Mean over four equally likely states. -/
noncomputable def avg (f : Fin 4 → ℝ) : ℝ := (∑ i, f i) / 4

def s1 : Fin 4 → ℝ := ![1, 1, -1, -1]
def s2 : Fin 4 → ℝ := ![-2, 0, 1, 1]
def μF : Fin 4 → ℝ := ![-2, 8, -3, -3]

/-- Firm's payoff with `λ = 1`, `b = 0`. -/
noncomputable def J (κ x y : ℝ) : ℝ :=
  avg (fun i => (x * s1 i + y * s2 i) * (μF i - (x * s1 i + y * s2 i))) -
    κ * (x * avg (fun i => |s1 i|) + y * avg fun i => |s2 i|)

lemma J_eq (κ x y : ℝ) :
    J κ x y = 3 * x - y / 2 - x ^ 2 + 2 * x * y - 3 / 2 * y ^ 2 - κ * (x + y) := by
  simp [J, avg, s1, s2, μF, Fin.sum_univ_four]; ring

/-- Signals and `μ_F` have mean zero. -/
theorem ex_mean : avg s1 = 0 ∧ avg s2 = 0 ∧ avg μF = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [avg, s1, s2, μF, Fin.sum_univ_four] <;> norm_num

/-- At `κ = 1` the firm that uses only `s₁` trades `1` and earns `1`; no other size does as well. -/
theorem ex_alone : J 1 1 0 = 1 ∧ ∀ x, x ≠ 1 → J 1 x 0 < 1 := by
  refine ⟨by rw [J_eq]; norm_num, fun x hx => ?_⟩
  rw [J_eq]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hx)]

/-- The unit profit of `s₂` at the prices of that choice is `1/2`, half the kink. -/
theorem ex_unit_profit : avg (fun i => s2 i * (μF i - 1 * s1 i)) / avg (fun i => |s2 i|) = 1 / 2 := by
  simp [avg, s1, s2, μF, Fin.sum_univ_four]; norm_num

/-- The firm that chooses both sets `(3/2, 1/2)` and earns `9/8`; it is the only optimum. -/
theorem ex_joint : J 1 (3 / 2) (1 / 2) = 9 / 8 ∧
    ∀ x y, (x, y) ≠ ((3 / 2 : ℝ), (1 / 2 : ℝ)) → J 1 x y < 9 / 8 := by
  refine ⟨by rw [J_eq]; norm_num, fun x y h => ?_⟩
  rw [J_eq]
  have e : 9 / 8 - (3 * x - y / 2 - x ^ 2 + 2 * x * y - 3 / 2 * y ^ 2 - 1 * (x + y)) =
      (x - y - 1) ^ 2 + (y - 1 / 2) ^ 2 / 2 := by ring
  have h2 : 0 < (x - y - 1) ^ 2 + (y - 1 / 2) ^ 2 / 2 := by
    by_cases hy : y = 1 / 2
    · have hx : x - y - 1 ≠ 0 := fun hx => h (by rw [hy] at hx ⊢; rw [show x = 3 / 2 by linarith])
      positivity
    · have : y - 1 / 2 ≠ 0 := sub_ne_zero.2 hy
      positivity
  linarith

/-- The second strategy alone loses `3/8` after its fee at the joint choice. -/
theorem ex_second_loses :
    avg (fun i => 1 / 2 * s2 i * (μF i - (3 / 2 * s1 i + 1 / 2 * s2 i))) -
      1 * (1 / 2 * avg fun i => |s2 i|) = -(3 / 8) := by
  simp [avg, s1, s2, μF, Fin.sum_univ_four]; norm_num

/-- At a kink `0 ≤ κ ≤ 3` the firm trades `w₁ = (3-κ)/2` alone, and the right side of the condition
in prop:wid_surcharge is `5/2 - κ`. -/
theorem ex_right_side {κ : ℝ} (hκ : κ ≤ 3) :
    (∀ x, J κ x 0 ≤ J κ ((3 - κ) / 2) 0) ∧ 0 ≤ (3 - κ) / 2 ∧
    (avg (fun i => s2 i * (μF i - (3 - κ) / 2 * s1 i)) - 1 * avg (fun i => s2 i * ((3 - κ) / 2 * s1 i)))
      / avg (fun i => |s2 i|) = 5 / 2 - κ := by
  refine ⟨fun x => ?_, by linarith, ?_⟩
  · rw [J_eq, J_eq]; nlinarith [sq_nonneg (x - (3 - κ) / 2)]
  · simp [avg, s1, s2, μF, Fin.sum_univ_four]; ring

/-- The lock holds in the example exactly from `κ = 5/4` on. -/
theorem ex_threshold (κ : ℝ) :
    (∃ x0, 0 ≤ x0 ∧ ∀ x y, 0 ≤ x → 0 ≤ y → J κ x y ≤ J κ x0 0) ↔ 5 / 4 ≤ κ := by
  simp only [J_eq]
  constructor
  · rintro ⟨x0, h0, h⟩
    by_contra hc
    push Not at hc
    have h1 := h (x0 + (5 / 2 - 2 * κ)) (5 / 2 - 2 * κ) (by linarith) (by linarith)
    have h2 := h ((3 - κ) / 2) 0 (by linarith) le_rfl
    have h3 : x0 = (3 - κ) / 2 := by
      have : (x0 - (3 - κ) / 2) ^ 2 ≤ 0 := by nlinarith
      have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
      linarith
    rw [h3] at h1
    nlinarith [sq_pos_of_pos (by linarith : 0 < 5 / 2 - 2 * κ)]
  · intro hκ
    rcases le_total κ 3 with c | c
    · refine ⟨(3 - κ) / 2, by linarith, fun x y _ hy => ?_⟩
      nlinarith [sq_nonneg (x - (3 - κ) / 2 - y), sq_nonneg y,
        mul_nonneg hy (by linarith : 0 ≤ 2 * κ - 5 / 2)]
    · refine ⟨0, le_rfl, fun x y hx hy => ?_⟩
      nlinarith [sq_nonneg (x - y), sq_nonneg y, mul_nonneg hx (by linarith : 0 ≤ κ - 3),
        mul_nonneg hy (by linarith : 0 ≤ κ)]

/-! ## rem:wid_compete -/

section Compete
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]

open Classical in
/-- Profit of strategy `k` when it moves to exposure `x`, others fixed, counting its own impact. -/
noncomputable def own (s : ι → E) (C : ι → ℝ → ℝ) (μ : E) (l : ℝ) (w : ι → ℝ) (k : ι) (x : ℝ) : ℝ :=
  x * ⟪s k, μ - l • flow s (Function.update w k x)⟫ - C k x

/-- Strategy `k` has no profitable deviation. -/
def Best (s : ι → E) (C : ι → ℝ → ℝ) (μ : E) (l : ℝ) (w : ι → ℝ) (k : ι) : Prop :=
  0 ≤ w k ∧ ∀ x, 0 ≤ x → own s C μ l w k x ≤ own s C μ l w k (w k)

lemma own_sub (s : ι → E) (C : ι → ℝ → ℝ) (μ : E) (l : ℝ) (w : ι → ℝ) (k : ι) (x : ℝ) :
    own s C μ l w k x - own s C μ l w k (w k) =
      (x - w k) * (⟪s k, μ - l • flow s w⟫ - l * w k * ‖s k‖ ^ 2) - l * (x - w k) ^ 2 * ‖s k‖ ^ 2
        - (C k x - C k (w k)) := by
  classical
  have h2 : flow s (Function.update w k x) = flow s w + (x - w k) • s k := by
    rw [← sub_eq_iff_eq_add', flow, flow, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp [sub_smul]
    · intro j _ hj; simp [hj]
    · simp
  unfold own
  rw [Function.update_eq_self, h2]
  simp only [smul_add, inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

/-- First-order condition in variational form. -/
lemma best_foc {s : ι → E} {C : ι → ℝ → ℝ} {μ : E} {l : ℝ} {w : ι → ℝ} {k : ι}
    (hC : ConvexOn ℝ (Ici 0) (C k)) (h : Best s C μ l w k) {x : ℝ} (hx : 0 ≤ x) :
    (x - w k) * (⟪s k, μ - l • flow s w⟫ - l * w k * ‖s k‖ ^ 2) ≤ C k x - C k (w k) := by
  rw [← sub_nonpos]
  refine slope_nonpos (c := l * (x - w k) ^ 2 * ‖s k‖ ^ 2) one_pos fun t ht ht1 => ?_
  have hz : 0 ≤ (1 - t) * w k + t * x :=
    add_nonneg (mul_nonneg (by linarith) h.1) (mul_nonneg ht.le hx)
  have h1 := h.2 _ hz
  have h2 := own_sub s C μ l w k ((1 - t) * w k + t * x)
  have h3 := hC.2 (mem_Ici.2 h.1) (mem_Ici.2 hx) (by linarith : 0 ≤ 1 - t) ht.le (by ring)
  simp only [smul_eq_mul] at h3
  have e : (1 - t) * w k + t * x - w k = t * (x - w k) := by ring
  rw [e] at h2
  nlinarith

/-- **rem:wid_compete**: when every strategy counts its own impact but decides alone there is at
most one equilibrium. -/
theorem nash_unique {s : ι → E} {C : ι → ℝ → ℝ} {μ : E} {l : ℝ} (hl : 0 < l)
    (hs : ∀ k, s k ≠ 0) (hC : ∀ k, ConvexOn ℝ (Ici 0) (C k)) {w w' : ι → ℝ}
    (h : ∀ k, Best s C μ l w k) (h' : ∀ k, Best s C μ l w' k) : w = w' := by
  have h1 : ∀ k, (w' k - w k) * (l * ⟪s k, flow s w' - flow s w⟫) +
      l * (w' k - w k) ^ 2 * ‖s k‖ ^ 2 ≤ 0 := fun k => by
    have a := best_foc (hC k) (h k) (h' k).1
    have b := best_foc (hC k) (h' k) (h k).1
    simp only [inner_sub_right, real_inner_smul_right] at a b ⊢
    nlinarith
  have h2 := Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) => h1 k
  rw [Finset.sum_add_distrib] at h2
  have h3 : ∑ k, (w' k - w k) * (l * ⟪s k, flow s w' - flow s w⟫) =
      l * ‖flow s w' - flow s w‖ ^ 2 := by
    have e1 : flow s w' - flow s w = ∑ k, (w' k - w k) • s k := by
      rw [flow, flow, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => (sub_smul _ _ _).symm
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [e1]
    rw [sum_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_left]; ring
  rw [h3] at h2
  have h4 : ∀ k ∈ Finset.univ, 0 ≤ l * (w' k - w k) ^ 2 * ‖s k‖ ^ 2 := fun k _ => by positivity
  have h5 : ∑ k, l * (w' k - w k) ^ 2 * ‖s k‖ ^ 2 = 0 :=
    le_antisymm (by nlinarith [mul_nonneg hl.le (sq_nonneg ‖flow s w' - flow s w‖)])
      (Finset.sum_nonneg h4)
  ext k
  have h6 := (Finset.sum_eq_zero_iff_of_nonneg h4).1 h5 k (Finset.mem_univ k)
  have h7 : 0 < ‖s k‖ ^ 2 := by have := norm_pos_iff.2 (hs k); positivity
  have h8 : (w' k - w k) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h6 with h | h
    · exact (mul_eq_zero.1 h).resolve_left hl.ne'
    · exact absurd h h7.ne'
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h8]

/-- **rem:wid_compete**: `w0` is an equilibrium among the strategies outside `D`, those in `D` being
at zero.  It is an equilibrium of all iff `⟨s_k, ρ_A⟩ ≤ C'_{k,+}(0)` for every `k ∈ D`. -/
theorem nash_no_entry_iff {s : ι → E} {C : ι → ℝ → ℝ} {μ : E} {l : ℝ} (hl : 0 ≤ l)
    (hC : ∀ k, ConvexOn ℝ (Ici 0) (C k)) (hC0 : ∀ k, C k 0 = 0) (D : Set ι) {c : ι → ℝ}
    (hc : ∀ k ∈ D, HasDerivWithinAt (C k) (c k) (Ioi 0) 0) {w0 : ι → ℝ}
    (hD : ∀ k ∈ D, w0 k = 0) (hA : ∀ k ∉ D, Best s C μ l w0 k) :
    (∀ k, Best s C μ l w0 k) ↔ ∀ k ∈ D, ⟪s k, μ - l • flow s w0⟫ ≤ c k := by
  have lim : ∀ k ∈ D, Tendsto (fun t => C k t / t) (𝓝[>] 0) (𝓝 (c k)) := fun k hk => by
    refine ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (hc k hk)).congr fun t => ?_
    simp [slope_def_field, hC0 k]
  constructor
  · intro h k hk
    refine ge_of_tendsto (lim k hk) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have := best_foc (hC k) (h k) ht'.le
    rw [hD k hk, hC0 k] at this
    rw [le_div_iff₀ ht']; linarith
  · intro h k
    by_cases hk : k ∈ D
    · refine ⟨(hD k hk).ge, fun x hx => ?_⟩
      have h1 := own_sub s C μ l w0 k x
      rw [hD k hk, hC0 k] at h1
      have h2 : c k * x ≤ C k x := by
        rcases hx.eq_or_lt with e | hx
        · rw [← e, hC0 k]; simp
        rw [← le_div_iff₀ hx]
        refine le_of_tendsto (lim k hk) ?_
        filter_upwards [Ioo_mem_nhdsGT hx] with t ht
        have h3 := (hC k).2 (mem_Ici.2 hx.le) (mem_Ici.2 le_rfl) (div_pos ht.1 hx).le
          (sub_nonneg.2 ((div_le_one hx).2 ht.2.le)) (add_sub_cancel _ _)
        simp only [smul_eq_mul, mul_zero, add_zero, hC0 k] at h3
        rw [div_mul_cancel₀ _ hx.ne'] at h3
        rw [div_le_iff₀ ht.1]
        calc C k t ≤ t / x * C k x := h3
          _ = _ := by ring
      have h4 := mul_le_mul_of_nonneg_left (h k hk) hx
      have h5 : 0 ≤ l * x ^ 2 * ‖s k‖ ^ 2 := by positivity
      rw [hD k hk]
      nlinarith
    · exact hA k hk

/-- **rem:wid_compete**: a kink `κ ≥ ḡ` on every dormant strategy keeps all of them at zero, when
`ḡ` bounds unit profits at the return without them. -/
theorem nash_kink_locks {s : ι → E} {C : ι → ℝ → ℝ} {μ : E} {l κ g : ℝ} (hl : 0 ≤ l)
    (hC0 : ∀ k, C k 0 = 0) (D : Set ι) {m : ι → ℝ} (hm : ∀ k, 0 ≤ m k)
    (hκ : ∀ k ∈ D, ∀ x, 0 ≤ x → κ * m k * x ≤ C k x) (hgκ : g ≤ κ) {w0 : ι → ℝ}
    (hD : ∀ k ∈ D, w0 k = 0) (hA : ∀ k ∉ D, Best s C μ l w0 k)
    (hg : ∀ k ∈ D, ⟪s k, μ - l • flow s w0⟫ ≤ g * m k) : ∀ k, Best s C μ l w0 k := by
  intro k
  by_cases hk : k ∈ D
  · refine ⟨(hD k hk).ge, fun x hx => ?_⟩
    have h1 := own_sub s C μ l w0 k x
    rw [hD k hk, hC0 k] at h1
    rw [hD k hk]
    have h2 := mul_le_mul_of_nonneg_left ((hg k hk).trans
      (mul_le_mul_of_nonneg_right hgκ (hm k))) hx
    have h3 := hκ k hk x hx
    have h5 : 0 ≤ l * x ^ 2 * ‖s k‖ ^ 2 := by positivity
    nlinarith
  · exact hA k hk

end Compete

end V77FeedbackCoord

#print axioms V77FeedbackCoord.var_eq
#print axioms V77FeedbackCoord.stationary_law
#print axioms V77FeedbackCoord.profit_eq
#print axioms V77FeedbackCoord.net_eq
#print axioms V77FeedbackCoord.marginal_iff
#print axioms V77FeedbackCoord.no_size_iff
#print axioms V77FeedbackCoord.second_larger_iff
#print axioms V77FeedbackCoord.reverse_never_pays
#print axioms V77FeedbackCoord.gamma_at_star
#print axioms V77FeedbackCoord.number_margin
#print axioms V77FeedbackCoord.number_all_sizes
#print axioms V77FeedbackCoord.universal_kink
#print axioms V77FeedbackCoord.surcharge_iff
#print axioms V77FeedbackCoord.price_taking_iff
#print axioms V77FeedbackCoord.no_active_flow
#print axioms V77FeedbackCoord.surcharge_suff
#print axioms V77FeedbackCoord.ex_mean
#print axioms V77FeedbackCoord.ex_alone
#print axioms V77FeedbackCoord.ex_unit_profit
#print axioms V77FeedbackCoord.ex_joint
#print axioms V77FeedbackCoord.ex_second_loses
#print axioms V77FeedbackCoord.ex_right_side
#print axioms V77FeedbackCoord.ex_threshold
#print axioms V77FeedbackCoord.nash_unique
#print axioms V77FeedbackCoord.nash_no_entry_iff
#print axioms V77FeedbackCoord.nash_kink_locks
