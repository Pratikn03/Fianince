/-
  MF_NettingAtom.lean — Lean 4.34.1 + Mathlib.

  Formalization of Theorem 2.7 (`thm:mf_netting_atom`, "Model-free multi-strategy netting law
  and atom-zero kink annihilation") of `Paper1_Elevated_Adaptive_AI_Main.tex`, together with the
  general netted marginal-fee formula for `τ = τ_lin |·| + τ_smooth` used in the proof of
  Theorem 2.8 (`thm:mf_trilemma`, step "(B) excludes (C)").

  Conventions.
  * `(Ω, μ)` is a probability space; `u0 s : Ω → ℝ` are random variables (`u0` measurable,
    both integrable, i.e. `E|u0| < ∞`, `E|s| < ∞`).
  * `netCost μ u0 s w = E|u0 + w s|` is the paper's `f(w)`.
  * `pAtom μ u0 = P(u0 = 0)`.
  * `E[|s| | u0 = 0]` is the elementary conditional expectation, i.e. the integral of `|s|`
    against Mathlib's conditional probability measure `μ[|{u0 = 0}]`
    (`= (μ A)⁻¹ • μ.restrict A`).  When `P(u0 = 0) = 0` this measure is `0`, and the product
    `p_atom · E[|s| | u0 = 0]` is `0`, matching the paper's remark "the second term vanishes".
  * Clarke subdifferential.  `f` is proved convex and finite on `ℝ`; for such functions the
    Clarke subdifferential at `0` equals the convex subdifferential
    `{c | ∀ w, f 0 + c w ≤ f w}` and equals `[f'_-(0), f'_+(0)]` (Clarke 1990, Prop. 2.2.7).
    That identification is NOT formalized (Mathlib has no Clarke subdifferential).  We prove
    instead (a) both one-sided derivatives exactly, and (b) that the convex subdifferential
    equals the stated interval.
-/
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

namespace MFNettingAtom

/-! ## Elementary pointwise facts -/

lemma measurable_real_sign : Measurable Real.sign := by
  have h : Real.sign = fun r => if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0 := by
    funext r; rfl
  rw [h]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma abs_sign_mul_le (u s : ℝ) : |Real.sign u * s| ≤ |s| := by
  rcases lt_trichotomy u 0 with h | h | h
  · simp [Real.sign_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h]

/-- Near `w = 0`, `|u + w s| - |u| = w · sgn(u) s` whenever `u ≠ 0`. -/
lemma eventually_abs_add_sub (u s : ℝ) (hu : u ≠ 0) :
    ∀ᶠ w in 𝓝 (0 : ℝ), |u + w * s| - |u| = w * (Real.sign u * s) := by
  have hc : Tendsto (fun w : ℝ => |w * s|) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun w : ℝ => |w * s|) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [hc.eventually (gt_mem_nhds (abs_pos.mpr hu))] with w hw
  rcases lt_or_gt_of_ne hu with h | h
  · rw [Real.sign_of_neg h]
    have h1 : u + w * s < 0 := by
      have := le_abs_self (w * s); have := abs_of_neg h; linarith
    rw [abs_of_neg h1, abs_of_neg h]; ring
  · rw [Real.sign_of_pos h]
    have h1 : 0 < u + w * s := by
      have := neg_abs_le (w * s); have := abs_of_pos h; linarith
    rw [abs_of_pos h1, abs_of_pos h]; ring

/-- Pointwise right limit of the difference quotient. `c` plays the role of `|s| 1{u = 0}`. -/
lemma pointwise_right (u s c : ℝ) (hc0 : u = 0 → c = |s|) (hc1 : u ≠ 0 → c = 0) :
    Tendsto (fun w => (|u + w * s| - |u|) / w) (𝓝[>] 0) (𝓝 (Real.sign u * s + c)) := by
  by_cases hu : u = 0
  · rw [hc0 hu]; subst hu
    simp only [Real.sign_zero, zero_mul, zero_add, abs_zero, sub_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    rw [abs_mul, abs_of_pos hw, mul_div_cancel_left₀ _ hw.ne']
  · rw [hc1 hu, add_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_abs_add_sub u s hu), self_mem_nhdsWithin]
      with w hw (hw0 : 0 < w)
    rw [hw, mul_div_cancel_left₀ _ hw0.ne']

/-- Pointwise left limit of the difference quotient. -/
lemma pointwise_left (u s c : ℝ) (hc0 : u = 0 → c = |s|) (hc1 : u ≠ 0 → c = 0) :
    Tendsto (fun w => (|u + w * s| - |u|) / w) (𝓝[<] 0) (𝓝 (Real.sign u * s - c)) := by
  by_cases hu : u = 0
  · rw [hc0 hu]; subst hu
    simp only [Real.sign_zero, zero_mul, zero_sub, abs_zero, sub_zero, zero_add]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w < 0)
    rw [abs_mul, abs_of_neg hw, neg_mul, neg_div, mul_div_cancel_left₀ _ hw.ne]
  · rw [hc1 hu, sub_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_abs_add_sub u s hu), self_mem_nhdsWithin]
      with w hw (hw0 : w < 0)
    rw [hw, mul_div_cancel_left₀ _ hw0.ne]

/-- Pointwise subgradient inequality, `c` playing the role of `|s| 1{u = 0}`. -/
lemma pw_subgrad (u s w c : ℝ) (hc0 : u = 0 → c = |s|) (hc1 : u ≠ 0 → c = 0) :
    w * (Real.sign u * s) + |w| * c ≤ |u + w * s| - |u| := by
  rcases lt_trichotomy u 0 with h | h | h
  · rw [hc1 h.ne, Real.sign_of_neg h, abs_of_neg h]
    have := neg_le_abs (u + w * s); linarith
  · rw [hc0 h]; subst h; simp [abs_mul]
  · rw [hc1 h.ne', Real.sign_of_pos h, abs_of_pos h]
    have := le_abs_self (u + w * s); linarith

/-! ## Definitions -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The paper's expected net `L1` cost `f(w) := E|u0 + w s|`. -/
def netCost (μ : Measure Ω) (u0 s : Ω → ℝ) (w : ℝ) : ℝ := ∫ ω, |u0 ω + w * s ω| ∂μ

/-- Zero-atom mass `p_atom := P(u0 = 0)`. -/
def pAtom (μ : Measure Ω) (u0 : Ω → ℝ) : ℝ := (μ {ω | u0 ω = 0}).toReal

/-- Centre of the subdifferential, `E[sgn(u0) s 1{u0 ≠ 0}]`. -/
def center (μ : Measure Ω) (u0 s : Ω → ℝ) : ℝ :=
  ∫ ω in {ω | u0 ω ≠ 0}, Real.sign (u0 ω) * s ω ∂μ

/-- Atom term `p_atom · E[|s| | u0 = 0]` (elementary conditional expectation). -/
def atomTerm (μ : Measure Ω) (u0 s : Ω → ℝ) : ℝ :=
  pAtom μ u0 * ∫ ω, |s ω| ∂(μ[|{ω | u0 ω = 0}])

/-- Right derivative at `0` (as a `derivWithin` on `(0,∞)`). -/
def rightDeriv (F : ℝ → ℝ) : ℝ := derivWithin F (Ioi 0) 0

/-- Left derivative at `0` (as a `derivWithin` on `(-∞,0)`). -/
def leftDeriv (F : ℝ → ℝ) : ℝ := derivWithin F (Iio 0) 0

/-- Half-width of the deadband (kink) at `0`: `(F'_+(0) - F'_-(0)) / 2`. -/
def halfWidth (F : ℝ → ℝ) : ℝ := (rightDeriv F - leftDeriv F) / 2

variable {μ : Measure Ω} {u0 s : Ω → ℝ}

lemma integrable_abs_add (hu0 : Integrable u0 μ) (hs : Integrable s μ) (w : ℝ) :
    Integrable (fun ω => |u0 ω + w * s ω|) μ := (hu0.add (hs.const_mul w)).abs

lemma measurableSet_zero (hu0m : Measurable u0) : MeasurableSet {ω | u0 ω = 0} :=
  measurableSet_eq_fun hu0m measurable_const

/-- The indicator `|s| 1{u0 = 0}`. -/
def atomInd (u0 s : Ω → ℝ) (ω : Ω) : ℝ := {ω | u0 ω = 0}.indicator (fun ω => |s ω|) ω

omit [MeasurableSpace Ω] in
lemma atomInd_of_eq {ω : Ω} (h : u0 ω = 0) : atomInd u0 s ω = |s ω| := by
  simp [atomInd, h]

omit [MeasurableSpace Ω] in
lemma atomInd_of_ne {ω : Ω} (h : u0 ω ≠ 0) : atomInd u0 s ω = 0 := by
  simp [atomInd, h]

lemma integrable_sign_mul (hu0m : Measurable u0) (hs : Integrable s μ) :
    Integrable (fun ω => Real.sign (u0 ω) * s ω) μ := by
  refine Integrable.mono' hs.abs
    (((measurable_real_sign.comp hu0m).aestronglyMeasurable).mul hs.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact abs_sign_mul_le _ _

lemma integrable_atomInd (hu0m : Measurable u0) (hs : Integrable s μ) :
    Integrable (atomInd u0 s) μ := hs.abs.indicator (measurableSet_zero hu0m)

/-- `E[sgn(u0) s 1{u0 ≠ 0}] = E[sgn(u0) s]` because `sgn 0 = 0`. -/
lemma center_eq : center μ u0 s = ∫ ω, Real.sign (u0 ω) * s ω ∂μ := by
  unfold center
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun ω hω => ?_)
  have : u0 ω = 0 := by simpa using hω
  simp [this]

/-- `p_atom · E[|s| | u0 = 0] = E[|s| 1{u0 = 0}]`. -/
lemma atomTerm_eq [IsFiniteMeasure μ] (_hu0m : Measurable u0) :
    atomTerm μ u0 s = ∫ ω in {ω | u0 ω = 0}, |s ω| ∂μ := by
  unfold atomTerm pAtom ProbabilityTheory.cond
  rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  by_cases h : (μ {ω | u0 ω = 0}).toReal = 0
  · have h0 : μ {ω | u0 ω = 0} = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).mp h with h | h
      · exact h
      · exact absurd h (measure_ne_top _ _)
    rw [h, zero_mul, Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
  · rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

lemma atomTerm_eq_integral [IsFiniteMeasure μ] (hu0m : Measurable u0) :
    atomTerm μ u0 s = ∫ ω, atomInd u0 s ω ∂μ := by
  unfold atomInd
  rw [atomTerm_eq hu0m, integral_indicator (measurableSet_zero hu0m)]

lemma slope_eq (hu0 : Integrable u0 μ) (hs : Integrable s μ) (w : ℝ) :
    (netCost μ u0 s w - netCost μ u0 s 0) / w
      = ∫ ω, (|u0 ω + w * s ω| - |u0 ω|) / w ∂μ := by
  unfold netCost
  simp only [zero_mul, add_zero]
  rw [integral_div, integral_sub (integrable_abs_add hu0 hs w) hu0.abs]

lemma quotient_bound (u s w : ℝ) (hw : w ≠ 0) :
    ‖(|u + w * s| - |u|) / w‖ ≤ |s| := by
  rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr hw)]
  calc |(|u + w * s| - |u|)| ≤ |u + w * s - u| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |s| * |w| := by rw [add_sub_cancel_left, abs_mul, mul_comm]

/-! ## Dominated convergence for the two one-sided difference quotients -/

lemma tendsto_slope_right [IsFiniteMeasure μ] (hu0m : Measurable u0) (hu0 : Integrable u0 μ)
    (hs : Integrable s μ) :
    Tendsto (fun w => (netCost μ u0 s w - netCost μ u0 s 0) / w) (𝓝[>] 0)
      (𝓝 (center μ u0 s + atomTerm μ u0 s)) := by
  have key : Tendsto (fun w => ∫ ω, (|u0 ω + w * s ω| - |u0 ω|) / w ∂μ) (𝓝[>] 0)
      (𝓝 (∫ ω, (Real.sign (u0 ω) * s ω + atomInd u0 s ω) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => |s ω|) ?_ ?_ hs.abs ?_
    · exact Eventually.of_forall fun w =>
        (((integrable_abs_add hu0 hs w).sub hu0.abs).div_const w).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
      exact Eventually.of_forall fun ω => quotient_bound _ _ _ hw.ne'
    · exact Eventually.of_forall fun ω =>
        pointwise_right (u0 ω) (s ω) _ atomInd_of_eq atomInd_of_ne
  rw [integral_add (integrable_sign_mul hu0m hs) (integrable_atomInd hu0m hs),
    ← center_eq, ← atomTerm_eq_integral hu0m] at key
  refine key.congr' ?_
  filter_upwards with w using (slope_eq hu0 hs w).symm

lemma tendsto_slope_left [IsFiniteMeasure μ] (hu0m : Measurable u0) (hu0 : Integrable u0 μ)
    (hs : Integrable s μ) :
    Tendsto (fun w => (netCost μ u0 s w - netCost μ u0 s 0) / w) (𝓝[<] 0)
      (𝓝 (center μ u0 s - atomTerm μ u0 s)) := by
  have key : Tendsto (fun w => ∫ ω, (|u0 ω + w * s ω| - |u0 ω|) / w ∂μ) (𝓝[<] 0)
      (𝓝 (∫ ω, (Real.sign (u0 ω) * s ω - atomInd u0 s ω) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => |s ω|) ?_ ?_ hs.abs ?_
    · exact Eventually.of_forall fun w =>
        (((integrable_abs_add hu0 hs w).sub hu0.abs).div_const w).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with w (hw : w < 0)
      exact Eventually.of_forall fun ω => quotient_bound _ _ _ hw.ne
    · exact Eventually.of_forall fun ω =>
        pointwise_left (u0 ω) (s ω) _ atomInd_of_eq atomInd_of_ne
  rw [integral_sub (integrable_sign_mul hu0m hs) (integrable_atomInd hu0m hs),
    ← center_eq, ← atomTerm_eq_integral hu0m] at key
  refine key.congr' ?_
  filter_upwards with w using (slope_eq hu0 hs w).symm

/-! ## Theorem 2.7 (i): one-sided derivatives, convexity, Lipschitz, subdifferential -/

/-- **Theorem 2.7, proof display (right derivative).**  For `u0, s` integrable (arbitrary joint
law), `f(w) = E|u0 + w s|` has right derivative at `0`
`f'_+(0) = E[sgn(u0) s 1{u0≠0}] + p_atom · E[|s| | u0 = 0]`.
Proved by dominated convergence with dominating function `|s|`, exactly as in the paper. -/
theorem netting_rightDeriv [IsProbabilityMeasure μ] (hu0m : Measurable u0)
    (hu0 : Integrable u0 μ) (hs : Integrable s μ) :
    HasDerivWithinAt (netCost μ u0 s) (center μ u0 s + atomTerm μ u0 s) (Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine (tendsto_slope_right hu0m hu0 hs).congr' ?_
  filter_upwards with w
  rw [slope_def_field, sub_zero]

/-- **Theorem 2.7, proof display (left derivative).**
`f'_-(0) = E[sgn(u0) s 1{u0≠0}] - p_atom · E[|s| | u0 = 0]`. -/
theorem netting_leftDeriv [IsProbabilityMeasure μ] (hu0m : Measurable u0)
    (hu0 : Integrable u0 μ) (hs : Integrable s μ) :
    HasDerivWithinAt (netCost μ u0 s) (center μ u0 s - atomTerm μ u0 s) (Iio 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine (tendsto_slope_left hu0m hu0 hs).congr' ?_
  filter_upwards with w
  rw [slope_def_field, sub_zero]

/-- **Theorem 2.7 (i), convexity.** `f` is convex on `ℝ`. -/
theorem netCost_convex (hu0 : Integrable u0 μ) (hs : Integrable s μ) :
    ConvexOn ℝ univ (netCost μ u0 s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, netCost]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_abs_add hu0 hs x).const_mul a)
      ((integrable_abs_add hu0 hs y).const_mul b)]
  refine integral_mono (integrable_abs_add hu0 hs _)
    (((integrable_abs_add hu0 hs x).const_mul a).add
      ((integrable_abs_add hu0 hs y).const_mul b)) (fun ω => ?_)
  have e : u0 ω + (a * x + b * y) * s ω
      = a * (u0 ω + x * s ω) + b * (u0 ω + y * s ω) := by
    linear_combination (-(u0 ω)) * hab
  show |u0 ω + (a * x + b * y) * s ω| ≤ a * |u0 ω + x * s ω| + b * |u0 ω + y * s ω|
  rw [e]
  calc _ ≤ |a * (u0 ω + x * s ω)| + |b * (u0 ω + y * s ω)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- **Theorem 2.7 (i), global Lipschitz bound.** `|f(w) - f(v)| ≤ E|s| · |w - v|`. -/
theorem netCost_lipschitz (hu0 : Integrable u0 μ) (hs : Integrable s μ) (w v : ℝ) :
    |netCost μ u0 s w - netCost μ u0 s v| ≤ (∫ ω, |s ω| ∂μ) * |w - v| := by
  unfold netCost
  rw [← integral_sub (integrable_abs_add hu0 hs w) (integrable_abs_add hu0 hs v)]
  calc |∫ ω, (|u0 ω + w * s ω| - |u0 ω + v * s ω|) ∂μ|
        ≤ ∫ ω, |(|u0 ω + w * s ω| - |u0 ω + v * s ω|)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, |s ω| * |w - v| ∂μ := by
        refine integral_mono ((integrable_abs_add hu0 hs w).sub
          (integrable_abs_add hu0 hs v)).abs (hs.abs.mul_const _) (fun ω => ?_)
        show |(|u0 ω + w * s ω| - |u0 ω + v * s ω|)| ≤ |s ω| * |w - v|
        calc _ ≤ |(u0 ω + w * s ω) - (u0 ω + v * s ω)| := abs_abs_sub_abs_le_abs_sub _ _
          _ = |s ω| * |w - v| := by rw [← abs_mul]; congr 1; ring
    _ = (∫ ω, |s ω| ∂μ) * |w - v| := integral_mul_const _ _

/-- Integrated subgradient inequality: `f(w) - f(0) ≥ w · centre + |w| · atom`. -/
lemma netCost_lower [IsFiniteMeasure μ] (hu0m : Measurable u0) (hu0 : Integrable u0 μ)
    (hs : Integrable s μ) (w : ℝ) :
    w * center μ u0 s + |w| * atomTerm μ u0 s ≤ netCost μ u0 s w - netCost μ u0 s 0 := by
  rw [center_eq, atomTerm_eq_integral hu0m, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_sign_mul hu0m hs).const_mul w)
      ((integrable_atomInd hu0m hs).const_mul |w|)]
  unfold netCost
  simp only [zero_mul, add_zero]
  rw [← integral_sub (integrable_abs_add hu0 hs w) hu0.abs]
  refine integral_mono (((integrable_sign_mul hu0m hs).const_mul w).add
      ((integrable_atomInd hu0m hs).const_mul |w|))
    ((integrable_abs_add hu0 hs w).sub hu0.abs) (fun ω => ?_)
  exact pw_subgrad (u0 ω) (s ω) w _ atomInd_of_eq atomInd_of_ne

/-- **Theorem 2.7 (i), exact subdifferential (eq. `mf_exact_clarke_netting`).**
The convex subdifferential of `f` at `0` is exactly
`E[sgn(u0) s 1{u0≠0}] + p_atom E[|s| | u0=0] · [-1, 1]`.
Gap: the paper states this for the *Clarke* subdifferential; for the convex, globally Lipschitz
`f` proved above the two coincide (Clarke 1990, Prop. 2.2.7) — that standard identification is
not formalized here. -/
theorem netting_subdifferential [IsProbabilityMeasure μ] (hu0m : Measurable u0)
    (hu0 : Integrable u0 μ) (hs : Integrable s μ) (c : ℝ) :
    (∀ w, netCost μ u0 s 0 + c * w ≤ netCost μ u0 s w) ↔
      c ∈ Icc (center μ u0 s - atomTerm μ u0 s) (center μ u0 s + atomTerm μ u0 s) := by
  constructor
  · intro h
    constructor
    · refine le_of_tendsto (tendsto_slope_left hu0m hu0 hs) ?_
      filter_upwards [self_mem_nhdsWithin] with w (hw : w < 0)
      rw [div_le_iff_of_neg hw]; linarith [h w]
    · refine ge_of_tendsto (tendsto_slope_right hu0m hu0 hs) ?_
      filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
      rw [le_div_iff₀ hw]; linarith [h w]
  · rintro ⟨h1, h2⟩ w
    have hl := netCost_lower hu0m hu0 hs w
    rcases le_or_gt 0 w with hw | hw
    · rw [abs_of_nonneg hw] at hl
      have := mul_le_mul_of_nonneg_right h2 hw
      nlinarith
    · rw [abs_of_neg hw] at hl
      have := mul_le_mul_of_nonpos_right h1 hw.le
      nlinarith

/-- **Theorem 2.7 (i), packaged.**  `f` convex, globally Lipschitz with constant `E|s|`,
right/left derivatives at `0` equal `centre ± p_atom E[|s| | u0=0]`, and the (convex)
subdifferential at `0` is the interval `centre + p_atom E[|s| | u0=0]·[-1,1]`.
Gap vs paper: "Clarke" replaced by convex subdifferential / one-sided derivatives
(they coincide for convex finite `f`; not formalized). -/
theorem netting_atom_part_i [IsProbabilityMeasure μ] (hu0m : Measurable u0)
    (hu0 : Integrable u0 μ) (hs : Integrable s μ) :
    ConvexOn ℝ univ (netCost μ u0 s) ∧
    (∀ w v, |netCost μ u0 s w - netCost μ u0 s v| ≤ (∫ ω, |s ω| ∂μ) * |w - v|) ∧
    HasDerivWithinAt (netCost μ u0 s) (center μ u0 s + atomTerm μ u0 s) (Ioi 0) 0 ∧
    HasDerivWithinAt (netCost μ u0 s) (center μ u0 s - atomTerm μ u0 s) (Iio 0) 0 ∧
    (∀ c, (∀ w, netCost μ u0 s 0 + c * w ≤ netCost μ u0 s w) ↔
      c ∈ Icc (center μ u0 s - atomTerm μ u0 s) (center μ u0 s + atomTerm μ u0 s)) ∧
    (pAtom μ u0 = 0 → atomTerm μ u0 s = 0) :=
  ⟨netCost_convex hu0 hs, netCost_lipschitz hu0 hs, netting_rightDeriv hu0m hu0 hs,
    netting_leftDeriv hu0m hu0 hs, netting_subdifferential hu0m hu0 hs,
    fun h => by simp [atomTerm, h]⟩

/-! ## Theorem 2.7 (ii): universal kink annihilation -/

/-- **Theorem 2.7 (ii), differentiability.**  If `P(u0 = 0) = 0` then `f` is differentiable at
`0` with `f'(0) = E[sgn(u0) s]`. -/
theorem netting_atomless_hasDerivAt [IsProbabilityMeasure μ] (hu0m : Measurable u0)
    (hu0 : Integrable u0 μ) (hs : Integrable s μ) (hp : pAtom μ u0 = 0) :
    HasDerivAt (netCost μ u0 s) (∫ ω, Real.sign (u0 ω) * s ω ∂μ) 0 := by
  have ha : atomTerm μ u0 s = 0 := by simp [atomTerm, hp]
  have hr := netting_rightDeriv hu0m hu0 hs
  have hl := netting_leftDeriv hu0m hu0 hs
  rw [ha, add_zero, center_eq] at hr
  rw [ha, sub_zero, center_eq] at hl
  have h := (hasDerivWithinAt_Iio_iff_Iic.mp hl).union (hasDerivWithinAt_Ioi_iff_Ici.mp hr)
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
  exact h

/-- **Theorem 2.7 (ii), dormancy-proofing fails.**  With `P(u0=0)=0`, a netted `L1` fee
`τ_lin E|u0 + w s|` and any sleeve whose gross objective `Pig` has derivative
`g > τ_lin E[sgn(u0) s]` at `0`: the net objective `Pig(w) - τ_lin f(w)` is differentiable at `0`
with strictly positive derivative `g - τ_lin E[sgn(u0) s]` (so `D_+Π(0) > 0` and the sleeve
awakens under Assumption 2.4), and indeed strictly improves on `w = 0` for all small `w > 0`.
(The paper's `Π_k` subtracts the fee borne; any additive constant such as `τ_lin f(0)` is
irrelevant to the derivative and to the comparison with `w = 0`.) -/
theorem netting_atomless_awakens [IsProbabilityMeasure μ] (hu0m : Measurable u0)
    (hu0 : Integrable u0 μ) (hs : Integrable s μ) (hp : pAtom μ u0 = 0)
    (τlin g : ℝ) (Pig : ℝ → ℝ) (hPig : HasDerivAt Pig g 0)
    (hg : τlin * ∫ ω, Real.sign (u0 ω) * s ω ∂μ < g) :
    HasDerivAt (fun w => Pig w - τlin * netCost μ u0 s w)
        (g - τlin * ∫ ω, Real.sign (u0 ω) * s ω ∂μ) 0 ∧
      0 < g - τlin * ∫ ω, Real.sign (u0 ω) * s ω ∂μ ∧
      ∀ᶠ w in 𝓝[>] 0, Pig 0 - τlin * netCost μ u0 s 0 < Pig w - τlin * netCost μ u0 s w := by
  have hd : HasDerivAt (fun w => Pig w - τlin * netCost μ u0 s w)
      (g - τlin * ∫ ω, Real.sign (u0 ω) * s ω ∂μ) 0 :=
    hPig.sub ((netting_atomless_hasDerivAt hu0m hu0 hs hp).const_mul τlin)
  have hpos : 0 < g - τlin * ∫ ω, Real.sign (u0 ω) * s ω ∂μ := by linarith
  refine ⟨hd, hpos, ?_⟩
  have ht := hd.tendsto_slope_zero_right
  filter_upwards [ht.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with w hw (hw0 : 0 < w)
  simp only [zero_add, smul_eq_mul] at hw
  have := (mul_pos_iff_of_pos_left (inv_pos.mpr hw0)).mp hw
  linarith

/-! ## Theorem 2.7 (iii): deadband half-widths -/

lemma halfWidth_of (F : ℝ → ℝ) (a b : ℝ) (ha : HasDerivWithinAt F a (Ioi 0) 0)
    (hb : HasDerivWithinAt F b (Iio 0) 0) : halfWidth F = (a - b) / 2 := by
  unfold halfWidth rightDeriv leftDeriv
  rw [ha.derivWithin (uniqueDiffWithinAt_Ioi 0), hb.derivWithin (uniqueDiffWithinAt_Iio 0)]

/-- **Theorem 2.7 (iii), general netted half-width.**  For the netted fee
`w ↦ τ_lin E|u0 + w s|` the deadband half-width `(F'_+(0) - F'_-(0))/2` equals
`τ_lin · p_atom · E[|s| | u0 = 0] = τ_lin E[|s| 1{u0 = 0}]`, with no further assumption. -/
theorem netted_halfWidth [IsProbabilityMeasure μ] (hu0m : Measurable u0)
    (hu0 : Integrable u0 μ) (hs : Integrable s μ) (τlin : ℝ) :
    halfWidth (fun w => τlin * netCost μ u0 s w) = τlin * atomTerm μ u0 s ∧
      halfWidth (fun w => τlin * netCost μ u0 s w)
        = τlin * ∫ ω in {ω | u0 ω = 0}, |s ω| ∂μ := by
  have h : halfWidth (fun w => τlin * netCost μ u0 s w) = τlin * atomTerm μ u0 s := by
    rw [halfWidth_of _ _ _ ((netting_rightDeriv hu0m hu0 hs).const_mul τlin)
      ((netting_leftDeriv hu0m hu0 hs).const_mul τlin)]
    ring
  exact ⟨h, by rw [h, atomTerm_eq hu0m]⟩

/-- Gross (un-netted) half-width: `w ↦ τ_lin E|w s|` has half-width `τ_lin E|s|`. -/
theorem gross_halfWidth [IsProbabilityMeasure μ] (hs : Integrable s μ) (τlin : ℝ) :
    halfWidth (fun w => τlin * ∫ ω, |w * s ω| ∂μ) = τlin * ∫ ω, |s ω| ∂μ := by
  have e : (fun w => τlin * ∫ ω, |w * s ω| ∂μ)
      = fun w => τlin * netCost μ (fun _ => (0 : ℝ)) s w := by
    funext w; simp [netCost]
  rw [e, (netted_halfWidth (u0 := fun _ => (0 : ℝ)) measurable_const (integrable_const 0) hs
    τlin).2]
  simp

lemma pAtom_le_one [IsProbabilityMeasure μ] : pAtom μ u0 ≤ 1 := by
  unfold pAtom
  have h := prob_le_one (μ := μ) (s := {ω | u0 ω = 0})
  have := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr h
  simpa using this

/-- **Theorem 2.7 (iii), linear kink shrinkage.**  Let `μ_s = E|s| > 0`, `τ_lin > 0`, and assume
(only when `p_atom > 0`) `E[|s| | u0 = 0] = μ_s`.  Then the netted half-width is
`p_atom τ_lin μ_s`, netting reduces the gross half-width `τ_lin μ_s` by exactly
`(1 - p_atom) τ_lin μ_s`, this reduction is strictly positive iff `p_atom ≠ 1`, and if
`p_atom = 1` the gross half-width is recovered. -/
theorem netting_linear_shrinkage [IsProbabilityMeasure μ] (hu0m : Measurable u0)
    (hu0 : Integrable u0 μ) (hs : Integrable s μ) (τlin : ℝ) (hτ : 0 < τlin)
    (hμs : 0 < ∫ ω, |s ω| ∂μ)
    (hcond : 0 < pAtom μ u0 →
      ∫ ω, |s ω| ∂(μ[|{ω | u0 ω = 0}]) = ∫ ω, |s ω| ∂μ) :
    halfWidth (fun w => τlin * netCost μ u0 s w) = pAtom μ u0 * τlin * ∫ ω, |s ω| ∂μ ∧
    halfWidth (fun w => τlin * ∫ ω, |w * s ω| ∂μ)
        - halfWidth (fun w => τlin * netCost μ u0 s w)
      = (1 - pAtom μ u0) * τlin * ∫ ω, |s ω| ∂μ ∧
    (0 < halfWidth (fun w => τlin * ∫ ω, |w * s ω| ∂μ)
        - halfWidth (fun w => τlin * netCost μ u0 s w) ↔ pAtom μ u0 ≠ 1) ∧
    (pAtom μ u0 = 1 → halfWidth (fun w => τlin * netCost μ u0 s w)
        = halfWidth (fun w => τlin * ∫ ω, |w * s ω| ∂μ)) := by
  have hnet : halfWidth (fun w => τlin * netCost μ u0 s w)
      = pAtom μ u0 * τlin * ∫ ω, |s ω| ∂μ := by
    rw [(netted_halfWidth hu0m hu0 hs τlin).1, atomTerm]
    rcases (show (0 : ℝ) ≤ pAtom μ u0 from ENNReal.toReal_nonneg).lt_or_eq with hp | hp
    · rw [hcond hp]; ring
    · rw [← hp]; ring
  have hgross := gross_halfWidth hs τlin (μ := μ)
  have hdiff : halfWidth (fun w => τlin * ∫ ω, |w * s ω| ∂μ)
        - halfWidth (fun w => τlin * netCost μ u0 s w)
      = (1 - pAtom μ u0) * τlin * ∫ ω, |s ω| ∂μ := by
    rw [hnet, hgross]; ring
  refine ⟨hnet, hdiff, ?_, ?_⟩
  · rw [hdiff]
    have hle := pAtom_le_one (μ := μ) (u0 := u0)
    constructor
    · intro h hp1
      rw [hp1, sub_self, zero_mul, zero_mul] at h
      exact lt_irrefl _ h
    · intro hp1
      have : 0 < 1 - pAtom μ u0 := by
        rcases hle.lt_or_eq with h | h
        · linarith
        · exact absurd h hp1
      positivity
  · intro hp1
    rw [hnet, hgross, hp1, one_mul]

/-! ## General netted marginal fee for `τ = τ_lin |·| + τ_smooth` (used in Theorem 2.8) -/

/-- Difference quotient `w⁻¹ (φ(a + w b) - φ(a))`. -/
def dq (φ : ℝ → ℝ) (a b w : ℝ) : ℝ := w⁻¹ * (φ (a + w * b) - φ a)

lemma convex_comp_affine {φ : ℝ → ℝ} (hφc : ConvexOn ℝ univ φ) (a b : ℝ) :
    ConvexOn ℝ univ (fun t => φ (a + t * b)) := by
  refine ⟨convex_univ, fun x _ y _ p q hp hq hpq => ?_⟩
  have h := hφc.2 (mem_univ (a + x * b)) (mem_univ (a + y * b)) hp hq hpq
  simp only [smul_eq_mul] at h ⊢
  have e : a + (p * x + q * y) * b = p * (a + x * b) + q * (a + y * b) := by
    linear_combination (-a) * hpq
  rw [e]; exact h

lemma dq_mono {φ : ℝ → ℝ} (hφc : ConvexOn ℝ univ φ) (a b : ℝ) {w v : ℝ} (hw : w ≠ 0)
    (hv : v ≠ 0) (hwv : w ≤ v) : dq φ a b w ≤ dq φ a b v := by
  have := (convex_comp_affine hφc a b).secant_mono (mem_univ 0) (mem_univ w) (mem_univ v)
    hw hv hwv
  simpa [dq, div_eq_inv_mul] using this

lemma tendsto_dq {φ : ℝ → ℝ} (hφd : Differentiable ℝ φ) (a b : ℝ) :
    Tendsto (fun w => dq φ a b w) (𝓝[≠] 0) (𝓝 (deriv φ a * b)) := by
  have h1 : HasDerivAt (fun w : ℝ => a + w * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have h2 : HasDerivAt φ (deriv φ a) (a + 0 * b) := by simpa using (hφd a).hasDerivAt
  have h3 := (h2.comp (0 : ℝ) h1).tendsto_slope_zero
  simpa [dq, Function.comp_def] using h3

lemma dq_bounds {φ : ℝ → ℝ} (hφc : ConvexOn ℝ univ φ) (a b : ℝ) {δ w : ℝ} (hδ : 0 < δ)
    (hw0 : w ≠ 0) (hw : w ∈ Icc (-δ) δ) : |dq φ a b w| ≤ |dq φ a b δ| + |dq φ a b (-δ)| := by
  have h1 := dq_mono hφc a b hw0 hδ.ne' hw.2
  have h2 := dq_mono hφc a b (neg_ne_zero.mpr hδ.ne') hw0 hw.1
  have := abs_le_max_abs_abs h2 h1
  have := max_le_add_of_nonneg (abs_nonneg (dq φ a b (-δ))) (abs_nonneg (dq φ a b δ))
  linarith

lemma deriv_mul_bounds {φ : ℝ → ℝ} (hφc : ConvexOn ℝ univ φ) (hφd : Differentiable ℝ φ)
    (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |deriv φ a * b| ≤ |dq φ a b δ| + |dq φ a b (-δ)| := by
  have ht := tendsto_dq hφd a b
  refine le_of_tendsto (ht.abs.mono_left (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ)]
    with w (hw : 0 < w) (hwδ : w < δ)
  exact dq_bounds hφc a b hδ hw.ne' ⟨by linarith, hwδ.le⟩

lemma tangent_le {φ : ℝ → ℝ} (hφc : ConvexOn ℝ univ φ) (hφd : Differentiable ℝ φ) (x : ℝ) :
    φ 0 + deriv φ 0 * x ≤ φ x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h := hφc.slope_le_deriv (mem_univ x) (mem_univ 0) hx (hφd 0)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h
    nlinarith
  · simp [hx]
  · have h := hφc.deriv_le_slope (mem_univ 0) (mem_univ x) hx (hφd 0)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h
    nlinarith

lemma midpoint_le {φ : ℝ → ℝ} (hφc : ConvexOn ℝ univ φ) (a d : ℝ) :
    φ a ≤ (φ (a + d) + φ (a - d)) / 2 := by
  have h := hφc.2 (mem_univ (a + d)) (mem_univ (a - d)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  have e : 1 / 2 * (a + d) + 1 / 2 * (a - d) = a := by ring
  rw [e] at h; linarith

section Smooth

variable {φ : ℝ → ℝ}

/-- `E|φ(u0)| < ∞` follows from integrability of `φ(u0 ± δ0 s)` and of `u0` (convexity). -/
lemma integrable_phi_u0 [IsFiniteMeasure μ] (hφc : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (hu0 : Integrable u0 μ) (_hs : Integrable s μ) (δ0 : ℝ)
    (hplus : Integrable (fun ω => φ (u0 ω + δ0 * s ω)) μ)
    (hminus : Integrable (fun ω => φ (u0 ω - δ0 * s ω)) μ) :
    Integrable (fun ω => φ (u0 ω)) μ := by
  refine Integrable.mono' ((hplus.abs.add hminus.abs).add
      ((integrable_const |φ 0|).add (hu0.abs.const_mul |deriv φ 0|)))
    (hφd.continuous.comp_aestronglyMeasurable hu0.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs]
  have hlo := tangent_le hφc hφd (u0 ω)
  have hup := midpoint_le hφc (u0 ω) (δ0 * s ω)
  have h1 := le_abs_self (φ (u0 ω + δ0 * s ω))
  have h2 := le_abs_self (φ (u0 ω - δ0 * s ω))
  have h3 := neg_abs_le (φ 0)
  have h4 : |deriv φ 0 * u0 ω| = |deriv φ 0| * |u0 ω| := abs_mul _ _
  have h5 := neg_abs_le (deriv φ 0 * u0 ω)
  have h6 := abs_nonneg (φ (u0 ω + δ0 * s ω))
  have h7 := abs_nonneg (φ (u0 ω - δ0 * s ω))
  have h8 := abs_nonneg (φ 0)
  have h9 : 0 ≤ |deriv φ 0| * |u0 ω| := by positivity
  show |φ (u0 ω)| ≤ |φ (u0 ω + δ0 * s ω)| + |φ (u0 ω - δ0 * s ω)| + (|φ 0| + |deriv φ 0| * |u0 ω|)
  rw [abs_le]; constructor <;> linarith

lemma integrable_dq [IsFiniteMeasure μ] (hφc : ConvexOn ℝ univ φ) (hφd : Differentiable ℝ φ)
    (hu0 : Integrable u0 μ) (hs : Integrable s μ) (δ0 : ℝ) (_hδ : 0 < δ0)
    (hplus : Integrable (fun ω => φ (u0 ω + δ0 * s ω)) μ)
    (hminus : Integrable (fun ω => φ (u0 ω - δ0 * s ω)) μ) :
    Integrable (fun ω => |dq φ (u0 ω) (s ω) δ0| + |dq φ (u0 ω) (s ω) (-δ0)|) μ := by
  have h0 := integrable_phi_u0 hφc hφd hu0 hs δ0 hplus hminus
  have hm : Integrable (fun ω => φ (u0 ω + (-δ0) * s ω)) μ := by
    refine hminus.congr (Eventually.of_forall fun ω => ?_)
    show φ (u0 ω - δ0 * s ω) = φ (u0 ω + (-δ0) * s ω)
    congr 1; ring
  exact (((hplus.sub h0).const_mul δ0⁻¹).abs).add (((hm.sub h0).const_mul (-δ0)⁻¹).abs)

lemma aesm_dq (hφd : Differentiable ℝ φ) (hu0 : Integrable u0 μ) (hs : Integrable s μ)
    (w : ℝ) : AEStronglyMeasurable (fun ω => dq φ (u0 ω) (s ω) w) μ :=
  ((hφd.continuous.comp_aestronglyMeasurable (hu0.add (hs.const_mul w)).aestronglyMeasurable).sub
    (hφd.continuous.comp_aestronglyMeasurable hu0.aestronglyMeasurable)).const_mul w⁻¹

lemma integrable_dq_w [IsFiniteMeasure μ] (hφc : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (hu0 : Integrable u0 μ) (hs : Integrable s μ) (δ0 : ℝ)
    (hδ : 0 < δ0) (hplus : Integrable (fun ω => φ (u0 ω + δ0 * s ω)) μ)
    (hminus : Integrable (fun ω => φ (u0 ω - δ0 * s ω)) μ) {w : ℝ} (hw0 : w ≠ 0)
    (hw : w ∈ Icc (-δ0) δ0) : Integrable (fun ω => dq φ (u0 ω) (s ω) w) μ :=
  Integrable.mono' (integrable_dq hφc hφd hu0 hs δ0 hδ hplus hminus) (aesm_dq hφd hu0 hs w)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact dq_bounds hφc _ _ hδ hw0 hw)

/-- For `|w| ≤ δ0`, `E|φ(u0 + w s)| < ∞`. -/
lemma integrable_phi_w [IsFiniteMeasure μ] (hφc : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (hu0 : Integrable u0 μ) (hs : Integrable s μ) (δ0 : ℝ)
    (hδ : 0 < δ0) (hplus : Integrable (fun ω => φ (u0 ω + δ0 * s ω)) μ)
    (hminus : Integrable (fun ω => φ (u0 ω - δ0 * s ω)) μ) {w : ℝ}
    (hw : w ∈ Icc (-δ0) δ0) : Integrable (fun ω => φ (u0 ω + w * s ω)) μ := by
  have h0 := integrable_phi_u0 hφc hφd hu0 hs δ0 hplus hminus
  by_cases hw0 : w = 0
  · subst hw0; simpa using h0
  · have hd := integrable_dq_w hφc hφd hu0 hs δ0 hδ hplus hminus hw0 hw
    refine ((hd.const_mul w).add h0).congr (Eventually.of_forall fun ω => ?_)
    show w * dq φ (u0 ω) (s ω) w + φ (u0 ω) = φ (u0 ω + w * s ω)
    rw [dq, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul]; ring

/-- **Netted marginal fee for a convex differentiable fee (Theorem 2.8 proof, smooth part).**
Let `φ` be convex and differentiable on `ℝ` (the paper's `τ_smooth`, assumed `C^1`; only
differentiability is used), and assume `E|φ(u0 ± δ0 s)| < ∞` for some `δ0 > 0` (the
integrability hypothesis of (H2)).  Then `w ↦ E[φ(u0 + w s)]` is differentiable at `0` with
derivative `E[φ'(u0) s]`.  No atom condition is needed for the smooth part; the polynomial
dominance bound of Theorem 2.6 is not needed either (convexity + the `±δ0` integrability give the
dominating function `|q(δ0)| + |q(-δ0)|`). -/
theorem smooth_netted_hasDerivAt [IsProbabilityMeasure μ] (hφc : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (hu0 : Integrable u0 μ) (hs : Integrable s μ) (δ0 : ℝ)
    (hδ : 0 < δ0) (hplus : Integrable (fun ω => φ (u0 ω + δ0 * s ω)) μ)
    (hminus : Integrable (fun ω => φ (u0 ω - δ0 * s ω)) μ) :
    HasDerivAt (fun w => ∫ ω, φ (u0 ω + w * s ω) ∂μ) (∫ ω, deriv φ (u0 ω) * s ω ∂μ) 0 := by
  have h0 := integrable_phi_u0 hφc hφd hu0 hs δ0 hplus hminus
  have hnear : ∀ᶠ w in 𝓝[≠] (0 : ℝ), w ≠ 0 ∧ w ∈ Icc (-δ0) δ0 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ)] with w hw hw'
    exact ⟨hw, hw'⟩
  have key : Tendsto (fun w => ∫ ω, dq φ (u0 ω) (s ω) w ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ ω, deriv φ (u0 ω) * s ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => |dq φ (u0 ω) (s ω) δ0| + |dq φ (u0 ω) (s ω) (-δ0)|) ?_ ?_
      (integrable_dq hφc hφd hu0 hs δ0 hδ hplus hminus) ?_
    · exact Eventually.of_forall fun w => aesm_dq hφd hu0 hs w
    · filter_upwards [hnear] with w hw
      exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact dq_bounds hφc _ _ hδ hw.1 hw.2
    · exact Eventually.of_forall fun ω => tendsto_dq hφd (u0 ω) (s ω)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine key.congr' ?_
  filter_upwards [hnear] with w hw
  have hi := integrable_phi_w hφc hφd hu0 hs δ0 hδ hplus hminus hw.2
  simp only [dq, zero_add, zero_mul, add_zero, smul_eq_mul]
  rw [integral_const_mul, integral_sub hi h0]

/-- `E|φ'(u0) s| < ∞` under the same hypotheses (needs `u0` a.e.-measurable for `φ' ∘ u0`). -/
lemma integrable_deriv_mul [IsFiniteMeasure μ] (hφc : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (hu0 : Integrable u0 μ) (hs : Integrable s μ) (δ0 : ℝ)
    (hδ : 0 < δ0) (hplus : Integrable (fun ω => φ (u0 ω + δ0 * s ω)) μ)
    (hminus : Integrable (fun ω => φ (u0 ω - δ0 * s ω)) μ) :
    Integrable (fun ω => deriv φ (u0 ω) * s ω) μ :=
  Integrable.mono' (integrable_dq hφc hφd hu0 hs δ0 hδ hplus hminus)
    (((measurable_deriv φ).comp_aemeasurable hu0.aemeasurable).aestronglyMeasurable.mul
      hs.aestronglyMeasurable)
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact deriv_mul_bounds hφc hφd _ _ hδ)

/-- Expected netted total fee `T(w) = E[τ_lin |u0 + w s| + τ_smooth(u0 + w s)]`. -/
def totalNetFee (μ : Measure Ω) (u0 s : Ω → ℝ) (τlin : ℝ) (φ : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ ω, (τlin * |u0 ω + w * s ω| + φ (u0 ω + w * s ω)) ∂μ

lemma totalNetFee_eventuallyEq [IsProbabilityMeasure μ] (hφc : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (hu0 : Integrable u0 μ) (hs : Integrable s μ) (δ0 : ℝ)
    (hδ : 0 < δ0) (hplus : Integrable (fun ω => φ (u0 ω + δ0 * s ω)) μ)
    (hminus : Integrable (fun ω => φ (u0 ω - δ0 * s ω)) μ) (τlin : ℝ) :
    totalNetFee μ u0 s τlin φ =ᶠ[𝓝 0]
      fun w => τlin * netCost μ u0 s w + ∫ ω, φ (u0 ω + w * s ω) ∂μ := by
  filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr hδ) hδ] with w hw
  unfold totalNetFee netCost
  rw [integral_add ((integrable_abs_add hu0 hs w).const_mul τlin)
    (integrable_phi_w hφc hφd hu0 hs δ0 hδ hplus hminus hw), integral_const_mul]

/-- **General netted marginal fee, `τ = τ_lin|·| + τ_smooth` (Theorem 2.8 proof, step
"(B) excludes (C)", and Theorem 2.7 extended).**  With `τ_smooth = φ` convex and
differentiable, `E|φ(u0 ± δ0 s)| < ∞`, and `u0, s` integrable (arbitrary joint law):
`T'_+(0) = τ_lin (E[sgn(u0) s 1{u0≠0}] + p_atom E[|s| | u0=0]) + E[φ'(u0) s]` and
`T'_-(0) = τ_lin (E[sgn(u0) s 1{u0≠0}] - p_atom E[|s| | u0=0]) + E[φ'(u0) s]`. -/
theorem totalNetFee_oneSided [IsProbabilityMeasure μ] (hφc : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (hu0m : Measurable u0) (hu0 : Integrable u0 μ)
    (hs : Integrable s μ) (δ0 : ℝ) (hδ : 0 < δ0)
    (hplus : Integrable (fun ω => φ (u0 ω + δ0 * s ω)) μ)
    (hminus : Integrable (fun ω => φ (u0 ω - δ0 * s ω)) μ) (τlin : ℝ) :
    HasDerivWithinAt (totalNetFee μ u0 s τlin φ)
        (τlin * (center μ u0 s + atomTerm μ u0 s) + ∫ ω, deriv φ (u0 ω) * s ω ∂μ) (Ioi 0) 0 ∧
    HasDerivWithinAt (totalNetFee μ u0 s τlin φ)
        (τlin * (center μ u0 s - atomTerm μ u0 s) + ∫ ω, deriv φ (u0 ω) * s ω ∂μ) (Iio 0) 0 := by
  have hE := totalNetFee_eventuallyEq hφc hφd hu0 hs δ0 hδ hplus hminus τlin
  have hS := smooth_netted_hasDerivAt hφc hφd hu0 hs δ0 hδ hplus hminus
  constructor
  · exact (((netting_rightDeriv hu0m hu0 hs).const_mul τlin).add hS.hasDerivWithinAt
      ).congr_of_eventuallyEq (nhdsWithin_le_nhds hE) hE.eq_of_nhds
  · exact (((netting_leftDeriv hu0m hu0 hs).const_mul τlin).add hS.hasDerivWithinAt
      ).congr_of_eventuallyEq (nhdsWithin_le_nhds hE) hE.eq_of_nhds

/-- **Atomless netted marginal fee (Theorem 2.8 proof, "(B) excludes (C)").**  If moreover
`P(u0 = 0) = 0`, then `T` is differentiable at `0` with
`T'(0) = E[(τ_lin sgn(u0) + φ'(u0)) s] = E[τ'(u0) s]`. -/
theorem totalNetFee_atomless [IsProbabilityMeasure μ] (hφc : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (hu0m : Measurable u0) (hu0 : Integrable u0 μ)
    (hs : Integrable s μ) (δ0 : ℝ) (hδ : 0 < δ0)
    (hplus : Integrable (fun ω => φ (u0 ω + δ0 * s ω)) μ)
    (hminus : Integrable (fun ω => φ (u0 ω - δ0 * s ω)) μ) (τlin : ℝ)
    (hp : pAtom μ u0 = 0) :
    HasDerivAt (totalNetFee μ u0 s τlin φ)
      (∫ ω, (τlin * Real.sign (u0 ω) + deriv φ (u0 ω)) * s ω ∂μ) 0 := by
  have hE := totalNetFee_eventuallyEq hφc hφd hu0 hs δ0 hδ hplus hminus τlin
  have hS := smooth_netted_hasDerivAt hφc hφd hu0 hs δ0 hδ hplus hminus
  have hL := netting_atomless_hasDerivAt hu0m hu0 hs hp
  have hval : (∫ ω, (τlin * Real.sign (u0 ω) + deriv φ (u0 ω)) * s ω ∂μ)
      = τlin * (∫ ω, Real.sign (u0 ω) * s ω ∂μ) + ∫ ω, deriv φ (u0 ω) * s ω ∂μ := by
    rw [← integral_const_mul, ← integral_add ((integrable_sign_mul hu0m hs).const_mul τlin)
      (integrable_deriv_mul hφc hφd hu0 hs δ0 hδ hplus hminus)]
    congr 1; funext ω; ring
  rw [hval]
  exact ((hL.const_mul τlin).add hS).congr_of_eventuallyEq hE

/-- **Netted awakening for the combined fee (Theorem 2.8, "(B) excludes (C)", one step).**
Under the hypotheses of `totalNetFee_atomless`, if the sleeve's gross objective has derivative
`g > E[τ'(u0) s]` at `0` (the netted part of (H2)), then the net objective
`Πg(w) - T(w)` has strictly positive derivative at `0`, hence `D_+Π(0) > 0`. -/
theorem totalNetFee_awakens [IsProbabilityMeasure μ] (hφc : ConvexOn ℝ univ φ)
    (hφd : Differentiable ℝ φ) (hu0m : Measurable u0) (hu0 : Integrable u0 μ)
    (hs : Integrable s μ) (δ0 : ℝ) (hδ : 0 < δ0)
    (hplus : Integrable (fun ω => φ (u0 ω + δ0 * s ω)) μ)
    (hminus : Integrable (fun ω => φ (u0 ω - δ0 * s ω)) μ) (τlin : ℝ)
    (hp : pAtom μ u0 = 0) (g : ℝ) (Pig : ℝ → ℝ) (hPig : HasDerivAt Pig g 0)
    (hg : ∫ ω, (τlin * Real.sign (u0 ω) + deriv φ (u0 ω)) * s ω ∂μ < g) :
    HasDerivAt (fun w => Pig w - totalNetFee μ u0 s τlin φ w)
      (g - ∫ ω, (τlin * Real.sign (u0 ω) + deriv φ (u0 ω)) * s ω ∂μ) 0 ∧
    0 < g - ∫ ω, (τlin * Real.sign (u0 ω) + deriv φ (u0 ω)) * s ω ∂μ :=
  ⟨hPig.sub (totalNetFee_atomless hφc hφd hu0m hu0 hs δ0 hδ hplus hminus τlin hp),
    by linarith⟩

end Smooth

end MFNettingAtom

/-! ## Axiom audit -/
#print axioms MFNettingAtom.netting_rightDeriv
#print axioms MFNettingAtom.netting_leftDeriv
#print axioms MFNettingAtom.netCost_convex
#print axioms MFNettingAtom.netCost_lipschitz
#print axioms MFNettingAtom.netting_subdifferential
#print axioms MFNettingAtom.netting_atom_part_i
#print axioms MFNettingAtom.netting_atomless_hasDerivAt
#print axioms MFNettingAtom.netting_atomless_awakens
#print axioms MFNettingAtom.netted_halfWidth
#print axioms MFNettingAtom.gross_halfWidth
#print axioms MFNettingAtom.netting_linear_shrinkage
#print axioms MFNettingAtom.smooth_netted_hasDerivAt
#print axioms MFNettingAtom.totalNetFee_oneSided
#print axioms MFNettingAtom.totalNetFee_atomless
#print axioms MFNettingAtom.totalNetFee_awakens
