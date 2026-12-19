import Mathlib

/-!
# Netting with an atom at zero (Supplement, Proposition `prop:fp_atom`)

Formalization of Proposition "Netting with an atom" (`prop:fp_atom`, parts (i)-(iii)) of the
new supplement subsection `sec:fp_atom`.

Setting (paper): fee `τ = τ_lin |·| + τ_smooth`, assessed on netted flow `u₀ + w s` under a fixed
law `P_τ`; `u₀, s ∈ L^{q+1}(P_τ)`; `p_atom = P(u₀ = 0) ∈ [0,1]` arbitrary.

Lean setting: a probability space `(Ω, P)`, measurable real random variables `u0 s`, with
`|u0|^(q+1)` and `|s|^(q+1)` integrable (this is `u0, s ∈ L^{q+1}`).
`Real.sign` is the paper's `sgn` (with `Real.sign 0 = 0`).
The right derivative at `w = 0` is stated as the limit of the difference quotient along
`w ↓ 0` (filter `𝓝[>] 0`), which is the paper's definition of `D_+`.
-/

open MeasureTheory Filter Topology ProbabilityTheory Set

noncomputable section

namespace MFNewAtom

/-! ## Elementary helper lemmas -/

lemma sign_monotone : Monotone Real.sign := by
  intro a b h
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, *] <;> linarith

lemma measurable_sign : Measurable Real.sign := sign_monotone.measurable

lemma abs_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]

/-- `(|x|+|y|)^q (|x|+|y|) ≤ 2^(q+1) (|x|^(q+1) + |y|^(q+1))`. -/
lemma rpow_sum_bound {q : ℝ} (hq : 0 ≤ q) (x y : ℝ) :
    (|x| + |y|) ^ q * (|x| + |y|) ≤ 2 ^ (q + 1) * (|x| ^ (q + 1) + |y| ^ (q + 1)) := by
  set m := max |x| |y| with hm
  have hm0 : 0 ≤ m := le_max_of_le_left (abs_nonneg x)
  have hR : |x| + |y| ≤ 2 * m := by
    have := le_max_left |x| |y|; have := le_max_right |x| |y|; linarith
  have hR0 : 0 ≤ |x| + |y| := by positivity
  have h1 : (|x| + |y|) ^ q * (|x| + |y|) = (|x| + |y|) ^ (q + 1) :=
    (Real.rpow_add_one' hR0 (by linarith)).symm
  have h2 : (|x| + |y|) ^ (q + 1) ≤ (2 * m) ^ (q + 1) := Real.rpow_le_rpow hR0 hR (by linarith)
  have h3 : (2 * m) ^ (q + 1) = 2 ^ (q + 1) * m ^ (q + 1) := Real.mul_rpow (by norm_num) hm0
  have h4 : m ^ (q + 1) ≤ |x| ^ (q + 1) + |y| ^ (q + 1) := by
    rcases le_total |x| |y| with h | h
    · rw [hm, max_eq_right h]; have := Real.rpow_nonneg (abs_nonneg x) (q + 1); linarith
    · rw [hm, max_eq_left h]; have := Real.rpow_nonneg (abs_nonneg y) (q + 1); linarith
  rw [h1]
  calc (|x| + |y|) ^ (q + 1) ≤ (2 * m) ^ (q + 1) := h2
    _ = 2 ^ (q + 1) * m ^ (q + 1) := h3
    _ ≤ 2 ^ (q + 1) * (|x| ^ (q + 1) + |y| ^ (q + 1)) := by gcongr

lemma abs_le_one_add_rpow {q : ℝ} (hq : 0 ≤ q) (y : ℝ) : |y| ≤ 1 + |y| ^ (q + 1) := by
  rcases le_total |y| 1 with h | h
  · have := Real.rpow_nonneg (abs_nonneg y) (q + 1); linarith
  · have : |y| ^ (1 : ℝ) ≤ |y| ^ (q + 1) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
    rw [Real.rpow_one] at this; linarith

/-- On a probability space, `|X|^(q+1)` integrable implies `|X|` integrable. -/
lemma integrable_abs_of_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {q : ℝ} (hq : 0 ≤ q) {X : Ω → ℝ} (hX : Measurable X)
    (hXq : Integrable (fun ω => |X ω| ^ (q + 1)) P) : Integrable (fun ω => |X ω|) P := by
  refine Integrable.mono' ((integrable_const 1).add hXq) hX.abs.aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    simpa [Real.norm_eq_abs, abs_abs] using abs_le_one_add_rpow hq (X ω)

/-! ## The smooth part: mean-value bounds -/

section Smooth

variable {τs : ℝ → ℝ} {C q : ℝ}

/-- Mean-value bound for the smooth fee component under the derivative-growth bound
`|τs'(v)| ≤ C(1+|v|^q)`: for `|w| ≤ 1`,
`|τs(x+wy) - τs(x)| ≤ C (1 + (|x|+|y|)^q) |w| |y|`. -/
lemma smooth_diff_bound (hC : 0 ≤ C) (hq : 0 ≤ q) (hd : Differentiable ℝ τs)
    (hg : ∀ v, |deriv τs v| ≤ C * (1 + |v| ^ q)) (x y w : ℝ) (hw : |w| ≤ 1) :
    |τs (x + w * y) - τs x| ≤ C * (1 + (|x| + |y|) ^ q) * (|w| * |y|) := by
  set R := |x| + |y| with hRdef
  have hR0 : 0 ≤ R := by positivity
  have hwy : |w * y| ≤ |y| := by
    rw [abs_mul]; calc |w| * |y| ≤ 1 * |y| := by gcongr
      _ = |y| := one_mul _
  have hxS : x ∈ Icc (-R) R := by
    rw [mem_Icc, ← abs_le]; have := abs_nonneg y; linarith
  have hyS : x + w * y ∈ Icc (-R) R := by
    rw [mem_Icc, ← abs_le]; have := abs_add_le x (w * y); linarith
  have hbound : ∀ v ∈ Icc (-R) R, ‖deriv τs v‖ ≤ C * (1 + R ^ q) := by
    intro v hv
    have hv' : |v| ≤ R := abs_le.mpr ⟨hv.1, hv.2⟩
    rw [Real.norm_eq_abs]
    calc |deriv τs v| ≤ C * (1 + |v| ^ q) := hg v
      _ ≤ C * (1 + R ^ q) := by
        gcongr
  have := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
    (fun v _ => (hd v)) hbound hxS hyS
  simp only [Real.norm_eq_abs, add_sub_cancel_left, abs_mul] at this
  exact this

/-- Growth of the smooth component itself: `|τs(v)| ≤ C (1+|v|^q) |v|` when `τs 0 = 0`. -/
lemma smooth_abs_bound (hC : 0 ≤ C) (hq : 0 ≤ q) (hd : Differentiable ℝ τs)
    (hg : ∀ v, |deriv τs v| ≤ C * (1 + |v| ^ q)) (h0 : τs 0 = 0) (v : ℝ) :
    |τs v| ≤ C * (1 + |v| ^ q) * |v| := by
  have := smooth_diff_bound hC hq hd hg 0 v 1 (by norm_num)
  simpa [h0] using this

end Smooth

/-! ## Definitions -/

/-- The fee `τ(v) = τ_lin |v| + τ_smooth(v)`. -/
def fee (τlin : ℝ) (τs : ℝ → ℝ) (v : ℝ) : ℝ := τlin * |v| + τs v

/-- The paper's marginal netted fee, eq. (`eq:fp_netted_marginal`):
`M(s) = τ_lin E[sgn(u₀) s 1{u₀≠0}] + τ_lin E[|s| 1{u₀=0}] + E[τ_smooth'(u₀) s]`. -/
def marginalNettedFee {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τlin : ℝ)
    (τs : ℝ → ℝ) (u0 s : Ω → ℝ) : ℝ :=
  τlin * ∫ ω, {ω | u0 ω ≠ 0}.indicator (fun ω => Real.sign (u0 ω) * s ω) ω ∂P
    + τlin * ∫ ω, {ω | u0 ω = 0}.indicator (fun ω => |s ω|) ω ∂P
    + ∫ ω, deriv τs (u0 ω) * s ω ∂P

/-! ## Pointwise right derivatives -/

/-- Pointwise right derivative of `w ↦ |x + w y|` at `0`. -/
lemma abs_quot_tendsto (x y : ℝ) :
    Tendsto (fun w : ℝ => (|x + w * y| - |x|) / w) (𝓝[>] 0)
      (𝓝 (if x = 0 then |y| else Real.sign x * y)) := by
  by_cases hx : x = 0
  · subst hx
    simp only [ite_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    rw [zero_add, abs_zero, sub_zero, abs_mul, abs_of_pos hw]; field_simp
  · simp only [hx, ite_false]
    have hδ : 0 < |x| / (|y| + 1) := div_pos (abs_pos.mpr hx) (by positivity)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with w hw
    obtain ⟨hw0, hw1⟩ := hw
    have hwy : w * |y| < |x| := by
      have : w * (|y| + 1) < |x| := by rwa [lt_div_iff₀ (by positivity)] at hw1
      nlinarith
    have hwy' : |w * y| < |x| := by rw [abs_mul, abs_of_pos hw0]; exact hwy
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have h1 : x + w * y < 0 := by
        have := le_abs_self (w * y); rw [abs_of_neg hneg] at hwy'; linarith
      rw [abs_of_neg h1, abs_of_neg hneg, Real.sign_of_neg hneg]; field_simp; ring
    · have h1 : 0 < x + w * y := by
        have := neg_abs_le (w * y); rw [abs_of_pos hpos] at hwy'; linarith
      rw [abs_of_pos h1, abs_of_pos hpos, Real.sign_of_pos hpos]; field_simp; ring

/-- Pointwise right derivative of `w ↦ τs (x + w y)` at `0` for differentiable `τs`. -/
lemma smooth_quot_tendsto {τs : ℝ → ℝ} (hd : Differentiable ℝ τs) (x y : ℝ) :
    Tendsto (fun w : ℝ => (τs (x + w * y) - τs x) / w) (𝓝[>] 0) (𝓝 (deriv τs x * y)) := by
  have h1 : HasDerivAt (fun w : ℝ => x + w * y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  have h2 : HasDerivAt τs (deriv τs x) (x + 0 * y) := by
    simpa using (hd x).hasDerivAt
  have h3 := (h2.comp (0 : ℝ) h1).tendsto_slope_zero_right
  refine h3.congr' (Eventually.of_forall fun t => ?_)
  simp only [Function.comp, zero_add, zero_mul, add_zero, smul_eq_mul]
  rw [div_eq_inv_mul]

/-! ## Bounds for the full fee -/

section Bounds

variable {τs : ℝ → ℝ} {C q : ℝ}

/-- Growth of `fee` along `x + w y`, `|w| ≤ 1`. -/
lemma fee_bound (τlin : ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q) (hd : Differentiable ℝ τs)
    (hg : ∀ v, |deriv τs v| ≤ C * (1 + |v| ^ q)) (x y w : ℝ) (hw : |w| ≤ 1) :
    |fee τlin τs (x + w * y)| ≤ (|τlin| + C) * (|x| + |y|) + |τs 0|
      + C * (2 ^ (q + 1) * (|x| ^ (q + 1) + |y| ^ (q + 1))) := by
  set R := |x| + |y|
  have hR0 : 0 ≤ R := by positivity
  have hv : |x + w * y| ≤ R := by
    have := abs_add_le x (w * y)
    have : |w * y| ≤ |y| := by
      rw [abs_mul]; calc |w| * |y| ≤ 1 * |y| := by gcongr
        _ = |y| := one_mul _
    linarith
  have hsm := smooth_diff_bound hC hq hd hg 0 (x + w * y) 1 (by norm_num)
  simp only [zero_add, one_mul, abs_one, abs_zero] at hsm
  have hRq : |x + w * y| ^ q ≤ R ^ q := Real.rpow_le_rpow (abs_nonneg _) hv hq
  have hK := rpow_sum_bound hq x y
  have hRq0 : 0 ≤ R ^ q := Real.rpow_nonneg hR0 q
  have h1 : C * (1 + |x + w * y| ^ q) * |x + w * y| ≤ C * R + C * (R ^ q * R) := by
    have : (1 + |x + w * y| ^ q) * |x + w * y| ≤ (1 + R ^ q) * R := by
      gcongr
    nlinarith
  have h2 : |τs (x + w * y)| ≤ |τs 0| + C * (1 + |x + w * y| ^ q) * |x + w * y| := by
    have := abs_sub_abs_le_abs_sub (τs (x + w * y)) (τs 0); linarith
  have h3 : abs (τlin * |x + w * y|) ≤ |τlin| * R := by
    rw [abs_mul, abs_abs]; gcongr
  unfold fee
  have h4 := abs_add_le (τlin * |x + w * y|) (τs (x + w * y))
  have h5 : C * (R ^ q * R) ≤ C * (2 ^ (q + 1) * (|x| ^ (q + 1) + |y| ^ (q + 1))) := by
    gcongr
  nlinarith

/-- Bound on the difference quotient of `fee`, `0 < w ≤ 1`. -/
lemma quot_bound (τlin : ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q) (hd : Differentiable ℝ τs)
    (hg : ∀ v, |deriv τs v| ≤ C * (1 + |v| ^ q)) (x y w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    |(fee τlin τs (x + w * y) - fee τlin τs x) / w|
      ≤ (|τlin| + C) * |y| + C * (2 ^ (q + 1) * (|x| ^ (q + 1) + |y| ^ (q + 1))) := by
  set R := |x| + |y|
  have hR0 : 0 ≤ R := by positivity
  have hw : |w| ≤ 1 := by rw [abs_of_pos hw0]; exact hw1
  have hsm := smooth_diff_bound hC hq hd hg x y w hw
  rw [abs_of_pos hw0] at hsm
  have hl : |(|x + w * y| - |x|)| ≤ w * |y| := by
    have := abs_abs_sub_abs_le_abs_sub (x + w * y) x
    simp only [add_sub_cancel_left, abs_mul, abs_of_pos hw0] at this
    exact this
  have hdiff : |fee τlin τs (x + w * y) - fee τlin τs x|
      ≤ |τlin| * (w * |y|) + C * (1 + R ^ q) * (w * |y|) := by
    unfold fee
    have : τlin * |x + w * y| + τs (x + w * y) - (τlin * |x| + τs x)
        = τlin * (|x + w * y| - |x|) + (τs (x + w * y) - τs x) := by ring
    rw [this]
    calc _ ≤ |τlin * (|x + w * y| - |x|)| + |τs (x + w * y) - τs x| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul]; gcongr
  rw [abs_div, abs_of_pos hw0, div_le_iff₀ hw0]
  have hK := rpow_sum_bound hq x y
  have hRq0 : 0 ≤ R ^ q := Real.rpow_nonneg hR0 q
  have hyR : |y| ≤ R := by have := abs_nonneg x; simp only [R]; linarith
  have h1 : R ^ q * |y| ≤ R ^ q * R := by gcongr
  have h5 : C * (R ^ q * R) ≤ C * (2 ^ (q + 1) * (|x| ^ (q + 1) + |y| ^ (q + 1))) := by
    gcongr
  have hCw : 0 ≤ C * w := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hCw, mul_le_mul_of_nonneg_left h5 hw0.le]

end Bounds

/-! ## Part (i): the marginal netted fee -/

/-- Pointwise identity behind eq. (`eq:fp_netted_marginal`). -/
lemma limit_pointwise_eq {Ω : Type*} (τlin : ℝ) (τs : ℝ → ℝ) (u0 s : Ω → ℝ) (ω : Ω) :
    τlin * (if u0 ω = 0 then |s ω| else Real.sign (u0 ω) * s ω) + deriv τs (u0 ω) * s ω
      = τlin * ({ω | u0 ω ≠ 0}.indicator (fun ω => Real.sign (u0 ω) * s ω) ω)
        + τlin * ({ω | u0 ω = 0}.indicator (fun ω => |s ω|) ω) + deriv τs (u0 ω) * s ω := by
  by_cases hx : u0 ω = 0 <;> simp [hx, Set.indicator]

lemma measurableSet_ne_zero {Ω : Type*} [MeasurableSpace Ω] {u0 : Ω → ℝ} (hu0 : Measurable u0) :
    MeasurableSet {ω | u0 ω ≠ 0} := by
  have := (measurableSet_eq_fun hu0 measurable_const (g := fun _ => (0:ℝ))).compl
  simpa [Set.compl_ofPred] using this

lemma measurableSet_eq_zero {Ω : Type*} [MeasurableSpace Ω] {u0 : Ω → ℝ} (hu0 : Measurable u0) :
    MeasurableSet {ω | u0 ω = 0} :=
  measurableSet_eq_fun hu0 measurable_const

/-- Integrability of the three terms of `M(s)`. -/
lemma integrable_terms {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (C q : ℝ) (τs : ℝ → ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hg : ∀ v, |deriv τs v| ≤ C * (1 + |v| ^ q))
    (u0 s : Ω → ℝ) (hu0 : Measurable u0) (hs : Measurable s)
    (hu0q : Integrable (fun ω => |u0 ω| ^ (q + 1)) P)
    (hsq : Integrable (fun ω => |s ω| ^ (q + 1)) P) :
    Integrable (fun ω => Real.sign (u0 ω) * s ω) P ∧
    Integrable ({ω | u0 ω ≠ 0}.indicator (fun ω => Real.sign (u0 ω) * s ω)) P ∧
    Integrable ({ω | u0 ω = 0}.indicator (fun ω => |s ω|)) P ∧
    Integrable (fun ω => deriv τs (u0 ω) * s ω) P := by
  have hsa := integrable_abs_of_rpow hq hs hsq
  have hA : Integrable (fun ω => Real.sign (u0 ω) * s ω) P := by
    refine hsa.mono' ((measurable_sign.comp hu0).mul hs).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Real.sign (u0 ω)| * |s ω| ≤ 1 * |s ω| := by gcongr; exact abs_sign_le_one _
      _ = |s ω| := one_mul _
  refine ⟨hA, hA.indicator (measurableSet_ne_zero hu0),
    hsa.indicator (measurableSet_eq_zero hu0), ?_⟩
  have hK : Integrable (fun ω => 2 ^ (q + 1) * (|u0 ω| ^ (q + 1) + |s ω| ^ (q + 1))) P :=
    (hu0q.add hsq).const_mul _
  refine ((hsa.const_mul C).add (hK.const_mul C)).mono'
    (((measurable_deriv τs).comp hu0).mul hs).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  set x := u0 ω; set y := s ω
  set R := |x| + |y|
  have hR0 : 0 ≤ R := by positivity
  have hK' := rpow_sum_bound hq x y
  have hxR : |x| ≤ R := by have := abs_nonneg y; simp only [R]; linarith
  have hyR : |y| ≤ R := by have := abs_nonneg x; simp only [R]; linarith
  have hxq : |x| ^ q ≤ R ^ q := Real.rpow_le_rpow (abs_nonneg _) hxR hq
  have hRq0 : 0 ≤ |x| ^ q := Real.rpow_nonneg (abs_nonneg _) q
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |deriv τs x| * |y| ≤ C * (1 + |x| ^ q) * |y| := by
    gcongr; exact hg x
  have h2 : |x| ^ q * |y| ≤ R ^ q * R := by gcongr
  have h3 : C * (R ^ q * R) ≤ C * (2 ^ (q + 1) * (|x| ^ (q + 1) + |y| ^ (q + 1))) := by
    gcongr
  have h4 : C * (|x| ^ q * |y|) ≤ C * (R ^ q * R) := by gcongr
  simp only [Pi.add_apply]
  nlinarith

/-- **Proposition `prop:fp_atom` (i), marginal netted fee.**

For `τ = τ_lin |·| + τ_smooth` with `τ_smooth` differentiable and
`|τ_smooth'(v)| ≤ C (1 + |v|^q)`, and `u₀, s ∈ L^{q+1}(P)` with `P` a probability measure,
the right derivative at `w = 0` of `w ↦ E[τ(u₀ + w s)]` exists and equals
`M(s) = τ_lin E[sgn(u₀) s 1{u₀≠0}] + τ_lin E[|s| 1{u₀=0}] + E[τ_smooth'(u₀) s]`,
for an arbitrary `p_atom = P(u₀ = 0) ∈ [0,1]`.

Differences from the paper's hypotheses (in the direction of a *stronger* Lean result):
* convexity of `τ_smooth`, `τ_smooth(0) = 0`, `τ_smooth'(0) = 0` and the sign `τ_lin ≥ 0` are not
  needed for (i) and are not assumed; `C¹` is weakened to differentiability;
* the dominance bound is used in the derivative-growth form `|τ_smooth'(v)| ≤ C(1+|v|^q)`, which is
  the form the paper's own proof of (i) uses. `fp_atom_i_marginal_paper_hyps` below restates (i)
  with the paper's hypotheses (convex `C¹` `τ_smooth`, `τ_smooth(0)=τ_smooth'(0)=0`, dominance
  bound `|τ_smooth(u)| ≤ C(1+|u|^q)|u|`), deriving the growth form.
* the proof uses dominated convergence (mean-value bound) instead of the paper's monotone
  convergence; the conclusion is the same. -/
theorem fp_atom_i_marginal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τlin C q : ℝ) (τs : ℝ → ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hd : Differentiable ℝ τs) (hg : ∀ v, |deriv τs v| ≤ C * (1 + |v| ^ q))
    (u0 s : Ω → ℝ) (hu0 : Measurable u0) (hs : Measurable s)
    (hu0q : Integrable (fun ω => |u0 ω| ^ (q + 1)) P)
    (hsq : Integrable (fun ω => |s ω| ^ (q + 1)) P) :
    Tendsto (fun w : ℝ => ((∫ ω, fee τlin τs (u0 ω + w * s ω) ∂P)
        - ∫ ω, fee τlin τs (u0 ω) ∂P) / w) (𝓝[>] 0)
      (𝓝 (marginalNettedFee P τlin τs u0 s)) := by
  have hτc : Continuous (fee τlin τs) :=
    (continuous_const.mul continuous_abs).add hd.continuous
  have hu0a := integrable_abs_of_rpow hq hu0 hu0q
  have hsa := integrable_abs_of_rpow hq hs hsq
  have hK : Integrable (fun ω => 2 ^ (q + 1) * (|u0 ω| ^ (q + 1) + |s ω| ^ (q + 1))) P :=
    (hu0q.add hsq).const_mul _
  have hint : ∀ w : ℝ, |w| ≤ 1 → Integrable (fun ω => fee τlin τs (u0 ω + w * s ω)) P := by
    intro w hw
    have hmeas : Measurable (fun ω => fee τlin τs (u0 ω + w * s ω)) :=
      hτc.measurable.comp (hu0.add (hs.const_mul w))
    refine Integrable.mono'
      ((((hu0a.add hsa).const_mul (|τlin| + C)).add (integrable_const |τs 0|)).add
        (hK.const_mul C)) hmeas.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact fee_bound τlin hC hq hd hg (u0 ω) (s ω) w hw
  have hint0 : Integrable (fun ω => fee τlin τs (u0 ω)) P := by
    simpa using hint 0 (by simp)
  have hlim : Tendsto (fun w => ∫ ω, (fee τlin τs (u0 ω + w * s ω) - fee τlin τs (u0 ω)) / w ∂P)
      (𝓝[>] 0) (𝓝 (∫ ω, (τlin * (if u0 ω = 0 then |s ω| else Real.sign (u0 ω) * s ω)
        + deriv τs (u0 ω) * s ω) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => (|τlin| + C) * |s ω| + C * (2 ^ (q + 1) * (|u0 ω| ^ (q + 1) + |s ω| ^ (q + 1))))
      ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun w =>
        (((hτc.measurable.comp (hu0.add (hs.const_mul w))).sub
          (hτc.measurable.comp hu0)).div_const w).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with w hw
      exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact quot_bound τlin hC hq hd hg (u0 ω) (s ω) w hw.1 hw.2
    · exact (hsa.const_mul _).add (hK.const_mul C)
    · exact Eventually.of_forall fun ω => by
        have := ((abs_quot_tendsto (u0 ω) (s ω)).const_mul τlin).add
          (smooth_quot_tendsto hd (u0 ω) (s ω))
        refine this.congr' (Eventually.of_forall fun w => ?_)
        simp only [fee]; ring
  have hM : ∫ ω, (τlin * (if u0 ω = 0 then |s ω| else Real.sign (u0 ω) * s ω)
        + deriv τs (u0 ω) * s ω) ∂P = marginalNettedFee P τlin τs u0 s := by
    obtain ⟨_, hA, hB, hD⟩ := integrable_terms P C q τs hC hq hg u0 s hu0 hs hu0q hsq
    rw [integral_congr_ae (Eventually.of_forall fun ω => limit_pointwise_eq τlin τs u0 s ω)]
    have e1 := integral_add (μ := P) ((hA.const_mul τlin).add (hB.const_mul τlin)) hD
    have e2 := integral_add (μ := P) (hA.const_mul τlin) (hB.const_mul τlin)
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2, integral_const_mul, integral_const_mul]
    rfl
  rw [← hM]
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with w hw
  have hw' : |w| ≤ 1 := by rw [abs_of_pos hw.1]; exact hw.2
  rw [integral_div, integral_sub (hint w hw') hint0]

/-! ## Paper hypotheses imply the derivative-growth bound -/

lemma rpow_le_one_add_rpow {q x : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) : x ^ q ≤ 1 + x ^ (q + 1) := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h hq; have := Real.rpow_nonneg hx (q + 1); linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (show q ≤ q + 1 by linarith); linarith

/-- From the paper's hypotheses on `τ_smooth` (convex, differentiable, `τ_smooth(0) = 0`,
`τ_smooth'(0) = 0`, dominance bound `|τ_smooth(u)| ≤ C(1+|u|^q)|u|`, i.e. `|τ(u)/u| ≤ C(1+|u|^q)`)
one gets the derivative-growth bound `|τ_smooth'(v)| ≤ 2^(q+1) C (1+|v|^q)`.
This is the step "as shown in the proof of Proposition `prop:fp_richness`(ii)" used in the
paper's proof of `prop:fp_atom`(i). -/
lemma deriv_growth_of_dominance {τs : ℝ → ℝ} {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hconv : ConvexOn ℝ univ τs) (hd : Differentiable ℝ τs) (h0 : τs 0 = 0)
    (hd0 : deriv τs 0 = 0) (hdom : ∀ u, |τs u| ≤ C * (1 + |u| ^ q) * |u|) (v : ℝ) :
    |deriv τs v| ≤ 2 ^ (q + 1) * C * (1 + |v| ^ q) := by
  have hmono := hconv.monotoneOn_deriv (fun x _ => hd x)
  have h2q : (2 : ℝ) ^ (q + 1) = 2 ^ q * 2 := Real.rpow_add_one (by norm_num) q
  have h2q1 : (1 : ℝ) ≤ 2 ^ q := Real.one_le_rpow (by norm_num) hq
  have hvq : 0 ≤ |v| ^ q := Real.rpow_nonneg (abs_nonneg v) q
  have h2v : |2 * v| ^ q = 2 ^ q * |v| ^ q := by
    rw [abs_mul, abs_two]; exact Real.mul_rpow (by norm_num) (abs_nonneg v)
  -- the common bound `τs(2v) ≤ 2|v| C (1 + 2^q |v|^q)`
  have hdom2 : τs (2 * v) ≤ C * (1 + 2 ^ q * |v| ^ q) * (2 * |v|) := by
    have := hdom (2 * v); rw [h2v, abs_mul, abs_two] at this
    exact (le_abs_self _).trans this
  have hfinal : C * (1 + 2 ^ q * |v| ^ q) * 2 ≤ 2 ^ (q + 1) * C * (1 + |v| ^ q) := by
    rw [h2q]; nlinarith [mul_nonneg hC hvq, mul_nonneg (mul_nonneg hC hvq) (sub_nonneg.2 h2q1)]
  rcases lt_trichotomy v 0 with hv | hv | hv
  · -- v < 0
    have hle : deriv τs v ≤ 0 := by
      have := hmono (mem_univ v) (mem_univ 0) hv.le; rwa [hd0] at this
    have hpos : 0 ≤ τs v := by
      have := hconv.slope_le_deriv (mem_univ v) (mem_univ 0) hv (hd 0)
      rw [slope_def_field, hd0, h0] at this
      have h' : (0 - τs v) / (0 - v) = τs v / v := by
        rw [zero_sub, zero_sub, neg_div_neg_eq]
      rw [h'] at this
      by_contra hc; push Not at hc
      have : 0 < τs v / v := div_pos_of_neg_of_neg hc hv
      linarith
    have hlow := hconv.slope_le_deriv (mem_univ (2 * v)) (mem_univ v) (by linarith) (hd v)
    rw [slope_def_field] at hlow
    have hden : v - 2 * v = |v| := by rw [abs_of_neg hv]; ring
    rw [hden] at hlow
    have habs : 0 < |v| := abs_pos.mpr hv.ne
    have : -(C * (1 + 2 ^ q * |v| ^ q) * 2) ≤ deriv τs v := by
      refine le_trans ?_ hlow
      rw [le_div_iff₀ habs]; nlinarith
    rw [abs_of_nonpos hle]; linarith
  · subst hv; rw [hd0, abs_zero]; positivity
  · -- v > 0
    have hge : 0 ≤ deriv τs v := by
      have := hmono (mem_univ 0) (mem_univ v) hv.le; rwa [hd0] at this
    have hpos : 0 ≤ τs v := by
      have := hconv.deriv_le_slope (mem_univ 0) (mem_univ v) hv (hd 0)
      rw [slope_def_field, hd0, h0, sub_zero, sub_zero] at this
      exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 hv))
    have hup := hconv.deriv_le_slope (mem_univ v) (mem_univ (2 * v)) (by linarith) (hd v)
    rw [slope_def_field] at hup
    have hden : 2 * v - v = |v| := by rw [abs_of_pos hv]; ring
    rw [hden] at hup
    have habs : 0 < |v| := abs_pos.mpr hv.ne'
    have : deriv τs v ≤ C * (1 + 2 ^ q * |v| ^ q) * 2 := by
      refine hup.trans ?_
      rw [div_le_iff₀ habs]; nlinarith
    rw [abs_of_nonneg hge]; linarith

/-- **Proposition `prop:fp_atom` (i) with exactly the paper's hypotheses on the fee.**
`τ = τ_lin|·| + τ_smooth` with `τ_smooth` convex, differentiable (the paper: `C¹`),
`τ_smooth(0) = τ_smooth'(0) = 0`, and the dominance bound of Main Theorem 2.5,
`|τ_smooth(u)| ≤ C(1+|u|^q)|u|`; `u₀, s ∈ L^{q+1}(P)`. No gap. -/
theorem fp_atom_i_marginal_paper_hyps {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τlin C q : ℝ) (τs : ℝ → ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hconv : ConvexOn ℝ univ τs) (hd : Differentiable ℝ τs) (h0 : τs 0 = 0)
    (hd0 : deriv τs 0 = 0) (hdom : ∀ u, |τs u| ≤ C * (1 + |u| ^ q) * |u|)
    (u0 s : Ω → ℝ) (hu0 : Measurable u0) (hs : Measurable s)
    (hu0q : Integrable (fun ω => |u0 ω| ^ (q + 1)) P)
    (hsq : Integrable (fun ω => |s ω| ^ (q + 1)) P) :
    Tendsto (fun w : ℝ => ((∫ ω, fee τlin τs (u0 ω + w * s ω) ∂P)
        - ∫ ω, fee τlin τs (u0 ω) ∂P) / w) (𝓝[>] 0)
      (𝓝 (marginalNettedFee P τlin τs u0 s)) :=
  fp_atom_i_marginal P τlin (2 ^ (q + 1) * C) q τs (by positivity) hq hd
    (fun v => by
      have := deriv_growth_of_dominance hC hq hconv hd h0 hd0 hdom v
      simpa [mul_assoc] using this)
    u0 s hu0 hs hu0q hsq

/-- **Proposition `prop:fp_atom` (i), awakening criterion.** If the gross objective has right
derivative `g` at `0` and the sleeve's net objective under netted assessment is
`Π(w) = Π^gross(w) - E[τ(u₀ + w s)]`, then `D₊Π(0) = g - M(s)`; hence (Main Assumption 2.4,
awakening iff `D₊Π(0) > 0`) the sleeve awakens iff `g > M(s)`. -/
theorem fp_atom_i_awakening {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τlin C q : ℝ) (τs : ℝ → ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hd : Differentiable ℝ τs) (hg : ∀ v, |deriv τs v| ≤ C * (1 + |v| ^ q))
    (u0 s : Ω → ℝ) (hu0 : Measurable u0) (hs : Measurable s)
    (hu0q : Integrable (fun ω => |u0 ω| ^ (q + 1)) P)
    (hsq : Integrable (fun ω => |s ω| ^ (q + 1)) P)
    (Pigross : ℝ → ℝ) (g : ℝ)
    (hgross : Tendsto (fun w => (Pigross w - Pigross 0) / w) (𝓝[>] 0) (𝓝 g)) :
    Tendsto (fun w : ℝ =>
        ((Pigross w - ∫ ω, fee τlin τs (u0 ω + w * s ω) ∂P)
          - (Pigross 0 - ∫ ω, fee τlin τs (u0 ω + 0 * s ω) ∂P)) / w) (𝓝[>] 0)
      (𝓝 (g - marginalNettedFee P τlin τs u0 s)) ∧
    (0 < g - marginalNettedFee P τlin τs u0 s ↔ marginalNettedFee P τlin τs u0 s < g) := by
  refine ⟨?_, sub_pos⟩
  have h := hgross.sub (fp_atom_i_marginal P τlin C q τs hC hq hd hg u0 s hu0 hs hu0q hsq)
  refine h.congr' (Eventually.of_forall fun w => ?_)
  simp only [zero_mul, add_zero]; ring

/-! ## Part (ii): spread twins -/

/-- **Proposition `prop:fp_atom` (ii), the marginal fee of a spread twin.** If `s` is
independent of `u₀` and `E[s] = 0`, then `M(s) = τ_lin p_atom μ_s` with
`p_atom = P(u₀ = 0)` and `μ_s = E|s|`. -/
theorem fp_atom_ii_spread_marginal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τlin : ℝ) (τs : ℝ → ℝ)
    (u0 s : Ω → ℝ) (hu0 : Measurable u0) (hs : Measurable s)
    (hind : IndepFun u0 s P) (hmean : ∫ ω, s ω ∂P = 0) :
    marginalNettedFee P τlin τs u0 s = τlin * P.real {ω | u0 ω = 0} * ∫ ω, |s ω| ∂P := by
  unfold marginalNettedFee
  -- term 1
  have e1 : (fun ω => {ω | u0 ω ≠ 0}.indicator (fun ω => Real.sign (u0 ω) * s ω) ω)
      = fun ω => Real.sign (u0 ω) * s ω := by
    funext ω; by_cases h : u0 ω = 0 <;> simp [Set.indicator, h]
  have t1 : ∫ ω, Real.sign (u0 ω) * s ω ∂P = 0 := by
    have := (hind.comp measurable_sign measurable_id).integral_mul_eq_mul_integral
      (measurable_sign.comp hu0).aestronglyMeasurable hs.aestronglyMeasurable
    simp only [Pi.mul_apply, Function.comp, id] at this
    rw [this, hmean, mul_zero]
  -- term 2
  have e2 : (fun ω => {ω | u0 ω = 0}.indicator (fun ω => |s ω|) ω)
      = fun ω => ({0} : Set ℝ).indicator 1 (u0 ω) * |s ω| := by
    funext ω; by_cases h : u0 ω = 0 <;> simp [Set.indicator, h]
  have hmi : Measurable (({0} : Set ℝ).indicator (1 : ℝ → ℝ)) :=
    measurable_one.indicator (measurableSet_singleton 0)
  have t2 : ∫ ω, ({0} : Set ℝ).indicator 1 (u0 ω) * |s ω| ∂P
      = P.real {ω | u0 ω = 0} * ∫ ω, |s ω| ∂P := by
    have := (hind.comp hmi measurable_abs).integral_mul_eq_mul_integral
      (hmi.comp hu0).aestronglyMeasurable hs.abs.aestronglyMeasurable
    simp only [Pi.mul_apply, Function.comp] at this
    rw [this]
    congr 1
    have : (fun ω => ({0} : Set ℝ).indicator (1 : ℝ → ℝ) (u0 ω))
        = {ω | u0 ω = 0}.indicator 1 := by
      funext ω; by_cases h : u0 ω = 0 <;> simp [Set.indicator, h]
    rw [this, integral_indicator_one (measurableSet_eq_zero hu0)]
  -- term 3
  have t3 : ∫ ω, deriv τs (u0 ω) * s ω ∂P = 0 := by
    have := (hind.comp (measurable_deriv τs) measurable_id).integral_mul_eq_mul_integral
      ((measurable_deriv τs).comp hu0).aestronglyMeasurable hs.aestronglyMeasurable
    simp only [Pi.mul_apply, Function.comp, id] at this
    rw [this, hmean, mul_zero]
  rw [e1, e2, t1, t2, t3]; ring

/-- **Proposition `prop:fp_atom` (ii), awakening of a spread twin.** With `μ_s > 0`, a spread
twin awakens (`g > M(s)`) iff `g/μ_s > τ_lin p_atom`. -/
theorem fp_atom_ii_spread_awakens_iff (g τlin p μs : ℝ) (hμ : 0 < μs) :
    τlin * p * μs < g ↔ τlin * p < g / μs := by
  rw [lt_div_iff₀ hμ]

/-- **Proposition `prop:fp_atom` (ii), kink inflation `τ_lin ≥ ḡ / p_atom` (eq. `eq:fp_kink_inflation`).**

A family `s i` (`i : ι`) of spread twins (each independent of `u₀`, mean zero, `μ_i = E|s_i| > 0`),
with marginal profitabilities `g i`, whose normalized profitabilities `g i / μ_i` have least upper
bound `ḡ > 0`. Hypothesis `hlock` says that every one of them stays locked under the netted rule,
`g i ≤ M(s_i)` (the paper: "By (H1), (C) requires every twin in the class to stay locked"; that
step from (H1)+(C) to `hlock` is the interface to Main Theorem 2.8 and is taken as the hypothesis).
Conclusions: `ḡ ≤ τ_lin p_atom`; consequently `p_atom ≠ 0` ("no netted rule satisfies (C) if
`p_atom = 0`") and, when `τ_lin`-side division is meaningful, `τ_lin ≥ ḡ / p_atom`.
Twin-class membership (dormancy at baseline, admissibility) is not modelled: only the lock
inequalities it implies are used, exactly as in the paper's proof. -/
theorem fp_atom_ii_kink_inflation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τlin : ℝ) (τs : ℝ → ℝ) (u0 : Ω → ℝ) (hu0 : Measurable u0)
    {ι : Type*} (s : ι → Ω → ℝ) (hs : ∀ i, Measurable (s i))
    (hind : ∀ i, IndepFun u0 (s i) P) (hmean : ∀ i, ∫ ω, s i ω ∂P = 0)
    (hμ : ∀ i, 0 < ∫ ω, |s i ω| ∂P) (g : ι → ℝ) (gbar : ℝ) (hgbar : 0 < gbar)
    (hsup : IsLUB (range fun i => g i / ∫ ω, |s i ω| ∂P) gbar)
    (hlock : ∀ i, g i ≤ marginalNettedFee P τlin τs u0 (s i)) :
    gbar ≤ τlin * P.real {ω | u0 ω = 0} ∧ P.real {ω | u0 ω = 0} ≠ 0 ∧
      gbar / P.real {ω | u0 ω = 0} ≤ τlin := by
  set p := P.real {ω | u0 ω = 0}
  have hb : ∀ i, g i / ∫ ω, |s i ω| ∂P ≤ τlin * p := by
    intro i
    have := hlock i
    rw [fp_atom_ii_spread_marginal P τlin τs u0 (s i) hu0 (hs i) (hind i) (hmean i)] at this
    rw [div_le_iff₀ (hμ i)]; exact this
  have h1 : gbar ≤ τlin * p := hsup.2 (by rintro _ ⟨i, rfl⟩; exact hb i)
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hpne : p ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; linarith
  refine ⟨h1, hpne, ?_⟩
  rw [div_le_iff₀ (lt_of_le_of_ne hp0 (Ne.symm hpne))]; linarith

/-! ## Part (iii): conditioning twins -/

/-- **Proposition `prop:fp_atom` (iii), first claim.** For a conditioning twin (`s = 0` on
`{u₀ = 0}`) the atom term vanishes and `M(s) = E[τ'(u₀) s]` with
`τ'(u₀) := τ_lin sgn(u₀) + τ_smooth'(u₀)`, whatever `p_atom`. -/
theorem fp_atom_iii_conditioning_marginal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τlin C q : ℝ) (τs : ℝ → ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hg : ∀ v, |deriv τs v| ≤ C * (1 + |v| ^ q))
    (u0 s : Ω → ℝ) (hu0 : Measurable u0) (hs : Measurable s)
    (hu0q : Integrable (fun ω => |u0 ω| ^ (q + 1)) P)
    (hsq : Integrable (fun ω => |s ω| ^ (q + 1)) P)
    (hcond : ∀ ω, u0 ω = 0 → s ω = 0) :
    marginalNettedFee P τlin τs u0 s
      = ∫ ω, (τlin * Real.sign (u0 ω) + deriv τs (u0 ω)) * s ω ∂P := by
  obtain ⟨hA0, -, -, hD⟩ := integrable_terms P C q τs hC hq hg u0 s hu0 hs hu0q hsq
  unfold marginalNettedFee
  have e1 : (fun ω => {ω | u0 ω ≠ 0}.indicator (fun ω => Real.sign (u0 ω) * s ω) ω)
      = fun ω => Real.sign (u0 ω) * s ω := by
    funext ω; by_cases h : u0 ω = 0 <;> simp [Set.indicator, h]
  have e2 : (fun ω => {ω | u0 ω = 0}.indicator (fun ω => |s ω|) ω) = fun _ => 0 := by
    funext ω; by_cases h : u0 ω = 0 <;> simp [Set.indicator, h, hcond ω]
  rw [e1, e2, integral_zero, mul_zero, add_zero]
  have : (fun ω => (τlin * Real.sign (u0 ω) + deriv τs (u0 ω)) * s ω)
      = fun ω => τlin * (Real.sign (u0 ω) * s ω) + deriv τs (u0 ω) * s ω := by
    funext ω; ring
  rw [this, integral_add (hA0.const_mul τlin) hD, integral_const_mul]

/-- For convex differentiable `τ_smooth` with `τ_smooth'(0) = 0`, `τ_smooth'(x) sgn(x) = |τ_smooth'(x)|`. -/
lemma deriv_mul_sign_eq_abs {τs : ℝ → ℝ} (hconv : ConvexOn ℝ univ τs) (hd : Differentiable ℝ τs)
    (hd0 : deriv τs 0 = 0) (x : ℝ) : deriv τs x * Real.sign x = |deriv τs x| := by
  have hmono := hconv.monotoneOn_deriv (fun x _ => hd x)
  rcases lt_trichotomy x 0 with h | h | h
  · have : deriv τs x ≤ 0 := by
      have := hmono (mem_univ x) (mem_univ 0) h.le; rwa [hd0] at this
    rw [Real.sign_of_neg h, abs_of_nonpos this]; ring
  · subst h; simp [hd0]
  · have : 0 ≤ deriv τs x := by
      have := hmono (mem_univ 0) (mem_univ x) h.le; rwa [hd0] at this
    rw [Real.sign_of_pos h, abs_of_nonneg this]; ring

/-- **Proposition `prop:fp_atom` (iii), the fee-saving conditioning twin.**

Take `s̃ := -c sgn(u₀) 1_G`, `G := {u₀ ≠ 0}`, `c > 0`. Under the fee hypotheses of the trilemma
(`τ_smooth` convex, differentiable, `τ_smooth'(0) = 0`, derivative growth bound) and `u₀ ∈ L^{q+1}`:
1. `s̃` is a conditioning twin and the right derivative of `E[τ(u₀ + w s̃)]` at `0` equals
   `M(s̃) = -c E[(τ_lin + |τ_smooth'(u₀)|) 1_G]`;
2. if predictability is confined to the idle set (`ρ_τ = 0` a.s. on `G`), then
   `g = E[s̃ ρ_τ] = 0`; at a first-order efficient baseline (`ρ̃₀ = 0` a.s.) `g(s̃; P₀) = E[s̃ ρ̃₀] = 0`
   (dormant at baseline);
3. if `E[(τ_lin + |τ_smooth'(u₀)|) 1_G] > 0`, then `M(s̃) < 0` and `D₊Π = g - M(s̃) > 0` (it awakens).

Gap / correction relative to the paper: the paper asserts `M(s̃) < 0` with no further condition.
That strict inequality needs `E[(τ_lin + |τ_smooth'(u₀)|) 1_G] > 0`, which holds e.g. when
`τ_lin > 0` and `p_atom < 1` (see `fp_atom_iii_fee_saving_twin_lin`), but fails e.g. for
`τ ≡ 0`, or `τ_lin = 0` with `τ_smooth' = 0` on the range of `u₀`. Profitabilities are modelled by
the linear representation (P1)/eq. (`eq:fp_linear`): `g = E[s ρ_τ]`, `g(·;P₀) = E[s ρ̃₀]`; the
class bound and admissibility (`H`-measurability) are not modelled. -/
theorem fp_atom_iii_fee_saving_twin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τlin C q : ℝ) (τs : ℝ → ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hconv : ConvexOn ℝ univ τs) (hd : Differentiable ℝ τs) (hd0 : deriv τs 0 = 0)
    (hg : ∀ v, |deriv τs v| ≤ C * (1 + |v| ^ q))
    (u0 : Ω → ℝ) (hu0 : Measurable u0) (hu0q : Integrable (fun ω => |u0 ω| ^ (q + 1)) P)
    (c : ℝ) (hc : 0 < c) (ρτ ρ0 : Ω → ℝ)
    (hidle : ∀ᵐ ω ∂P, u0 ω ≠ 0 → ρτ ω = 0) (heff : ∀ᵐ ω ∂P, ρ0 ω = 0) :
    let st : Ω → ℝ := {ω | u0 ω ≠ 0}.indicator (fun ω => -c * Real.sign (u0 ω))
    (∀ ω, u0 ω = 0 → st ω = 0) ∧
    Tendsto (fun w : ℝ => ((∫ ω, fee τlin τs (u0 ω + w * st ω) ∂P)
        - ∫ ω, fee τlin τs (u0 ω) ∂P) / w) (𝓝[>] 0)
      (𝓝 (marginalNettedFee P τlin τs u0 st)) ∧
    marginalNettedFee P τlin τs u0 st
      = -c * ∫ ω, {ω | u0 ω ≠ 0}.indicator (fun ω => τlin + |deriv τs (u0 ω)|) ω ∂P ∧
    ∫ ω, st ω * ρ0 ω ∂P = 0 ∧ ∫ ω, st ω * ρτ ω ∂P = 0 ∧
    (0 < ∫ ω, {ω | u0 ω ≠ 0}.indicator (fun ω => τlin + |deriv τs (u0 ω)|) ω ∂P →
      marginalNettedFee P τlin τs u0 st < 0 ∧
      0 < (∫ ω, st ω * ρτ ω ∂P) - marginalNettedFee P τlin τs u0 st) := by
  intro st
  have hG := measurableSet_ne_zero hu0
  have hstm : Measurable st :=
    (measurable_const.mul (measurable_sign.comp hu0)).indicator hG
  have hstb : ∀ ω, |st ω| ≤ c := by
    intro ω
    by_cases h : u0 ω = 0
    · simp [st, h, hc.le]
    · have hmem : ω ∈ {ω | u0 ω ≠ 0} := h
      simp only [st]
      rw [Set.indicator_of_mem hmem, abs_mul, abs_neg, abs_of_pos hc]
      calc c * |Real.sign (u0 ω)| ≤ c * 1 := by gcongr; exact abs_sign_le_one _
        _ = c := mul_one c
  have hstq : Integrable (fun ω => |st ω| ^ (q + 1)) P := by
    refine (integrable_const (c ^ (q + 1))).mono'
      ((hstm.abs).pow_const _).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hstb ω) (by linarith)
  have hcondt : ∀ ω, u0 ω = 0 → st ω = 0 := by
    intro ω h; simp [st, h]
  have hM : marginalNettedFee P τlin τs u0 st
      = -c * ∫ ω, {ω | u0 ω ≠ 0}.indicator (fun ω => τlin + |deriv τs (u0 ω)|) ω ∂P := by
    rw [fp_atom_iii_conditioning_marginal P τlin C q τs hC hq hg u0 st hu0 hstm hu0q hstq hcondt,
      ← integral_const_mul]
    congr 1; funext ω
    by_cases h : u0 ω = 0
    · simp [st, Set.indicator, h]
    · have hmem : ω ∈ {ω | u0 ω ≠ 0} := h
      simp only [st]
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      have hs2 : Real.sign (u0 ω) * Real.sign (u0 ω) = 1 := by
        rcases lt_or_gt_of_ne h with h' | h'
        · simp [Real.sign_of_neg h']
        · simp [Real.sign_of_pos h']
      have := deriv_mul_sign_eq_abs hconv hd hd0 (u0 ω)
      rw [← this]
      linear_combination (-c * τlin) * hs2
  have h0 : ∫ ω, st ω * ρ0 ω ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [heff] with ω hω; simp [hω]
  have hτ : ∫ ω, st ω * ρτ ω ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hidle] with ω hω
    by_cases h : u0 ω = 0
    · simp [hcondt ω h]
    · simp [hω h]
  refine ⟨hcondt, fp_atom_i_marginal P τlin C q τs hC hq hd hg u0 st hu0 hstm hu0q hstq, hM,
    h0, hτ, fun hpos => ?_⟩
  have hneg : marginalNettedFee P τlin τs u0 st < 0 := by
    rw [hM]; nlinarith
  exact ⟨hneg, by rw [hτ]; linarith⟩

/-- **Proposition `prop:fp_atom` (iii), fee-saving twin with `τ_lin > 0` and `p_atom < 1`.**
Under `τ_lin > 0` and `P(u₀ ≠ 0) > 0` (i.e. `p_atom < 1`), the positivity hypothesis of
`fp_atom_iii_fee_saving_twin` holds, so `M(s̃) < 0` and `D₊Π = g - M(s̃) > 0`. -/
theorem fp_atom_iii_fee_saving_twin_lin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τlin C q : ℝ) (τs : ℝ → ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hg : ∀ v, |deriv τs v| ≤ C * (1 + |v| ^ q))
    (u0 : Ω → ℝ) (hu0 : Measurable u0) (hu0q : Integrable (fun ω => |u0 ω| ^ (q + 1)) P)
    (hτlin : 0 < τlin) (hatom : 0 < P {ω | u0 ω ≠ 0}) :
    0 < ∫ ω, {ω | u0 ω ≠ 0}.indicator (fun ω => τlin + |deriv τs (u0 ω)|) ω ∂P := by
  have hG := measurableSet_ne_zero hu0
  have hu0a := integrable_abs_of_rpow hq hu0 hu0q
  have hint : Integrable (fun ω => τlin + |deriv τs (u0 ω)|) P := by
    refine (integrable_const τlin).add ?_
    refine ((integrable_const C).add ((integrable_const C).add (hu0q.const_mul C))).mono'
      ((measurable_deriv τs).comp hu0).abs.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := hg (u0 ω)
    have h2 := rpow_le_one_add_rpow hq (abs_nonneg (u0 ω))
    simp only [Pi.add_apply]
    nlinarith
  have hle : ∀ ω, {ω | u0 ω ≠ 0}.indicator (fun _ => τlin) ω
      ≤ {ω | u0 ω ≠ 0}.indicator (fun ω => τlin + |deriv τs (u0 ω)|) ω := by
    intro ω
    by_cases h : u0 ω = 0
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  have hmono := integral_mono ((integrable_const τlin).indicator hG) (hint.indicator hG) hle
  rw [integral_indicator_const _ hG, smul_eq_mul] at hmono
  have : 0 < P.real {ω | u0 ω ≠ 0} := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hatom.ne' (measure_ne_top _ _)
  nlinarith

/-! ## Proposition `prop:fp_firstorder` (iii): netted assessment with own impact -/

/-- **Proposition `prop:fp_firstorder` (iii), netted assessment with own impact (PARTIAL).**

Fee `τ = τ_lin|·| + τ_smooth` (`τ_smooth` differentiable with `|τ_smooth'(v)| ≤ C(1+|v|^q)`),
`P = P_τ`, `P_τ(u₀ = 0) = 0`. Let `Δτ(w) = E_{P^{(w)}}[τ(u₀+ws) - τ(u₀)]` be the incremental
netted fee under the induced law (the paper's charging convention). If the law shift contributes
`o(w)`, i.e. `(Δτ(w) - E_{P_τ}[τ(u₀+ws) - τ(u₀)])/w → 0` (hypothesis `hshift`), then
`Δτ(w)/w → E_{P_τ}[τ'(u₀) s]` with `τ'(u₀) = τ_lin sgn(u₀) + τ_smooth'(u₀)`; and with (B1) the net
objective `Π^gross(w) - Δτ(w)` has right derivative `g - E_{P_τ}[τ'(u₀) s]`.

Gap: the paper derives `hshift` from weak convergence of `Law_{P^{(w)}}(u₀, s)`, uniform
integrability of `|u₀|^{q+1}+|s|^{q+1}` and `P_τ(u₀=0)=0` (portmanteau + continuous mapping).
That derivation is NOT formalized: `hshift` is assumed. The trilemma consequence is not
formalized. -/
theorem fp_firstorder_iii_netted {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τlin C q : ℝ) (τs : ℝ → ℝ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hd : Differentiable ℝ τs) (hg : ∀ v, |deriv τs v| ≤ C * (1 + |v| ^ q))
    (u0 s : Ω → ℝ) (hu0 : Measurable u0) (hs : Measurable s)
    (hu0q : Integrable (fun ω => |u0 ω| ^ (q + 1)) P)
    (hsq : Integrable (fun ω => |s ω| ^ (q + 1)) P)
    (hnull : P {ω | u0 ω = 0} = 0) (Δτ : ℝ → ℝ)
    (hshift : Tendsto (fun w => (Δτ w - ((∫ ω, fee τlin τs (u0 ω + w * s ω) ∂P)
        - ∫ ω, fee τlin τs (u0 ω) ∂P)) / w) (𝓝[>] 0) (𝓝 0))
    (Pigross : ℝ → ℝ) (g : ℝ)
    (hB1 : Tendsto (fun w => (Pigross w - Pigross 0) / w) (𝓝[>] 0) (𝓝 g)) (hΔ0 : Δτ 0 = 0) :
    Tendsto (fun w => Δτ w / w) (𝓝[>] 0)
      (𝓝 (∫ ω, (τlin * Real.sign (u0 ω) + deriv τs (u0 ω)) * s ω ∂P)) ∧
    Tendsto (fun w => ((Pigross w - Δτ w) - (Pigross 0 - Δτ 0)) / w) (𝓝[>] 0)
      (𝓝 (g - ∫ ω, (τlin * Real.sign (u0 ω) + deriv τs (u0 ω)) * s ω ∂P)) := by
  obtain ⟨hA0, -, hB, hD⟩ := integrable_terms P C q τs hC hq hg u0 s hu0 hs hu0q hsq
  have hM : marginalNettedFee P τlin τs u0 s
      = ∫ ω, (τlin * Real.sign (u0 ω) + deriv τs (u0 ω)) * s ω ∂P := by
    unfold marginalNettedFee
    have e1 : (fun ω => {ω | u0 ω ≠ 0}.indicator (fun ω => Real.sign (u0 ω) * s ω) ω)
        = fun ω => Real.sign (u0 ω) * s ω := by
      funext ω; by_cases h : u0 ω = 0 <;> simp [Set.indicator, h]
    have e2 : ∫ ω, {ω | u0 ω = 0}.indicator (fun ω => |s ω|) ω ∂P = 0 := by
      rw [integral_indicator (measurableSet_eq_zero hu0)]
      exact setIntegral_measure_zero _ hnull
    rw [e1, e2, mul_zero, add_zero]
    have : (fun ω => (τlin * Real.sign (u0 ω) + deriv τs (u0 ω)) * s ω)
        = fun ω => τlin * (Real.sign (u0 ω) * s ω) + deriv τs (u0 ω) * s ω := by
      funext ω; ring
    rw [this, integral_add (hA0.const_mul τlin) hD, integral_const_mul]
  have h1 := (fp_atom_i_marginal P τlin C q τs hC hq hd hg u0 s hu0 hs hu0q hsq).add hshift
  rw [add_zero, hM] at h1
  have h2 : Tendsto (fun w => Δτ w / w) (𝓝[>] 0)
      (𝓝 (∫ ω, (τlin * Real.sign (u0 ω) + deriv τs (u0 ω)) * s ω ∂P)) :=
    h1.congr' (Eventually.of_forall fun w => by ring)
  refine ⟨h2, ?_⟩
  refine (hB1.sub h2).congr' (Eventually.of_forall fun w => ?_)
  rw [hΔ0]; ring

end MFNewAtom

#print axioms MFNewAtom.fp_atom_i_marginal
#print axioms MFNewAtom.fp_atom_i_marginal_paper_hyps
#print axioms MFNewAtom.fp_atom_i_awakening
#print axioms MFNewAtom.fp_atom_ii_spread_marginal
#print axioms MFNewAtom.fp_atom_ii_spread_awakens_iff
#print axioms MFNewAtom.fp_atom_ii_kink_inflation
#print axioms MFNewAtom.fp_atom_iii_conditioning_marginal
#print axioms MFNewAtom.fp_atom_iii_fee_saving_twin
#print axioms MFNewAtom.fp_atom_iii_fee_saving_twin_lin
#print axioms MFNewAtom.fp_firstorder_iii_netted
