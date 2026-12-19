import Mathlib

/-!
# First-order robustness (Supplement, Lemma `lem:fp_B1`, Proposition `prop:fp_firstorder`)

Right derivatives at `w = 0` are stated as limits of difference quotients along `w ↓ 0`
(filter `𝓝[>] 0`), which is the paper's definition of `D_+`. One-sided slopes of a fee at `0`
replace the Clarke subdifferential: for convex `τ`, `a = τ'_+(0)`, `-b = τ'_-(0)` and
`∂_C τ(0) = [τ'_-(0), τ'_+(0)] = [-b, a]`.

A family of laws `P^{(w)}` is modelled as a family of probability measures `Q w` on one sample
space with a fixed measurable signal `s`; `Q 0` plays the role of `P_τ` only where stated.
Uniform integrability of `|s| + |s|^{q+1}` under `{Q w}` is used in its standard uniform-tail
form (`UITail` below), which is exactly the form the paper's truncation proofs use.
-/

open MeasureTheory Filter Topology Set

noncomputable section

namespace MFNewFirstOrder

/-! ## Abstract right-derivative lemma -/

/-- **Abstract `o(w)` lemma.** If `f = h + e` with `e(0) = 0` and `e(w) = o(w)` as `w ↓ 0`, then
`f` and `h` have the same right derivative at `0`. This is the mechanism by which own impact and
law shifts that are `o(w)` leave `D_+Π(0)` unchanged. -/
theorem slope_add_littleO (f h e : ℝ → ℝ) (L : ℝ) (hf : ∀ w, f w = h w + e w)
    (hh : Tendsto (fun w => (h w - h 0) / w) (𝓝[>] 0) (𝓝 L)) (he0 : e 0 = 0)
    (he : Tendsto (fun w => e w / w) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun w => (f w - f 0) / w) (𝓝[>] 0) (𝓝 L) := by
  have := hh.add he
  rw [add_zero] at this
  refine this.congr' (Eventually.of_forall fun w => ?_)
  simp only [hf, he0, add_zero]; ring

/-! ## Helper lemmas -/

lemma rpow_mul_abs_le {q : ℝ} (hq : 0 ≤ q) {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1) (x : ℝ) :
    |w * x| ^ (q + 1) / w ≤ |x| ^ (q + 1) := by
  rw [abs_mul, abs_of_pos hw0, Real.mul_rpow hw0.le (abs_nonneg x),
    Real.rpow_add_one' hw0.le (by linarith), div_le_iff₀ hw0]
  have h1 : w ^ q ≤ 1 := Real.rpow_le_one hw0.le hw1 hq
  have h2 : 0 ≤ |x| ^ (q + 1) := Real.rpow_nonneg (abs_nonneg x) _
  nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hw0.le h2)]

/-- Uniform tail condition: uniform integrability of `|s| + |s|^{q+1}` under `{Q w : 0 < w ≤ 1}`
in tail form. -/
def UITail {Ω : Type*} [MeasurableSpace Ω] (Q : ℝ → Measure Ω) (s : Ω → ℝ) (q : ℝ) : Prop :=
  ∀ ε > 0, ∃ M > 0, ∀ w ∈ Ioc (0 : ℝ) 1,
    ∫ ω, {ω | M < |s ω|}.indicator (fun ω => |s ω| + |s ω| ^ (q + 1)) ω ∂Q w ≤ ε

/-- **Truncation lemma** (the common step of the proofs of Lemma `lem:fp_B1` and of
Proposition `prop:fp_firstorder`(i)). If `|h_w(x)| ≤ C(|x|+|x|^{q+1})` for `0 < w ≤ 1`,
`sup_{|x| ≤ M} |h_w(x)| → 0` as `w ↓ 0` for every `M > 0`, and `|s| + |s|^{q+1}` is uniformly
integrable under `{Q w}`, then `E_{Q w}[h_w(s)] → 0`. -/
theorem truncation_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] (Q : ℝ → Measure Ω)
    (s : Ω → ℝ) (hs : Measurable s) (q C : ℝ) (hC : 0 ≤ C) (h : ℝ → ℝ → ℝ)
    (hbound : ∀ w ∈ Ioc (0 : ℝ) 1, ∀ x, |h w x| ≤ C * (|x| + |x| ^ (q + 1)))
    (hloc : ∀ M > 0, ∀ ε > 0, ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ x, |x| ≤ M → |h w x| ≤ ε)
    (hInt : ∀ w ∈ Ioc (0 : ℝ) 1, Integrable (fun ω => |s ω| + |s ω| ^ (q + 1)) (Q w))
    [∀ w, IsProbabilityMeasure (Q w)]
    (hUI : UITail Q s q) :
    Tendsto (fun w => ∫ ω, h w (s ω) ∂Q w) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM, hMb⟩ := hUI (ε / (2 * (C + 1))) (by positivity)
  filter_upwards [hloc M hM (ε / 4) (by positivity), Ioc_mem_nhdsGT one_pos] with w hw hw1
  rw [Real.dist_eq, sub_zero]
  have hS : MeasurableSet {ω | M < |s ω|} := measurableSet_lt measurable_const hs.abs
  have hgi : Integrable (fun ω => ε / 4 + C * {ω | M < |s ω|}.indicator
      (fun ω => |s ω| + |s ω| ^ (q + 1)) ω) (Q w) :=
    (integrable_const _).add (((hInt w hw1).indicator hS).const_mul C)
  have hpt : ∀ ω, ‖h w (s ω)‖ ≤ ε / 4 + C * {ω | M < |s ω|}.indicator
      (fun ω => |s ω| + |s ω| ^ (q + 1)) ω := by
    intro ω
    rw [Real.norm_eq_abs]
    by_cases hω : M < |s ω|
    · rw [Set.indicator_of_mem (show ω ∈ {ω | M < |s ω|} from hω)]
      have := hbound w hw1 (s ω); linarith
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | M < |s ω|} from hω)]
      have := hw (s ω) (not_lt.mp hω); linarith
  have h1 := norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)
  rw [integral_add (integrable_const _) (((hInt w hw1).indicator hS).const_mul C),
    integral_const, integral_const_mul] at h1
  rw [show (Q w).real univ = 1 by simp, one_smul, Real.norm_eq_abs] at h1
  have h2 : C * ∫ ω, {ω | M < |s ω|}.indicator (fun ω => |s ω| + |s ω| ^ (q + 1)) ω ∂Q w
      ≤ C * (ε / (2 * (C + 1))) := mul_le_mul_of_nonneg_left (hMb w hw1) hC
  have h3 : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

/-! ## Lemma `lem:fp_B1` -/

/-- **Lemma `lem:fp_B1` (primitive sufficient condition for (B1)).**

`Π^gross(w) = w E_{Q w}[s R] - E_{Q w}[w s φ(w s)] - E_{Q w}[c(w s)]` with
(a) `E_{Q w}[s R] → g`; (b) `φ` continuous at `0`, `φ(0) = 0`, `|φ(v)| ≤ C(1+|v|^q)`;
(c) `c(0) = 0`, `c(v)/v → 0` as `v → 0`, `|c(v)| ≤ C(|v|+|v|^{q+1})`; and the uniform
integrability half of (B2). Conclusion: (B1), i.e. `(Π^gross(w) - Π^gross(0))/w → g`.

Differences from the paper: the weak-convergence half of (B2) is not needed by the proof and is
not assumed; uniform integrability is in uniform-tail form (`UITail`); integrability of
`|s| + |s|^{q+1}` under each `Q w` is stated explicitly; measurability of `φ`, `c` is not needed. Only the gross-profit statement (B1) is proved, not the baseline copy
("likewise at baseline"), which is the same theorem applied to the baseline family. -/
theorem fp_B1 {Ω : Type*} [MeasurableSpace Ω] (Q : ℝ → Measure Ω)
    [∀ w, IsProbabilityMeasure (Q w)] (s R : Ω → ℝ) (hs : Measurable s)
    (q C g : ℝ) (hq : 0 ≤ q) (hC : 0 ≤ C) (φ c : ℝ → ℝ)
    (hsR : Tendsto (fun w => ∫ ω, s ω * R ω ∂Q w) (𝓝[>] 0) (𝓝 g))
    (hφ0 : φ 0 = 0) (hφc : ContinuousAt φ 0) (hφb : ∀ v, |φ v| ≤ C * (1 + |v| ^ q))
    (hc0 : c 0 = 0) (hcl : Tendsto (fun v => c v / v) (𝓝[≠] 0) (𝓝 0))
    (hcb : ∀ v, |c v| ≤ C * (|v| + |v| ^ (q + 1)))
    (hInt : ∀ w ∈ Ioc (0 : ℝ) 1, Integrable (fun ω => |s ω| + |s ω| ^ (q + 1)) (Q w))
    (hUI : UITail Q s q) :
    let Pigross : ℝ → ℝ := fun w => w * ∫ ω, s ω * R ω ∂Q w
      - ∫ ω, w * s ω * φ (w * s ω) ∂Q w - ∫ ω, c (w * s ω) ∂Q w
    Tendsto (fun w => (Pigross w - Pigross 0) / w) (𝓝[>] 0) (𝓝 g) := by
  intro Pigross
  -- the two error terms
  have hT1 : Tendsto (fun w => ∫ ω, s ω * φ (w * s ω) ∂Q w) (𝓝[>] 0) (𝓝 0) := by
    refine truncation_tendsto_zero Q s hs q (2 * C) (by positivity)
      (fun w x => x * φ (w * x)) ?_ ?_ hInt hUI
    · intro w hw x
      have hwx : |w * x| ≤ |x| := by
        rw [abs_mul, abs_of_pos hw.1]; nlinarith [abs_nonneg x, hw.2]
      have h1 : |w * x| ^ q ≤ |x| ^ q := Real.rpow_le_rpow (abs_nonneg _) hwx hq
      have h2 : |x| ^ q * |x| = |x| ^ (q + 1) := (Real.rpow_add_one' (abs_nonneg x) (by linarith)).symm
      have h3 := hφb (w * x)
      rw [abs_mul]
      have h4 : |x| * |φ (w * x)| ≤ |x| * (C * (1 + |x| ^ q)) := by
        gcongr; exact h3.trans (by gcongr)
      have : 0 ≤ C * |x| := by positivity
      nlinarith [Real.rpow_nonneg (abs_nonneg x) (q + 1)]
    · intro M hM ε hε
      have hφc' := Metric.continuousAt_iff.mp hφc (ε / M) (by positivity)
      obtain ⟨δ, hδ, hδφ⟩ := hφc'
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / M by positivity)] with w hw x hx
      have hwx : |w * x| < δ := by
        rw [abs_mul, abs_of_pos hw.1]
        calc w * |x| ≤ w * M := by gcongr; exact hw.1.le
          _ < δ / M * M := by gcongr; exact hw.2
          _ = δ := by field_simp
      have := hδφ (show dist (w * x) 0 < δ by rwa [Real.dist_eq, sub_zero])
      rw [Real.dist_eq, hφ0, sub_zero] at this
      rw [abs_mul]
      calc |x| * |φ (w * x)| ≤ M * (ε / M) := by gcongr
        _ = ε := by field_simp
  have hT2 : Tendsto (fun w => ∫ ω, c (w * s ω) / w ∂Q w) (𝓝[>] 0) (𝓝 0) := by
    refine truncation_tendsto_zero Q s hs q C hC
      (fun w x => c (w * x) / w) ?_ ?_ hInt hUI
    · intro w hw x
      rw [abs_div, abs_of_pos hw.1, div_le_iff₀ hw.1]
      have h1 := hcb (w * x)
      have h2 := rpow_mul_abs_le hq hw.1 hw.2 x
      rw [div_le_iff₀ hw.1] at h2
      rw [abs_mul, abs_of_pos hw.1] at h1
      have : |w * x| ^ (q + 1) = (w * |x|) ^ (q + 1) := by rw [abs_mul, abs_of_pos hw.1]
      rw [this] at h2
      nlinarith
    · intro M hM ε hε
      rw [Metric.tendsto_nhdsWithin_nhds] at hcl
      obtain ⟨δ, hδ, hδc⟩ := hcl (ε / M) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / M by positivity)] with w hw x hx
      by_cases hx0 : x = 0
      · subst hx0; simp [hc0]; positivity
      have hwx0 : w * x ≠ 0 := mul_ne_zero hw.1.ne' hx0
      have hwx : |w * x| < δ := by
        rw [abs_mul, abs_of_pos hw.1]
        calc w * |x| ≤ w * M := by gcongr; exact hw.1.le
          _ < δ / M * M := by gcongr; exact hw.2
          _ = δ := by field_simp
      have := hδc (show w * x ∈ ({0}ᶜ : Set ℝ) from hwx0)
        (show dist (w * x) 0 < δ by rwa [Real.dist_eq, sub_zero])
      rw [Real.dist_eq, sub_zero] at this
      have heq : c (w * x) / w = x * (c (w * x) / (w * x)) := by field_simp
      rw [heq, abs_mul]
      calc |x| * |c (w * x) / (w * x)| ≤ M * (ε / M) := by gcongr
        _ = ε := by field_simp
  have := (hsR.sub hT1).sub hT2
  simp only [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  simp only [Pigross, zero_mul, hc0, integral_zero, sub_zero]
  have e1 : ∫ ω, w * s ω * φ (w * s ω) ∂Q w = w * ∫ ω, s ω * φ (w * s ω) ∂Q w := by
    rw [← integral_const_mul]; congr 1; funext ω; ring
  rw [e1, integral_div]
  field_simp
  ring_nf

/-! ## Pointwise one-sided slope lemmas -/

/-- Bound `|τ(w x)/w| ≤ C(|x|+|x|^{q+1})` for `0 < w ≤ 1` from `0 ≤ τ(u) ≤ C(|u|+|u|^{q+1})`. -/
lemma fee_quot_bound {τ : ℝ → ℝ} {C q : ℝ} (hq : 0 ≤ q) (hnn : ∀ u, 0 ≤ τ u)
    (hb : ∀ u, τ u ≤ C * (|u| + |u| ^ (q + 1))) (x w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) :
    |τ (w * x) / w| ≤ C * (|x| + |x| ^ (q + 1)) := by
  have hC : 0 ≤ C := by
    have h1 := hb 1; have h2 := hnn 1; norm_num at h1; linarith
  rw [abs_of_nonneg (div_nonneg (hnn _) hw0.le), div_le_iff₀ hw0]
  have h1 := hb (w * x)
  have h2 := rpow_mul_abs_le hq hw0 hw1 x
  rw [div_le_iff₀ hw0] at h2
  have h3 : |w * x| = w * |x| := by rw [abs_mul, abs_of_pos hw0]
  rw [h3] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left h2 hC]

/-- Pointwise marginal fee: `τ(w x)/w → a x₊ + b x₋` as `w ↓ 0`, where
`a = lim_{u↓0} τ(u)/u` and `b = lim_{u↑0} τ(u)/|u|`. -/
lemma fee_quot_tendsto {τ : ℝ → ℝ} {a b : ℝ} (h0 : τ 0 = 0)
    (ha : Tendsto (fun u => τ u / u) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun u => τ u / |u|) (𝓝[<] 0) (𝓝 b)) (x : ℝ) :
    Tendsto (fun w => τ (w * x) / w) (𝓝[>] 0) (𝓝 (a * max x 0 + b * max (-x) 0)) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have hmap : Tendsto (fun w : ℝ => w * x) (𝓝[>] 0) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun w : ℝ => w * x) (𝓝 0) (𝓝 (0 * x)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
        exact mul_neg_of_pos_of_neg hw hx
    have := (hb.comp hmap).const_mul (-x)
    rw [max_eq_left (by linarith : (0:ℝ) ≤ -x), max_eq_right hx.le]
    rw [show a * 0 + b * -x = -x * b by ring]
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    have hxne : x ≠ 0 := hx.ne
    simp only [Function.comp, abs_mul, abs_of_pos hw, abs_of_neg hx]
    field_simp
  · subst hx; simp only [mul_zero, h0, zero_div, neg_zero, max_self, add_zero]
    exact tendsto_const_nhds
  · have hmap : Tendsto (fun w : ℝ => w * x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun w : ℝ => w * x) (𝓝 0) (𝓝 (0 * x)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
        exact mul_pos hw hx
    have := (ha.comp hmap).const_mul x
    rw [max_eq_left hx.le, max_eq_right (by linarith : -x ≤ 0)]
    rw [show a * x + b * 0 = x * a by ring]
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    have hxne : x ≠ 0 := hx.ne'
    simp only [Function.comp]
    field_simp

/-! ## Proposition `prop:fp_firstorder` (i): own impact and law shift, gross assessment -/

/-- **Proposition `prop:fp_firstorder` (i).**

Fee `τ : ℝ → [0,∞)`, `τ(0) = 0`, `τ(u) ≤ C(|u|+|u|^{q+1})`, finite one-sided slopes
`a = lim_{u↓0} τ(u)/u`, `b = lim_{u↑0} τ(u)/|u|` (for convex `τ`: `a = τ'_+(0)`, `b = -τ'_-(0)`,
so `∂_C τ(0) = [-b, a]`). Laws `Q w = P^{(w)}`, `P_τ`. Under (B1) and (B2) the net objective
`Π(w) = Π^gross(w) - E_{Q w}[τ(w s)]` has `D_+Π(0) = g - a E_{P_τ}[s₊] - b E_{P_τ}[s₋]`
(eq. `eq:fp_Dplus`).

Gap: of (B2), the uniform-integrability half is assumed (as `UITail`) and used in full; the
weak-convergence half `Law_{Q w}(s) ⇒ Law_{P_τ}(s)` is NOT derived in Lean. Instead its only
consequence used by the paper's proof is assumed directly (`hweak`):
`E_{Q w}[a s₊ + b s₋] → E_{P_τ}[a s₊ + b s₋]` (continuous mapping + uniform integrability).
The "Consequently ... remain valid" clause (transfer to Main Theorems 2.5-2.8) is not formalized
here beyond the formula for `D_+Π(0)`; `τ` is assumed measurable (implicit in the paper). -/
theorem fp_firstorder_i {Ω : Type*} [MeasurableSpace Ω] (Q : ℝ → Measure Ω)
    [∀ w, IsProbabilityMeasure (Q w)] (Pτ : Measure Ω) (s : Ω → ℝ) (hs : Measurable s)
    (q C a b g : ℝ) (hq : 0 ≤ q) (τ : ℝ → ℝ) (hτm : Measurable τ) (hnn : ∀ u, 0 ≤ τ u)
    (h0 : τ 0 = 0) (hτb : ∀ u, τ u ≤ C * (|u| + |u| ^ (q + 1)))
    (ha : Tendsto (fun u => τ u / u) (𝓝[>] 0) (𝓝 a))
    (hb : Tendsto (fun u => τ u / |u|) (𝓝[<] 0) (𝓝 b))
    (Pigross : ℝ → ℝ) (hB1 : Tendsto (fun w => (Pigross w - Pigross 0) / w) (𝓝[>] 0) (𝓝 g))
    (hInt : ∀ w ∈ Ioc (0 : ℝ) 1, Integrable (fun ω => |s ω| + |s ω| ^ (q + 1)) (Q w))
    (hUI : UITail Q s q)
    (hweak : Tendsto (fun w => ∫ ω, (a * max (s ω) 0 + b * max (-s ω) 0) ∂Q w) (𝓝[>] 0)
      (𝓝 (∫ ω, (a * max (s ω) 0 + b * max (-s ω) 0) ∂Pτ)))
    (hsPτ : Integrable s Pτ) :
    Tendsto (fun w => ((Pigross w - ∫ ω, τ (w * s ω) ∂Q w)
        - (Pigross 0 - ∫ ω, τ (0 * s ω) ∂Q 0)) / w) (𝓝[>] 0)
      (𝓝 (g - a * (∫ ω, max (s ω) 0 ∂Pτ) - b * ∫ ω, max (-s ω) 0 ∂Pτ)) := by
  have hC : 0 ≤ C := by
    have h1 := hτb 1; have h2 := hnn 1; norm_num at h1; linarith
  set h0f : ℝ → ℝ := fun x => a * max x 0 + b * max (-x) 0
  have hh0b : ∀ x, |h0f x| ≤ (|a| + |b|) * (|x| + |x| ^ (q + 1)) := by
    intro x
    have hp : |max x 0| ≤ |x| := by
      rcases le_total x 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_left h]
    have hn : |max (-x) 0| ≤ |x| := by
      rcases le_total x 0 with h | h
      · rw [max_eq_left (by linarith)]; simp
      · rw [max_eq_right (by linarith)]; simp
    have := abs_add_le (a * max x 0) (b * max (-x) 0)
    rw [abs_mul, abs_mul] at this
    have h1 : |a| * |max x 0| ≤ |a| * |x| := by gcongr
    have h2 : |b| * |max (-x) 0| ≤ |b| * |x| := by gcongr
    have h3 : 0 ≤ (|a| + |b|) * |x| ^ (q + 1) := by positivity
    simp only [h0f]; nlinarith
  -- the truncation step
  have htr : Tendsto (fun w => ∫ ω, (τ (w * s ω) / w - h0f (s ω)) ∂Q w) (𝓝[>] 0) (𝓝 0) := by
    refine truncation_tendsto_zero Q s hs q (C + (|a| + |b|)) (by positivity)
      (fun w x => τ (w * x) / w - h0f x) ?_ ?_ hInt hUI
    · intro w hw x
      have := abs_sub (τ (w * x) / w) (h0f x)
      have h1 := fee_quot_bound hq hnn hτb x w hw.1 hw.2
      have h2 := hh0b x
      nlinarith
    · intro M hM ε hε
      rw [Metric.tendsto_nhdsWithin_nhds] at ha hb
      obtain ⟨δ1, hδ1, hδ1'⟩ := ha (ε / M) (by positivity)
      obtain ⟨δ2, hδ2, hδ2'⟩ := hb (ε / M) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min δ1 δ2 / M by positivity)] with w hw x hx
      have hwx : w * |x| < min δ1 δ2 := by
        calc w * |x| ≤ w * M := by gcongr; exact hw.1.le
          _ < min δ1 δ2 / M * M := by gcongr; exact hw.2
          _ = min δ1 δ2 := by field_simp
      rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
      · have hu : w * x ∈ Iio (0:ℝ) := mul_neg_of_pos_of_neg hw.1 hx0
        have hd : dist (w * x) 0 < δ2 := by
          rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hw.1]
          exact hwx.trans_le (min_le_right _ _)
        have := hδ2' hu hd
        rw [Real.dist_eq] at this
        have hxne : x ≠ 0 := hx0.ne
        have hwne : w ≠ 0 := hw.1.ne'
        have heq : τ (w * x) / w - h0f x = |x| * (τ (w * x) / |w * x| - b) := by
          simp only [h0f, max_eq_right hx0.le, max_eq_left (by linarith : (0:ℝ) ≤ -x),
            abs_mul, abs_of_pos hw.1, abs_of_neg hx0]
          field_simp; ring
        rw [heq, abs_mul, abs_abs]
        calc |x| * |τ (w * x) / |w * x| - b| ≤ M * (ε / M) := by gcongr
          _ = ε := by field_simp
      · subst hx0; simp [h0f, h0]; positivity
      · have hu : w * x ∈ Ioi (0:ℝ) := mul_pos hw.1 hx0
        have hd : dist (w * x) 0 < δ1 := by
          rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hw.1]
          exact hwx.trans_le (min_le_left _ _)
        have := hδ1' hu hd
        rw [Real.dist_eq] at this
        have hxne : x ≠ 0 := hx0.ne'
        have hwne : w ≠ 0 := hw.1.ne'
        have heq : τ (w * x) / w - h0f x = x * (τ (w * x) / (w * x) - a) := by
          simp only [h0f, max_eq_left hx0.le, max_eq_right (by linarith : -x ≤ (0:ℝ))]
          field_simp; ring
        rw [heq, abs_mul, abs_of_pos hx0]
        calc x * |τ (w * x) / (w * x) - a| ≤ M * (ε / M) := by
              gcongr; exact (abs_of_pos hx0 ▸ hx)
          _ = ε := by field_simp
  -- assemble
  have hfee : Tendsto (fun w => (∫ ω, τ (w * s ω) ∂Q w) / w) (𝓝[>] 0)
      (𝓝 (∫ ω, h0f (s ω) ∂Pτ)) := by
    have := htr.add hweak
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with w hw
    have hi1 : Integrable (fun ω => τ (w * s ω) / w) (Q w) := by
      refine ((hInt w hw).const_mul C).mono'
        ((hτm.comp (measurable_const.mul hs)).div_const w).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]; exact fee_quot_bound hq hnn hτb (s ω) w hw.1 hw.2
    have hi2 : Integrable (fun ω => h0f (s ω)) (Q w) := by
      refine ((hInt w hw).const_mul (|a| + |b|)).mono'
        (((measurable_const.mul (hs.max measurable_const)).add
          (measurable_const.mul (hs.neg.max measurable_const)))).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]; exact hh0b (s ω)
    rw [integral_sub hi1 hi2, integral_div]
    simp only [h0f]; ring
  have hsplit : ∫ ω, h0f (s ω) ∂Pτ = a * (∫ ω, max (s ω) 0 ∂Pτ) + b * ∫ ω, max (-s ω) 0 ∂Pτ := by
    have i1 : Integrable (fun ω => max (s ω) 0) Pτ := hsPτ.pos_part
    have i2 : Integrable (fun ω => max (-s ω) 0) Pτ := hsPτ.neg.pos_part
    simp only [h0f]
    rw [integral_add (i1.const_mul a) (i2.const_mul b), integral_const_mul, integral_const_mul]
  have := hB1.sub hfee
  rw [hsplit] at this
  rw [show g - a * (∫ ω, max (s ω) 0 ∂Pτ) - b * ∫ ω, max (-s ω) 0 ∂Pτ
      = g - (a * (∫ ω, max (s ω) 0 ∂Pτ) + b * ∫ ω, max (-s ω) 0 ∂Pτ) by ring]
  refine this.congr' (Eventually.of_forall fun w => ?_)
  simp only [zero_mul, h0, integral_zero, sub_zero]
  ring

/-! ## Proposition `prop:fp_firstorder` (ii): state-dependent fees (price-taking) -/

/-- **Proposition `prop:fp_firstorder` (ii), the marginal fee of a state-dependent fee.**

Fee `τ(u; Z)` with `Z` a public state (`τ` jointly measurable), fixed law `P`. For a.e. `ω`
(the paper: for a.e. `z`; here the property is required at `z = Z ω` for `P`-a.e. `ω`):
`τ(·; z) ≥ 0`, `τ(0; z) = 0`, one-sided slopes `a(z)`, `b(z)`, and
`τ(u; z) ≤ C(z)(|u|+|u|^{q+1})`, with `E[C(Z)(|s|+|s|^{q+1})] < ∞`. Then
`w⁻¹ E[τ(w s; Z)] → E[a(Z) s₊ + b(Z) s₋]` (the marginal fee), and the limit integrand is
integrable. No gap beyond the a.e.-`ω` reading of "a.e. `z`". -/
theorem fp_firstorder_ii_marginal {Ω Zt : Type*} [MeasurableSpace Ω] [MeasurableSpace Zt]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Zt) (hZ : Measurable Z)
    (τ : ℝ → Zt → ℝ) (hτm : Measurable (Function.uncurry τ)) (a b Cf : Zt → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (s : Ω → ℝ) (hs : Measurable s)
    (h0 : ∀ᵐ ω ∂P, τ 0 (Z ω) = 0) (hnn : ∀ᵐ ω ∂P, ∀ u, 0 ≤ τ u (Z ω))
    (hbd : ∀ᵐ ω ∂P, ∀ u, τ u (Z ω) ≤ Cf (Z ω) * (|u| + |u| ^ (q + 1)))
    (ha : ∀ᵐ ω ∂P, Tendsto (fun u => τ u (Z ω) / u) (𝓝[>] 0) (𝓝 (a (Z ω))))
    (hb : ∀ᵐ ω ∂P, Tendsto (fun u => τ u (Z ω) / |u|) (𝓝[<] 0) (𝓝 (b (Z ω))))
    (hint : Integrable (fun ω => Cf (Z ω) * (|s ω| + |s ω| ^ (q + 1))) P) :
    Tendsto (fun w => (∫ ω, τ (w * s ω) (Z ω) ∂P) / w) (𝓝[>] 0)
      (𝓝 (∫ ω, (a (Z ω) * max (s ω) 0 + b (Z ω) * max (-s ω) 0) ∂P)) ∧
    Integrable (fun ω => a (Z ω) * max (s ω) 0 + b (Z ω) * max (-s ω) 0) P := by
  have hmeasw : ∀ w : ℝ, Measurable (fun ω => τ (w * s ω) (Z ω) / w) := fun w =>
    (hτm.comp ((measurable_const.mul hs).prodMk hZ)).div_const w
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun w => τ (w * s ω) (Z ω) / w) (𝓝[>] 0)
      (𝓝 (a (Z ω) * max (s ω) 0 + b (Z ω) * max (-s ω) 0)) := by
    filter_upwards [h0, ha, hb] with ω h0ω haω hbω
    exact fee_quot_tendsto (τ := fun u => τ u (Z ω)) h0ω haω hbω (s ω)
  have hbound : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P,
      ‖τ (w * s ω) (Z ω) / w‖ ≤ Cf (Z ω) * (|s ω| + |s ω| ^ (q + 1)) := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with w hw
    filter_upwards [hnn, hbd] with ω hnnω hbdω
    rw [Real.norm_eq_abs]
    exact fee_quot_bound (τ := fun u => τ u (Z ω)) hq hnnω hbdω (s ω) w hw.1 hw.2
  have hT := tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun w => (hmeasw w).aestronglyMeasurable) hbound hint hlim
  refine ⟨hT.congr' (Eventually.of_forall fun w => (integral_div _ _)), ?_⟩
  -- integrability of the limit
  have hmeasL : AEStronglyMeasurable
      (fun ω => a (Z ω) * max (s ω) 0 + b (Z ω) * max (-s ω) 0) P :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ))
      (fun w => (hmeasw w).aestronglyMeasurable) hlim
  refine hint.mono' hmeasL ?_
  have hb' : ∀ᵐ ω ∂P, ∀ᶠ w in 𝓝[>] (0 : ℝ),
      ‖τ (w * s ω) (Z ω) / w‖ ≤ Cf (Z ω) * (|s ω| + |s ω| ^ (q + 1)) := by
    filter_upwards [hnn, hbd] with ω hnnω hbdω
    filter_upwards [Ioc_mem_nhdsGT one_pos] with w hw
    rw [Real.norm_eq_abs]
    exact fee_quot_bound (τ := fun u => τ u (Z ω)) hq hnnω hbdω (s ω) w hw.1 hw.2
  filter_upwards [hlim, hb'] with ω hω hbω
  exact le_of_tendsto hω.norm hbω

/-- **Proposition `prop:fp_firstorder` (ii-a).** If `a = b = 0` a.s. (each `τ(·; z)`
differentiable at `0` with zero slope), the marginal fee is zero, so `D_+Π(0) = g` and the sleeve
awakens whenever `g > 0` (the conclusion of Main Theorem 2.5 for this fee).

Gap: only the gross-assessment clause is formalized; the netted-assessment clause of (ii-a) and
the "(A) excludes (C)" consequence for the trilemma are NOT formalized here. -/
theorem fp_firstorder_iia {Ω Zt : Type*} [MeasurableSpace Ω] [MeasurableSpace Zt]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Zt) (hZ : Measurable Z)
    (τ : ℝ → Zt → ℝ) (hτm : Measurable (Function.uncurry τ)) (a b Cf : Zt → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (s : Ω → ℝ) (hs : Measurable s)
    (h0 : ∀ᵐ ω ∂P, τ 0 (Z ω) = 0) (hnn : ∀ᵐ ω ∂P, ∀ u, 0 ≤ τ u (Z ω))
    (hbd : ∀ᵐ ω ∂P, ∀ u, τ u (Z ω) ≤ Cf (Z ω) * (|u| + |u| ^ (q + 1)))
    (ha : ∀ᵐ ω ∂P, Tendsto (fun u => τ u (Z ω) / u) (𝓝[>] 0) (𝓝 (a (Z ω))))
    (hb : ∀ᵐ ω ∂P, Tendsto (fun u => τ u (Z ω) / |u|) (𝓝[<] 0) (𝓝 (b (Z ω))))
    (hint : Integrable (fun ω => Cf (Z ω) * (|s ω| + |s ω| ^ (q + 1))) P)
    (ha0 : ∀ᵐ ω ∂P, a (Z ω) = 0) (hb0 : ∀ᵐ ω ∂P, b (Z ω) = 0)
    (Pigross : ℝ → ℝ) (g : ℝ)
    (hB1 : Tendsto (fun w => (Pigross w - Pigross 0) / w) (𝓝[>] 0) (𝓝 g)) :
    Tendsto (fun w => (∫ ω, τ (w * s ω) (Z ω) ∂P) / w) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun w => ((Pigross w - ∫ ω, τ (w * s ω) (Z ω) ∂P)
        - (Pigross 0 - ∫ ω, τ (0 * s ω) (Z ω) ∂P)) / w) (𝓝[>] 0) (𝓝 g) := by
  have hm := (fp_firstorder_ii_marginal P Z hZ τ hτm a b Cf q hq s hs h0 hnn hbd ha hb hint).1
  have hzero : ∫ ω, (a (Z ω) * max (s ω) 0 + b (Z ω) * max (-s ω) 0) ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ha0, hb0] with ω h1 h2; simp [h1, h2]
  rw [hzero] at hm
  refine ⟨hm, ?_⟩
  have hz : ∫ ω, τ (0 * s ω) (Z ω) ∂P = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with ω h; simpa using h
  have := hB1.sub hm
  rw [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun w => ?_)
  rw [hz]; ring

/-- **Proposition `prop:fp_firstorder` (ii-b).** If `a(Z) ≥ ḡ` and `b(Z) ≥ ḡ` a.s., every sleeve
with `g ≤ ḡ E|s|` (in particular every sleeve of the class, `|g|/μ ≤ ḡ`) has marginal fee
`≥ ḡ E|s| ≥ g`, hence `D_+Π(0) ≤ 0` and stays at `w = 0`. The integrability qualifier
`E[C(Z)(|s|+|s|^{q+1})] < ∞` is hypothesis `hint`. -/
theorem fp_firstorder_iib {Ω Zt : Type*} [MeasurableSpace Ω] [MeasurableSpace Zt]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → Zt) (hZ : Measurable Z)
    (τ : ℝ → Zt → ℝ) (hτm : Measurable (Function.uncurry τ)) (a b Cf : Zt → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (s : Ω → ℝ) (hs : Measurable s)
    (h0 : ∀ᵐ ω ∂P, τ 0 (Z ω) = 0) (hnn : ∀ᵐ ω ∂P, ∀ u, 0 ≤ τ u (Z ω))
    (hbd : ∀ᵐ ω ∂P, ∀ u, τ u (Z ω) ≤ Cf (Z ω) * (|u| + |u| ^ (q + 1)))
    (ha : ∀ᵐ ω ∂P, Tendsto (fun u => τ u (Z ω) / u) (𝓝[>] 0) (𝓝 (a (Z ω))))
    (hb : ∀ᵐ ω ∂P, Tendsto (fun u => τ u (Z ω) / |u|) (𝓝[<] 0) (𝓝 (b (Z ω))))
    (hint : Integrable (fun ω => Cf (Z ω) * (|s ω| + |s ω| ^ (q + 1))) P)
    (gbar g : ℝ) (hag : ∀ᵐ ω ∂P, gbar ≤ a (Z ω)) (hbg : ∀ᵐ ω ∂P, gbar ≤ b (Z ω))
    (hsint : Integrable s P) (hclass : g ≤ gbar * ∫ ω, |s ω| ∂P) :
    g ≤ ∫ ω, (a (Z ω) * max (s ω) 0 + b (Z ω) * max (-s ω) 0) ∂P := by
  have hL := (fp_firstorder_ii_marginal P Z hZ τ hτm a b Cf q hq s hs h0 hnn hbd ha hb hint).2
  have hmono : ∫ ω, gbar * |s ω| ∂P
      ≤ ∫ ω, (a (Z ω) * max (s ω) 0 + b (Z ω) * max (-s ω) 0) ∂P := by
    refine integral_mono_ae (hsint.abs.const_mul gbar) hL ?_
    filter_upwards [hag, hbg] with ω h1 h2
    have hp : 0 ≤ max (s ω) 0 := le_max_right _ _
    have hn : 0 ≤ max (-s ω) 0 := le_max_right _ _
    have habs : |s ω| = max (s ω) 0 + max (-s ω) 0 := by
      rcases le_total (s ω) 0 with h | h
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    rw [habs]; nlinarith [mul_le_mul_of_nonneg_right h1 hp, mul_le_mul_of_nonneg_right h2 hn]
  rw [integral_const_mul] at hmono
  linarith

/-- Generic step of **Proposition `prop:fp_firstorder` (ii-c)**. Let `ρ` (predicted unit return,
`ρ_τ` or `-ρ_τ`) and `A` (the slope `a(Z)` or `b(Z)`) be integrable and measurable. Suppose every
twin `s = 1_B` with `P(B) > 0` and normalized profitability `|E[ρ 1_B]|/P(B) ≤ ḡ` (i.e. every
bounded indicator twin of the class; dormancy at baseline is automatic at an efficient baseline)
is locked: `E[ρ 1_B] ≤ E[A 1_B]` (its marginal fee, by part (ii)). Then `A ≥ ρ` a.s. on
`{0 < ρ ≤ ḡ}`. -/
theorem fp_firstorder_iic_generic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρ A : Ω → ℝ) (hρ : Measurable ρ) (hA : Measurable A)
    (hρi : Integrable ρ P) (hAi : Integrable A P) (gbar : ℝ)
    (hlock : ∀ B, MeasurableSet B → 0 < P B → |∫ ω in B, ρ ω ∂P| ≤ gbar * P.real B →
      ∫ ω in B, ρ ω ∂P ≤ ∫ ω in B, A ω ∂P) :
    ∀ᵐ ω ∂P, 0 < ρ ω → ρ ω ≤ gbar → ρ ω ≤ A ω := by
  -- the bad sets
  let Bn : ℕ → Set Ω := fun n => {ω | A ω < ρ ω - 1 / ((n : ℝ) + 1)} ∩ {ω | 0 < ρ ω} ∩
    {ω | ρ ω ≤ gbar}
  have hBm : ∀ n, MeasurableSet (Bn n) := fun n =>
    ((measurableSet_lt hA (hρ.sub measurable_const)).inter (measurableSet_lt measurable_const hρ)).inter
      (measurableSet_le hρ measurable_const)
  have hnull : ∀ n, P (Bn n) = 0 := by
    intro n
    by_contra hpos
    have hpos' : 0 < P (Bn n) := pos_iff_ne_zero.mpr hpos
    have hPr : 0 < P.real (Bn n) := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hpos (measure_ne_top _ _)
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hρnn : 0 ≤ ∫ ω in Bn n, ρ ω ∂P :=
      setIntegral_nonneg (hBm n) (fun ω hω => hω.1.2.le)
    have hρle : ∫ ω in Bn n, ρ ω ∂P ≤ gbar * P.real (Bn n) := by
      have := setIntegral_mono_on hρi.integrableOn (integrableOn_const (C := gbar)
        (by simp)) (hBm n) (fun ω hω => hω.2)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at this; exact this
    have hlk := hlock (Bn n) (hBm n) hpos' (by rw [abs_of_nonneg hρnn]; exact hρle)
    have hA' : ∫ ω in Bn n, A ω ∂P ≤ ∫ ω in Bn n, (ρ ω - 1 / ((n : ℝ) + 1)) ∂P :=
      setIntegral_mono_on hAi.integrableOn (hρi.sub (integrable_const _)).integrableOn (hBm n)
        (fun ω hω => hω.1.1.le)
    rw [integral_sub hρi.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul] at hA'
    nlinarith
  have hall : P (⋃ n, Bn n) = 0 := measure_iUnion_null hnull
  rw [ae_iff]
  refine measure_mono_null ?_ hall
  intro ω hω
  simp only [mem_setOf_eq, not_imp, not_le] at hω
  obtain ⟨h1, h2, h3⟩ := hω
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h3)
  refine mem_iUnion.mpr ⟨n, ⟨⟨?_, h1⟩, h2⟩⟩
  show A ω < ρ ω - 1 / ((n : ℝ) + 1)
  linarith

/-- **Proposition `prop:fp_firstorder` (ii-c).** Under (P1)-(P3) with a first-order efficient
baseline (so every bounded twin is dormant at baseline and `g(s) = E[s ρ_τ]`), if the fee locks
every bounded indicator twin `±1_B` of the class, then `a(Z) ≥ ρ_τ` a.s. on `{0 < ρ_τ ≤ ḡ}` and
`b(Z) ≥ -ρ_τ` a.s. on `{-ḡ ≤ ρ_τ < 0}`.

Lean form: the lock of `s = 1_B` is `E[ρ_τ 1_B] ≤ E[a(Z) 1_B]` and the lock of `s = -1_B` is
`E[-ρ_τ 1_B] ≤ E[b(Z) 1_B]` (their marginal fees by part (ii), as `s₊ = 1_B, s₋ = 0` resp.
`s₊ = 0, s₋ = 1_B`). Gap: measurability and integrability of `a(Z)`, `b(Z)` are assumed directly
(in the paper they follow from joint measurability of `τ` and `E[C(Z)] < ∞`); the derivation of
the linear representation `g = E[s ρ_τ]` from (P1)-(P3) is not formalized (it is the input
eq. `eq:fp_linear`). -/
theorem fp_firstorder_iic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ρτ aZ bZ : Ω → ℝ) (hρ : Measurable ρτ) (ha : Measurable aZ)
    (hb : Measurable bZ) (hρi : Integrable ρτ P) (hai : Integrable aZ P) (hbi : Integrable bZ P)
    (gbar : ℝ)
    (hlock_pos : ∀ B, MeasurableSet B → 0 < P B → |∫ ω in B, ρτ ω ∂P| ≤ gbar * P.real B →
      ∫ ω in B, ρτ ω ∂P ≤ ∫ ω in B, aZ ω ∂P)
    (hlock_neg : ∀ B, MeasurableSet B → 0 < P B → |∫ ω in B, -ρτ ω ∂P| ≤ gbar * P.real B →
      ∫ ω in B, -ρτ ω ∂P ≤ ∫ ω in B, bZ ω ∂P) :
    (∀ᵐ ω ∂P, 0 < ρτ ω → ρτ ω ≤ gbar → ρτ ω ≤ aZ ω) ∧
    (∀ᵐ ω ∂P, -gbar ≤ ρτ ω → ρτ ω < 0 → -ρτ ω ≤ bZ ω) := by
  refine ⟨fp_firstorder_iic_generic P ρτ aZ hρ ha hρi hai gbar hlock_pos, ?_⟩
  have := fp_firstorder_iic_generic P (fun ω => -ρτ ω) bZ hρ.neg hb hρi.neg hbi gbar hlock_neg
  filter_upwards [this] with ω h h1 h2
  exact h (by linarith) (by linarith)

end MFNewFirstOrder

#print axioms MFNewFirstOrder.slope_add_littleO
#print axioms MFNewFirstOrder.truncation_tendsto_zero
#print axioms MFNewFirstOrder.fp_B1
#print axioms MFNewFirstOrder.fp_firstorder_i
#print axioms MFNewFirstOrder.fp_firstorder_ii_marginal
#print axioms MFNewFirstOrder.fp_firstorder_iia
#print axioms MFNewFirstOrder.fp_firstorder_iib
#print axioms MFNewFirstOrder.fp_firstorder_iic_generic
#print axioms MFNewFirstOrder.fp_firstorder_iic
