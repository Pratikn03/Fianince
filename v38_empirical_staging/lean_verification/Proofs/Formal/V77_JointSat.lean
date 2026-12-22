import Proofs.Formal.MF_Trilemma
import Proofs.Formal.V77_GaussianNetting
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# prop:mf_joint_sat — joint satisfiability of (H1)–(H3), in the paper's own Gaussian witness

One period of the stationary i.i.d. economy is realised on six independent standard normals
`(z, e₁, e₂, ε', z', η')`:
`Q = αz + (e₁+e₂)/√2`, `Q' = αz' + η'`, `Δp = ε' + Q' - Q`, `α = 1 - w₁`.
The fast desk trades `w₁·(-z)`; its background flow is `e₁/√2`; the appended sleeve's firm has
background flow `e₂/√2`.  The desk's exposure under each rule is the price-taking equilibrium
(existence and uniqueness are proved for every rule of the class, gross or netted).

The populations are ALL collections of nonnegative-exposure profit-seeking sleeves (`JPop`).

Difference from the printed proof: conditional expectations are taken given the announced state
`z`; the older history is independent of the period's variables and is not carried.
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open MFSmoothClarke MFNettingAtom MFTrilemma

namespace V77JointSat

abbrev S6 := Fin 6 → ℝ

noncomputable def γ : Measure ℝ := gaussianReal 0 1
instance : IsProbabilityMeasure γ := by unfold γ; infer_instance
instance : Measure.IsOpenPosMeasure γ :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

noncomputable def μ : Measure S6 := Measure.pi fun _ => γ
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance
instance : Measure.IsOpenPosMeasure μ := by unfold μ; infer_instance

lemma mp_eval (i : Fin 6) : MeasurePreserving (fun ω : S6 => ω i) μ γ :=
  measurePreserving_eval (fun _ => γ) i

lemma memLp_eval (i : Fin 6) (n : ℕ) : MemLp (fun ω : S6 => ω i) n μ := by
  have h : MemLp (id : ℝ → ℝ) (n : ENNReal) γ := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) (n : NNReal)
    simpa [γ] using this
  exact h.comp_measurePreserving (mp_eval i)

lemma int_eval (i : Fin 6) : Integrable (fun ω : S6 => ω i) μ :=
  memLp_one_iff_integrable.1 (by simpa using memLp_eval i 1)

lemma integral_eval (i : Fin 6) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f γ) :
    ∫ ω, f (ω i) ∂μ = ∫ x, f x ∂γ := by
  have h := mp_eval i
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hf)]

lemma mean_eval (i : Fin 6) : ∫ ω, ω i ∂μ = 0 := by
  rw [integral_eval i (f := fun x => x) (by fun_prop)]
  simp [γ]

lemma abs_eval (i : Fin 6) : ∫ ω, |ω i| ∂μ = √(2 / Real.pi) := by
  rw [integral_eval i (f := fun x => |x|) (by fun_prop)]
  have := V77Gaussian.integral_abs_gaussianReal 1
  simpa [γ] using this

lemma sq_eval (i : Fin 6) : ∫ ω, ω i ^ 2 ∂μ = 1 := by
  rw [integral_eval i (f := fun x => x ^ 2) (by fun_prop)]
  have h := variance_eq_sub (μ := γ) (X := id) (by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    simpa [γ] using this)
  have hv : Var[(id : ℝ → ℝ); γ] = 1 := by simp [γ]
  have hm : ∫ x, (id : ℝ → ℝ) x ∂γ = 0 := by simp [γ]
  rw [hv, hm] at h
  simpa using h.symm

lemma indep_eval {i j : Fin 6} (hij : i ≠ j) :
    IndepFun (fun ω : S6 => ω i) (fun ω => ω j) μ :=
  (iIndepFun_pi (μ := fun _ : Fin 6 => γ) (X := fun _ x => x)
    (fun _ => measurable_id.aemeasurable)).indepFun hij

/-- `E[h(z) e_j] = 0` for `j ≠ 0`. -/
lemma cross_zero {h : ℝ → ℝ} (hh : Measurable h) {j : Fin 6} (hj : j ≠ 0) :
    ∫ ω, h (ω 0) * ω j ∂μ = 0 := by
  have hi : IndepFun (fun ω : S6 => h (ω 0)) (fun ω => ω j) μ :=
    (indep_eval hj.symm).comp hh measurable_id
  rw [hi.integral_fun_mul_eq_mul_integral
    (hh.comp (measurable_pi_apply 0)).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
    mean_eval, mul_zero]

/-- Fees of the class have finite expectation at every polynomially integrable flow. -/
lemma fee_integrable {R : Rule} (hR : R.FeeClass) {v : S6 → ℝ} (hv : ∀ n : ℕ, MemLp v n μ) :
    Integrable (fun ω => R.fee (v ω)) μ := by
  obtain ⟨C, q, hC, hq, hb⟩ := hR.dominance
  obtain ⟨n, hn⟩ := exists_nat_ge q
  have h1 : Integrable (fun ω => |v ω|) μ :=
    (memLp_one_iff_integrable.1 (by simpa using hv 1)).abs
  have h2 : Integrable (fun ω => |v ω| ^ (n + 1)) μ := by
    have := (hv (n + 1)).integrable_norm_pow (by simp)
    simpa using this
  have hm : AEStronglyMeasurable (fun ω => R.fee (v ω)) μ :=
    (Rule.fee_continuous hR).comp_aestronglyMeasurable (hv 1).aestronglyMeasurable
  refine ((h1.const_mul (R.τlin + 2 * C)).add (h2.const_mul C)).mono' hm
    (Eventually.of_forall fun ω => ?_)
  set x := v ω
  have hp : 0 ≤ |x| ^ q := Real.rpow_nonneg (abs_nonneg x) q
  have hφ : |R.φ x| ≤ C * (1 + |x| ^ q) * |x| := by
    rcases eq_or_ne x 0 with h0 | h0
    · simp [h0, hR.φ_zero]
    · have := hb x h0
      rwa [abs_div, div_le_iff₀ (abs_pos.2 h0)] at this
  have hpow : |x| ^ q * |x| ≤ |x| + |x| ^ (n + 1) := by
    rcases le_total |x| 1 with h | h
    · have := Real.rpow_le_one (abs_nonneg x) h hq
      nlinarith [abs_nonneg x, pow_nonneg (abs_nonneg x) (n + 1)]
    · have := Real.rpow_le_rpow_of_exponent_le h hn
      rw [Real.rpow_natCast] at this
      rw [pow_succ]; nlinarith [abs_nonneg x]
  show |R.τlin * |x| + R.φ x| ≤ (R.τlin + 2 * C) * |x| + C * |x| ^ (n + 1)
  calc _ ≤ |(R.τlin * |x|)| + |R.φ x| := abs_add_le _ _
    _ ≤ R.τlin * |x| + C * (1 + |x| ^ q) * |x| := by
        rw [abs_of_nonneg (mul_nonneg hR.τlin_nonneg (abs_nonneg x))]; linarith
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hpow hC.le]

/-! ## The fast desk -/

/-- Background flow on which the desk's fee is assessed: `0` (gross) or `e₁/√2` (netted). -/
noncomputable def bg (R : Rule) (ω : S6) : ℝ := if R.netted then ω 1 / √2 else 0

/-- The desk's expected fee at exposure `w` (signal `s₁ = -z`). -/
noncomputable def deskFee (R : Rule) (w : ℝ) : ℝ := ∫ ω, R.fee (bg R ω + w * (-ω 0)) ∂μ

/-- Price-taking equilibrium exposure: with `E[s₁ρ] = 1 - w₁`, `w₁` maximises
`w ↦ (1 - w₁) w - E[fee]` over `w ≥ 0`. -/
def DeskEq (R : Rule) (w₁ : ℝ) : Prop :=
  0 ≤ w₁ ∧ ∀ w, 0 ≤ w → (1 - w₁) * w - deskFee R w ≤ (1 - w₁) * w₁ - deskFee R w₁

lemma bg_memLp (R : Rule) (n : ℕ) : MemLp (bg R) n μ := by
  unfold bg
  split_ifs
  · simpa [div_eq_inv_mul] using (memLp_eval 1 n).const_mul (√2)⁻¹
  · simp

lemma flow_memLp (R : Rule) (w : ℝ) (n : ℕ) :
    MemLp (fun ω : S6 => bg R ω + w * (-ω 0)) n μ :=
  (bg_memLp R n).add ((memLp_eval 0 n).neg.const_mul w)

lemma deskFee_int {R : Rule} (hR : R.FeeClass) (w : ℝ) :
    Integrable (fun ω => R.fee (bg R ω + w * (-ω 0))) μ :=
  fee_integrable hR (flow_memLp R w)

lemma deskFee_nonneg {R : Rule} (hR : R.FeeClass) (w : ℝ) : 0 ≤ deskFee R w :=
  integral_nonneg fun _ => Rule.fee_nonneg hR _

lemma deskFee_convex {R : Rule} (hR : R.FeeClass) : ConvexOn ℝ univ (deskFee R) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, deskFee]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((deskFee_int hR x).const_mul a) ((deskFee_int hR y).const_mul b)]
  refine integral_mono (deskFee_int hR _)
    (((deskFee_int hR x).const_mul a).add ((deskFee_int hR y).const_mul b)) fun ω => ?_
  have := (Rule.fee_convex hR).2 (mem_univ (bg R ω + x * (-ω 0)))
    (mem_univ (bg R ω + y * (-ω 0))) ha hb hab
  simp only [smul_eq_mul] at this
  convert this using 2
  linear_combination -(bg R ω) * hab

/-- Flip of the sign of `z`. -/
def flip (ω : S6) : S6 := fun i => if i = 0 then -ω i else ω i

lemma flip_mp : MeasurePreserving flip μ μ := by
  have hneg : MeasurePreserving (fun x : ℝ => -x) γ γ :=
    ⟨measurable_neg, by unfold γ; rw [gaussianReal_map_neg]; simp⟩
  have := measurePreserving_pi (fun _ : Fin 6 => γ) (fun _ => γ)
    (f := fun i x => if i = 0 then -x else x) (fun i => by
      by_cases h : i = 0
      · simpa [h] using hneg
      · have he : (fun x : ℝ => if i = 0 then -x else x) = id := by funext x; simp [h]
        rw [he]; exact MeasurePreserving.id γ)
  exact this

lemma deskFee_symm {R : Rule} (hR : R.FeeClass) (w : ℝ) :
    deskFee R w = ∫ ω, R.fee (bg R ω + w * ω 0) ∂μ := by
  have hm : AEStronglyMeasurable (fun ω : S6 => R.fee (bg R ω + w * (-ω 0))) μ :=
    (deskFee_int hR w).aestronglyMeasurable
  unfold deskFee
  conv_lhs => rw [← flip_mp.map_eq]
  rw [integral_map flip_mp.measurable.aemeasurable (by rw [flip_mp.map_eq]; exact hm)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp [flip, bg]

lemma second_diff_nonneg {R : Rule} (hR : R.FeeClass) (u x : ℝ) :
    0 ≤ R.fee (u + x) + R.fee (u - x) - 2 * R.fee u := by
  have := (Rule.fee_convex hR).2 (mem_univ (u + x)) (mem_univ (u - x))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  rw [show 1 / 2 * (u + x) + 1 / 2 * (u - x) = u by ring] at this
  linarith

/-- Trading on `z` raises the expected fee, strictly unless the fee is zero. -/
lemma deskFee_zero_le {R : Rule} (hR : R.FeeClass) (w : ℝ) :
    2 * (deskFee R w - deskFee R 0) =
      ∫ ω, (R.fee (bg R ω + w * ω 0) + R.fee (bg R ω - w * ω 0) - 2 * R.fee (bg R ω)) ∂μ := by
  have i1 : Integrable (fun ω : S6 => R.fee (bg R ω + w * ω 0)) μ := by
    have := deskFee_int hR (-w); simpa using this
  have i2 : Integrable (fun ω : S6 => R.fee (bg R ω - w * ω 0)) μ := by
    have := deskFee_int hR w; simpa [sub_eq_add_neg] using this
  have i3 : Integrable (fun ω : S6 => R.fee (bg R ω)) μ := by
    have := deskFee_int hR 0; simpa using this
  have i12 : Integrable (fun ω : S6 => R.fee (bg R ω + w * ω 0) + R.fee (bg R ω - w * ω 0)) μ :=
    i1.add i2
  rw [integral_sub i12 (i3.const_mul 2), integral_add i1 i2, integral_const_mul,
    ← deskFee_symm hR w]
  have e2 : ∫ ω, R.fee (bg R ω - w * ω 0) ∂μ = deskFee R w := by
    simp [deskFee, sub_eq_add_neg]
  have e3 : ∫ ω, R.fee (bg R ω) ∂μ = deskFee R 0 := by simp [deskFee]
  rw [e2, e3]; ring

lemma bg_continuous (R : Rule) : Continuous (bg R) := by
  unfold bg; split_ifs <;> fun_prop

lemma deskFee_strict {R : Rule} (hR : R.FeeClass) (hz : ¬ R.IsZero) :
    deskFee R 0 < deskFee R 1 := by
  have hc := Rule.fee_continuous hR
  have hb := bg_continuous R
  have hf : Continuous fun ω : S6 =>
      R.fee (bg R ω + 1 * ω 0) + R.fee (bg R ω - 1 * ω 0) - 2 * R.fee (bg R ω) := by fun_prop
  have h := deskFee_zero_le hR 1
  have h0 : 0 ≤ fun ω : S6 =>
      R.fee (bg R ω + 1 * ω 0) + R.fee (bg R ω - 1 * ω 0) - 2 * R.fee (bg R ω) :=
    fun ω => second_diff_nonneg hR _ _
  have hint : Integrable (fun ω : S6 =>
      R.fee (bg R ω + 1 * ω 0) + R.fee (bg R ω - 1 * ω 0) - 2 * R.fee (bg R ω)) μ := by
    have i1 := deskFee_int hR (-1)
    have i2 := deskFee_int hR 1
    have i3 := deskFee_int hR 0
    refine ((i1.add i2).sub (i3.const_mul 2)).congr (Eventually.of_forall fun ω => ?_)
    simp [sub_eq_add_neg]
  have h1 := integral_nonneg (μ := μ) h0
  rcases h1.lt_or_eq with h2 | h2
  · linarith
  exfalso
  have h3 := (integral_eq_zero_iff_of_nonneg h0 hint).1 h2.symm
  have h4 := (Continuous.ae_eq_iff_eq μ hf (continuous_const (y := (0 : ℝ)))).1 h3
  apply hz
  intro x
  have h5 := congrFun h4 (fun i => if i = 0 then x else 0)
  have hbg : bg R (fun i => if i = 0 then x else 0) = 0 := by simp [bg]
  have hf0 : R.fee 0 = 0 := by simp [Rule.fee, hR.φ_zero]
  simp only [hbg, hf0, ite_true, zero_add, zero_sub, one_mul, mul_zero, sub_zero] at h5
  have a := Rule.fee_nonneg hR x
  have b := Rule.fee_nonneg hR (-x)
  linarith

theorem deskEq_unique {R : Rule} {w w' : ℝ} (h : DeskEq R w) (h' : DeskEq R w') : w = w' := by
  have a := h.2 w' h'.1
  have b := h'.2 w h.1
  nlinarith [sq_nonneg (w - w')]

theorem deskEq_exists {R : Rule} (hR : R.FeeClass) : ∃ w, DeskEq R w := by
  have hconv := deskFee_convex hR
  have hcont : Continuous (deskFee R) :=
    continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  -- minimise the potential on `[0, K]`
  set K : ℝ := 2 + deskFee R 0 + 1
  have hK : 0 ≤ K := by have := deskFee_nonneg hR 0; positivity
  obtain ⟨w, hw, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hK)
    ((by fun_prop : Continuous fun x => (1 - x) ^ 2 / 2 + deskFee R x).continuousOn)
  have hglob : ∀ x, 0 ≤ x →
      (1 - w) ^ 2 / 2 + deskFee R w ≤ (1 - x) ^ 2 / 2 + deskFee R x := by
    intro x hx
    by_cases hxK : x ≤ K
    · exact hmin ⟨hx, hxK⟩
    · have h0 : (1 - w) ^ 2 / 2 + deskFee R w ≤ (1 - 0) ^ 2 / 2 + deskFee R 0 :=
        hmin (⟨le_rfl, hK⟩ : (0 : ℝ) ∈ Icc 0 K)
      have h1 := deskFee_nonneg hR x
      have h2 := deskFee_nonneg hR 0
      push Not at hxK
      have : 2 + deskFee R 0 ≤ x - 1 := by simp only [K] at hxK; linarith
      nlinarith
  refine ⟨w, hw.1, fun x hx => ?_⟩
  -- first-order condition along the segment
  by_contra hlt
  push Not at hlt
  set d := (1 - w) * x - deskFee R x - ((1 - w) * w - deskFee R w) with hd
  have hdpos : 0 < d := by linarith
  set D := (x - w) ^ 2 + 1
  have hD : 0 < D := by positivity
  obtain ⟨t, ht0, ht1, htD⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * D ≤ d := by
    refine ⟨min 1 (d / D), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ d / D * D := by gcongr; exact min_le_right _ _
      _ = d := by field_simp
  have hseg := hglob (w + t * (x - w)) (by nlinarith [hw.1])
  have hcv := hconv.2 (mem_univ w) (mem_univ x) (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
  simp only [smul_eq_mul] at hcv
  rw [show (1 - t) * w + t * x = w + t * (x - w) by ring] at hcv
  have : t * d ≤ t ^ 2 * (x - w) ^ 2 / 2 := by rw [hd]; nlinarith
  have h3 : t * d ≤ t * (t * D) / 2 := by nlinarith [sq_nonneg t]
  have h4 : t * (t * D) ≤ t * d := by gcongr
  have : 0 < t * d := by positivity
  linarith

/-- `w₁(τ) ∈ [0,1)` for every nonzero class fee, gross or netted. -/
theorem deskEq_lt_one {R : Rule} (hR : R.FeeClass) (hz : ¬ R.IsZero) {w : ℝ} (h : DeskEq R w) :
    w < 1 := by
  by_contra hge
  push Not at hge
  have h0 := h.2 0 le_rfl
  have hs := deskFee_strict hR hz
  have hcv := (deskFee_convex hR).2 (mem_univ (0 : ℝ)) (mem_univ w)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hge)) (by positivity : (0 : ℝ) ≤ w⁻¹) (by ring)
  have hw : w ≠ 0 := by positivity
  simp only [smul_eq_mul, mul_zero, zero_add, inv_mul_cancel₀ hw] at hcv
  have h1 : deskFee R w ≤ deskFee R 0 := by nlinarith
  have : w⁻¹ * deskFee R w ≤ w⁻¹ * deskFee R 0 := by gcongr
  linarith

theorem deskEq_zero {R : Rule} (hz : R.IsZero) : DeskEq R 1 := by
  have : ∀ w, deskFee R w = 0 := fun w => by simp [deskFee, hz _]
  exact ⟨zero_le_one, fun w _ => by simp [this]⟩

/-- `ḡ = √(2/π)`. -/
noncomputable def gb : ℝ := √(2 / Real.pi)
lemma gb_pos : 0 < gb := by unfold gb; positivity
lemma gb_sq : gb * gb = 2 / Real.pi := Real.mul_self_sqrt (by positivity)

/-- The pure gross kink `τ*(u) = ḡ|u|`. -/
noncomputable def starRule : Rule := ⟨gb, fun _ => 0, false⟩

theorem deskEq_star : DeskEq starRule (1 - 2 / Real.pi) := by
  have hfee : ∀ w, 0 ≤ w → deskFee starRule w = 2 / Real.pi * w := fun w hw => by
    have : ∀ ω : S6, starRule.fee (bg starRule ω + w * (-ω 0)) = gb * w * |ω 0| := fun ω => by
      simp [starRule, Rule.fee, bg, abs_mul, abs_of_nonneg hw, mul_assoc]
    simp only [deskFee, this, integral_const_mul, abs_eval]
    change gb * w * gb = _
    rw [← gb_sq]; ring
  have h1 : 2 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  refine ⟨by linarith, fun w hw => ?_⟩
  rw [hfee w hw, hfee _ (by linarith)]
  apply le_of_eq; ring

open Classical in
/-- The desk's equilibrium exposure (`0` if there is none, which never happens in the class). -/
noncomputable def w1 (R : Rule) : ℝ := if h : ∃ w, DeskEq R w then h.choose else 0

lemma w1_eq {R : Rule} {w : ℝ} (h : DeskEq R w) : w1 R = w := by
  have hex : ∃ w, DeskEq R w := ⟨w, h⟩
  rw [w1, dif_pos hex]
  exact deskEq_unique hex.choose_spec h

/-- `α_τ = 1 - w₁(τ)`. -/
noncomputable def alph (R : Rule) : ℝ := 1 - w1 R

lemma alph_zero {R : Rule} (hz : R.IsZero) : alph R = 0 := by
  rw [alph, w1_eq (deskEq_zero hz), sub_self]

lemma alph_mem {R : Rule} (hR : R.FeeClass) (hz : ¬ R.IsZero) : 0 < alph R ∧ alph R ≤ 1 := by
  obtain ⟨w, hw⟩ := deskEq_exists hR
  have := deskEq_lt_one hR hz hw
  rw [alph, w1_eq hw]
  exact ⟨by linarith, by linarith [hw.1]⟩

/-! ## The one-period economy -/

/-- `Δp = ε' + Q' - Q` with `Q = αz + (e₁+e₂)/√2`, `Q' = αz' + η'`. -/
noncomputable def ret (α : ℝ) (ω : S6) : ℝ :=
  ω 3 + (α * ω 4 + ω 5) - (α * ω 0 + (ω 1 + ω 2) / √2)

/-- Observables of the appended sleeve: announced state, its firm's background flow `e₂/√2`,
and the unit return. -/
noncomputable def obs (α : ℝ) (ω : S6) : ℝ × ℝ × ℝ := (ω 0, ω 2 / √2, ret α ω)

lemma obs_meas (α : ℝ) : Measurable (obs α) := by unfold obs ret; fun_prop

noncomputable def lawOf (α : ℝ) : Measure (ℝ × ℝ × ℝ) := μ.map (obs α)
instance (α : ℝ) : IsProbabilityMeasure (lawOf α) :=
  (Measure.isProbabilityMeasure_map_iff (obs_meas α).aemeasurable).2 inferInstance

/-- **Predicted return** `ρ_τ = E[Δp | z] = -α z`. -/
theorem predicted_return (α : ℝ) :
    μ[ret α | MeasurableSpace.comap (fun ω : S6 => ω 0) inferInstance] =ᵐ[μ]
      fun ω => -α * ω 0 := by
  have hle : MeasurableSpace.comap (fun ω : S6 => ω 0) inferInstance ≤ MeasurableSpace.pi :=
    (measurable_pi_apply (0 : Fin 6)).comap_le
  have hj : ∀ j : Fin 6, j ≠ 0 →
      μ[fun ω : S6 => ω j | MeasurableSpace.comap (fun ω : S6 => ω 0) inferInstance] =ᵐ[μ]
        fun _ => 0 := fun j hj => by
    have := condExp_indep_eq (μ := μ) (f := fun ω : S6 => ω j)
      (measurable_pi_apply j).comap_le hle
      (comap_measurable (fun ω : S6 => ω j)).stronglyMeasurable (indep_eval hj)
    simpa [mean_eval] using this
  have h0 : μ[fun ω : S6 => ω 0 | MeasurableSpace.comap (fun ω : S6 => ω 0) inferInstance] =
      fun ω => ω 0 :=
    condExp_of_stronglyMeasurable hle
      (comap_measurable (fun ω : S6 => ω 0)).stronglyMeasurable (int_eval 0)
  have hform : ret α = (((((fun ω : S6 => ω 3) + α • fun ω : S6 => ω 4) + fun ω : S6 => ω 5)
      + (-α) • fun ω : S6 => ω 0) + (-(√2)⁻¹) • fun ω : S6 => ω 1)
      + (-(√2)⁻¹) • fun ω : S6 => ω 2 := by
    funext ω; simp [ret]; ring
  have I := int_eval
  set m := MeasurableSpace.comap (fun ω : S6 => ω 0) inferInstance
  rw [hform]
  filter_upwards [condExp_add (μ := μ) (((((I 3).add ((I 4).smul α)).add (I 5)).add
      ((I 0).smul (-α))).add ((I 1).smul (-(√2)⁻¹))) ((I 2).smul (-(√2)⁻¹)) m,
    condExp_add (μ := μ) ((((I 3).add ((I 4).smul α)).add (I 5)).add
      ((I 0).smul (-α))) ((I 1).smul (-(√2)⁻¹)) m,
    condExp_add (μ := μ) (((I 3).add ((I 4).smul α)).add (I 5)) ((I 0).smul (-α)) m,
    condExp_add (μ := μ) ((I 3).add ((I 4).smul α)) (I 5) m,
    condExp_add (μ := μ) (I 3) ((I 4).smul α) m,
    condExp_smul (μ := μ) α (fun ω : S6 => ω 4) m,
    condExp_smul (μ := μ) (-α) (fun ω : S6 => ω 0) m,
    condExp_smul (μ := μ) (-(√2)⁻¹) (fun ω : S6 => ω 1) m,
    condExp_smul (μ := μ) (-(√2)⁻¹) (fun ω : S6 => ω 2) m,
    hj 1 (by decide), hj 2 (by decide), hj 3 (by decide), hj 4 (by decide), hj 5 (by decide)]
    with ω a1 a2 a3 a4 a5 b1 b2 b3 b4 c1 c2 c3 c4 c5
  rw [a1, Pi.add_apply, a2, Pi.add_apply, a3, Pi.add_apply, a4, Pi.add_apply, a5, Pi.add_apply,
    b1, b2, b3, b4]
  simp [c1, c2, c3, c4, c5, h0]

lemma gauss_ne : ∀ᵐ x ∂γ, x ≠ 0 := by
  rw [ae_iff]
  apply gaussianReal_absolutelyContinuous 0 one_ne_zero
  simp

lemma z_ne_zero : ∀ᵐ ω ∂μ, ω 0 ≠ 0 := by
  exact (mp_eval 0).quasiMeasurePreserving.ae gauss_ne

/-- `ρ_τ` vanishes only at `α = 0`, and is never a constant when `α ≠ 0`; in particular it is
not a multiple `θ` of the (constant) expected marginal netted fee. -/
theorem predictability_not_constant {α : ℝ} (hα : α ≠ 0) (c : ℝ) :
    ¬ ∀ᵐ ω ∂μ, -α * ω 0 = c := by
  intro h
  have := (Continuous.ae_eq_iff_eq μ (f := fun ω : S6 => -α * ω 0) (g := fun _ => c)
    (by fun_prop) continuous_const).1 h
  have h0 := congrFun this 0
  have h1 := congrFun this 1
  simp at h0 h1
  rw [← h0] at h1
  exact hα (by linarith)

/-- The dormant signal `s₂ = -sgn z`. -/
noncomputable def s2 (x : ℝ × ℝ × ℝ) : ℝ := -Real.sign x.1

lemma sign_meas : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

lemma s2_meas : Measurable s2 := (sign_meas.comp measurable_fst).neg

/-- Marginal gross profitability `g₂(ℙ) = E_ℙ[s₂ Δp]`. -/
noncomputable def g2 (P : Measure (ℝ × ℝ × ℝ)) : ℝ := ∫ x, s2 x * x.2.2 ∂P

lemma sign_abs_le (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

lemma int_sign_mul (j : Fin 6) : Integrable (fun ω : S6 => Real.sign (ω 0) * ω j) μ := by
  refine (int_eval j).bdd_mul (c := 1)
    (sign_meas.comp (measurable_pi_apply 0)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  exact sign_abs_le _

theorem g2_law (α : ℝ) : g2 (lawOf α) = α * gb := by
  unfold g2 lawOf
  rw [integral_map (obs_meas α).aemeasurable
    (Measurable.aestronglyMeasurable (f := fun x : ℝ × ℝ × ℝ => s2 x * x.2.2)
      (s2_meas.mul (measurable_snd.comp measurable_snd)))]
  have hform : ∀ ω : S6, s2 (obs α ω) * (obs α ω).2.2 =
      α * |ω 0| - (Real.sign (ω 0) * ω 3 + α * (Real.sign (ω 0) * ω 4)
        + Real.sign (ω 0) * ω 5 - (√2)⁻¹ * (Real.sign (ω 0) * ω 1)
        - (√2)⁻¹ * (Real.sign (ω 0) * ω 2)) := fun ω => by
    have : |ω 0| = Real.sign (ω 0) * ω 0 := by
      rcases lt_trichotomy (ω 0) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · simp [h]
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    rw [this]; simp only [s2, obs, ret]; ring
  have J := int_sign_mul
  have Z : ∀ j : Fin 6, j ≠ 0 → ∫ ω, Real.sign (ω 0) * ω j ∂μ = 0 :=
    fun j hj => cross_zero sign_meas hj
  simp only [hform]
  have K1 : Integrable (fun ω : S6 => Real.sign (ω 0) * ω 3 + α * (Real.sign (ω 0) * ω 4)) μ :=
    (J 3).add ((J 4).const_mul α)
  have K2 : Integrable (fun ω : S6 => Real.sign (ω 0) * ω 3 + α * (Real.sign (ω 0) * ω 4)
      + Real.sign (ω 0) * ω 5) μ := K1.add (J 5)
  have K3 : Integrable (fun ω : S6 => Real.sign (ω 0) * ω 3 + α * (Real.sign (ω 0) * ω 4)
      + Real.sign (ω 0) * ω 5 - (√2)⁻¹ * (Real.sign (ω 0) * ω 1)) μ := K2.sub ((J 1).const_mul _)
  have K4 : Integrable (fun ω : S6 => Real.sign (ω 0) * ω 3 + α * (Real.sign (ω 0) * ω 4)
      + Real.sign (ω 0) * ω 5 - (√2)⁻¹ * (Real.sign (ω 0) * ω 1)
      - (√2)⁻¹ * (Real.sign (ω 0) * ω 2)) μ := K3.sub ((J 2).const_mul _)
  rw [integral_sub ((int_eval 0).abs.const_mul α) K4, integral_const_mul, abs_eval,
    integral_sub K3 ((J 2).const_mul _), integral_sub K2 ((J 1).const_mul _),
    integral_add K1 (J 5), integral_add (J 3) ((J 4).const_mul α)]
  simp only [integral_const_mul]
  rw [Z 1 (by decide), Z 2 (by decide), Z 3 (by decide), Z 4 (by decide), Z 5 (by decide), gb]
  ring

lemma mean_sign : ∫ ω : S6, Real.sign (ω 0) ∂μ = 0 := by
  have hm : Measurable fun ω : S6 => Real.sign (ω 0) := sign_meas.comp (measurable_pi_apply 0)
  have h : ∫ ω : S6, Real.sign (ω 0) ∂μ = ∫ ω : S6, -Real.sign (ω 0) ∂μ := by
    conv_lhs => rw [← flip_mp.map_eq]
    rw [integral_map flip_mp.measurable.aemeasurable (by rw [flip_mp.map_eq]; exact hm.aestronglyMeasurable)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [flip, Real.sign_neg]
  rw [integral_neg] at h; linarith

/-- Netted marginal fee of the dormant signal: `E[τ'(u₀)s₂] = E[τ'(u₀)]E[s₂] = 0`. -/
lemma netted_zero (α : ℝ) {h : ℝ → ℝ} (hh : Measurable h) :
    ∫ x, h x.2.1 * s2 x ∂(lawOf α) = 0 := by
  unfold lawOf
  rw [integral_map (obs_meas α).aemeasurable
    (Measurable.aestronglyMeasurable (f := fun x : ℝ × ℝ × ℝ => h x.2.1 * s2 x)
      ((hh.comp (measurable_fst.comp measurable_snd)).mul s2_meas))]
  have hi : IndepFun (fun ω : S6 => h (ω 2 / √2)) (fun ω => -Real.sign (ω 0)) μ :=
    (indep_eval (by decide : (2 : Fin 6) ≠ 0)).comp
      (hh.comp (measurable_id.div_const _)) sign_meas.neg
  have := hi.integral_fun_mul_eq_mul_integral
    (hh.comp ((measurable_pi_apply 2).div_const _)).aestronglyMeasurable
    (sign_meas.comp (measurable_pi_apply 0)).neg.aestronglyMeasurable
  simp only [s2, obs]
  rw [this, integral_neg, mean_sign]; simp

lemma u0_memLp (n : ℕ) : MemLp (fun ω : S6 => ω 2 / √2) n μ := by
  simpa [div_eq_inv_mul] using (memLp_eval 2 n).const_mul (√2)⁻¹

lemma s2_memLp (n : ℕ) : MemLp (fun ω : S6 => -Real.sign (ω 0)) n μ :=
  MemLp.of_bound (sign_meas.comp (measurable_pi_apply 0)).neg.aestronglyMeasurable 1
    (Eventually.of_forall fun ω => by simpa using sign_abs_le (ω 0))

lemma fee_int_law {R : Rule} (hR : R.FeeClass) (α : ℝ) {v : ℝ × ℝ × ℝ → ℝ} (hv : Measurable v)
    (h : ∀ n : ℕ, MemLp (fun ω => v (obs α ω)) n μ) :
    Integrable (fun x => R.fee (v x)) (lawOf α) := by
  unfold lawOf
  rw [integrable_map_measure (Measurable.aestronglyMeasurable (f := fun x => R.fee (v x))
      ((Rule.fee_continuous hR).measurable.comp hv))
    (obs_meas α).aemeasurable]
  exact fee_integrable hR h

/-! ## The market -/

/-- Populations: ALL collections of appended sleeves with nonnegative exposure that satisfy the
profit-seeking assumption under every rule. -/
def JPop : Type _ := {A : Set (Sleeve (ℝ × ℝ × ℝ)) // ∀ k ∈ A, ∀ R : Rule, 0 ≤ k.w R ∧
  ProfitSeeking (objectiveOf (lawOf (alph R)) (fun x => x.2.1) R k.s
    (k.Pig (lawOf (alph R)))) (k.w R)}

open Classical in
/-- The market: `𝒲 = Var(u₁) + 2·1{some appended sleeve awake}`, `𝒲̄ = 1/2`, `ḡ = √(2/π)`. -/
noncomputable def JM : Market (ℝ × ℝ × ℝ) JPop where
  P0 := lawOf 0
  law := fun R => lawOf (alph R)
  law_prob := fun _ => inferInstance
  law_zero := fun R h => by rw [alph_zero h]
  u0 := fun x => x.2.1
  u0_meas := measurable_fst.comp measurable_snd
  PA := ⟨∅, by simp⟩
  app := fun B => B.1
  app_PA := rfl
  W := fun B R => Var[fun x => w1 R * (-x.1); lawOf (alph R)] +
    2 * (if ∃ k ∈ B.1, 0 < k.w R then 1 else 0)
  Wbar := 1 / 2
  gbar := gb
  gbar_pos := gb_pos

lemma var_desk (w α : ℝ) : Var[fun x => w * (-x.1); lawOf α] = w ^ 2 := by
  have hm : AEMeasurable (fun x : ℝ × ℝ × ℝ => w * (-x.1)) (lawOf α) := by fun_prop
  have h1 : MemLp (fun x : ℝ × ℝ × ℝ => w * (-x.1)) 2 (lawOf α) := by
    unfold lawOf
    rw [memLp_map_measure_iff (by fun_prop) (obs_meas α).aemeasurable]
    exact_mod_cast ((memLp_eval 0 2).neg.const_mul w)
  rw [variance_eq_sub h1]
  unfold lawOf
  rw [integral_map (obs_meas α).aemeasurable (by fun_prop),
    integral_map (obs_meas α).aemeasurable (by fun_prop)]
  have e1 : ∫ ω, w * (-(obs α ω).1) ∂μ = 0 := by
    simp only [obs, integral_const_mul, integral_neg, mean_eval]; simp
  have e2 : ∫ ω, ((fun x : ℝ × ℝ × ℝ => w * (-x.1)) ^ 2) (obs α ω) ∂μ = w ^ 2 := by
    have : ∀ ω : S6, ((fun x : ℝ × ℝ × ℝ => w * (-x.1)) ^ 2) (obs α ω) = w ^ 2 * ω 0 ^ 2 :=
      fun ω => by simp [obs]; ring
    simp only [this, integral_const_mul, sq_eval, mul_one]
  rw [e1, e2]; ring

theorem JM_W_PA (R : Rule) : JM.W JM.PA R = w1 R ^ 2 := by
  have h : ¬ ∃ k ∈ (JM.PA).1, 0 < k.w R := by rintro ⟨k, hk, -⟩; exact hk
  classical
  show Var[fun x => w1 R * (-x.1); lawOf (alph R)] +
    2 * (if ∃ k ∈ (JM.PA).1, 0 < k.w R then (1 : ℝ) else 0) = _
  rw [ite_eq_right h, var_desk]; ring

/-- The class of rules is not restricted by the background flow of this economy: every fee of
the class, gross or netted, belongs to it. -/
theorem JM_inClass {R : Rule} (hR : R.FeeClass) : JM.InClass R where
  fee := hR
  u0_int := fun _ => by
    show Integrable (fun x : ℝ × ℝ × ℝ => x.2.1) (lawOf (alph R))
    unfold lawOf
    rw [integrable_map_measure (by fun_prop) (obs_meas _).aemeasurable]
    have h := u0_memLp 1
    rw [Nat.cast_one] at h
    exact memLp_one_iff_integrable.1 h
  noAtom := fun _ => by
    show pAtom (lawOf (alph R)) (fun x => x.2.1) = 0
    unfold pAtom lawOf
    rw [Measure.map_apply (obs_meas _) (by measurability)]
    have h2 := (mp_eval 2).quasiMeasurePreserving.ae gauss_ne
    rw [ae_iff] at h2
    have : obs (alph R) ⁻¹' {x | x.2.1 = 0} = {ω : S6 | ¬ ω 2 ≠ 0} := by
      ext ω; simp [obs]
    rw [this, h2]; simp
  finiteFee := fun _ c _ => by
    show Integrable (fun x : ℝ × ℝ × ℝ => R.fee (|x.2.1| + c)) (lawOf (alph R))
    refine fee_int_law hR _ (v := fun x => |x.2.1| + c) (by fun_prop) fun n => ?_
    exact (u0_memLp n).abs.add (memLp_const c)

/-- The dormant twin's sleeve `s₂ = -sgn z`, linear gross profit, profit-seeking exposure. -/
noncomputable def k2 : Sleeve (ℝ × ℝ × ℝ) where
  s := s2
  Pig := fun P w => g2 P * w
  g := g2
  w := fun R => chooseW (objectiveOf (lawOf (alph R)) (fun x => x.2.1) R s2
    (fun w => g2 (lawOf (alph R)) * w))

/-- `𝒫_B = 𝒫_A ∪ {s₂}`. -/
noncomputable def PB : JPop := ⟨{k2}, by
  intro k hk R
  rw [mem_singleton_iff] at hk
  subst hk
  exact ⟨chooseW_nonneg _, profitSeeking_chooseW _⟩⟩

lemma k2_adm {R : Rule} (hR : R.FeeClass) (hz : ¬ R.IsZero) : JM.Admissible R k2 := by
  obtain ⟨ha, ha1⟩ := alph_mem hR hz
  have hmu : JM.mu R k2 = 1 := by
    show ∫ x, |s2 x| ∂(lawOf (alph R)) = 1
    unfold lawOf
    rw [integral_map (obs_meas _).aemeasurable s2_meas.abs.aestronglyMeasurable]
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (z_ne_zero.mono fun ω hω => ?_)]
    · simp
    · rcases hω.lt_or_gt with h | h
      · simp [s2, obs, Real.sign_of_neg h]
      · simp [s2, obs, Real.sign_of_pos h]
  have hI : ∀ c : ℝ, Integrable (fun x => R.fee (c * s2 x)) (lawOf (alph R)) := fun c =>
    fee_int_law hR _ (v := fun x => c * s2 x) (s2_meas.const_mul c)
      fun n => (s2_memLp n).const_mul c
  refine
    { baseline_deriv := ?_
      dormant0 := ?_
      int_s := ?_
      mu_pos := by rw [hmu]; norm_num
      int_fee := ⟨1, one_pos, hI 1, hI (-1)⟩
      hasDeriv := ?_
      gbound := ?_ }
  · exact ((hasDerivAt_id (0 : ℝ)).const_mul (g2 (lawOf 0))).congr_deriv (mul_one _)
  · show g2 (lawOf 0) ≤ 0
    rw [g2_law]; simp
  · show Integrable s2 (lawOf (alph R))
    exact Integrable.of_bound s2_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simpa [s2] using sign_abs_le x.1)
  · exact ((hasDerivAt_id (0 : ℝ)).const_mul (g2 (lawOf (alph R)))).congr_deriv (mul_one _)
  · rw [hmu, div_one]
    show |g2 (lawOf (alph R))| ≤ gb
    rw [g2_law, abs_of_nonneg (mul_nonneg ha.le gb_pos.le)]
    nlinarith [gb_pos]

lemma starRule_feeClass : starRule.FeeClass where
  τlin_nonneg := gb_pos.le
  φ_convex := convexOn_const _ convex_univ
  φ_C1 := contDiff_const
  φ_zero := rfl
  φ_deriv_zero := by simp [starRule]
  dominance := ⟨1, 1, one_pos, zero_le_one, fun u _ => by
    simp only [starRule, zero_div, abs_zero]; positivity⟩

/-- **All hypotheses (H1)–(H3) of the trilemma hold in this economy.** -/
theorem JM_hyp : JM.Hyp := by
  classical
  refine
    { w_nonneg := fun R _ B k hk => (B.2 k hk R).1
      profitSeeking := fun R _ B k hk => (B.2 k hk R).2
      W0 := fun R _ hz => ?_
      H1 := fun R _ B _ hex => ?_
      H2 := fun R hR hz => ?_
      H3 := ⟨starRule, JM_inClass starRule_feeClass, rfl, le_rfl, ?_⟩
      lock := fun R _ _ _ B _ hl => ?_ }
  · rw [JM_W_PA, w1_eq (deskEq_zero hz)]; norm_num [JM]
  · have hv := variance_nonneg (fun x : ℝ × ℝ × ℝ => w1 R * (-x.1)) (lawOf (alph R))
    have hex' : ∃ k ∈ B.1, 0 < k.w R := hex
    show (1 / 2 : ℝ) < Var[fun x => w1 R * (-x.1); lawOf (alph R)] +
      2 * (if ∃ k ∈ B.1, 0 < k.w R then 1 else 0)
    rw [ite_eq_left hex']; linarith
  · obtain ⟨ha, -⟩ := alph_mem hR.fee hz
    have hg : 0 < g2 (lawOf (alph R)) := by rw [g2_law]; exact mul_pos ha gb_pos
    refine ⟨PB, ?_, k2, rfl, ?_, hg, fun _ => ⟨?_, 1, one_pos, ?_, ?_⟩⟩
    · intro k hk
      have : k = k2 := hk
      subst this
      exact k2_adm hR.fee hz
    · show g2 (lawOf 0) ≤ 0
      rw [g2_law]; simp
    · have := netted_zero (alph R) (h := fun u => R.τlin * Real.sign u + deriv R.φ u)
        ((sign_meas.const_mul _).add (measurable_deriv _))
      show ∫ x, (R.τlin * Real.sign x.2.1 + deriv R.φ x.2.1) * s2 x ∂(lawOf (alph R)) < _
      rw [this]; exact hg
    · exact fee_int_law hR.fee _ (v := fun x => x.2.1 + 1 * s2 x)
        ((measurable_fst.comp measurable_snd).add (s2_meas.const_mul 1))
        fun n => (u0_memLp n).add ((s2_memLp n).const_mul 1)
    · exact fee_int_law hR.fee _ (v := fun x => x.2.1 - 1 * s2 x)
        ((measurable_fst.comp measurable_snd).sub (s2_meas.const_mul 1))
        fun n => (u0_memLp n).sub ((s2_memLp n).const_mul 1)
  · rw [JM_W_PA, w1_eq deskEq_star]
    show (1 - 2 / Real.pi) ^ 2 ≤ 1 / 2
    have h1 : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    have h2 : 1 / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith
  · have hn : ¬ ∃ k ∈ B.1, 0 < k.w R := fun ⟨k, hk, hw⟩ => by
      rw [hl k hk] at hw; exact lt_irrefl _ hw
    show Var[fun x => w1 R * (-x.1); lawOf (alph R)] +
      2 * (if ∃ k ∈ B.1, 0 < k.w R then (1 : ℝ) else 0) = JM.W JM.PA R
    rw [ite_eq_right hn, JM_W_PA, var_desk]; ring

/-- The setting to which `thm_2_8_trilemma` applies. -/
noncomputable def JS : Setting (ℝ × ℝ × ℝ) JPop := ⟨JM, JM_hyp⟩

/-- **prop:mf_joint_sat.**  In the explicit Gaussian economy `JM`: (H1)–(H3) hold together with
`𝒲(𝒫_A;0) = 1 > 1/2 = 𝒲̄`, `ḡ = √(2/π)`, `𝒲(𝒫_A;τ*) = (1-2/π)²` under `τ* = ḡ|u|`; the desk
exposure `w₁` is the unique price-taking equilibrium under every class rule; and for every nonzero
class fee, gross or netted, the predicted return `-α_τ z` has `α_τ ∈ (0,1]` and is not a.s. equal
to any constant, hence to no multiple of the constant `E[τ'(u₀)]` (the predictability form). -/
theorem joint_sat :
    JM.Hyp ∧ JM.gbar = √(2 / Real.pi) ∧ JM.Wbar = 1 / 2 ∧
    (∀ R : Rule, R.IsZero → JM.W JM.PA R = 1) ∧
    JM.W JM.PA starRule = (1 - 2 / Real.pi) ^ 2 ∧
    (∀ R : Rule, R.FeeClass → DeskEq R (w1 R) ∧ ∀ w, DeskEq R w → w = w1 R) ∧
    (∀ R : Rule, R.FeeClass → ¬ R.IsZero → 0 < alph R ∧ alph R ≤ 1 ∧
      ∀ c : ℝ, ¬ μ[ret (alph R) | MeasurableSpace.comap (fun ω : S6 => ω 0) inferInstance]
        =ᵐ[μ] fun _ => c) := by
  refine ⟨JM_hyp, rfl, rfl, fun R hz => ?_, ?_, fun R hR => ?_, fun R hR hz => ?_⟩
  · rw [JM_W_PA, w1_eq (deskEq_zero hz)]; norm_num
  · rw [JM_W_PA, w1_eq deskEq_star]
  · obtain ⟨w, hw⟩ := deskEq_exists hR
    rw [w1_eq hw]
    exact ⟨hw, fun w' h' => deskEq_unique h' hw⟩
  · obtain ⟨ha, ha1⟩ := alph_mem hR hz
    refine ⟨ha, ha1, fun c h => predictability_not_constant ha.ne' c ?_⟩
    exact (predicted_return (alph R)).symm.trans h

end V77JointSat
