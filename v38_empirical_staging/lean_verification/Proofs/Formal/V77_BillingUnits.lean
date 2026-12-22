import Mathlib
import Proofs.Formal.MF_NettingAtom
import Proofs.Formal.MF_SmoothClarke
import Proofs.Formal.V77_BangBang

/-!
# `prop:mf_attribution` (convex fees) and `prop:mf_audit_eq`

Real expectations over a probability space. Marginal fees are right derivatives at exposure `0`.

* Part (i), splitting: `split_marginal_fee` — for every convex `τ ≥ 0`, every (possibly random and
  exposure-dependent) number of units and every report policy, the marginal bill is the one-unit bill.
* Part (ii), merging, convex fees: `merge_marginal_fee`, `sign_pair_awakens`, `expost_rises_as_fast`.
* Part (ii), last sentence (Borel fees with linear growth): see `V77_BorelFee.lean`.
* `prop:mf_audit_eq`: `audit_iff`, `audit_min_probability`, regimes (a)–(c).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set MFNettingAtom V77BangBang
open MFSmoothClarke (lim0 marginalFee quot_sandwich tendsto_convex_fee_quotient)

namespace V77BillingUnits

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma deriv_of_tendsto {F : ℝ → ℝ} {L : ℝ} (h0 : F 0 = 0)
    (h : Tendsto (fun w => F w / w) (𝓝[>] 0) (𝓝 L)) : HasDerivWithinAt F L (Ioi 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine h.congr fun w => ?_
  rw [slope_def_field, h0, sub_zero, sub_zero]

/-! ## (i) Splitting -/

lemma lim0_mul {τ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : lim0 τ (t * x) = t * lim0 τ x := by
  unfold lim0
  have h1 : max (t * x) 0 = t * max x 0 := by rw [mul_max_of_nonneg _ _ ht, mul_zero]
  have h2 : max (-(t * x)) 0 = t * max (-x) 0 := by
    rw [mul_max_of_nonneg _ _ ht, mul_zero, mul_neg]
  rw [h1, h2]; ring

lemma lim0_le {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) (x : ℝ) : lim0 τ x ≤ τ x := by
  simpa using (quot_sandwich hτ h0 x one_pos le_rfl).1

/-- **Pointwise sandwich.** A flow `x` split into pieces `θ_j x`, `θ_j ≥ 0`, `Σ θ_j = 1`, is billed at least
the supporting kink `ℓ_τ(x)` and at most `τ(x)`. -/
theorem split_sandwich {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) {ι : Type*}
    (J : Finset ι) (θ : ι → ℝ) (hθ : ∀ j ∈ J, 0 ≤ θ j) (hsum : ∑ j ∈ J, θ j = 1) (x : ℝ) :
    lim0 τ x ≤ ∑ j ∈ J, τ (θ j * x) ∧ ∑ j ∈ J, τ (θ j * x) ≤ τ x := by
  constructor
  · calc lim0 τ x = ∑ j ∈ J, lim0 τ (θ j * x) := by
          rw [Finset.sum_congr rfl fun j hj => lim0_mul (hθ j hj) x, ← Finset.sum_mul, hsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => lim0_le hτ h0 _
  · calc ∑ j ∈ J, τ (θ j * x) ≤ ∑ j ∈ J, θ j * τ x := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h1 : θ j ≤ 1 := by
            rw [← hsum]; exact Finset.single_le_sum hθ hj
          have h := hτ.2 (mem_univ x) (mem_univ (0 : ℝ)) (hθ j hj) (by linarith : (0 : ℝ) ≤ 1 - θ j)
            (by ring)
          simpa [smul_eq_mul, h0] using h
      _ = τ x := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **`prop:mf_attribution` (i), splitting.** `τ` convex with `τ 0 = 0`, `s` integrable,
`E[τ(δ₀ s)] < ∞`. At exposure `w` in state `ω` the firm uses `n w ω` units that carry only this
sleeve's flow, with shares `θ w ω j ≥ 0` summing to one: any number of units and any report policy,
fixed in advance or chosen after the flows are seen. Then the expected bill has the same right
derivative at `0` as with one unit per sleeve, `τ'_+(0) E s₊ - τ'_-(0) E s₋`.
The only regularity asked of the policy is that the bill is a random variable (a.e. strongly
measurable). -/
theorem split_marginal_fee {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0)
    {s : Ω → ℝ} (hs : Integrable s μ) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hint : Integrable (fun ω => τ (δ0 * s ω)) μ)
    (n : ℝ → Ω → ℕ) (θ : ℝ → Ω → ℕ → ℝ) (hθ : ∀ w ω j, 0 ≤ θ w ω j)
    (hsum : ∀ w ω, ∑ j ∈ Finset.range (n w ω), θ w ω j = 1)
    (hmeas : ∀ w, AEStronglyMeasurable
      (fun ω => ∑ j ∈ Finset.range (n w ω), τ (θ w ω j * (w * s ω))) μ) :
    HasDerivWithinAt (fun w => ∫ ω, ∑ j ∈ Finset.range (n w ω), τ (θ w ω j * (w * s ω)) ∂μ)
      (marginalFee μ τ s) (Ioi 0) 0 ∧
    HasDerivWithinAt (fun w => ∫ ω, τ (w * s ω) ∂μ) (marginalFee μ τ s) (Ioi 0) 0 := by
  have hq := tendsto_convex_fee_quotient hτ h0 hs hδ0 hint
  refine ⟨deriv_of_tendsto (by simp [h0]) ?_, deriv_of_tendsto (by simp [h0]) hq⟩
  have hL : Integrable (fun ω => lim0 τ (s ω)) μ :=
    (hs.pos_part.const_mul _).sub (hs.neg_part.const_mul _)
  have hfee : marginalFee μ τ s = ∫ ω, lim0 τ (s ω) ∂μ := by
    unfold marginalFee lim0
    rw [integral_sub (hs.pos_part.const_mul _) (hs.neg_part.const_mul _),
      integral_const_mul, integral_const_mul]
  have hcont : Continuous τ := continuousOn_univ.mp (hτ.continuousOn isOpen_univ)
  have hsw := fun w ω => split_sandwich hτ h0 (Finset.range (n w ω)) (θ w ω)
    (fun j _ => hθ w ω j) (hsum w ω) (w * s ω)
  have hintw : ∀ w ∈ Ioc (0 : ℝ) δ0, Integrable (fun ω => τ (w * s ω)) μ := by
    intro w hw
    refine Integrable.mono' ((hL.abs.const_mul w).add ((hint.abs.div_const δ0).const_mul w))
      (hcont.comp_aestronglyMeasurable (hs.const_mul w).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun ω => ?_
    obtain ⟨a, b⟩ := quot_sandwich hτ h0 (s ω) hw.1 hw.2
    rw [le_div_iff₀ hw.1] at a
    rw [div_le_iff₀ hw.1] at b
    have c1 := neg_abs_le (lim0 τ (s ω))
    have c2 := le_abs_self (τ (δ0 * s ω))
    have c3 : τ (δ0 * s ω) / δ0 ≤ |τ (δ0 * s ω)| / δ0 := by gcongr
    have c4 : 0 ≤ |τ (δ0 * s ω)| / δ0 := by positivity
    show ‖τ (w * s ω)‖ ≤ w * |lim0 τ (s ω)| + w * (|τ (δ0 * s ω)| / δ0)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [hw.1, abs_nonneg (lim0 τ (s ω))]
  have hbill : ∀ w ∈ Ioc (0 : ℝ) δ0,
      Integrable (fun ω => ∑ j ∈ Finset.range (n w ω), τ (θ w ω j * (w * s ω))) μ := by
    intro w hw
    refine Integrable.mono' ((hL.abs.const_mul w).add (hintw w hw).abs) (hmeas w)
      (Eventually.of_forall fun ω => ?_)
    obtain ⟨a, b⟩ := hsw w ω
    rw [lim0_mul hw.1.le] at a
    show ‖_‖ ≤ w * |lim0 τ (s ω)| + |τ (w * s ω)|
    rw [Real.norm_eq_abs, abs_le]
    have c1 := neg_abs_le (lim0 τ (s ω))
    have c2 := le_abs_self (τ (w * s ω))
    constructor <;> nlinarith [hw.1, abs_nonneg (lim0 τ (s ω)), abs_nonneg (τ (w * s ω))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT hδ0] with w hw
    rw [hfee, le_div_iff₀ hw.1, ← integral_mul_const]
    refine integral_mono (hL.mul_const w) (hbill w hw) fun ω => ?_
    have := (hsw w ω).1
    rw [lim0_mul hw.1.le] at this
    show lim0 τ (s ω) * w ≤ _
    linarith
  · filter_upwards [Ioc_mem_nhdsGT hδ0] with w hw
    have hw0 : 0 < w := hw.1
    exact div_le_div_of_nonneg_right
      (integral_mono (hbill w hw) (hintw w hw) fun ω => (hsw w ω).2) hw0.le

/-- For the pure kink the bill itself does not depend on the split. -/
theorem split_pure_kink (c : ℝ) {ι : Type*} (J : Finset ι) (θ : ι → ℝ)
    (hθ : ∀ j ∈ J, 0 ≤ θ j) (hsum : ∑ j ∈ J, θ j = 1) (x : ℝ) :
    ∑ j ∈ J, c * |θ j * x| = c * |x| := by
  rw [Finset.sum_congr rfl fun j hj => by
    rw [abs_mul, abs_of_nonneg (hθ j hj), ← mul_assoc, mul_comm c, mul_assoc],
    ← Finset.sum_mul, hsum, one_mul]

/-! ## (ii) Merging -/

/-- A convex function on the line is differentiable off a countable set. -/
theorem convex_countable_nondiff {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) :
    {x | ¬ DifferentiableAt ℝ τ x}.Countable := by
  have hint : ∀ x : ℝ, x ∈ interior (univ : Set ℝ) := by simp
  refine Countable.mono (s₂ := {x | derivWithin τ (Iio x) x < derivWithin τ (Ioi x) x}) ?_ ?_
  · intro x hx
    refine lt_of_le_of_ne (hτ.leftDeriv_le_rightDeriv_of_mem_interior (hint x)) fun he => hx ?_
    have h1 := hτ.hasDerivWithinAt_leftDeriv_of_mem_interior (hint x)
    have h2 := hτ.hasDerivWithinAt_rightDeriv_of_mem_interior (hint x)
    rw [he] at h1
    have h3 := (hasDerivWithinAt_Iio_iff_Iic.1 h1).union (hasDerivWithinAt_Ioi_iff_Ici.1 h2)
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h3
    exact h3.differentiableAt
  · have key : ∀ x y : ℝ, x < y → derivWithin τ (Ioi x) x ≤ derivWithin τ (Iio y) y := fun x y h =>
      (hτ.rightDeriv_le_slope_of_mem_interior (hint x) (mem_univ y) h).trans
        (hτ.slope_le_leftDeriv_of_mem_interior (mem_univ x) (hint y) h)
    have hq : ∀ x : ℝ, ∃ q : ℚ, derivWithin τ (Iio x) x < derivWithin τ (Ioi x) x →
        derivWithin τ (Iio x) x < q ∧ (q : ℝ) < derivWithin τ (Ioi x) x := by
      intro x
      by_cases h : derivWithin τ (Iio x) x < derivWithin τ (Ioi x) x
      · obtain ⟨q, hq⟩ := exists_rat_btwn h
        exact ⟨q, fun _ => hq⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose q hq using hq
    refine Set.countable_iff_exists_injOn.2 ⟨fun x => Encodable.encode (q x), ?_⟩
    intro x hx y hy hxy
    have hxy' : q x = q y := Encodable.encode_injective hxy
    by_contra hne
    have hx' := hq x hx
    have hy' := hq y hy
    rw [hxy'] at hx'
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [key x y h]
    · linarith [key y x h]

/-- An atomless flow avoids the kinks of a convex fee almost surely. -/
theorem ae_differentiable_of_atomless {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) {u0 : Ω → ℝ}
    (hat : ∀ x, μ {ω | u0 ω = x} = 0) : ∀ᵐ ω ∂μ, DifferentiableAt ℝ τ (u0 ω) := by
  rw [ae_iff]
  have : {ω | ¬ DifferentiableAt ℝ τ (u0 ω)}
      = ⋃ x ∈ {x | ¬ DifferentiableAt ℝ τ x}, {ω | u0 ω = x} := by
    ext ω; simp
  rw [this, measure_biUnion_null_iff (convex_countable_nondiff hτ)]
  exact fun x _ => hat x

/-- Incremental expected bill when the sleeve is billed in the unit that carries `u0`. -/
noncomputable def mergeFee (μ : Measure Ω) (u0 : Ω → ℝ) (τ : ℝ → ℝ) (s : Ω → ℝ) (w : ℝ) : ℝ :=
  ∫ ω, (τ (u0 ω + w * s ω) - τ (u0 ω)) ∂μ

/-- **`prop:mf_attribution` (ii), marginal fee of a merged unit.** Convex `τ`; `u0` a.s. off the kinks of
`τ` (automatic for atomless `u0`); `E τ(u0)`, `E τ(u0 ± δ₀ s)` finite; `s` independent of `u0`,
`0 < E|s| < ∞`. Then `τ'(u0)` is integrable and the marginal fee is `E[τ'(u0)] E[s]`. -/
theorem merge_marginal_fee {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) {u0 s : Ω → ℝ}
    (hum : Measurable u0) (hsm : Measurable s) (hind : IndepFun u0 s μ)
    (hs : Integrable s μ) (hpos : 0 < ∫ ω, |s ω| ∂μ)
    (hd : ∀ᵐ ω ∂μ, DifferentiableAt ℝ τ (u0 ω))
    (hu : Integrable (fun ω => τ (u0 ω)) μ) {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hp : Integrable (fun ω => τ (u0 ω + δ0 * s ω)) μ)
    (hm : Integrable (fun ω => τ (u0 ω - δ0 * s ω)) μ) :
    Integrable (fun ω => deriv τ (u0 ω)) μ ∧
    HasDerivWithinAt (mergeFee μ u0 τ s) ((∫ ω, deriv τ (u0 ω) ∂μ) * ∫ ω, s ω ∂μ) (Ioi 0) 0 := by
  have hcont : Continuous τ := continuousOn_univ.mp (hτ.continuousOn isOpen_univ)
  have hdm : Measurable (deriv τ) := measurable_deriv τ
  -- pointwise limit of the quotient
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun w => dq τ (u0 ω) (s ω) w) (𝓝[>] 0)
      (𝓝 (deriv τ (u0 ω) * s ω)) := by
    filter_upwards [hd] with ω hω
    have h1 : HasDerivAt (fun w : ℝ => u0 ω + w * s ω) (s ω) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (s ω)).const_add (u0 ω)
    have h2 : HasDerivAt τ (deriv τ (u0 ω)) (u0 ω + 0 * s ω) := by simpa using hω.hasDerivAt
    have h3 := (h2.comp (0 : ℝ) h1).tendsto_slope_zero_right
    simpa [dq, Function.comp_def] using h3
  set b : Ω → ℝ := fun ω => |dq τ (u0 ω) (s ω) δ0| + |dq τ (u0 ω) (s ω) (-δ0)| with hb
  have hbi : Integrable b μ := by
    refine Integrable.add ?_ ?_
    · exact ((hp.sub hu).const_mul δ0⁻¹).abs
    · have : Integrable (fun ω => τ (u0 ω + -δ0 * s ω)) μ :=
        hm.congr (Eventually.of_forall fun ω => by
          show τ (u0 ω - δ0 * s ω) = τ (u0 ω + -δ0 * s ω)
          congr 1; ring)
      exact ((this.sub hu).const_mul (-δ0)⁻¹).abs
  have hbd : ∀ w ∈ Ioc (0 : ℝ) δ0, ∀ ω, |dq τ (u0 ω) (s ω) w| ≤ b ω := fun w hw ω =>
    dq_bounds hτ (u0 ω) (s ω) hδ0 hw.1.ne' ⟨by linarith [hw.1], hw.2⟩
  have hprod : Integrable (fun ω => deriv τ (u0 ω) * s ω) μ := by
    refine Integrable.mono' hbi ((hdm.comp hum).mul hsm).aestronglyMeasurable ?_
    filter_upwards [hlim] with ω hω
    refine le_of_tendsto hω.abs ?_
    filter_upwards [Ioc_mem_nhdsGT hδ0] with w hw using hbd w hw ω
  have hI : IndepFun (fun ω => deriv τ (u0 ω)) s μ := hind.comp hdm measurable_id
  constructor
  · refine hI.integrable_left_of_integrable_op (· * ·) 1 one_ne_zero (fun x y => by simp [enorm_mul])
      hprod (hdm.comp hum).aestronglyMeasurable hsm.aestronglyMeasurable ?_
    intro h0
    have : ∫ ω, |s ω| ∂μ = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
      · simp
      · filter_upwards [h0] with ω hω; simp [hω]
    linarith
  · refine deriv_of_tendsto (by simp [mergeFee]) ?_
    rw [← hI.integral_fun_mul_eq_mul_integral (hdm.comp hum).aestronglyMeasurable
      hsm.aestronglyMeasurable]
    have e : (fun w => mergeFee μ u0 τ s w / w) = fun w => ∫ ω, dq τ (u0 ω) (s ω) w ∂μ := by
      funext w
      unfold mergeFee dq
      rw [integral_const_mul]; ring
    rw [e]
    refine tendsto_integral_filter_of_dominated_convergence b ?_ ?_ hbi hlim
    · refine Eventually.of_forall fun w => ?_
      exact (((hcont.measurable.comp (hum.add (hsm.const_mul w))).sub
        (hcont.measurable.comp hum)).const_mul w⁻¹).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT hδ0] with w hw
      exact Eventually.of_forall fun ω => hbd w hw ω

lemma int_abs_of_nonneg {s : Ω → ℝ} (h : ∀ᵐ ω ∂μ, 0 ≤ s ω) : ∫ ω, |s ω| ∂μ = ∫ ω, s ω ∂μ :=
  integral_congr_ae (h.mono fun _ hω => abs_of_nonneg hω)

lemma int_abs_of_nonpos {s : Ω → ℝ} (h : ∀ᵐ ω ∂μ, s ω ≤ 0) : ∫ ω, |s ω| ∂μ = -∫ ω, s ω ∂μ := by
  rw [← integral_neg]; exact integral_congr_ae (h.mono fun _ hω => abs_of_nonpos hω)

/-- Awakening: the net objective has a strictly positive right derivative at `0`. -/
def Awakens (k : Twin μ) (C : ℝ → ℝ) : Prop :=
  ∃ D, 0 < D ∧ HasDerivWithinAt (fun w => k.Pig w - C w) D (Ioi 0) 0

/-- Sign-pair step: a marginal fee linear in the signal, `c E[s]`, cannot hold both twins of a pair. -/
theorem linear_margin_awakens (kp km : Twin μ) (hkp : ∀ᵐ ω ∂μ, 0 ≤ kp.s ω)
    (hkm : ∀ᵐ ω ∂μ, km.s ω ≤ 0) (hgp : 0 < kp.g) (hgm : 0 < km.g) {c : ℝ} {Cp Cm : ℝ → ℝ}
    (hCp : HasDerivWithinAt Cp (c * ∫ ω, kp.s ω ∂μ) (Ioi 0) 0)
    (hCm : HasDerivWithinAt Cm (c * ∫ ω, km.s ω ∂μ) (Ioi 0) 0) :
    Awakens kp Cp ∨ Awakens km Cm := by
  have h1 := kp.mu_pos
  have h2 := km.mu_pos
  rw [int_abs_of_nonneg hkp] at h1
  rw [int_abs_of_nonpos hkm] at h2
  rcases le_total c 0 with hc | hc
  · exact Or.inl ⟨_, by nlinarith, kp.hasDeriv.sub hCp⟩
  · exact Or.inr ⟨_, by nlinarith, km.hasDeriv.sub hCm⟩

/-- **`prop:mf_attribution` (ii), awakening.** For every convex fee `τ` and atomless `u0`, one twin of
each independent sign pair with `g = ḡ E|s| > 0` awakens when billed in the merged unit, whatever
the kink of `τ`. (`τ 0 = 0` is not needed.) -/
theorem sign_pair_awakens {τ : ℝ → ℝ} (hτ : ConvexOn ℝ univ τ) {u0 : Ω → ℝ} (hum : Measurable u0)
    (hat : ∀ x, μ {ω | u0 ω = x} = 0) (hu : Integrable (fun ω => τ (u0 ω)) μ) {gbar δ0 : ℝ}
    (hg : 0 < gbar) (hδ0 : 0 < δ0) (kp km : Twin μ)
    (hk : ∀ k ∈ ({kp, km} : Set (Twin μ)), Measurable k.s ∧ IndepFun u0 k.s μ ∧
      k.g = gbar * ∫ ω, |k.s ω| ∂μ ∧ Integrable (fun ω => τ (u0 ω + δ0 * k.s ω)) μ ∧
      Integrable (fun ω => τ (u0 ω - δ0 * k.s ω)) μ)
    (hkp : ∀ᵐ ω ∂μ, 0 ≤ kp.s ω) (hkm : ∀ᵐ ω ∂μ, km.s ω ≤ 0) :
    Awakens kp (mergeFee μ u0 τ kp.s) ∨ Awakens km (mergeFee μ u0 τ km.s) := by
  have hd := ae_differentiable_of_atomless hτ hat
  obtain ⟨p1, p2, p3, p4, p5⟩ := hk kp (by simp)
  obtain ⟨m1, m2, m3, m4, m5⟩ := hk km (by simp)
  exact linear_margin_awakens kp km hkp hkm (by rw [p3]; exact mul_pos hg kp.mu_pos)
    (by rw [m3]; exact mul_pos hg km.mu_pos)
    (merge_marginal_fee hτ hum p1 p2 kp.integrable_s kp.mu_pos hd hu hδ0 p4 p5).2
    (merge_marginal_fee hτ hum m1 m2 km.integrable_s km.mu_pos hd hu hδ0 m4 m5).2

/-- **Ex post reports.** If the firm's bill `C'` is no larger than `C` for small `w > 0` and `C' 0 = C 0`,
net profit under `C'` rises at least as fast: every number below the right derivative `D` under `C` is
eventually below the difference quotient under `C'` (so both Dini derivatives are at least `D`). -/
theorem expost_rises_as_fast (k : Twin μ) {C C' : ℝ → ℝ} {D : ℝ}
    (hD : HasDerivWithinAt (fun w => k.Pig w - C w) D (Ioi 0) 0)
    (h0 : C' 0 = C 0) (hle : ∀ᶠ w in 𝓝[>] 0, C' w ≤ C w) {D' : ℝ} (hD' : D' < D) :
    ∀ᶠ w in 𝓝[>] 0, D' < ((k.Pig w - C' w) - (k.Pig 0 - C' 0)) / w := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hD
  filter_upwards [hD.eventually (lt_mem_nhds hD'), hle, self_mem_nhdsWithin] with w h1 h2 h3
  rw [slope_def_field, sub_zero] at h1
  have h3' : 0 < w := h3
  refine h1.trans_le ?_
  rw [h0]
  gcongr

/-- The ex post bill `min(τ(ws), τ(u0+ws) - τ(u0))` satisfies the hypothesis of
`expost_rises_as_fast`. -/
theorem expost_bill_le {τ : ℝ → ℝ} {u0 s : Ω → ℝ} {w : ℝ}
    (hu : Integrable (fun ω => τ (u0 ω)) μ) (h1 : Integrable (fun ω => τ (w * s ω)) μ)
    (h2 : Integrable (fun ω => τ (u0 ω + w * s ω)) μ) :
    ∫ ω, min (τ (w * s ω)) (τ (u0 ω + w * s ω) - τ (u0 ω)) ∂μ ≤ mergeFee μ u0 τ s w :=
  integral_mono (h1.inf (h2.sub hu)) (h2.sub hu) fun _ => min_le_right _ _

/-! ## `prop:mf_audit_eq` -/

section audit
variable [IsProbabilityMeasure μ] {u0 : Ω → ℝ}

/-- `c = E[τ'(u0)] = τ_lin E[sgn u0]`. -/
noncomputable def cMerge (μ : Measure Ω) (u0 : Ω → ℝ) (τ : ℝ) : ℝ :=
  τ * ∫ ω, Real.sign (u0 ω) ∂μ

omit [IsProbabilityMeasure μ] in
lemma cMerge_eq_deriv {τ : ℝ} (hat : μ {ω | u0 ω = 0} = 0) :
    cMerge μ u0 τ = ∫ ω, deriv (fun u : ℝ => τ * |u|) (u0 ω) ∂μ := by
  unfold cMerge
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  have : ∀ᵐ ω ∂μ, u0 ω ≠ 0 := by rw [ae_iff]; simpa using hat
  filter_upwards [this] with ω hω
  rcases lt_or_gt_of_ne hω with h | h
  · rw [Real.sign_of_neg h, ((hasDerivAt_abs_neg h).const_mul τ).deriv]
  · rw [Real.sign_of_pos h, ((hasDerivAt_abs_pos h).const_mul τ).deriv]

lemma abs_cMerge_le (τ : ℝ) (hτ : 0 ≤ τ) : |cMerge μ u0 τ| ≤ τ := by
  unfold cMerge
  rw [abs_mul, abs_of_nonneg hτ]
  refine mul_le_of_le_one_right hτ ?_
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => Real.sign (u0 ω)) (C := 1)
    (Eventually.of_forall fun ω => by
      rcases Real.sign_apply_eq (u0 ω) with h | h | h <;> simp [h])
  simpa using this

/-- Symmetric background flow gives `c = 0`. -/
lemma cMerge_symm (hum : Measurable u0) (τ : ℝ) (hsym : μ.map u0 = μ.map (fun ω => -u0 ω)) :
    cMerge μ u0 τ = 0 := by
  have h1 : ∫ ω, Real.sign (u0 ω) ∂μ = ∫ x, Real.sign x ∂(μ.map u0) :=
    (integral_map hum.aemeasurable measurable_real_sign.aestronglyMeasurable).symm
  have h2 : ∫ ω, Real.sign (-u0 ω) ∂μ = ∫ x, Real.sign x ∂(μ.map u0) := by
    rw [hsym]
    exact (integral_map hum.neg.aemeasurable measurable_real_sign.aestronglyMeasurable).symm
  simp only [Real.sign_neg, integral_neg] at h2
  unfold cMerge
  rw [show ∫ ω, Real.sign (u0 ω) ∂μ = 0 by linarith, mul_zero]

/-- Expected cost of merging under audit: merged bill plus expected fine `π = p_a φ` per unit of the
sleeve's flow. -/
noncomputable def mergedCost (μ : Measure Ω) (u0 : Ω → ℝ) (τ pa φ : ℝ) (s : Ω → ℝ) (w : ℝ) : ℝ :=
  netFee μ u0 τ s w + pa * φ * ∫ ω, |w * s ω| ∂μ

/-- Marginal cost of a merged independent sleeve: `c E[s] + p_a φ E|s|`. -/
theorem mergedCost_deriv (hum : Measurable u0) (hu : Integrable u0 μ)
    (hat : μ {ω | u0 ω = 0} = 0) {s : Ω → ℝ} (hsm : Measurable s) (hs : Integrable s μ)
    (hind : IndepFun u0 s μ) (τ pa φ : ℝ) :
    HasDerivWithinAt (mergedCost μ u0 τ pa φ s)
      (cMerge μ u0 τ * ∫ ω, s ω ∂μ + pa * φ * ∫ ω, |s ω| ∂μ) (Ioi 0) 0 := by
  have h := netFee_deriv hum hu hs τ
  have hI : IndepFun (fun ω => Real.sign (u0 ω)) s μ := hind.comp measurable_real_sign measurable_id
  rw [center_eq, hI.integral_fun_mul_eq_mul_integral
    (measurable_real_sign.comp hum).aestronglyMeasurable hsm.aestronglyMeasurable,
    atomTerm, pAtom, hat] at h
  have h2 := grossFee_deriv (μ := μ) s (pa * φ)
  have h3 := h.add h2
  have e : (fun w => netFee μ u0 τ s w + grossFee μ (pa * φ) s w) = mergedCost μ u0 τ pa φ s := by
    funext w; unfold mergedCost grossFee; rw [integral_const_mul]
  rw [← e]
  convert h3 using 1
  unfold cMerge; simp; ring

/-- Truthful separate billing weakly dominates merging at the dormancy margin. -/
def TruthfulDominates (μ : Measure Ω) (u0 : Ω → ℝ) (τ pa φ : ℝ) (s : Ω → ℝ) : Prop :=
  ∃ a b, HasDerivWithinAt (grossFee μ τ s) a (Ioi 0) 0 ∧
    HasDerivWithinAt (mergedCost μ u0 τ pa φ s) b (Ioi 0) 0 ∧ a ≤ b

/-- **`prop:mf_audit_eq`, the iff.** Atomless-at-zero background flow, pure kink. If
`p_a φ ≥ τ + |c|`, truthful billing weakly dominates merging for **every** independent sleeve;
conversely, if it does so for the two twins of one independent sign pair, then `p_a φ ≥ τ + |c|`. -/
theorem audit_iff (hum : Measurable u0) (hu : Integrable u0 μ) (hat : μ {ω | u0 ω = 0} = 0)
    (τ pa φ : ℝ) (kp km : Twin μ) (hmp : Measurable kp.s) (hmm : Measurable km.s)
    (hip : IndepFun u0 kp.s μ) (him : IndepFun u0 km.s μ)
    (hkp : ∀ᵐ ω ∂μ, 0 ≤ kp.s ω) (hkm : ∀ᵐ ω ∂μ, km.s ω ≤ 0) :
    (τ + |cMerge μ u0 τ| ≤ pa * φ → ∀ k : Twin μ, Measurable k.s → IndepFun u0 k.s μ →
      TruthfulDominates μ u0 τ pa φ k.s) ∧
    (TruthfulDominates μ u0 τ pa φ kp.s ∧ TruthfulDominates μ u0 τ pa φ km.s →
      τ + |cMerge μ u0 τ| ≤ pa * φ) := by
  have hu' := uniqueDiffWithinAt_Ioi (0 : ℝ)
  constructor
  · intro h k hkmeas hki
    refine ⟨_, _, grossFee_deriv k.s τ,
      mergedCost_deriv hum hu hat hkmeas k.integrable_s hki τ pa φ, ?_⟩
    have h1 : |∫ ω, k.s ω ∂μ| ≤ ∫ ω, |k.s ω| ∂μ := abs_integral_le_integral_abs
    have h2 : -(|cMerge μ u0 τ| * ∫ ω, |k.s ω| ∂μ) ≤ cMerge μ u0 τ * ∫ ω, k.s ω ∂μ := by
      refine (neg_le_neg (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))).trans ?_
      rw [← abs_mul]; exact neg_abs_le _
    nlinarith [mul_le_mul_of_nonneg_right h k.mu_pos.le]
  · rintro ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩
    have e1 := hu'.eq_deriv _ ha (grossFee_deriv kp.s τ)
    have e2 := hu'.eq_deriv _ hb (mergedCost_deriv hum hu hat hmp kp.integrable_s hip τ pa φ)
    have e3 := hu'.eq_deriv _ ha' (grossFee_deriv km.s τ)
    have e4 := hu'.eq_deriv _ hb' (mergedCost_deriv hum hu hat hmm km.integrable_s him τ pa φ)
    have m1 := kp.mu_pos
    have m2 := km.mu_pos
    rw [e1, e2, int_abs_of_nonneg hkp] at hab
    rw [e3, e4, int_abs_of_nonpos hkm] at hab'
    rw [int_abs_of_nonneg hkp] at m1
    rw [int_abs_of_nonpos hkm] at m2
    have h1 : τ ≤ cMerge μ u0 τ + pa * φ := by
      by_contra hc; push Not at hc; nlinarith
    have h2 : τ ≤ -cMerge μ u0 τ + pa * φ := by
      by_contra hc; push Not at hc; nlinarith
    rcases abs_cases (cMerge μ u0 τ) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **Minimum audit probability, eq. (mf_audit_rate).** For `φ > 0` the least `p ∈ [0,1]` with
`p φ ≥ τ + |c|` is `(τ + |c|)/φ ≤ 2τ/φ`; such a `p` exists iff `φ ≥ τ + |c|`. For a strictly
increasing audit cost it is therefore also the cost-minimizing deterrent probability. -/
theorem audit_min_probability {τ φ : ℝ} (hτ : 0 < τ) (hφ : 0 < φ) :
    let c := cMerge μ u0 τ
    ((∃ p ∈ Icc (0 : ℝ) 1, τ + |c| ≤ p * φ) ↔ τ + |c| ≤ φ) ∧
    (τ + |c| ≤ φ → IsLeast {p | p ∈ Icc (0 : ℝ) 1 ∧ τ + |c| ≤ p * φ} ((τ + |c|) / φ)) ∧
    (τ + |c|) / φ ≤ 2 * τ / φ ∧ ((τ + |c|) / φ = 2 * τ / φ ↔ |c| = τ) ∧
    (c = 0 → (τ + |c|) / φ = τ / φ) ∧
    (∀ K : ℝ → ℝ, StrictMonoOn K (Icc 0 1) → ∀ p ∈ Icc (0 : ℝ) 1, τ + |c| ≤ p * φ →
      K ((τ + |c|) / φ) ≤ K p) := by
  intro c
  have hc : |c| ≤ τ := abs_cMerge_le τ hτ.le
  have hc0 := abs_nonneg c
  refine ⟨⟨?_, fun h => ⟨1, by simp, by linarith⟩⟩, fun h => ⟨⟨⟨by positivity, ?_⟩, ?_⟩, ?_⟩, ?_, ?_,
    fun h => by simp [h], ?_⟩
  · rintro ⟨p, ⟨-, hp1⟩, h⟩; nlinarith
  · rwa [div_le_one hφ]
  · rw [div_mul_cancel₀ _ hφ.ne']
  · rintro p ⟨-, h2⟩; rwa [div_le_iff₀ hφ]
  · gcongr; linarith
  · rw [div_left_inj' hφ.ne']; constructor <;> intro h <;> linarith
  · intro K hK p hp h
    have h1 : (τ + |c|) / φ ≤ p := by rwa [div_le_iff₀ hφ]
    exact hK.monotoneOn ⟨by positivity, h1.trans hp.2⟩ hp h1

/-- Ex post choice after `(u0, s)` is seen: the cheaper of separate billing and merging with the
expected fine. -/
noncomputable def expostCost (μ : Measure Ω) (u0 : Ω → ℝ) (τ pen : ℝ) (s : Ω → ℝ) (w : ℝ) : ℝ :=
  ∫ ω, min (τ * |w * s ω|) (τ * |u0 ω + w * s ω| - τ * |u0 ω| + pen * |w * s ω|) ∂μ

omit [IsProbabilityMeasure μ] in
/-- **Regime (c), sufficiency.** With `p_a φ ≥ 2τ`, merging is never cheaper, state by state, so the
ex post cost equals the separate bill for every sleeve and every joint law. -/
theorem expost_deterred {τ pen : ℝ} (hτ : 0 ≤ τ) (hπ : 2 * τ ≤ pen) (s : Ω → ℝ) :
    expostCost μ u0 τ pen s = grossFee μ τ s := by
  funext w
  unfold expostCost grossFee
  congr 1; funext ω
  refine min_eq_left ?_
  have h1 : |u0 ω| ≤ |u0 ω + w * s ω| + |w * s ω| := by
    have := abs_sub (u0 ω + w * s ω) (w * s ω); simpa using this
  nlinarith [mul_le_mul_of_nonneg_left h1 hτ, mul_le_mul_of_nonneg_right hπ (abs_nonneg (w * s ω))]

/-- **Regime (c), exact margin.** For `0 ≤ p_a φ < 2τ` and a nonnegative independent signal, the marginal ex
post cost is `τ E|s| - (2τ - p_a φ) E|s| P(u0 < 0)`; it is strictly below the truthful margin
`τ E|s|` whenever `P(u0 < 0) > 0`. Hence `2τ/φ` is the exact ex post threshold. -/
theorem expost_margin {τ pen : ℝ} (hτ : 0 ≤ τ) (hπ0 : 0 ≤ pen) (hπ : pen < 2 * τ)
    (hum : Measurable u0) (hat : μ {ω | u0 ω = 0} = 0) {s : Ω → ℝ} (hsm : Measurable s)
    (hs : Integrable s μ) (hind : IndepFun u0 s μ) (hs0 : ∀ ω, 0 ≤ s ω) :
    HasDerivWithinAt (expostCost μ u0 τ pen s)
      (τ * ∫ ω, |s ω| ∂μ - (2 * τ - pen) * (∫ ω, |s ω| ∂μ) * μ.real {ω | u0 ω < 0}) (Ioi 0) 0 := by
  have hneg : MeasurableSet {ω | u0 ω < 0} := measurableSet_lt hum measurable_const
  -- the limit integrand
  set L : Ω → ℝ := fun ω =>
    τ * |s ω| - (2 * τ - pen) * ((Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (u0 ω) * |s ω|) with hL
  have hindm : Measurable ((Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Iio
  have hprod : Integrable (fun ω => (Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (u0 ω) * |s ω|) μ := by
    refine Integrable.mono' hs.abs ((hindm.comp hum).mul hsm.norm).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    by_cases h : u0 ω < 0 <;> simp [Set.indicator, h]
  have hLint : ∫ ω, L ω ∂μ
      = τ * ∫ ω, |s ω| ∂μ - (2 * τ - pen) * (∫ ω, |s ω| ∂μ) * μ.real {ω | u0 ω < 0} := by
    have hI : IndepFun (fun ω => (Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (u0 ω))
        (fun ω => |s ω|) μ := hind.comp hindm measurable_norm
    have e1 : ∫ ω, (Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (u0 ω) ∂μ = μ.real {ω | u0 ω < 0} := by
      have : (fun ω => (Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ)) (u0 ω))
          = {ω | u0 ω < 0}.indicator (fun _ => (1 : ℝ)) := by funext ω; simp [Set.indicator]
      rw [this, integral_indicator hneg]; simp
    rw [hL, integral_sub (hs.abs.const_mul τ) (hprod.const_mul _), integral_const_mul,
      integral_const_mul, hI.integral_fun_mul_eq_mul_integral (hindm.comp hum).aestronglyMeasurable
        hsm.norm.aestronglyMeasurable, e1]
    ring
  rw [← hLint]
  refine deriv_of_tendsto (by simp [expostCost]) ?_
  have e : (fun w => expostCost μ u0 τ pen s w / w) = fun w => ∫ ω,
      (min (τ * |w * s ω|) (τ * |u0 ω + w * s ω| - τ * |u0 ω| + pen * |w * s ω|)) / w ∂μ := by
    funext w; exact (integral_div w _).symm
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => (τ + pen) * |s ω|) ?_ ?_
    (hs.abs.const_mul _) ?_
  · refine Eventually.of_forall fun w => Measurable.aestronglyMeasurable ?_
    exact ((((hsm.const_mul w).norm.const_mul τ).min
      ((((hum.add (hsm.const_mul w)).norm.const_mul τ).sub (hum.norm.const_mul τ)).add
        ((hsm.const_mul w).norm.const_mul pen))).div_const w)
  · filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    refine Eventually.of_forall fun ω => ?_
    have h1 : |u0 ω| ≤ |u0 ω + w * s ω| + |w * s ω| := by
      have := abs_sub (u0 ω + w * s ω) (w * s ω); simpa using this
    have h2 := mul_le_mul_of_nonneg_left h1 hτ
    have h3 : |w * s ω| = w * |s ω| := by rw [abs_mul, abs_of_pos hw]
    have h4 := abs_nonneg (w * s ω)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hw, div_le_iff₀ hw, abs_le]
    have h5 : (τ + pen) * |s ω| * w = (τ + pen) * |w * s ω| := by rw [h3]; ring
    rw [h5]
    constructor
    · refine le_min ?_ ?_ <;> nlinarith [mul_nonneg hτ h4, mul_nonneg hπ0 h4]
    · refine (min_le_left _ _).trans ?_
      nlinarith [mul_nonneg hπ0 h4]
  · have hne : ∀ᵐ ω ∂μ, u0 ω ≠ 0 := by rw [ae_iff]; simpa using hat
    filter_upwards [hne] with ω hω
    refine tendsto_const_nhds.congr' ?_
    have hsmall : ∀ᶠ w : ℝ in 𝓝[>] 0, w * s ω < |u0 ω| := by
      have : Tendsto (fun w : ℝ => w * s ω) (𝓝[>] 0) (𝓝 0) := by
        have h : Tendsto (fun w : ℝ => w * s ω) (𝓝 0) (𝓝 (0 * s ω)) :=
          (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at h; exact h.mono_left nhdsWithin_le_nhds
      exact this.eventually (gt_mem_nhds (abs_pos.2 hω))
    filter_upwards [hsmall, self_mem_nhdsWithin] with w h1 (hw : 0 < w)
    have hy : 0 ≤ w * s ω := mul_nonneg hw.le (hs0 ω)
    rw [eq_div_iff hw.ne', hL]
    simp only
    rw [abs_of_nonneg hy, abs_of_nonneg (hs0 ω)]
    rcases lt_or_gt_of_ne hω with h | h
    · rw [abs_of_neg h] at h1 ⊢
      rw [abs_of_nonpos (by linarith : u0 ω + w * s ω ≤ 0), min_eq_right (by nlinarith),
        Set.indicator_of_mem (show u0 ω ∈ Iio (0 : ℝ) from h)]
      ring
    · rw [abs_of_pos h, abs_of_nonneg (by linarith : 0 ≤ u0 ω + w * s ω),
        min_eq_left (by nlinarith [mul_nonneg hπ0 hy]),
        Set.indicator_of_notMem (show u0 ω ∉ Iio (0 : ℝ) from not_lt.2 h.le)]
      ring

end audit

end V77BillingUnits
