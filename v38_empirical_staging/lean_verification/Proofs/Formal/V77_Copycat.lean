import Mathlib
import Proofs.Formal.V77_ClassL
import Proofs.Formal.V77_BillingUnits

/-!
# Copycat limit: `cor:h1_trilemma_derived` and the engine behind `thm:natural_uncond_witness` (iii)

`copycat_engine` is the abstract argument (exposure per copycat goes to zero unless the flow
explodes; then the Cauchy–Schwarz floor bites). `gross_marginal` and `netted_marginal` supply its
marginal-cost input from the fee, the latter by dominated convergence.
`sup_N W_x ≥ floor` is stated as: every `M < floor` is exceeded at some `N ≥ 1` (this is the meaning
of the supremum in `[0, ∞]` and also covers an unbounded sequence).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped InnerProductSpace
open V77ClassL

namespace V77Copycat

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Floor from one marginal-profit bound: `⟪s₂, μF - λ m⟫ ≤ μ_B` implies the breach floor. -/
theorem floor_of_g_le {μF m s2 : V} {lam σ2 μB : ℝ} (hl : 0 < lam) (hs2 : s2 ≠ 0)
    (hg : ⟪s2, μF - lam • m⟫_ℝ ≤ μB) :
    lam ^ 2 * σ2 + max (⟪s2, μF⟫_ℝ - μB) 0 ^ 2 / ‖s2‖ ^ 2 ≤ Wx lam σ2 m := by
  have h1 : ⟪s2, μF⟫_ℝ - μB ≤ lam * (‖s2‖ * ‖m‖) := by
    rw [inner_sub_right, real_inner_smul_right] at hg
    have h3 := mul_le_mul_of_nonneg_left (real_inner_le_norm s2 m) hl.le
    linarith
  have h4 : max (⟪s2, μF⟫_ℝ - μB) 0 ≤ lam * (‖s2‖ * ‖m‖) := max_le h1 (by positivity)
  have hn : 0 < ‖s2‖ := norm_pos_iff.2 hs2
  have h5 := pow_le_pow_left₀ (le_max_right _ _) h4 2
  have h6 : max (⟪s2, μF⟫_ℝ - μB) 0 ^ 2 / ‖s2‖ ^ 2 ≤ lam ^ 2 * ‖m‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h5
      _ = _ := by ring
  unfold Wx; linarith

variable {κ : Type*} [Fintype κ]

/-- **Engine.** `E N` has incumbents `κ` and `N` copycats of `s₂`; `w N` is any equilibrium. If total copycat
exposure controls `‖m‖` from below, and the copycats' right marginal cost at exposures `O(1/N)` is
at most `L + ε` for infinitely many `N`, then `sup_N W_x ≥ λ²σ² + (ι₂ - L)₊²/‖s₂‖²`. -/
theorem copycat_engine (E : ∀ N : ℕ, Econ V (κ ⊕ Fin N)) (w : ∀ N : ℕ, κ ⊕ Fin N → ℝ)
    {μF s2 : V} {lam σ2 L : ℝ} (hs2 : s2 ≠ 0)
    (hμ : ∀ N, (E N).μF = μF) (hlam : ∀ N, (E N).lam = lam)
    (hs : ∀ N j, (E N).s (Sum.inr j) = s2)
    (heq : ∀ N, 1 ≤ N → (E N).IsEq (w N))
    (hco : ∃ a > 0, ∃ B, ∀ N, 1 ≤ N → a * ∑ j, w N (Sum.inr j) - B ≤ ‖(E N).m (w N)‖)
    (hmarg : ∀ Wm, 0 ≤ Wm → ∀ ε > 0, ∀ x : ℕ → ℝ, (∀ N, 1 ≤ N → 0 ≤ x N ∧ x N ≤ Wm / N) →
      ∃ᶠ N in atTop, ∀ j, (E N).CR (Sum.inr j) (x N) ≤ L + ε)
    {M : ℝ} (hM : M < lam ^ 2 * σ2 + max (⟪s2, μF⟫_ℝ - L) 0 ^ 2 / ‖s2‖ ^ 2) :
    ∃ N, 1 ≤ N ∧ M < Wx lam σ2 ((E N).m (w N)) := by
  by_contra hcon
  push Not at hcon
  have hl : 0 < lam := by rw [← hlam 0]; exact (E 0).lam_pos
  obtain ⟨a, ha, B, hB⟩ := hco
  -- `‖m‖` is bounded
  set D := |M / lam ^ 2 - σ2| + 1 with hD
  have hm : ∀ N, 1 ≤ N → ‖(E N).m (w N)‖ ≤ D := by
    intro N hN
    have h1 := hcon N hN
    unfold Wx at h1
    have h2 : ‖(E N).m (w N)‖ ^ 2 ≤ M / lam ^ 2 - σ2 := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith
    have h3 := le_abs_self (M / lam ^ 2 - σ2)
    nlinarith [norm_nonneg ((E N).m (w N)), abs_nonneg (M / lam ^ 2 - σ2),
      sq_nonneg (‖(E N).m (w N)‖ - 1)]
  set Wm := max ((D + B) / a) 0 with hWm
  have hW : ∀ N, 1 ≤ N → ∑ j, w N (Sum.inr j) ≤ Wm := by
    intro N hN
    refine le_trans ?_ (le_max_left _ _)
    rw [le_div_iff₀ ha]; linarith [hB N hN, hm N hN]
  -- least exposed copycat
  have hjex : ∀ N, ∃ y : ℝ, 1 ≤ N → ∃ j : Fin N, w N (Sum.inr j) = y ∧ y ≤ Wm / N := by
    intro N
    by_cases hN : 1 ≤ N
    swap
    · exact ⟨0, fun h => absurd h hN⟩
    haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    by_contra hc
    push Not at hc
    have h1 : ∑ _j : Fin N, Wm / N < ∑ j, w N (Sum.inr j) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
        (hc (w N (Sum.inr j))).2 j rfl
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [mul_div_cancel₀ _ hN0.ne'] at h1
    linarith [hW N hN]
  choose x hx using hjex
  have hx' : ∀ N, 1 ≤ N → 0 ≤ x N ∧ x N ≤ Wm / N := fun N hN => by
    obtain ⟨j, hj, hle⟩ := hx N hN
    exact ⟨hj ▸ (heq N hN (Sum.inr j)).1, hle⟩
  -- room for `ε`
  have hcont : Continuous fun ε : ℝ =>
      lam ^ 2 * σ2 + max (⟪s2, μF⟫_ℝ - (L + ε)) 0 ^ 2 / ‖s2‖ ^ 2 := by fun_prop
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      M < lam ^ 2 * σ2 + max (⟪s2, μF⟫_ℝ - (L + ε)) 0 ^ 2 / ‖s2‖ ^ 2 := by
    have h1 := hcont.tendsto 0
    simp only [add_zero] at h1
    exact (h1.eventually (lt_mem_nhds hM)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨N, hN, hN1⟩ := ((hmarg Wm (le_max_right _ _) ε hε0 x hx').and_eventually
    (eventually_ge_atTop 1)).exists
  obtain ⟨j, hj, -⟩ := hx N hN1
  have hg := (heq N hN1 (Sum.inr j)).2.1
  unfold Econ.g Econ.ρ at hg
  rw [hs, hμ, hlam, hj] at hg
  have := floor_of_g_le (σ2 := σ2) hl hs2 (hg.trans (hN j))
  linarith [hcon N hN1]

/-! ## Coercivity from `s₂ ∉ span(s₁)` -/

/-- If `s₂` is outside the span of the incumbents' signals, total copycat exposure controls `‖m‖`. -/
theorem coercive_of_notMem_span (s1 : κ → V) {s2 b : V} (h : s2 ∉ Submodule.span ℝ (range s1)) :
    ∃ a > 0, ∀ (w1 : κ → ℝ) (W : ℝ), 0 ≤ W → a * W - ‖b‖ ≤ ‖b + (∑ k, w1 k • s1 k + W • s2)‖ := by
  set S := Submodule.span ℝ (range s1) with hS
  haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range s1)
  have hcl : IsClosed (S : Set V) := S.closed_of_finiteDimensional
  have hd : 0 < Metric.infDist s2 (S : Set V) :=
    (hcl.notMem_iff_infDist_pos ⟨0, S.zero_mem⟩).1 h
  refine ⟨_, hd, fun w1 W hW => ?_⟩
  set u := ∑ k, w1 k • s1 k with hu
  have huS : u ∈ S := Submodule.sum_mem _ fun k _ =>
    S.smul_mem _ (Submodule.subset_span (mem_range_self k))
  have h1 : Metric.infDist s2 (S : Set V) * W ≤ ‖u + W • s2‖ := by
    rcases hW.eq_or_lt with rfl | hW
    · simp
    · have h2 : Metric.infDist s2 (S : Set V) ≤ dist s2 (-(W⁻¹ • u)) :=
        Metric.infDist_le_dist_of_mem (S.neg_mem (S.smul_mem _ huS))
      have h3 : u + W • s2 = W • (s2 - -(W⁻¹ • u)) := by
        rw [sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hW.ne', one_smul, add_comm]
      rw [h3, norm_smul, Real.norm_eq_abs, abs_of_pos hW, mul_comm, ← dist_eq_norm]
      gcongr
  have h4 := norm_sub_norm_le (u + W • s2) (-b)
  rw [norm_neg, sub_neg_eq_add, add_comm (u + W • s2) b] at h4
  linarith

/-! ## Marginal cost near zero: gross fees -/

/-- For a convex cost, the right marginal cost at small exposures is at most the one at `0`, plus `ε`. -/
theorem gross_marginal {κ' : Type*} [Fintype κ'] (E : Econ V κ') (k : κ') {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, 0 ≤ x → x < δ → E.CR k x ≤ E.CR k 0 + ε := by
  have hd := E.CR_hasDeriv k le_rfl
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hd
  obtain ⟨y, hy, hy0⟩ := ((hsl.eventually (gt_mem_nhds
    (show E.CR k 0 < E.CR k 0 + ε / 2 by linarith))).and self_mem_nhdsWithin).exists
  have hy0' : 0 < y := hy0
  have hcont : ContinuousWithinAt (E.C k) (Ici 0) 0 := by
    have := hd.continuousWithinAt
    exact continuousWithinAt_Ioi_iff_Ici.1 this
  have hsc : Tendsto (fun x => (E.C k y - E.C k x) / (y - x)) (𝓝[≥] 0)
      (𝓝 ((E.C k y - E.C k 0) / (y - 0))) := by
    refine Tendsto.div (tendsto_const_nhds.sub hcont) ?_ (by simpa using hy0'.ne')
    exact (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
  rw [slope_def_field] at hy
  have hev := (hsc.eventually (gt_mem_nhds
    (show (E.C k y - E.C k 0) / (y - 0) < E.CR k 0 + ε by linarith))).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy0'))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, h⟩ := hev
  refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
  obtain ⟨h1, h2⟩ := h (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hx]) hx
  have h2' : x < y := h2
  have h3 := E.CR_le k hx h2'
  rw [← le_div_iff₀ (by linarith)] at h3
  linarith

/-! ## Marginal cost near zero: firm-netted fees -/

section netted
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Local Lipschitz bound of the smooth part from the growth of its derivative. -/
lemma smooth_incr_bound {τs : ℝ → ℝ} (hd : Differentiable ℝ τs) {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hgr : ∀ x, |deriv τs x| ≤ C * (1 + |x| ^ q)) {x y R : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) :
    |τs y - τs x| ≤ C * (1 + R ^ q) * |y - x| := by
  have := (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le (f := τs)
    (fun z _ => hd z) (C := C * (1 + R ^ q)) (fun z hz => ?_) (abs_le.1 hx) (abs_le.1 hy)
  · simpa [Real.norm_eq_abs] using this
  · refine (hgr z).trans ?_
    have : |z| ^ q ≤ R ^ q := Real.rpow_le_rpow (abs_nonneg _) (abs_le.2 hz) hq
    gcongr

/-- The fee class `τ = τ_lin |·| + τ_smooth`. -/
noncomputable def feeOf (τlin : ℝ) (τs : ℝ → ℝ) (x : ℝ) : ℝ := τlin * |x| + τs x

lemma fee_incr_bound {τlin : ℝ} (hτ : 0 ≤ τlin) {τs : ℝ → ℝ} (hd : Differentiable ℝ τs) {C q : ℝ}
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hgr : ∀ x, |deriv τs x| ≤ C * (1 + |x| ^ q)) {H a w r v s : ℝ}
    (hH : 1 ≤ H) (ha0 : 0 ≤ a) (ha : a ≤ H) (hw0 : 0 ≤ w) (hr0 : 0 ≤ r) (hw : w + r ≤ H) :
    |feeOf τlin τs (a * v + (w + r) * s) - feeOf τlin τs (a * v + w * s)|
      ≤ r * ((τlin + C * (1 + H ^ q)) * ((1 + |v| + |s|) ^ q * |s|)) := by
  have hT : 1 ≤ 1 + |v| + |s| := by linarith [abs_nonneg v, abs_nonneg s]
  have hTq : 1 ≤ (1 + |v| + |s|) ^ q := Real.one_le_rpow hT hq
  have hb : ∀ y, 0 ≤ y → y ≤ H → |a * v + y * s| ≤ H * (1 + |v| + |s|) := by
    intro y hy0 hy
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hy0]
    nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg v),
      mul_le_mul_of_nonneg_right hy (abs_nonneg s)]
  have h1 := smooth_incr_bound hd hC hq hgr (hb w hw0 (by linarith)) (hb (w + r) (by linarith) hw)
  have e : a * v + (w + r) * s - (a * v + w * s) = r * s := by ring
  rw [e, abs_mul, abs_of_nonneg hr0, Real.mul_rpow (by linarith) (by linarith)] at h1
  have h2 : |(|a * v + (w + r) * s| - |a * v + w * s|)| ≤ r * |s| := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [e, abs_mul, abs_of_nonneg hr0]
  have h3 : |feeOf τlin τs (a * v + (w + r) * s) - feeOf τlin τs (a * v + w * s)|
      ≤ τlin * (r * |s|) + C * (1 + H ^ q * (1 + |v| + |s|) ^ q) * (r * |s|) := by
    have e2 : feeOf τlin τs (a * v + (w + r) * s) - feeOf τlin τs (a * v + w * s)
        = τlin * (|a * v + (w + r) * s| - |a * v + w * s|)
          + (τs (a * v + (w + r) * s) - τs (a * v + w * s)) := by unfold feeOf; ring
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add ?_ h1)
    rw [abs_mul, abs_of_nonneg hτ]
    gcongr
  refine h3.trans ?_
  have hrs : 0 ≤ r * |s| := by positivity
  have hHq : 0 ≤ H ^ q := by positivity
  have h4 : τlin * (r * |s|) ≤ τlin * (1 + |v| + |s|) ^ q * (r * |s|) := by
    have := mul_le_mul_of_nonneg_left hTq hτ
    rw [mul_one] at this
    gcongr
  have h5 : C * (1 + H ^ q * (1 + |v| + |s|) ^ q) * (r * |s|)
      ≤ C * ((1 + H ^ q) * (1 + |v| + |s|) ^ q) * (r * |s|) := by
    gcongr
    nlinarith
  linarith

/-- **Netted marginal cost at vanishing exposure.** `v` has no atom at `0`, `s` is independent of `v`,
`E[(1+|v|+|s|)^q |s|] < ∞`. Along background scales `a_n → a_∞` and exposures `w_n`, steps `r_n` with
`w_n, r_n, w_n/a_n, r_n/a_n → 0`, the slope of the netted incremental fee over `[w_n, w_n + r_n]`
tends to `(τ_lin E[sgn v] + E[τ_s'(a_∞ v)]) E[s]`. -/
theorem netted_slope_limit [IsProbabilityMeasure P] {v s : Ω → ℝ} (hv : Measurable v)
    (hsm : Measurable s) (hind : IndepFun v s P) (hv0 : P {ω | v ω = 0} = 0)
    {τlin : ℝ} (hτ : 0 ≤ τlin) {τs : ℝ → ℝ} (hd : ContDiff ℝ 1 τs) {C q : ℝ} (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hgr : ∀ x, |deriv τs x| ≤ C * (1 + |x| ^ q))
    (hmom : Integrable (fun ω => (1 + |v ω| + |s ω|) ^ q * |s ω|) P)
    {a w r : ℕ → ℝ} {ainf A : ℝ} (ha0 : ∀ n, 0 < a n) (haA : ∀ n, a n ≤ A)
    (ha : Tendsto a atTop (𝓝 ainf)) (hw0 : ∀ n, 0 ≤ w n) (hr0 : ∀ n, 0 < r n)
    (hw : Tendsto w atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hwa : Tendsto (fun n => w n / a n) atTop (𝓝 0))
    (hra : Tendsto (fun n => r n / a n) atTop (𝓝 0)) :
    Tendsto (fun n => (V77BillingUnits.mergeFee P (fun ω => a n * v ω) (feeOf τlin τs) s (w n + r n)
        - V77BillingUnits.mergeFee P (fun ω => a n * v ω) (feeOf τlin τs) s (w n)) / r n) atTop
      (𝓝 ((τlin * ∫ ω, Real.sign (v ω) ∂P + ∫ ω, deriv τs (ainf * v ω) ∂P) * ∫ ω, s ω ∂P)) := by
  have hdiff : Differentiable ℝ τs := hd.differentiable (by norm_num)
  have hdc : Continuous (deriv τs) := hd.continuous_deriv (by norm_num)
  have hfc : Continuous (feeOf τlin τs) := by
    unfold feeOf; exact (continuous_const.mul continuous_abs).add hdiff.continuous
  set H := max 1 (max A 1) + 1 with hH
  have hH1 : 1 ≤ H := by linarith [le_max_left 1 (max A 1)]
  have haH : ∀ n, a n ≤ H := fun n => by
    linarith [haA n, le_max_left A 1, le_max_right 1 (max A 1)]
  set K := τlin + C * (1 + H ^ q)
  have hsmall : ∀ᶠ n in atTop, w n + r n ≤ H := by
    have h := hw.add hr
    rw [add_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < H by linarith))] with n hn using hn.le
  -- measurability and integrability of increments
  have hmeas : ∀ n y, Measurable fun ω => feeOf τlin τs (a n * v ω + y * s ω) := fun n y =>
    hfc.measurable.comp ((hv.const_mul _).add (hsm.const_mul _))
  have hinc : ∀ n y, 0 ≤ y → y ≤ H →
      Integrable (fun ω => feeOf τlin τs (a n * v ω + y * s ω) - feeOf τlin τs (a n * v ω)) P := by
    intro n y hy0 hy
    refine Integrable.mono' ((hmom.const_mul K).const_mul y) ?_ (Eventually.of_forall fun ω => ?_)
    · have := hmeas n 0
      simp only [zero_mul, add_zero] at this
      exact ((hmeas n y).sub this).aestronglyMeasurable
    · have := fee_incr_bound (v := v ω) (s := s ω) hτ hdiff hC hq hgr hH1 (ha0 n).le (haH n)
        le_rfl hy0 (by linarith : (0 : ℝ) + y ≤ H)
      simpa using this
  have hsplit : ∀ᶠ n in atTop,
      (∫ ω, (feeOf τlin τs (a n * v ω + (w n + r n) * s ω) - feeOf τlin τs (a n * v ω + w n * s ω))
        / r n ∂P)
      = (V77BillingUnits.mergeFee P (fun ω => a n * v ω) (feeOf τlin τs) s (w n + r n)
        - V77BillingUnits.mergeFee P (fun ω => a n * v ω) (feeOf τlin τs) s (w n)) / r n := by
    filter_upwards [hsmall] with n hn
    unfold V77BillingUnits.mergeFee
    rw [← integral_sub (hinc n _ (by linarith [hw0 n, hr0 n]) hn)
      (hinc n _ (hw0 n) (by linarith [hr0 n])), integral_div]
    congr 2; funext ω; ring
  refine Tendsto.congr' hsplit ?_
  have hIs : IndepFun (fun ω => Real.sign (v ω)) s P :=
    hind.comp MFNettingAtom.measurable_real_sign measurable_id
  have hdm : Measurable fun x => deriv τs (ainf * x) := hdc.measurable.comp (measurable_const_mul _)
  have hId : IndepFun (fun ω => deriv τs (ainf * v ω)) s P := hind.comp hdm measurable_id
  have hsint : Integrable s P := by
    refine Integrable.mono' hmom hsm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have : 1 ≤ (1 + |v ω| + |s ω|) ^ q :=
      Real.one_le_rpow (by linarith [abs_nonneg (v ω), abs_nonneg (s ω)]) hq
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (s ω)]
  -- pointwise limit
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n =>
      (feeOf τlin τs (a n * v ω + (w n + r n) * s ω) - feeOf τlin τs (a n * v ω + w n * s ω)) / r n)
      atTop (𝓝 (τlin * (Real.sign (v ω) * s ω) + deriv τs (ainf * v ω) * s ω)) := by
    have hne : ∀ᵐ ω ∂P, v ω ≠ 0 := by rw [ae_iff]; simpa using hv0
    filter_upwards [hne] with ω hω
    -- linear part
    have hx1 : ∀ᶠ n in atTop, |(w n + r n) / a n * s ω| < |v ω| := by
      have h : Tendsto (fun n => |(w n + r n) / a n * s ω|) atTop (𝓝 |(0 + 0) * s ω|) := by
        refine (Tendsto.mul_const _ ?_).abs
        exact (hwa.add hra).congr fun n => (add_div _ _ _).symm
      rw [add_zero, zero_mul, abs_zero] at h
      exact h.eventually (gt_mem_nhds (abs_pos.2 hω))
    have hx2 : ∀ᶠ n in atTop, |w n / a n * s ω| < |v ω| := by
      have h : Tendsto (fun n => |w n / a n * s ω|) atTop (𝓝 |0 * s ω|) := (hwa.mul_const _).abs
      rw [zero_mul, abs_zero] at h
      exact h.eventually (gt_mem_nhds (abs_pos.2 hω))
    have hsign : ∀ n y, |y / a n * s ω| < |v ω| →
        |a n * v ω + y * s ω| = a n * |v ω| + y * (Real.sign (v ω) * s ω) := by
      intro n y hy
      have han := ha0 n
      have e : a n * v ω + y * s ω = a n * (v ω + y / a n * s ω) := by field_simp
      have e2 : y * (Real.sign (v ω) * s ω) = a n * (Real.sign (v ω) * (y / a n * s ω)) := by
        field_simp
      rw [e, abs_mul, abs_of_pos han, e2, ← mul_add]
      congr 1
      obtain ⟨h1, h2⟩ := abs_lt.1 hy
      rcases lt_or_gt_of_ne hω with h | h
      · rw [abs_of_neg h] at h1 h2 ⊢
        rw [Real.sign_of_neg h, abs_of_neg (by linarith)]; ring
      · rw [abs_of_pos h] at h1 h2 ⊢
        rw [Real.sign_of_pos h, abs_of_pos (by linarith)]; ring
    have hlin : Tendsto (fun n => (τlin * |a n * v ω + (w n + r n) * s ω|
        - τlin * |a n * v ω + w n * s ω|) / r n) atTop (𝓝 (τlin * (Real.sign (v ω) * s ω))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hx1, hx2] with n h1 h2
      rw [hsign n _ h1, hsign n _ h2, eq_div_iff (hr0 n).ne']; ring
    -- smooth part
    have hst : HasStrictDerivAt τs (deriv τs (ainf * v ω)) (ainf * v ω) :=
      hd.contDiffAt.hasStrictDerivAt (by norm_num)
    have hxw : Tendsto (fun n => a n * v ω + w n * s ω) atTop (𝓝 (ainf * v ω)) := by
      simpa using (ha.mul_const (v ω)).add (hw.mul_const (s ω))
    have hxr : Tendsto (fun n => a n * v ω + (w n + r n) * s ω) atTop (𝓝 (ainf * v ω)) := by
      simpa using (ha.mul_const (v ω)).add ((hw.add hr).mul_const (s ω))
    have hsmooth : Tendsto (fun n => (τs (a n * v ω + (w n + r n) * s ω)
        - τs (a n * v ω + w n * s ω)) / r n) atTop (𝓝 (deriv τs (ainf * v ω) * s ω)) := by
      have ho := hst.hasStrictFDerivAt.isLittleO.comp_tendsto (hxr.prodMk_nhds hxw)
      have ho2 : (fun n => τs (a n * v ω + (w n + r n) * s ω) - τs (a n * v ω + w n * s ω)
          - deriv τs (ainf * v ω) * (r n * s ω)) =o[atTop] fun n => r n := by
        refine (ho.congr_left fun n => ?_).trans_isBigO ?_
        · simp [Function.comp]; ring
        · refine Asymptotics.IsBigO.of_bound |s ω| (Eventually.of_forall fun n => ?_)
          simp only [Function.comp]
          rw [show a n * v ω + (w n + r n) * s ω - (a n * v ω + w n * s ω) = s ω * r n by ring,
            norm_mul, Real.norm_eq_abs]
      have h3 := ho2.tendsto_div_nhds_zero
      have h4 := h3.add_const (deriv τs (ainf * v ω) * s ω)
      rw [zero_add] at h4
      refine h4.congr fun n => ?_
      have := (hr0 n).ne'
      field_simp; ring
    refine (hlin.add hsmooth).congr fun n => ?_
    unfold feeOf; ring
  have htarget : (τlin * ∫ ω, Real.sign (v ω) ∂P + ∫ ω, deriv τs (ainf * v ω) ∂P) * ∫ ω, s ω ∂P
      = ∫ ω, (τlin * (Real.sign (v ω) * s ω) + deriv τs (ainf * v ω) * s ω) ∂P := by
    have hi1 : Integrable (fun ω => Real.sign (v ω) * s ω) P := by
      refine Integrable.mono' hsint.abs ((MFNettingAtom.measurable_real_sign.comp hv).mul
        hsm).aestronglyMeasurable (Eventually.of_forall fun ω => MFNettingAtom.abs_sign_mul_le _ _)
    have hi2 : Integrable (fun ω => deriv τs (ainf * v ω) * s ω) P := by
      refine Integrable.mono' (hmom.const_mul (C * (1 + (|ainf| + 1) ^ q)))
        ((hdm.comp hv).mul hsm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
      have hT : 1 ≤ 1 + |v ω| + |s ω| := by linarith [abs_nonneg (v ω), abs_nonneg (s ω)]
      have hTq : 1 ≤ (1 + |v ω| + |s ω|) ^ q := Real.one_le_rpow hT hq
      have h1 : |ainf * v ω| ^ q ≤ (|ainf| + 1) ^ q * (1 + |v ω| + |s ω|) ^ q := by
        rw [← Real.mul_rpow (by positivity) (by linarith)]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hq
        rw [abs_mul]
        nlinarith [abs_nonneg ainf, abs_nonneg (v ω), abs_nonneg (s ω),
          mul_nonneg (abs_nonneg ainf) (abs_nonneg (s ω))]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((hgr _).trans ?_) (abs_nonneg _)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hC
      linarith
    rw [integral_add (hi1.const_mul _) hi2, integral_const_mul,
      hIs.integral_fun_mul_eq_mul_integral
        (MFNettingAtom.measurable_real_sign.comp hv).aestronglyMeasurable hsm.aestronglyMeasurable,
      hId.integral_fun_mul_eq_mul_integral (hdm.comp hv).aestronglyMeasurable
        hsm.aestronglyMeasurable]
    ring
  rw [htarget]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ω => K * ((1 + |v ω| + |s ω|) ^ q * |s ω|)) ?_ ?_ (hmom.const_mul K) hlim
  · exact Eventually.of_forall fun n =>
      (((hmeas n _).sub (hmeas n _)).div_const _).aestronglyMeasurable
  · filter_upwards [hsmall] with n hn
    refine Eventually.of_forall fun ω => ?_
    have := fee_incr_bound (v := v ω) (s := s ω) hτ hdiff hC hq hgr hH1 (ha0 n).le (haH n)
      (hw0 n) (hr0 n).le hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hr0 n), div_le_iff₀ (hr0 n)]
    linarith

/-- `C¹` friction with zero slope at zero has arbitrarily small slopes near zero. -/
lemma friction_small {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c) (hc0 : deriv c 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, 0 ≤ x → x ≤ y → y < δ → c y - c x ≤ ε * (y - x) := by
  have hst : HasStrictDerivAt c (deriv c 0) 0 := hc.contDiffAt.hasStrictDerivAt (by norm_num)
  rw [hc0] at hst
  have h := hst.hasStrictFDerivAt.isLittleO.bound hε
  rw [Metric.eventually_nhds_iff] at h
  obtain ⟨δ, hδ, h⟩ := h
  refine ⟨δ, hδ, fun x y hx hxy hy => ?_⟩
  have h1 := h (y := (y, x)) (by
    rw [Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
    exact ⟨hy, by linarith⟩)
  simp only [map_zero, sub_zero, Real.norm_eq_abs, ContinuousLinearMap.toSpanSingleton_apply,
    smul_zero, abs_of_nonneg (sub_nonneg.2 hxy)] at h1
  exact (le_abs_self _).trans h1

/-- Marginal-cost input of the engine for firm-netted fees `τ_lin |·| + τ_s`, along any subsequence on
which the background scale converges. -/
theorem netted_marginal [IsProbabilityMeasure P] {κ : Type*} [Fintype κ]
    (E : ∀ N : ℕ, Econ V (κ ⊕ Fin N)) {v s : Ω → ℝ} (hv : Measurable v)
    (hsm : Measurable s) (hind : IndepFun v s P) (hv0 : P {ω | v ω = 0} = 0)
    {τlin : ℝ} (hτ : 0 ≤ τlin) {τs : ℝ → ℝ} (hd : ContDiff ℝ 1 τs) {C q : ℝ} (hC : 0 ≤ C)
    (hq : 0 ≤ q) (hgr : ∀ x, |deriv τs x| ≤ C * (1 + |x| ^ q))
    (hmom : Integrable (fun ω => (1 + |v ω| + |s ω|) ^ q * |s ω|) P)
    {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c) (hc0 : deriv c 0 = 0)
    {α : ℕ → ℝ} {A αinf : ℝ} (hα0 : ∀ N, 0 < α N) (hαA : ∀ N, α N ≤ A)
    (hNα : Tendsto (fun N : ℕ => (N : ℝ) * α N) atTop atTop)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hα : Tendsto (α ∘ φ) atTop (𝓝 αinf))
    (hcost : ∀ N j x, 0 ≤ x → (E N).C (Sum.inr j) x
      = V77BillingUnits.mergeFee P (fun ω => α N * v ω) (feeOf τlin τs) s x + c x)
    (Wm : ℝ) (hWm : 0 ≤ Wm) (ε : ℝ) (hε : 0 < ε) (x : ℕ → ℝ)
    (hx : ∀ N, 1 ≤ N → 0 ≤ x N ∧ x N ≤ Wm / N) :
    ∃ᶠ N in atTop, ∀ j, (E N).CR (Sum.inr j) (x N) ≤
      (τlin * ∫ ω, Real.sign (v ω) ∂P + ∫ ω, deriv τs (αinf * v ω) ∂P) * ∫ ω, s ω ∂P + ε := by
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hφR : Tendsto (fun n => (φ n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφt
  have hge : ∀ᶠ n in atTop, 1 ≤ φ n := hφt.eventually (eventually_ge_atTop 1)
  set w : ℕ → ℝ := fun n => max (x (φ n)) 0 with hwdef
  set r : ℕ → ℝ := fun n => 1 / ((φ n : ℝ) + 1) with hrdef
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  have hNα' : Tendsto (fun n => (φ n : ℝ) * α (φ n)) atTop atTop := hNα.comp hφt
  have hwle : ∀ᶠ n in atTop, w n ≤ Wm / φ n := by
    filter_upwards [hge] with n hn
    exact max_le (hx _ hn).2 (by positivity)
  have hw : Tendsto w atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hφR.const_div_atTop Wm)
      (Eventually.of_forall fun n => le_max_right _ _) hwle
  have hr : Tendsto r atTop (𝓝 0) := by
    refine Tendsto.const_div_atTop ?_ 1
    exact tendsto_atTop_add_const_right _ _ hφR
  have hwa : Tendsto (fun n => w n / α (φ n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hNα'.const_div_atTop Wm)
      (Eventually.of_forall fun n => div_nonneg (le_max_right _ _) (hα0 _).le) ?_
    filter_upwards [hwle, hge] with n h1 h2
    rw [← div_div]
    exact div_le_div_of_nonneg_right h1 (hα0 _).le
  have hra : Tendsto (fun n => r n / α (φ n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hNα'.const_div_atTop 1)
      (Eventually.of_forall fun n => div_nonneg (hr0 n).le (hα0 _).le) ?_
    filter_upwards [hge] with n h2
    rw [hrdef, div_div]
    have h3 : (0 : ℝ) < φ n := by exact_mod_cast h2
    have h4 := hα0 (φ n)
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hlim := netted_slope_limit hv hsm hind hv0 hτ hd hC hq hgr hmom
    (fun n => hα0 (φ n)) (fun n => hαA (φ n)) hα (fun n => le_max_right (x (φ n)) 0) hr0 hw hr hwa hra
  obtain ⟨δ, hδ, hfr⟩ := friction_small hc hc0 (half_pos hε)
  have hsm' : ∀ᶠ n in atTop, w n + r n < δ := by
    have h := hw.add hr
    rw [add_zero] at h
    exact h.eventually (gt_mem_nhds hδ)
  have hev := hlim.eventually (gt_mem_nhds (lt_add_of_pos_right
    ((τlin * ∫ ω, Real.sign (v ω) ∂P + ∫ ω, deriv τs (αinf * v ω) ∂P) * ∫ ω, s ω ∂P) (half_pos hε)))
  refine hφt.frequently (Eventually.frequently ?_)
  filter_upwards [hge, hsm', hev] with n h1 h2 h3
  intro j
  have hwx : w n = x (φ n) := max_eq_left (hx _ h1).1
  have hw0 : 0 ≤ w n := le_max_right _ _
  have h4 := (E (φ n)).CR_le (Sum.inr j) hw0 (lt_add_of_pos_right (w n) (hr0 n))
  rw [hcost _ _ _ hw0, hcost _ _ _ (by linarith [hr0 n] : 0 ≤ w n + r n), add_sub_cancel_left] at h4
  have h5 := hfr (w n) (w n + r n) hw0 (by linarith [hr0 n]) h2
  rw [add_sub_cancel_left] at h5
  rw [div_lt_iff₀ (hr0 n)] at h3
  rw [← hwx]
  refine le_of_mul_le_mul_right ?_ (hr0 n)
  linarith
end netted

/-! ## `cor:h1_trilemma_derived` in `L²` -/

section cor
variable {Z : Type*} [MeasurableSpace Z] {PZ : Measure Z} [IsProbabilityMeasure PZ]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Copycat closure data in class `𝔏` (mean-zero `L²` functions of the public state): for every `N ≥ 1`
an economy with the same primitives and incumbents plus `N` sleeves trading `s₂`, and an
equilibrium of it (condition (E)). Incumbents' costs are unrestricted. -/
structure Closure (PZ : Measure Z) [IsProbabilityMeasure PZ] (κ : Type*) [Fintype κ]
    (s1 : κ → meanZeroL2 PZ) (s2 μF b : meanZeroL2 PZ) (lam : ℝ) where
  E : ∀ N : ℕ, Econ (meanZeroL2 PZ) (κ ⊕ Fin N)
  w : ∀ N : ℕ, κ ⊕ Fin N → ℝ
  hμ : ∀ N, (E N).μF = μF
  hb : ∀ N, (E N).b = b
  hlam : ∀ N, (E N).lam = lam
  hs1 : ∀ N k, (E N).s (Sum.inl k) = s1 k
  hs2 : ∀ N j, (E N).s (Sum.inr j) = s2
  heq : ∀ N, 1 ≤ N → (E N).IsEq (w N)

variable {s1 : κ → meanZeroL2 PZ} {s2 μF b : meanZeroL2 PZ} {lam : ℝ}

lemma Closure.coercive (T : Closure PZ κ s1 s2 μF b lam)
    (h : s2 ∉ Submodule.span ℝ (range s1)) :
    ∃ a > 0, ∃ B, ∀ N, 1 ≤ N → a * ∑ j, T.w N (Sum.inr j) - B ≤ ‖(T.E N).m (T.w N)‖ := by
  obtain ⟨a, ha, hco⟩ := coercive_of_notMem_span s1 (b := b) h
  refine ⟨a, ha, ‖b‖, fun N hN => ?_⟩
  have e : (T.E N).m (T.w N)
      = b + (∑ k, T.w N (Sum.inl k) • s1 k + (∑ j, T.w N (Sum.inr j)) • s2) := by
    unfold Econ.m Econ.v
    rw [Fintype.sum_sum_type, T.hb, Finset.sum_smul]
    simp_rw [T.hs1, T.hs2]
  rw [e]
  exact hco _ _ (Finset.sum_nonneg fun j _ => (T.heq N hN (Sum.inr j)).1)

/-- The rule borne by the copycats, evaluated on the signal function `s₂(z)`.
* `gross`: convex fee `τ`, `τ 0 = 0`, billed on `w s₂(z)`; property (A) is `τ'(0) = 0`.
* `netted`: fee `τ_lin |·| + τ_s` billed on `α_N v + w s₂(z)` minus the bill on `α_N v`, where `v` is the common
  law of the i.i.d. `v_j` of condition (S) (all copycats then have the same expected cost), with
  `τ_lin ≥ 0` arbitrary: property (B), or (A) as well when `τ_lin = 0`.
Both include a `C¹` intrinsic friction `c` with `c(0) = 0`, `c'(0) = 0`. -/
inductive CopyRule (T : Closure PZ κ s1 s2 μF b lam) (P : Measure Ω) (z : Ω → Z) : Prop
  | gross (τ c : ℝ → ℝ) (hτ : ConvexOn ℝ univ τ) (h0 : τ 0 = 0) (hA : HasDerivAt τ 0 0)
      (hc : ContDiff ℝ 1 c) (hc00 : c 0 = 0) (hc0 : deriv c 0 = 0) (δ0 : ℝ) (hδ : 0 < δ0)
      (hint : Integrable (fun ω => τ (δ0 * (s2 : Lp ℝ 2 PZ) (z ω))) P)
      (hcost : ∀ N j x, 0 ≤ x → (T.E N).C (Sum.inr j) x
        = ∫ ω, τ (x * (s2 : Lp ℝ 2 PZ) (z ω)) ∂P + c x)
  | netted (v : Ω → ℝ) (hv : Measurable v) (hind : IndepFun v z P) (hv0 : P {ω | v ω = 0} = 0)
      (τlin : ℝ) (hτ : 0 ≤ τlin) (τs c : ℝ → ℝ) (hd : ContDiff ℝ 1 τs) (C q : ℝ) (hC : 0 ≤ C)
      (hq : 0 ≤ q) (hgr : ∀ x, |deriv τs x| ≤ C * (1 + |x| ^ q))
      (hmom : Integrable (fun ω => (1 + |v ω| + |(s2 : Lp ℝ 2 PZ) (z ω)|) ^ q
        * |(s2 : Lp ℝ 2 PZ) (z ω)|) P)
      (hc : ContDiff ℝ 1 c) (hc0 : deriv c 0 = 0) (α : ℕ → ℝ) (A : ℝ) (hα0 : ∀ N, 0 < α N)
      (hαA : ∀ N, α N ≤ A) (hNα : Tendsto (fun N : ℕ => (N : ℝ) * α N) atTop atTop)
      (hcost : ∀ N j x, 0 ≤ x → (T.E N).C (Sum.inr j) x
        = V77BillingUnits.mergeFee P (fun ω => α N * v ω) (feeOf τlin τs)
            (fun ω => (s2 : Lp ℝ 2 PZ) (z ω)) x + c x)

/-- **`cor:h1_trilemma_derived`, main bound.** Under (S), (E) and `s₂ ∉ span(s₁)`, for every rule with (A)
or (B), `sup_N W_x(𝒫_B^N) ≥ λ²σ_η² + (ι₂)₊²/‖s₂‖²`. No use of (H1) or (H2). -/
theorem cor_derived_sup (T : Closure PZ κ s1 s2 μF b lam) {z : Ω → Z} (hz : Measurable z)
    (hlaw : P.map z = PZ) (hspan : s2 ∉ Submodule.span ℝ (range s1)) (hR : CopyRule T P z)
    {σ2 M : ℝ} (hM : M < lam ^ 2 * σ2 + max ⟪s2, μF⟫_ℝ 0 ^ 2 / ‖s2‖ ^ 2) :
    ∃ N, 1 ≤ N ∧ M < Wx lam σ2 ((T.E N).m (T.w N)) := by
  have hs2 : s2 ≠ 0 := fun h => hspan (h ▸ Submodule.zero_mem _)
  have hM' : M < lam ^ 2 * σ2 + max (⟪s2, μF⟫_ℝ - 0) 0 ^ 2 / ‖s2‖ ^ 2 := by rwa [sub_zero]
  have hsm : Measurable fun ω => (s2 : Lp ℝ 2 PZ) (z ω) :=
    (Lp.stronglyMeasurable (s2 : Lp ℝ 2 PZ)).measurable.comp hz
  have hmem : MemLp (fun ω => (s2 : Lp ℝ 2 PZ) (z ω)) 2 P :=
    (Lp.memLp (s2 : Lp ℝ 2 PZ)).comp_measurePreserving ⟨hz, hlaw⟩
  have hsi : Integrable (fun ω => (s2 : Lp ℝ 2 PZ) (z ω)) P := hmem.integrable (by norm_num)
  have hmean : ∫ ω, (s2 : Lp ℝ 2 PZ) (z ω) ∂P = 0 := by
    have : ∀ f : Z → ℝ, Measurable f → ∫ ω, f (z ω) ∂P = ∫ x, f x ∂PZ := by
      intro f hf
      rw [← hlaw, integral_map hz.aemeasurable hf.aestronglyMeasurable]
    rw [this _ (Lp.stronglyMeasurable (s2 : Lp ℝ 2 PZ)).measurable]; exact s2.2
  refine copycat_engine T.E T.w hs2 T.hμ T.hlam T.hs2 T.heq (T.coercive hspan) ?_ hM'
  cases hR with
  | gross τ c hτ h0 hA hc hc00 hc0 δ0 hδ hint hcost =>
    intro Wm hWm ε hε x hx
    -- marginal cost at zero vanishes
    have hCR : ∀ N j, (T.E N).CR (Sum.inr j) 0 = 0 := by
      intro N j
      have h1 := V77BillingUnits.deriv_of_tendsto (F := fun w => ∫ ω, τ (w * (s2 : Lp ℝ 2 PZ) (z ω)) ∂P)
        (by simp [h0]) (MFSmoothClarke.tendsto_convex_fee_quotient hτ h0 hsi hδ hint)
      have e1 : MFSmoothClarke.marginalFee P τ (fun ω => (s2 : Lp ℝ 2 PZ) (z ω)) = 0 := by
        unfold MFSmoothClarke.marginalFee
        rw [hA.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0),
          hA.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0)]; ring
      have h2 : HasDerivAt c 0 0 := by
        have := (hc.differentiable (by norm_num) 0).hasDerivAt; rwa [hc0] at this
      have h3 := h1.add h2.hasDerivWithinAt
      rw [e1, add_zero] at h3
      have h4 : HasDerivWithinAt ((T.E N).C (Sum.inr j)) 0 (Ioi 0) 0 :=
        h3.congr (fun y hy => hcost N j y (le_of_lt hy)) (hcost N j 0 le_rfl)
      exact h4.derivWithin (uniqueDiffWithinAt_Ioi 0)
    -- all copycat costs agree on `[0,∞)` with those of the first economy
    obtain ⟨δ, hδ0, h⟩ := gross_marginal (T.E 1) (Sum.inr 0) hε
    refine Eventually.frequently ?_
    have hxt : ∀ᶠ N : ℕ in atTop, Wm / N < δ :=
      (tendsto_natCast_atTop_atTop.const_div_atTop Wm).eventually (gt_mem_nhds hδ0)
    filter_upwards [hxt, eventually_ge_atTop 1] with N h1 h2
    intro j
    obtain ⟨hx0, hxle⟩ := hx N h2
    have h3 := h (x N) hx0 (hxle.trans_lt h1)
    rw [hCR] at h3
    have h4 : (T.E N).CR (Sum.inr j) (x N) = (T.E 1).CR (Sum.inr 0) (x N) := by
      unfold Econ.CR
      refine derivWithin_congr (fun y hy => ?_) ?_
      · rw [hcost N j y (hx0.trans (le_of_lt hy)), hcost 1 0 y (hx0.trans (le_of_lt hy))]
      · rw [hcost N j _ hx0, hcost 1 0 _ hx0]
    rw [h4]; exact h3
  | netted v hv hind hv0 τlin hτ τs c hd C q hC hq hgr hmom hc hc0 α A hα0 hαA hNα hcost =>
    obtain ⟨αinf, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
      (fun N => (⟨(hα0 N).le, hαA N⟩ : α N ∈ Icc 0 A))
    have hindS : IndepFun v (fun ω => (s2 : Lp ℝ 2 PZ) (z ω)) P :=
      hind.comp measurable_id (Lp.stronglyMeasurable (s2 : Lp ℝ 2 PZ)).measurable
    intro Wm hWm ε hε x hx
    have h := netted_marginal T.E hv hsm hindS hv0 hτ hd hC hq hgr hmom hc hc0 hα0 hαA hNα hφ hlim
      hcost Wm hWm ε hε x hx
    rwa [hmean, mul_zero] at h

/-- **`cor:h1_trilemma_derived`.** Add condition (F), `W̄ < λ²σ_η² + (ι₂)₊²/‖s₂‖²`. Then
(1) some copycat population in the class breaches `W̄`, i.e. property (C) fails for every rule with (A) or (B);
(2) the premise `W_x(𝒫_A; 0) > W̄` holds at any no-fee equilibrium predictable flow `m_A` at which the twin on `s₂` is
dormant (`⟪s₂, ρ_A⟫ ≤ 0`), which is what membership in the dormant class means. -/
theorem cor_h1_trilemma_derived (T : Closure PZ κ s1 s2 μF b lam) {z : Ω → Z} (hz : Measurable z)
    (hlaw : P.map z = PZ) (hspan : s2 ∉ Submodule.span ℝ (range s1)) (hR : CopyRule T P z)
    {σ2 Wbar : ℝ} (hF : Wbar < lam ^ 2 * σ2 + max ⟪s2, μF⟫_ℝ 0 ^ 2 / ‖s2‖ ^ 2) :
    (∃ N, 1 ≤ N ∧ Wbar < Wx lam σ2 ((T.E N).m (T.w N))) ∧
    (¬ ∀ N, 1 ≤ N → Wx lam σ2 ((T.E N).m (T.w N)) ≤ Wbar) ∧
    (∀ mA : meanZeroL2 PZ, ⟪s2, μF - lam • mA⟫_ℝ ≤ 0 → Wbar < Wx lam σ2 mA) := by
  have h := cor_derived_sup T hz hlaw hspan hR hF
  refine ⟨h, fun hall => ?_, fun mA hA => ?_⟩
  · obtain ⟨N, hN, h1⟩ := h
    exact absurd (hall N hN) (not_le.2 h1)
  · have hl : 0 < lam := by rw [← T.hlam 0]; exact (T.E 0).lam_pos
    have hs2 : s2 ≠ 0 := fun h => hspan (h ▸ Submodule.zero_mem _)
    have := floor_of_g_le (σ2 := σ2) hl hs2 hA
    rw [sub_zero] at this
    linarith
end cor

end V77Copycat
