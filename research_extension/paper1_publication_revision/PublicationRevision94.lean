import PublicationRevision93b

/-!
# Paper 1, Revision 94: Main Theorem 7.4(i) and (iii) for a general population

Populations are finite positive Borel measures `M` on `[0, b]`, `b < 1` (Revision 92). The estimators are those of
Revisions 34 and 83; they and all constants are chosen before the population.

* `price_rate_gaussian_measure`, `price_rate_on_equilibrium_measure`: part (i) under the law of the returns and on the
  return record of any stationary equilibrium process of `M`.
* `error_record_two_stage_measure`, `price_record_two_stage_measure`: part (iii) on the two records, with the
  two-stage estimator of the paper.
* `priceRecord`, `priceIncrements`: the observed prices `p_0, …, p_T` and their changes.
* `main_7_4_i_measure`, `main_7_4_iii_measure_errors`, `main_7_4_iii_measure_prices`: the printed parts in the printed
  primitives.
* `theorem_7_4_witness`: a population without atoms for which all hypotheses hold together.

Part (ii), the lower bound, has a finitely supported base population as printed and is not extended here.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision94

universe v

open Paper1Revision27 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34 Paper1Revision82
  Paper1Revision83 Paper1Revision84 Paper1Revision92 Paper1Revision93
open Paper1Revision38 (causalInverse causalInverse_zero)
open Paper1Revision46 (slitHarmonicMeasure)

/-! ## Part (i) -/

/-- Part (i) under the law of the returns, for a general population; `ξ` is the variance of the flow shocks. -/
theorem price_rate_gaussian_measure (a t c θ b μ f δ₁ ν Wlo Whi m ξ σF β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (hν : 0 < ν)
    (hW : 0 < Wlo) (hWW : Wlo ≤ Whi) (hm : 0 < m) (hξ : 0 < ξ) (hσF : 0 < σF) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ ρ ∈ Ioo b 1, ∃ J > 0, ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder b n,
      ∀ (M : Measure ℝ) (D R : ℝ), MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (observedReturnCovariance
        (innovationCovariance (causalInverse (measureTap M D a (dealerImpact a t c D)))
          ((dealerImpact a t c D/D)^2*ξ)) σF))).real
        {z | ¬ ∃ est, priceCutFromReturns n (inversionDepth b ρ n) (fitOrder b n) hl z a θ f (dealerImpact a t c) =
            some est ∧
          |est-measureCutBudget a M R| ≤
            J*(Real.log n)^4*(n:ℝ)^(-(Real.log (f/b)/Real.log (1/b))/2)} ≤ β := by
  have hb1 : b < 1 := by linarith
  have hWhi : 0 ≤ Whi := hW.le.trans hWW
  have hσ {M : Measure ℝ} {D R : ℝ} (hcl : MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R) :
      0 < (dealerImpact a t c D/D)^2*ξ := by
    have hD0 : 0 < D := by linarith [hcl.root_mem.1]
    have := (dealerImpact_bounds ha ht hc hf hcl.root_mem).1
    positivity
  rcases hθ.eq_or_lt with rfl | hθ'
  · refine ⟨(b+1)/2, ⟨by linarith, by linarith⟩, 1, one_pos, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with n hn
    refine ⟨(fit_order_bounds b n hb hb1 hn).1, fun M D R hcl => ?_⟩
    refine cutClass_return_transfer ha ht hc le_rfl hb.le hb1 hμ hf hfμ hν hWhi hm hcl (hσ hcl) hσF n _ β
      fun ι s w r hfin hbud => ?_
    have ht0 := (full_cut_target s w r a t c b μ Wlo R (by linarith) hμ hW hfin.mass_low hfin.weight hfin.memory
      hfin.cut).2
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    convert hβ.le using 1
    rw [show {z : EuclideanSpace ℝ (Fin n) | _} = ∅ from ?_, measureReal_empty]
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    refine hy ⟨a, full_cut_budget _ _ _ _ _ _ _ _, ?_⟩
    rw [← hbud]
    unfold cutBudget
    rw [ht0, sub_self, abs_zero]; positivity
  · obtain ⟨ρ, hρ, J, hJ, hev⟩ := Paper1Revision79.price_rate_equilibrium_variance.{0} a t c θ b μ f δ₁ (ν/2) Wlo Whi m
      ξ σF β ha ht hc hθ' hb hf1 hf hfμ hμ hδ₁ (half_pos hν) hW hWW hm hξ hσF hβ hβ1
    refine ⟨ρ, hρ, J, hJ, hev.mono fun n hn => ?_⟩
    obtain ⟨hl, hn⟩ := hn
    refine ⟨hl, fun M D R hcl => ?_⟩
    refine cutClass_return_transfer ha ht hc hθ hb.le hb1 hμ hf hfμ hν hWhi hm hcl (hσ hcl) hσF n _ β
      fun ι s w r hfin hbud => ?_
    rw [← hbud]
    exact hn s w r D R _ hfin.root_mem hfin.cut_mem hfin.left hfin.mass_low hfin.mass_high hfin.weight
      hfin.memory hfin.root hfin.cut hfin.slope (causalInverse_zero _) (causalInverse_step _) hfin.budget

/-- **Main Theorem 7.4(i) on the return record of the equilibrium process, for a general population and `θ ≥ 0`.** -/
theorem price_rate_on_equilibrium_measure (a t c θ b μ f δ₁ ν Wlo Whi m β : ℝ) (q qF : ℝ≥0)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (hν : 0 < ν)
    (hW : 0 < Wlo) (hWW : Wlo ≤ Whi) (hm : 0 < m) (hq : 0 < q) (hqF : 0 < qF) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ ρ ∈ Ioo b 1, ∃ J > 0, ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder b n,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (M : Measure ℝ) (D R : ℝ)
        (ξ news H x : ℤ → Ω → ℝ) (u : ℝ → ℤ → Lp ℝ 2 P) (offset : ℤ),
      MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R →
      MeasureStationaryPath P M a (dealerImpact a t c D) D ξ H x u → GaussianShocks P ξ q →
      GaussianShocks P news qF → IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P →
      P.real {ω | ¬ ∃ est, priceCutFromReturns n (inversionDepth b ρ n) (fitOrder b n) hl
          (returnRecord x news n offset ω) a θ f (dealerImpact a t c) = some est ∧
        |est-measureCutBudget a M R| ≤ J*(Real.log n)^4*(n:ℝ)^(-(Real.log (f/b)/Real.log (1/b))/2)} ≤ β := by
  have hb1 : b < 1 := by linarith
  obtain ⟨ρ, hρ, J, hJ, hev⟩ := price_rate_gaussian_measure a t c θ b μ f δ₁ ν Wlo Whi m q qF β ha ht hc hθ hb hf1 hf
    hfμ hμ hδ₁ hν hW hWW hm hq hqF hβ hβ1
  refine ⟨ρ, hρ, J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hl, hn⟩ := hn
  refine ⟨hl, ?_⟩
  intro Ω _ P _ M D R ξ news H x u offset hcl hpath hξ hnews hcross
  have hlaw := (errorRecord_law_measure ha ht hc hb.le hb1 hμ hf hfμ hm hcl hpath hq hξ n offset).2 news qF hqF hnews
    hcross
  exact record_bound (returnRecord_aemeasurable_of_memLp hpath.memx hnews n offset) hlaw _ β (hn M D R hcl)

/-! ## Part (iii) -/

/-- **Main Theorem 7.4(iii) on the pricing-error record of the equilibrium process, for a general population and
`θ ≥ 0`, with the two-stage estimator.** -/
theorem error_record_two_stage_measure (a t c θ b μ f δ₁ ν Wlo Whi m β : ℝ) (q : ℝ≥0)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (hν : 0 < ν)
    (hW : 0 < Wlo) (hWW : Wlo ≤ Whi) (hm : 0 < m) (hq : 0 < q) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ Cτ > 0, ∃ J > 0,
      ∀ᶠ n : ℕ in atTop, 2*windowHalf Cτ b f n/n ≤ 1/n ∧ ∃ hl : 0 < fitOrder b n,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (M : Measure ℝ) (D R : ℝ)
        (ξ H x : ℤ → Ω → ℝ) (u : ℝ → ℤ → Lp ℝ 2 P) (offset : ℤ),
      MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R →
      MeasureStationaryPath P M a (dealerImpact a t c D) D ξ H x u → GaussianShocks P ξ q →
      P.real {ω | ¬ ∃ est, twoStageCutFromErrors (coef n) n (fitOrder b n) hl (errorRecord x n offset ω) a t c θ f
          (windowCeiling a t c θ Wlo) (windowHalf Cτ b f n) n = some est ∧
        |est-measureCutBudget a M R| ≤
          J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} ≤ β := by
  have hb1 : b < 1 := by linarith
  have hWhi : 0 ≤ Whi := hW.le.trans hWW
  have hqr : (0:ℝ) < q := hq
  obtain ⟨coef, Cτ, hCτ, J, hJ, hev⟩ := error_record_two_stage_rate.{0} a t c θ b μ f δ₁ (ν/2) Wlo Whi m β
    ha ht hc hθ hb hf1 hf hfμ hμ hδ₁ (half_pos hν) hW hWW hm hβ hβ1
  refine ⟨coef, Cτ, hCτ, J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hmesh, hl, hn⟩ := hn
  refine ⟨hmesh, hl, ?_⟩
  intro Ω _ P _ M D R ξ H x u offset hcl hpath hξ
  have hlaw := (errorRecord_law_measure ha ht hc hb.le hb1 hμ hf hfμ hm hcl hpath hq hξ n offset).1
  have hD0 : 0 < D := by linarith [hcl.root_mem.1]
  have hk := (dealerImpact_bounds ha ht hc hf hcl.root_mem).1
  refine record_bound (errorRecord_aemeasurable_of_memLp hpath.memx n offset) hlaw
    {z | ¬ ∃ est, twoStageCutFromErrors (coef n) n (fitOrder b n) hl z a t c θ f
        (windowCeiling a t c θ Wlo) (windowHalf Cτ b f n) n = some est ∧
      |est-measureCutBudget a M R| ≤ J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} β ?_
  refine cutClass_error_transfer ha ht hc hθ hb.le hb1 hμ hf hfμ hν hWhi hm hcl (by positivity) n _ β
    fun ι s w r hfin hbud => ?_
  rw [← hbud]
  exact hn s w r D R _ _ (by positivity) hfin.root_mem hfin.cut_mem hfin.left hfin.mass_low hfin.mass_high hfin.weight
    hfin.memory hfin.root hfin.cut hfin.slope (causalInverse_zero _) (causalInverse_step _) hfin.budget

/-- **Main Theorem 7.4(iii) on the return record of the equilibrium process, for a general population and `θ ≥ 0`, with
the two-stage estimator.** -/
theorem price_record_two_stage_measure (a t c θ b μ f δ₁ ν Wlo Whi m β : ℝ) (q qF : ℝ≥0)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (hν : 0 < ν)
    (hW : 0 < Wlo) (hWW : Wlo ≤ Whi) (hm : 0 < m) (hq : 0 < q) (hqF : 0 < qF) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ ρ ∈ Ioo b 1, ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ Cτ > 0, ∃ J > 0,
      ∀ᶠ n : ℕ in atTop, 2*windowHalf Cτ b f n/n ≤ 1/n ∧ ∃ hl : 0 < fitOrder b n,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (M : Measure ℝ) (D R : ℝ)
        (ξ news H x : ℤ → Ω → ℝ) (u : ℝ → ℤ → Lp ℝ 2 P) (offset : ℤ),
      MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R →
      MeasureStationaryPath P M a (dealerImpact a t c D) D ξ H x u → GaussianShocks P ξ q →
      GaussianShocks P news qF → IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P →
      P.real {ω | ¬ ∃ est, twoStageCutFromReturns (coef n) n (inversionDepth b ρ n) (fitOrder b n) hl
          (returnRecord x news n offset ω) a t c θ f (windowCeiling a t c θ Wlo) (windowHalf Cτ b f n) n = some est ∧
        |est-measureCutBudget a M R| ≤
          J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} ≤ β := by
  have hb1 : b < 1 := by linarith
  have hWhi : 0 ≤ Whi := hW.le.trans hWW
  have hqr : (0:ℝ) < q := hq
  have hqFr : (0:ℝ) < qF := hqF
  obtain ⟨ρ, hρ, coef, Cτ, hCτ, J, hJ, hev⟩ := price_record_two_stage_rate.{0} a t c θ b μ f δ₁ (ν/2) Wlo Whi m q qF β
    ha ht hc hθ hb hf1 hf hfμ hμ hδ₁ (half_pos hν) hW hWW hm hqr hqFr hβ hβ1
  refine ⟨ρ, hρ, coef, Cτ, hCτ, J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hmesh, hl, hn⟩ := hn
  refine ⟨hmesh, hl, ?_⟩
  intro Ω _ P _ M D R ξ news H x u offset hcl hpath hξ hnews hcross
  have hlaw := (errorRecord_law_measure ha ht hc hb.le hb1 hμ hf hfμ hm hcl hpath hq hξ n offset).2 news qF hqF hnews
    hcross
  have hD0 : 0 < D := by linarith [hcl.root_mem.1]
  have hk := (dealerImpact_bounds ha ht hc hf hcl.root_mem).1
  refine record_bound (returnRecord_aemeasurable_of_memLp hpath.memx hnews n offset) hlaw
    {z | ¬ ∃ est, twoStageCutFromReturns (coef n) n (inversionDepth b ρ n) (fitOrder b n) hl z a t c θ f
        (windowCeiling a t c θ Wlo) (windowHalf Cτ b f n) n = some est ∧
      |est-measureCutBudget a M R| ≤ J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} β ?_
  refine cutClass_return_transfer ha ht hc hθ hb.le hb1 hμ hf hfμ hν hWhi hm hcl (by positivity) hqFr n _ β
    fun ι s w r hfin hbud => ?_
  rw [← hbud]
  exact hn s w r D R _ hfin.root_mem hfin.cut_mem hfin.left hfin.mass_low hfin.mass_high hfin.weight
    hfin.memory hfin.root hfin.cut hfin.slope (causalInverse_zero _) (causalInverse_step _) hfin.budget

/-! ## The printed statements -/

/-- The price record `p_0, …, p_T`, `p_t = F_t + x_t`. -/
def priceRecord {Ω : Type*} (F x : ℤ → Ω → ℝ) (T : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin (T+1)) :=
  WithLp.toLp 2 (fun i : Fin (T+1) => F i.val ω+x i.val ω)

/-- The `T` price changes of a record of `T + 1` prices. -/
def priceIncrements {T : ℕ} (p : EuclideanSpace ℝ (Fin (T+1))) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 (fun i : Fin T => p i.succ-p i.castSucc)

/-- The price changes are the returns of the earlier revisions, with the changes of the fundamental as news. -/
theorem priceIncrements_eq {Ω : Type*} (F x : ℤ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    priceIncrements (priceRecord F x T ω) = returnRecord x (fun t ω => F t ω-F (t-1) ω) T 1 ω := by
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  simp only [priceRecord, observedReturn, Pi.add_apply, Pi.sub_apply, Fin.val_succ, Fin.val_castSucc]
  rw [show ((i.val+1 : ℕ) : ℤ) = 1+(i.val:ℤ) by push_cast; ring, show (1:ℤ)+(i.val:ℤ)-1 = (i.val:ℤ) by ring]
  ring

/-- At the full cut the budget of Theorem 7.3(i) is the carry share. -/
theorem full_cut_budget_measure {a t c b f δ₁ ν Wlo Whi m D R : ℝ} {M : Measure ℝ} (hb1 : b < 1) (hW : 0 < Wlo)
    (hcl : MeasureCutClass a t c 0 b f δ₁ ν Wlo Whi m M D R) : measureCutBudget a M R = a := by
  have hR : R = 1 := by linarith [hcl.cut]
  subst hR
  have hS : 0 < stieltjes M 1 := hW.trans_le (hcl.mass_low.trans
    (stieltjes_mass_bounds hcl.population (μ := 1-b) (by linarith) (by linarith) le_rfl).1)
  unfold measureCutBudget priceCutBudget
  rw [div_self hS.ne']; ring

/-- For `θ > 0` the post-cut root of a population of the class lies in `(b, 1)`. -/
theorem post_cut_root_mem {a t c θ b μ f δ₁ ν Wlo Whi m D R : ℝ} {M : Measure ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c)
    (hθ : 0 < θ) (hμ : 0 < μ) (hf : a+t < f) (hfμ : b+μ ≤ f) (hW : 0 < Wlo)
    (hcl : MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R) : R ∈ Ioo b 1 := by
  refine ⟨by linarith [hcl.cut_mem.1], lt_of_le_of_ne hcl.cut_mem.2 ?_⟩
  intro h
  have h1 := hcl.cut
  have h2 := (dealerImpact_bounds ha ht hc hf hcl.cut_mem).1
  have h3 : 0 < stieltjes M R := hW.trans_le (hcl.mass_low.trans
    (stieltjes_mass_bounds hcl.population hμ (hfμ.trans hcl.cut_mem.1) hcl.cut_mem.2).1)
  have h4 : 0 < θ*dealerImpact a t c R*stieltjes M R := by positivity
  rw [h] at h1 h4
  linarith

/-- A rate in `T + 1` observations is the same rate in `T`, with `32 J` for `J`. -/
theorem rate_shift (J h : ℝ) (T : ℕ) (hJ : 0 ≤ J) (hh : 0 ≤ h) (hT : 2 ≤ T) :
    J*(Real.log ((T+1 : ℕ):ℝ)^(5:ℝ)*((T+1 : ℕ):ℝ)^(-h/2)) ≤ 32*J*(Real.log T)^5*(T:ℝ)^(-h/2) := by
  have hT2 : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hlog : 0 ≤ Real.log T := Real.log_natCast_nonneg T
  have h1 : Real.log ((T+1 : ℕ):ℝ) ≤ 2*Real.log T := by
    have : 2*Real.log T = Real.log ((T:ℝ)^2) := by rw [Real.log_pow]; norm_num
    rw [this]
    apply Real.log_le_log (by positivity)
    push_cast; nlinarith
  have h2 : Real.log ((T+1 : ℕ):ℝ)^(5:ℝ) ≤ 32*(Real.log T)^5 := by
    rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    calc _ ≤ (2*Real.log T)^5 := pow_le_pow_left₀ (Real.log_natCast_nonneg _) h1 5
      _ = _ := by ring
  have h3 : ((T+1 : ℕ):ℝ)^(-h/2) ≤ (T:ℝ)^(-h/2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  calc _ ≤ J*((32*(Real.log T)^5)*(T:ℝ)^(-h/2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (by positivity) (by positivity)) hJ
    _ = _ := by ring

/-- **Main Theorem 7.4(i) for a general population.** Fix the dealer primitives `a ≥ 0`, `A, σ_F, σ_ξ > 0`, the cap
`r̄ ∈ (0, 1)`, the cut `θ ≥ 0`, the margins and the level `β ∈ (0, 1)`. There are a number `ρ` (it sets the lag depth
`L'`), a constant `C` and a `T₀` such that for every `T ≥ T₀` and every finite positive Borel measure `M` on `[0, r̄]`
in the class: from the prices `p_0, …, p_T`, `p_t = F_t + x_t`, of any stationary equilibrium process of `M`, with
independent `N(0, σ_F²)` changes of the fundamental and `N(0, σ_ξ²)` flow shocks, the truncation estimator is within
`C (log T)⁴ T^(-γ/2)` of `S*_θ`, `γ = log((r̄ + μ)/r̄)/log(1/r̄)`, outside an event of probability at most `β`. -/
theorem main_7_4_i_measure (a A θ b μ δ₁ ν Wlo Whi m β : ℝ) (sF sX : ℝ≥0)
    (ha : 0 ≤ a) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX) (hθ : 0 ≤ θ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hW : 0 < Wlo) (hm : 0 < m) (hβ : β ∈ Ioo (0:ℝ) 1) :
    ∃ ρ ∈ Ioo b 1, ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ hl : 0 < fitOrder b T,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (M : Measure ℝ) (D Dθ : ℝ)
        (ξ F H x : ℤ → Ω → ℝ) (u : ℝ → ℤ → Lp ℝ 2 P),
      PrintedClass a A sF sX θ b μ δ₁ ν Wlo Whi m M D Dθ →
      MeasureStationaryPath P M a (lowImpact a A sF sX D) D ξ H x u → GaussianShocks P ξ (sX^2) →
      GaussianShocks P (fun t ω => F t ω-F (t-1) ω) (sF^2) →
      IndepFun (fun ω t => ξ t ω) (fun ω t => F t ω-F (t-1) ω) P →
      P.real {ω | ¬ ∃ est, priceCutFromReturns T (inversionDepth b ρ T) (fitOrder b T) hl
          (priceIncrements (priceRecord F x T ω)) a θ (max (a+2*A*sF*sX) b+μ)
          (dealerImpact a (2*A*sF*sX) (2*A*sF^2)) = some est ∧
        |est-measureCutBudget a M Dθ| ≤
          C*(Real.log T)^4*(T:ℝ)^(-(Real.log ((b+μ)/b)/Real.log (1/b))/2)} ≤ β := by
  have hsFr : (0:ℝ) < sF := hsF
  have hsXr : (0:ℝ) < sX := hsX
  have hf : a+2*A*sF*sX < max (a+2*A*sF*sX) b+μ := by have := le_max_left (a+2*A*sF*sX) b; linarith
  have hfμ : b+μ ≤ max (a+2*A*sF*sX) b+μ := by have := le_max_right (a+2*A*sF*sX) b; linarith
  by_cases hne : max (a+2*A*sF*sX) b+μ < 1 ∧ Wlo ≤ Whi
  · obtain ⟨ρ, hρ, C, hC, hev⟩ := price_rate_on_equilibrium_measure.{v} a (2*A*sF*sX) (2*A*sF^2) θ b μ _ δ₁ ν Wlo Whi m
      β (sX^2) (sF^2) ha (by positivity) (by positivity) hθ hb.1 hne.1 hf hfμ hμ hδ₁ hν hW hne.2 hm (by positivity)
      (by positivity) hβ.1 hβ.2
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    refine ⟨ρ, hρ, C, hC, max T₀ 1, fun T hT => ?_⟩
    obtain ⟨hl, h⟩ := hT₀ T ((le_max_left _ _).trans hT)
    have hT1 : (1:ℝ) ≤ T := by exact_mod_cast (le_max_right _ _).trans hT
    refine ⟨hl, ?_⟩
    intro Ω _ P _ M D Dθ ξ F H x u hcl hpath hξ hF hcross
    have hI : lowImpact a A sF sX D = dealerImpact a (2*A*sF*sX) (2*A*sF^2) D :=
      lowImpact_eq_dealerImpact a A sF sX D hA hsFr hsXr (hf.le.trans hcl.root_mem.1)
    rw [hI] at hpath
    refine (measureReal_mono ?_).trans (h P M D Dθ ξ _ H x u 1 hcl hpath hξ hF hcross)
    intro ω hω ⟨est, h1, h2⟩
    refine hω ⟨est, by rw [priceIncrements_eq]; exact h1, h2.trans ?_⟩
    have hlog1 : 0 < Real.log (1/b) := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hb.1).mpr hb.2)
    have hbμ : 0 < (b+μ)/b := div_pos (by linarith [hb.1]) hb.1
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 ?_) (by positivity)
    have h3 : Real.log ((b+μ)/b) ≤ Real.log ((max (a+2*A*sF*sX) b+μ)/b) :=
      Real.log_le_log hbμ (div_le_div_of_nonneg_right hfμ hb.1.le)
    have h4 := div_le_div_of_nonneg_right h3 hlog1.le
    linarith
  · refine ⟨(b+1)/2, ⟨by linarith [hb.2], by linarith [hb.2]⟩, 1, one_pos, 2,
      fun T hT => ⟨(fit_order_bounds b T hb.1 hb.2 (by omega)).1, ?_⟩⟩
    intro Ω _ P _ M D Dθ ξ F H x u hcl
    exact absurd ⟨lt_of_le_of_lt hcl.left (by linarith [hcl.cut_mem.2]), hcl.mass_low.trans hcl.mass_high⟩ hne

/-- **Main Theorem 7.4(iii) for a general population, pricing-error record.** Fixed before the population: the
primitives and bounds of `main_7_4_i_measure` (the printed range of the cut is `0 < θ < 1`; here `θ ≥ 0`), the
coefficients `coef` of Lemma B, the window constant `Cτ`, a constant `C` and `T₀`. For every `T ≥ T₀` and every finite
positive Borel measure `M` on `[0, r̄]` in the class, the two-stage estimator computed from the record `x_0, …, x_T` of
any stationary equilibrium process of `M` is within `C (log T)⁵ T^(-h(D_θ)/2)` of `S*_θ` outside an event of probability
at most `β`; `h` is the harmonic measure of the unit circle in the disk slit along `[0, r̄]`. -/
theorem main_7_4_iii_measure_errors (a A θ b μ δ₁ ν Wlo Whi m β : ℝ) (sF sX : ℝ≥0)
    (ha : 0 ≤ a) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX) (hθ : 0 ≤ θ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hW : 0 < Wlo) (hm : 0 < m) (hβ : β ∈ Ioo (0:ℝ) 1) :
    ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ Cτ > 0, ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ hl : 0 < fitOrder b (T+1),
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (M : Measure ℝ) (D Dθ : ℝ)
        (ξ H x : ℤ → Ω → ℝ) (u : ℝ → ℤ → Lp ℝ 2 P),
      PrintedClass a A sF sX θ b μ δ₁ ν Wlo Whi m M D Dθ →
      MeasureStationaryPath P M a (lowImpact a A sF sX D) D ξ H x u → GaussianShocks P ξ (sX^2) →
      P.real {ω | ¬ ∃ est, twoStageCutFromErrors (coef (T+1)) (T+1) (fitOrder b (T+1)) hl (errorRecord x (T+1) 0 ω)
          a (2*A*sF*sX) (2*A*sF^2) θ (max (a+2*A*sF*sX) b+μ) (windowCeiling a (2*A*sF*sX) (2*A*sF^2) θ Wlo)
          (windowHalf Cτ b (max (a+2*A*sF*sX) b+μ) (T+1)) (T+1) = some est ∧
        |est-measureCutBudget a M Dθ| ≤
          C*(Real.log T)^5*(T:ℝ)^(-(slitHarmonicMeasure b Dθ)/2)} ≤ β := by
  have hsFr : (0:ℝ) < sF := hsF
  have hsXr : (0:ℝ) < sX := hsX
  have ht : 0 < 2*A*sF*sX := by positivity
  have hc : 0 < 2*A*(sF:ℝ)^2 := by positivity
  have hf : a+2*A*sF*sX < max (a+2*A*sF*sX) b+μ := by have := le_max_left (a+2*A*sF*sX) b; linarith
  have hfμ : b+μ ≤ max (a+2*A*sF*sX) b+μ := by have := le_max_right (a+2*A*sF*sX) b; linarith
  by_cases hne : max (a+2*A*sF*sX) b+μ < 1 ∧ Wlo ≤ Whi
  · obtain ⟨coef, Cτ, hCτ, J, hJ, hev⟩ := error_record_two_stage_measure.{v} a (2*A*sF*sX) (2*A*sF^2) θ b μ _ δ₁ ν Wlo
      Whi m β (sX^2) ha ht hc hθ hb.1 hne.1 hf hfμ hμ hδ₁ hν hW hne.2 hm (by positivity) hβ.1 hβ.2
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    refine ⟨coef, Cτ, hCτ, 32*J, by positivity, max T₀ 2, fun T hT => ?_⟩
    obtain ⟨-, hl, h⟩ := hT₀ (T+1) (((le_max_left _ _).trans hT).trans (Nat.le_succ T))
    have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
    refine ⟨hl, ?_⟩
    intro Ω _ P _ M D Dθ ξ H x u hcl hpath hξ
    rcases hθ.eq_or_lt with rfl | hθ'
    · have hbud := full_cut_budget_measure hb.2 hW hcl
      have hlog : 0 ≤ Real.log T := Real.log_natCast_nonneg T
      convert hβ.1.le using 1
      rw [show {ω : Ω | _} = ∅ from ?_, measureReal_empty]
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω hω
      refine hω ⟨a, by simp [twoStageCutFromErrors], ?_⟩
      rw [hbud, sub_self, abs_zero]; positivity
    have hI : lowImpact a A sF sX D = dealerImpact a (2*A*sF*sX) (2*A*sF^2) D :=
      lowImpact_eq_dealerImpact a A sF sX D hA hsFr hsXr (hf.le.trans hcl.root_mem.1)
    rw [hI] at hpath
    refine (measureReal_mono ?_).trans (h P M D Dθ ξ H x u 0 hcl hpath hξ)
    intro ω hω ⟨est, h1, h2⟩
    have hR := post_cut_root_mem ha ht hc hθ' hμ hf hfμ hW hcl
    have hγ : 0 < Real.log (Dθ/b)/Real.log (1/b) := extrapolation_power_pos b Dθ hb.1 hR.1 hR.2
    have hh := hγ.trans (Paper1Revision46.slitHarmonicMeasure_gt_gamma hb.1 hb.2 hR)
    exact hω ⟨est, h1, h2.trans (rate_shift J _ T hJ.le hh.le hT2)⟩
  · refine ⟨fun _ _ => ⟨0, fun _ => 0⟩, 1, one_pos, 1, one_pos, 2,
      fun T hT => ⟨(fit_order_bounds b (T+1) hb.1 hb.2 (by omega)).1, ?_⟩⟩
    intro Ω _ P _ M D Dθ ξ H x u hcl
    exact absurd ⟨lt_of_le_of_lt hcl.left (by linarith [hcl.cut_mem.2]), hcl.mass_low.trans hcl.mass_high⟩ hne

/-- **Main Theorem 7.4(iii) for a general population, price record.** As `main_7_4_iii_measure_errors`, with the
two-stage estimator computed from the prices `p_0, …, p_T`, `p_t = F_t + x_t`, when the changes of the fundamental are
independent `N(0, σ_F²)` variables, independent of the flow shocks; `ρ` sets the lag depth. -/
theorem main_7_4_iii_measure_prices (a A θ b μ δ₁ ν Wlo Whi m β : ℝ) (sF sX : ℝ≥0)
    (ha : 0 ≤ a) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX) (hθ : 0 ≤ θ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hW : 0 < Wlo) (hm : 0 < m) (hβ : β ∈ Ioo (0:ℝ) 1) :
    ∃ ρ ∈ Ioo b 1, ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ Cτ > 0, ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀,
      ∃ hl : 0 < fitOrder b T,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (M : Measure ℝ) (D Dθ : ℝ)
        (ξ F H x : ℤ → Ω → ℝ) (u : ℝ → ℤ → Lp ℝ 2 P),
      PrintedClass a A sF sX θ b μ δ₁ ν Wlo Whi m M D Dθ →
      MeasureStationaryPath P M a (lowImpact a A sF sX D) D ξ H x u → GaussianShocks P ξ (sX^2) →
      GaussianShocks P (fun t ω => F t ω-F (t-1) ω) (sF^2) →
      IndepFun (fun ω t => ξ t ω) (fun ω t => F t ω-F (t-1) ω) P →
      P.real {ω | ¬ ∃ est, twoStageCutFromReturns (coef T) T (inversionDepth b ρ T) (fitOrder b T) hl
          (priceIncrements (priceRecord F x T ω)) a (2*A*sF*sX) (2*A*sF^2) θ (max (a+2*A*sF*sX) b+μ)
          (windowCeiling a (2*A*sF*sX) (2*A*sF^2) θ Wlo) (windowHalf Cτ b (max (a+2*A*sF*sX) b+μ) T) T = some est ∧
        |est-measureCutBudget a M Dθ| ≤
          C*(Real.log T)^5*(T:ℝ)^(-(slitHarmonicMeasure b Dθ)/2)} ≤ β := by
  have hsFr : (0:ℝ) < sF := hsF
  have hsXr : (0:ℝ) < sX := hsX
  have hf : a+2*A*sF*sX < max (a+2*A*sF*sX) b+μ := by have := le_max_left (a+2*A*sF*sX) b; linarith
  have hfμ : b+μ ≤ max (a+2*A*sF*sX) b+μ := by have := le_max_right (a+2*A*sF*sX) b; linarith
  by_cases hne : max (a+2*A*sF*sX) b+μ < 1 ∧ Wlo ≤ Whi
  · obtain ⟨ρ, hρ, coef, Cτ, hCτ, J, hJ, hev⟩ := price_record_two_stage_measure.{v} a (2*A*sF*sX) (2*A*sF^2) θ b μ _ δ₁
      ν Wlo Whi m β (sX^2) (sF^2) ha (by positivity) (by positivity) hθ hb.1 hne.1 hf hfμ hμ hδ₁ hν hW hne.2 hm
      (by positivity) (by positivity) hβ.1 hβ.2
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    refine ⟨ρ, hρ, coef, Cτ, hCτ, J, hJ, T₀, fun T hT => ?_⟩
    obtain ⟨-, hl, h⟩ := hT₀ T hT
    refine ⟨hl, ?_⟩
    intro Ω _ P _ M D Dθ ξ F H x u hcl hpath hξ hF hcross
    have hI : lowImpact a A sF sX D = dealerImpact a (2*A*sF*sX) (2*A*sF^2) D :=
      lowImpact_eq_dealerImpact a A sF sX D hA hsFr hsXr (hf.le.trans hcl.root_mem.1)
    rw [hI] at hpath
    refine (measureReal_mono ?_).trans (h P M D Dθ ξ _ H x u 1 hcl hpath hξ hF hcross)
    intro ω hω ⟨est, h1, h2⟩
    refine hω ⟨est, by rw [priceIncrements_eq]; exact h1, h2.trans (le_of_eq ?_)⟩
    rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
  · refine ⟨(b+1)/2, ⟨by linarith [hb.2], by linarith [hb.2]⟩, fun _ _ => ⟨0, fun _ => 0⟩, 1, one_pos, 1, one_pos, 2,
      fun T hT => ⟨(fit_order_bounds b T hb.1 hb.2 (by omega)).1, ?_⟩⟩
    intro Ω _ P _ M D Dθ ξ F H x u hcl
    exact absurd ⟨lt_of_le_of_lt hcl.left (by linarith [hcl.cut_mem.2]), hcl.mass_low.trans hcl.mass_high⟩ hne

/-- **The hypotheses of the three theorems can be met by a population without atoms.** For all dealer primitives with
`a + 2 A σ_F σ_ξ < 1`, every cap `b ∈ (0, 1)` and every cut `θ ≥ 0` there are positive margins and weight bounds, a
population without atoms in the class, a fundamental with independent Gaussian changes and a stationary equilibrium
process. -/
theorem theorem_7_4_witness (a A θ b : ℝ) (sF sX : ℝ≥0) (ha : 0 ≤ a) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX)
    (hθ : 0 ≤ θ) (hb : b ∈ Ioo (0:ℝ) 1) (hD : a+2*A*sF*sX < 1) :
    ∃ μ > 0, ∃ δ₁ > 0, ∃ ν > 0, ∃ W > 0, ∃ m > 0, ∃ (M : Measure ℝ) (D Dθ : ℝ),
      PrintedClass a A sF sX θ b μ δ₁ ν W W m M D Dθ ∧ (∀ x, M {x} = 0) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ F H x : ℤ → Ω → ℝ)
        (u : ℝ → ℤ → Lp ℝ 2 P), GaussianShocks P ξ (sX^2) ∧ GaussianShocks P (fun t ω => F t ω-F (t-1) ω) (sF^2) ∧
          IndepFun (fun ω t => ξ t ω) (fun ω t => F t ω-F (t-1) ω) P ∧
          MeasureStationaryPath P M a (lowImpact a A sF sX D) D ξ H x u := by
  obtain ⟨μ, hμ, δ₁, hδ₁, ν, hν, W, hW, m, hm, M, D, R, hcl, hat, Ω, _, P, _, ξ, news, H, x, u, g1, g2, g3, g4⟩ :=
    cut_class_witness a A θ b sF sX ha hA hsF hsX hθ hb hD
  -- the two-sided partial sums of the news
  let F : ℤ → Ω → ℝ := fun t ω =>
    (∑ i ∈ Finset.range t.toNat, news (i+1) ω)-∑ i ∈ Finset.range (-t).toNat, news (-(i:ℤ)) ω
  have hF : (fun (t : ℤ) (ω : Ω) => F t ω-F (t-1) ω) = news := by
    funext t ω
    simp only [F]
    rcases lt_or_ge 0 t with h | h
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = k+1 := ⟨(t-1).toNat, by omega⟩
      rw [show ((k:ℤ)+1).toNat = k+1 by omega, show ((k:ℤ)+1-1).toNat = k by omega,
        show (-((k:ℤ)+1)).toNat = 0 by omega, show (-((k:ℤ)+1-1)).toNat = 0 by omega, Finset.sum_range_succ]
      ring
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = -(k:ℤ) := ⟨(-t).toNat, by omega⟩
      rw [show (-(k:ℤ)).toNat = 0 by omega, show (-(k:ℤ)-1).toNat = 0 by omega,
        show (-(-(k:ℤ))).toNat = k by omega, show (-(-(k:ℤ)-1)).toNat = k+1 by omega, Finset.sum_range_succ]
      ring
  refine ⟨μ, hμ, δ₁, hδ₁, ν, hν, W, hW, m, hm, M, D, R, hcl, hat, Ω, _, P, inferInstance, ξ, F, H, x, u, g1, ?_, ?_, g4⟩
  · rw [hF]; exact g2
  · have h1 : (fun (ω : Ω) (t : ℤ) => F t ω-F (t-1) ω) = fun ω t => news t ω := by
      funext ω t; exact congrFun (congrFun hF t) ω
    rw [h1]; exact g3

end Paper1Revision94
