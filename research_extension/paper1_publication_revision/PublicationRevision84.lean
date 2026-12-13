import PublicationRevision80
import PublicationRevision82
import PublicationRevision83

/-!
# Paper 1, Revision 84: Main Theorem 7.4 on records of the equilibrium process

The three parts of Main Theorem 7.4 as statements about records of stationary equilibrium processes: Revision 82 gives
the laws of the records, Revisions 79, 80 and 83 the bounds under those laws.

* `price_rate_on_equilibrium`: part (i).
* `lower_bound_on_equilibrium`: part (ii), for any measurable function of the pricing-error record and an observation
  that is independent of the flow shocks and has the same law in both economies (for prices, the fundamental path).
* `error_record_two_stage_on_equilibrium`, `price_record_two_stage_on_equilibrium`: part (iii) with the paper's estimator.
* `equilibrium_process_exists`: for every population of the class such a process exists.
* `dealer_condition`: the impact function solves the dealers' condition `κ (D - a) = A V D` of Theorem 5.1.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision84

universe u v

open Paper1Revision27 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34
  Paper1Revision82 Paper1Revision83
open Paper1Revision46 (slitHarmonicMeasure)
open Paper1Revision38 (cutQ causalInverse)
open Paper1Revision80 (InCutClassBand refPush)

section Records

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `n` consecutive pricing errors. -/
def errorRecord (x : ℤ → Ω → ℝ) (n : ℕ) (offset : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => x (offset+i.val) ω)

/-- `n` consecutive price changes `(F_t - F_{t-1}) + (x_t - x_{t-1})`; `news t = F_t - F_{t-1}`. -/
def returnRecord (x news : ℤ → Ω → ℝ) (n : ℕ) (offset : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => observedReturn x news (offset+i.val) ω)

/-- Independent centered Gaussian shocks with variance `q`. -/
structure GaussianShocks (P : Measure Ω) (ξ : ℤ → Ω → ℝ) (q : ℝ≥0) : Prop where
  law : ∀ t, HasLaw (ξ t) (gaussianReal 0 q) P
  indep : iIndepFun ξ P

/-- The hypotheses of Main Theorem 7.3(iv) on one finite population: weights in `[M, U]`, memory rates in `[0, b]`,
pre-cut root `D` and post-cut root `R` in `[f, 1]`, the slope margin `ν` on `[R - δ₁, 1]`, and effective budget at
most `1 - m`. -/
structure CutClass {ι : Type*} (a t c θ b f δ₁ ν M U m : ℝ) (s : Finset ι) (w r : ι → ℝ) (D R : ℝ) : Prop where
  root_mem : D ∈ Icc f 1
  cut_mem : R ∈ Icc f 1
  left : f ≤ R-δ₁
  mass_low : M ≤ ∑ i ∈ s, w i
  mass_high : (∑ i ∈ s, w i) ≤ U
  weight : ∀ i ∈ s, 0 ≤ w i
  memory : ∀ i ∈ s, r i ∈ Icc 0 b
  root : D-1+dealerImpact a t c D*finiteStieltjes s w r D = 0
  cut : R-1+θ*dealerImpact a t c R*finiteStieltjes s w r R = 0
  slope : ∀ z ∈ interior (Icc (R-δ₁) 1),
    ν ≤ deriv (fun x => x-1+θ*dealerImpact a t c x*finiteStieltjes s w r x) z
  budget : a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m

/-- The budget after the cut, `S*_θ` of Theorem 7.3(i). -/
noncomputable def cutBudget {ι : Type*} (a : ℝ) (s : Finset ι) (w r : ι → ℝ) (R : ℝ) : ℝ :=
  priceCutBudget a R (finiteStieltjes s w r 1) (finiteStieltjes s w r R)

theorem causalInverse_step (φ : ℕ → ℝ) (j : ℕ) :
    causalInverse φ (j+1) = ∑ k ∈ Finset.range (j+1), φ k*causalInverse φ (j-k) := by
  rw [causalInverse]
  exact Fin.sum_univ_eq_sum_range (fun k => φ k*causalInverse φ (j-k)) (j+1)

/-- A probability bound on the law of a record holds for the record itself, for any event. -/
theorem record_bound {E : Type*} [MeasurableSpace E] {P : Measure Ω} {Q : Measure E} [IsFiniteMeasure Q]
    {rec : Ω → E} (hrec : AEMeasurable rec P) (hlaw : P.map rec = Q) (A : Set E) (β : ℝ) (hA : Q.real A ≤ β) :
    P.real {ω | rec ω ∈ A} ≤ β := by
  refine le_trans ?_ hA
  rw [← hlaw]
  have : IsFiniteMeasure (P.map rec) := by rw [hlaw]; infer_instance
  exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hrec A)

variable {ι : Type*} {s : Finset ι} {w r : ι → ℝ} {a t c b μ f U m D : ℝ} {ξ H x : ℤ → Ω → ℝ}
  {u : ι → ℤ → Ω → ℝ} {P : Measure Ω}

theorem errorRecord_aemeasurable (h : StationaryPath P s w r a (dealerImpact a t c D) D ξ H x u) (n : ℕ)
    (offset : ℤ) : AEMeasurable (errorRecord x n offset) P :=
  (WithLp.measurable_toLp 2 _).comp_aemeasurable
    (AEMeasurable.of_eval fun _ => (h.memx _).aestronglyMeasurable.aemeasurable)

/-- The pricing-error record of a stationary equilibrium of the class. -/
theorem errorRecord_law [IsProbabilityMeasure P] (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 ≤ b) (hb1 : b < 1)
    (hμ : 0 < μ) (hf : a+t < f) (hfμ : b+μ ≤ f) (hU : 0 ≤ U) (hm : 0 < m) (hD : D ∈ Icc f 1)
    (hUw : (∑ i ∈ s, w i) ≤ U) (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, r i ∈ Icc 0 b)
    (hroot : D-1+dealerImpact a t c D*finiteStieltjes s w r D = 0)
    (hbud : a/D+(dealerImpact a t c D/D)*finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1-m)
    (h : StationaryPath P s w r a (dealerImpact a t c D) D ξ H x u) {q : ℝ≥0} (hq : 0 < q)
    (hξ : GaussianShocks P ξ q) {Y : Type*} [MeasurableSpace Y] (n : ℕ) (offset : ℤ) :
    P.map (errorRecord x n offset) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance
          (causalInverse (populationTap s w r D a (dealerImpact a t c D))) ((dealerImpact a t c D/D)^2*q))) ∧
    (∀ N : Ω → Y, AEMeasurable N P → IndepFun (fun ω t => ξ t ω) N P →
      P.map (fun ω => (errorRecord x n offset ω, N ω)) = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance
          (causalInverse (populationTap s w r D a (dealerImpact a t c D))) ((dealerImpact a t c D/D)^2*q)))).prod
            (P.map N)) ∧
    ∀ (news : ℤ → Ω → ℝ) (qF : ℝ≥0), 0 < qF → GaussianShocks P news qF →
      IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P →
      P.map (returnRecord x news n offset) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (observedReturnCovariance (innovationCovariance
          (causalInverse (populationTap s w r D a (dealerImpact a t c D))) ((dealerImpact a t c D/D)^2*q)) qF)) := by
  have hD0 : 0 < D := by linarith [hD.1]
  have hk : 0 < dealerImpact a t c D := mul_pos hD0
    (div_pos hc (ht.trans_le (dealer_den_band a t f D ha ht hf hD).1))
  have hDr : ∀ i ∈ s, D-r i ≠ 0 := fun i hi => by have := (hr i hi).2; have := hD.1; intro h; linarith
  have hst := stableTaps_of_class s w r a t c b μ f U m D ha ht hc hb hb1 hμ hf hfμ hU hm hD hUw hw hr hbud
    (causalInverse (populationTap s w r D a (dealerImpact a t c D))) (Paper1Revision38.causalInverse_zero _)
    (causalInverse_step _)
  exact ⟨h.error_record_law hq hξ.law hξ.indep hroot hk.ne' hD0.ne' hDr hb1 hr hst n offset,
    fun N hNm hN => h.record_pair_law hq hξ.law hξ.indep hroot hk.ne' hD0.ne' hDr hb1 hr hst N hNm hN n offset,
    fun news qF hqF hn hcross => h.price_record_law hq hqF hξ.law hξ.indep hroot hk.ne' hD0.ne' hDr hb1 hr hst news
      hn.law hn.indep hcross n offset⟩

end Records

/-- **The dealers' pricing condition.** With `t = 2 A σ_F σ_ξ` and `c = 2 A σ_F²` the impact `κ = dealerImpact a t c D`
solves `κ (D - a) = A V D`, `V = σ_F² + κ² σ_ξ²/D²`, the condition of Theorem 5.1 (compare
`Paper1Revision55c.PosEq.hdeal`). -/
theorem dealer_condition (a A sF sX D : ℝ) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX) (hD : 0 < D)
    (h : 2*A*sF*sX ≤ D-a) :
    dealerImpact a (2*A*sF*sX) (2*A*sF^2) D*(D-a) =
      A*(sF^2+(dealerImpact a (2*A*sF*sX) (2*A*sF^2) D)^2*sX^2/D^2)*D := by
  have ht : 0 < 2*A*sF*sX := by positivity
  have hdisc : 0 ≤ (D-a)^2-(2*A*sF*sX)^2 := by nlinarith
  have hS := Real.sq_sqrt hdisc
  have hden : 0 < (D-a)+Real.sqrt ((D-a)^2-(2*A*sF*sX)^2) :=
    add_pos_of_pos_of_nonneg (ht.trans_le h) (Real.sqrt_nonneg _)
  unfold dealerImpact dealerDen
  set S := Real.sqrt ((D-a)^2-(2*A*sF*sX)^2)
  field_simp
  linear_combination (-1) * hS

/-- **Main Theorem 7.4(i) on the price record of the equilibrium process.** -/
theorem price_rate_on_equilibrium (a t c θ b μ f δ₁ ν M U m β : ℝ) (q qF : ℝ≥0)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hm : 0 < m)
    (hq : 0 < q) (hqF : 0 < qF) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ ρ ∈ Ioo b 1, ∃ J > 0, ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder b n,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type u} (s : Finset ι)
        (w r : ι → ℝ) (D R : ℝ) (ξ news H x : ℤ → Ω → ℝ) (u : ι → ℤ → Ω → ℝ) (offset : ℤ),
      CutClass a t c θ b f δ₁ ν M U m s w r D R →
      StationaryPath P s w r a (dealerImpact a t c D) D ξ H x u → GaussianShocks P ξ q → GaussianShocks P news qF →
      IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P →
      P.real {ω | ¬ ∃ est, priceCutFromReturns n (inversionDepth b ρ n) (fitOrder b n) hl
          (returnRecord x news n offset ω) a θ f (dealerImpact a t c) = some est ∧
        |est-cutBudget a s w r R| ≤ J*(Real.log n)^4*(n:ℝ)^(-(Real.log (f/b)/Real.log (1/b))/2)} ≤ β := by
  have hb1 : b < 1 := by linarith
  have hU0 : 0 ≤ U := hM.le.trans hU
  have hqr : (0:ℝ) < q := hq
  rcases hθ.eq_or_lt with rfl | hθ
  · refine ⟨(b+1)/2, ⟨by linarith, by linarith⟩, 1, one_pos, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with n hn
    refine ⟨(fit_order_bounds b n hb hb1 hn).1, ?_⟩
    intro Ω _ P _ ι s w r D R ξ news H x u offset hcl _ _ _ _
    have ht0 := (full_cut_target s w r a t c b μ M R (by linarith) hμ hM hcl.mass_low hcl.weight hcl.memory hcl.cut).2
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hempty : {ω | ¬ ∃ est, priceCutFromReturns n (inversionDepth b ((b+1)/2) n) (fitOrder b n)
        (fit_order_bounds b n hb hb1 hn).1 (returnRecord x news n offset ω) a 0 f (dealerImpact a t c) = some est ∧
        |est-cutBudget a s w r R| ≤ 1*(Real.log n)^4*(n:ℝ)^(-(Real.log (f/b)/Real.log (1/b))/2)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      refine hy ⟨a, full_cut_budget _ _ _ _ _ _ _ _, ?_⟩
      unfold cutBudget
      rw [ht0, sub_self, abs_zero]; positivity
    rw [hempty]; simpa using hβ.le
  obtain ⟨ρ, hρ, J, hJ, hev⟩ := Paper1Revision79.price_rate_equilibrium_variance.{u} a t c θ b μ f δ₁ ν M U m q qF β
    ha ht hc hθ hb hf1 hf hfμ hμ hδ₁ hν hM hU hm hqr hqF hβ hβ1
  refine ⟨ρ, hρ, J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hl, hn⟩ := hn
  refine ⟨hl, ?_⟩
  intro Ω _ P _ ι s w r D R ξ news H x u offset hcl hpath hξ hnews hcross
  have hlaw := (errorRecord_law (Y := ℝ) ha ht hc hb.le hb1 hμ hf hfμ hU0 hm hcl.root_mem hcl.mass_high hcl.weight
    hcl.memory hcl.root hcl.budget hpath hq hξ n offset).2.2 news qF hqF hnews hcross
  have hmeas : AEMeasurable (returnRecord x news n offset) P := by
    refine (WithLp.measurable_toLp 2 _).comp_aemeasurable (AEMeasurable.of_eval fun i => ?_)
    exact (hnews.law _).aemeasurable.add ((hpath.memx _).aestronglyMeasurable.aemeasurable.sub
      (hpath.memx _).aestronglyMeasurable.aemeasurable)
  exact record_bound hmeas hlaw _ β (hn s w r D R _ hcl.root_mem hcl.cut_mem hcl.left hcl.mass_low hcl.mass_high
    hcl.weight hcl.memory hcl.root hcl.cut hcl.slope (Paper1Revision38.causalInverse_zero _) (causalInverse_step _)
    hcl.budget)

/-- **Main Theorem 7.4(iii) on the pricing-error record of the equilibrium process, with the paper's estimator.** -/
theorem error_record_two_stage_on_equilibrium (a t c θ b μ f δ₁ ν M U m β : ℝ) (q : ℝ≥0)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hm : 0 < m)
    (hq : 0 < q) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ Cτ > 0, ∃ J > 0,
      ∀ᶠ n : ℕ in atTop, 2*windowHalf Cτ b f n/n ≤ 1/n ∧ ∃ hl : 0 < fitOrder b n,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type u} (s : Finset ι)
        (w r : ι → ℝ) (D R : ℝ) (ξ H x : ℤ → Ω → ℝ) (u : ι → ℤ → Ω → ℝ) (offset : ℤ),
      CutClass a t c θ b f δ₁ ν M U m s w r D R →
      StationaryPath P s w r a (dealerImpact a t c D) D ξ H x u → GaussianShocks P ξ q →
      P.real {ω | ¬ ∃ est, twoStageCutFromErrors (coef n) n (fitOrder b n) hl (errorRecord x n offset ω) a t c θ f
          (windowCeiling a t c θ M) (windowHalf Cτ b f n) n = some est ∧
        |est-cutBudget a s w r R| ≤ J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} ≤ β := by
  have hb1 : b < 1 := by linarith
  have hU0 : 0 ≤ U := hM.le.trans hU
  obtain ⟨coef, Cτ, hCτ, J, hJ, hev⟩ := error_record_two_stage_rate.{u} a t c θ b μ f δ₁ ν M U m β
    ha ht hc hθ hb hf1 hf hfμ hμ hδ₁ hν hM hU hm hβ hβ1
  refine ⟨coef, Cτ, hCτ, J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hmesh, hl, hn⟩ := hn
  refine ⟨hmesh, hl, ?_⟩
  intro Ω _ P _ ι s w r D R ξ H x u offset hcl hpath hξ
  have hlaw := (errorRecord_law (Y := ℝ) ha ht hc hb.le hb1 hμ hf hfμ hU0 hm hcl.root_mem hcl.mass_high hcl.weight
    hcl.memory hcl.root hcl.budget hpath hq hξ n offset).1
  have hD0 : 0 < D := by linarith [hcl.root_mem.1]
  have hk : 0 < dealerImpact a t c D := mul_pos hD0
    (div_pos hc (ht.trans_le (dealer_den_band a t f D ha ht hf hcl.root_mem).1))
  have hqr : (0:ℝ) < q := hq
  exact record_bound (errorRecord_aemeasurable hpath n offset) hlaw _ β (hn s w r D R _ _ (by positivity) hcl.root_mem
    hcl.cut_mem hcl.left hcl.mass_low hcl.mass_high hcl.weight hcl.memory hcl.root hcl.cut hcl.slope
    (Paper1Revision38.causalInverse_zero _) (causalInverse_step _) hcl.budget)

/-- **Main Theorem 7.4(iii) on the price record of the equilibrium process, with the paper's estimator.** -/
theorem price_record_two_stage_on_equilibrium (a t c θ b μ f δ₁ ν M U m β : ℝ) (q qF : ℝ≥0)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hm : 0 < m)
    (hq : 0 < q) (hqF : 0 < qF) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ ρ ∈ Ioo b 1, ∃ coef : ℕ → ℝ → Σ N : ℕ, (Fin N → ℝ), ∃ Cτ > 0, ∃ J > 0,
      ∀ᶠ n : ℕ in atTop, 2*windowHalf Cτ b f n/n ≤ 1/n ∧ ∃ hl : 0 < fitOrder b n,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type u} (s : Finset ι)
        (w r : ι → ℝ) (D R : ℝ) (ξ news H x : ℤ → Ω → ℝ) (u : ι → ℤ → Ω → ℝ) (offset : ℤ),
      CutClass a t c θ b f δ₁ ν M U m s w r D R →
      StationaryPath P s w r a (dealerImpact a t c D) D ξ H x u → GaussianShocks P ξ q → GaussianShocks P news qF →
      IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P →
      P.real {ω | ¬ ∃ est, twoStageCutFromReturns (coef n) n (inversionDepth b ρ n) (fitOrder b n) hl
          (returnRecord x news n offset ω) a t c θ f (windowCeiling a t c θ M) (windowHalf Cτ b f n) n = some est ∧
        |est-cutBudget a s w r R| ≤ J*(Real.log n^(5:ℝ)*(n:ℝ)^(-(slitHarmonicMeasure b R)/2))} ≤ β := by
  have hb1 : b < 1 := by linarith
  have hU0 : 0 ≤ U := hM.le.trans hU
  obtain ⟨ρ, hρ, coef, Cτ, hCτ, J, hJ, hev⟩ := price_record_two_stage_rate.{u} a t c θ b μ f δ₁ ν M U m q qF β
    ha ht hc hθ hb hf1 hf hfμ hμ hδ₁ hν hM hU hm hq hqF hβ hβ1
  refine ⟨ρ, hρ, coef, Cτ, hCτ, J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hmesh, hl, hn⟩ := hn
  refine ⟨hmesh, hl, ?_⟩
  intro Ω _ P _ ι s w r D R ξ news H x u offset hcl hpath hξ hnews hcross
  have hlaw := (errorRecord_law (Y := ℝ) ha ht hc hb.le hb1 hμ hf hfμ hU0 hm hcl.root_mem hcl.mass_high hcl.weight
    hcl.memory hcl.root hcl.budget hpath hq hξ n offset).2.2 news qF hqF hnews hcross
  have hmeas : AEMeasurable (returnRecord x news n offset) P := by
    refine (WithLp.measurable_toLp 2 _).comp_aemeasurable (AEMeasurable.of_eval fun i => ?_)
    exact (hnews.law _).aemeasurable.add ((hpath.memx _).aestronglyMeasurable.aemeasurable.sub
      (hpath.memx _).aestronglyMeasurable.aemeasurable)
  exact record_bound hmeas hlaw _ β (hn s w r D R _ hcl.root_mem hcl.cut_mem hcl.left hcl.mass_low hcl.mass_high
    hcl.weight hcl.memory hcl.root hcl.cut hcl.slope (Paper1Revision38.causalInverse_zero _) (causalInverse_step _)
    hcl.budget)

/-- **Main Theorem 7.4(ii) on records of equilibrium processes.** For every `T ≥ T₀` there are two populations near the
reference one such that, whatever stationary equilibrium processes they drive, with the same shock variance and with a
side observation `N` (for the price record, the path of the fundamental) that is independent of the flow shocks and
has the same law in the two economies, every measurable estimator computed from any measurable function of the
pricing-error record and `N` misses one of the two budgets by `rad` with probability at least `1/12`. -/
theorem lower_bound_on_equilibrium {b : ℝ} {ι : Type*} [DecidableEq ι]
    (s0 : Finset ι) (w0 r0 : ι → ℝ) (a t c θ μ f Wmin Wmax D z0 δ1 ν κp m : ℝ) (q : ℝ≥0)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 < θ) (hθ1 : θ < 1) (hμ : 0 < μ)
    (hf : a + t < f) (hfμ : b + μ ≤ f) (hq : 0 < q)
    (j1 : ι) (hj1 : j1 ∈ s0) (hrj : r0 j1 < b)
    (hδ1 : 0 < δ1) (hν : 0 < ν) (hκp : 0 < κp) (hm : 0 < m)
    (hcls : InCutClassBand a t c θ b f Wmin Wmax s0 w0 r0 D z0 δ1 ν κp m)
    (hQ : deriv (cutQ a t c) z0 ≠ 0) :
    ∃ Ctv c' : ℝ, 0 < c' ∧ ∃ T0 : ℕ, ∀ T : ℕ, T0 ≤ T →
      ∃ (Uset TP TM : Finset ℝ) (wP wM : ℝ → ℝ) (RP RM : ℝ),
        (s0.image r0) ⊆ Uset ∧ TP ⊆ Uset ∧ TM ⊆ Uset ∧
        (∀ x ∉ TP, wP x = 0) ∧ (∀ x ∉ TM, wM x = 0) ∧
        InCutClassBand a t c θ b f Wmin Wmax TP wP id D RP (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        InCutClassBand a t c θ b f Wmin Wmax TM wM id D RM (δ1 / 2) (ν / 2) (κp / 2) (m / 2) ∧
        (∑ x ∈ Uset, |wP x - refPush s0 w0 r0 x|) ≤ Ctv / Real.log T ^ 4 ∧
        (∑ x ∈ Uset, |wM x - refPush s0 w0 r0 x|) ≤ Ctv / Real.log T ^ 4 ∧
        ∀ {ΩP ΩM : Type v} [MeasurableSpace ΩP] [MeasurableSpace ΩM] (PP : Measure ΩP) (PM : Measure ΩM)
          [IsProbabilityMeasure PP] [IsProbabilityMeasure PM]
          (ξP HP xP : ℤ → ΩP → ℝ) (uP : ℝ → ℤ → ΩP → ℝ) (ξM HM xM : ℤ → ΩM → ℝ) (uM : ℝ → ℤ → ΩM → ℝ)
          (offset : ℤ) {F Y : Type} [MeasurableSpace F] [MeasurableSpace Y] (NP : ΩP → F) (NM : ΩM → F),
        StationaryPath PP TP wP id a (dealerImpact a t c D) D ξP HP xP uP → GaussianShocks PP ξP q →
        StationaryPath PM TM wM id a (dealerImpact a t c D) D ξM HM xM uM → GaussianShocks PM ξM q →
        AEMeasurable NP PP → AEMeasurable NM PM → IndepFun (fun ω t => ξP t ω) NP PP →
        IndepFun (fun ω t => ξM t ω) NM PM → PP.map NP = PM.map NM →
        ∀ obs : EuclideanSpace ℝ (Fin (T + 1)) × F → Y, Measurable obs → ∀ est : Y → ℝ, Measurable est →
        let rad := c' * (T : ℝ) ^ (-(slitHarmonicMeasure b z0 / 2)) / Real.log T ^ 5
        1 / 12 ≤ max
          (PP.real {ω | rad ≤ |est (obs (errorRecord xP (T+1) offset ω, NP ω)) - cutBudget a TP wP id RP|})
          (PM.real {ω | rad ≤ |est (obs (errorRecord xM (T+1) offset ω, NM ω)) - cutBudget a TM wM id RM|}) := by
  have hb0 : 0 < b := lt_of_lt_of_le (hcls.2.1 j1 hj1).2.1 hrj.le
  have hD := hcls.1.2.2.1
  have hb1 : b < 1 := by linarith [hD.1, hD.2]
  have hD0 : 0 < D := by linarith [hD.1]
  have hk : 0 < dealerImpact a t c D := mul_pos hD0
    (div_pos hc (ht.trans_le (dealer_den_band a t f D ha ht hf hD).1))
  have hqr : (0:ℝ) < q := hq
  obtain ⟨Ctv, c', hc', T0, hT⟩ := Paper1Revision80.main_theorem_7_4_ii_harmonic_band s0 w0 r0 a t c θ μ f Wmin Wmax D
    z0 δ1 ν κp m ((dealerImpact a t c D/D)^2*q) ha ht hc hθ hθ1 hμ hf hfμ (by positivity) j1 hj1 hrj hδ1 hν hκp hm hcls hQ
  refine ⟨Ctv, c', hc', T0, fun T hTT => ?_⟩
  obtain ⟨Uset, TP, TM, wP, wM, RP, RM, h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h11⟩ := hT T hTT
  refine ⟨Uset, TP, TM, wP, wM, RP, RM, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  intro ΩP ΩM _ _ PP PM _ _ ξP HP xP uP ξM HM xM uM offset F Y _ _ NP NM hpP hsP hpM hsM hNP hNM hiP hiM hlawN
    obs hobs est hest rad
  have hU0 (TT : Finset ℝ) (ww : ℝ → ℝ) (RR : ℝ)
      (h : InCutClassBand a t c θ b f Wmin Wmax TT ww id D RR (δ1/2) (ν/2) (κp/2) (m/2)) : 0 ≤ Wmax :=
    (Finset.sum_nonneg h.1.1).trans h.2.2.2
  have key (TT : Finset ℝ) (ww : ℝ → ℝ) (RR : ℝ)
      (h : InCutClassBand a t c θ b f Wmin Wmax TT ww id D RR (δ1/2) (ν/2) (κp/2) (m/2))
      {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (ξ H x : ℤ → Ω → ℝ)
      (u : ℝ → ℤ → Ω → ℝ) (N : Ω → F) (hp : StationaryPath P TT ww id a (dealerImpact a t c D) D ξ H x u)
      (hs : GaussianShocks P ξ q) (hN : AEMeasurable N P) (hi : IndepFun (fun ω t => ξ t ω) N P) (S : ℝ) :
      P.real {ω | rad ≤ |est (obs (errorRecord x (T+1) offset ω, N ω)) - S|} =
        (((multivariateGaussian (0 : EuclideanSpace ℝ (Fin (T + 1)))
          (covarianceSection (T + 1) (innovationCovariance
            (causalInverse (populationTap TT ww id D a (dealerImpact a t c D)))
              ((dealerImpact a t c D/D)^2*q)))).prod (P.map N)).map obs).real {y | rad ≤ |est y - S|} := by
    have hlaw := (errorRecord_law (Y := F) ha ht hc hb0.le hb1 hμ hf hfμ (hU0 TT ww RR h) (by positivity) hD h.2.2.2 h.1.1
      h.1.2.1 h.1.2.2.2.1 h.1.2.2.2.2.2.2.2.2.2.2 hp hq hs (T+1) offset).2.1 N hN hi
    have hm1 : AEMeasurable (fun ω => (errorRecord x (T+1) offset ω, N ω)) P :=
      (errorRecord_aemeasurable hp (T+1) offset).prodMk hN
    have hset : MeasurableSet {y : Y | rad ≤ |est y - S|} :=
      measurableSet_le measurable_const (by fun_prop)
    rw [← hlaw, measureReal_def, measureReal_def, Measure.map_apply hobs hset,
      Measure.map_apply_of_aemeasurable hm1 (hobs hset)]
    rfl
  have hfin := h11 F Y (PP.map NP) obs hobs est hest
  have e1 := key TP wP RP h6 PP ξP HP xP uP NP hpP hsP hNP hiP (cutBudget a TP wP id RP)
  have e2 := key TM wM RM h7 PM ξM HM xM uM NM hpM hsM hNM hiM (cutBudget a TM wM id RM)
  rw [← hlawN] at e2
  rw [e1, e2]
  exact hfin

/-- **The hypotheses can be met.** For every population of the class there is a probability space that carries
independent Gaussian flow shocks and fundamental news, independent of each other, and a stationary equilibrium
process driven by them. -/
theorem equilibrium_process_exists {ι : Type*} {a t c θ b μ f δ₁ ν M U m : ℝ} {s : Finset ι} {w r : ι → ℝ} {D R : ℝ}
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hb : 0 ≤ b) (hμ : 0 < μ) (hf : a+t < f) (hfμ : b+μ ≤ f) (hM : 0 < M)
    (hm : 0 < m) (hcl : CutClass a t c θ b f δ₁ ν M U m s w r D R) (q qF : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ news H x : ℤ → Ω → ℝ)
      (u : ι → ℤ → Ω → ℝ), GaussianShocks P ξ q ∧ GaussianShocks P news qF ∧
        IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P ∧
        StationaryPath P s w r a (dealerImpact a t c D) D ξ H x u := by
  have hD := hcl.root_mem
  have hb1 : b < 1 := by linarith [hD.1, hD.2]
  have hD0 : 0 < D := by linarith [hD.1]
  have hU0 : 0 ≤ U := hM.le.trans (hcl.mass_low.trans hcl.mass_high)
  have hk : 0 < dealerImpact a t c D := mul_pos hD0
    (div_pos hc (ht.trans_le (dealer_den_band a t f D ha ht hf hD).1))
  have hDr : ∀ i ∈ s, D-r i ≠ 0 := fun i hi => by
    have := (hcl.memory i hi).2; have := hD.1; intro h; linarith
  have hst := stableTaps_of_class s w r a t c b μ f U m D ha ht hc hb hb1 hμ hf hfμ hU0 hm hD hcl.mass_high hcl.weight
    hcl.memory hcl.budget (causalInverse (populationTap s w r D a (dealerImpact a t c D)))
    (Paper1Revision38.causalInverse_zero _) (causalInverse_step _)
  let P₁ : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ => gaussianReal 0 q)
  let P₂ : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ => gaussianReal 0 qF)
  let P := P₁.prod P₂
  let ξ : ℤ → (ℤ → ℝ) × (ℤ → ℝ) → ℝ := fun t ω => ω.1 t
  let news : ℤ → (ℤ → ℝ) × (ℤ → ℝ) → ℝ := fun t ω => ω.2 t
  have m1 : MeasurePreserving (Prod.fst : (ℤ → ℝ) × (ℤ → ℝ) → ℤ → ℝ) P P₁ := measurePreserving_fst
  have m2 : MeasurePreserving (Prod.snd : (ℤ → ℝ) × (ℤ → ℝ) → ℤ → ℝ) P P₂ := measurePreserving_snd
  have l1 (t : ℤ) : P.map (ξ t) = gaussianReal 0 q := by
    change P.map ((fun ω : ℤ → ℝ => ω t) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_apply t) measurable_fst, m1.map_eq]
    exact Measure.infinitePi_map_eval _ t
  have l2 (t : ℤ) : P.map (news t) = gaussianReal 0 qF := by
    change P.map ((fun ω : ℤ → ℝ => ω t) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply t) measurable_snd, m2.map_eq]
    exact Measure.infinitePi_map_eval _ t
  have g1 : GaussianShocks P ξ q := by
    refine ⟨fun t => ⟨by fun_prop, l1 t⟩, ?_⟩
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    simp only [l1]
    exact m1.map_eq
  have g2 : GaussianShocks P news qF := by
    refine ⟨fun t => ⟨by fun_prop, l2 t⟩, ?_⟩
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    simp only [l2]
    exact m2.map_eq
  have hcross : IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P := indepFun_prod measurable_id measurable_id
  obtain ⟨H, x, u, hpath⟩ := stationaryPath_exists P s w r a (dealerImpact a t c D) D b m ξ (shock_memLp g1.law) _
    (shock_norm g1.law) hcl.root hk.ne' hD0.ne' hDr hb1 hcl.memory hst
  exact ⟨_, _, P, inferInstance, ξ, news, H, x, u, g1, g2, hcross, hpath⟩

end Paper1Revision84
