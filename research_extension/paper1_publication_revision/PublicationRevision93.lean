import PublicationRevision40d
import PublicationRevision92

/-!
# Paper 1, Revision 93: the passive upper bounds for a general population

Populations are finite positive Borel measures `M` on `[0, b]`, `b < 1` (Revision 92).

* `main_6_2_measure`: the displayed bounds of Main Theorem 6.2 and its part (i), on one record of any stationary
  solution of the loop at fixed impact driven by `M`.
* `error_rate_gaussian_measure`, `error_rate_on_equilibrium_measure`: Theorem 7.3(iv) under the law of the record and on
  the record of any stationary equilibrium process of `M`.
* `post_cut_root_largest`: the slope condition makes the post-cut root the principal one. `post_cut_budget_measure`:
  the formula of Theorem 7.3(i) for the post-cut budget of `M`.
* `lowImpact`, `lowImpact_eq_dealerImpact`: the impact `κ_-(D)` as printed.
* `main_7_3_iv_measure`: Main Theorem 7.3(iv) in the printed primitives.

The constants are chosen before the population; they do not depend on it.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision93

universe v

open Paper1Revision27 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34 Paper1Revision82
  Paper1Revision83 Paper1Revision84 Paper1Revision92
open Paper1Revision40 (kernelTap passiveAR passiveThetaFit errorCutFromRecord uniform_finite_population_error_rate
  full_cut_error_budget)
open Paper1Revision38 (causalInverse causalInverse_zero)

/-! ## Main Theorem 6.2 -/

/-- **Main Theorem 6.2 for a general population: the displayed bounds and part (i).** Known `a ≥ 0` and `κ > 0`; a
population `M`, any finite positive Borel measure on `[0, r̄]` with total weight at most `W̄` and budget
`S = a + κ ∑ k_j ≤ 1 - m`; one record `x_{1-L}, …, x_T` of a stationary solution of the loop driven by independent
`N(0, σ)` news, `σ` the variance. `κ k̂` is the vector of least-squares coefficients of `x_t - a x_{t-1}` on `L` lags
and `Ŝ = a + κ ∑ k̂_j`.

If `T ≥ 128 L²/(m⁴ β)`, then outside an event of probability at most `2β`
`‖k̂ - (k_0, …, k_{L-1})‖ ≤ (8√L/κ)(2√2/(m²√(Tβ)) + ρ_L/m²)`, `ρ_L = κ W̄ r̄^L/(1 - r̄)`, and
`|Ŝ - S| ≤ κ √L ‖k̂ - (k_0, …, k_{L-1})‖ + ρ_L`.

Part (i): if moreover `r̄ > 0`, `L ≥ (2/ℓ) log(2(2C₁/ℓ + C₂)/ε)`, `ℓ = log(1/r̄)`, `C₁ = 8κW̄/((1-r̄)m²)`,
`C₂ = κW̄/(1-r̄)`, and `T ≥ 2048 L²/(m⁴ β ε²)`, then `|Ŝ - S| ≤ ε` outside an event of probability at most `2β`.

Neither the number of groups nor the spacing of their memory rates nor `σ` enters. -/
theorem main_6_2_measure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a κ m rbar Wbar β : ℝ) (σ : ℝ≥0) (T L : ℕ) (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 ≤ rbar)
    (hrbar : rbar < 1) (hσ : 0 < σ) (hβ : 0 < β) (hL : 0 < L) (hT : 128*(L:ℝ)^2/(m^4*β) ≤ T)
    (M : Measure ℝ) (hM : PassiveClass a κ rbar Wbar m M)
    {e x : ℤ → Ω → ℝ} {y : ℝ → ℤ → Lp ℝ 2 P} (h : MeasureStationaryLoop P M a κ e x y) (he : GaussianShocks P e σ)
    (offset : ℤ) :
    let ρL := κ*Wbar*rbar^L/(1-rbar)
    let S := a+κ*stieltjes M 1
    let k : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 (fun j => moment M j.val)
    let khat := fun z : EuclideanSpace ℝ (Fin (T+L)) => κ⁻¹ • passiveThetaFit (T+L) L hL a z
    let Shat := fun z : EuclideanSpace ℝ (Fin (T+L)) => a+κ*∑ j, khat z j
    P.real {ω | ¬ (‖khat (errorRecord x (T+L) offset ω)-k‖ ≤
        8*Real.sqrt L/κ*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β))+ρL/m^2) ∧
      |Shat (errorRecord x (T+L) offset ω)-S| ≤
        κ*Real.sqrt L*‖khat (errorRecord x (T+L) offset ω)-k‖+ρL)} ≤ 2*β ∧
    ∀ ε : ℝ, 0 < ε → 0 < rbar →
      2/Real.log (1/rbar)*Real.log (2*(2*(8*κ*Wbar/((1-rbar)*m^2))/Real.log (1/rbar)+κ*Wbar/(1-rbar))/ε) ≤ L →
      2048*(L:ℝ)^2/(m^4*β*ε^2) ≤ T →
      P.real {ω | ¬ |Shat (errorRecord x (T+L) offset ω)-S| ≤ ε} ≤ 2*β := by
  intro ρL S k khat Shat
  have := hM.population.finite
  have hW : 0 ≤ Wbar := measureReal_nonneg.trans hM.mass
  have hL0 : (0:ℝ) < L := Nat.cast_pos.mpr hL
  have hT0 : 0 < T := by
    have : (0:ℝ) < T := lt_of_lt_of_le (by positivity) hT
    exact_mod_cast this
  have hLn : L < T+L := by omega
  have hTL : T+L-L = T := by omega
  have hσr : (0:ℝ) < σ := hσ
  have hlaw := loop_record_law_measure ha hκ.le hrbar0 hrbar hW hm hM h hσ he (T+L) offset
  have hmeas := errorRecord_aemeasurable_of_memLp h.memx (T+L) offset
  have hShat (z : EuclideanSpace ℝ (Fin (T+L))) : Shat z = a+∑ j, passiveThetaFit (T+L) L hL a z j := by
    simp only [Shat, khat, PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
  constructor
  · refine record_bound hmeas hlaw {z | ¬ (‖khat z-k‖ ≤
        8*Real.sqrt L/κ*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β))+ρL/m^2) ∧
      |Shat z-S| ≤ κ*Real.sqrt L*‖khat z-k‖+ρL)} (2*β) ?_
    refine passive_transfer ha hκ.le hrbar0 hrbar hW hm hM hσr (T+L) L _ (2*β) fun ι s w r hw hr hWs hS1 hk => ?_
    have hfin := Paper1Revision40.passive_record_rate s w r a κ m rbar Wbar σ β (T+L) L ha hκ hm hrbar0 hrbar hσr hβ hw
      hr hWs (by rw [hS1]; exact hM.budget) hL hLn (by rw [hTL]; exact hT) (causalInverse (passiveAR s w r a κ))
      (causalInverse_zero _) (causalInverse_step _)
    have hkk : (WithLp.toLp 2 (fun j : Fin L => kernelTap s w r j.val) : EuclideanSpace ℝ (Fin L)) = k :=
      congrArg (WithLp.toLp 2) (funext fun j => hk j.val j.isLt)
    simp only [hkk, hS1, hTL] at hfin
    simp only [hShat]
    exact hfin
  · intro ε hε hr0 hdepth hTε
    refine record_bound hmeas hlaw {z | ¬ |Shat z-S| ≤ ε} (2*β) ?_
    refine passive_transfer ha hκ.le hrbar0 hrbar hW hm hM hσr (T+L) L _ (2*β) fun ι s w r hw hr hWs hS1 _ => ?_
    have hfin := Paper1Revision40d.passive_budget_record_length s w r a κ m rbar Wbar σ β ε (T+L) L ha hκ hm hr0 hrbar
      hσr hβ hε hw hr hWs (by rw [hS1]; exact hM.budget) hL hLn (by
        refine le_trans (le_of_eq ?_) hdepth
        rw [div_div_eq_mul_div, mul_comm _ (2:ℝ)]; ring) (by rw [hTL]; exact hT) (by rw [hTL]; exact hTε)
      (causalInverse (passiveAR s w r a κ)) (causalInverse_zero _) (causalInverse_step _)
    simp only [hS1] at hfin
    simp only [hShat]
    exact hfin

/-! ## Main Theorem 7.3(iv) -/

/-- Theorem 7.3(iv) under the law of the record, for a general population and any innovation variance. -/
theorem error_rate_gaussian_measure (a t c θ b μ f δ₁ ν Wlo Whi m β : ℝ)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (hν : 0 < ν)
    (hW : 0 < Wlo) (hWW : Wlo ≤ Whi) (hm : 0 < m) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ J > 0, ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder b n,
      ∀ (M : Measure ℝ) (D R σ : ℝ), 0 < σ → MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R →
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (innovationCovariance
        (causalInverse (measureTap M D a (dealerImpact a t c D))) σ))).real
        {z | ¬ ∃ est, errorCutFromRecord n (fitOrder b n) hl z a θ f (dealerImpact a t c) = some est ∧
          |est-measureCutBudget a M R| ≤
            J*Real.log n*(n:ℝ)^(-(Real.log ((b+μ)/b)/Real.log (1/b))/2)} ≤ β := by
  have hb1 : b < 1 := by linarith
  have hWhi : 0 ≤ Whi := hW.le.trans hWW
  rcases hθ.eq_or_lt with rfl | hθ'
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with n hn
    refine ⟨(fit_order_bounds b n hb hb1 hn).1, fun M D R σ hσ hcl => ?_⟩
    refine cutClass_error_transfer ha ht hc le_rfl hb.le hb1 hμ hf hfμ hν hWhi hm hcl hσ n _ β
      fun ι s w r hfin hbud => ?_
    have ht0 := (full_cut_target s w r a t c b μ Wlo R (by linarith) hμ hW hfin.mass_low hfin.weight hfin.memory
      hfin.cut).2
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    convert hβ.le using 1
    rw [show {z : EuclideanSpace ℝ (Fin n) | _} = ∅ from ?_, measureReal_empty]
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    refine hy ⟨a, full_cut_error_budget _ _ _ _ _ _ _, ?_⟩
    rw [← hbud]
    unfold cutBudget
    rw [ht0, sub_self, abs_zero]; positivity
  · obtain ⟨J, hJ, hev⟩ := uniform_finite_population_error_rate.{0} a t c θ b μ f δ₁ (ν/2) Wlo Whi m β
      ha ht hc hθ' hb hf1 hf hfμ hμ hδ₁ (half_pos hν) hW hWW hm hβ hβ1
    refine ⟨J, hJ, hev.mono fun n hn => ?_⟩
    obtain ⟨hl, hn⟩ := hn
    refine ⟨hl, fun M D R σ hσ hcl => ?_⟩
    refine cutClass_error_transfer ha ht hc hθ hb.le hb1 hμ hf hfμ hν hWhi hm hcl hσ n _ β
      fun ι s w r hfin hbud => ?_
    rw [← hbud]
    exact hn s w r D R σ _ hσ hfin.root_mem hfin.cut_mem hfin.left hfin.mass_low hfin.mass_high hfin.weight
      hfin.memory hfin.root hfin.cut hfin.slope (causalInverse_zero _) (causalInverse_step _) hfin.budget

/-- Theorem 7.3(iv) on the pricing-error record of the equilibrium process, for a general population and `θ ≥ 0`. -/
theorem error_rate_on_equilibrium_measure (a t c θ b μ f δ₁ ν Wlo Whi m β : ℝ) (q : ℝ≥0)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (hν : 0 < ν)
    (hW : 0 < Wlo) (hWW : Wlo ≤ Whi) (hm : 0 < m) (hq : 0 < q) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ J > 0, ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder b n,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (M : Measure ℝ) (D R : ℝ)
        (ξ H x : ℤ → Ω → ℝ) (u : ℝ → ℤ → Lp ℝ 2 P) (offset : ℤ),
      MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R →
      MeasureStationaryPath P M a (dealerImpact a t c D) D ξ H x u → GaussianShocks P ξ q →
      P.real {ω | ¬ ∃ est, errorCutFromRecord n (fitOrder b n) hl (errorRecord x n offset ω) a θ f
          (dealerImpact a t c) = some est ∧
        |est-measureCutBudget a M R| ≤
          J*Real.log n*(n:ℝ)^(-(Real.log ((b+μ)/b)/Real.log (1/b))/2)} ≤ β := by
  have hb1 : b < 1 := by linarith
  obtain ⟨J, hJ, hev⟩ := error_rate_gaussian_measure a t c θ b μ f δ₁ ν Wlo Whi m β ha ht hc hθ hb hf1 hf hfμ hμ hδ₁
    hν hW hWW hm hβ hβ1
  refine ⟨J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hl, hn⟩ := hn
  refine ⟨hl, ?_⟩
  intro Ω _ P _ M D R ξ H x u offset hcl hpath hξ
  have hlaw := (errorRecord_law_measure ha ht hc hb.le hb1 hμ hf hfμ hm hcl hpath hq hξ n offset).1
  have hD0 : 0 < D := by linarith [hcl.root_mem.1]
  have hk := (dealerImpact_bounds ha ht hc hf hcl.root_mem).1
  have hqr : (0:ℝ) < q := hq
  exact record_bound (errorRecord_aemeasurable_of_memLp hpath.memx n offset) hlaw _ β
    (hn M D R _ (by positivity) hcl)

/-! ## The post-cut root and the post-cut budget -/

/-- The slope condition of the class makes the post-cut root the largest root in `[f, 1]`: the principal one. -/
theorem post_cut_root_largest {a t c θ b μ f δ₁ ν Wlo Whi m D R : ℝ} {M : Measure ℝ} (ha : 0 ≤ a) (ht : 0 < t)
    (hf : a+t < f) (hμ : 0 < μ) (hfμ : b+μ ≤ f) (hδ₁ : 0 < δ₁) (hν : 0 < ν)
    (hcl : MeasureCutClass a t c θ b f δ₁ ν Wlo Whi m M D R) (y : ℝ) (hy1 : y ≤ 1)
    (hy : y-1+θ*dealerImpact a t c y*stieltjes M y = 0) : y ≤ R := by
  by_contra hlt
  rw [not_le] at hlt
  have hd (x : ℝ) (hx : x ∈ Icc (R-δ₁) 1) :
      DifferentiableAt ℝ (fun x => x-1+θ*dealerImpact a t c x*stieltjes M x) x := by
    have hxf : x ∈ Icc f 1 := ⟨hcl.left.trans hx.1, hx.2⟩
    have h1 := dealerImpact_differentiableAt (c := c) ha ht hf hxf
    have h2 := (stieltjes_hasDerivAt hcl.population (by linarith [hxf.1] : b < x)).differentiableAt
    exact (differentiableAt_id.sub_const 1).add ((h1.const_mul θ).mul h2)
  have hsec := residual_secant_of_derivative _ (R-δ₁) 1 ν (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableWithinAt) hcl.slope R ⟨by linarith, hcl.cut_mem.2⟩ y
    ⟨by linarith, hy1⟩ hlt.le
  simp only [hcl.cut, hy] at hsec
  nlinarith

/-- **Theorem 7.3(i) for a general population.** At a root `R` of `F(·; θ)` the budget of the reduced form of the
population `θ M`, `a/R + (κ(R)/R) θ ∫ (R - a)/((R - r)(1 - r)) dM(r)`, is `1 - (1 - a/R) S_M(1)/S_M(R)`; `k` is the
impact at `R`. -/
theorem post_cut_budget_measure {a k θ b R : ℝ} {M : Measure ℝ} (hM : Population b M) (hb1 : b < 1) (hR0 : 0 < R)
    (hR : b < R) (hRa : a ≤ R) (hS1 : 0 < stieltjes M 1) (hS : 0 < stieltjes M R)
    (hroot : R-1+θ*k*stieltjes M R = 0) :
    a/R+(k/R)*(θ*stieltjes (tilt M R a) 1) = measureCutBudget a M R := by
  unfold measureCutBudget priceCutBudget
  by_cases h1 : R = 1
  · subst h1
    have hk : θ*k = 0 := by
      have : θ*k*stieltjes M 1 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hS1.ne'
    rw [show k/1*(θ*stieltjes (tilt M 1 a) 1) = θ*k*stieltjes (tilt M 1 a) 1 by ring, hk, div_self hS1.ne']
    ring
  have hne : 1-R ≠ 0 := fun h => h1 (by linarith)
  have hT : stieltjes (tilt M R a) 1 = (R-a)/(1-R)*(stieltjes M R-stieltjes M 1) := by
    unfold stieltjes
    rw [integral_tilt hM hR hRa, ← integral_sub (hM.integrable (continuousOn_kernel b R hR))
      (hM.integrable (continuousOn_kernel b 1 hb1)), ← integral_const_mul]
    refine hM.integral_congr fun r hr => ?_
    have e1 : R-r ≠ 0 := by have := hr.2; intro h; linarith
    have e2 : 1-r ≠ 0 := by have := hr.2; intro h; linarith
    field_simp
    ring
  have hk : θ*k = (1-R)/stieltjes M R := by rw [eq_div_iff hS.ne']; linarith
  rw [hT, show k/R*(θ*((R-a)/(1-R)*(stieltjes M R-stieltjes M 1))) =
    θ*k*((R-a)/(R*(1-R))*(stieltjes M R-stieltjes M 1)) by field_simp, hk]
  field_simp
  ring

/-! ## The printed primitives -/

/-- The low-impact dealer root at a given `D`, as printed above equation (7.1):
`κ_-(D) = D {(D - a) - √((D - a)² - 4 A² σ_F² σ_ξ²)}/(2 A σ_ξ²)`. -/
noncomputable def lowImpact (a A sF sX D : ℝ) : ℝ :=
  D*((D-a)-Real.sqrt ((D-a)^2-4*A^2*sF^2*sX^2))/(2*A*sX^2)

/-- For `D ≥ D_min = a + 2 A σ_F σ_ξ` the printed impact is the function `dealerImpact` with `t = 2 A σ_F σ_ξ` and
`c = 2 A σ_F²`. -/
theorem lowImpact_eq_dealerImpact (a A sF sX D : ℝ) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX)
    (hD : a+2*A*sF*sX ≤ D) :
    lowImpact a A sF sX D = dealerImpact a (2*A*sF*sX) (2*A*sF^2) D := by
  have ht : 0 < 2*A*sF*sX := by positivity
  have h1 := dealer_impact_rationalization (D-a) (2*A*sF*sX) ht (by linarith)
  have h2 : (2*A*sF*sX)^2 = 4*A^2*sF^2*sX^2 := by ring
  have hden : 0 < (D-a)+Real.sqrt ((D-a)^2-(2*A*sF*sX)^2) :=
    add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  unfold lowImpact dealerImpact dealerDen
  rw [← h2, h1]
  field_simp

/-- **The class of Theorem 7.3(iv) in the printed primitives.** `M` is a finite positive Borel measure on `[0, r̄]` with
total weight in `[W_min, W̄]`; `D` is a root of `F(·; 1)` with `D ≥ max(D_min, r̄) + μ`; `R = D_θ` is a root of
`F(·; θ)`, `F(y; θ) = y - 1 + θ κ_-(y) S_M(y)`, with `∂_D F(·; θ) ≥ ν` on `[D_θ - δ₁, 1]` (so it is the largest one) and
`D_θ - δ₁ ≥ max(D_min, r̄) + μ`; the effective budget is at most `1 - m`. -/
def PrintedClass (a A sF sX θ b μ δ₁ ν Wlo Whi m : ℝ) (M : Measure ℝ) (D R : ℝ) : Prop :=
  MeasureCutClass a (2*A*sF*sX) (2*A*sF^2) θ b (max (a+2*A*sF*sX) b+μ) δ₁ ν Wlo Whi m M D R

/-- The printed class in terms of `κ_-` and `F`. -/
theorem printedClass_iff (a A sF sX θ b μ δ₁ ν Wlo Whi m : ℝ) (M : Measure ℝ) (D R : ℝ) (hA : 0 < A) (hsF : 0 < sF)
    (hsX : 0 < sX) (hμ : 0 < μ) :
    let F := fun (θ y : ℝ) => y-1+θ*lowImpact a A sF sX y*stieltjes M y
    let f := max (a+2*A*sF*sX) b+μ
    PrintedClass a A sF sX θ b μ δ₁ ν Wlo Whi m M D R ↔
      IsFiniteMeasure M ∧ M (Icc 0 b)ᶜ = 0 ∧ M.real univ ∈ Icc Wlo Whi ∧ D ∈ Icc f 1 ∧ F 1 D = 0 ∧
      R ∈ Icc f 1 ∧ f ≤ R-δ₁ ∧ F θ R = 0 ∧ (∀ z ∈ Ioo (R-δ₁) 1, ν ≤ deriv (F θ) z) ∧
      a/D+(lowImpact a A sF sX D/D)*stieltjes (tilt M D a) 1 ≤ 1-m := by
  intro F f
  have hf : a+2*A*sF*sX < f := by have := le_max_left (a+2*A*sF*sX) b; simp only [f]; linarith
  have hI (y : ℝ) (hy : f ≤ y) : lowImpact a A sF sX y = dealerImpact a (2*A*sF*sX) (2*A*sF^2) y :=
    lowImpact_eq_dealerImpact a A sF sX y hA hsF hsX (hf.le.trans hy)
  have hder (z : ℝ) (hR : f ≤ R-δ₁) (hz : z ∈ Ioo (R-δ₁) 1) : deriv (F θ) z =
      deriv (fun x => x-1+θ*dealerImpact a (2*A*sF*sX) (2*A*sF^2) x*stieltjes M x) z := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [lt_mem_nhds (hR.trans_lt hz.1)] with y hy
    simp only [F, hI y hy.le]
  constructor
  · intro h
    refine ⟨h.population.finite, h.population.support, ⟨h.mass_low, h.mass_high⟩, h.root_mem, ?_, h.cut_mem, h.left,
      ?_, fun z hz => ?_, ?_⟩
    · simp only [F, hI D h.root_mem.1, one_mul]; exact h.root
    · simp only [F, hI R h.cut_mem.1]; exact h.cut
    · rw [hder z h.left hz]; exact h.slope z (by rw [interior_Icc]; exact hz)
    · rw [hI D h.root_mem.1]; exact h.budget
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨⟨h1, h2⟩, h4, h6, h7, h3.1, h3.2, ?_, ?_, fun z hz => ?_, ?_⟩
    · simp only [F, hI D h4.1, one_mul] at h5; exact h5
    · simp only [F, hI R h6.1] at h8; exact h8
    · rw [interior_Icc] at hz; rw [← hder z h7 hz]; exact h9 z hz
    · rw [hI D h4.1] at h10; exact h10

/-- **Main Theorem 7.3(iv) for a general population.** Fix the dealer primitives `a ≥ 0`, `A, σ_F, σ_ξ > 0`, the cap
`r̄ ∈ (0, 1)`, the cut `θ`, the margins and the level `β ∈ (0, 1/2)`. There are a constant `C` and a record length from
which on the following holds for every finite positive Borel measure `M` on `[0, r̄]` in the class: for one record
`x_1, …, x_T` of the pricing error of any stationary equilibrium process of `M` with independent `N(0, σ_ξ²)` flow
shocks, the estimate of the post-cut budget is within `C (log T) T^(-γ/2)` of `S*_θ`,
`γ = log((r̄ + μ)/r̄)/log(1/r̄)`, outside an event of probability at most `2β`. The first autoregressive coefficient is
`1 + a - D`. A record on which the estimator is undefined (no positive definite Gram matrix or no root) counts as a
failure. -/
theorem main_7_3_iv_measure (a A θ b μ δ₁ ν Wlo Whi m β : ℝ) (sF sX : ℝ≥0)
    (ha : 0 ≤ a) (hA : 0 < A) (hsF : 0 < sF) (hsX : 0 < sX) (hθ : 0 ≤ θ) (hb : b ∈ Ioo (0:ℝ) 1)
    (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hW : 0 < Wlo) (hm : 0 < m) (hβ : β ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C > 0, ∃ T₀ : ℕ, ∀ T ≥ T₀, ∃ hl : 0 < fitOrder b T,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (M : Measure ℝ) (D Dθ : ℝ)
        (ξ H x : ℤ → Ω → ℝ) (u : ℝ → ℤ → Lp ℝ 2 P),
      PrintedClass a A sF sX θ b μ δ₁ ν Wlo Whi m M D Dθ →
      MeasureStationaryPath P M a (lowImpact a A sF sX D) D ξ H x u → GaussianShocks P ξ (sX^2) →
      measureTap M D a (lowImpact a A sF sX D) 0 = 1+a-D ∧
      P.real {ω | ¬ ∃ est, errorCutFromRecord T (fitOrder b T) hl (errorRecord x T 1 ω) a θ
          (max (a+2*A*sF*sX) b+μ) (dealerImpact a (2*A*sF*sX) (2*A*sF^2)) = some est ∧
        |est-measureCutBudget a M Dθ| ≤
          C*Real.log T*(T:ℝ)^(-(Real.log ((b+μ)/b)/Real.log (1/b))/2)} ≤ 2*β := by
  have hsFr : (0:ℝ) < sF := hsF
  have hsXr : (0:ℝ) < sX := hsX
  have hf : a+2*A*sF*sX < max (a+2*A*sF*sX) b+μ := by have := le_max_left (a+2*A*sF*sX) b; linarith
  have hfμ : b+μ ≤ max (a+2*A*sF*sX) b+μ := by have := le_max_right (a+2*A*sF*sX) b; linarith
  by_cases hne : max (a+2*A*sF*sX) b+μ < 1 ∧ Wlo ≤ Whi
  · obtain ⟨C, hC, hev⟩ := error_rate_on_equilibrium_measure.{v} a (2*A*sF*sX) (2*A*sF^2) θ b μ _ δ₁ ν Wlo Whi m (2*β)
      (sX^2) ha (by positivity) (by positivity) hθ hb.1 hne.1 hf hfμ hμ hδ₁ hν hW hne.2 hm (by positivity)
      (by linarith [hβ.1]) (by linarith [hβ.2])
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    refine ⟨C, hC, T₀, fun T hT => ?_⟩
    obtain ⟨hl, h⟩ := hT₀ T hT
    refine ⟨hl, ?_⟩
    intro Ω _ P _ M D Dθ ξ H x u hcl hpath hξ
    have hI : lowImpact a A sF sX D = dealerImpact a (2*A*sF*sX) (2*A*sF^2) D :=
      lowImpact_eq_dealerImpact a A sF sX D hA hsFr hsXr (hf.le.trans hcl.root_mem.1)
    rw [hI] at hpath ⊢
    refine ⟨measureTap_zero hcl.population hb.1.le (by linarith [hcl.root_mem.1]) ?_ hcl.root,
      h P M D Dθ ξ H x u 1 hcl hpath hξ⟩
    have : (0:ℝ) < 2*A*sF*sX := by positivity
    linarith [hcl.root_mem.1]
  · refine ⟨1, one_pos, 2, fun T hT => ⟨(fit_order_bounds b T hb.1 hb.2 (by omega)).1, ?_⟩⟩
    intro Ω _ P _ M D Dθ ξ H x u hcl
    exact absurd ⟨lt_of_le_of_lt hcl.left (by linarith [hcl.cut_mem.2]), hcl.mass_low.trans hcl.mass_high⟩ hne

end Paper1Revision93
