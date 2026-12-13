import PublicationRevision95b10
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Paper 1, Revision 95b11: a central limit theorem for sums `∑ X_t ε_t` with `X` a filter of independent shocks

`X` is a process of the class `Lin` (Revision 95b10) driven by shocks `ξ`; the reporting errors `ε` are independent,
identically distributed, centered, with a finite second moment, and the whole sequence `ε` is independent of the whole
sequence `ξ`.

* `cond_charFun`: given the path of `X`, the characteristic function of the sum is the product of those of the errors;
  after averaging, `E exp(i ∑ X_t ε_t) = E ∏ φ(X_t)`.
* `charFun_bound`: the second-order expansion of `φ` with an explicit remainder (the Lindeberg truncation).
* `clt_scalar`: `E exp(i T^{-1/2} ∑_{t < T} X_t ε_t) → exp(-σ² E X_0²/2)`.
* `erg_noise`: time averages of `X_t ε_{t+k}` tend to zero in `L¹`.
-/

open Set Filter MeasureTheory ProbabilityTheory Complex
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section Tools

theorem exp_diff (a b : ℝ) : ‖cexp (a*I)-cexp (b*I)‖ ≤ |a-b| := by
  have e : cexp (a*I)-cexp (b*I) = cexp (b*I)*(cexp (I*((a-b:ℝ):ℂ))-1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem prod_diff {ι : Type*} (s : Finset ι) (a b : ι → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i-∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i-b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e : a j*∏ i ∈ s, a i-b j*∏ i ∈ s, b i = (a j-b j)*∏ i ∈ s, a i+b j*(∏ i ∈ s, a i-∏ i ∈ s, b i) := by ring
    have h1 : ‖∏ i ∈ s, a i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => ha i
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h1
    · rw [norm_mul]
      calc ‖b j‖*‖∏ i ∈ s, a i-∏ i ∈ s, b i‖ ≤ 1*‖∏ i ∈ s, a i-∏ i ∈ s, b i‖ :=
            mul_le_mul_of_nonneg_right (hb j) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact ih

/-- `|exp(-u) - exp(-w)| ≤ |u - w|` for `u, w ≥ 0`. -/
theorem exp_neg_diff {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) : |Real.exp (-u)-Real.exp (-w)| ≤ |u-w| := by
  have key {u w : ℝ} (hu : 0 ≤ u) (huw : u ≤ w) : |Real.exp (-u)-Real.exp (-w)| ≤ |u-w| := by
    have h1 : Real.exp (-w) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have h2 : Real.exp (-w) = Real.exp (-u)*Real.exp (-(w-u)) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : 1-(w-u) ≤ Real.exp (-(w-u)) := by have := Real.add_one_le_exp (-(w-u)); linarith
    have h4 : Real.exp (-u) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have h5 := Real.exp_pos (-u)
    rw [h2]
    nlinarith
  rcases le_total u w with h | h
  · exact key hu h
  · rw [abs_sub_comm, abs_sub_comm u]; exact key hw h

end Tools

section CharFun

variable {ε : ℤ → Ω → ℝ} {σ2 : ℝ}

/-- The characteristic function of one reporting error. -/
noncomputable def phi (P : Measure Ω) (ε : ℤ → Ω → ℝ) (t : ℝ) : ℂ := charFun (P.map (ε 0)) t

omit [IsProbabilityMeasure P] in
theorem phi_eq (hε : Shocks P ε σ2) (t : ℝ) : phi P ε t = ∫ ω, cexp ((t*ε 0 ω:ℝ)*I) ∂P := by
  unfold phi
  rw [charFun_apply_real, integral_map (hε.meas 0).aemeasurable (by fun_prop)]
  simp

theorem phi_norm (t : ℝ) : ‖phi P ε t‖ ≤ 1 := by
  have : IsProbabilityMeasure (P.map (ε 0)) := inferInstance
  exact norm_charFun_le_one t

theorem phi_continuous : Continuous (phi P ε) := by
  have : IsProbabilityMeasure (P.map (ε 0)) := inferInstance
  exact continuous_charFun

theorem phi_lip (hε : Shocks P ε σ2) (a b : ℝ) : ‖phi P ε a-phi P ε b‖ ≤ |a-b| * ∫ ω, |ε 0 ω| ∂P := by
  have hi (t : ℝ) : Integrable (fun ω => cexp ((t*ε 0 ω:ℝ)*I)) P := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => ?_)
    · have := hε.meas 0
      fun_prop
    · rw [Complex.norm_exp_ofReal_mul_I]
  have h1 := (hε.mem.integrable one_le_two).abs
  rw [phi_eq hε, phi_eq hε, ← integral_sub (hi a) (hi b), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (h1.const_mul _) (ae_of_all _ fun ω => ?_)
  refine (exp_diff _ _).trans (le_of_eq ?_)
  rw [← sub_mul, abs_mul]

/-- **Second-order expansion with a truncated remainder.** For every `η > 0` there is `ρ > 0` with
`|φ(t) - exp(-σ² t²/2)| ≤ η t² + (2/ρ²) t² 1{|t| > ρ}` for all `t`. -/
theorem charFun_bound (hε : Shocks P ε σ2) (η : ℝ) (hη : 0 < η) :
    ∃ ρ > 0, ∀ t : ℝ, ‖phi P ε t-((Real.exp (-(σ2*t^2/2)):ℝ):ℂ)‖ ≤
    η*t^2+2/ρ^2*{t : ℝ | ρ < |t|}.indicator (fun t => t^2) t := by
  have hv := hε.var_nonneg
  have hm := (hε.meas 0).aemeasurable (μ := P)
  have hprob : IsProbabilityMeasure (P.map (ε 0)) := inferInstance
  have hid : MemLp id 2 (P.map (ε 0)) := (memLp_map_measure_iff (by fun_prop) hm).mpr hε.mem
  have htay : (fun t : ℝ => phi P ε t-(1-(σ2:ℂ)*t^2/2)) =o[𝓝 0] fun t : ℝ => t^2 := by
    have e : ∀ t : ℝ, (1-(σ2:ℂ)*t^2/2) = taylorWithinEval (charFun (P.map (ε 0))) 2 univ 0 t := fun t => by
      rw [taylorWithinEval_charFun_two_zero hm hid, hε.mean]
      have : ∫ ω, ((ε 0)^2) ω ∂P = σ2 := hε.var
      rw [this]; simp
    simp only [e]
    have := taylor_isLittleO_univ (contDiff_charFun (n := 2) hid) (x₀ := (0:ℝ))
    simpa [phi] using this
  have h1 := (Asymptotics.isLittleO_iff.mp htay) (show 0 < η/2 by positivity)
  obtain ⟨ρ₁, hρ₁, hb⟩ := Metric.eventually_nhds_iff.mp h1
  set ρ : ℝ := min (ρ₁/2) (min (1/(σ2+1)) (η/(σ2^2+1))) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨ρ, hρ0, fun t => ?_⟩
  by_cases ht : ρ < |t|
  · rw [indicator_of_mem (by simpa using ht)]
    have h2 : ‖phi P ε t-((Real.exp (-(σ2*t^2/2)):ℝ):ℂ)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have h3 : ‖((Real.exp (-(σ2*t^2/2)):ℝ):ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have : 0 ≤ σ2*t^2/2 := by positivity
        linarith
      linarith [phi_norm (P := P) (ε := ε) t]
    have h4 : 1 ≤ t^2/ρ^2 := by
      rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs t]; exact pow_le_pow_left₀ hρ0.le ht.le 2
    have h5 : 2/ρ^2*t^2 = 2*(t^2/ρ^2) := by ring
    have h6 : 0 ≤ η*t^2 := by positivity
    rw [h5]; linarith
  · rw [indicator_of_notMem (by simpa using ht), mul_zero, add_zero]
    rw [not_lt] at ht
    have hb1 := hb (y := t) (by
      rw [Real.dist_eq, sub_zero]
      exact ht.trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
    rw [Real.norm_of_nonneg (sq_nonneg t)] at hb1
    set x : ℝ := σ2*t^2/2 with hx
    have hx0 : 0 ≤ x := by positivity
    have ht1 : |t| ≤ 1 := ht.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by
      rw [div_le_one (by positivity)]; linarith)))
    have ht2 : t^2 ≤ |t| := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    have hx1 : x ≤ 1 := by
      have h3 : |t| ≤ 1/(σ2+1) := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [le_div_iff₀ (by positivity)] at h3
      rw [hx]; nlinarith
    have hexp : |Real.exp (-x)-1-(-x)| ≤ (-x)^2 :=
        Real.abs_exp_sub_one_sub_id_le (by rw [abs_neg, abs_of_nonneg hx0]; exact hx1)
    have hx2 : (-x)^2 ≤ η/2*t^2 := by
      have h3 : |t| ≤ η/(σ2^2+1) := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h3
      have h4 : t^2*(σ2^2+1) ≤ η := by nlinarith [sq_nonneg σ2]
      have h5 : (-x)^2 = σ2^2*t^2/4*t^2 := by rw [hx]; ring
      rw [h5]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)
      nlinarith [sq_nonneg t]
    have e : phi P ε t-((Real.exp (-x):ℝ):ℂ) = (phi P ε t-(1-(σ2:ℂ)*t^2/2))-((Real.exp (-x)-1-(-x):ℝ):ℂ) := by
      rw [hx]; push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith

end CharFun

section Conditional

variable {ξ ε : ℤ → Ω → ℝ} {v σ2 : ℝ}

theorem cexp_int {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) : Integrable (fun ω => cexp ((f ω:ℝ)*I)) P := by
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  exact (by fun_prop : Continuous fun x : ℝ => cexp ((x:ℂ)*I)).comp_aestronglyMeasurable hf

theorem phi_prod_int {X : ℤ → Ω → ℝ} (hX : ∀ t, AEStronglyMeasurable (X t) P) (T : ℕ) :
    Integrable (fun ω => ∏ t ∈ Finset.range T, phi P ε (X (t:ℤ) ω)) P := by
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => ?_)
  · exact Finset.aestronglyMeasurable_fun_prod _ fun (t : ℕ) _ =>
      (phi_continuous (P := P) (ε := ε)).comp_aestronglyMeasurable (hX t)
  · rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => phi_norm _

omit [IsProbabilityMeasure P] in
/-- Errors with fixed weights. -/
theorem fixed_charFun (hε : Shocks P ε σ2) (c : ℕ → ℝ) (T : ℕ) :
    ∫ ω, cexp (((∑ t ∈ Finset.range T, c t*ε (t:ℤ) ω):ℝ)*I) ∂P = ∏ t ∈ Finset.range T, phi P ε (c t) := by
  have hm := hε.meas
  have hind : iIndepFun (fun (t : ℕ) ω => c t*ε (t:ℤ) ω) P :=
    (hε.indep.precomp (g := fun n : ℕ => (n:ℤ)) Nat.cast_injective).comp (fun t x => c t*x) fun t => by fun_prop
  have h := (hind.restrict (Finset.range T)).charFun_map_fun_finsetSum_eq_prod (s := Finset.range T)
    (X := fun (t : ℕ) ω => c t*ε (t:ℤ) ω) (fun t _ => by fun_prop)
  have h1 := congrFun h 1
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), Finset.prod_apply] at h1
  simp only [Complex.ofReal_one, one_mul] at h1
  rw [h1]
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold phi
  rw [charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    integral_map (hm 0).aemeasurable (by fun_prop)]
  have hid := (hε.ident (t:ℤ)).comp (u := fun x : ℝ => cexp (c t*x*I)) (by fun_prop)
  have := hid.integral_eq
  simp only [Function.comp_def] at this
  rw [← this]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp

/-- Weights that are measurable functions of the shock path. -/
theorem cond_measurable (hξ : Shocks P ξ v) (hε : Shocks P ε σ2)
    (hind : IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P)
    (f : ℕ → (ℤ → ℝ) → ℝ) (hf : ∀ t, Measurable (f t)) (T : ℕ) :
    ∫ ω, cexp (((∑ t ∈ Finset.range T, f t (fun s => ξ s ω)*ε (t:ℤ) ω):ℝ)*I) ∂P =
      ∫ ω, ∏ t ∈ Finset.range T, phi P ε (f t fun s => ξ s ω) ∂P := by
  let U : Ω → ℤ → ℝ := fun ω t => ξ t ω
  let V : Ω → ℤ → ℝ := fun ω t => ε t ω
  have hU : Measurable U := Measurable.of_eval hξ.meas
  have hV : Measurable V := Measurable.of_eval hε.meas
  have hpU : IsProbabilityMeasure (P.map U) := inferInstance
  have hpV : IsProbabilityMeasure (P.map V) := inferInstance
  have hprod : P.map (fun ω => (U ω, V ω)) = (P.map U).prod (P.map V) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mp hind
  let g : (ℤ → ℝ) × (ℤ → ℝ) → ℝ := fun z => ∑ t ∈ Finset.range T, f t z.1*z.2 (t:ℤ)
  have hg : Measurable g := Finset.measurable_sum _ fun t _ => ((hf t).comp measurable_fst).mul
    ((measurable_pi_apply (t:ℤ)).comp measurable_snd)
  have hhm : Measurable fun z => cexp ((g z:ℝ)*I) :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hg).mul_const I)
  have e1 : ∫ ω, cexp (((∑ t ∈ Finset.range T, f t (fun s => ξ s ω)*ε (t:ℤ) ω):ℝ)*I) ∂P =
      ∫ z, cexp ((g z:ℝ)*I) ∂(P.map fun ω => (U ω, V ω)) := by
    rw [integral_map (hU.prodMk hV).aemeasurable hhm.aestronglyMeasurable]
  rw [e1, hprod, integral_prod _ (cexp_int (P := (P.map U).prod (P.map V)) hg.aestronglyMeasurable)]
  have e2 (u : ℤ → ℝ) : ∫ w, cexp ((g (u, w):ℝ)*I) ∂P.map V = ∏ t ∈ Finset.range T, phi P ε (f t u) := by
    have hm2 : Measurable fun w => cexp ((g (u, w):ℝ)*I) := hhm.comp measurable_prodMk_left
    rw [integral_map hV.aemeasurable hm2.aestronglyMeasurable]
    exact fixed_charFun hε (fun t => f t u) T
  simp only [e2]
  rw [integral_map hU.aemeasurable]
  exact (Finset.measurable_fun_prod _ fun t _ => (phi_continuous (P := P) (ε := ε)).measurable.comp
      (hf t)).aestronglyMeasurable

/-- **Averaging over the path.** `E exp(i ∑ X_t ε_t) = E ∏ φ(X_t)` for every process `X` of the class `Lin`. -/
theorem cond_charFun (hξ : Shocks P ξ v) (hε : Shocks P ε σ2) (hind : IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P)
    {X : ℤ → Ω → ℝ} (hX : Lin P ξ X) (T : ℕ) :
    ∫ ω, cexp (((∑ t ∈ Finset.range T, X (t:ℤ) ω*ε (t:ℤ) ω):ℝ)*I) ∂P =
      ∫ ω, ∏ t ∈ Finset.range T, phi P ε (X (t:ℤ) ω) ∂P := by
  have hσ := hε.var_nonneg
  set E1 := ∫ ω, |ε 0 ω| ∂P with hE1
  have hE10 : 0 ≤ E1 := integral_nonneg fun _ => abs_nonneg _
  refine eq_of_sub_eq_zero (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun r hr => ?_))
  rw [zero_add]
  set C : ℝ := T*Real.sqrt σ2+E1*T+1 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨s, ψ, hs⟩ := hX.approx (r/C) (by positivity)
  set δ := r/C with hδ
  have hδ0 : 0 < δ := by positivity
  have hF := cond_measurable hξ hε hind (fun t y => ∑ j ∈ s, ψ j*y ((t:ℤ)-j)) (fun t => by fun_prop) T
  have hF' : ∫ ω, cexp (((∑ t ∈ Finset.range T, fil ξ s ψ (t:ℤ) ω*ε (t:ℤ) ω):ℝ)*I) ∂P =
      ∫ ω, ∏ t ∈ Finset.range T, phi P ε (fil ξ s ψ (t:ℤ) ω) ∂P := hF
  have mF (t : ℤ) := fil_memLp hξ s ψ t
  have mD (t : ℤ) := (hX.mem t).sub (mF t)
  have hsqrt (t : ℤ) : Real.sqrt (∫ ω, ((X t-fil ξ s ψ t) ω)^2 ∂P) ≤ δ := by
    rw [Real.sqrt_le_left hδ0.le]; exact hs t
  have iS (Y : ℤ → Ω → ℝ) (hY : ∀ t, MemLp (Y t) 2 P) :
      Integrable (fun ω => ∑ t ∈ Finset.range T, Y (t:ℤ) ω*ε (t:ℤ) ω) P :=
    integrable_finsetSum _ fun (t : ℕ) _ => int_mul (hY t) (hε.memLp t)
  have d1 : ‖∫ ω, cexp (((∑ t ∈ Finset.range T, X (t:ℤ) ω*ε (t:ℤ) ω):ℝ)*I) ∂P-
      ∫ ω, cexp (((∑ t ∈ Finset.range T, fil ξ s ψ (t:ℤ) ω*ε (t:ℤ) ω):ℝ)*I) ∂P‖ ≤ T*(δ*Real.sqrt σ2) := by
    rw [← integral_sub (cexp_int (iS X hX.mem).aestronglyMeasurable) (cexp_int (iS _ mF).aestronglyMeasurable)]
    have hi (t : ℕ) : Integrable (fun ω => |(X (t:ℤ)-fil ξ s ψ t) ω*ε (t:ℤ) ω|) P := (int_mul (mD t) (hε.memLp t)).abs
    refine (norm_integral_le_of_norm_le (integrable_finsetSum (Finset.range T) fun t _ => hi t)
        (ae_of_all _ fun ω => ?_)).trans ?_
    · refine (exp_diff _ _).trans ?_
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_))
      rw [← sub_mul]; rfl
    · rw [integral_finsetSum _ fun (t : ℕ) _ => hi t]
      calc _ ≤ ∑ _t ∈ Finset.range T, δ*Real.sqrt σ2 := Finset.sum_le_sum fun t _ => by
            refine (cs (mD t) (hε.memLp t)).trans ?_
            rw [hε.var_t]; exact mul_le_mul_of_nonneg_right (hsqrt t) (Real.sqrt_nonneg _)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have d2 : ‖∫ ω, ∏ t ∈ Finset.range T, phi P ε (X (t:ℤ) ω) ∂P-
      ∫ ω, ∏ t ∈ Finset.range T, phi P ε (fil ξ s ψ (t:ℤ) ω) ∂P‖ ≤ E1*(T*δ) := by
    rw [← integral_sub (phi_prod_int (fun t => (hX.mem t).aestronglyMeasurable) T)
      (phi_prod_int (fun t => (mF t).aestronglyMeasurable) T)]
    have hi (t : ℕ) : Integrable (fun ω => |(X (t:ℤ)-fil ξ s ψ t) ω|) P := ((mD t).integrable one_le_two).abs
    refine (norm_integral_le_of_norm_le ((integrable_finsetSum (Finset.range T) fun t _ => hi t).const_mul E1)
      (ae_of_all _ fun ω => ?_)).trans ?_
    · refine (prod_diff _ _ _ (fun _ => phi_norm _) fun _ => phi_norm _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ => (phi_lip hε _ _).trans (le_of_eq ?_)
      rw [mul_comm]; rfl
    · rw [integral_const_mul, integral_finsetSum _ fun (t : ℕ) _ => hi t]
      refine mul_le_mul_of_nonneg_left ?_ hE10
      calc _ ≤ ∑ _t ∈ Finset.range T, δ := Finset.sum_le_sum fun t _ => (abs_le_sqrt (mD t)).trans (hsqrt t)
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hF'] at d1
  have d3 := norm_sub_le_norm_sub_add_norm_sub (∫ ω, cexp (((∑ t ∈ Finset.range T, X (t:ℤ) ω*ε (t:ℤ) ω):ℝ)*I) ∂P)
    (∫ ω, ∏ t ∈ Finset.range T, phi P ε (fil ξ s ψ (t:ℤ) ω) ∂P) (∫ ω, ∏ t ∈ Finset.range T, phi P ε (X (t:ℤ) ω) ∂P)
  rw [norm_sub_rev (∫ ω, ∏ t ∈ Finset.range T, phi P ε (fil ξ s ψ (t:ℤ) ω) ∂P)] at d3
  calc _ ≤ T*(δ*Real.sqrt σ2)+E1*(T*δ) := d3.trans (add_le_add d1 d2)
    _ ≤ δ*C := by rw [hC]; nlinarith
    _ = r := by rw [hδ]; field_simp

end Conditional

section Limit

variable {ξ ε : ℤ → Ω → ℝ} {v σ2 : ℝ}

/-- **Central limit theorem for weighted errors.** -/
theorem clt_scalar (hξ : Shocks P ξ v) (hε : Shocks P ε σ2) (hind : IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P)
    {X : ℤ → Ω → ℝ} (hX : Lin P ξ X) :
    Tendsto (fun T : ℕ => ∫ ω, cexp ((((Real.sqrt T)⁻¹*∑ t ∈ Finset.range T, X (t:ℤ) ω*ε (t:ℤ) ω):ℝ)*I) ∂P) atTop
      (𝓝 ((Real.exp (-(σ2*(∫ ω, (X 0 ω)^2 ∂P)/2)):ℝ):ℂ)) := by
  set q := ∫ ω, (X 0 ω)^2 ∂P with hq
  have hσ := hε.var_nonneg
  have hq0 : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  have herg : Erg P (fun t ω => X t ω*X t ω) q := by
    have := erg_mul hξ hX hX
    rwa [show ∫ ω, X 0 ω*X 0 ω ∂P = q from integral_congr_ae (ae_of_all _ fun ω => (pow_two _).symm)] at this
  have hsqt (t : ℤ) : ∫ ω, (X t ω)^2 ∂P = q := by
    rw [← herg.mean t]; exact integral_congr_ae (ae_of_all _ fun ω => pow_two _)
  rw [Metric.tendsto_atTop]
  intro r hr
  set η : ℝ := r/(4*(q+1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨ρ, hρ, hbound⟩ := charFun_bound hε η hη0
  obtain ⟨Kt, hKt⟩ := uniform_tail hξ hX (ρ^2*r/16) (by positivity)
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp herg.lim (r/(2*(σ2+1))) (by positivity)
  obtain ⟨T₂, hT₂⟩ := exists_nat_gt ((Kt/ρ)^2)
  refine ⟨max (max T₁ T₂) 1, fun T hT => ?_⟩
  have hTa : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTb : T₂ ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hTc : 1 ≤ T := (le_max_right _ _).trans hT
  have hTr : (0:ℝ) < T := by exact_mod_cast hTc
  set c := (Real.sqrt T)⁻¹ with hc
  have hst : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTr
  have hc0 : 0 < c := by positivity
  have hc2 : c^2 = (T:ℝ)⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt hTr.le]
  have hL := hX.smul hξ c
  have e1 : ∫ ω, cexp (((c*∑ t ∈ Finset.range T, X (t:ℤ) ω*ε (t:ℤ) ω):ℝ)*I) ∂P =
      ∫ ω, ∏ t ∈ Finset.range T, phi P ε (c*X (t:ℤ) ω) ∂P := by
    rw [← cond_charFun hξ hε hind hL T]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show cexp _ = cexp _
    congr 3
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  rw [e1, dist_eq_norm]
  let A : Ω → ℝ := tavg (fun t ω => X t ω*X t ω) T
  have hA0 (ω : Ω) : 0 ≤ A ω := div_nonneg (Finset.sum_nonneg fun t _ => mul_self_nonneg _) hTr.le
  have hAint : Integrable A P := tavg_int herg.int T
  have hprodexp (ω : Ω) : ∏ t ∈ Finset.range T, ((Real.exp (-(σ2*(c*X (t:ℤ) ω)^2/2)):ℝ):ℂ) =
      ((Real.exp (-(σ2*A ω/2)):ℝ):ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum]
    congr 2
    have hAe : A ω = c^2*∑ t ∈ Finset.range T, X (t:ℤ) ω*X (t:ℤ) ω := by
      simp only [A, tavg]; rw [hc2, div_eq_inv_mul]
    rw [Finset.sum_neg_distrib, hAe, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  let w : ℕ → Ω → ℝ := fun t ω => {ω | Kt < |X (t:ℤ) ω|}.indicator (fun ω => (X (t:ℤ) ω)^2) ω
  have hXm (t : ℕ) := (hX.mem (t:ℤ)).aestronglyMeasurable
  have hwint (t : ℕ) : Integrable (w t) P := by
    refine (hX.mem t).integrable_sq.indicator₀ ?_
    exact nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable (hXm t).aemeasurable)
  have hKT : Kt ≤ ρ*Real.sqrt T := by
    have h1 : (Kt/ρ)^2 ≤ T := hT₂.le.trans (by exact_mod_cast hTb)
    have h2 : Kt/ρ ≤ Real.sqrt T := Real.le_sqrt_of_sq_le h1
    rw [div_le_iff₀ hρ] at h2; linarith
  -- the main pointwise bound
  have hpt (ω : Ω) : ‖∏ t ∈ Finset.range T, phi P ε (c*X (t:ℤ) ω)-((Real.exp (-(σ2*A ω/2)):ℝ):ℂ)‖ ≤
      η*A ω+2/ρ^2*((∑ t ∈ Finset.range T, w t ω)/T) := by
    rw [← hprodexp]
    refine (prod_diff _ _ _ (fun _ => phi_norm _) fun t => ?_).trans ?_
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have : 0 ≤ σ2*(c*X (t:ℤ) ω)^2/2 := by positivity
      linarith
    calc (∑ t ∈ Finset.range T, ‖phi P ε (c*X (t:ℤ) ω)-((Real.exp (-(σ2*(c*X (t:ℤ) ω)^2/2)):ℝ):ℂ)‖)
        ≤ ∑ t ∈ Finset.range T, (η*(c^2*(X (t:ℤ) ω*X (t:ℤ) ω))+2/ρ^2*(c^2*w t ω)) := Finset.sum_le_sum fun t _ => by
          refine (hbound _).trans (add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
          by_cases hb : ρ < |c*X (t:ℤ) ω|
          · rw [indicator_of_mem (by simpa using hb)]
            have h3 : Kt < |X (t:ℤ) ω| := by
              rw [abs_mul, abs_of_pos hc0, hc, inv_mul_eq_div, lt_div_iff₀ hst] at hb
              linarith
            simp only [w]
            rw [indicator_of_mem (by simpa using h3)]; exact le_of_eq (by ring)
          · rw [indicator_of_notMem (by simpa using hb)]
            exact mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => sq_nonneg _) _)
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hc2]
          simp only [A, tavg]; ring
  have iw : Integrable (fun ω => (∑ t ∈ Finset.range T, w t ω)/T) P :=
    (integrable_finsetSum _ fun (t : ℕ) _ => hwint t).div_const _
  have hwmean : ∫ ω, (∑ t ∈ Finset.range T, w t ω)/T ∂P ≤ ρ^2*r/16 := by
    rw [integral_div, integral_finsetSum _ fun (t : ℕ) _ => hwint t, div_le_iff₀ hTr]
    calc _ ≤ ∑ _t ∈ Finset.range T, ρ^2*r/16 := Finset.sum_le_sum fun t _ => hKt Kt le_rfl t
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hAmean : ∫ ω, A ω ∂P = q := by
    simp only [A, tavg]
    rw [integral_div, integral_finsetSum _ fun (t : ℕ) _ => herg.int t,
        Finset.sum_congr rfl fun (t : ℕ) _ => herg.mean t,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have iexp : Integrable (fun ω => ((Real.exp (-(σ2*A ω/2)):ℝ):ℂ)) P := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => ?_)
    · refine Complex.continuous_ofReal.comp_aestronglyMeasurable (Real.continuous_exp.comp_aestronglyMeasurable ?_)
      exact ((hAint.const_mul σ2).div_const 2).neg.aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have := hA0 ω
      have : 0 ≤ σ2*A ω/2 := by positivity
      linarith
  have d1 : ‖∫ ω, ∏ t ∈ Finset.range T, phi P ε (c*X (t:ℤ) ω) ∂P-∫ ω, ((Real.exp (-(σ2*A ω/2)):ℝ):ℂ) ∂P‖ ≤ r/4+r/8 := by
    rw [← integral_sub (phi_prod_int (X := fun t ω => c*X t ω)
      (fun t => ((hX.mem t).aestronglyMeasurable.const_mul c)) T) iexp]
    refine (norm_integral_le_of_norm_le ((hAint.const_mul η).add (iw.const_mul _)) (ae_of_all _ hpt)).trans ?_
    have e2 : ∫ ω, (η*A ω+2/ρ^2*((∑ t ∈ Finset.range T, w t ω)/T)) ∂P =
        η*q+2/ρ^2*∫ ω, (∑ t ∈ Finset.range T, w t ω)/T ∂P := by
      rw [integral_add (hAint.const_mul η) (iw.const_mul _), integral_const_mul, integral_const_mul, hAmean]
    refine (le_of_eq e2).trans (add_le_add ?_ ?_)
    · rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    · calc 2/ρ^2*∫ ω, (∑ t ∈ Finset.range T, w t ω)/T ∂P ≤ 2/ρ^2*(ρ^2*r/16) :=
            mul_le_mul_of_nonneg_left hwmean (by positivity)
        _ = r/8 := by field_simp; ring
  have d2 : ‖∫ ω, ((Real.exp (-(σ2*A ω/2)):ℝ):ℂ) ∂P-((Real.exp (-(σ2*q/2)):ℝ):ℂ)‖ ≤ r/4 := by
    have h1 := hT₁ T hTa
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
    have e3 : ((Real.exp (-(σ2*q/2)):ℝ):ℂ) = ∫ _ω, ((Real.exp (-(σ2*q/2)):ℝ):ℂ) ∂P := by simp
    rw [e3, ← integral_sub iexp (integrable_const _)]
    have iA := (hAint.sub (integrable_const q)).abs
    refine (norm_integral_le_of_norm_le (iA.const_mul (σ2/2)) (ae_of_all _ fun ω => ?_)).trans ?_
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine (exp_neg_diff (by have := hA0 ω; positivity) (by positivity)).trans (le_of_eq ?_)
      show _ = σ2/2 * |A ω-q|
      rw [show σ2*A ω/2-σ2*q/2 = σ2/2*(A ω-q) by ring, abs_mul, abs_of_nonneg (show 0 ≤ σ2/2 by positivity)]
    · rw [integral_const_mul]
      calc σ2/2*∫ ω, |A ω-q| ∂P ≤ σ2/2*(r/(2*(σ2+1))) := mul_le_mul_of_nonneg_left h1.le (by positivity)
        _ ≤ r/4 := by rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have d3 := norm_sub_le_norm_sub_add_norm_sub (∫ ω, ∏ t ∈ Finset.range T, phi P ε (c*X (t:ℤ) ω) ∂P)
    (∫ ω, ((Real.exp (-(σ2*A ω/2)):ℝ):ℂ) ∂P) ((Real.exp (-(σ2*q/2)):ℝ):ℂ)
  linarith

/-- **Averages of `X_t ε_{t+k}` vanish.** -/
theorem erg_noise (hξ : Shocks P ξ v) (hε : Shocks P ε σ2) (hind : IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P)
    {X : ℤ → Ω → ℝ} (hX : Lin P ξ X) (k : ℤ) : Erg P (fun t ω => X t ω*ε (t+k) ω) 0 := by
  have hσ := hε.var_nonneg
  -- functions of the two paths are independent
  have hpair (f g : (ℤ → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g) :
      ∫ ω, f (fun t => ξ t ω)*g (fun t => ε t ω) ∂P = (∫ ω, f (fun t => ξ t ω) ∂P)*∫ ω, g (fun t => ε t ω) ∂P := by
    have hU : Measurable fun ω => f fun t => ξ t ω := hf.comp (Measurable.of_eval hξ.meas)
    have hV : Measurable fun ω => g fun t => ε t ω := hg.comp (Measurable.of_eval hε.meas)
    exact (hind.comp hf hg).integral_fun_mul_eq_mul_integral hU.aestronglyMeasurable hV.aestronglyMeasurable
  have hbase (i : ℤ) : Erg P (fun t ω => ξ (t-i) ω*ε (t+k) ω) 0 := by
    have hiab (a b : ℤ) : IndepFun (ξ a) (ε b) P := hind.comp (measurable_pi_apply a) (measurable_pi_apply b)
    refine erg_orth (w := v*σ2) (fun t => ?_) (fun t => ?_) (fun s t hst => ?_) fun t => ?_
    · refine (memLp_two_iff_integrable_sq (f := fun ω => ξ (t-i) ω*ε (t+k) ω)
        ((hξ.meas _).mul (hε.meas _)).aestronglyMeasurable).mpr ?_
      have h1 := ((hiab (t-i) (t+k)).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integrable_mul
        (hξ.memLp _).integrable_sq (hε.memLp _).integrable_sq
      refine h1.congr (ae_of_all _ fun ω => ?_)
      simp [mul_pow]
    · rw [(hiab _ _).integral_fun_mul_eq_mul_integral (hξ.meas _).aestronglyMeasurable (hε.meas _).aestronglyMeasurable,
        hξ.mean_t, zero_mul]
    · have h1 := hpair (fun y => y (s-i)*y (t-i)) (fun y => y (s+k)*y (t+k)) (by fun_prop) (by fun_prop)
      rw [hε.pair_mean (by omega), mul_zero] at h1
      rw [← h1]; exact integral_congr_ae (ae_of_all _ fun ω => by ring)
    · have h1 := hpair (fun y => (y (t-i))^2) (fun y => (y (t+k))^2) (by fun_prop) (by fun_prop)
      rw [hξ.var_t, hε.var_t] at h1
      rw [← h1]; exact integral_congr_ae (ae_of_all _ fun ω => mul_pow _ _ _)
  have hfil (s : Finset ℤ) (ψ : ℤ → ℝ) : Erg P (fun t ω => fil ξ s ψ t ω*ε (t+k) ω) 0 := by
    have := erg_sum (P := P) s (Z := fun i t ω => ψ i*(ξ (t-i) ω*ε (t+k) ω)) (c := fun i => ψ i*0)
      fun i _ => (hbase i).smul (ψ i)
    simp only [mul_zero, Finset.sum_const_zero] at this
    have e : (fun (t : ℤ) ω => fil ξ s ψ t ω*ε (t+k) ω) = fun t ω => ∑ i ∈ s, ψ i*(ξ (t-i) ω*ε (t+k) ω) := by
      funext t ω; unfold fil; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]; exact this
  have hclose (δ : ℝ) (hδ : 0 < δ) : ∃ (s : Finset ℤ) (ψ : ℤ → ℝ), ∀ t,
      ∫ ω, |X t ω*ε (t+k) ω-fil ξ s ψ t ω*ε (t+k) ω| ∂P ≤ δ := by
    obtain ⟨s, ψ, hs⟩ := hX.approx (δ/(Real.sqrt σ2+1)) (by positivity)
    refine ⟨s, ψ, fun t => ?_⟩
    have h1 := cs ((hX.mem t).sub (fil_memLp hξ s ψ t)) (hε.memLp (t+k))
    rw [hε.var_t] at h1
    have h2 : Real.sqrt (∫ ω, ((X t-fil ξ s ψ t) ω)^2 ∂P) ≤ δ/(Real.sqrt σ2+1) := by
      rw [Real.sqrt_le_left (by positivity)]; exact hs t
    calc _ = ∫ ω, |(X t-fil ξ s ψ t) ω*ε (t+k) ω| ∂P :=
          integral_congr_ae (ae_of_all _ fun ω => by
            show |X t ω*ε (t+k) ω-fil ξ s ψ t ω*ε (t+k) ω| = |(X t ω-fil ξ s ψ t ω)*ε (t+k) ω|
            rw [sub_mul])
      _ ≤ δ/(Real.sqrt σ2+1)*Real.sqrt σ2 := h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
      _ ≤ δ/(Real.sqrt σ2+1)*(Real.sqrt σ2+1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = δ := by field_simp
  have hint (t : ℤ) : Integrable (fun ω => X t ω*ε (t+k) ω) P := int_mul (hX.mem t) (hε.memLp _)
  obtain ⟨c, hc⟩ := erg_closure (P := P) hint fun δ hδ => by
    obtain ⟨s, ψ, h⟩ := hclose δ hδ
    exact ⟨_, 0, hfil s ψ, h⟩
  have hc0 : c = 0 := by
    refine eq_of_abs_sub_le_all fun δ hδ => ?_
    obtain ⟨s, ψ, h⟩ := hclose δ hδ
    have h1 := (hfil s ψ).mean 0
    rw [← hc.mean 0, ← h1, ← integral_sub (hint 0) ((hfil s ψ).int 0)]
    exact abs_integral_le_integral_abs.trans (h 0)
  rwa [hc0] at hc

end Limit

end Paper1Revision95B
