import PublicationRevision73
import PublicationRevision95b11
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Paper 1, Revision 95b12: the limiting normal law of the instrumental-variables estimator

A price process `X` and a flow `U` of the class `Lin` (filters of independent shocks with a finite second moment), with
`U_{t+1} = r U_t + w X_{t+1}`, and a reported flow `U_t + ε_t`. The estimator is the one of Revision 73 (`ivRate`,
`ivWeight`), with instruments `(X_t, X_{t+1})`.

* `scoreCov`: the matrix `σ² [(1+r²) Γ₀ - r (Γ₁ + Γ₁ᵀ)]`.
* `score_charFun`, `score_clt`: the score `T^{-1/2} ∑ Z_t (ε_{t+1} - r ε_t)` has the limit `N(0, scoreCov)`; the two
  boundary terms of the summation by parts are included.
* `iv_clt`: `√T (β̂ - β) → N(0, S⁻¹ Ω S⁻ᵀ)` in distribution.
-/

open Set Filter MeasureTheory ProbabilityTheory Complex Matrix
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

namespace Paper1Revision95B

open Paper1Revision73

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Pairs (memory rate, weight). -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

section Matrices

/-- The covariance matrix of the score, `σ² [(1+r²) Γ₀ - r (Γ₁ + Γ₁ᵀ)]`, with `Γ₀ = E Z_t Z_tᵀ`, `Γ₁ = E Z_t Z_{t-1}ᵀ`
and `Z_t = (x_{t-1}, x_t)`, in terms of the autocovariances `γ 0, γ 1, γ 2`. -/
noncomputable def scoreCov (σ2 r : ℝ) (γ : ℕ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  σ2 • ((1+r^2) • !![γ 0, γ 1; γ 1, γ 0]-r • (!![γ 1, γ 0; γ 2, γ 1]+!![γ 1, γ 0; γ 2, γ 1]ᵀ))

/-- The second moment of `a₁ (x_{-1} - r x_0) + a₂ (x_0 - r x_1)`. -/
noncomputable def scoreQuad (r : ℝ) (γ : ℕ → ℝ) (a₁ a₂ : ℝ) : ℝ :=
  (a₁^2+(a₂-r*a₁)^2+(r*a₂)^2)*γ 0+2*(a₁*(a₂-r*a₁)-r*a₂*(a₂-r*a₁))*γ 1-2*(r*a₁*a₂)*γ 2

theorem scoreCov_quad (σ2 r : ℝ) (γ : ℕ → ℝ) (a : Fin 2 → ℝ) :
    a ⬝ᵥ (scoreCov σ2 r γ *ᵥ a) = σ2*scoreQuad r γ (a 0) (a 1) := by
  simp [scoreCov, scoreQuad, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem scoreCov_posSemidef {σ2 r : ℝ} {γ : ℕ → ℝ} (hσ : 0 ≤ σ2) (h : ∀ a₁ a₂, 0 ≤ scoreQuad r γ a₁ a₂) :
    (scoreCov σ2 r γ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [scoreCov] <;> exact Or.inl (by ring)
  · rw [star_trivial, scoreCov_quad]; exact mul_nonneg hσ (h _ _)

/-- The image of a centered normal law under a matrix. -/
theorem map_normal (M Ωm : Matrix (Fin 2) (Fin 2) ℝ) (hΩ : Ωm.PosSemidef) :
    (multivariateGaussian (0:Vec2) Ωm).map (fun x => (WithLp.toLp 2 (M *ᵥ x.ofLp) : Vec2)) =
      multivariateGaussian (0:Vec2) (M*Ωm*Mᵀ) := by
  have hc : Continuous fun x : Vec2 => (WithLp.toLp 2 (M *ᵥ x.ofLp) : Vec2) :=
    (PiLp.continuous_toLp 2 _).comp (Continuous.matrix_mulVec continuous_const (PiLp.continuous_ofLp 2 _))
  have hM : (M*Ωm*Mᵀ).PosSemidef := by
    have := hΩ.mul_mul_conjTranspose_same M
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have : IsProbabilityMeasure ((multivariateGaussian (0:Vec2) Ωm).map fun x => (WithLp.toLp 2 (M *ᵥ x.ofLp) : Vec2)) :=
    inferInstance
  refine Measure.ext_of_charFun ?_
  ext t
  have h1 : charFun ((multivariateGaussian (0:Vec2) Ωm).map fun x => (WithLp.toLp 2 (M *ᵥ x.ofLp) : Vec2)) t =
      charFun (multivariateGaussian (0:Vec2) Ωm) (WithLp.toLp 2 (Mᵀ *ᵥ t.ofLp)) := by
    rw [charFun_apply, charFun_apply, integral_map hc.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show cexp _ = cexp _
    congr 3
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have h2 : (∑ i, t.ofLp i*(M *ᵥ x.ofLp) i) = ∑ i, (Mᵀ *ᵥ t.ofLp) i*x.ofLp i := by
      have := Matrix.dotProduct_mulVec t.ofLp M x.ofLp
      rw [← Matrix.mulVec_transpose] at this
      exact this
    exact h2
  rw [h1, charFun_multivariateGaussian hΩ, charFun_multivariateGaussian hM]
  congr 2
  · simp
  · congr 2
    have h3 : (Mᵀ *ᵥ t.ofLp) ⬝ᵥ (Ωm *ᵥ (Mᵀ *ᵥ t.ofLp)) = t.ofLp ⬝ᵥ ((M*Ωm*Mᵀ) *ᵥ t.ofLp) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec t.ofLp M,
        ← Matrix.mulVec_transpose]
    exact h3

end Matrices

section Score

variable {ξ ε : ℤ → Ω → ℝ} {v σ2 : ℝ}

/-- The score in the direction of the instrument `Y`: `T^{-1/2} ∑_{t < T} Y_t (ε_{t+1} - r ε_t)`. -/
noncomputable def score (r : ℝ) (Y ε : ℤ → Ω → ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  (Real.sqrt T)⁻¹*∑ t ∈ Finset.range T, Y (t:ℤ) ω*(ε ((t:ℤ)+1) ω-r*ε (t:ℤ) ω)

omit [MeasurableSpace Ω] in
/-- Summation by parts with the two boundary terms. -/
theorem score_parts (r : ℝ) (Y ε : ℤ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.range T, Y (t:ℤ) ω*(ε ((t:ℤ)+1) ω-r*ε (t:ℤ) ω) =
      (∑ t ∈ Finset.range T, (Y ((t:ℤ)+-1) ω+(-r)*Y (t:ℤ) ω)*ε (t:ℤ) ω)+(Y ((T:ℤ)+-1) ω*ε (T:ℤ) ω-Y (-1) ω*ε 0 ω) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast
    rw [show (T:ℤ)+1+-1 = T by ring]
    ring

/-- **The score.** Its characteristic function converges to that of `N(0, σ² E(Y_{-1} - r Y_0)²)`. -/
theorem score_charFun (hξ : Shocks P ξ v) (hε : Shocks P ε σ2) (hind : IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P)
    {Y : ℤ → Ω → ℝ} (hY : Lin P ξ Y) (r : ℝ) :
    Tendsto (fun T : ℕ => ∫ ω, cexp ((score r Y ε T ω:ℝ)*I) ∂P) atTop
      (𝓝 ((Real.exp (-(σ2*(∫ ω, (Y (-1) ω+(-r)*Y 0 ω)^2 ∂P)/2)):ℝ):ℂ)) := by
  have hσ := hε.var_nonneg
  have hC : Lin P ξ fun t ω => Y (t+-1) ω+(-r)*Y t ω := (hY.shift (-1)).add hξ (hY.smul hξ (-r))
  have hclt := clt_scalar hξ hε hind hC
  simp only [zero_add] at hclt
  obtain ⟨B, hB, hYB⟩ := hY.bdd hξ
  set R : ℕ → Ω → ℝ := fun T ω => Y ((T:ℤ)+-1) ω*ε (T:ℤ) ω-Y (-1) ω*ε 0 ω with hR
  have hRi (T : ℕ) : Integrable (R T) P := (int_mul (hY.mem _) (hε.memLp _)).sub (int_mul (hY.mem _) (hε.memLp _))
  have hRb (T : ℕ) : ∫ ω, |R T ω| ∂P ≤ 2*(Real.sqrt B*Real.sqrt σ2) := by
    have h1 (a b : ℤ) : ∫ ω, |Y a ω*ε b ω| ∂P ≤ Real.sqrt B*Real.sqrt σ2 := by
      refine (cs (hY.mem a) (hε.memLp b)).trans ?_
      rw [hε.var_t]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hYB a)) (Real.sqrt_nonneg _)
    have i1 (a b : ℤ) := (int_mul (hY.mem a) (hε.memLp b)).abs
    calc ∫ ω, |R T ω| ∂P ≤ ∫ ω, (|Y ((T:ℤ)+-1) ω*ε (T:ℤ) ω|+|Y (-1) ω*ε 0 ω|) ∂P :=
          integral_mono (hRi T).abs ((i1 _ _).add (i1 _ _)) fun ω => abs_sub _ _
      _ = _ := integral_add (i1 _ _) (i1 _ _)
      _ ≤ _ := by linarith [h1 ((T:ℤ)+-1) T, h1 (-1) 0]
  set S : ℕ → Ω → ℝ := fun T ω => ∑ t ∈ Finset.range T, (Y ((t:ℤ)+-1) ω+(-r)*Y (t:ℤ) ω)*ε (t:ℤ) ω with hS
  have hSi (T : ℕ) : Integrable (S T) P := integrable_finsetSum _ fun (t : ℕ) _ => int_mul (hC.mem t) (hε.memLp t)
  have hsc (T : ℕ) (ω : Ω) : score r Y ε T ω = (Real.sqrt T)⁻¹*(S T ω+R T ω) := by unfold score; rw [score_parts]
  have hdiff (T : ℕ) : ‖∫ ω, cexp ((score r Y ε T ω:ℝ)*I) ∂P-∫ ω, cexp ((((Real.sqrt T)⁻¹*S T ω:ℝ))*I) ∂P‖ ≤
      (Real.sqrt T)⁻¹*(2*(Real.sqrt B*Real.sqrt σ2)) := by
    simp only [hsc]
    have m1 := ((hSi T).add (hRi T)).const_mul (Real.sqrt T)⁻¹
    have m2 := (hSi T).const_mul (Real.sqrt T)⁻¹
    have h0 : 0 ≤ (Real.sqrt (T:ℝ))⁻¹ := by positivity
    rw [← integral_sub (cexp_int (f := fun ω => (Real.sqrt T)⁻¹*(S T ω+R T ω)) m1.aestronglyMeasurable)
      (cexp_int m2.aestronglyMeasurable)]
    refine (norm_integral_le_of_norm_le ((hRi T).abs.const_mul (Real.sqrt T)⁻¹) (ae_of_all _ fun ω => ?_)).trans ?_
    · refine (exp_diff _ _).trans (le_of_eq ?_)
      rw [← mul_sub, add_sub_cancel_left, abs_mul, abs_of_nonneg h0]
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hRb T) h0
  have hz : Tendsto (fun T : ℕ => (Real.sqrt T)⁻¹*(2*(Real.sqrt B*Real.sqrt σ2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℕ => (Real.sqrt (T:ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using h1.mul_const (2*(Real.sqrt B*Real.sqrt σ2))
  have h2 := tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hdiff hz)
  have h3 := h2.add hclt
  rw [zero_add] at h3
  exact h3.congr fun T => sub_add_cancel _ _

omit [IsProbabilityMeasure P] in
theorem vec_aemeasurable {f g : Ω → ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    AEMeasurable (fun ω => (WithLp.toLp 2 ![f ω, g ω] : Vec2)) P := by
  refine (WithLp.measurable_toLp 2 _).comp_aemeasurable (AEMeasurable.of_eval fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg

omit [IsProbabilityMeasure P] in
theorem score_aemeasurable (hε : Shocks P ε σ2) {Y : ℤ → Ω → ℝ} (hY : ∀ t, MemLp (Y t) 2 P) (r : ℝ) (T : ℕ) :
    AEMeasurable (score r Y ε T) P := by
  unfold score
  refine (Finset.aemeasurable_fun_sum _ fun (t : ℕ) _ => ?_).const_mul _
  exact (hY t).aestronglyMeasurable.aemeasurable.mul
    (((hε.meas _).sub ((hε.meas _).const_mul r)).aemeasurable)

omit [IsProbabilityMeasure P] in
/-- The second moment of a linear combination of three consecutive prices. -/
theorem quad_moment {X : ℤ → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P) {γ : ℕ → ℝ}
    (hγ : ∀ (t : ℤ) (h : ℕ), h ≤ 2 → ∫ ω, X t ω*X (t+h) ω ∂P = γ h) (a₁ a₂ r : ℝ) :
    ∫ ω, ((a₁*X (-1) ω+a₂*X (-1+1) ω)+(-r)*(a₁*X 0 ω+a₂*X (0+1) ω))^2 ∂P = scoreQuad r γ a₁ a₂ := by
  have i (s t : ℤ) := int_mul (hX s) (hX t)
  have g00 := hγ (-1) 0 (by norm_num)
  have g11 := hγ 0 0 (by norm_num)
  have g22 := hγ 1 0 (by norm_num)
  have g01 := hγ (-1) 1 (by norm_num)
  have g12 := hγ 0 1 (by norm_num)
  have g02 := hγ (-1) 2 (by norm_num)
  norm_num at g00 g11 g22 g01 g12 g02
  have e : ∀ ω, ((a₁*X (-1) ω+a₂*X (-1+1) ω)+(-r)*(a₁*X 0 ω+a₂*X (0+1) ω))^2 =
      a₁^2*(X (-1) ω*X (-1) ω)+(a₂-r*a₁)^2*(X 0 ω*X 0 ω)+(r*a₂)^2*(X 1 ω*X 1 ω)+
        2*a₁*(a₂-r*a₁)*(X (-1) ω*X 0 ω)+(-(2*(r*a₂*(a₂-r*a₁))))*(X 0 ω*X 1 ω)+(-(2*(r*a₁*a₂)))*(X (-1) ω*X 1 ω) :=
    fun ω => by norm_num; ring
  simp only [e]
  rw [integral_add, integral_add, integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, g00, g11, g22, g01, g12, g02]
  · unfold scoreQuad; ring
  all_goals
    first
    | exact (i _ _).const_mul _
    | exact (((((i _ _).const_mul _).add ((i _ _).const_mul _)).add ((i _ _).const_mul _)).add
        ((i _ _).const_mul _)).add ((i _ _).const_mul _)
    | exact ((((i _ _).const_mul _).add ((i _ _).const_mul _)).add ((i _ _).const_mul _)).add ((i _ _).const_mul _)
    | exact (((i _ _).const_mul _).add ((i _ _).const_mul _)).add ((i _ _).const_mul _)
    | exact ((i _ _).const_mul _).add ((i _ _).const_mul _)

/-- **The joint limit of the two scores.** -/
theorem score_clt (hξ : Shocks P ξ v) (hε : Shocks P ε σ2) (hind : IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P)
    {X : ℤ → Ω → ℝ} (hX : Lin P ξ X) {γ : ℕ → ℝ} (hγ : ∀ (t : ℤ) (h : ℕ), h ≤ 2 → ∫ ω, X t ω*X (t+h) ω ∂P = γ h)
    (r : ℝ) :
    (scoreCov σ2 r γ).PosSemidef ∧
    TendstoInDistribution (fun (T : ℕ) ω => (WithLp.toLp 2 ![score r X ε T ω, score r (fun t => X (t+1)) ε T ω] : Vec2))
      atTop id (fun _ => P) (multivariateGaussian (0:Vec2) (scoreCov σ2 r γ)) := by
  have hquad (a₁ a₂ : ℝ) : 0 ≤ scoreQuad r γ a₁ a₂ := by
    rw [← quad_moment hX.mem hγ a₁ a₂ r]; exact integral_nonneg fun _ => sq_nonneg _
  have hpsd := scoreCov_posSemidef hε.var_nonneg hquad
  refine ⟨hpsd, TendstoInDistribution.of_tendsto_charFun (fun T => vec_aemeasurable (score_aemeasurable hε hX.mem r T)
    (score_aemeasurable hε (fun t => hX.mem _) r T)) aemeasurable_id fun a => ?_⟩
  set Y : ℤ → Ω → ℝ := fun t ω => a 0*X t ω+a 1*X (t+1) ω with hY
  have hYL : Lin P ξ Y := (hX.smul hξ (a 0)).add hξ ((hX.shift 1).smul hξ (a 1))
  have h := score_charFun hξ hε hind hYL r
  have hq : ∫ ω, (Y (-1) ω+(-r)*Y 0 ω)^2 ∂P = scoreQuad r γ (a 0) (a 1) := quad_moment hX.mem hγ (a 0) (a 1) r
  rw [hq] at h
  have hlim : charFun ((multivariateGaussian (0:Vec2) (scoreCov σ2 r γ)).map id) a =
      ((Real.exp (-(σ2*scoreQuad r γ (a 0) (a 1)/2)):ℝ):ℂ) := by
    rw [Measure.map_id, charFun_multivariateGaussian hpsd]
    have h1 : a.ofLp ⬝ᵥ (scoreCov σ2 r γ *ᵥ a.ofLp) = σ2*scoreQuad r γ (a 0) (a 1) := scoreCov_quad σ2 r γ a.ofLp
    rw [h1, inner_zero_right]
    push_cast
    congr 1; ring
  rw [hlim]
  refine h.congr fun T => ?_
  rw [charFun_apply, integral_map (vec_aemeasurable (score_aemeasurable hε hX.mem r T)
    (score_aemeasurable hε (fun t => hX.mem _) r T)) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  show cexp _ = cexp _
  congr 3
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  unfold score
  simp only [hY]
  have hsum : ∑ t ∈ Finset.range T, (a 0*X (t:ℤ) ω+a 1*X ((t:ℤ)+1) ω)*(ε ((t:ℤ)+1) ω-r*ε (t:ℤ) ω) =
      a 0*(∑ t ∈ Finset.range T, X (t:ℤ) ω*(ε ((t:ℤ)+1) ω-r*ε (t:ℤ) ω))+
        a 1*∑ t ∈ Finset.range T, X ((t:ℤ)+1) ω*(ε ((t:ℤ)+1) ω-r*ε (t:ℤ) ω) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hsum]; ring

end Score

section Estimator

variable {ξ ε : ℤ → Ω → ℝ} {v σ2 : ℝ}

/-- Convergence in mean gives convergence in probability. -/
theorem tim_of_L1 {f : ℕ → Ω → Fin 4 → ℝ} {c : Fin 4 → ℝ} (hi : ∀ n, Integrable (fun ω => ‖f n ω-c‖) P)
    (h : Tendsto (fun n => ∫ ω, ‖f n ω-c‖ ∂P) atTop (𝓝 0)) : TendstoInMeasure P f atTop fun _ => c := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro e he
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) (by simpa using h.div_const e)
  rw [le_div_iff₀ he, mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hi n) e

/-- The averaged instrument matrix: `∑ x_{t+1}²`, `∑ x_t x_{t+1}`, `∑ x_t ũ_t`, `∑ x_{t+1} ũ_t`, divided by `T`. -/
noncomputable def avgMat (X U ε : ℤ → Ω → ℝ) (T : ℕ) (ω : Ω) : Fin 4 → ℝ :=
  ![tavg (fun t ω => X (t+1) ω*X (t+1) ω) T ω, tavg (fun t ω => X t ω*X (t+1) ω) T ω,
    tavg (fun t ω => X t ω*U t ω+X t ω*ε (t+0) ω) T ω, tavg (fun t ω => X (t+1) ω*U t ω+X (t+1) ω*ε (t+0) ω) T ω]

theorem avgMat_lim (hξ : Shocks P ξ v) (hε : Shocks P ε σ2) (hind : IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P)
    {X U : ℤ → Ω → ℝ} (hX : Lin P ξ X) (hU : Lin P ξ U) {g0 g1 m0 m1 : ℝ} (h0 : ∫ ω, X 1 ω*X 1 ω ∂P = g0)
    (h1 : ∫ ω, X 0 ω*X 1 ω ∂P = g1) (h2 : ∫ ω, X 0 ω*U 0 ω ∂P = m0) (h3 : ∫ ω, X 1 ω*U 0 ω ∂P = m1) :
    TendstoInMeasure P (avgMat X U ε) atTop (fun _ => ![g0, g1, m0, m1]) ∧ ∀ T, AEMeasurable (avgMat X U ε T) P := by
  have e0 := erg_mul hξ (hX.shift 1) (hX.shift 1)
  have e1 := erg_mul hξ hX (hX.shift 1)
  have e2 := (erg_mul hξ hX hU).add (erg_noise hξ hε hind hX 0)
  have e3 := (erg_mul hξ (hX.shift 1) hU).add (erg_noise hξ hε hind (hX.shift 1) 0)
  simp only [zero_add, add_zero] at e0 e1 e2 e3
  rw [h0] at e0
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  have i0 (T : ℕ) := ((tavg_int e0.int T).sub (integrable_const g0)).abs
  have i1 (T : ℕ) := ((tavg_int e1.int T).sub (integrable_const g1)).abs
  have i2 (T : ℕ) := ((tavg_int e2.int T).sub (integrable_const m0)).abs
  have i3 (T : ℕ) := ((tavg_int e3.int T).sub (integrable_const m1)).abs
  have hmeas (T : ℕ) : AEMeasurable (avgMat X U ε T) P := by
    refine AEMeasurable.of_eval fun i => ?_
    unfold avgMat
    simp only [add_zero]
    fin_cases i
    · exact (tavg_int e0.int T).aestronglyMeasurable.aemeasurable
    · exact (tavg_int e1.int T).aestronglyMeasurable.aemeasurable
    · exact (tavg_int e2.int T).aestronglyMeasurable.aemeasurable
    · exact (tavg_int e3.int T).aestronglyMeasurable.aemeasurable
  have hb (T : ℕ) (ω : Ω) : ‖avgMat X U ε T ω-![g0, g1, m0, m1]‖ ≤
      |tavg (fun t ω => X (t+1) ω*X (t+1) ω) T ω-g0|+|tavg (fun t ω => X t ω*X (t+1) ω) T ω-g1|+
        |tavg (fun t ω => X t ω*U t ω+X t ω*ε t ω) T ω-m0|+|tavg (fun t ω => X (t+1) ω*U t ω+X (t+1) ω*ε t ω) T
            ω-m1| := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    unfold avgMat
    simp only [add_zero, Real.norm_eq_abs]
    have n0 := abs_nonneg (tavg (fun t ω => X (t+1) ω*X (t+1) ω) T ω-g0)
    have n1 := abs_nonneg (tavg (fun t ω => X t ω*X (t+1) ω) T ω-g1)
    have n2 := abs_nonneg (tavg (fun t ω => X t ω*U t ω+X t ω*ε t ω) T ω-m0)
    have n3 := abs_nonneg (tavg (fun t ω => X (t+1) ω*U t ω+X (t+1) ω*ε t ω) T ω-m1)
    fin_cases i
    · show |tavg (fun t ω => X (t+1) ω*X (t+1) ω) T ω-g0| ≤ _; linarith
    · show |tavg (fun t ω => X t ω*X (t+1) ω) T ω-g1| ≤ _; linarith
    · show |tavg (fun t ω => X t ω*U t ω+X t ω*ε t ω) T ω-m0| ≤ _; linarith
    · show |tavg (fun t ω => X (t+1) ω*U t ω+X (t+1) ω*ε t ω) T ω-m1| ≤ _; linarith
  have isum (T : ℕ) := (((i0 T).add (i1 T)).add (i2 T)).add (i3 T)
  have hni (T : ℕ) : Integrable (fun ω => ‖avgMat X U ε T ω-![g0, g1, m0, m1]‖) P := by
    refine (isum T).mono' ((hmeas T).sub_const _).norm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [norm_norm]; exact hb T ω
  refine ⟨tim_of_L1 hni ?_, hmeas⟩
  refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun T => ?_)
    (by simpa using ((e0.lim.add e1.lim).add e2.lim).add e3.lim)
  refine (integral_mono (hni T) (isum T) (hb T)).trans (le_of_eq ?_)
  have s1 := integral_add (((i0 T).add (i1 T)).add (i2 T)) (i3 T)
  have s2 := integral_add ((i0 T).add (i1 T)) (i2 T)
  have s3 := integral_add (i0 T) (i1 T)
  exact s1.trans (congrArg (fun z => z+_) (s2.trans (congrArg (fun z => z+_) s3)))

/-- The determinant of the averaged matrix. -/
def detMat (m : Fin 4 → ℝ) : ℝ := m 2*m 0-m 1*m 3

/-- The estimation error as a continuous function of scores and averaged matrix; `D/2` is a floor for the determinant.
-/
noncomputable def errFun (D : ℝ) (z : Vec2 × (Fin 4 → ℝ)) : Vec2 :=
  WithLp.toLp 2 ![(z.2 0*z.1 0-z.2 1*z.1 1)/max (detMat z.2) (D/2), (z.2 2*z.1 1-z.2 3*z.1 0)/max (detMat z.2) (D/2)]

theorem errFun_continuous {D : ℝ} (hD : 0 < D) : Continuous (errFun D) := by
  have h1 (i : Fin 2) : Continuous fun z : Vec2 × (Fin 4 → ℝ) => z.1 i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp continuous_fst
  have h2 (i : Fin 4) : Continuous fun z : Vec2 × (Fin 4 → ℝ) => z.2 i := (continuous_apply i).comp continuous_snd
  have hd : Continuous fun z : Vec2 × (Fin 4 → ℝ) => max (detMat z.2) (D/2) := by
    unfold detMat
    exact (((h2 2).mul (h2 0)).sub ((h2 1).mul (h2 3))).max continuous_const
  have hne (z : Vec2 × (Fin 4 → ℝ)) : max (detMat z.2) (D/2) ≠ 0 := (lt_max_of_lt_right (by positivity)).ne'
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (((h2 0).mul (h1 0)).sub ((h2 1).mul (h1 1))).div hd hne
  · exact (((h2 2).mul (h1 1)).sub ((h2 3).mul (h1 0))).div hd hne

/-- The scaled estimation error of the instrumental-variables estimator of Revision 73. -/
noncomputable def ivError (X U ε : ℤ → Ω → ℝ) (r w : ℝ) (T : ℕ) (ω : Ω) : Vec2 :=
  WithLp.toLp 2 ![Real.sqrt T*(ivRate (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω-r),
    Real.sqrt T*(ivWeight (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω-w)]

omit [MeasurableSpace Ω] in
/-- The four sums of the estimator in terms of the averages. -/
theorem sums_eq (X U ε : ℤ → Ω → ℝ) (T : ℕ) (hT : 0 < T) (ω : Ω) :
    s22 (fun t : ℕ => X t ω) T = T*avgMat X U ε T ω 0 ∧ s12 (fun t : ℕ => X t ω) T = T*avgMat X U ε T ω 1 ∧
    ivS11 (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω = T*avgMat X U ε T ω 2 ∧
    ivS21 (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω = T*avgMat X U ε T ω 3 := by
  have hT' : (T:ℝ) ≠ 0 := by positivity
  simp only [avgMat, tavg, s22, s12, ivS11, ivS21, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, add_zero, Nat.cast_add, Nat.cast_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mul_div_cancel₀ _ hT'] <;> refine Finset.sum_congr rfl fun t _ => ?_ <;> ring

/-- On the event that the averaged determinant is at least `D/2`, the error is `errFun` of scores and averages. -/
theorem ivError_eq {X U : ℤ → Ω → ℝ} {r w D : ℝ} (hD : 0 < D) {T : ℕ} (hT : 0 < T) {ω : Ω}
    (hflow : ∀ t : ℕ, U ((t:ℤ)+1) ω = r*U t ω+w*X ((t:ℤ)+1) ω) (hdet : D/2 ≤ detMat (avgMat X U ε T ω)) :
    ivError X U ε r w T ω = errFun D (WithLp.toLp 2 ![score r X ε T ω, score r (fun t => X (t+1)) ε T ω],
      avgMat X U ε T ω) := by
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  obtain ⟨e0, e1, e2, e3⟩ := sums_eq X U ε T hT ω
  set M := avgMat X U ε T ω with hM
  have hd0 : 0 < detMat M := by linarith
  have hu : ∀ t : ℕ, (fun t : ℕ => U (t:ℤ) ω) (t+1) = r*(fun t : ℕ => U (t:ℤ) ω) t+w*(fun t : ℕ => X (t:ℤ) ω) (t+1) :=
    fun t => by simpa using hflow t
  have hH1 := ivH1_eq (fun t : ℕ => X (t:ℤ) ω) (fun t : ℕ => U (t:ℤ) ω) (fun (t : ℕ) ω => ε t ω) T r w hu ω
  have hH2 := ivH2_eq (fun t : ℕ => X (t:ℤ) ω) (fun t : ℕ => U (t:ℤ) ω) (fun (t : ℕ) ω => ε t ω) T r w hu ω
  have hS1 := ivS11_eq (fun t : ℕ => X (t:ℤ) ω) (fun t : ℕ => U (t:ℤ) ω) (fun (t : ℕ) ω => ε t ω) T ω
  have hS2 := ivS21_eq (fun t : ℕ => X (t:ℤ) ω) (fun t : ℕ => U (t:ℤ) ω) (fun (t : ℕ) ω => ε t ω) T ω
  have hst : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTr
  have hsT : Real.sqrt T/T = (Real.sqrt T)⁻¹ := by
    rw [div_eq_iff hTr.ne', inv_mul_eq_div, Real.div_sqrt]
  set Q1 := ∑ t ∈ Finset.range T, X (t:ℤ) ω*(ε ((t:ℤ)+1) ω-r*ε (t:ℤ) ω) with hQ1
  set Q2 := ∑ t ∈ Finset.range T, X ((t:ℤ)+1) ω*(ε ((t:ℤ)+1) ω-r*ε (t:ℤ) ω) with hQ2
  have q1 : ivH1 (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω = r*(T*M 2)+w*(T*M 1)+Q1 := by
    rw [hH1, ← e2, ← e1, hS1, hQ1]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.mul_sum, Nat.cast_add, Nat.cast_one]
    have : ∑ t ∈ Finset.range T, r*(X (t:ℤ) ω*ε (t:ℤ) ω) = ∑ t ∈ Finset.range T, X (t:ℤ) ω*(r*ε (t:ℤ) ω) :=
      Finset.sum_congr rfl fun t _ => by ring
    rw [this]; ring
  have q2 : ivH2 (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω = r*(T*M 3)+w*(T*M 0)+Q2 := by
    rw [hH2, ← e3, ← e0, hS2, hQ2]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.mul_sum, Nat.cast_add, Nat.cast_one]
    have : ∑ t ∈ Finset.range T, r*(X ((t:ℤ)+1) ω*ε (t:ℤ) ω) = ∑ t ∈ Finset.range T, X ((t:ℤ)+1) ω*(r*ε (t:ℤ) ω) :=
      Finset.sum_congr rfl fun t _ => by ring
    rw [this]; ring
  have hDet : ivDet (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω = T^2*detMat M := by
    unfold ivDet detMat; rw [e0, e1, e2, e3]; ring
  have hn1 : score r X ε T ω = (Real.sqrt T)⁻¹*Q1 := rfl
  have hn2 : score r (fun t => X (t+1)) ε T ω = (Real.sqrt T)⁻¹*Q2 := rfl
  unfold ivError errFun
  rw [max_eq_left hdet]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  have hdne := hd0.ne'
  have hdm : detMat M = M 2*M 0-M 1*M 3 := rfl
  have c1 : Real.sqrt T*(ivRate (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω-r) =
      (M 0*score r X ε T ω-M 1*score r (fun t => X (t+1)) ε T ω)/detMat M := by
    unfold ivRate
    rw [hDet, q1, q2, e0, e1, hn1, hn2]
    have : ((r*(T*M 2)+w*(T*M 1)+Q1)*(T*M 0)-T*M 1*(r*(T*M 3)+w*(T*M 0)+Q2))/(T^2*detMat M)-r =
        (M 0*Q1-M 1*Q2)/(T*detMat M) := by
      rw [div_sub' (by positivity), div_eq_div_iff (by positivity) (by positivity), hdm]; ring
    rw [this, ← hsT]; ring
  have c2 : Real.sqrt T*(ivWeight (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω-w) =
      (M 2*score r (fun t => X (t+1)) ε T ω-M 3*score r X ε T ω)/detMat M := by
    unfold ivWeight
    rw [hDet, q1, q2, e2, e3, hn1, hn2]
    have : (T*M 2*(r*(T*M 3)+w*(T*M 0)+Q2)-T*M 3*(r*(T*M 2)+w*(T*M 1)+Q1))/(T^2*detMat M)-w =
        (M 2*Q2-M 3*Q1)/(T*detMat M) := by
      rw [div_sub' (by positivity), div_eq_div_iff (by positivity) (by positivity), hdm]; ring
    rw [this, ← hsT]; ring
  rw [c1, c2]

omit [IsProbabilityMeasure P] in
theorem ivError_aemeasurable (hε : Shocks P ε σ2) {X U : ℤ → Ω → ℝ} (hX : ∀ t, MemLp (X t) 2 P)
    (hU : ∀ t, MemLp (U t) 2 P)
    (r w : ℝ) (T : ℕ) : AEMeasurable (ivError X U ε r w T) P := by
  have mX (t : ℤ) := (hX t).aestronglyMeasurable.aemeasurable
  have mU (t : ℤ) := (hU t).aestronglyMeasurable.aemeasurable
  have mε (t : ℤ) : AEMeasurable (ε t) P := (hε.meas t).aemeasurable
  have hs (f : ℕ → Ω → ℝ) (hf : ∀ t, AEMeasurable (f t) P) : AEMeasurable (fun ω => ∑ t ∈ Finset.range T, f t ω) P :=
    Finset.aemeasurable_fun_sum _ fun (t : ℕ) _ => hf t
  have a1 : AEMeasurable (fun ω => s22 (fun t : ℕ => X t ω) T) P := hs _ fun t => (mX _).pow_const 2
  have a2 : AEMeasurable (fun ω => s12 (fun t : ℕ => X t ω) T) P := hs _ fun t => (mX _).mul (mX _)
  have a3 : AEMeasurable (fun ω => ivS11 (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω) P :=
    hs _ fun t => (mX _).mul ((mU _).add (mε _))
  have a4 : AEMeasurable (fun ω => ivS21 (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω) P :=
    hs _ fun t => (mX _).mul ((mU _).add (mε _))
  have a5 : AEMeasurable (fun ω => ivH1 (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω) P :=
    hs _ fun t => (mX _).mul ((mU _).add (mε _))
  have a6 : AEMeasurable (fun ω => ivH2 (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω) P :=
    hs _ fun t => (mX _).mul ((mU _).add (mε _))
  have a7 : AEMeasurable (fun ω => ivDet (fun t => X t ω) (fun t => U t ω) (fun (t : ℕ) ω => ε t ω) T ω) P :=
    (a3.mul a1).sub (a2.mul a4)
  exact vec_aemeasurable (((((a5.mul a1).sub (a2.mul a6)).div a7).sub_const r).const_mul _)
    (((((a3.mul a6).sub (a4.mul a5)).div a7).sub_const w).const_mul _)

/-- **The limiting normal law of the instrumental-variables estimator.** The shocks `ξ` and the reporting errors `ε`
are two independent sequences of independent, identically distributed, centered variables with finite second moments
`v`, `σ²`; `X` and `U` are filters of `ξ` with `U_{t+1} = r U_t + w X_{t+1}`. With
`S = [[E x_t u_t, γ 1], [E x_{t+1} u_t, γ 0]]`, `det S > 0`: `√T (r̂ - r, ŵ - w)` converges in distribution to
`N(0, S⁻¹ Ω S⁻ᵀ)`, `Ω = σ² [(1+r²) Γ₀ - r (Γ₁ + Γ₁ᵀ)]`. -/
theorem iv_clt (hξ : Shocks P ξ v) (hε : Shocks P ε σ2) (hind : IndepFun (fun ω t => ξ t ω) (fun ω t => ε t ω) P)
    {X U : ℤ → Ω → ℝ} (hX : Lin P ξ X) (hU : Lin P ξ U) {r w : ℝ} {γ : ℕ → ℝ} {m0 m1 : ℝ}
    (hγ : ∀ (t : ℤ) (h : ℕ), h ≤ 2 → ∫ ω, X t ω*X (t+h) ω ∂P = γ h) (hm0 : ∫ ω, X 0 ω*U 0 ω ∂P = m0)
    (hm1 : ∫ ω, X 1 ω*U 0 ω ∂P = m1) (hflow : ∀ t, ∀ᵐ ω ∂P, U (t+1) ω = r*U t ω+w*X (t+1) ω)
    (hdet : 0 < m0*γ 0-γ 1*m1) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![m0, γ 1; m1, γ 0]
    TendstoInDistribution (ivError X U ε r w) atTop id (fun _ => P)
      (multivariateGaussian (0:Vec2) (S⁻¹*scoreCov σ2 r γ*S⁻¹ᵀ)) := by
  intro S
  set D : ℝ := m0*γ 0-γ 1*m1 with hD
  obtain ⟨hpsd, hscore⟩ := score_clt hξ hε hind hX hγ r
  have g0 : ∫ ω, X 1 ω*X 1 ω ∂P = γ 0 := by simpa using hγ 1 0 (by norm_num)
  have g1 : ∫ ω, X 0 ω*X 1 ω ∂P = γ 1 := by simpa using hγ 0 1 (by norm_num)
  obtain ⟨hM, hMm⟩ := avgMat_lim hξ hε hind hX hU g0 g1 hm0 hm1
  set m : Fin 4 → ℝ := ![γ 0, γ 1, m0, m1] with hm
  have hdm : detMat m = D := by simp [detMat, hm, hD]
  have hslut := hscore.continuous_comp_prodMk_of_tendstoInMeasure_const (errFun_continuous hdet) hM hMm
  -- the limit has the printed law
  have hSdet : S.det = D := by rw [Matrix.det_fin_two_of, hD]
  have hSinv : S⁻¹ = D⁻¹ • !![γ 0, -γ 1; -m1, m0] := by
    rw [Matrix.inv_def, hSdet, Ring.inverse_eq_inv', Matrix.adjugate_fin_two_of]
  have hlimfun : (fun x : Vec2 => errFun D (x, m)) = fun x => (WithLp.toLp 2 (S⁻¹ *ᵥ x.ofLp) : Vec2) := by
    funext x
    unfold errFun
    rw [show max (detMat m) (D/2) = D by rw [hdm]; exact max_eq_left (by linarith)]
    congr 1
    funext i
    rw [hSinv]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hm] <;> ring
  have hlaw : (multivariateGaussian (0:Vec2) (scoreCov σ2 r γ)).map (fun x => errFun D (id x, m)) =
      (multivariateGaussian (0:Vec2) (S⁻¹*scoreCov σ2 r γ*S⁻¹ᵀ)).map id := by
    rw [Measure.map_id, ← map_normal S⁻¹ _ hpsd]
    exact congrArg (Measure.map · _) hlimfun
  -- the estimator differs from the continuous function with vanishing probability
  have hall : ∀ᵐ ω ∂P, ∀ t : ℕ, U ((t:ℤ)+1) ω = r*U t ω+w*X ((t:ℤ)+1) ω := ae_all_iff.mpr fun t => hflow t
  have hcd : ContinuousAt detMat m := by unfold detMat; fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcd (D/2) (by positivity)
  have hsub : TendstoInMeasure P (ivError X U ε r w-fun T ω =>
      errFun D (WithLp.toLp 2 ![score r X ε T ω, score r (fun t => X (t+1)) ε T ω], avgMat X U ε T ω)) atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro e he
    have hMr := (tendstoInMeasure_iff_measureReal_norm.mp hM) δ hδ
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hMr
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hall] with ω hω hbad
    by_contra hcon
    have h1 : ‖avgMat X U ε T ω-m‖ < δ := not_le.mp hcon
    have h2 := hball (x := avgMat X U ε T ω) (by rw [dist_eq_norm]; exact h1)
    rw [hdm, Real.dist_eq] at h2
    have h3 := (abs_lt.mp h2).1
    have h4 := ivError_eq (ε := ε) hdet hT hω (by linarith)
    have h5 : e ≤ ‖(ivError X U ε r w T ω-errFun D (WithLp.toLp 2 ![score r X ε T ω, score r (fun t => X (t+1)) ε T ω],
      avgMat X U ε T ω))-0‖ := hbad
    rw [h4, sub_self, sub_zero, norm_zero] at h5
    linarith
  have hfin := tendstoInDistribution_of_tendstoInMeasure_sub (ivError X U ε r w) _ hslut hsub
    (ivError_aemeasurable hε hX.mem hU.mem r w)
  refine ⟨hfin.forall_aemeasurable, aemeasurable_id, ?_⟩
  have ht := hfin.tendsto
  have e : (⟨(multivariateGaussian (0:Vec2) (S⁻¹*scoreCov σ2 r γ*S⁻¹ᵀ)).map id,
      inferInstance⟩ : ProbabilityMeasure Vec2) =
      ⟨(multivariateGaussian (0:Vec2) (scoreCov σ2 r γ)).map (fun x => errFun D (id x, m)),
        inferInstance⟩ := Subtype.ext hlaw.symm
  rw [e]
  exact ht

end Estimator

end Paper1Revision95B
