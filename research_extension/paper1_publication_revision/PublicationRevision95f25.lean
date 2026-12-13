import PublicationRevision29
import PublicationRevision31
import PublicationRevision95f18

/-!
# Paper 1, Revision 95f25: the history record of a stationary path with normal news is jointly normal

`Paper1Revision86.passive_record_law` gives the law of the prices alone. The exhibit of two reports on one history uses
prices
together with reports of one class's flow. Here the state (price and the orders of the two classes) is any
square-integrable
solution of the recursion, over all integer dates, whose second moments are bounded over time; the news and the
reporting
errors are independent normals. Then prices and reports have exactly the law `historyRec` of `PublicationRevision95f18`.

* Part 1: a finite list of elements of the closed span of independent centered normals is jointly normal, with
  covariance
  the matrix of inner products.
* Part 2: the state is in the closed span of the news, with the covariances `lagCov`.
* Part 3: the law of the record.
-/

namespace Paper1Revision95F

open MeasureTheory ProbabilityTheory Set Filter Matrix Paper1Revision87
open scoped Topology ENNReal NNReal RealInnerProductSpace

section Space

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ## Part 1: closed spans of independent normals -/

/-- Closed span of the family `z`. -/
noncomputable def Hspan {K : Type*} (z : K → Lp ℝ 2 μ) : Submodule ℝ (Lp ℝ 2 μ) := (Submodule.span ℝ
    (range z)).topologicalClosure

omit [IsProbabilityMeasure μ] in
theorem mem_Hspan {K : Type*} (z : K → Lp ℝ 2 μ) (k : K) : z k ∈ Hspan z :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self k))

omit [IsProbabilityMeasure μ] in
theorem Hspan_lim {K : Type*} {z : K → Lp ℝ 2 μ} {f : ℕ → Lp ℝ 2 μ} {g : Lp ℝ 2 μ} (hf : ∀ n, f n ∈ Hspan z)
    (h : Tendsto f atTop (𝓝 g)) : g ∈ Hspan z :=
  (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h (Eventually.of_forall hf)

/-- Every element of the closed span is normal. -/
theorem Hspan_gaussian {K : Type*} {z : K → Lp ℝ 2 μ} (ind : iIndepFun (fun k => (z k : Ω → ℝ)) μ)
    (hg : ∀ k, HasGaussianLaw (z k : Ω → ℝ) μ) {f : Lp ℝ 2 μ} (hf : f ∈ Hspan z) : HasGaussianLaw (f : Ω → ℝ) μ := by
  have fin : ∀ g ∈ Submodule.span ℝ (range z), HasGaussianLaw (g : Ω → ℝ) μ := by
    intro g hg'
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hg'
    have ind' : iIndepFun (fun t : c.support => (z t : Ω → ℝ)) μ :=
      ind.precomp (g := fun t : c.support => (t : K)) Subtype.val_injective
    have joint := iIndepFun.hasGaussianLaw (X := fun t : c.support => (z t : Ω → ℝ)) (fun t => hg t) ind'
    let L : (c.support → ℝ) →L[ℝ] ℝ := ∑ t : c.support, c t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) t
    refine (joint.map_fun L).congr ?_
    have hmul : ∀ᵐ ω ∂μ, ∀ t : c.support, (c t • z t) ω = c t * z t ω := by
      rw [ae_all_iff]
      exact fun t => Lp.coeFn_smul _ _
    have e : c.sum (fun i a => a • z i) = ∑ t : c.support, c t • z t :=
      (Finset.sum_coe_sort c.support fun i => c i • z i).symm
    rw [e]
    filter_upwards [hmul, Lp.coeFn_fun_finsetSum Finset.univ fun t : c.support => c t • z t] with ω h1 h2
    rw [h2]
    simp only [L, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun t _ => (h1 t).symm
  have hf' : f ∈ closure (Submodule.span ℝ (range z) : Set (Lp ℝ 2 μ)) := hf
  obtain ⟨u, hu, lim⟩ := mem_closure_iff_seq_limit.1 hf'
  exact Paper1Revision29.gaussian_real_of_L2_limit μ u f lim fun n => fin _ (hu n)

/-- Mean zero passes to the closed span. -/
theorem Hspan_mean {K : Type*} {z : K → Lp ℝ 2 μ} (h0 : ∀ k, ∫ ω, z k ω ∂μ = 0) {f : Lp ℝ 2 μ} (hf : f ∈ Hspan z) :
    ∫ ω, f ω ∂μ = 0 := by
  have e : ∀ f : Lp ℝ 2 μ, ∫ ω, f ω ∂μ = ⟪Lp.const 2 μ (1 : ℝ), f⟫ := by
    intro f
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := μ) (c := (1 : ℝ))] with ω hω
    rw [hω]
    simp [RCLike.inner_apply]
  have le : Hspan z ≤ LinearMap.ker (innerSL ℝ (Lp.const 2 μ (1 : ℝ))).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℝ (Lp.const 2 μ (1 : ℝ))).isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact (e (z k)).symm.trans (h0 k)
  rw [e]
  exact le hf

/-- **Joint law of a finite list in the closed span.** -/
theorem Hspan_law {K : Type*} {z : K → Lp ℝ 2 μ} (ind : iIndepFun (fun k => (z k : Ω → ℝ)) μ)
    (hg : ∀ k, HasGaussianLaw (z k : Ω → ℝ) μ) (h0 : ∀ k, ∫ ω, z k ω ∂μ = 0) {n : ℕ} (V : Fin n → Lp ℝ 2 μ)
    (hV : ∀ i, V i ∈ Hspan z) {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef) (hin : ∀ i j, ⟪V i, V j⟫ = C i j) :
    μ.map (fun ω => WithLp.toLp 2 fun i => V i ω) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) C := by
  have hm : AEMeasurable (fun ω => fun i => V i ω) μ := AEMeasurable.of_eval fun i => (Lp.memLp (V i)).aemeasurable
  have pi : HasGaussianLaw (fun ω => fun i => V i ω) μ := by
    refine ⟨hm, isGaussian_of_isGaussian_map fun L => ?_⟩
    have hL : ∀ v : Fin n → ℝ, L v = ∑ t, L (Pi.single t 1) * v t := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      have : (Pi.single t (v t) : Fin n → ℝ) = v t • Pi.single t (1 : ℝ) := by rw [← Pi.single_smul, smul_eq_mul,
          mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    set g : Lp ℝ 2 μ := ∑ t, L (Pi.single t 1) • V t with hgdef
    have gm : g ∈ Hspan z := Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hV t)
    have ae : (g : Ω → ℝ) =ᵐ[μ] fun ω => L fun i => V i ω := by
      have hmul : ∀ᵐ ω ∂μ, ∀ t, (L (Pi.single t 1) • V t) ω = L (Pi.single t 1) * V t ω := by
        rw [ae_all_iff]
        exact fun t => Lp.coeFn_smul _ _
      filter_upwards [hmul, Lp.coeFn_fun_finsetSum Finset.univ fun t => L (Pi.single t 1) • V t] with ω h1 h2
      rw [hgdef, h2, hL]
      exact Finset.sum_congr rfl fun t _ => h1 t
    change IsGaussian ((μ.map fun ω => fun i => V i ω).map L)
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hm]
    exact ((Hspan_gaussian ind hg gm).congr ae).isGaussian_map
  have hgauss : HasGaussianLaw (fun ω => WithLp.toLp 2 fun i => V i ω) μ :=
    pi.map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  refine Paper1Revision31.centered_gaussian_record_law_of_covariance μ (fun i => V i)
      (fun i => Lp.memLp _) hgauss ?_ C hC
    fun i j => ?_
  · ext i
    let ev : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap
    change ev (∫ ω, WithLp.toLp 2 (fun i => V i ω) ∂μ) = 0
    rw [← ev.integral_comp_comm hgauss.integrable]
    exact Hspan_mean h0 (hV i)
  · rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), Hspan_mean h0 (hV i), zero_mul, sub_zero, ← hin, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [RCLike.inner_apply, mul_comm])

/-! ## Part 2: the state as a limit of linear combinations of news -/

variable {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} {G : Fin d → ℝ}

/-- Powers of a matrix that contracts a positive weight tend to zero. -/
theorem pow_tendsto_zero {v : Fin d → ℝ} {c : ℝ} (hF : ∀ i j, 0 ≤ F i j) (hv : ∀ i, 0 < v i) (hc0 : 0 ≤ c) (hc : c < 1)
    (hFv : ∀ i, ∑ j, F i j * v j ≤ c * v i) : Tendsto (fun n : ℕ => F ^ n) atTop (𝓝 0) := by
  have nn : ∀ n i j, 0 ≤ (F ^ n) i j := by
    intro n
    induction n with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hF k j)
  have up : ∀ n i, ∑ j, (F ^ n) i j * v j ≤ c ^ n * v i := by
    intro n
    induction n with
    | zero => intro i; simp [Matrix.one_apply]
    | succ n ih =>
      intro i
      calc ∑ j, (F ^ (n + 1)) i j * v j = ∑ k, (F ^ n) i k * ∑ j, F k j * v j := by
            simp only [pow_succ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
        _ ≤ ∑ k, (F ^ n) i k * (c * v k) := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hFv k) (nn n i k)
        _ = c * ∑ k, (F ^ n) i k * v k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ c * (c ^ n * v i) := mul_le_mul_of_nonneg_left (ih i) hc0
        _ = _ := by ring
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have g : Tendsto (fun n : ℕ => c ^ n * v i / v j) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc).mul_const (v i)).div_const (v j)
  refine squeeze_zero (fun n => nn n i j) (fun n => ?_) g
  rw [le_div_iff₀ (hv j)]
  exact (Finset.single_le_sum (f := fun j => (F ^ n) i j * v j) (fun k _ => mul_nonneg (nn n i k) (hv k).le)
    (Finset.mem_univ j)).trans (up n i)

variable {S : ℤ → Fin d → Lp ℝ 2 μ} {z : ℤ → Lp ℝ 2 μ}

omit [IsProbabilityMeasure μ] in
/-- `N` steps back. -/
theorem unroll (hstep : ∀ t i, S (t + 1) i = ∑ k, F i k • S t k + G i • z (t + 1)) (N : ℕ) : ∀ t i,
    S t i = ∑ k, (F ^ N) i k • S (t - N) k + ∑ j ∈ Finset.range N, (F ^ j *ᵥ G) i • z (t - j) := by
  induction N with
  | zero => intro t i; simp [Matrix.one_apply]
  | succ N ih =>
    intro t i
    have back : ∀ k, S (t - N) k = ∑ l, F k l • S (t - (N + 1 : ℕ)) l + G k • z (t - N) := by
      intro k
      have h := hstep (t - (N + 1 : ℕ)) k
      rwa [show t - ((N + 1 : ℕ) : ℤ) + 1 = t - N by push_cast; ring] at h
    rw [ih t i, Finset.sum_range_succ]
    simp only [back, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    have a : ∑ k, ∑ l, ((F ^ N) i k * F k l) • S (t - (N + 1 : ℕ)) l = ∑ l, (F ^ (N + 1)) i l • S (t -
        (N + 1 : ℕ)) l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul, pow_succ, Matrix.mul_apply]
    have b : ∑ k, ((F ^ N) i k * G k) • z (t - N) = (F ^ N *ᵥ G) i • z (t - N) := by
      rw [← Finset.sum_smul]
      rfl
    rw [a, b]
    abel

omit [IsProbabilityMeasure μ] in
/-- What a bounded solution is: the limit of the finite sums of news. -/
theorem state_limit {v : Fin d → ℝ} {c B : ℝ} (hF : ∀ i j, 0 ≤ F i j) (hv : ∀ i, 0 < v i) (hc0 : 0 ≤ c) (hc : c < 1)
    (hFv : ∀ i, ∑ j, F i j * v j ≤ c * v i) (hstep : ∀ t i, S (t + 1) i = ∑ k, F i k • S t k + G i • z (t + 1))
    (hB : ∀ t i, ‖S t i‖ ≤ B) (t : ℤ) (i : Fin d) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (F ^ j *ᵥ G) i • z (t - j)) atTop (𝓝 (S t i)) := by
  have pw := pow_tendsto_zero hF hv hc0 hc hFv
  have small : Tendsto (fun N : ℕ => ∑ k, (F ^ N) i k • S (t - N) k) atTop (𝓝 0) := by
    rw [show (0 : Lp ℝ 2 μ) = ∑ _k : Fin d, 0 by simp]
    refine tendsto_finsetSum _ fun k _ => ?_
    have e : Tendsto (fun N : ℕ => ‖(F ^ N) i k‖ * B) atTop (𝓝 0) := by
      have h := ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 pw i) k).norm).mul_const B
      simpa using h
    refine squeeze_zero_norm (fun N => ?_) e
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hB _ _) (norm_nonneg _)
  have h : (fun N : ℕ => ∑ j ∈ Finset.range N, (F ^ j *ᵥ G) i • z (t - j)) = fun N : ℕ =>
      S t i - ∑ k, (F ^ N) i k • S (t - N) k := by
    funext N
    conv_rhs => rw [unroll hstep N t i]
    rw [add_sub_cancel_left]
  rw [h]
  simpa using tendsto_const_nhds.sub small

omit [IsProbabilityMeasure μ] in
/-- Covariances of a bounded solution with unit white news: `⟪S (t + h) i, S t j⟫ = (F^h P) i j`, with `P` the solution
of
`P = F P Fᵀ + G Gᵀ`. -/
theorem state_gram {v : Fin d → ℝ} {c B : ℝ} (hF : ∀ i j, 0 ≤ F i j) (hv : ∀ i, 0 < v i) (hc0 : 0 ≤ c) (hc : c < 1)
    (hFv : ∀ i, ∑ j, F i j * v j ≤ c * v i) (hstep : ∀ t i, S (t + 1) i = ∑ k, F i k • S t k + G i • z (t + 1))
    (hB : ∀ t i, ‖S t i‖ ≤ B) (hz : ∀ s t, ⟪z s, z t⟫ = if s = t then (1 : ℝ) else 0) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P = F * P * Fᵀ + vecMulVec G G) (t : ℤ) (h : ℕ) (i j : Fin d) : ⟪S (t + h) i, S t j⟫ = (F ^ h * P) i j := by
  have lim := state_limit hF hv hc0 hc hFv hstep hB
  have pw := pow_tendsto_zero hF hv hc0 hc hFv
  have same : ∀ i j, ⟪S t i, S t j⟫ = P i j := by
    intro i j
    have l1 := (lim t i).inner (𝕜 := ℝ) (lim t j)
    have e : ∀ N : ℕ, ⟪∑ s ∈ Finset.range N, (F ^ s *ᵥ G) i • z (t - s), ∑ s ∈ Finset.range N,
        (F ^ s *ᵥ G) j • z (t - s)⟫ =
        (P - F ^ N * P * (F ^ N)ᵀ) i j := by
      intro N
      have k := congrFun (congrFun (lyap_iter hP N) i) j
      rw [Matrix.add_apply, Matrix.sum_apply] at k
      rw [Matrix.sub_apply, k, add_sub_cancel_left, sum_inner]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [inner_sum, Finset.sum_eq_single a]
      · rw [real_inner_smul_left, real_inner_smul_right, hz, ite_eq_left rfl, mul_one, vecMulVec_apply]
      · intro b _ hb
        rw [real_inner_smul_left, real_inner_smul_right, hz, ite_eq_right (by omega), mul_zero, mul_zero]
      · exact fun hn => absurd ha hn
    simp only [e] at l1
    have l2 : Tendsto (fun N : ℕ => P - F ^ N * P * (F ^ N)ᵀ) atTop (𝓝 P) := by
      have tr : Tendsto (fun N : ℕ => (F ^ N)ᵀ) atTop (𝓝 0) := by
        have := (Continuous.matrix_transpose continuous_id).tendsto (0 : Matrix (Fin d) (Fin d) ℝ) |>.comp pw
        simpa only [id, Function.comp_def, Matrix.transpose_zero] using this
      have := (pw.mul (tendsto_const_nhds (x := P))).mul tr
      simpa using tendsto_const_nhds.sub this
    exact tendsto_nhds_unique l1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 l2 i) j)
  have future : ∀ s : ℤ, t < s → ∀ j, ⟪z s, S t j⟫ = 0 := by
    intro s hs j
    refine tendsto_nhds_unique (tendsto_const_nhds.inner (lim t j)) ?_
    refine tendsto_const_nhds.congr fun N => ?_
    rw [inner_sum]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [real_inner_smul_right, hz, ite_eq_right (by omega), mul_zero]
  rw [unroll hstep h (t + h) i, inner_add_left, sum_inner, sum_inner]
  have zero : ∑ a ∈ Finset.range h, ⟪(F ^ a *ᵥ G) i • z (t + h - a), S t j⟫ = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have := Finset.mem_range.1 ha
    rw [real_inner_smul_left, future _ (by omega), mul_zero]
  rw [zero, add_zero, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, add_sub_cancel_right, same]

end Space

/-! ## Part 3: the record of prices and reports -/

/-- A stationary history of economy `e`: price and the orders of the two classes (components 0, 1, 2) solve the
recursion
at every integer date with news `ε`, have second moments bounded over time, and the news and the `k` reporting errors
are
independent normals with variances `1` and `τ²`. -/
structure IsHistory {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (e : Fin 2) (τ : ℝ) {k : ℕ} (s : ℤ → Fin 3 → Ω → ℝ)
    (ε : ℤ → Ω → ℝ) (η : Fin k → Ω → ℝ) : Prop where
  mem : ∀ t i, MemLp (s t i) 2 μ
  bounded : ∃ B : ℝ, ∀ t i, ∫ ω, s t i ω ^ 2 ∂μ ≤ B
  price : ∀ t, ∀ᵐ ω ∂μ, s (t + 1) 0 ω = 0.3 * s t 0 ω + 0.5 * (s t 1 ω + s t 2 ω) + ε (t + 1) ω
  orders : ∀ t, ∀ᵐ ω ∂μ, s (t + 1) 1 ω = ![0.5 - 0.05 / √3, 0.5 - 0.05] e * s t 1 ω + ![0.2 / 2,
      0.2 / 4] e * s (t + 1) 0 ω ∧
    s (t + 1) 2 ω = ![0.5 + 0.05 / √3, 0.5 + 0.05 / 3] e * s t 2 ω + ![0.2 / 2, 3 * 0.2 / 4] e * s (t + 1) 0 ω
  news : ∀ t, HasLaw (ε t) (gaussianReal 0 1) μ
  noise : ∀ i, HasLaw (η i) (gaussianReal 0 (Real.toNNReal (τ ^ 2))) μ
  indep : iIndepFun (Sum.elim ε η) μ

/-- **The history record is jointly normal.** The prices at `M + 5` consecutive dates and the reports (order plus
error) have
the law `historyRec`, whatever the first date `o`. -/
theorem history_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {e : Fin 2} {τ : ℝ} {k : ℕ}
    {s : ℤ → Fin 3 → Ω → ℝ} {ε : ℤ → Ω → ℝ} {η : Fin k → Ω → ℝ} (h : IsHistory μ e τ s ε η) (M : ℕ)
    (rp : Fin k → ℕ × Fin 3) (hr : ∀ i, (rp i).2 ≠ 0) (o : ℤ) :
    μ.map (fun ω => ((WithLp.toLp 2 fun i : Fin (M + 5) => s (o + i.val) 0 ω : EuclideanSpace ℝ (Fin (M + 5))),
      (WithLp.toLp 2 fun i : Fin k => s (o + (rp i).1) (rp i).2 ω + η i ω : EuclideanSpace ℝ (Fin k)))) =
      historyRec M rp τ e := by
  classical
  have ζg : ∀ a, HasGaussianLaw (Sum.elim ε η a) μ := by
    rintro (t | i)
    · exact (h.news t).hasGaussianLaw
    · exact (h.noise i).hasGaussianLaw
  have ζ2 : ∀ a, MemLp (Sum.elim ε η a) 2 μ := fun a => (ζg a).memLp_two
  have ζm : ∀ a, ∫ ω, Sum.elim ε η a ω ∂μ = 0 := by
    rintro (t | i)
    · exact ((h.news t).integral_eq).trans integral_id_gaussianReal
    · exact ((h.noise i).integral_eq).trans integral_id_gaussianReal
  set Z : ℤ ⊕ Fin k → Lp ℝ 2 μ := fun a => (ζ2 a).toLp _ with hZ
  have Zae : ∀ a, (Z a : Ω → ℝ) =ᵐ[μ] Sum.elim ε η a := fun a => (ζ2 a).coeFn_toLp
  have Zind : iIndepFun (fun a => (Z a : Ω → ℝ)) μ := h.indep.congr fun a => (Zae a).symm
  have Zg : ∀ a, HasGaussianLaw (Z a : Ω → ℝ) μ := fun a => (ζg a).congr (Zae a).symm
  have Zm : ∀ a, ∫ ω, Z a ω ∂μ = 0 := fun a => (integral_congr_ae (Zae a)).trans (ζm a)
  have inn : ∀ {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ), ⟪hf.toLp f, hg.toLp g⟫ = ∫ ω, f ω * g ω ∂μ := by
    intro f g hf hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
    rw [h1, h2]
    simp [RCLike.inner_apply, mul_comm]
  have Zorth : ∀ a b, a ≠ b → ⟪Z a, Z b⟫ = 0 := by
    intro a b hab
    rw [inn]
    refine ((h.indep.indepFun hab).integral_mul_eq_mul_integral (ζ2 a).aestronglyMeasurable
      (ζ2 b).aestronglyMeasurable).trans ?_
    rw [ζm, zero_mul]
  have Zsq : ∀ a (q : ℝ≥0), HasLaw (Sum.elim ε η a) (gaussianReal 0 q) μ → ⟪Z a, Z a⟫ = q := by
    intro a q hl
    have v := hl.variance_eq
    rw [variance_id_gaussianReal, variance_eq_sub (ζ2 a),
        ζm] at v
    rw [inn, ← v]
    simp [sq]
  have news : ∀ a b : ℤ, ⟪Z (.inl a), Z (.inl b)⟫ = if a = b then (1 : ℝ) else 0 := by
    intro a b
    split_ifs with hab
    · subst hab
      simpa using Zsq (.inl a) 1 (h.news a)
    · exact Zorth _ _ fun hc => hab (Sum.inl.inj hc)
  set S : ℤ → Fin 3 → Lp ℝ 2 μ := fun t i => (h.mem t i).toLp _ with hS
  have Sae : ∀ t i, (S t i : Ω → ℝ) =ᵐ[μ] s t i := fun t i => (h.mem t i).coeFn_toLp
  have hstep : ∀ t i, S (t + 1) i = ∑ j, ecoF e i j • S t j + ecoG e i • Z (.inl (t + 1)) := by
    intro t i
    refine Lp.ext ?_
    have hm : ∀ᵐ ω ∂μ, ∀ j, (ecoF e i j • S t j) ω = ecoF e i j * S t j ω := by
      rw [ae_all_iff]
      exact fun j => Lp.coeFn_smul _ _
    have hs : ∀ᵐ ω ∂μ, ∀ j, S t j ω = s t j ω := by
      rw [ae_all_iff]
      exact fun j => Sae t j
    filter_upwards [Sae (t + 1) i, Lp.coeFn_add (∑ j, ecoF e i j • S t j) (ecoG e i • Z (.inl (t + 1))),
      Lp.coeFn_fun_finsetSum Finset.univ fun j => ecoF e i j • S t j, hm, hs, Lp.coeFn_smul (ecoG e i) (Z (.inl
          (t + 1))),
      Zae (.inl (t + 1)), h.price t, h.orders t] with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [h1, h2, Pi.add_apply, h3, h6, Pi.smul_apply, h7]
    simp only [h4, h5, Fin.sum_univ_three, smul_eq_mul, Sum.elim_inl]
    obtain ⟨h91, h92⟩ := h9
    rw [h8] at h91 h92
    fin_cases i
    · change s (t + 1) 0 ω = _
      rw [h8]
      fin_cases e <;> simp [ecoF, ecoG, transition, loading] <;> ring
    · change s (t + 1) 1 ω = _
      rw [h91]
      fin_cases e <;> simp [ecoF, ecoG, transition, loading] <;> ring
    · change s (t + 1) 2 ω = _
      rw [h92]
      fin_cases e <;> simp [ecoF, ecoG, transition, loading] <;> ring
  obtain ⟨B, hB⟩ := h.bounded
  have nb : ∀ t i, ‖S t i‖ ≤ √B := by
    intro t i
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, inn]
    simpa only [sq] using hB t i
  obtain ⟨v, -, hv, hF, hFv⟩ := eco_contract e
  have c0 : (0 : ℝ) ≤ 0.765 := by norm_num
  have c1 : (0.765 : ℝ) < 1 := by norm_num
  have lim := state_limit (z := fun t => Z (.inl t)) hF hv c0 c1 hFv hstep nb
  have gr := state_gram (z := fun t => Z (.inl t)) hF hv c0 c1 hFv hstep nb news (statCov_eq e)
  have lag : ∀ p q : ℕ × Fin 3, ⟪S (o + p.1) p.2, S (o + q.1) q.2⟫ = lagCov e p q := by
    intro p q
    unfold lagCov
    split_ifs with hpq
    · rw [show o + (p.1 : ℤ) = o + q.1 + ((p.1 - q.1 : ℕ) : ℤ) by push_cast [hpq]; ring]
      exact gr (o + q.1) (p.1 - q.1) p.2 q.2
    · rw [real_inner_comm, show o + (q.1 : ℤ) = o + p.1 + ((q.1 - p.1 : ℕ) : ℤ) by push_cast [(not_le.1 hpq).le]; ring]
      exact gr (o + p.1) (q.1 - p.1) q.2 p.2
  have Smem : ∀ t i, S t i ∈ Hspan Z := fun t i =>
    Hspan_lim (f := fun N => ∑ j ∈ Finset.range N, (ecoF e ^ j *ᵥ ecoG e) i • Z (.inl (t - (j : ℤ))))
      (fun N => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mem_Hspan Z _)) (lim t i)
  have cross : ∀ t i a, ⟪S t i, Z (.inr a)⟫ = 0 := by
    intro t i a
    refine tendsto_nhds_unique ((lim t i).inner tendsto_const_nhds) (tendsto_const_nhds.congr fun N => ?_)
    rw [sum_inner]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [real_inner_smul_left, Zorth _ _ (by simp), mul_zero]
  have nz : ∀ a b : Fin k, ⟪Z (.inr a), Z (.inr b)⟫ = if a = b then τ ^ 2 else 0 := by
    intro a b
    split_ifs with hab
    · subst hab
      rw [Zsq (.inr a) _ (h.noise a), Real.coe_toNNReal _ (sq_nonneg τ)]
    · exact Zorth _ _ fun hc => hab (Sum.inr.inj hc)
  -- the list of variables
  set V : Fin (M + 5 + k) → Lp ℝ 2 μ := Fin.append (fun i : Fin (M + 5) => S (o + i.val) 0)
    (fun i : Fin k => S (o + (rp i).1) (rp i).2 + Z (.inr i)) with hV
  have Vmem : ∀ i, V i ∈ Hspan Z := by
    intro i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · rw [hV, Fin.append_left]
      exact Smem _ _
    · rw [hV, Fin.append_right]
      exact Submodule.add_mem _ (Smem _ _) (mem_Hspan Z _)
  have Vin : ∀ i j, ⟪V i, V j⟫ = histCov (full M rp) e τ i j := by
    intro i j
    have ne : ∀ (a : Fin (M + 5)) (b : Fin k), Fin.castAdd k a ≠ Fin.natAdd (M + 5) b := fun a b hc => by
      have := congrArg Fin.val hc
      simp at this
      omega
    have hc : ∀ (i j : Fin (M + 5 + k)) (p q : ℕ × Fin 3), full M rp i = p → full M rp j = q →
        histCov (full M rp) e τ i j = lagCov e p q + if i = j ∧ p.2 ≠ 0 then τ ^ 2 else 0 := by
      rintro i j _ _ rfl rfl
      rfl
    have f1 : ∀ a : Fin (M + 5), full M rp (Fin.castAdd k a) = (a.val, 0) := fun a => by simp [full, dates]
    have f2 : ∀ a : Fin k, full M rp (Fin.natAdd (M + 5) a) = rp a := fun a => by simp [full]
    have v1 : ∀ a : Fin (M + 5), V (Fin.castAdd k a) = S (o + a.val) 0 := fun a => by simp [hV]
    have v2 : ∀ a : Fin k, V (Fin.natAdd (M + 5) a) = S (o + (rp a).1) (rp a).2 + Z (.inr a) := fun a => by simp [hV]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> refine Fin.addCases (fun b => ?_) (fun b => ?_) j
    · rw [hc _ _ _ _ (f1 a) (f1 b), v1, v1, ite_eq_right (by simp), add_zero]
      exact lag (a.val, 0) (b.val, 0)
    · rw [hc _ _ _ _ (f1 a) (f2 b), v1, v2, ite_eq_right fun hc => ne a b hc.1, add_zero, inner_add_right, cross,
        add_zero]
      exact lag (a.val, 0) (rp b)
    · rw [hc _ _ _ _ (f2 a) (f1 b), v2, v1, ite_eq_right fun hc => ne b a hc.1.symm, add_zero, inner_add_left,
        real_inner_comm (S _ _) (Z _), cross, add_zero]
      exact lag (rp a) (b.val, 0)
    · rw [hc _ _ _ _ (f2 a) (f2 b), v2, v2, inner_add_left, inner_add_right, inner_add_right, cross,
        real_inner_comm (S _ _) (Z _), cross, nz, add_zero, zero_add, lag]
      congr 1
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hr a⟩]
      · rw [ite_eq_right hab, ite_eq_right fun hc => hab (by simpa using hc.1)]
  have law := Hspan_law Zind Zg Zm V Vmem (histCov_posSemidef (full M rp) e τ) Vin
  have mV : AEMeasurable (fun ω => (WithLp.toLp 2 fun i => V i ω : EuclideanSpace ℝ (Fin (M + 5 + k)))) μ :=
    (WithLp.measurable_toLp 2 _).comp_aemeasurable (AEMeasurable.of_eval fun i => (Lp.memLp (V i)).aemeasurable)
  unfold historyRec histLaw
  rw [← law, AEMeasurable.map_map_of_aemeasurable (measurable_split M k).aemeasurable mV]
  refine Measure.map_congr ?_
  have a1 : ∀ᵐ ω ∂μ, ∀ i : Fin (M + 5), S (o + i.val) 0 ω = s (o + i.val) 0 ω := by
    rw [ae_all_iff]
    exact fun i => Sae _ _
  have a2 : ∀ᵐ ω ∂μ, ∀ i : Fin k, (S (o + (rp i).1) (rp i).2 + Z (.inr i)) ω = s (o + (rp i).1) (rp i).2 ω + η i ω := by
    rw [ae_all_iff]
    intro i
    filter_upwards [Lp.coeFn_add (S (o + (rp i).1) (rp i).2) (Z (.inr i)), Sae (o + (rp i).1) (rp i).2, Zae (.inr i)]
      with ω b1 b2 b3
    rw [b1, Pi.add_apply, b2, b3]
    rfl
  filter_upwards [a1, a2] with ω h1 h2
  simp only [Function.comp, pick, hV, Fin.append_left, Fin.append_right, h1, h2]

end Paper1Revision95F
