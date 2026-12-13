import PublicationRevision41e
import PublicationRevision84

/-!
# Paper 1, Revision 85: records of the fixed-impact closed loop, and Theorem 7.3(iv) on the equilibrium process

Revision 82 derives the law of a record from the equilibrium equations. This file does the same for the closed loop of
the main text at fixed impact, `x_t = a x_{t-1} + κ Σ_i q_i y_{i,t-1} + ε_t`, `y_{i,t} = (1 - η_i) y_{i,t-1} + η_i x_t`
(no probes), for finitely many groups.

* `LoopPath`, `StationaryLoop`: the recursion on the whole time line, in `L²` and as processes with second moments that
  do not grow over time. `LoopPath.eq_filter`, `loopPath_exists`: uniqueness and existence.
* `StationaryLoop.record_law`: the Gaussian law of a record; `stationaryLoop_record_law` identifies it with
  `Paper1Revision41.stationaryRecordLaw`, the law used for the stationary lower bounds.
* `passive_record_rate_on_loop`: Theorem 6.2 on records of the process.
* `error_rate_on_equilibrium`: Theorem 7.3(iv) on pricing-error records of the equilibrium process, for `θ ≥ 0`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision85

universe u v

open Paper1Revision27 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34
  Paper1Revision40 Paper1Revision82 Paper1Revision83 Paper1Revision84

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The closed loop at fixed impact on the whole time line; `e` is the price innovation. -/
structure LoopPath {ι : Type*} (s : Finset ι) (q η : ι → ℝ) (a κ : ℝ) (e x : ℤ → E) (y : ι → ℤ → E) : Prop where
  price : ∀ t, x (t+1) = a • x t + κ • (∑ i ∈ s, q i • y i t) + e (t+1)
  memory : ∀ i ∈ s, ∀ t, y i (t+1) = (1-η i) • y i t + η i • x (t+1)

/-- The signals of the groups add up to the autoregression `passiveAR`. -/
theorem loop_taps {ι : Type*} (s : Finset ι) (q η : ι → ℝ) (a κ b B : ℝ) (hb1 : b < 1)
    (hr : ∀ i ∈ s, 1-η i ∈ Icc 0 b) (x : ℤ → E) (hB : ∀ t, ‖x t‖ ≤ B) (y : ι → ℤ → E)
    (hy : ∀ i ∈ s, ∀ t, y i t = ∑' j : ℕ, (η i*(1-η i)^j) • x (t-(j:ℤ))) (t : ℤ) :
    a • x t + κ • (∑ i ∈ s, q i • y i t) =
      ∑' j : ℕ, passiveAR s (fun i => q i*η i) (fun i => 1-η i) a κ j • x (t-(j:ℤ)) := by
  have hgeo (i : ι) (hi : i ∈ s) (c : ℝ) : Summable (fun j : ℕ => (c*(1-η i)^j) • x (t-(j:ℤ))) := by
    refine filter_summable (fun j => c*(1-η i)^j) ?_ x B hB t
    simp only [norm_mul, norm_pow]
    refine (summable_geometric_of_lt_one (norm_nonneg _) ?_).mul_left _
    rw [Real.norm_of_nonneg (hr i hi).1]; exact (hr i hi).2.trans_lt hb1
  let c : ι → ℝ := fun i => κ*(q i*η i)
  have h1 : κ • (∑ i ∈ s, q i • y i t) = ∑' j : ℕ, (∑ i ∈ s, c i*(1-η i)^j) • x (t-(j:ℤ)) := by
    rw [Finset.smul_sum]
    have hi (i : ι) (hi : i ∈ s) : κ • (q i • y i t) = ∑' j : ℕ, (c i*(1-η i)^j) • x (t-(j:ℤ)) := by
      rw [hy i hi t, smul_smul, ← (hgeo i hi (η i)).tsum_const_smul]
      refine tsum_congr fun j => ?_
      rw [smul_smul]; congr 1; simp only [c]; ring
    rw [Finset.sum_congr rfl hi, ← Summable.tsum_finsetSum (fun i hi => hgeo i hi (c i))]
    exact tsum_congr fun j => (Finset.sum_smul).symm
  have hs2 : Summable (fun j : ℕ => (∑ i ∈ s, c i*(1-η i)^j) • x (t-(j:ℤ))) := by
    simp_rw [Finset.sum_smul]
    exact summable_sum fun i hi => hgeo i hi (c i)
  let g : ℕ → E := fun j => (if j = 0 then a else 0) • x (t-(j:ℤ))
  have hg0 (j : ℕ) (hj : j ≠ 0) : g j = 0 := by simp [g, hj]
  have hs1 : Summable g := summable_of_ne_finset_zero (s := {0}) fun j hj => hg0 j (by simpa using hj)
  have h2 : a • x t = ∑' j, g j := by rw [tsum_eq_single 0 hg0]; simp [g]
  rw [h1, h2, ← hs1.tsum_add hs2]
  refine tsum_congr fun j => ?_
  simp only [g]
  rw [← add_smul]
  congr 1
  unfold passiveAR kernelTap
  rw [Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [c]; ring

/-- **Uniqueness.** Every bounded path of the closed loop is the causal filter of the innovations. -/
theorem LoopPath.eq_filter {ι : Type*} {s : Finset ι} {q η : ι → ℝ} {a κ : ℝ} {e x : ℤ → E} {y : ι → ℤ → E}
    (h : LoopPath s q η a κ e x y) (b m K B C : ℝ) (hb1 : b < 1) (hr : ∀ i ∈ s, 1-η i ∈ Icc 0 b) (ψ : ℕ → ℝ)
    (hst : StableTaps (passiveAR s (fun i => q i*η i) (fun i => 1-η i) a κ) ψ m)
    (hK : ∀ t, ‖e t‖ ≤ K) (hB : ∀ t, ‖x t‖ ≤ B) (hC : ∀ i ∈ s, ∀ t, ‖y i t‖ ≤ C) (t : ℤ) :
    x t = ∑' j : ℕ, ψ j • e (t-(j:ℤ)) := by
  have hy (i : ι) (hi : i ∈ s) (t : ℤ) : y i t = ∑' j : ℕ, (η i*(1-η i)^j) • x (t-(j:ℤ)) := by
    have h1 := bounded_flow_unique (1-η i) (η i) C B (by
      rw [abs_of_nonneg (hr i hi).1]; exact (hr i hi).2.trans_lt hb1) (fun t => y i (t-1)) x
      (fun t => hC i hi _) hB (fun t => by
        have := h.memory i hi (t-1)
        simpa only [add_sub_cancel_right, sub_add_cancel] using this) t
    simpa only [add_sub_cancel_right] using h1
  refine bounded_ar_unique _ ψ (1-m) B K hst.summable hst.budget (by linarith [hst.pos]) hst.response hst.zero
    hst.step e x hK hB (fun t => ?_) t
  have hp := h.price (t-1)
  rw [sub_add_cancel, loop_taps s q η a κ b B hb1 hr x hB y hy (t-1)] at hp
  rw [hp, add_comm]

/-- **Existence.** For every bounded innovation sequence the closed loop has a bounded path. -/
theorem loopPath_exists {ι : Type*} (s : Finset ι) (q η : ι → ℝ) (a κ b m K : ℝ) (e : ℤ → E) (hb1 : b < 1)
    (hr : ∀ i ∈ s, 1-η i ∈ Icc 0 b) (ψ : ℕ → ℝ)
    (hst : StableTaps (passiveAR s (fun i => q i*η i) (fun i => 1-η i) a κ) ψ m) (hK : ∀ t, ‖e t‖ ≤ K) :
    ∃ (x : ℤ → E) (y : ι → ℤ → E), LoopPath s q η a κ e x y ∧
      ∃ C, (∀ t, ‖x t‖ ≤ C) ∧ ∀ i ∈ s, ∀ t, ‖y i t‖ ≤ C := by
  let x : ℤ → E := fun t => ∑' j : ℕ, ψ j • e (t-(j:ℤ))
  let B : ℝ := (∑' j, ‖ψ j‖)*K
  have hB (t : ℤ) : ‖x t‖ ≤ B := filter_bounded ψ hst.response e K hK t
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let y : ι → ℤ → E := fun i t => ∑' j : ℕ, (η i*(1-η i)^j) • x (t-(j:ℤ))
  have hws (i : ι) (hi : i ∈ s) : Summable (fun j : ℕ => ‖η i*(1-η i)^j‖) := by
    simp only [norm_mul, norm_pow]
    refine (summable_geometric_of_lt_one (norm_nonneg _) ?_).mul_left _
    rw [Real.norm_of_nonneg (hr i hi).1]; exact (hr i hi).2.trans_lt hb1
  have hyb (i : ι) (hi : i ∈ s) (t : ℤ) : ‖y i t‖ ≤ (∑' j, ‖η i*(1-η i)^j‖)*B :=
    filter_bounded (fun j => η i*(1-η i)^j) (hws i hi) x B hB t
  have hterm (i : ι) : 0 ≤ (∑' j, ‖η i*(1-η i)^j‖)*B := mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) hB0
  refine ⟨x, y, ⟨fun t => ?_, fun i hi t => ?_⟩, B+∑ i ∈ s, (∑' j, ‖η i*(1-η i)^j‖)*B, fun t => ?_,
    fun i hi t => ?_⟩
  · rw [loop_taps s q η a κ b B hb1 hr x hB y (fun i _ t => rfl) t]
    have h1 := filter_solves_ar _ ψ hst.summable hst.response hst.zero hst.step e K hK (t+1)
    rw [add_comm (∑' j : ℕ, _) (e (t+1))]
    simpa only [add_sub_cancel_right] using h1
  · simp only [y]
    rw [(filter_summable (fun j => η i*(1-η i)^j) (hws i hi) x B hB (t+1)).tsum_eq_zero_add, add_comm]
    simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero]
    congr 1
    rw [← (filter_summable (fun j => η i*(1-η i)^j) (hws i hi) x B hB t).tsum_const_smul]
    refine tsum_congr fun j => ?_
    rw [smul_smul, pow_succ]
    congr 1
    · ring
    · congr 1; push_cast; ring
  · linarith [hB t, Finset.sum_nonneg fun i (_ : i ∈ s) => hterm i]
  · linarith [hyb i hi t, Finset.single_le_sum (fun i (_ : i ∈ s) => hterm i) hi]

end Linear

section Process

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A stationary solution of the closed loop as a process: square-integrable prices and signals that satisfy the
recursion almost surely at every date, with second moments that do not grow over time. -/
structure StationaryLoop (P : Measure Ω) {ι : Type*} (s : Finset ι) (q η : ι → ℝ) (a κ : ℝ) (e x : ℤ → Ω → ℝ)
    (y : ι → ℤ → Ω → ℝ) : Prop where
  memx : ∀ t, MemLp (x t) 2 P
  memy : ∀ i ∈ s, ∀ t, MemLp (y i t) 2 P
  price : ∀ t, ∀ᵐ ω ∂P, x (t+1) ω = a*x t ω + κ*(∑ i ∈ s, q i*y i t ω) + e (t+1) ω
  memory : ∀ i ∈ s, ∀ t, ∀ᵐ ω ∂P, y i (t+1) ω = (1-η i)*y i t ω + η i*x (t+1) ω
  bounded : ∃ C : ℝ, (∀ t, (∫ ω, (x t ω)^2 ∂P) ≤ C) ∧ ∀ i ∈ s, ∀ t, (∫ ω, (y i t ω)^2 ∂P) ≤ C

theorem StationaryLoop.toLoopPath {P : Measure Ω} {ι : Type*} {s : Finset ι} {q η : ι → ℝ} {a κ : ℝ}
    {e x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ} (h : StationaryLoop P s q η a κ e x y) (he : ∀ t, MemLp (e t) 2 P) :
    ∃ Y : ι → ℤ → Lp ℝ 2 P, LoopPath s q η a κ (fun t => (he t).toLp (e t)) (fun t => (h.memx t).toLp (x t)) Y ∧
      ∃ C, (∀ t, ‖(h.memx t).toLp (x t)‖ ≤ C) ∧ ∀ i ∈ s, ∀ t, ‖Y i t‖ ≤ C := by
  classical
  let Y : ι → ℤ → Lp ℝ 2 P := fun i t => if hi : i ∈ s then (h.memy i hi t).toLp (y i t) else 0
  have hY (i : ι) (hi : i ∈ s) (t : ℤ) : Y i t = (h.memy i hi t).toLp (y i t) := by simp [Y, hi]
  have hYae (i : ι) (hi : i ∈ s) (t : ℤ) : (Y i t : Ω → ℝ) =ᵐ[P] y i t := by
    rw [hY i hi t]; exact (h.memy i hi t).coeFn_toLp
  have hsum (t : ℤ) : ((∑ i ∈ s, q i • Y i t : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω => ∑ i ∈ s, q i*y i t ω := by
    have h1 := Lp.coeFn_fun_finsetSum s (fun i => q i • Y i t)
    have h2 : ∀ᵐ ω ∂P, ∀ i ∈ s, (q i • Y i t : Lp ℝ 2 P) ω = q i*y i t ω := by
      rw [Filter.eventually_all_finset]
      intro i hi
      filter_upwards [Lp.coeFn_smul (q i) (Y i t), hYae i hi t] with ω h3 h4
      rw [h3, Pi.smul_apply, h4, smul_eq_mul]
    filter_upwards [h1, h2] with ω h3 h4
    rw [h3]; exact Finset.sum_congr rfl h4
  refine ⟨Y, ⟨fun t => ?_, fun i hi t => ?_⟩, ?_⟩
  · apply Lp.ext
    filter_upwards [h.price t, (h.memx (t+1)).coeFn_toLp, (h.memx t).coeFn_toLp, (he (t+1)).coeFn_toLp, hsum t,
      Lp.coeFn_add (a • (h.memx t).toLp (x t) + κ • ∑ i ∈ s, q i • Y i t) ((he (t+1)).toLp (e (t+1))),
      Lp.coeFn_add (a • (h.memx t).toLp (x t)) (κ • ∑ i ∈ s, q i • Y i t),
      Lp.coeFn_smul a ((h.memx t).toLp (x t)), Lp.coeFn_smul κ (∑ i ∈ s, q i • Y i t)] with ω e1 e2 e3 e4 e5 e6 e7 e8 e9
    rw [e2, e6, Pi.add_apply, e7, Pi.add_apply, e8, e9, Pi.smul_apply, Pi.smul_apply, e3, e4, e5, e1, smul_eq_mul,
      smul_eq_mul]
  · apply Lp.ext
    filter_upwards [h.memory i hi t, hYae i hi (t+1), hYae i hi t, (h.memx (t+1)).coeFn_toLp,
      Lp.coeFn_add ((1-η i) • Y i t) (η i • (h.memx (t+1)).toLp (x (t+1))), Lp.coeFn_smul (1-η i) (Y i t),
      Lp.coeFn_smul (η i) ((h.memx (t+1)).toLp (x (t+1)))] with ω e1 e2 e3 e4 e5 e6 e7
    rw [e2, e5, Pi.add_apply, e6, e7, Pi.smul_apply, Pi.smul_apply, e3, e4, smul_eq_mul, smul_eq_mul, e1]
  · obtain ⟨C, hx, hy⟩ := h.bounded
    refine ⟨Real.sqrt C, fun t => toLp_norm_le P _ _ C (hx t), fun i hi t => ?_⟩
    rw [hY i hi t]; exact toLp_norm_le P _ _ C (hy i hi t)

/-- **The law of the record of a stationary solution of the closed loop.** -/
theorem StationaryLoop.record_law {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*} {s : Finset ι} {q η : ι → ℝ}
    {a κ b m : ℝ} {e x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ} (h : StationaryLoop P s q η a κ e x y) {σ : ℝ≥0}
    (hσ : 0 < σ) (he : GaussianShocks P e σ) (hb1 : b < 1) (hr : ∀ i ∈ s, 1-η i ∈ Icc 0 b) {ψ : ℕ → ℝ}
    (hst : StableTaps (passiveAR s (fun i => q i*η i) (fun i => 1-η i) a κ) ψ m) (n : ℕ) (offset : ℤ) :
    P.map (errorRecord x n offset) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance ψ σ)) := by
  obtain ⟨Y, hY, C, hx, hy⟩ := h.toLoopPath (shock_memLp he.law)
  have hσr : (0:ℝ) < σ := hσ
  have hpos := (Paper1Revision40c.causal_error_section_margins _ ψ n 0 m σ hst.pos hσr hst.summable hst.response
    hst.budget hst.zero hst.step).1
  rw [← Paper1Revision40.actual_error_record_law P (fun t => (shock_memLp he.law t).toLp (e t)) σ
    (lp_shock_indep he.law he.indep) (lp_shock_law he.law) ψ hst.response n offset hpos.posSemidef]
  apply Measure.map_congr
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, x (offset+i.val) ω = _ := ae_all_iff.mpr fun i =>
    (h.memx (offset+i.val)).coeFn_toLp.symm.trans (Filter.EventuallyEq.of_eq (congrArg
      (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hY.eq_filter b m _ C C hb1 hr ψ hst (shock_norm he.law) hx hy
        (offset+i.val))))
  filter_upwards [hall] with ω hω
  exact congrArg (WithLp.toLp 2) (funext hω)

/-- **The stationary lower bounds are statements about this process.** For a stable cohort economy at fixed impact the
record of every stationary solution has the law `stationaryRecordLaw`. -/
theorem stationaryLoop_record_law {K : ℕ} (a κ K1 S b : ℝ) (hκ : 0 < κ) (q rate : Fin K → ℝ)
    (hK1 : ∀ N, ∑ j ∈ Finset.range N, |CurrentMM.cohortKernel q rate j| ≤ K1) (hS : |a| + κ * K1 ≤ S) (hS1 : S < 1)
    (hb1 : b < 1) (hr : ∀ i, 1-rate i ∈ Icc 0 b) (P : Measure Ω) [IsProbabilityMeasure P] {e x : ℤ → Ω → ℝ}
    {y : Fin K → ℤ → Ω → ℝ} (h : StationaryLoop P Finset.univ q rate a κ e x y) {σ : ℝ≥0} (hσ : 0 < σ)
    (he : GaussianShocks P e σ) (n : ℕ) (offset : ℤ) :
    P.map (errorRecord x n offset) = Paper1Revision41.stationaryRecordLaw a κ q rate σ n := by
  obtain ⟨hφ, hψ, hb, hψ0, hrec⟩ := Paper1Revision41.cohort_ar_facts a κ K1 S hκ q rate hK1 hS hS1
  have hAR : Paper1Revision41.cohortAR a κ q rate =
      passiveAR Finset.univ (fun i => q i*rate i) (fun i => 1-rate i) a κ := by
    funext j
    simp only [Paper1Revision41.cohortAR, passiveAR, kernelTap, CurrentMM.cohortKernel]
  rw [hAR] at hφ hb hrec
  exact h.record_law hσ he hb1 (fun i _ => hr i) ⟨by linarith, hφ, hb, hψ, hψ0, hrec⟩ n offset

end Process

/-- **Theorem 7.3(iv) on the pricing-error record of the equilibrium process**, for every `θ ≥ 0`. -/
theorem error_rate_on_equilibrium (a t c θ b μ f δ₁ ν M U m β : ℝ) (q : ℝ≥0)
    (ha : 0 ≤ a) (ht : 0 < t) (hc : 0 < c) (hθ : 0 ≤ θ) (hb : 0 < b)
    (hf1 : f < 1) (hf : a+t < f) (hfμ : b+μ ≤ f) (hμ : 0 < μ)
    (hδ₁ : 0 < δ₁) (hν : 0 < ν) (hM : 0 < M) (hU : M ≤ U) (hm : 0 < m)
    (hq : 0 < q) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ J > 0, ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder b n,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type u} (s : Finset ι)
        (w r : ι → ℝ) (D R : ℝ) (ξ H x : ℤ → Ω → ℝ) (u : ι → ℤ → Ω → ℝ) (offset : ℤ),
      CutClass a t c θ b f δ₁ ν M U m s w r D R →
      StationaryPath P s w r a (dealerImpact a t c D) D ξ H x u → GaussianShocks P ξ q →
      P.real {ω | ¬ ∃ est, errorCutFromRecord n (fitOrder b n) hl (errorRecord x n offset ω) a θ f
          (dealerImpact a t c) = some est ∧
        |est-cutBudget a s w r R| ≤ J*Real.log n*(n:ℝ)^(-(Real.log ((b+μ)/b)/Real.log (1/b))/2)} ≤ β := by
  have hb1 : b < 1 := by linarith
  have hU0 : 0 ≤ U := hM.le.trans hU
  rcases hθ.eq_or_lt with rfl | hθ
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with n hn
    refine ⟨(fit_order_bounds b n hb hb1 hn).1, ?_⟩
    intro Ω _ P _ ι s w r D R ξ H x u offset hcl _ _
    have ht0 := (full_cut_target s w r a t c b μ M R (by linarith) hμ hM hcl.mass_low hcl.weight hcl.memory hcl.cut).2
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hempty : {ω | ¬ ∃ est, errorCutFromRecord n (fitOrder b n) (fit_order_bounds b n hb hb1 hn).1
        (errorRecord x n offset ω) a 0 f (dealerImpact a t c) = some est ∧
        |est-cutBudget a s w r R| ≤ 1*Real.log n*(n:ℝ)^(-(Real.log ((b+μ)/b)/Real.log (1/b))/2)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      refine hy ⟨a, full_cut_error_budget _ _ _ _ _ _ _, ?_⟩
      unfold cutBudget
      rw [ht0, sub_self, abs_zero]; positivity
    rw [hempty]; simpa using hβ.le
  obtain ⟨J, hJ, hev⟩ := uniform_finite_population_error_rate.{u} a t c θ b μ f δ₁ ν M U m β
    ha ht hc hθ hb hf1 hf hfμ hμ hδ₁ hν hM hU hm hβ hβ1
  refine ⟨J, hJ, hev.mono fun n hn => ?_⟩
  obtain ⟨hl, hn⟩ := hn
  refine ⟨hl, ?_⟩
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

/-- **Theorem 6.2 on records of the closed loop.** The finite-sample bound of `passive_record_rate` for the record of
any stationary solution of the recursion with finitely many groups. -/
theorem passive_record_rate_on_loop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} (s : Finset ι) (q η : ι → ℝ) (a κ m rbar Wbar β : ℝ) (σ : ℝ≥0) (n L : ℕ)
    (ha : 0 ≤ a) (hκ : 0 < κ) (hm : 0 < m) (hrbar0 : 0 ≤ rbar) (hrbar : rbar < 1)
    (hσ : 0 < σ) (hβ : 0 < β)
    (hw : ∀ i ∈ s, 0 ≤ q i*η i) (hr : ∀ i ∈ s, 1-η i ∈ Icc 0 rbar) (hW : ∑ i ∈ s, q i*η i ≤ Wbar)
    (hS : a + κ * ∑ i ∈ s, q i*η i / (1 - (1-η i)) ≤ 1 - m)
    (hL : 0 < L) (hLn : L < n) (hT : 128*(L:ℝ)^2/(m^4*β) ≤ ((n-L : ℕ) : ℝ)) {ψ : ℕ → ℝ}
    (hst : StableTaps (passiveAR s (fun i => q i*η i) (fun i => 1-η i) a κ) ψ m)
    {e x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ} (h : StationaryLoop P s q η a κ e x y) (he : GaussianShocks P e σ)
    (offset : ℤ) :
    let T : ℝ := ((n-L : ℕ) : ℝ)
    let ρL := κ*Wbar*rbar^L/(1-rbar)
    let S := a + κ * ∑ i ∈ s, q i*η i / (1 - (1-η i))
    let k : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 (fun j => kernelTap s (fun i => q i*η i) (fun i => 1-η i) j.val)
    let khat := fun y : EuclideanSpace ℝ (Fin n) => κ⁻¹ • passiveThetaFit n L hL a y
    let Shat := fun y : EuclideanSpace ℝ (Fin n) => a + ∑ j, passiveThetaFit n L hL a y j
    P.real {ω | ¬ (‖khat (errorRecord x n offset ω) - k‖ ≤
        8*Real.sqrt L/κ*(2*Real.sqrt 2/(m^2*Real.sqrt (T*β)) + ρL/m^2) ∧
      |Shat (errorRecord x n offset ω) - S| ≤ κ*Real.sqrt L*‖khat (errorRecord x n offset ω) - k‖ + ρL)} ≤ 2*β := by
  intro T ρL S k khat Shat
  have hmeas : AEMeasurable (errorRecord x n offset) P :=
    (WithLp.measurable_toLp 2 _).comp_aemeasurable
      (AEMeasurable.of_eval fun _ => (h.memx _).aestronglyMeasurable.aemeasurable)
  exact record_bound hmeas (h.record_law hσ he hrbar hr hst n offset) _ (2*β)
    (passive_record_rate s (fun i => q i*η i) (fun i => 1-η i) a κ m rbar Wbar σ β n L ha hκ hm hrbar0 hrbar hσ hβ hw hr
      hW hS hL hLn hT ψ hst.zero hst.step)

end Paper1Revision85
