import PublicationRevision95d8

/-!
# Paper 1, Revision 95D, part 9: Proposition T16.1, class-specific impact

`impactPath` is the price and the signals from zero initial states under probes `v` and news `ε`; the stationary reading
is `StationaryLoop` with contributions `κ_i q_i` and unit impact, which is the recursion of Section T16 term by term.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

open CurrentMM (mergedWeight p1_thm_merged_measure_identified)
open Paper1Revision27 (covarianceSection)
open Paper1Revision31 (innovationCovariance)
open Paper1Revision38 (causalInverse causalInverse_zero causalInverse_rec)
open Paper1Revision40 (passiveAR kernelTap)
open Paper1Revision41 (passiveBudgetFit)
open Paper1Revision82 (shock_memLp shock_norm toLp_norm_le bounded_flow_unique)
open Paper1Revision84 (GaussianShocks errorRecord)
open Paper1Revision85 (StationaryLoop LoopPath)
open Paper1Revision86 (PassiveProcess)

universe u v

section Impact

variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The impact-weighted merged weights `κ_i w_i = κ_i q_i (1 - r_i)`. -/
noncomputable def impactWeight (κ q r : ι → ℝ) (i : ι) : ℝ := κ i*(q i*(1-r i))

/-- The impact-weighted kernel `ǩ_m`. -/
noncomputable def impactTap (κ q r : ι → ℝ) (m : ℕ) : ℝ := ∑ i, impactWeight κ q r i*r i^m

/-- The price and the signals, from zero initial states, under probes `v` and news `ε`; `κ0` is the probe's impact. -/
noncomputable def impactPath (a κ0 : ℝ) (κ q r : ι → ℝ) (v ε : ℕ → ℝ) : ℕ → ℝ × (ι → ℝ)
  | 0 => (κ0*v 0+ε 0, fun i => (1-r i)*(κ0*v 0+ε 0))
  | t+1 =>
    let s := impactPath a κ0 κ q r v ε t
    let x := a*s.1+∑ i, κ i*q i*s.2 i+κ0*v (t+1)+ε (t+1)
    (x, fun i => r i*s.2 i+(1-r i)*x)

/-- The impact-weighted signed measure as a function: the total impact-weighted weight at each memory rate. -/
noncomputable def impactMeasure (κ q r : ι → ℝ) (ρ : ℝ) : ℝ := mergedWeight Finset.univ r (impactWeight κ q r) ρ

theorem impactPath_signal (a κ0 : ℝ) (κ q r : ι → ℝ) (v ε : ℕ → ℝ) (t : ℕ) (i : ι) :
    (impactPath a κ0 κ q r v ε t).2 i =
      ∑ m ∈ Finset.range (t+1), (1-r i)*r i^m*(impactPath a κ0 κ q r v ε (t-m)).1 := by
  induction t with
  | zero => simp [impactPath]
  | succ t ih =>
    rw [Finset.sum_range_succ']
    have h1 : ∑ m ∈ Finset.range (t+1), (1-r i)*r i^(m+1)*(impactPath a κ0 κ q r v ε (t+1-(m+1))).1 =
        r i*(impactPath a κ0 κ q r v ε t).2 i := by
      rw [ih, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [Nat.add_sub_add_right]; ring
    rw [h1]; simp only [pow_zero, mul_one, Nat.sub_zero]; rfl

/-- **Proposition T16.1(i), the recursion.** The pricing error obeys
`x_t = a x_{t-1} + ∑_{m < t} ǩ_m x_{t-1-m} + κ_0 v_t + ε_t`. -/
theorem appendix_T16_1_i_recursion (a κ0 : ℝ) (κ q r : ι → ℝ) (v ε : ℕ → ℝ) :
    let x := fun t => (impactPath a κ0 κ q r v ε t).1
    x 0 = κ0*v 0+ε 0 ∧ ∀ t, x (t+1) = a*x t+∑ m ∈ Finset.range (t+1), impactTap κ q r m*x (t-m)+κ0*v (t+1)+ε (t+1) := by
  refine ⟨rfl, fun t => ?_⟩
  change a*_+∑ i, κ i*q i*(impactPath a κ0 κ q r v ε t).2 i+_+_ = _
  have : ∑ i, κ i*q i*(impactPath a κ0 κ q r v ε t).2 i =
      ∑ m ∈ Finset.range (t+1), impactTap κ q r m*(impactPath a κ0 κ q r v ε (t-m)).1 := by
    simp only [impactPath_signal, impactTap, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by unfold impactWeight; ring
  rw [this]

theorem impactPath_succ (a κ0 : ℝ) (κ q r : ι → ℝ) (v ε : ℕ → ℝ) (t : ℕ) :
    (impactPath a κ0 κ q r v ε (t+1)).1 = a*(impactPath a κ0 κ q r v ε t).1+
      ∑ m ∈ Finset.range (t+1), impactTap κ q r m*(impactPath a κ0 κ q r v ε (t-m)).1+κ0*v (t+1)+ε (t+1) :=
  (appendix_T16_1_i_recursion a κ0 κ q r v ε).2 t

/-- Equal kernels give equal price paths under every probe and news path. -/
theorem impact_path_of_taps (a κ0 : ℝ) (κ q r : ι → ℝ) (κ' q' r' : ι' → ℝ) (T : ℕ)
    (h : ∀ m < T, impactTap κ q r m = impactTap κ' q' r' m) (v ε : ℕ → ℝ) :
    ∀ t ≤ T, (impactPath a κ0 κ q r v ε t).1 = (impactPath a κ0 κ' q' r' v ε t).1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    cases t with
    | zero => rfl
    | succ t =>
      rw [impactPath_succ a κ0 κ q r v ε t, impactPath_succ a κ0 κ' q' r' v ε t,
        ih t (by omega) (by omega)]
      congr 3
      exact Finset.sum_congr rfl fun m hm => by
        rw [h m (by have := Finset.mem_range.mp hm; omega), ih (t-m) (by omega) (by omega)]

/-- The kernel determines the signed measure and conversely. -/
theorem impactTap_iff_measure (κ q r : ι → ℝ) (κ' q' r' : ι' → ℝ) :
    (∀ m, impactTap κ q r m = impactTap κ' q' r' m) ↔ ∀ ρ, impactMeasure κ q r ρ = impactMeasure κ' q' r' ρ := by
  constructor
  · exact fun h => p1_thm_merged_measure_identified Finset.univ Finset.univ r _ r' _ h
  · intro h m
    exact CurrentMM.p1_weighted_sum_eq_of_mergedWeight_eq Finset.univ Finset.univ r _ r' _ (fun ρ => ρ^m) h

/-- The responses to a unit probe at date zero determine the kernel. -/
theorem taps_of_unit_probe (a κ0 : ℝ) (hκ0 : κ0 ≠ 0) (κ q r : ι → ℝ) (κ' q' r' : ι' → ℝ)
    (h : ∀ t, (impactPath a κ0 κ q r (fun t => if t = 0 then 1 else 0) (fun _ => 0) t).1 =
      (impactPath a κ0 κ' q' r' (fun t => if t = 0 then 1 else 0) (fun _ => 0) t).1) (m : ℕ) :
    impactTap κ q r m = impactTap κ' q' r' m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have h1 := h (m+1)
    rw [impactPath_succ a κ0 κ q r _ _ m, impactPath_succ a κ0 κ' q' r' _ _ m, h m,
      Finset.sum_range_succ, Finset.sum_range_succ] at h1
    have h2 : ∑ k ∈ Finset.range m, impactTap κ q r k*
        (impactPath a κ0 κ q r (fun t => if t = 0 then 1 else 0) (fun _ => 0) (m-k)).1 =
        ∑ k ∈ Finset.range m, impactTap κ' q' r' k*
          (impactPath a κ0 κ' q' r' (fun t => if t = 0 then 1 else 0) (fun _ => 0) (m-k)).1 :=
      Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk), h]
    rw [h2, Nat.sub_self, h 0] at h1
    have h3 : (impactPath a κ0 κ' q' r' (fun t => if t = 0 then 1 else 0) (fun _ => 0) 0).1 = κ0 := by
      simp [impactPath]
    rw [h3] at h1
    exact mul_right_cancel₀ hκ0 (by linarith)

/-- **Proposition T16.1(i), what prices identify.** Two economies with the same `(a, κ_0)`, any numbers of classes and
impacts of any sign: they have the same price path under every probe sequence and every news path if and only if their
signed measures `M̌` coincide, and the responses to probes alone already decide it. So the price path, and with it
its law under any law of the news, depends on the classes only through `M̌`. -/
theorem appendix_T16_1_i_identify (a κ0 : ℝ) (hκ0 : κ0 ≠ 0) (κ q r : ι → ℝ) (κ' q' r' : ι' → ℝ) :
    ((∀ v ε : ℕ → ℝ, ∀ t, (impactPath a κ0 κ q r v ε t).1 = (impactPath a κ0 κ' q' r' v ε t).1) ↔
        ∀ ρ, impactMeasure κ q r ρ = impactMeasure κ' q' r' ρ) ∧
      ((∀ v : ℕ → ℝ, ∀ t, (impactPath a κ0 κ q r v (fun _ => 0) t).1 =
          (impactPath a κ0 κ' q' r' v (fun _ => 0) t).1) ↔
        ∀ ρ, impactMeasure κ q r ρ = impactMeasure κ' q' r' ρ) := by
  have hback (h : ∀ ρ, impactMeasure κ q r ρ = impactMeasure κ' q' r' ρ) (v ε : ℕ → ℝ) (t : ℕ) :
      (impactPath a κ0 κ q r v ε t).1 = (impactPath a κ0 κ' q' r' v ε t).1 :=
    impact_path_of_taps a κ0 κ q r κ' q' r' t (fun m _ => (impactTap_iff_measure κ q r κ' q' r').mpr h m) v ε t le_rfl
  have hfwd (h : ∀ v : ℕ → ℝ, ∀ t, (impactPath a κ0 κ q r v (fun _ => 0) t).1 =
      (impactPath a κ0 κ' q' r' v (fun _ => 0) t).1) (ρ : ℝ) : impactMeasure κ q r ρ = impactMeasure κ' q' r' ρ :=
    (impactTap_iff_measure κ q r κ' q' r').mp (taps_of_unit_probe a κ0 hκ0 κ q r κ' q' r' (h _)) ρ
  exact ⟨⟨fun h => hfwd fun v => h v _, hback⟩, ⟨hfwd, fun h v => hback h v _⟩⟩

/-- **Proposition T16.1(i), impacts and weights are not identified separately.** For any `c_i ≠ 0` the economy with
impacts `κ_i/c_i` and activity weights `c_i q_i` has the same signed measure. With `c_i = -1` a trend-following class
with positive impact and a contrarian class with negative impact are exchanged. -/
theorem appendix_T16_1_i_rescale (κ q r c : ι → ℝ) (hc : ∀ i, c i ≠ 0) (ρ : ℝ) :
    impactMeasure (fun i => κ i/c i) (fun i => c i*q i) r ρ = impactMeasure κ q r ρ := by
  unfold impactMeasure; congr 1; funext i; unfold impactWeight
  have := hc i; field_simp

/-- The autoregressive coefficients of the economy. -/
noncomputable def impactAR (a : ℝ) (κ q r : ι → ℝ) : ℕ → ℝ := passiveAR Finset.univ (impactWeight κ q r) r a 1

theorem impactAR_eq (a : ℝ) (κ q r : ι → ℝ) (j : ℕ) :
    impactAR a κ q r j = (if j = 0 then a else 0)+impactTap κ q r j := by
  unfold impactAR passiveAR kernelTap impactTap; rw [one_mul]

/-- The state after a shock is the impulse response of the autoregression. -/
theorem loopState_eq_response (a : ℝ) (κ q r : ι → ℝ) (n : ℕ) :
    (loopState a (fun i => κ i*q i) r n).1 = causalInverse (impactAR a κ q r) n := by
  have h1 (n : ℕ) : loopState a (fun i => κ i*q i) r n =
      impactPath a 1 κ q r (fun t => if t = 0 then 1 else 0) (fun _ => 0) n := by
    induction n with
    | zero => simp [loopState, impactPath]
    | succ n ih => rw [loopState_succ, ih]; simp [loopStep, impactPath]
  rw [h1]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [causalInverse_zero]; simp [impactPath]
    | succ n =>
      rw [impactPath_succ a 1 κ q r _ _ n, causalInverse_rec]
      simp only [Nat.succ_ne_zero, ite_false, mul_zero, add_zero]
      have h2 : ∀ k ∈ Finset.range (n+1), impactAR a κ q r k*causalInverse (impactAR a κ q r) (n-k) =
          (if k = 0 then a*causalInverse (impactAR a κ q r) n else 0)+
            impactTap κ q r k*causalInverse (impactAR a κ q r) (n-k) := fun k _ => by
        rw [impactAR_eq]
        by_cases h : k = 0
        · subst h; simp; ring
        · simp [h]
      rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ih n (by omega)]
      congr 1
      · simp
      · exact Finset.sum_congr rfl fun k _ => by rw [ih (n-k) (by omega)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Proposition T16.1(i), the law of a stationary record.** Gaussian news, impacts of any sign and no zero of the
characteristic function in the closed disk. The law of every record of a stationary solution is the Gaussian law of the
autoregression with coefficients `a 1{j=0} + ǩ_j`, so two economies, possibly on different probability spaces, with the
same `a`, news variance and signed measure have the same law of every price record. -/
theorem appendix_T16_1_i_law [IsProbabilityMeasure P] (a : ℝ) (κ q r : ι → ℝ) (hr : ∀ i, r i ∈ Ico (0:ℝ) 1)
    (hst : ∀ z : ℂ, ‖z‖ ≤ 1 → charFn a (fun i => κ i*q i*(1-r i)) r z ≠ 0) {σ : ℝ≥0} {e x : ℤ → Ω → ℝ}
    {y : ι → ℤ → Ω → ℝ} (he : GaussianShocks P e σ)
    (hp : StationaryLoop P Finset.univ (fun i => κ i*q i) (fun i => 1-r i) a 1 e x y) (n : ℕ) (o : ℤ) :
    P.map (errorRecord x n o) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance (causalInverse (impactAR a κ q r)) σ)) := by
  obtain ⟨Y, hY, C, hx, hy⟩ := hp.toLoopPath (shock_memLp he.law)
  obtain ⟨b, hb1, hb⟩ := exists_rate_bound r hr
  set ψ := causalInverse (impactAR a κ q r)
  have hψ : Summable fun j => ‖ψ j‖ := by
    have := (loopState_summable a (fun i => κ i*q i) r hr hst).1
    simpa only [loopState_eq_response] using this
  have hcp : Paper1Revision88.CausalPair (impactAR a κ q r) ψ := by
    refine ⟨?_, hψ, causalInverse_zero _, causalInverse_rec _⟩
    exact (Paper1Revision40.passive_ar_hasSum Finset.univ (impactWeight κ q r) r a 1 fun i _ =>
      ⟨⟨(hr i).1, (hr i).2.le⟩, (hr i).2⟩).summable.norm
  have hAR : passiveAR Finset.univ (fun i => κ i*q i*(1-r i)) (fun i => 1-(1-r i)) a 1 = impactAR a κ q r := by
    unfold impactAR impactWeight; congr 1 <;> funext i <;> ring
  have hflow (i : ι) (hi : i ∈ Finset.univ) (t : ℤ) :
      Y i t = ∑' j : ℕ, ((1-r i)*(1-(1-r i))^j) • (hp.memx (t-(j:ℤ))).toLp (x (t-(j:ℤ))) := by
    have h1 := bounded_flow_unique (1-(1-r i)) (1-r i) C C (by
      rw [sub_sub_cancel, abs_of_nonneg (hr i).1]; exact (hr i).2) (fun t => Y i (t-1))
      (fun t => (hp.memx t).toLp (x t)) (fun t => hy i hi _) hx (fun t => by
        have := hY.memory i hi (t-1)
        simpa only [add_sub_cancel_right, sub_add_cancel] using this) t
    simpa only [add_sub_cancel_right] using h1
  have hfil (t : ℤ) := Paper1Revision88.bounded_ar_unique_summable hcp C (Real.sqrt σ)
    (fun t => (shock_memLp he.law t).toLp (e t)) (fun t => (hp.memx t).toLp (x t)) (shock_norm he.law) hx (fun t => by
      have h1 := hY.price (t-1)
      rw [sub_add_cancel, Paper1Revision85.loop_taps Finset.univ (fun i => κ i*q i) (fun i => 1-r i) a 1 b C hb1
        (fun i _ => by simpa using hb i) _ hx Y hflow (t-1), hAR] at h1
      rw [h1, add_comm]) t
  rw [← Paper1Revision40.actual_error_record_law P (fun t => (shock_memLp he.law t).toLp (e t)) σ
    (Paper1Revision82.lp_shock_indep he.law he.indep) (Paper1Revision82.lp_shock_law he.law) ψ hψ n o
    (Paper1Revision88.section_posSemidef ψ σ σ.2 hψ n)]
  apply Measure.map_congr
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, x (o+i.val) ω = _ := ae_all_iff.mpr fun i =>
    (hp.memx (o+i.val)).coeFn_toLp.symm.trans (Filter.EventuallyEq.of_eq (congrArg
      (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hfil (o+i.val))))
  filter_upwards [hall] with ω hω
  exact congrArg (WithLp.toLp 2) (funext hω)

/-- Equal signed measures give equal autoregressive coefficients. -/
theorem impactAR_of_measure (a : ℝ) (κ q r : ι → ℝ) (κ' q' r' : ι' → ℝ)
    (h : ∀ ρ, impactMeasure κ q r ρ = impactMeasure κ' q' r' ρ) : impactAR a κ q r = impactAR a κ' q' r' := by
  funext j; rw [impactAR_eq, impactAR_eq, (impactTap_iff_measure κ q r κ' q' r').mpr h j]

/-- The budget `Š = a + ∑_i κ_i q_i`. -/
noncomputable def impactBudget (a : ℝ) (κ q : ι → ℝ) : ℝ := a+∑ i, κ i*q i

/-- **Proposition T16.1(ii), the homogeneous reduction.** With a common impact `κ` the impact-weighted measure,
kernel and budget are `κ M`, `κ k_m` and `S`. In general the recursion is that of main-text (1) with unit impact and
activity weights `κ_i q_i`: the same processes and the same paths solve both, so for nonnegative `κ_i q_i` the
economy is one of the main text's positive economies at `(1, M̌)`. -/
theorem appendix_T16_1_ii (a κ0 : ℝ) (κ q r : ι → ℝ) (P : Measure Ω) (e x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ) :
    (∀ κc, (∀ i, κ i = κc) → (∀ ρ, impactMeasure κ q r ρ = κc*mergedWeight Finset.univ r (fun i => q i*(1-r i)) ρ) ∧
        (∀ m, impactTap κ q r m = κc*kernelTap Finset.univ (fun i => q i*(1-r i)) r m) ∧
        impactBudget a κ q = a+κc*∑ i, q i ∧
        (StationaryLoop P Finset.univ (fun i => κ i*q i) (fun i => 1-r i) a 1 e x y ↔
          StationaryLoop P Finset.univ q (fun i => 1-r i) a κc e x y)) ∧
      (∀ v ε, impactPath a κ0 κ q r v ε = impactPath a κ0 (fun _ => 1) (fun i => κ i*q i) r v ε) := by
  constructor
  · intro κc hκ
    refine ⟨fun ρ => ?_, fun m => ?_, ?_, ?_⟩
    · unfold impactMeasure mergedWeight impactWeight
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hκ]
    · unfold impactTap kernelTap impactWeight
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hκ]; ring
    · unfold impactBudget; rw [Finset.mul_sum]; simp only [hκ]
    · have key (t : ℤ) (ω : Ω) : a*x t ω+1*(∑ i, κ i*q i*y i t ω)+e (t+1) ω =
          a*x t ω+κc*(∑ i, q i*y i t ω)+e (t+1) ω := by
        rw [one_mul, Finset.mul_sum]; congr 2
        exact Finset.sum_congr rfl fun i _ => by rw [hκ]; ring
      exact ⟨fun h => ⟨h.memx, h.memy, fun t => (h.price t).mono fun ω hω => by rw [hω, key], h.memory, h.bounded⟩,
        fun h => ⟨h.memx, h.memy, fun t => (h.price t).mono fun ω hω => by rw [hω, key], h.memory, h.bounded⟩⟩
  · intro v ε
    funext t
    induction t with
    | zero => rfl
    | succ t ih => simp only [impactPath, ih, one_mul]

/-- **Proposition T16.1(iii), uniform cuts.** Scaling every flow by `θ` scales the signed measure by `θ`, and the budget
after the cut is `a + θ (Š - a)`, whatever the signs and sizes of the impacts. -/
theorem appendix_T16_1_iii (a : ℝ) (κ q r : ι → ℝ) (θ : ℝ) :
    (∀ ρ, impactMeasure κ (fun i => θ*q i) r ρ = θ*impactMeasure κ q r ρ) ∧
      impactBudget a κ (fun i => θ*q i) = a+θ*(impactBudget a κ q-a) := by
  constructor
  · intro ρ; unfold impactMeasure mergedWeight impactWeight
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  · unfold impactBudget
    rw [add_sub_cancel_left, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **Proposition T16.1(iv), halts.** Halting class `d` changes the budget by `-κ_d q_d`; it lowers the budget if and
only if `κ_d q_d > 0`, and raises it when flow and impact have opposite signs. -/
theorem appendix_T16_1_iv [DecidableEq ι] (a : ℝ) (κ q : ι → ℝ) (d : ι) :
    let after := impactBudget a κ (Function.update q d 0)
    after-impactBudget a κ q = -(κ d*q d) ∧ (after < impactBudget a κ q ↔ 0 < κ d*q d) ∧
      (κ d*q d < 0 → impactBudget a κ q < after) := by
  intro after
  have h1 : after-impactBudget a κ q = -(κ d*q d) := by
    simp only [after, impactBudget]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single d]
    · simp
    · intro i _ hi; rw [Function.update_of_ne hi]; ring
    · simp
  exact ⟨h1, by constructor <;> intro h <;> linarith, fun h => by linarith⟩

/-- The economy with the impacts of classes `i` and `j` shifted by `d/q_i` and `-d/q_j`. -/
noncomputable def shiftImpact [DecidableEq ι] (κ q : ι → ℝ) (i j : ι) (d : ℝ) : ι → ℝ :=
  Function.update (Function.update κ i (κ i+d/q i)) j (κ j-d/q j)

theorem shiftImpact_sum [DecidableEq ι] (κ q : ι → ℝ) {i j : ι} (hij : i ≠ j) (hi : q i ≠ 0) (hj : q j ≠ 0) (d : ℝ)
    (g : ι → ℝ) (hg : g i = g j) : ∑ l, shiftImpact κ q i j d l*q l*g l = ∑ l, κ l*q l*g l := by
  have h1 : ∑ l, (shiftImpact κ q i j d l*q l*g l-κ l*q l*g l) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}) fun l _ hl => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      unfold shiftImpact; rw [Function.update_of_ne hl.2, Function.update_of_ne hl.1, sub_self],
      Finset.sum_pair hij]
    unfold shiftImpact
    rw [Function.update_self, Function.update_of_ne hij, Function.update_self, hg]
    field_simp; ring
  rw [Finset.sum_sub_distrib] at h1; linarith

/-- **Proposition T16.1(v), the wedge.** Two classes `i ≠ j` share one memory rate and have `q_i, q_j ≠ 0`; further
classes are allowed. For every real `d` the economy with impacts `κ_i + d/q_i` and `κ_j - d/q_j` has the same prices
and the same signals, hence the same tagged flows `q_l y_{l,t}`, path by path under every probe and news sequence;
every stationary solution of one is a stationary solution of the other; and the budgets after a halt of class `i`
differ by `d`. -/
theorem appendix_T16_1_v [DecidableEq ι] (a κ0 : ℝ) (κ q r : ι → ℝ) (i j : ι) (hij : i ≠ j) (hr : r i = r j)
    (hi : q i ≠ 0) (hj : q j ≠ 0) (d : ℝ) :
    (∀ v ε, impactPath a κ0 (shiftImpact κ q i j d) q r v ε = impactPath a κ0 κ q r v ε) ∧
      (r i ∈ Ico (0:ℝ) 1 → ∀ {P : Measure Ω} [IsProbabilityMeasure P] (e x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ),
        (∀ t, MemLp (e t) 2 P) →
        StationaryLoop P Finset.univ (fun l => κ l*q l) (fun l => 1-r l) a 1 e x y →
        StationaryLoop P Finset.univ (fun l => shiftImpact κ q i j d l*q l) (fun l => 1-r l) a 1 e x y) ∧
      impactBudget a κ (Function.update q i 0)-impactBudget a (shiftImpact κ q i j d) (Function.update q i 0) = d := by
  refine ⟨fun v ε => ?_, fun hri P _ e x y he hp => ?_, ?_⟩
  · funext t
    have hsig (t : ℕ) : (impactPath a κ0 κ q r v ε t).2 i = (impactPath a κ0 κ q r v ε t).2 j := by
      rw [impactPath_signal, impactPath_signal, hr]
    induction t with
    | zero => rfl
    | succ t ih => simp only [impactPath, ih]; rw [shiftImpact_sum κ q hij hi hj d _ (hsig t)]
  · -- two bounded signals with one memory rate agree almost surely
    obtain ⟨C, hCx, hCy⟩ := hp.bounded
    have hL := loopPath_toLp he hp
    have hrep (l : ι) (hl : r l = r i) (t : ℤ) := bounded_flow_unique (r i) (1-r i) (Real.sqrt C) (Real.sqrt C) (by
        rw [abs_of_nonneg hri.1]; exact hri.2) (fun t => (hp.memy l (Finset.mem_univ l) (t-1)).toLp (y l (t-1)))
      (fun t => (hp.memx t).toLp (x t)) (fun t => toLp_norm_le P _ _ C (hCy l (Finset.mem_univ l) _))
      (fun t => toLp_norm_le P _ _ C (hCx t)) (fun t => by
        have := hL.memory l (Finset.mem_univ l) (t-1)
        simp only [sub_sub_cancel, hl, sub_add_cancel] at this
        simpa only [add_sub_cancel_right] using this) t
    have hsig (t : ℤ) : y i t =ᵐ[P] y j t := by
      have h1 := (hrep i rfl t).trans (hrep j hr.symm t).symm
      simp only [add_sub_cancel_right] at h1
      exact (MemLp.toLp_eq_toLp_iff _ _).mp h1
    refine ⟨hp.memx, hp.memy, fun t => ?_, hp.memory, hp.bounded⟩
    filter_upwards [hp.price t, hsig t] with ω h1 h2
    rw [h1, shiftImpact_sum κ q hij hi hj d (fun l => y l t ω) h2]
  · unfold impactBudget
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · unfold shiftImpact; rw [Function.update_of_ne hij.symm, Function.update_self]; field_simp; ring
    · intro l _ hl
      by_cases h : l = i
      · subst h; simp
      · unfold shiftImpact; rw [Function.update_of_ne hl, Function.update_of_ne h, Function.update_of_ne h]; ring
    · simp

/-- Tagged flows and prices under a unit probe at date zero, at dates `0` and `1`: they determine each class's merged
weight, and its memory rate when the weight is not zero. -/
theorem flows_identify (a κ0 : ℝ) (hκ0 : κ0 ≠ 0) (κ q r κ' q' r' : ι → ℝ)
    (h : ∀ (v : ℕ → ℝ) (t : ℕ), (impactPath a κ0 κ q r v (fun _ => 0) t).1 =
      (impactPath a κ0 κ' q' r' v (fun _ => 0) t).1 ∧ ∀ i, q i*(impactPath a κ0 κ q r v (fun _ => 0) t).2 i =
        q' i*(impactPath a κ0 κ' q' r' v (fun _ => 0) t).2 i) (i : ι) :
    q i*(1-r i) = q' i*(1-r' i) ∧ (q i*(1-r i) ≠ 0 → r i = r' i) := by
  set v : ℕ → ℝ := fun t => if t = 0 then 1 else 0
  have h0 := (h v 0).2 i
  have h1 := (h v 1).2 i
  have hx0 : (impactPath a κ0 κ q r v (fun _ => 0) 0).1 = κ0 := by simp [impactPath, v]
  have hx0' : (impactPath a κ0 κ' q' r' v (fun _ => 0) 0).1 = κ0 := by simp [impactPath, v]
  rw [impactPath_signal, impactPath_signal] at h0 h1
  simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one, Nat.sub_zero, hx0, hx0'] at h0
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one, pow_one,
    Nat.sub_zero, Nat.sub_self, hx0, hx0', ← (h v 1).1] at h1
  have hw : q i*(1-r i) = q' i*(1-r' i) := mul_right_cancel₀ hκ0 (by linarith)
  refine ⟨hw, fun hne => ?_⟩
  set X := (impactPath a κ0 κ q r v (fun _ => 0) 1).1
  have h2 : (q i*(1-r i)*κ0)*(r i-r' i) = 0 := by linear_combination h1-X*hw-r' i*κ0*hw
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 (mul_ne_zero hne hκ0)
  · linarith

/-- **Proposition T16.1(v), common impact.** With common impacts `κ_c`, `κ_c'` and a nonzero total merged weight, the
record of prices and tagged flows under every probe sequence identifies every contribution: `κ_c q_i = κ_c' q'_i`. -/
theorem appendix_T16_1_v_common (a κ0 : ℝ) (hκ0 : κ0 ≠ 0) (κc κc' : ℝ) (q r q' r' : ι → ℝ) (hr : ∀ i, r i < 1)
    (hr' : ∀ i, r' i < 1) (hW : ∑ i, q i*(1-r i) ≠ 0)
    (h : ∀ (v : ℕ → ℝ) (t : ℕ), (impactPath a κ0 (fun _ => κc) q r v (fun _ => 0) t).1 =
      (impactPath a κ0 (fun _ => κc') q' r' v (fun _ => 0) t).1 ∧
        ∀ i, q i*(impactPath a κ0 (fun _ => κc) q r v (fun _ => 0) t).2 i =
          q' i*(impactPath a κ0 (fun _ => κc') q' r' v (fun _ => 0) t).2 i) (i : ι) : κc*q i = κc'*q' i := by
  have hfl (i : ι) := flows_identify a κ0 hκ0 _ q r _ q' r' h i
  have hk := taps_of_unit_probe a κ0 hκ0 (fun _ => κc) q r (fun _ => κc') q' r' (fun t => (h _ t).1) 0
  unfold impactTap impactWeight at hk
  simp only [pow_zero, mul_one, ← Finset.mul_sum] at hk
  rw [Finset.sum_congr rfl fun i _ => (hfl i).1.symm] at hk
  have hκ : κc = κc' := mul_right_cancel₀ hW hk
  have h1 := hfl i
  have e1 : (1:ℝ)-r i ≠ 0 := by linarith [hr i]
  have e2 : (1:ℝ)-r' i ≠ 0 := by linarith [hr' i]
  rw [← hκ]
  by_cases h0 : q i*(1-r i) = 0
  · have q0 : q i = 0 := by simpa [e1] using h0
    have q0' : q' i = 0 := by have := h1.1.symm.trans h0; simpa [e2] using this
    rw [q0, q0']
  · have h2 := h1.2 h0
    have h3 := h1.1
    rw [← h2] at h3
    rw [mul_right_cancel₀ e1 h3]

/-- **Proposition T16.1(v), distinct memory rates.** If the memory rates are distinct and every impact-weighted
weight is nonzero, prices and tagged flows under every probe sequence identify every impact `κ_i`. -/
theorem appendix_T16_1_v_distinct (a κ0 : ℝ) (hκ0 : κ0 ≠ 0) (κ q r κ' q' r' : ι → ℝ) (hinj : Function.Injective r)
    (hne : ∀ i, impactWeight κ q r i ≠ 0)
    (h : ∀ (v : ℕ → ℝ) (t : ℕ), (impactPath a κ0 κ q r v (fun _ => 0) t).1 =
      (impactPath a κ0 κ' q' r' v (fun _ => 0) t).1 ∧ ∀ i, q i*(impactPath a κ0 κ q r v (fun _ => 0) t).2 i =
        q' i*(impactPath a κ0 κ' q' r' v (fun _ => 0) t).2 i) (i : ι) : κ i = κ' i := by
  have hfl (i : ι) := flows_identify a κ0 hκ0 κ q r κ' q' r' h i
  have hw (i : ι) : q i*(1-r i) ≠ 0 := fun h0 => hne i (by unfold impactWeight; rw [h0, mul_zero])
  have hrr : r' = r := funext fun i => ((hfl i).2 (hw i)).symm
  have hk (m : ℕ) : ∑ i, impactWeight κ q r i*r i^m = ∑ i, impactWeight κ' q' r' i*r i^m := by
    have := taps_of_unit_probe a κ0 hκ0 κ q r κ' q' r' (fun t => (h _ t).1) m
    unfold impactTap at this; rwa [hrr] at this ⊢
  have h1 := p1_thm_merged_measure_identified Finset.univ Finset.univ r _ r _ hk (r i)
  have hfil : Finset.univ.filter (fun j => r j = r i) = {i} := by
    ext j; simp [hinj.eq_iff]
  unfold mergedWeight at h1
  rw [hfil, Finset.sum_singleton, Finset.sum_singleton] at h1
  unfold impactWeight at h1
  rw [← (hfl i).1] at h1
  exact mul_right_cancel₀ (hw i) h1

/-- **Proposition T16.1(vi), necessity of `Š < 1`.** With news of positive variance, uncorrelated with earlier prices
and signals, a stationary law exists only if `Š < 1`, for impacts of any sign. -/
theorem appendix_T16_1_vi_necessary [IsProbabilityMeasure P] (a : ℝ) (κ q r : ι → ℝ)
    (hr : ∀ i, r i ∈ Ico (0:ℝ) 1) {v : ℝ} (hv : 0 < v) {e x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ} (he : WhiteShocks P e v)
    (hp : StationaryLoop P Finset.univ (fun i => κ i*q i) (fun i => 1-r i) a 1 e x y) (hn : ShocksAreNews P e x y) :
    impactBudget a κ q < 1 := by
  by_contra h
  push Not at h
  obtain ⟨z, hz, h0⟩ := zero_of_budget a (fun i => κ i*q i) r hr h
  exact noZero_of_stationary a _ r hr hv he hp hn z (by
    rw [Complex.norm_real, Real.norm_of_nonneg hz.1.le]; exact hz.2) h0

/-- **Proposition T16.1(vi), the condition.** A stationary law (a stationary solution whose shocks are news) exists
if and only if `1 - z (a + ∑_m ǩ_m z^m)` has no zero in `|z| ≤ 1`; on the closed disk the series converges to the
rational function used here. -/
theorem appendix_T16_1_vi_iff [IsProbabilityMeasure P] (a : ℝ) (κ q r : ι → ℝ) (hr : ∀ i, r i ∈ Ico (0:ℝ) 1) {v : ℝ}
    (hv : 0 < v) {e : ℤ → Ω → ℝ} (he : WhiteShocks P e v) :
    ((∃ (x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ), StationaryLoop P Finset.univ (fun i => κ i*q i) (fun i => 1-r i) a 1
        e x y ∧
        ShocksAreNews P e x y) ↔ ∀ z : ℂ, ‖z‖ ≤ 1 → 1-z*(a+∑' m : ℕ, (impactTap κ q r m:ℂ)*z^m) ≠ 0) := by
  have key (z : ℂ) (hz : ‖z‖ ≤ 1) :
      1-z*(a+∑' m : ℕ, (impactTap κ q r m:ℂ)*z^m) = charFn a (fun i => κ i*q i*(1-r i)) r z := by
    have h1 := (gainFn_hasSum a (impactWeight κ q r) r hr z hz).tsum_eq
    have h2 : impactWeight κ q r = fun i => κ i*q i*(1-r i) := funext fun i => by unfold impactWeight; ring
    unfold impactTap charFn
    rw [h1, add_sub_cancel, h2]
  constructor
  · rintro ⟨x, y, hp, hn⟩ z hz
    rw [key z hz]; exact noZero_of_stationary a _ r hr hv he hp hn z hz
  · intro h
    exact stationary_exists_of_noZero a (fun i => κ i*q i) r hr (fun z hz => by rw [← key z hz]; exact h z hz) he

/-- **Proposition T16.1(vi), `Š < 1` is not sufficient.** With `a = 0` and one class with memory rate `1/2` and
impact-weighted weight `-2` the budget is `-4`, and the characteristic function has a zero in `(-1, 0)`, so no
stationary law exists. -/
theorem appendix_T16_1_vi_insufficient :
    impactBudget 0 (fun _ : Fin 1 => (-4:ℝ)) (fun _ => 1) = -4 ∧
      impactWeight (fun _ : Fin 1 => (-4:ℝ)) (fun _ => 1) (fun _ => 1/2) = (fun _ => -2) ∧
      ∃ z ∈ Ioo (-1:ℝ) 0, charFn 0 (fun _ : Fin 1 => (-4:ℝ)*1*(1-1/2)) (fun _ => 1/2) z = 0 := by
  refine ⟨by simp [impactBudget], by funext i; simp [impactWeight]; norm_num, -2/3, by norm_num, ?_⟩
  unfold charFn gainFn
  push_cast
  simp only [Finset.univ_unique, Finset.sum_singleton]
  norm_num

/-- The economy of `appendix_T16_1_vi_insufficient` has no stationary law although its budget is `-4`. -/
theorem appendix_T16_1_vi_insufficient_law [IsProbabilityMeasure P] {v : ℝ} (hv : 0 < v) {e : ℤ → Ω → ℝ}
    (he : WhiteShocks P e v) : ¬∃ (x : ℤ → Ω → ℝ) (y : Fin 1 → ℤ → Ω → ℝ),
      StationaryLoop P Finset.univ (fun _ => (-4:ℝ)*1) (fun _ => 1-1/2) 0 1 e x y ∧ ShocksAreNews P e x y := by
  rintro ⟨x, y, hp, hn⟩
  obtain ⟨-, -, z, hz, h0⟩ := appendix_T16_1_vi_insufficient
  exact noZero_of_stationary 0 (fun _ : Fin 1 => (-4:ℝ)*1) (fun _ => 1/2) (fun _ => by norm_num) hv he hp hn z (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hz.1, hz.2]) h0

/-- **Proposition T16.1(vi), the small-gain condition.** If `sup_ω |a + ∑_m ǩ_m e^{-iωm}| < 1` the economy is stable,
and it stays stable under every uniform cut: the characteristic function of the cut economy has no zero in the closed
disk. With `appendix_T16_1_vi_iff` a stationary law exists. -/
theorem appendix_T16_1_vi_smallGain (a : ℝ) (ha : a ∈ Ico (0:ℝ) 1) (κ q r : ι → ℝ) (hr : ∀ i, r i ∈ Ico (0:ℝ) 1)
    (s : ℝ) (hs : s < 1)
    (h : ∀ ω : ℝ, ‖(a:ℂ)+∑' m : ℕ, (impactTap κ q r m:ℂ)*(Complex.exp (-(ω*Complex.I)))^m‖ ≤ s) (θ : ℝ)
    (hθ : θ ∈ Icc (0:ℝ) 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    1-z*(a+∑' m : ℕ, (impactTap κ (fun i => θ*q i) r m:ℂ)*z^m) ≠ 0 := by
  have h1 (z : ℂ) (hz : ‖z‖ = 1) : ‖gainFn a (impactWeight κ q r) r z‖ < 1 := by
    obtain ⟨ω, hω⟩ := (Complex.norm_eq_one_iff z).mp hz
    have h2 := h (-ω)
    have h3 := (gainFn_hasSum a (impactWeight κ q r) r hr z hz.le).tsum_eq
    rw [show Complex.exp (-(((-ω : ℝ):ℂ)*Complex.I)) = z by rw [← hω]; push_cast; congr 1; ring] at h2
    unfold impactTap at h2
    rw [h3, add_sub_cancel] at h2
    exact h2.trans_lt hs
  have h4 := (gainFn_hasSum a (impactWeight κ (fun i => θ*q i) r) r hr z hz).tsum_eq
  have h5 : impactWeight κ (fun i => θ*q i) r = fun i => θ*impactWeight κ q r i :=
    funext fun i => by unfold impactWeight; ring
  unfold impactTap
  rw [h4, add_sub_cancel, h5]
  exact noZero_of_smallGain a ha _ r hr h1 θ hθ z hz

end Impact

/-- **Proposition T16.1(iii), the rate.** With nonnegative impact-weighted activity the budget after the cut `θ` is
estimated from one passive record by `a + θ (Ŝ - a)`, at the length of Main Theorem 7.1(i); the constants are fixed
before the economy. -/
theorem appendix_T16_1_iii_rate (m rbar Wbar : ℝ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L : ℕ, ∃ hL : 0 < L, ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ T : ℕ, C*(ε^2)⁻¹*β⁻¹*(1+Real.log (1/ε))^2 ≤ T →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type u} [Fintype ι]
        (κ q r : ι → ℝ) (a θ : ℝ) (σ : ℝ≥0) (e x : ℤ → Ω → ℝ) (y : ι → ℤ → Ω → ℝ) (o : ℤ),
      0 ≤ a → θ ∈ Icc (0:ℝ) 1 → 0 < σ → (∀ i, 0 ≤ κ i*q i) → (∀ i, r i ∈ Icc 0 rbar) →
      ∑ i, impactWeight κ q r i ≤ Wbar → impactBudget a κ q ≤ 1-m →
      StationaryLoop P Finset.univ (fun i => κ i*q i) (fun i => 1-r i) a 1 e x y → GaussianShocks P e σ →
      P.real {ω | ε < |(a+θ*(passiveBudgetFit (T+L) L hL a (errorRecord x (T+L) o ω)-a))-
        impactBudget a κ (fun i => θ*q i)|} ≤ 2*β := by
  obtain ⟨C, hC, hmain⟩ := Paper1Revision86.main_7_1_i_rate.{u, v} 1 m rbar Wbar one_pos hm hr0 hr1 hW
  refine ⟨C, hC, fun ε h1 h2 => ?_⟩
  obtain ⟨L, hL, hLm⟩ := hmain ε h1 h2
  refine ⟨L, hL, fun β h3 h4 T hT Ω _ P _ ι _ κ q r a θ σ e x y o ha hθ hσ hq hr hWt hS hp he => ?_⟩
  have hri (i : ι) : 0 < 1-r i := by linarith [(hr i).2]
  have e1 (i : ι) : impactWeight κ q r i/(1-r i) = κ i*q i := by
    unfold impactWeight; have := (hri i).ne'; field_simp
  have hbud : a+1*∑ i, impactWeight κ q r i/(1-r i) = impactBudget a κ q := by
    rw [one_mul]; unfold impactBudget; simp only [e1]
  have hproc : PassiveProcess P Finset.univ (impactWeight κ q r) r a 1 e x :=
    ⟨y, by simpa only [e1] using hp⟩
  have hfin := hLm β h3 h4 T hT P Finset.univ (impactWeight κ q r) r a σ e x o ha hσ
    (fun i _ => by unfold impactWeight; rw [← mul_assoc]; exact mul_nonneg (hq i) (hri i).le) (fun i _ => hr i) hWt
    (by rw [hbud]; exact hS) hproc he
  rw [hbud] at hfin
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hfin
  intro ω hω
  simp only [mem_ofPred_eq] at hω ⊢
  rw [(appendix_T16_1_iii a κ q r θ).2] at hω
  rw [show a+θ*(passiveBudgetFit (T+L) L hL a (errorRecord x (T+L) o ω)-a)-(a+θ*(impactBudget a κ q-a)) =
    θ*(passiveBudgetFit (T+L) L hL a (errorRecord x (T+L) o ω)-impactBudget a κ q) by ring, abs_mul,
    abs_of_nonneg hθ.1] at hω
  exact hω.trans_le (mul_le_of_le_one_left (abs_nonneg _) hθ.2)

end Paper1Revision95D
