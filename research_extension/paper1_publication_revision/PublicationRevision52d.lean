import PublicationRevision52a
import CurrentProofs.Paper1KCohortUniform

/-!
# Paper 1, revision 52d: Corollary S10.3 (`n:sep`) with both input bounds proved

Online Supplement, Corollary `n:sep`: in the tap-measurement experiment of Theorem `thm:questions`, over `K`-group
populations with memory spacing `Δη`, the ratio of experiments needed to recover group weights within a fixed
fraction of total weight to the experiments needed to certify `F_g` within `ε` is at least
`c ε² (Δη)^-(4K-2)`, diverging as `Δη → 0`. `Paper1Revision8.sep_ratio` and `sep_unbounded` took the two counts as
hypotheses. Here both are proved for the experiment of `thm:questions`: `N` independent experiments, each returning
the first `T` kernel taps `k_0, …, k_{T-1}` with independent `N(0, σ²)` noise (`tapLaw`).

* Lower bound (`pair_tap_kl_le`, `pair_tap_test_lower`, `weights_recovery_lower`, `weights_recovery_count`): the
  binomial hard pair with `K = L + 1` groups at memories `c + Δη sᵢ` (`r_c = c`, `Δη = d`, as in
  `CurrentMM.p1_thm_kcohort_lower_bound_uniform`) has kernel taps within `2 W d^(2K-1)/(1 - (c + d))^(2K)` in `ℓ¹`
  over all lags (`CurrentMM.p1_kc_kernel_gap_l1`), hence in `ℓ²`; the divergence of `N` experiments is additive
  (`CurrentMM.p1_repeated_record_kl`); with Pinsker (`CurrentMM.p1_test_error_kl_lower_bound_general`) any procedure
  that recovers the weights within `φ W` (`φ < (K-1)/4^(K-1)`) with probability `1 - α` under both members needs
  `N ≥ (1 - 2α)² σ² (1 - (c + d))^(4K) W^-2 d^-(4K-2)`, for every depth `T`.
* Upper bound (`linEstimate_law`, `linEstimate_tail`, `certifies_linear`): the linear estimate of
  `F = ∑_{t<T} coef_t k_t` is exactly Gaussian, `N(F, σ² ‖coef‖²/N)`, so `N ≥ 2 σ² ‖coef‖² log(1/α) ε^-2`
  experiments certify `F` within `ε` at level `1 - α` for every population (Gaussian tail of revision 52a).
* `sep_composed`, `sep_bound_unbounded`: the corollary.
-/

namespace Paper1Revision52

open MeasureTheory ProbabilityTheory InformationTheory Real Set Finset CurrentMM
open scoped ENNReal NNReal

section Separation

/-- Law of the tap-measurement experiment of Theorem `thm:questions`: `N` independent experiments, each returning the
first `T` kernel taps of `k` with independent `N(0, σ²)` noise (coordinates flattened as in `p1RepeatedMean`). -/
noncomputable def tapLaw (N T : ℕ) (k : ℕ → ℝ) (σ2 : ℝ≥0) : Measure (ObservationRecord (N * T)) :=
  gaussianRecordLaw (N * T) (p1RepeatedMean N T k) σ2

instance tapLaw_isProbabilityMeasure (N T : ℕ) (k : ℕ → ℝ) (σ2 : ℝ≥0) :
    IsProbabilityMeasure (tapLaw N T k σ2) :=
  gaussian_record_probability _ _ _

/-! #### The hard pair -/

/-- Weights of the first member of the binomial hard pair, `W C(2L+1, 2i+1)/2^(2L)` (`K = L + 1` groups). -/
noncomputable def pairWeightA (L : ℕ) (W : ℝ) (i : Fin (L + 1)) : ℝ :=
  W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L)

/-- Weights of the second member, `W C(2L+1, 2i)/2^(2L)`. -/
noncomputable def pairWeightB (L : ℕ) (W : ℝ) (i : Fin (L + 1)) : ℝ :=
  W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L)

/-- Normalized memory positions of the first member (odd grid nodes, increasing in `i`). -/
noncomputable def pairNodeA (L : ℕ) (i : Fin (L + 1)) : ℝ := gridNode L (2 * (i : ℕ) + 1)

/-- Normalized memory positions of the second member (even grid nodes, increasing in `i`). -/
noncomputable def pairNodeB (L : ℕ) (i : Fin (L + 1)) : ℝ := gridNode L (2 * (i : ℕ))

/-- Kernel taps `k_m = ∑ᵢ wᵢ rᵢ^m` of the first member, memories `rᵢ = c + d sᵢ`. -/
noncomputable def pairTapsA (L : ℕ) (W c d : ℝ) (m : ℕ) : ℝ := mgKernel univ (pairWeightA L W) (pairNodeA L) c d m

/-- Kernel taps of the second member. -/
noncomputable def pairTapsB (L : ℕ) (W c d : ℝ) (m : ℕ) : ℝ := mgKernel univ (pairWeightB L W) (pairNodeB L) c d m

/-- Both members are `K`-group populations (`K = L + 1`) with positive weights of total `W` and memories in
`[c - d, c + d]`. -/
theorem pair_in_class (L : ℕ) (W c d : ℝ) (hW : 0 < W) (hd : 0 ≤ d) :
    (∀ i, 0 < pairWeightA L W i ∧ c - d ≤ c + d * pairNodeA L i ∧ c + d * pairNodeA L i ≤ c + d) ∧
    (∀ i, 0 < pairWeightB L W i ∧ c - d ≤ c + d * pairNodeB L i ∧ c + d * pairNodeB L i ≤ c + d) ∧
    ∑ i, pairWeightA L W i = W ∧ ∑ i, pairWeightB L W i = W := by
  have hm := p1_gm_pair_mass L W
  refine ⟨fun i => ?_, fun i => ?_, hm.1, hm.2⟩
  · have hs := abs_le.mp (p1_gridNode_abs_le L (2 * (i : ℕ) + 1) (by omega))
    have hc : 0 < ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    refine ⟨by unfold pairWeightA; positivity, ?_, ?_⟩
    · unfold pairNodeA; nlinarith [hs.1]
    · unfold pairNodeA; nlinarith [hs.2]
  · have hs := abs_le.mp (p1_gridNode_abs_le L (2 * (i : ℕ)) (by omega))
    have hc : 0 < ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    refine ⟨by unfold pairWeightB; positivity, ?_, ?_⟩
    · unfold pairNodeB; nlinarith [hs.1]
    · unfold pairNodeB; nlinarith [hs.2]

/-- **Tap gap of the hard pair.** Over any number `T` of lags, `∑_{t<T} |k_t - k'_t| ≤ 2 W d^(2K-1)/(1 - (c + d))^(2K)`
(`K = L + 1`), from `CurrentMM.p1_kc_kernel_gap_l1`. -/
theorem pair_taps_gap_l1 (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd0 : 0 < c + d) (hcd : c + d < 1)
    (hW : 0 ≤ W) (T : ℕ) :
    ∑ t ∈ range T, |pairTapsA L W c d t - pairTapsB L W c d t| ≤
      2 * W * d ^ (2 * L + 1) / (1 - (c + d)) ^ (2 * L + 1 + 1) := by
  have hmass := p1_gm_pair_mass L W
  have hwA : ∀ i ∈ (univ : Finset (Fin (L + 1))), 0 ≤ pairWeightA L W i := fun i _ => by
    unfold pairWeightA; positivity
  have hwB : ∀ i ∈ (univ : Finset (Fin (L + 1))), 0 ≤ pairWeightB L W i := fun i _ => by
    unfold pairWeightB; positivity
  have hsA : ∀ i ∈ (univ : Finset (Fin (L + 1))), |pairNodeA L i| ≤ 1 := fun i _ =>
    p1_gridNode_abs_le L _ (by omega)
  have hsB : ∀ i ∈ (univ : Finset (Fin (L + 1))), |pairNodeB L i| ≤ 1 := fun i _ =>
    p1_gridNode_abs_le L _ (by omega)
  have hWA : ∑ i ∈ (univ : Finset (Fin (L + 1))), pairWeightA L W i ≤ W := hmass.1.le
  have hWB : ∑ i ∈ (univ : Finset (Fin (L + 1))), pairWeightB L W i ≤ W := hmass.2.le
  have hmom : ∀ j < 2 * L + 1, mgMoment univ (pairWeightA L W) (pairNodeA L) j =
      mgMoment univ (pairWeightB L W) (pairNodeB L) j := by
    intro j hj
    simp only [mgMoment, pairWeightA, pairWeightB, pairNodeA, pairNodeB]
    exact p1_gm_pair_moments L W j hj
  exact p1_kc_kernel_gap_l1 univ univ _ _ _ _ c d W (2 * L + 1) hc hd hcd0 hcd hwA hwB hsA hsB hWA hWB hmom T

/-- The `ℓ¹` tap-gap constant `E = 2 W d^(2K-1)/(1 - (c + d))^(2K)`, `K = L + 1`. -/
noncomputable def pairGap (L : ℕ) (W c d : ℝ) : ℝ := 2 * W * d ^ (2 * L + 1) / (1 - (c + d)) ^ (2 * L + 1 + 1)

/-- **Divergence of the tap experiment on the hard pair.** By additivity over coordinates and experiments,
`KL ≤ N E²/(2σ²)` for every depth `T`. -/
theorem pair_tap_kl_le (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd0 : 0 < c + d) (hcd : c + d < 1)
    (hW : 0 ≤ W) (N T : ℕ) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) :
    klDiv (tapLaw N T (pairTapsA L W c d) σ2) (tapLaw N T (pairTapsB L W c d) σ2) ≤
      ENNReal.ofReal ((N : ℝ) * pairGap L W c d ^ 2 / (2 * σ2)) := by
  unfold tapLaw
  rw [p1_repeated_record_kl N T _ _ σ2 hσ]
  apply ENNReal.ofReal_le_ofReal
  have hgap := pair_taps_gap_l1 L W c d hc hd hcd0 hcd hW T
  have hsq : ∑ t ∈ range T, (pairTapsA L W c d t - pairTapsB L W c d t) ^ 2 ≤ pairGap L W c d ^ 2 :=
    (p1_sq_sum_le_sq_abs_sum _ _).trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hgap 2)
  have hσpos : (0 : ℝ) < σ2 := by positivity
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg N)

/-- **Testing lower bound on the hard pair.** Any test from `N` experiments of any depth `T` with error
probabilities `α₀, β₀` (`α₀ + β₀ ≤ 1`) has `4 σ² (1 - α₀ - β₀)² ≤ N E²`. -/
theorem pair_tap_test_lower (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd0 : 0 < c + d) (hcd : c + d < 1)
    (hW : 0 ≤ W) (N T : ℕ) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (α₀ β₀ : ℝ) (hab : α₀ + β₀ ≤ 1)
    (A : Set (ObservationRecord (N * T))) (hA : MeasurableSet A)
    (herr0 : (tapLaw N T (pairTapsA L W c d) σ2).real A ≤ α₀)
    (herr1 : (tapLaw N T (pairTapsB L W c d) σ2).real Aᶜ ≤ β₀) :
    4 * (σ2 : ℝ) * (1 - α₀ - β₀) ^ 2 ≤ N * pairGap L W c d ^ 2 := by
  have htest := p1_test_error_kl_lower_bound_general _ _ hA α₀ β₀ hab herr0 herr1
  have h := htest.trans (pair_tap_kl_le L W c d hc hd hcd0 hcd hW N T σ2 hσ)
  have hσpos : (0 : ℝ) < σ2 := by positivity
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), le_div_iff₀ (by positivity)] at h
  nlinarith

/-! #### Recovering the weights -/

/-- The event that an estimate of the group weights (in memory order) is within `tol` of `w` in every group. -/
def recoverEvent {n L : ℕ} (est : ObservationRecord n → Fin (L + 1) → ℝ) (w : Fin (L + 1) → ℝ) (tol : ℝ) :
    Set (ObservationRecord n) :=
  {x | ∀ i, |est x i - w i| ≤ tol}

theorem measurableSet_recoverEvent {n L : ℕ} (est : ObservationRecord n → Fin (L + 1) → ℝ)
    (w : Fin (L + 1) → ℝ) (tol : ℝ) (hest : ∀ i, Measurable fun x => est x i) :
    MeasurableSet (recoverEvent est w tol) := by
  have e : recoverEvent est w tol = ⋂ i, {x | |est x i - w i| ≤ tol} := by
    ext x
    simp [recoverEvent]
  rw [e]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (continuous_abs.measurable.comp ((hest i).sub_const _)) measurable_const

/-- The first groups of the two members differ in weight by `2 L W/4^L = 2(K-1) W/4^(K-1)`. -/
theorem pair_weight_gap (L : ℕ) (W : ℝ) : pairWeightA L W 0 - pairWeightB L W 0 = 2 * L * W / 4 ^ L := by
  unfold pairWeightA pairWeightB
  simp only [Fin.val_zero, mul_zero, zero_add, Nat.choose_one_right, Nat.choose_zero_right]
  rw [pow_mul]
  push_cast
  ring

/-- **Recovering the weights forces many experiments.** If a procedure (any measurable estimate of the `K = L + 1`
group weights from `N` experiments of depth `T`) is within `φ W` of the true weights in every group with probability
at least `1 - α` under both members of the hard pair, with `φ < L/4^L` and `α < 1/2`, then
`4 σ² (1 - 2α)² ≤ N E²`. -/
theorem weights_recovery_lower (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd0 : 0 < c + d)
    (hcd : c + d < 1) (hW : 0 < W) (N T : ℕ) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (φ α : ℝ) (hφ : φ < L / 4 ^ L)
    (hα : α < 1 / 2) (est : ObservationRecord (N * T) → Fin (L + 1) → ℝ) (hest : ∀ i, Measurable fun x => est x i)
    (hA : 1 - α ≤ (tapLaw N T (pairTapsA L W c d) σ2).real (recoverEvent est (pairWeightA L W) (φ * W)))
    (hB : 1 - α ≤ (tapLaw N T (pairTapsB L W c d) σ2).real (recoverEvent est (pairWeightB L W) (φ * W))) :
    4 * (σ2 : ℝ) * (1 - 2 * α) ^ 2 ≤ N * pairGap L W c d ^ 2 := by
  set EA := recoverEvent est (pairWeightA L W) (φ * W) with hEA
  set EB := recoverEvent est (pairWeightB L W) (φ * W) with hEB
  have hmA := measurableSet_recoverEvent est (pairWeightA L W) (φ * W) hest
  have hmB := measurableSet_recoverEvent est (pairWeightB L W) (φ * W) hest
  have hdisj : EB ⊆ EAᶜ := by
    intro x hxB hxA
    have h1 : |est x 0 - pairWeightA L W 0| ≤ φ * W := hxA 0
    have h2 : |est x 0 - pairWeightB L W 0| ≤ φ * W := hxB 0
    have h3 := abs_sub_le (pairWeightA L W 0) (est x 0) (pairWeightB L W 0)
    rw [abs_sub_comm (pairWeightA L W 0) (est x 0)] at h3
    have h5 : pairWeightA L W 0 - pairWeightB L W 0 ≤ 2 * (φ * W) := by
      linarith [le_abs_self (pairWeightA L W 0 - pairWeightB L W 0)]
    rw [pair_weight_gap] at h5
    have h4 : (0 : ℝ) < 4 ^ L := by positivity
    have h6 : φ * 4 ^ L < L := by rwa [lt_div_iff₀ h4] at hφ
    rw [div_le_iff₀ h4] at h5
    nlinarith
  have herr0 : (tapLaw N T (pairTapsA L W c d) σ2).real EB ≤ α := by
    have h := measureReal_mono (μ := tapLaw N T (pairTapsA L W c d) σ2) hdisj
    rw [measureReal_compl hmA, probReal_univ] at h
    linarith
  have herr1 : (tapLaw N T (pairTapsB L W c d) σ2).real EBᶜ ≤ α := by
    rw [measureReal_compl hmB, probReal_univ]
    linarith
  have h := pair_tap_test_lower L W c d hc hd hcd0 hcd hW.le N T σ2 hσ α α (by linarith) EB hmB herr0 herr1
  have e : 1 - α - α = 1 - 2 * α := by ring
  rwa [e] at h

/-- **Experiments needed to recover the weights**, explicit form:
`N ≥ (1 - 2α)² σ² (1 - (c + d))^(4K) / (W² d^(4K-2))` (`K = L + 1`; `4K = 4L + 4`, `4K - 2 = 4L + 2`). -/
theorem weights_recovery_count (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (hcd : c + d < 1) (hW : 0 < W)
    (N T : ℕ) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (φ α : ℝ) (hφ : φ < L / 4 ^ L) (hα : α < 1 / 2)
    (est : ObservationRecord (N * T) → Fin (L + 1) → ℝ) (hest : ∀ i, Measurable fun x => est x i)
    (hA : 1 - α ≤ (tapLaw N T (pairTapsA L W c d) σ2).real (recoverEvent est (pairWeightA L W) (φ * W)))
    (hB : 1 - α ≤ (tapLaw N T (pairTapsB L W c d) σ2).real (recoverEvent est (pairWeightB L W) (φ * W))) :
    (σ2 : ℝ) * (1 - 2 * α) ^ 2 * (1 - (c + d)) ^ (4 * L + 4) / (W ^ 2 * d ^ (4 * L + 2)) ≤ N := by
  have h := weights_recovery_lower L W c d hc hd.le (by linarith) hcd hW N T σ2 hσ φ α hφ hα est hest hA hB
  have hx : 0 < 1 - (c + d) := by linarith
  have hE : pairGap L W c d ^ 2 * (1 - (c + d)) ^ (4 * L + 4) = 4 * W ^ 2 * d ^ (4 * L + 2) := by
    unfold pairGap
    have hx' : (1 - (c + d)) ^ (2 * L + 1 + 1) ≠ 0 := pow_ne_zero _ hx.ne'
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hx')]
    ring
  have hY : 0 < (1 - (c + d)) ^ (4 * L + 4) := pow_pos hx _
  rw [div_le_iff₀ (by positivity)]
  have k := mul_le_mul_of_nonneg_right h hY.le
  nlinarith

/-! #### Certifying a linear question -/

/-- The linear estimate of `F = ∑_{t<T} coef_t k_t`: the average over the `N` experiments of `∑_t coef_t x_{n,t}`. -/
noncomputable def linEstimate (N T : ℕ) (coef : ℕ → ℝ) : ObservationRecord (N * T) → ℝ :=
  recordLinear (N * T) (fun i => coef (finProdFinEquiv.symm i).2 / N)

theorem linEstimate_mean (N T : ℕ) (hN : 0 < N) (k coef : ℕ → ℝ) :
    ∑ i : Fin (N * T), coef (finProdFinEquiv.symm i).2 / N * p1RepeatedMean N T k i =
      ∑ t ∈ range T, coef t * k t := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := sum_finProdFinEquiv_snd N T (fun t => coef t / N * k t)
  have e : ∑ i : Fin (N * T), coef (finProdFinEquiv.symm i).2 / N * p1RepeatedMean N T k i =
      ∑ i : Fin (N * T), (fun t : Fin T => coef t / N * k t) (finProdFinEquiv.symm i).2 := rfl
  rw [e, h, ← Fin.sum_univ_eq_sum_range (fun t => coef t * k t) T, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  field_simp

theorem linEstimate_var (N T : ℕ) (hN : 0 < N) (coef : ℕ → ℝ) :
    ∑ i : Fin (N * T), (coef (finProdFinEquiv.symm i).2 / N) ^ 2 = (∑ t ∈ range T, coef t ^ 2) / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := sum_finProdFinEquiv_snd N T (fun t => (coef t / N) ^ 2)
  rw [h, ← Fin.sum_univ_eq_sum_range (fun t => coef t ^ 2) T, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun t _ => ?_
  field_simp

/-- **The linear estimate is Gaussian**: `F̂ ~ N(∑_{t<T} coef_t k_t, σ² ∑_{t<T} coef_t²/N)` for every tap sequence. -/
theorem linEstimate_law (N T : ℕ) (hN : 0 < N) (k coef : ℕ → ℝ) (σ2 : ℝ≥0) :
    (tapLaw N T k σ2).map (linEstimate N T coef) =
      gaussianReal (∑ t ∈ range T, coef t * k t) (Real.toNNReal ((σ2 : ℝ) * ((∑ t ∈ range T, coef t ^ 2) / N))) := by
  unfold tapLaw linEstimate
  rw [map_recordLinear, linEstimate_mean N T hN, linEstimate_var N T hN]

/-- **Gaussian error of the linear estimate**: `P(|F̂ - F| ≥ ε) ≤ exp(-N ε²/(2 σ² ‖coef‖²))`. -/
theorem linEstimate_tail (N T : ℕ) (hN : 0 < N) (k coef : ℕ → ℝ) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hA : 0 < ∑ t ∈ range T, coef t ^ 2) {ε : ℝ} (hε : 0 ≤ ε) :
    (tapLaw N T k σ2).real {x | ε ≤ |linEstimate N T coef x - ∑ t ∈ range T, coef t * k t|} ≤
      Real.exp (-((N : ℝ) * ε ^ 2) / (2 * σ2 * ∑ t ∈ range T, coef t ^ 2)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hσpos : (0 : ℝ) < σ2 := by positivity
  have hpos : 0 < (σ2 : ℝ) * ∑ i : Fin (N * T), (coef (finProdFinEquiv.symm i).2 / N) ^ 2 := by
    rw [linEstimate_var N T hN]; positivity
  have h := recordLinear_two_sided_tail σ2 (p1RepeatedMean N T k)
    (fun i => coef (finProdFinEquiv.symm i).2 / N) hpos hε
  rw [linEstimate_mean N T hN, linEstimate_var N T hN] at h
  unfold tapLaw linEstimate
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp

/-- `N` experiments certify `F` within `ε` at level `1 - α` over a class `cls` of tap sequences: some measurable
estimate `est` has `|est - F(k)| ≤ ε` (the interval `est ± ε` covers `F(k)`) with probability at least `1 - α` under
every `k ∈ cls`. -/
def Certifies (N T : ℕ) (σ2 : ℝ≥0) (F : (ℕ → ℝ) → ℝ) (ε α : ℝ) (cls : Set (ℕ → ℝ)) : Prop :=
  ∃ est : ObservationRecord (N * T) → ℝ, Measurable est ∧
    ∀ k ∈ cls, 1 - α ≤ (tapLaw N T k σ2).real {x | |est x - F k| ≤ ε}

/-- **The certification count.** `N ≥ 2 σ² ‖coef‖² log(1/α)/ε²` experiments certify `F = ∑_{t<T} coef_t k_t`
within `ε` at level `1 - α`, uniformly over all populations (all tap sequences). -/
theorem certifies_linear (N T : ℕ) (hN : 0 < N) (coef : ℕ → ℝ) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hA : 0 < ∑ t ∈ range T, coef t ^ 2) (ε α : ℝ) (hε : 0 < ε) (hα : 0 < α)
    (hNbig : 2 * σ2 * (∑ t ∈ range T, coef t ^ 2) * Real.log (1 / α) / ε ^ 2 ≤ N) :
    Certifies N T σ2 (fun k => ∑ t ∈ range T, coef t * k t) ε α univ := by
  refine ⟨linEstimate N T coef, measurable_recordLinear _ _, fun k _ => ?_⟩
  set F := ∑ t ∈ range T, coef t * k t
  set A := ∑ t ∈ range T, coef t ^ 2
  have hσpos : (0 : ℝ) < σ2 := by positivity
  have htail := linEstimate_tail N T hN k coef σ2 hσ hA hε.le
  have hexp : Real.exp (-((N : ℝ) * ε ^ 2) / (2 * σ2 * A)) ≤ α := by
    have hlog : Real.log (1 / α) ≤ (N : ℝ) * ε ^ 2 / (2 * σ2 * A) := by
      rw [le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hNbig
      linarith
    calc Real.exp (-((N : ℝ) * ε ^ 2) / (2 * σ2 * A)) ≤ Real.exp (-Real.log (1 / α)) := by
          rw [Real.exp_le_exp, neg_div]; linarith
      _ = α := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hα]
  have hmeas : MeasurableSet {x : ObservationRecord (N * T) | ε ≤ |linEstimate N T coef x - F|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((measurable_recordLinear _ _).sub_const _))
  have hsub : {x : ObservationRecord (N * T) | ε ≤ |linEstimate N T coef x - F|}ᶜ ⊆
      {x | |linEstimate N T coef x - F| ≤ ε} := fun x hx => by
    have hx' : ¬ (ε ≤ |linEstimate N T coef x - F|) := hx
    exact le_of_lt (not_le.mp hx')
  have h1 := measureReal_mono (μ := tapLaw N T k σ2) hsub
  rw [measureReal_compl hmeas, probReal_univ] at h1
  linarith

/-! #### Corollary `n:sep` -/

/-- The number of experiments at which the linear estimate certifies, `⌈2 σ² ‖coef‖² log(1/α)/ε²⌉`. -/
noncomputable def certCount (σ2 : ℝ≥0) (A α ε : ℝ) : ℕ := ⌈2 * σ2 * A * Real.log (1 / α) / ε ^ 2⌉₊

/-- **Corollary `n:sep`.** Fix `K = L + 1 ≥ 2` groups, a linear question `F = ∑_{t<T} coef_t k_t`
(`A = ∑ coef_t² > 0`), accuracy `ε`, level `1 - α` (`0 < α < 1/2`) and a fraction `φ < (K-1)/4^(K-1)`. In the
tap-measurement experiment of depth `T` with noise variance `σ²`:
(1) `certCount` experiments certify `F` within `ε` for every population;
(2) if `N_w` experiments allow a procedure to recover the group weights of the `K`-group populations with memories
`c + Δη sᵢ` (`Δη = d ≤ (1 - c)/2`) within `φ W` with probability `1 - α`, then for every count
`0 < N_g ≤ certCount` (in particular the least certifying count),
`N_w / N_g ≥ c₀ ε² (Δη)^-(4K-2)` with `c₀ = (1 - 2α)² ((1 - c)/2)^(4K)/(4 W² A log(1/α))`, which depends on neither
`ε`, `σ` nor `Δη`. The ratio bound is stated for `ε² ≤ 2 σ² A log(1/α)` (accuracy below the one-experiment noise
level; for larger `ε` a single experiment certifies). -/
theorem sep_composed (L : ℕ) (W c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d)
    (hdc : d ≤ (1 - c) / 2) (hW : 0 < W) (T : ℕ) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (coef : ℕ → ℝ)
    (hA : 0 < ∑ t ∈ range T, coef t ^ 2) (ε α φ : ℝ) (hε : 0 < ε) (hα0 : 0 < α) (hα : α < 1 / 2)
    (hφ : φ < L / 4 ^ L)
    (hεσ : ε ^ 2 ≤ 2 * σ2 * (∑ t ∈ range T, coef t ^ 2) * Real.log (1 / α))
    (Nw : ℕ) (est : ObservationRecord (Nw * T) → Fin (L + 1) → ℝ) (hest : ∀ i, Measurable fun x => est x i)
    (hrecA : 1 - α ≤ (tapLaw Nw T (pairTapsA L W c d) σ2).real (recoverEvent est (pairWeightA L W) (φ * W)))
    (hrecB : 1 - α ≤ (tapLaw Nw T (pairTapsB L W c d) σ2).real (recoverEvent est (pairWeightB L W) (φ * W))) :
    Certifies (certCount σ2 (∑ t ∈ range T, coef t ^ 2) α ε) T σ2 (fun k => ∑ t ∈ range T, coef t * k t) ε α univ ∧
    ∀ Ng : ℕ, 0 < Ng → Ng ≤ certCount σ2 (∑ t ∈ range T, coef t ^ 2) α ε →
      (1 - 2 * α) ^ 2 * ((1 - c) / 2) ^ (4 * L + 4) /
          (4 * W ^ 2 * (∑ t ∈ range T, coef t ^ 2) * Real.log (1 / α)) * ε ^ 2 / d ^ (4 * L + 2) ≤
        (Nw : ℝ) / Ng := by
  set A := ∑ t ∈ range T, coef t ^ 2 with hAdef
  have hσpos : (0 : ℝ) < σ2 := by positivity
  have hlog : 0 < Real.log (1 / α) := Real.log_pos (by rw [lt_div_iff₀ hα0]; linarith)
  set x := 2 * σ2 * A * Real.log (1 / α) / ε ^ 2 with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ (by positivity)]; linarith
  have hceil_pos : 0 < certCount σ2 A α ε := Nat.ceil_pos.mpr (by linarith)
  refine ⟨certifies_linear _ T hceil_pos coef σ2 hσ hA ε α hε hα0 (Nat.le_ceil _), fun Ng hNg hNgle => ?_⟩
  -- the weight count
  have hcd : c + d < 1 := by linarith
  have hw := weights_recovery_count L W c d hc hd hcd hW Nw T σ2 hσ φ α hφ hα est hest hrecA hrecB
  have hgapc : (1 - c) / 2 ≤ 1 - (c + d) := by linarith
  have hpow : ((1 - c) / 2) ^ (4 * L + 4) ≤ (1 - (c + d)) ^ (4 * L + 4) :=
    pow_le_pow_left₀ (by linarith) hgapc _
  have hdpos : 0 < d ^ (4 * L + 2) := pow_pos hd _
  set B1 := (σ2 : ℝ) * (1 - 2 * α) ^ 2 * ((1 - c) / 2) ^ (4 * L + 4) / (W ^ 2 * d ^ (4 * L + 2)) with hB1
  have hB1le : B1 ≤ Nw := by
    refine le_trans ?_ hw
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  -- the certification count
  have hNg2 : (Ng : ℝ) ≤ 2 * x := by
    have h1 : (Ng : ℝ) ≤ (certCount σ2 A α ε : ℝ) := by exact_mod_cast hNgle
    have h2 : (certCount σ2 A α ε : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hNgpos : (0 : ℝ) < Ng := by exact_mod_cast hNg
  have hxpos : 0 < x := by linarith
  have hratio : B1 / (2 * x) ≤ (Nw : ℝ) / Ng := by
    calc B1 / (2 * x) ≤ (Nw : ℝ) / (2 * x) := div_le_div_of_nonneg_right hB1le (by positivity)
      _ ≤ (Nw : ℝ) / Ng := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hNgpos hNg2
  refine le_trans (le_of_eq ?_) hratio
  rw [hB1, hx]
  field_simp
  ring

/-- **The ratio diverges as `Δη → 0`.** For `C, ε > 0`, the bound `C ε² (Δη)^-(4K-2)` exceeds any level `M` once
`Δη` is small enough. -/
theorem sep_bound_unbounded (C ε M : ℝ) (hC : 0 < C) (hε : 0 < ε) (L : ℕ) :
    ∃ d0 > 0, ∀ d, 0 < d → d < d0 → M < C * ε ^ 2 / d ^ (4 * L + 2) := by
  have hB : 0 < C * ε ^ 2 := by positivity
  refine ⟨min 1 (C * ε ^ 2 / (|M| + 1)), lt_min one_pos (by positivity), fun d hd hdd => ?_⟩
  have hd1 : d < 1 := lt_of_lt_of_le hdd (min_le_left _ _)
  have hd2 : d < C * ε ^ 2 / (|M| + 1) := lt_of_lt_of_le hdd (min_le_right _ _)
  have hpow : d ^ (4 * L + 2) ≤ d := pow_le_of_le_one hd.le hd1.le (by omega)
  have hdp : 0 < d ^ (4 * L + 2) := pow_pos hd _
  have h1 : C * ε ^ 2 / d ≤ C * ε ^ 2 / d ^ (4 * L + 2) := div_le_div_of_nonneg_left hB.le hdp hpow
  have h2 : |M| + 1 < C * ε ^ 2 / d := by
    rw [lt_div_iff₀ hd]
    rw [lt_div_iff₀ (by positivity)] at hd2
    linarith
  linarith [le_abs_self M]

end Separation

end Paper1Revision52
