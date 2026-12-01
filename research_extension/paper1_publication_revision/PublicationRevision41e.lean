import PublicationRevision41c
import PublicationRevision39b

/-!
# Paper 1, Theorem 7.1(ii) and Proposition 7.2(ii)–(iii): passive lower bounds for the stationary record

The paper's passive record is one stationary record of the pricing error with i.i.d. Gaussian news. Agent W4's
Revision 39 identifies its exact law: for the causal filter `ψ` of the closed loop (`ψ_j = h_j/κ`, `h` the reset
impulse response) the record `(x₁, …, x_n)` has law `multivariateGaussian 0 (covarianceSection n
(innovationCovariance ψ σ))` (`Paper1Revision39.stationary_filter_record_law`), and two such laws have
`KL ≤ (512/m¹⁰) n Σ_j (φ₊_j − φ₋_j)²` (`Paper1Revision39.stationary_ar_record_kl_le`), where `φ` are the
autoregressive coefficients: `x_t = Σ_j φ_j x_{t−1−j} + ε_t`, `φ_0 = a + κ k_0`, `φ_j = κ k_j`.

* `cohort_ar_facts`: for a cohort economy, `φ` and `ψ` satisfy all hypotheses of the Revision 39 bound, with margin
  `m = 1 − s` from the stability condition `|a| + κ W/(1 − c − Δ) ≤ s < 1`;
* `stationary_matched_length`: any acceptance region with both error probabilities at most `1/4` on the two
  stationary records forces `n ≥ (1 − s)^{10} μ^{2(J+1)}/(4096 κ² W²) · Δ^{-2J}`;
* `prop_7_2_iii_horizon_stationary`, `prop_7_2_ii_halt_everyK_stationary`: the two propositions with the passive
  comparator for the stationary record (`J = 2K − 1`, exponent `4K − 2`), on the same rules as before.
-/

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal NNReal

namespace Paper1Revision41

open CurrentMM Paper1Revision39 Paper1Revision27 Paper1Revision31

/-- Autoregressive coefficients of the pricing error of a cohort economy. -/
noncomputable def cohortAR {K : ℕ} (a κ : ℝ) (q rate : Fin K → ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then a else 0) + κ * cohortKernel q rate j

/-- The causal filter of the stationary pricing error: the reset impulse response divided by impact. -/
noncomputable def cohortFilter {K : ℕ} (a κ : ℝ) (q rate : Fin K → ℝ) (j : ℕ) : ℝ :=
  actualCohortImpulse a κ q rate j / κ

/-- The exact law of the stationary pricing-error record of length `n` (news variance `σ`). -/
noncomputable def stationaryRecordLaw {K : ℕ} (a κ : ℝ) (q rate : Fin K → ℝ) (σ : ℝ) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (covarianceSection n (innovationCovariance (cohortFilter a κ q rate) σ))

instance {K : ℕ} (a κ : ℝ) (q rate : Fin K → ℝ) (σ : ℝ) (n : ℕ) :
    IsProbabilityMeasure (stationaryRecordLaw a κ q rate σ n) := by
  unfold stationaryRecordLaw; infer_instance

/-- The cohort economy's `φ` and `ψ` satisfy the hypotheses of the Revision 39 stationary bound. -/
theorem cohort_ar_facts {K : ℕ} (a κ K1 s : ℝ) (hκ : 0 < κ) (q rate : Fin K → ℝ)
    (hK1 : ∀ N, ∑ m ∈ range N, |cohortKernel q rate m| ≤ K1) (hs : |a| + κ * K1 ≤ s) (hs1 : s < 1) :
    Summable (fun j => ‖cohortAR a κ q rate j‖) ∧ Summable (fun j => ‖cohortFilter a κ q rate j‖) ∧
    (∑' j, ‖cohortAR a κ q rate j‖) ≤ 1 - (1 - s) ∧ cohortFilter a κ q rate 0 = 1 ∧
    (∀ k, cohortFilter a κ q rate (k + 1) =
      ∑ j ∈ range (k + 1), cohortAR a κ q rate j * cohortFilter a κ q rate (k - j)) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hpart : ∀ N, ∑ j ∈ range N, ‖cohortAR a κ q rate j‖ ≤ s := by
    intro N
    have hterm : ∀ j ∈ range N, ‖cohortAR a κ q rate j‖ ≤
        (if j = 0 then |a| else 0) + κ * |cohortKernel q rate j| := by
      intro j _
      unfold cohortAR
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hκ]
      split_ifs <;> simp
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have h1 : ∑ j ∈ range N, (if j = 0 then |a| else 0) ≤ |a| := by
      rw [sum_ite_eq' (range N) 0 (fun _ => |a|)]
      split_ifs <;> simp [abs_nonneg]
    have h2 := mul_le_mul_of_nonneg_left (hK1 N) hκ.le
    linarith
  have hsumφ : Summable (fun j => ‖cohortAR a κ q rate j‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hpart
  obtain ⟨_, _, hψ, _⟩ := cohort_filter_hypotheses a κ K1 s hκ q rate hK1 hs hs1
  refine ⟨hsumφ, hψ, ?_, ?_, ?_⟩
  · have := Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hpart
    linarith
  · simp [cohortFilter, p1_impulse_zero, hκ0]
  · intro t
    simp only [cohortFilter, cohortAR]
    rw [p1_impulse_closed_loop_recursion, add_div]
    simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range,
      Nat.succ_pos, Nat.sub_zero]
    rw [mul_sum, sum_div]
    congr 1
    · simp only [ite_true]
      field_simp
    · exact sum_congr rfl fun j _ => by field_simp

/-- **Stationary passive comparator for a moment-matched pair.** Same economies as `passive_matched_length`.
On the exact stationary records of length `n` (i.i.d. `N(0, σ)` news), any acceptance region with both error
probabilities at most `1/4` has `n ≥ (1 − s)^{10} μ^{2(J+1)}/(4096 κ² W²) · Δ^{-2J}`. -/
theorem stationary_matched_length {K K' : ℕ} (J : ℕ) (a κ c Δ W μ s σ : ℝ) (hκ : 0 < κ) (hW : 0 < W)
    (hμ : 0 < μ) (hc : 0 ≤ c) (hΔ : 0 < Δ) (hcΔ : c + Δ ≤ 1 - μ) (hs : |a| + κ * (W / μ) ≤ s)
    (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (ω sn : Fin K → ℝ) (ω' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + Δ * sn i) (hr' : ∀ i, 1 - rate' i = c + Δ * sn' i)
    (hq : ∀ i, q i * rate i = W * ω i) (hq' : ∀ i, q' i * rate' i = W * ω' i)
    (hω : ∀ i, 0 ≤ ω i) (hω' : ∀ i, 0 ≤ ω' i) (hm : ∑ i, ω i = 1) (hm' : ∑ i, ω' i = 1)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1)
    (hmom : ∀ j, j < J → ∑ i, ω i * sn i ^ j = ∑ i, ω' i * sn' i ^ j)
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A)
    (herr1 : (stationaryRecordLaw a κ q rate σ n).real A ≤ 1 / 4)
    (herr0 : (stationaryRecordLaw a κ q' rate' σ n).real Aᶜ ≤ 1 / 4) :
    (1 - s) ^ 10 * μ ^ (2 * (J + 1)) / (4096 * κ ^ 2 * W ^ 2) / Δ ^ (2 * J) ≤ n := by
  have hμ1 : μ ≤ 1 - (c + Δ) := by linarith
  have hcd : c + Δ < 1 := by linarith
  have hcd0 : 0 < c + Δ := by linarith
  have hs' : |a| + κ * (W / (1 - (c + Δ))) ≤ s := by
    have : W / (1 - (c + Δ)) ≤ W / μ := div_le_div_of_nonneg_left hW.le hμ hμ1
    nlinarith
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have h1s : 0 < 1 - s := by linarith
  let w : Fin K → ℝ := fun i => W * ω i
  let w' : Fin K' → ℝ := fun i => W * ω' i
  have hw_nn : ∀ i, 0 ≤ w i := fun i => mul_nonneg hW.le (hω i)
  have hw'_nn : ∀ i, 0 ≤ w' i := fun i => mul_nonneg hW.le (hω' i)
  have hsum_le : ∑ i, w i ≤ W := by dsimp [w]; rw [← mul_sum, hm, mul_one]
  have hsum'_le : ∑ i, w' i ≤ W := by dsimp [w']; rw [← mul_sum, hm', mul_one]
  have hmomW : ∀ j < J, ∑ i, w i * sn i ^ j = ∑ i, w' i * sn' i ^ j := by
    intro j hj
    simp only [w, w', mul_assoc, ← mul_sum]
    rw [hmom j hj]
  have hk : ∀ m, cohortKernel q rate m = mgKernel univ w sn c Δ m := fun m => by
    unfold cohortKernel mgKernel
    exact sum_congr rfl (fun i _ => by rw [hq i, hr i])
  have hk' : ∀ m, cohortKernel q' rate' m = mgKernel univ w' sn' c Δ m := fun m => by
    unfold cohortKernel mgKernel
    exact sum_congr rfl (fun i _ => by rw [hq' i, hr' i])
  set K1 := W / (1 - (c + Δ))
  have hK1 : ∀ n, ∑ m ∈ range n, |cohortKernel q rate m| ≤ K1 := fun n => by
    simp only [hk, mgKernel]
    exact p1_population_kernel_l1 w sn c Δ W hc hΔ.le hcd hw_nn hsum_le hsn n
  have hK1' : ∀ n, ∑ m ∈ range n, |cohortKernel q' rate' m| ≤ K1 := fun n => by
    simp only [hk', mgKernel]
    exact p1_population_kernel_l1 w' sn' c Δ W hc hΔ.le hcd hw'_nn hsum'_le hsn' n
  set E := 2 * W * Δ ^ J / (1 - (c + Δ)) ^ (J + 1)
  have hE : ∀ n, ∑ m ∈ range n, |cohortKernel q rate m - cohortKernel q' rate' m| ≤ E := fun n => by
    simp only [hk, hk']
    exact p1_kc_kernel_gap_l1 univ univ w sn w' sn' c Δ W J hc hΔ.le hcd0 hcd
      (fun i _ => hw_nn i) (fun i _ => hw'_nn i) (fun i _ => hsn i) (fun i _ => hsn' i)
      hsum_le hsum'_le (fun j hj => by simpa [mgMoment] using hmomW j hj) n
  obtain ⟨hφ, hψ, hb, hψ0, hrec⟩ := cohort_ar_facts a κ K1 s hκ q rate hK1 hs' hs1
  obtain ⟨hφ', hψ', hb', hψ0', hrec'⟩ := cohort_ar_facts a κ K1 s hκ q' rate' hK1' hs' hs1
  have hkl := stationary_ar_record_kl_le (cohortAR a κ q rate) (cohortFilter a κ q rate)
    (cohortAR a κ q' rate') (cohortFilter a κ q' rate') (1 - s) σ h1s hσ hφ hψ hφ' hψ' hb hb'
    hψ0 hψ0' hrec hrec' n
  -- the AR-coefficient distance
  have hdiff : ∀ j, cohortAR a κ q rate j - cohortAR a κ q' rate' j =
      κ * (cohortKernel q rate j - cohortKernel q' rate' j) := fun j => by
    unfold cohortAR; ring
  have hsq : (∑' j, (cohortAR a κ q rate j - cohortAR a κ q' rate' j) ^ 2) ≤ κ ^ 2 * E ^ 2 := by
    refine Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) fun N => ?_
    simp_rw [hdiff, mul_pow]
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg κ)
    refine (p1_sq_sum_le_sq_abs_sum _ _).trans ?_
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (hE N) 2
  have htest := p1_test_error_kl_lower_bound_general _ _ hA (1 / 4) (1 / 4) (by norm_num) herr1 herr0
  have hle := htest.trans hkl
  rw [ENNReal.ofReal_le_ofReal_iff (by
    have : 0 ≤ ∑' j, (cohortAR a κ q rate j - cohortAR a κ q' rate' j) ^ 2 :=
      tsum_nonneg fun _ => sq_nonneg _
    positivity)] at hle
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm10 : 0 < (1 - s) ^ 10 := by positivity
  have hstep : (1 : ℝ) / 2 ≤ 512 / (1 - s) ^ 10 * n * (κ ^ 2 * E ^ 2) := by
    refine le_trans (by norm_num) (hle.trans ?_)
    apply mul_le_mul_of_nonneg_left hsq (by positivity)
  have hEle : E ≤ 2 * W * Δ ^ J / μ ^ (J + 1) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ hμ.le hμ1 _
  have hE0 : 0 ≤ E := by
    have : 0 < 1 - (c + Δ) := by linarith
    positivity
  have hE2 : E ^ 2 ≤ (2 * W * Δ ^ J / μ ^ (J + 1)) ^ 2 := pow_le_pow_left₀ hE0 hEle 2
  have hstep2 : (1 : ℝ) / 2 ≤ 512 / (1 - s) ^ 10 * n * (κ ^ 2 * (2 * W * Δ ^ J / μ ^ (J + 1)) ^ 2) := by
    refine hstep.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hE2 (sq_nonneg κ)
  have e : 512 / (1 - s) ^ 10 * n * (κ ^ 2 * (2 * W * Δ ^ J / μ ^ (J + 1)) ^ 2) =
      n * Δ ^ (2 * J) * (2048 * κ ^ 2 * W ^ 2 / ((1 - s) ^ 10 * μ ^ (2 * (J + 1)))) := by
    rw [pow_mul, pow_mul]
    field_simp
    ring
  rw [e] at hstep2
  have hpos : 0 < 2048 * κ ^ 2 * W ^ 2 / ((1 - s) ^ 10 * μ ^ (2 * (J + 1))) := by positivity
  rw [div_le_iff₀ (by positivity)]
  have e3 : (1 - s) ^ 10 * μ ^ (2 * (J + 1)) / (4096 * κ ^ 2 * W ^ 2) =
      (1 / 2) / (2048 * κ ^ 2 * W ^ 2 / ((1 - s) ^ 10 * μ ^ (2 * (J + 1)))) := by
    field_simp
    ring
  rw [e3, div_le_iff₀ hpos]
  linarith

/-- **Proposition 7.2(iii), every `K ≥ 2`, with the stationary passive record.** Same rules (Gauss–Legendre and
left Gauss–Radau, depending only on `K`) and placement as `prop_7_2_iii_horizon`; all clauses of that theorem hold,
and in addition deciding which economy one is in, with both error probabilities at most `1/4`, from one
**stationary** pricing-error record of length `n` (i.i.d. `N(0, σ)` news) requires
`n ≥ (1 − s)^{10} μ^{4K}/(4096 κ² W²) · Δ^{-(4K−2)}`. -/
theorem prop_7_2_iii_horizon_stationary (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧
      (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) ∧
      ∀ (a κ W μ s rhat Δ σ : ℝ), 0 < κ → 0 < W → 0 < μ → 0 < Δ → Δ ≤ rhat → rhat + 2 * Δ ≤ 1 - μ →
        |a| + κ * (W / μ) ≤ s → s < 1 → 0 < σ →
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sG i) →
        (∀ i, 1 - rate' i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sR i) →
        (∀ i, q i * rate i = W * ωG i) → (∀ i, q' i * rate' i = W * ωR i) →
        (∀ i, rhat - Δ ≤ 1 - rate i ∧ 1 - rate i ≤ rhat + 2 * Δ) ∧
        (∀ i, rhat - Δ ≤ 1 - rate' i ∧ 1 - rate' i ≤ rhat + 2 * Δ) ∧
        |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) ∧
        horizonRemoved κ rhat q rate = 0 ∧
        κ * W * ωR ⟨0, by omega⟩ ≤ horizonRemoved κ rhat q' rate' ∧
        (2 * Δ ^ (2 * K - 1) < ωR ⟨0, by omega⟩ * μ ^ (2 * K) →
          econBudget a κ q' - horizonRemoved κ rhat q' rate' <
            econBudget a κ q - horizonRemoved κ rhat q rate ∧
          ∀ sbar, econBudget a κ q' - horizonRemoved κ rhat q' rate' ≤ sbar →
            sbar < econBudget a κ q - horizonRemoved κ rhat q rate →
            econBudget a κ q' - horizonRemoved κ rhat q' rate' ≤ sbar ∧
            ¬ (econBudget a κ q - horizonRemoved κ rhat q rate ≤ sbar)) ∧
        (∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A →
          (stationaryRecordLaw a κ q rate σ n).real A ≤ 1 / 4 →
          (stationaryRecordLaw a κ q' rate' σ n).real Aᶜ ≤ 1 / 4 →
          (1 - s) ^ 10 * μ ^ (4 * K) / (4096 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ n) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A
            ≤ 1 / 4 →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
            ≤ 1 / 4 →
          (v : ℝ) * μ ^ (4 * K) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) / Δ ^ (4 * K - 2) ≤ N) := by
  obtain ⟨sG, ωG, sR, ωR, hsGm, hsRm, hsR0, hsGin, hsGb, hsRb, hωGp, hωRp, hωGs, hωRs, hmom, _⟩ :=
    p1_gauss_radau_general_K_exists K hK
  refine ⟨sG, ωG, sR, ωR, hsGm, hsRm, hsR0, hsGb, hsRb, hωGp, hωRp, hωGs, hωRs, hmom, ?_⟩
  intro a κ W μ s rhat Δ σ hκ hW hμ hΔ hΔr hwin hs hs1 hσ q rate q' rate' hr hr' hq hq'
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8⟩ := horizon_of_rules K hK sG ωG sR ωR hsGm hsR0 (hsGin ⟨0, by omega⟩) hsGb hsRb
    hωGp hωRp hωGs hωRs hmom a κ W μ s rhat Δ hκ hW hμ hΔ hΔr hwin hs hs1 q rate q' rate' hr hr' hq hq'
  refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8⟩
  intro n A hA herr1 herr0
  set c := rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 with hcdef
  have hm1 := hsGin ⟨0, by omega⟩
  have hA1 := mul_pos hΔ (sub_pos.2 hm1.2)
  have hA2 := mul_pos hΔ (show 0 < 1 + sG ⟨0, by omega⟩ by linarith [hm1.1])
  have hc0 : 0 ≤ c := by rw [hcdef]; nlinarith
  have hcΔ : c + Δ ≤ 1 - μ := by rw [hcdef]; nlinarith
  have h := stationary_matched_length (2 * K - 1) a κ c Δ W μ s σ hκ hW hμ hc0 hΔ hcΔ hs hs1 hσ
    q rate q' rate' ωG sG ωR sR (fun i => by rw [hr i]) (fun i => by rw [hr' i]) hq hq'
    (fun i => (hωGp i).le) (fun i => (hωRp i).le) hωGs hωRs hsGb hsRb hmom n A hA herr1 herr0
  have e1 : 2 * (2 * K - 1 + 1) = 4 * K := by omega
  have e2 : 2 * (2 * K - 1) = 4 * K - 2 := by omega
  rwa [e1, e2] at h

/-- **Proposition 7.2(ii), every `K ≥ 2`, with the stationary passive record.** Same rules as
`prop_7_2_ii_halt_everyK` (Lemma everyK); all its clauses hold, and in addition deciding which economy one is in
from one stationary record of length `n` requires `n ≥ (1 − s)^{10} μ^{4K}/(4096 κ² W²) · Δ^{-(4K−2)}`. -/
theorem prop_7_2_ii_halt_everyK_stationary (K : ℕ) (hK : 2 ≤ K) :
    ∃ s₁ ω₁ s₂ ω₂ : Fin K → ℝ,
      StrictMono s₁ ∧ StrictMono s₂ ∧ (∀ i, |s₁ i| ≤ 1) ∧ (∀ i, |s₂ i| ≤ 1) ∧
      (∀ i, 0 < ω₁ i) ∧ (∀ i, 0 < ω₂ i) ∧ (∑ i, ω₁ i = 1) ∧ (∑ i, ω₂ i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j) ∧
      (∀ hne : (univ : Finset (Fin K)).Nonempty, univ.sup' hne ω₁ < univ.sup' hne ω₂) ∧
      ∀ (a κ W μ s rc σ : ℝ), 0 < κ → 0 < W → 0 < μ → 0 ≤ rc → rc < 1 → |a| + κ * (W / μ) ≤ s → s < 1 →
      0 < σ →
      ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ → rc + Δ ≤ 1 - μ →
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = rc + Δ * s₁ i) → (∀ i, 1 - rate' i = rc + Δ * s₂ i) →
        (∀ i, q i * rate i = W * ω₁ i) → (∀ i, q' i * rate' i = W * ω₂ i) →
        ∀ hne : (univ : Finset (Fin K)).Nonempty,
        |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) ∧
        econBudget a κ q' - κ * univ.sup' hne q' < econBudget a κ q - κ * univ.sup' hne q ∧
        (∀ sbar, econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar →
          sbar < econBudget a κ q - κ * univ.sup' hne q →
          econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar ∧
          ¬ (econBudget a κ q - κ * univ.sup' hne q ≤ sbar)) ∧
        (∀ (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet A →
          (stationaryRecordLaw a κ q rate σ n).real A ≤ 1 / 4 →
          (stationaryRecordLaw a κ q' rate' σ n).real Aᶜ ≤ 1 / 4 →
          (1 - s) ^ 10 * μ ^ (4 * K) / (4096 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ n) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A
            ≤ 1 / 4 →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
            ≤ 1 / 4 →
          (v : ℝ) * μ ^ (4 * K) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) / Δ ^ (4 * K - 2) ≤ N) := by
  obtain ⟨s₁, ω₁, s₂, ω₂, hm1, hm2, hb1, hb2, hp1, hp2, hs1, hs2, hmom, hmax⟩ := lemma_everyK K hK
  refine ⟨s₁, ω₁, s₂, ω₂, hm1, hm2, hb1, hb2, hp1, hp2, hs1, hs2, hmom, hmax, ?_⟩
  intro a κ W μ s rc σ hκ hW hμ hrc hrc1 hs hs1' hσ
  obtain ⟨δ, hδ, hbody⟩ := halt_of_rules K hK s₁ ω₁ s₂ ω₂ hb1 hb2 hp1 hp2 hs1 hs2 hmom hmax
    a κ W μ s rc hκ hW hμ hrc hrc1 hs hs1'
  refine ⟨δ, hδ, fun Δ hΔ hΔδ hwin q rate q' rate' hr hr' hq hq' hne => ?_⟩
  obtain ⟨g1, g2, g3, -, g5⟩ := hbody Δ hΔ hΔδ hwin q rate q' rate' hr hr' hq hq' hne
  refine ⟨g1, g2, g3, fun n A hA herr1 herr0 => ?_, g5⟩
  have h := stationary_matched_length (2 * K - 1) a κ rc Δ W μ s σ hκ hW hμ hrc hΔ hwin hs hs1' hσ
    q rate q' rate' ω₁ s₁ ω₂ s₂ hr hr' hq hq' (fun i => (hp1 i).le) (fun i => (hp2 i).le) hs1 hs2
    hb1 hb2 hmom n A hA herr1 herr0
  have e1 : 2 * (2 * K - 1 + 1) = 4 * K := by omega
  have e2 : 2 * (2 * K - 1) = 4 * K - 2 := by omega
  rwa [e1, e2] at h

/-- **The record law is the stationary record.** For any probability space carrying i.i.d. `N(0, σ)` news
`(ε_t)_{t ∈ ℤ}`, the stationary pricing error `x_t = Σ_j ψ_j ε_{t−j}` of a stable cohort economy
(`ψ = cohortFilter`) has record `(x_{o+1}, …, x_{o+n})` with law `stationaryRecordLaw`, at every starting date.
This instantiates `Paper1Revision39.stationary_filter_record_law` and discharges its covariance premise. -/
theorem cohort_stationary_record_law {K : ℕ} (a κ K1 s : ℝ) (hκ : 0 < κ) (q rate : Fin K → ℝ)
    (hK1 : ∀ N, ∑ m ∈ range N, |cohortKernel q rate m| ≤ K1) (hs : |a| + κ * K1 ≤ s) (hs1 : s < 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (innov : ℤ → Lp ℝ 2 μ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hind : iIndepFun (fun t => (innov t : Ω → ℝ)) μ)
    (hLaw : ∀ t, HasLaw (innov t : Ω → ℝ) (gaussianReal 0 σ) μ) (n : ℕ) (offset : ℤ) :
    let X := fun t : ℤ => ((∑' j : ℕ, cohortFilter a κ q rate j • innov (t - (j : ℤ)) : Lp ℝ 2 μ) : Ω → ℝ)
    μ.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X (offset + i.val) ω)) =
      stationaryRecordLaw a κ q rate σ n := by
  obtain ⟨hφ, hψ, hb, hψ0, hrec⟩ := cohort_ar_facts a κ K1 s hκ q rate hK1 hs hs1
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hσr : (0 : ℝ) < σ := by exact_mod_cast hσ
  have h1s : 0 < 1 - s := by linarith
  have hS : (covarianceSection n (innovationCovariance (cohortFilter a κ q rate) σ)).PosSemidef := by
    rw [← filter_toeplitzSection (T := 2 * Real.pi) _ _ hψ n]
    exact (toeplitzSection_posDef n _ (by positivity : (0 : ℝ) < σ / 4)
      (fun x => (ar_record_symbol (T := 2 * Real.pi) _ _ (1 - s) σ h1s hσr hφ hψ hb hψ0 hrec x).2.2.2)).posSemidef
  exact stationary_filter_record_law μ innov σ hind hLaw _ hψ n offset hS

end Paper1Revision41
