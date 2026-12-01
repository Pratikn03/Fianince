import CurrentProofs.Paper1QuadratureAndStatisticalClosure
import CurrentProofs.Paper1ChoiceTargetK

/-!
# Paper 1, Theorem 7.1(ii) and Proposition 7.2(ii)–(iii): the targeted comparators, end to end

The deterministic parts of Proposition 7.2 (budget gap, largest groups, separated post-restriction budgets) are in
`CurrentProofs/Paper1ChoiceTargetK.lean`; the finite-record passive and reset lower bounds for a moment-matched pair
are `CurrentMM.p1_thm_passive_cost_matched` and the argument of `CurrentMM.p1_thm_kcohort_gauss_radau_every_K`;
the general-`K` Gauss and Gauss–Radau rules are `CurrentMM.p1_gauss_radau_general_K_exists`. This file joins them
on the exact pair and policy of the paper.

* `passive_matched_length`, `reset_matched_count`: any acceptance region whose two error probabilities are at most
  `1/4` forces `T ≥ c (Δη)^{-(4K-2)}` (one passive record, from rest after any warm-up) and
  `N ≥ c σ² (Δη)^{-(4K-2)}` (reset records), with explicit `c`;
* `prop_7_2_iii_horizon`: Proposition 7.2(iii) for every `K ≥ 2`, on the Gauss–Legendre / Gauss–Radau pair placed
  as in the Online Supplement;
* `prop_7_2_ii_halt_matched`: Proposition 7.2(ii) for any moment-matched pair with distinct largest weights;
* `prop_7_2_ii_halt_two`: Proposition 7.2(ii) for `K = 2`, unconditional (explicit Gauss/Gauss–Radau rules).
-/

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal NNReal

namespace Paper1Revision41

open CurrentMM

/-- The feedback budget `S = a + κ Σ_i q_i` of a `K`-group economy (`q_i = w_i/(1 − r_i)`). -/
def econBudget {K : ℕ} (a κ : ℝ) (q : Fin K → ℝ) : ℝ := a + κ * ∑ i, q i

/-- The budget removed by halting every group whose memory `1 − rate_i` lies below the cutoff `r̂`. -/
noncomputable def horizonRemoved {K : ℕ} (κ rhat : ℝ) (q rate : Fin K → ℝ) : ℝ :=
  κ * ∑ i ∈ univ.filter (fun i => 1 - rate i < rhat), q i

/-- **Passive comparator for a moment-matched pair.** Two economies at memories `c + Δ s_i` with merged weights
`W ω_i`, unit mass, nodes in `[-1, 1]` and equal moments below `J`, both inside `[0, 1 − μ]`. One passive record of
`T` prices (from rest, after any warm-up `M`) with `N(0, v)` news. Any acceptance region with both error
probabilities at most `1/4` has `T ≥ μ^{2(J+1)} (1 − s)⁴/(8 (1 + s)² κ² W²) · Δ^{-2J}`. -/
theorem passive_matched_length {K K' : ℕ} (J : ℕ) (a κ c Δ W μ s : ℝ) (hκ : 0 < κ) (hW : 0 < W)
    (hμ : 0 < μ) (hc : 0 ≤ c) (hΔ : 0 < Δ) (hcΔ : c + Δ ≤ 1 - μ) (hs : |a| + κ * (W / μ) ≤ s)
    (hs1 : s < 1) (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (ω sn : Fin K → ℝ) (ω' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + Δ * sn i) (hr' : ∀ i, 1 - rate' i = c + Δ * sn' i)
    (hq : ∀ i, q i * rate i = W * ω i) (hq' : ∀ i, q' i * rate' i = W * ω' i)
    (hω : ∀ i, 0 ≤ ω i) (hω' : ∀ i, 0 ≤ ω' i) (hm : ∑ i, ω i = 1) (hm' : ∑ i, ω' i = 1)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1)
    (hmom : ∀ j, j < J → ∑ i, ω i * sn i ^ j = ∑ i, ω' i * sn' i ^ j)
    (M T : ℕ) (v : ℝ≥0) (hv : v ≠ 0) (A : Set (Fin T → ℝ)) (hA : MeasurableSet A)
    (herr1 : (obsLaw M T v (fun j => actualCohortImpulse a κ q rate j / κ)).real A ≤ 1 / 4)
    (herr0 : (obsLaw M T v (fun j => actualCohortImpulse a κ q' rate' j / κ)).real Aᶜ ≤ 1 / 4) :
    μ ^ (2 * (J + 1)) * (1 - s) ^ 4 / (8 * (1 + s) ^ 2 * κ ^ 2 * W ^ 2) / Δ ^ (2 * J) ≤ T := by
  have hμ1 : μ ≤ 1 - (c + Δ) := by linarith
  have hcd : c + Δ < 1 := by linarith
  have hs' : |a| + κ * (W / (1 - (c + Δ))) ≤ s := by
    have : W / (1 - (c + Δ)) ≤ W / μ := div_le_div_of_nonneg_left hW.le hμ hμ1
    nlinarith
  have h := p1_thm_passive_cost_matched J a κ c Δ W s hκ hc hΔ.le hcd hW.le hs' hs1 q rate q' rate'
    (fun i => W * ω i) sn (fun i => W * ω' i) sn' hr hr' hq hq' (fun i => mul_nonneg hW.le (hω i))
    (fun i => mul_nonneg hW.le (hω' i)) (by rw [← mul_sum, hm, mul_one]) (by rw [← mul_sum, hm', mul_one])
    hsn hsn' (fun j hj => by simp_rw [mul_assoc, ← mul_sum]; rw [hmom j hj]) M T v hv A hA herr1 herr0
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have h1s : 0 < 1 - s := by linarith
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  set B := κ * (2 * W * Δ ^ J * (1 / (1 - (c + Δ)) ^ (J + 1))) / (1 - s) ^ 2 with hB
  set B' := κ * (2 * W * Δ ^ J * (1 / μ ^ (J + 1))) / (1 - s) ^ 2 with hB'
  have hBle : B ≤ B' := by
    rw [hB, hB']
    gcongr
  have hcΔ0 : 0 < 1 - (c + Δ) := by linarith
  have hB0 : 0 ≤ B := by
    rw [hB]
    positivity
  have h2 : 1 ≤ 2 * (1 + s) ^ 2 * B' ^ 2 * T := by
    refine h.trans ?_
    gcongr
  have e : 2 * (1 + s) ^ 2 * B' ^ 2 * T =
      T * Δ ^ (2 * J) / (μ ^ (2 * (J + 1)) * (1 - s) ^ 4 / (8 * (1 + s) ^ 2 * κ ^ 2 * W ^ 2)) := by
    rw [hB']
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity), one_mul] at h2
  rw [div_le_iff₀ (by positivity)]
  exact h2

/-- **Reset comparator for a moment-matched pair.** Same pair; `N` independent reset experiments, each recording
the impulse response at `T` dates with independent `N(0, v)` noise. Any acceptance region with both error
probabilities at most `1/4` has `N ≥ v μ^{2(J+1)} (1 − s)⁴/(16 κ⁴ W²) · Δ^{-2J}`, for every `T`. -/
theorem reset_matched_count {K K' : ℕ} (J : ℕ) (a κ c Δ W μ s : ℝ) (hκ : 0 < κ) (hW : 0 < W)
    (hμ : 0 < μ) (hc : 0 ≤ c) (hΔ : 0 < Δ) (hcΔ : c + Δ ≤ 1 - μ) (hs : |a| + κ * (W / μ) ≤ s)
    (hs1 : s < 1) (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (ω sn : Fin K → ℝ) (ω' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + Δ * sn i) (hr' : ∀ i, 1 - rate' i = c + Δ * sn' i)
    (hq : ∀ i, q i * rate i = W * ω i) (hq' : ∀ i, q' i * rate' i = W * ω' i)
    (hω : ∀ i, 0 ≤ ω i) (hω' : ∀ i, 0 ≤ ω' i) (hm : ∑ i, ω i = 1) (hm' : ∑ i, ω' i = 1)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1)
    (hmom : ∀ j, j < J → ∑ i, ω i * sn i ^ j = ∑ i, ω' i * sn' i ^ j)
    (N T : ℕ) (v : ℝ≥0) (hv : v ≠ 0) (A : Set (ObservationRecord (N * T))) (hA : MeasurableSet A)
    (herr0 : (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A
      ≤ 1 / 4)
    (herr1 : (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
      ≤ 1 / 4) :
    (v : ℝ) * μ ^ (2 * (J + 1)) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) / Δ ^ (2 * J) ≤ N := by
  have hμ1 : μ ≤ 1 - (c + Δ) := by linarith
  have hcd : c + Δ < 1 := by linarith
  have hcd0 : 0 < c + Δ := by linarith
  have hs' : |a| + |κ| * (W / (1 - (c + Δ))) ≤ s := by
    have : W / (1 - (c + Δ)) ≤ W / μ := div_le_div_of_nonneg_left hW.le hμ hμ1
    rw [abs_of_pos hκ]
    nlinarith
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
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
  let K1 := W / (1 - (c + Δ))
  have hK1 : ∀ n, ∑ m ∈ range n, |cohortKernel q rate m| ≤ K1 := fun n => by
    simp only [hk, mgKernel]
    exact p1_population_kernel_l1 w sn c Δ W hc hΔ.le hcd hw_nn hsum_le hsn n
  have hK1' : ∀ n, ∑ m ∈ range n, |cohortKernel q' rate' m| ≤ K1 := fun n => by
    simp only [hk', mgKernel]
    exact p1_population_kernel_l1 w' sn' c Δ W hc hΔ.le hcd hw'_nn hsum'_le hsn' n
  let E := 2 * W * Δ ^ J / (1 - (c + Δ)) ^ (J + 1)
  have hE : ∀ n, ∑ m ∈ range n, |cohortKernel q rate m - cohortKernel q' rate' m| ≤ E := fun n => by
    simp only [hk, hk']
    exact p1_kc_kernel_gap_l1 univ univ w sn w' sn' c Δ W J hc hΔ.le hcd0 hcd
      (fun i _ => hw_nn i) (fun i _ => hw'_nn i) (fun i _ => hsn i) (fun i _ => hsn' i)
      hsum_le hsum'_le (fun j hj => by simpa [mgMoment] using hmomW j hj) n
  have hH1 := p1_response_l1 a κ K1 s (cohortKernel q' rate') _ (p1_impulse_zero a κ q' rate')
    (p1_impulse_closed_loop_recursion a κ q' rate') hK1' hs' hs1
  have hD := p1_response_diff_l1 a κ K1 s E (|κ| / (1 - s)) (cohortKernel q rate) (cohortKernel q' rate')
    _ _ (p1_impulse_zero a κ _ _) (p1_impulse_zero a κ _ _)
    (p1_impulse_closed_loop_recursion a κ _ _) (p1_impulse_closed_loop_recursion a κ _ _)
    hK1 hs' hs1 hE hH1
  have h1s : 0 < 1 - s := by linarith
  have h1x : 0 < 1 - (c + Δ) := by linarith
  set X := 2 * κ ^ 2 * W / (μ ^ (J + 1) * (1 - s) ^ 2) * Δ ^ J with hX
  have hDval : |κ| * E * (|κ| / (1 - s)) / (1 - s) ≤ X := by
    dsimp only [E]
    rw [hX, abs_of_pos hκ]
    have hpow : μ ^ (J + 1) ≤ (1 - (c + Δ)) ^ (J + 1) := pow_le_pow_left₀ hμ.le hμ1 _
    have e : κ * (2 * W * Δ ^ J / (1 - (c + Δ)) ^ (J + 1)) * (κ / (1 - s)) / (1 - s) =
        2 * κ ^ 2 * W / ((1 - (c + Δ)) ^ (J + 1) * (1 - s) ^ 2) * Δ ^ J := by
      field_simp
    rw [e]
    gcongr
  have hl2_le_l1 : ∑ t ∈ range T,
      (actualCohortImpulse a κ q rate t - actualCohortImpulse a κ q' rate' t) ^ 2 ≤ X ^ 2 := by
    refine (p1_sq_sum_le_sq_abs_sum _ _).trans
      (pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) ?_ 2)
    exact (hD T).trans hDval
  have htest := p1_test_error_kl_lower_bound_general _ _ hA (1 / 4) (1 / 4) (by norm_num) herr0 herr1
  rw [p1_repeated_record_kl N T _ _ v hv] at htest
  have hvpos : 0 < (v : ℝ) := by positivity
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htest
  rw [le_div_iff₀ (by positivity)] at hle
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hmain : (v : ℝ) / 4 ≤ N * X ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl2_le_l1 hN]
  have e2 : (N : ℝ) * X ^ 2 = N * Δ ^ (2 * J) * (4 * κ ^ 4 * W ^ 2 / (μ ^ (2 * (J + 1)) * (1 - s) ^ 4)) := by
    rw [hX]
    field_simp
    ring
  rw [e2] at hmain
  rw [div_le_iff₀ (by positivity)]
  have hpos : 0 < 4 * κ ^ 4 * W ^ 2 / (μ ^ (2 * (J + 1)) * (1 - s) ^ 4) := by positivity
  have e3 : (v : ℝ) * μ ^ (2 * (J + 1)) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) =
      ((v : ℝ) / 4) / (4 * κ ^ 4 * W ^ 2 / (μ ^ (2 * (J + 1)) * (1 - s) ^ 4)) := by
    field_simp
    ring
  rw [e3, div_le_iff₀ hpos]
  linarith

/-- The body of Proposition 7.2(iii) for any pair of rules with the listed properties. -/
theorem horizon_of_rules (K : ℕ) (hK : 2 ≤ K) (sG ωG sR ωR : Fin K → ℝ) (hsGm : StrictMono sG)
    (hsR0 : sR ⟨0, by omega⟩ = -1) (hsGin0 : -1 < sG ⟨0, by omega⟩ ∧ sG ⟨0, by omega⟩ < 1)
    (hsGb : ∀ i, |sG i| ≤ 1) (hsRb : ∀ i, |sR i| ≤ 1) (hωGp : ∀ i, 0 < ωG i) (hωRp : ∀ i, 0 < ωR i)
    (hωGs : ∑ i, ωG i = 1) (hωRs : ∑ i, ωR i = 1)
    (hmom : ∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) :
      ∀ (a κ W μ s rhat Δ : ℝ), 0 < κ → 0 < W → 0 < μ → 0 < Δ → Δ ≤ rhat → rhat + 2 * Δ ≤ 1 - μ →
        |a| + κ * (W / μ) ≤ s → s < 1 →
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
        (∀ (M T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (Fin T → ℝ), MeasurableSet A →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q rate j / κ)).real A ≤ 1 / 4 →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q' rate' j / κ)).real Aᶜ ≤ 1 / 4 →
          μ ^ (4 * K) * (1 - s) ^ 4 / (8 * (1 + s) ^ 2 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ T) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A
            ≤ 1 / 4 →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
            ≤ 1 / 4 →
          (v : ℝ) * μ ^ (4 * K) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) / Δ ^ (4 * K - 2) ≤ N) := by
  intro a κ W μ s rhat Δ hκ hW hμ hΔ hΔr hwin hs hs1 q rate q' rate' hr hr' hq hq'
  set i0 : Fin K := ⟨0, by omega⟩ with hi0
  set m := sG i0 with hm
  have hm1 : -1 < m ∧ m < 1 := hsGin0
  set c := rhat + Δ * (1 - m) / 2 with hc
  have hcr : rhat ≤ c := by nlinarith
  have hcΔ : c + Δ ≤ 1 - μ := by nlinarith
  have hc0 : 0 ≤ c := by linarith
  have hr2 : ∀ i, 1 - rate i = c + Δ * sG i := fun i => by rw [hr i]
  have hr2' : ∀ i, 1 - rate' i = c + Δ * sR i := fun i => by rw [hr' i]
  -- memories and positivity of decay rates
  have hwinG : ∀ i, rhat - Δ ≤ 1 - rate i ∧ 1 - rate i ≤ rhat + 2 * Δ := fun i => by
    rw [hr2 i]
    have := abs_le.1 (hsGb i)
    constructor <;> nlinarith
  have hwinR : ∀ i, rhat - Δ ≤ 1 - rate' i ∧ 1 - rate' i ≤ rhat + 2 * Δ := fun i => by
    rw [hr2' i]
    have := abs_le.1 (hsRb i)
    constructor <;> nlinarith
  have hrateG : ∀ i, μ ≤ rate i := fun i => by
    have := abs_le.1 (hsGb i); have := hr2 i; nlinarith
  have hrateR : ∀ i, μ ≤ rate' i := fun i => by
    have := abs_le.1 (hsRb i); have := hr2' i; nlinarith
  have hqG : ∀ i, q i = W * ωG i / rate i := fun i => by
    have := (hμ.trans_le (hrateG i)).ne'
    rw [eq_div_iff this, hq i]
  have hqR : ∀ i, q' i = W * ωR i / rate' i := fun i => by
    have := (hμ.trans_le (hrateR i)).ne'
    rw [eq_div_iff this, hq' i]
  -- (b) budget gap
  have hgap : |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) := by
    have hd : Δ < 1 - c := by linarith
    have h := p1_targetK_budget_gap (a := a) (κ := κ) (W := W) univ univ sG ωG sR ωR (2 * K - 1) hκ.le hW.le
      hΔ.le hd (fun i _ => hsGb i) (fun i _ => hsRb i) (fun i _ => (hωGp i).le) (fun i _ => (hωRp i).le)
      hωGs hωRs (fun k hk => hmom k hk)
    have e1 : econBudget a κ q = a + κ * W * p1Activity univ sG ωG (1 - c) Δ := by
      have hsumq : ∑ i, q i = W * ∑ i, ωG i / (1 - c - Δ * sG i) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [hqG i, mul_div_assoc, show rate i = 1 - c - Δ * sG i by linarith [hr2 i]]
      unfold econBudget p1Activity
      rw [hsumq]
      ring
    have e2 : econBudget a κ q' = a + κ * W * p1Activity univ sR ωR (1 - c) Δ := by
      have hsumq : ∑ i, q' i = W * ∑ i, ωR i / (1 - c - Δ * sR i) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [hqR i, mul_div_assoc, show rate' i = 1 - c - Δ * sR i by linarith [hr2' i]]
      unfold econBudget p1Activity
      rw [hsumq]
      ring
    rw [e1, e2]
    refine h.trans ?_
    have hpow : μ ^ (2 * K) ≤ (1 - c) ^ (2 * K - 1) * (1 - c - Δ) := by
      have e : μ ^ (2 * K) = μ ^ (2 * K - 1) * μ := by
        rw [← pow_succ]; congr 1; omega
      rw [e]
      exact mul_le_mul (pow_le_pow_left₀ hμ.le (by linarith) _) (by linarith) hμ.le
        (pow_nonneg (by linarith) _)
    rw [mul_div_assoc]
    gcongr
  -- (c) removal
  have hremG : horizonRemoved κ rhat q rate = 0 := by
    unfold horizonRemoved
    rw [Finset.sum_eq_zero, mul_zero]
    intro i hi
    exfalso
    have hlt := (mem_filter.1 hi).2
    have hmi : m ≤ sG i := hsGm.monotone (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
    rw [hr2 i] at hlt
    nlinarith
  have hq'nn : ∀ i, 0 ≤ q' i := fun i => by
    rw [hqR i]; exact div_nonneg (mul_nonneg hW.le (hωRp i).le) (hμ.le.trans (hrateR i))
  have hremR : κ * W * ωR i0 ≤ horizonRemoved κ rhat q' rate' := by
    unfold horizonRemoved
    have hmem : i0 ∈ univ.filter (fun i => 1 - rate' i < rhat) := by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [hr2' i0, hsR0]
      nlinarith
    have hsingle := single_le_sum (fun i _ => hq'nn i) hmem
    have hrate1 : rate' i0 ≤ 1 := by
      have := hr2' i0; rw [hsR0] at this; nlinarith
    have hq0 : W * ωR i0 ≤ q' i0 := by
      rw [hqR i0, le_div_iff₀ (hμ.trans_le (hrateR i0))]
      exact mul_le_of_le_one_right (mul_nonneg hW.le (hωRp i0).le) hrate1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hq0.trans hsingle) hκ.le
  refine ⟨hwinG, hwinR, hgap, hremG, hremR, ?_, ?_, ?_⟩
  · -- (d)
    intro hsmall
    have hsep : econBudget a κ q' - horizonRemoved κ rhat q' rate' <
        econBudget a κ q - horizonRemoved κ rhat q rate := by
      rw [hremG, sub_zero]
      have hg := (abs_le.1 hgap).1
      have hlt : 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) < κ * W * ωR i0 := by
        rw [div_lt_iff₀ (by positivity)]
        have := mul_lt_mul_of_pos_left hsmall (by positivity : 0 < κ * W)
        nlinarith
      linarith
    exact ⟨hsep, fun sbar h1 h2 => ⟨h1, not_le.2 h2⟩⟩
  · -- (e) passive comparator
    intro M T v hv A hA herr1 herr0
    have h := passive_matched_length (2 * K - 1) a κ c Δ W μ s hκ hW hμ hc0 hΔ hcΔ hs hs1 q rate q' rate'
      ωG sG ωR sR hr2 hr2' hq hq' (fun i => (hωGp i).le) (fun i => (hωRp i).le) hωGs hωRs hsGb hsRb
      hmom M T v hv A hA herr1 herr0
    have e1 : 2 * (2 * K - 1 + 1) = 4 * K := by omega
    have e2 : 2 * (2 * K - 1) = 4 * K - 2 := by omega
    rwa [e1, e2] at h
  · -- (f) reset comparator
    intro N T v hv A hA herr0 herr1
    have h := reset_matched_count (2 * K - 1) a κ c Δ W μ s hκ hW hμ hc0 hΔ hcΔ hs hs1 q rate q' rate'
      ωG sG ωR sR hr2 hr2' hq hq' (fun i => (hωGp i).le) (fun i => (hωRp i).le) hωGs hωRs hsGb hsRb
      hmom N T v hv A hA herr0 herr1
    have e1 : 2 * (2 * K - 1 + 1) = 4 * K := by omega
    have e2 : 2 * (2 * K - 1) = 4 * K - 2 := by omega
    rwa [e1, e2] at h


/-- **Proposition 7.2(iii) (restriction by horizon), every `K ≥ 2`, end to end.** The `K`-point Gauss–Legendre
rule `(s^G, ω^G)` and the `K`-point Gauss–Radau rule `(s^R, ω^R)` (left endpoint `s^R_0 = −1`) on `[-1, 1]` depend
only on `K`; they have unit mass, positive weights and equal moments of degree `< 2K − 1`. For a cutoff `r̂`
and spacing `Δ` place both at memories `r_c + Δ s` with `r_c = r̂ + Δ (1 − s^G_0)/2` and total merged weight `W`.
Then:
(a) every memory lies in `[r̂ − Δ, r̂ + 2Δ]`;
(b) the budgets differ by at most `2 κ W Δ^{2K−1}/μ^{2K}`;
(c) halting every group with memory below `r̂` removes nothing in the Gauss economy and at least `κ W ω^R_0`
    (`ω^R_0 > 0`, a constant depending only on `K`) in the Gauss–Radau economy;
(d) once `2 Δ^{2K−1} < ω^R_0 μ^{2K}` the post-restriction budgets are strictly ordered, and for every ceiling
    in the resulting nonempty interval the restriction meets it in the Gauss–Radau economy and breaches it in the
    Gauss economy;
(e) deciding which, with both error probabilities at most `1/4`, from one passive record requires
    `T ≥ c Δ^{-(4K-2)}`, and (f) from `N` reset records requires `N ≥ c' σ² Δ^{-(4K-2)}`, with the explicit
    constants shown. -/
theorem prop_7_2_iii_horizon (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧
      (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) ∧
      ∀ (a κ W μ s rhat Δ : ℝ), 0 < κ → 0 < W → 0 < μ → 0 < Δ → Δ ≤ rhat → rhat + 2 * Δ ≤ 1 - μ →
        |a| + κ * (W / μ) ≤ s → s < 1 →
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
        (∀ (M T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (Fin T → ℝ), MeasurableSet A →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q rate j / κ)).real A ≤ 1 / 4 →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q' rate' j / κ)).real Aᶜ ≤ 1 / 4 →
          μ ^ (4 * K) * (1 - s) ^ 4 / (8 * (1 + s) ^ 2 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ T) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A
            ≤ 1 / 4 →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
            ≤ 1 / 4 →
          (v : ℝ) * μ ^ (4 * K) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) / Δ ^ (4 * K - 2) ≤ N) := by
  obtain ⟨sG, ωG, sR, ωR, hsGm, hsRm, hsR0, hsGin, hsGb, hsRb, hωGp, hωRp, hωGs, hωRs, hmom, _⟩ :=
    p1_gauss_radau_general_K_exists K hK
  exact ⟨sG, ωG, sR, ωR, hsGm, hsRm, hsR0, hsGb, hsRb, hωGp, hωRp, hωGs, hωRs, hmom,
    horizon_of_rules K hK sG ωG sR ωR hsGm hsR0 (hsGin ⟨0, by omega⟩) hsGb hsRb hωGp hωRp hωGs hωRs hmom⟩

/-- **Proposition 7.2(ii) (halting the largest group), for any moment-matched pair with distinct largest
weights.** Two `K`-group economies at memories `r_c + Δ s^ℓ_i` with merged weights `W ω^ℓ_i` (unit mass,
nodes in `[-1, 1]`, equal moments of degree `< 2K − 1`). Halting the largest group (largest `q_i`) leaves
`S^ℓ − κ max_i q^ℓ_i`. Then the budgets differ by at most `2 κ W Δ^{2K−1}/μ^{2K}`; the post-halt budgets are
separated by `κ W · margin` with `margin = p1TargetKMargin (max ω¹) (max ω²) (1 − r_c) Δ (2K − 1)`; when the margin
is positive every ceiling in the resulting nonempty interval is met by the halt in economy 2 and breached in
economy 1; and deciding which with both errors at most `1/4` needs `T ≥ c Δ^{-(4K-2)}` passive observations or
`N ≥ c' σ² Δ^{-(4K-2)}` reset records. -/
theorem prop_7_2_ii_halt_matched {K : ℕ} (hne : (univ : Finset (Fin K)).Nonempty)
    (s₁ ω₁ s₂ ω₂ : Fin K → ℝ) (hs₁ : ∀ i, |s₁ i| ≤ 1) (hs₂ : ∀ i, |s₂ i| ≤ 1)
    (hω₁ : ∀ i, 0 ≤ ω₁ i) (hω₂ : ∀ i, 0 ≤ ω₂ i) (hm₁ : ∑ i, ω₁ i = 1) (hm₂ : ∑ i, ω₂ i = 1)
    (hmom : ∀ j < 2 * K - 1, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j)
    (a κ W μ s rc Δ : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hμ : 0 < μ) (hΔ : 0 < Δ) (hrc : 0 ≤ rc)
    (hwin : rc + Δ ≤ 1 - μ) (hs : |a| + κ * (W / μ) ≤ s) (hs1 : s < 1)
    (q rate q' rate' : Fin K → ℝ)
    (hr : ∀ i, 1 - rate i = rc + Δ * s₁ i) (hr' : ∀ i, 1 - rate' i = rc + Δ * s₂ i)
    (hq : ∀ i, q i * rate i = W * ω₁ i) (hq' : ∀ i, q' i * rate' i = W * ω₂ i) :
    |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) ∧
    κ * W * p1TargetKMargin (univ.sup' hne ω₁) (univ.sup' hne ω₂) (1 - rc) Δ (2 * K - 1) ≤
      (econBudget a κ q - κ * univ.sup' hne q) - (econBudget a κ q' - κ * univ.sup' hne q') ∧
    (0 < p1TargetKMargin (univ.sup' hne ω₁) (univ.sup' hne ω₂) (1 - rc) Δ (2 * K - 1) →
      econBudget a κ q' - κ * univ.sup' hne q' < econBudget a κ q - κ * univ.sup' hne q ∧
      ∀ sbar, econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar →
        sbar < econBudget a κ q - κ * univ.sup' hne q →
        econBudget a κ q' - κ * univ.sup' hne q' ≤ sbar ∧
        ¬ (econBudget a κ q - κ * univ.sup' hne q ≤ sbar)) ∧
    (∀ (M T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (Fin T → ℝ), MeasurableSet A →
      (obsLaw M T v (fun j => actualCohortImpulse a κ q rate j / κ)).real A ≤ 1 / 4 →
      (obsLaw M T v (fun j => actualCohortImpulse a κ q' rate' j / κ)).real Aᶜ ≤ 1 / 4 →
      μ ^ (2 * (2 * K - 1 + 1)) * (1 - s) ^ 4 / (8 * (1 + s) ^ 2 * κ ^ 2 * W ^ 2) /
        Δ ^ (2 * (2 * K - 1)) ≤ T) ∧
    (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
      (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A ≤ 1 / 4 →
      (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
        ≤ 1 / 4 →
      (v : ℝ) * μ ^ (2 * (2 * K - 1 + 1)) * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) /
        Δ ^ (2 * (2 * K - 1)) ≤ N) := by
  have hd : Δ < 1 - rc := by linarith
  have hrate₁ : ∀ i, μ ≤ rate i := fun i => by
    have := abs_le.1 (hs₁ i); have := hr i; nlinarith
  have hrate₂ : ∀ i, μ ≤ rate' i := fun i => by
    have := abs_le.1 (hs₂ i); have := hr' i; nlinarith
  have hfun₁ : q = fun i => W * ω₁ i / (1 - rc - Δ * s₁ i) := by
    funext i
    have hne0 := (hμ.trans_le (hrate₁ i)).ne'
    rw [show 1 - rc - Δ * s₁ i = rate i by linarith [hr i], eq_div_iff hne0, hq i]
  have hfun₂ : q' = fun i => W * ω₂ i / (1 - rc - Δ * s₂ i) := by
    funext i
    have hne0 := (hμ.trans_le (hrate₂ i)).ne'
    rw [show 1 - rc - Δ * s₂ i = rate' i by linarith [hr' i], eq_div_iff hne0, hq' i]
  have e₁ : econBudget a κ q = a + κ * W * p1Activity univ s₁ ω₁ (1 - rc) Δ := by
    unfold econBudget p1Activity
    rw [hfun₁, mul_assoc, mul_sum]
    simp only [mul_div_assoc, ← mul_sum]
  have e₂ : econBudget a κ q' = a + κ * W * p1Activity univ s₂ ω₂ (1 - rc) Δ := by
    unfold econBudget p1Activity
    rw [hfun₂, mul_assoc, mul_sum]
    simp only [mul_div_assoc, ← mul_sum]
  have hgap : |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) := by
    have h := p1_targetK_budget_gap (a := a) (κ := κ) (W := W) univ univ s₁ ω₁ s₂ ω₂ (2 * K - 1) hκ.le
      hW.le hΔ.le hd (fun i _ => hs₁ i) (fun i _ => hs₂ i) (fun i _ => hω₁ i) (fun i _ => hω₂ i)
      hm₁ hm₂ (fun k hk => hmom k hk)
    rw [e₁, e₂]
    refine h.trans ?_
    have hK : 0 < K := by obtain ⟨i, _⟩ := hne; exact Nat.pos_of_ne_zero (fun h => by subst h; exact i.elim0)
    have hpow : μ ^ (2 * K) ≤ (1 - rc) ^ (2 * K - 1) * (1 - rc - Δ) := by
      have e : μ ^ (2 * K) = μ ^ (2 * K - 1) * μ := by
        rw [← pow_succ]; congr 1; omega
      rw [e]
      exact mul_le_mul (pow_le_pow_left₀ hμ.le (by linarith) _) (by linarith) hμ.le
        (pow_nonneg (by linarith) _)
    rw [mul_div_assoc]
    gcongr
  have hsep := p1_targetK_separation (a := a) (κ := κ) (W := W) univ univ hne hne s₁ ω₁ s₂ ω₂
    (2 * K - 1) hκ.le hW.le hΔ.le hd (fun i _ => hs₁ i) (fun i _ => hs₂ i) (fun i _ => hω₁ i)
    (fun i _ => hω₂ i) hm₁ hm₂ (fun k hk => hmom k hk)
  have hsep' : κ * W * p1TargetKMargin (univ.sup' hne ω₁) (univ.sup' hne ω₂) (1 - rc) Δ (2 * K - 1) ≤
      (econBudget a κ q - κ * univ.sup' hne q) - (econBudget a κ q' - κ * univ.sup' hne q') := by
    rw [e₁, e₂, hfun₁, hfun₂]
    exact hsep
  refine ⟨hgap, hsep', ?_, ?_, ?_⟩
  · intro hmargin
    have hlt : econBudget a κ q' - κ * univ.sup' hne q' < econBudget a κ q - κ * univ.sup' hne q := by
      have : 0 < κ * W * p1TargetKMargin (univ.sup' hne ω₁) (univ.sup' hne ω₂) (1 - rc) Δ (2 * K - 1) :=
        by positivity
      linarith
    exact ⟨hlt, fun sbar h1 h2 => ⟨h1, not_le.2 h2⟩⟩
  · intro M T v hv A hA herr1 herr0
    exact passive_matched_length (2 * K - 1) a κ rc Δ W μ s hκ hW hμ hrc hΔ hwin hs hs1 q rate q' rate'
      ω₁ s₁ ω₂ s₂ hr hr' hq hq' hω₁ hω₂ hm₁ hm₂ hs₁ hs₂ hmom M T v hv A hA herr1 herr0
  · intro N T v hv A hA herr0 herr1
    exact reset_matched_count (2 * K - 1) a κ rc Δ W μ s hκ hW hμ hrc hΔ hwin hs hs1 q rate q' rate'
      ω₁ s₁ ω₂ s₂ hr hr' hq hq' hω₁ hω₂ hm₁ hm₂ hs₁ hs₂ hmom N T v hv A hA herr0 herr1

theorem gr_sup_weights (hne : (univ : Finset (Fin 2)).Nonempty) :
    univ.sup' hne grGWeight = 1 / 2 ∧ univ.sup' hne grRWeight = 3 / 4 := by
  constructor
  · apply le_antisymm
    · exact sup'_le hne _ fun i _ => by fin_cases i <;> norm_num [grGWeight]
    · exact le_trans (by norm_num [grGWeight]) (le_sup' grGWeight (mem_univ (0 : Fin 2)))
  · apply le_antisymm
    · exact sup'_le hne _ fun i _ => by fin_cases i <;> norm_num [grRWeight]
    · exact le_trans (by norm_num [grRWeight]) (le_sup' grRWeight (mem_univ (1 : Fin 2)))

/-- **Proposition 7.2(ii) for `K = 2`, unconditional.** Economy 1 is the two-point Gauss rule (nodes `±1/√3`,
weights `1/2, 1/2`), economy 2 the two-point Gauss–Radau rule (nodes `−1, 1/3`, weights `1/4, 3/4`), at memories
`r_c + Δ s` with total merged weight `W`. There is `δ > 0` (depending only on `r_c`) such that for every spacing
`0 < Δ < δ` the post-halt budgets are strictly ordered, every ceiling between them is met by halting the largest
group in the Gauss–Radau economy and breached in the Gauss economy, and deciding which with both error
probabilities at most `1/4` requires `T ≥ c Δ^{-6}` passive observations and `N ≥ c' σ² Δ^{-6}` reset records. -/
theorem prop_7_2_ii_halt_two (a κ W μ s rc : ℝ) (hκ : 0 < κ) (hW : 0 < W) (hμ : 0 < μ) (hrc : 0 ≤ rc)
    (hrc1 : rc < 1) (hs : |a| + κ * (W / μ) ≤ s) (hs1 : s < 1) :
    ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ → rc + Δ ≤ 1 - μ →
      ∀ (q rate q' rate' : Fin 2 → ℝ),
        (∀ i, 1 - rate i = rc + Δ * grGNode i) → (∀ i, 1 - rate' i = rc + Δ * grRNode i) →
        (∀ i, q i * rate i = W * grGWeight i) → (∀ i, q' i * rate' i = W * grRWeight i) →
        |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ 3 / μ ^ 4 ∧
        econBudget a κ q' - κ * univ.sup' univ_nonempty q' <
          econBudget a κ q - κ * univ.sup' univ_nonempty q ∧
        (∀ sbar, econBudget a κ q' - κ * univ.sup' univ_nonempty q' ≤ sbar →
          sbar < econBudget a κ q - κ * univ.sup' univ_nonempty q →
          econBudget a κ q' - κ * univ.sup' univ_nonempty q' ≤ sbar ∧
          ¬ (econBudget a κ q - κ * univ.sup' univ_nonempty q ≤ sbar)) ∧
        (∀ (M T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (Fin T → ℝ), MeasurableSet A →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q rate j / κ)).real A ≤ 1 / 4 →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q' rate' j / κ)).real Aᶜ ≤ 1 / 4 →
          μ ^ 8 * (1 - s) ^ 4 / (8 * (1 + s) ^ 2 * κ ^ 2 * W ^ 2) / Δ ^ 6 ≤ T) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ A : Set (ObservationRecord (N * T)), MeasurableSet A →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v).real A
            ≤ 1 / 4 →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v).real Aᶜ
            ≤ 1 / 4 →
          (v : ℝ) * μ ^ 8 * (1 - s) ^ 4 / (16 * κ ^ 4 * W ^ 2) / Δ ^ 6 ≤ N) := by
  obtain ⟨δ, hδ, hpos⟩ := p1_targetK_margin_eventually_pos (v₁ := 1 / 2) (v₂ := 3 / 4) 3 (by norm_num)
    (by linarith : (0 : ℝ) < 1 - rc) (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro Δ hΔ hΔδ hwin q rate q' rate' hr hr' hq hq'
  obtain ⟨hbG, hbR⟩ := p1_gr_node_bounds
  obtain ⟨hpG, hpR⟩ := p1_gr_positive_weights
  obtain ⟨hmG, hmR⟩ := p1_gr_normalized_weights
  have hmom : ∀ j < 2 * 2 - 1, ∑ i, grGWeight i * grGNode i ^ j = ∑ i, grRWeight i * grRNode i ^ j := by
    intro j hj
    have := p1_gr_three_matched_moments 1 j (by omega)
    simpa only [one_mul] using this
  have hne : (univ : Finset (Fin 2)).Nonempty := univ_nonempty
  obtain ⟨hsupG, hsupR⟩ := gr_sup_weights hne
  have h := prop_7_2_ii_halt_matched hne grGNode grGWeight grRNode grRWeight hbG hbR
    (fun i => (hpG i).le) (fun i => (hpR i).le) hmG hmR hmom a κ W μ s rc Δ hκ hW hμ hΔ hrc hwin hs hs1
    q rate q' rate' hr hr' hq hq'
  rw [hsupG, hsupR] at h
  obtain ⟨hgap, -, hsep, hpas, hres⟩ := h
  obtain ⟨hlt, hint⟩ := hsep (hpos Δ hΔ.le hΔδ)
  exact ⟨hgap, hlt, hint, hpas, hres⟩

end Paper1Revision41
