import PublicationRevision86e
import PublicationRevision53b

/-!
# Paper 1, Revision 86f: the confidence level in Theorem 7.5(ii), and randomized tests

* `main_7_5_ii_passive_rate`: the budget effect of a restriction from one passive record in each regime, with one
  constant for all accuracies and all confidence levels.
* `main_7_2_ii_randomized`, `main_7_2_iii_randomized`: the pairs of Proposition 7.2(ii) and (iii) with the sample
  sizes of Theorems 7.1(ii)-(iii) and 7.5(i) for every measurable test `φ : record → [0, 1]`, with the constants of
  `main_7_2_ii` and `main_7_2_iii`. A measurable rejection region `A` is the case `φ = 1_A`.

`matched_pair_randomized` holds for any two rules with equal moments below `2K - 1`. The steps
`stationary_matched_length_of_kl`, `reset_matched_count_of_kl` and `tap_record_lower_of_kl` repeat the proofs of
`Paper1Revision41.stationary_matched_length`, `Paper1Revision41.reset_matched_count` and `tap_record_lower` from a
lower bound on the divergence of the two records; the bound for a randomized test is
`Paper1Revision53b.kl_lower_bound_randomized_test`. -/

namespace Paper1Revision86

universe u v

section Rate

open Set MeasureTheory ProbabilityTheory
open scoped NNReal
open Paper1Revision41 Paper1Revision84

set_option maxHeartbeats 2000000 in
/-- **Theorem 7.5(ii), one passive record in each regime, with the printed dependence on the confidence level.** `C`
depends only on `(κ, 𝔪, r̄, W̄)` and is fixed before the accuracy `ε` and the level `β`: `T₀, T₁ ≥ C ε⁻² β⁻¹ (1 +
log(1/ε))²` usable rows give the budget effect to accuracy `ε` with probability at least `1 - 4β`. The two records may
depend on each other in any way. (In `main_7_5_ii_passive` the constants are chosen after `β`.) -/
theorem main_7_5_ii_passive_rate (κ m rbar Wbar : ℝ) (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1)
    (hW : 0 ≤ Wbar) :
    ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L : ℕ, ∃ hL : 0 < L, ∀ β : ℝ, 0 < β → β ≤ 1 →
      ∀ T₀ T₁ : ℕ, C*(ε^2)⁻¹*β⁻¹*(1+Real.log (1/ε))^2 ≤ T₀ → C*(ε^2)⁻¹*β⁻¹*(1+Real.log (1/ε))^2 ≤ T₁ →
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type u} (s : Finset ι)
        (p : ι → Prop) [DecidablePred p] (w r : ι → ℝ) (a : ℝ) (σ₀ σ₁ : ℝ≥0) (e₀ x₀ e₁ x₁ : ℤ → Ω → ℝ) (o₀ o₁ : ℤ),
      0 ≤ a → 0 < σ₀ → 0 < σ₁ → (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, r i ∈ Icc 0 rbar) → ∑ i ∈ s, w i ≤ Wbar →
      a+κ*∑ i ∈ s, w i/(1-r i) ≤ 1-m → PassiveProcess P s w r a κ e₀ x₀ → GaussianShocks P e₀ σ₀ →
      PassiveProcess P (s.filter fun i => ¬ p i) w r a κ e₁ x₁ → GaussianShocks P e₁ σ₁ →
      P.real {ω | ε < |(passiveBudgetFit (T₀+L) L hL a (errorRecord x₀ (T₀+L) o₀ ω)-
        passiveBudgetFit (T₁+L) L hL a (errorRecord x₁ (T₁+L) o₁ ω))-κ*∑ i ∈ s.filter p, w i/(1-r i)|} ≤ 4*β := by
  obtain ⟨C, hC, h⟩ := main_7_1_i_rate.{u, v} κ m rbar Wbar hκ hm hr0 hr1 hW
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C*4*(1+Real.log 2)^2, by positivity, fun ε hε hε1 => ?_⟩
  obtain ⟨L, hL, h⟩ := h (ε/2) (by positivity) (by linarith)
  refine ⟨L, hL, ?_⟩
  intro β hβ hβ1 T₀ T₁ h0 h1 Ω _ P _ ι s p _ w r a σ₀ σ₁ e₀ x₀ e₁ x₁ o₀ o₁ ha hσ₀ hσ₁ hw hr hWs hS hx₀ he₀ hx₁ he₁
  have hlog : 0 ≤ Real.log (1/ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hle : C*((ε/2)^2)⁻¹*β⁻¹*(1+Real.log (1/(ε/2)))^2 ≤
      C*4*(1+Real.log 2)^2*(ε^2)⁻¹*β⁻¹*(1+Real.log (1/ε))^2 := by
    have e1 : Real.log (1/(ε/2)) = Real.log 2+Real.log (1/ε) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
    have e2 : (1+Real.log (1/(ε/2)))^2 ≤ ((1+Real.log 2)*(1+Real.log (1/ε)))^2 := by
      rw [e1]; refine pow_le_pow_left₀ (by positivity) ?_ 2; nlinarith [mul_nonneg hl2.le hlog]
    calc _ ≤ C*((ε/2)^2)⁻¹*β⁻¹*((1+Real.log 2)*(1+Real.log (1/ε)))^2 := by gcongr
      _ = _ := by field_simp; ring
  have hsub : s.filter (fun i => ¬ p i) ⊆ s := Finset.filter_subset _ _
  have hsplit : (∑ i ∈ s.filter p, w i/(1-r i))+∑ i ∈ s.filter (fun i => ¬ p i), w i/(1-r i) =
      ∑ i ∈ s, w i/(1-r i) := Finset.sum_filter_add_sum_filter_not s p _
  have hnn : 0 ≤ ∑ i ∈ s.filter p, w i/(1-r i) := Finset.sum_nonneg fun i hi => by
    have hi := Finset.filter_subset _ _ hi
    exact div_nonneg (hw i hi) (by linarith [(hr i hi).2])
  have hS1 : a+κ*∑ i ∈ s.filter (fun i => ¬ p i), w i/(1-r i) ≤ 1-m := by nlinarith [mul_nonneg hκ.le hnn]
  have hWs1 : ∑ i ∈ s.filter (fun i => ¬ p i), w i ≤ Wbar :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => hw i hi).trans hWs
  have g0 := h β hβ hβ1 T₀ (hle.trans h0) P s w r a σ₀ e₀ x₀ o₀ ha hσ₀ hw hr hWs hS hx₀ he₀
  have g1 := h β hβ hβ1 T₁ (hle.trans h1) P _ w r a σ₁ e₁ x₁ o₁ ha hσ₁ (fun i hi => hw i (hsub hi))
    (fun i hi => hr i (hsub hi)) hWs1 hS1 hx₁ he₁
  rw [← hsplit] at g0
  set A₀ : Set Ω := {ω | ε/2 < |passiveBudgetFit (T₀+L) L hL a (errorRecord x₀ (T₀+L) o₀ ω)-
    (a+κ*(∑ i ∈ s.filter p, w i/(1-r i)+∑ i ∈ s.filter (fun i => ¬ p i), w i/(1-r i)))|} with hA₀
  set A₁ : Set Ω := {ω | ε/2 < |passiveBudgetFit (T₁+L) L hL a (errorRecord x₁ (T₁+L) o₁ ω)-
    (a+κ*∑ i ∈ s.filter (fun i => ¬ p i), w i/(1-r i))|} with hA₁
  refine le_trans (measureReal_mono (s₂ := A₀ ∪ A₁) ?_ (measure_ne_top P _))
    ((measureReal_union_le A₀ A₁).trans (by linarith [add_le_add g0 g1]))
  intro ω hω
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  simp only [hA₀, hA₁, Set.mem_ofPred_eq, not_lt, mul_add] at hcon
  have c0 := abs_le.1 hcon.1
  have c1 := abs_le.1 hcon.2
  rw [Set.mem_ofPred_eq] at hω
  rcases lt_abs.1 hω with hω | hω <;> linarith [c0.1, c0.2, c1.1, c1.2]

end Rate

section Divergence

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal NNReal
open CurrentMM Paper1Revision39 Paper1Revision27 Paper1Revision31 Paper1Revision41

/-- Passive record of length `n`: if the two stationary laws of a moment-matched pair have divergence at least `1/2`,
then `n ≥ (1 - s)¹⁰ μ^{2(J+1)}/(4096 κ² W²) Δ^{-2J}`. -/
theorem stationary_matched_length_of_kl {K K' : ℕ} (J : ℕ) (a κ c Δ W μ s σ : ℝ) (hκ : 0 < κ) (hW : 0 < W)
    (hμ : 0 < μ) (hc : 0 ≤ c) (hΔ : 0 < Δ) (hcΔ : c + Δ ≤ 1 - μ) (hs : |a| + κ * (W / μ) ≤ s)
    (hs1 : s < 1) (hσ : 0 < σ)
    (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (ω sn : Fin K → ℝ) (ω' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + Δ * sn i) (hr' : ∀ i, 1 - rate' i = c + Δ * sn' i)
    (hq : ∀ i, q i * rate i = W * ω i) (hq' : ∀ i, q' i * rate' i = W * ω' i)
    (hω : ∀ i, 0 ≤ ω i) (hω' : ∀ i, 0 ≤ ω' i) (hm : ∑ i, ω i = 1) (hm' : ∑ i, ω' i = 1)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1)
    (hmom : ∀ j, j < J → ∑ i, ω i * sn i ^ j = ∑ i, ω' i * sn' i ^ j)
    (n : ℕ) (htest : ENNReal.ofReal (2 * (1 - 1 / 4 - 1 / 4) ^ 2) ≤
      klDiv (stationaryRecordLaw a κ q rate σ n) (stationaryRecordLaw a κ q' rate' σ n)) :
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

/-- Reset records: the same for `N` noisy impulse responses, `N ≥ v μ^{2(J+1)} (1 - s)⁴/(16 κ⁴ W²) Δ^{-2J}`. -/
theorem reset_matched_count_of_kl {K K' : ℕ} (J : ℕ) (a κ c Δ W μ s : ℝ) (hκ : 0 < κ) (hW : 0 < W)
    (hμ : 0 < μ) (hc : 0 ≤ c) (hΔ : 0 < Δ) (hcΔ : c + Δ ≤ 1 - μ) (hs : |a| + κ * (W / μ) ≤ s)
    (hs1 : s < 1) (q rate : Fin K → ℝ) (q' rate' : Fin K' → ℝ) (ω sn : Fin K → ℝ) (ω' sn' : Fin K' → ℝ)
    (hr : ∀ i, 1 - rate i = c + Δ * sn i) (hr' : ∀ i, 1 - rate' i = c + Δ * sn' i)
    (hq : ∀ i, q i * rate i = W * ω i) (hq' : ∀ i, q' i * rate' i = W * ω' i)
    (hω : ∀ i, 0 ≤ ω i) (hω' : ∀ i, 0 ≤ ω' i) (hm : ∑ i, ω i = 1) (hm' : ∑ i, ω' i = 1)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1)
    (hmom : ∀ j, j < J → ∑ i, ω i * sn i ^ j = ∑ i, ω' i * sn' i ^ j)
    (N T : ℕ) (v : ℝ≥0) (hv : v ≠ 0) (htest : ENNReal.ofReal (2 * (1 - 1 / 4 - 1 / 4) ^ 2) ≤
      klDiv (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate)) v)
        (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate')) v)) :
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

end Divergence

section Randomized

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal
open Paper1Revision27 Paper1Revision31 Paper1Revision33 Paper1Revision34 Paper1Revision40 Paper1Revision41
  Paper1Revision82 Paper1Revision84 Paper1Revision85 CurrentMM

/-- Tap records: the same for `N` noisy records of the first `T` kernel values. -/
theorem tap_record_lower_of_kl (K : ℕ) (hK : 1 ≤ K) (s₁ ω₁ s₂ ω₂ : Fin K → ℝ) (hb1 : ∀ i, |s₁ i| ≤ 1)
    (hb2 : ∀ i, |s₂ i| ≤ 1)
    (hp1 : ∀ i, 0 ≤ ω₁ i) (hp2 : ∀ i, 0 ≤ ω₂ i) (hs1 : ∑ i, ω₁ i = 1) (hs2 : ∑ i, ω₂ i = 1)
    (hmom : ∀ j < 2*K-1, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) (W μ c Δ : ℝ) (hW : 0 < W) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hc : 0 ≤ c) (hwin : c+Δ ≤ 1-μ) (N T : ℕ) (v : ℝ≥0) (hv : v ≠ 0)
    (htest : ENNReal.ofReal (1/4) ≤
      InformationTheory.klDiv (gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ω₁ i*(c+Δ*s₁ i)^j) v)
        (gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ω₂ i*(c+Δ*s₂ i)^j) v)) :
    (v:ℝ)*μ^(4*K)/(8*W^2)/Δ^(4*K-2) ≤ N := by
  have hvpos : 0 < (v:ℝ) := by positivity
  rw [p1_repeated_record_kl N T _ _ v hv] at htest
  have hl1 := p1_matched_kernel_gap_l1 (fun i => W*ω₁ i) s₁ (fun i => W*ω₂ i) s₂ c Δ W (2*K-1) hΔ.le
    (by rw [abs_of_nonneg hc]; linarith) (fun i => mul_nonneg hW.le (hp1 i)) (fun i => mul_nonneg hW.le (hp2 i))
    (by rw [← Finset.mul_sum, hs1, mul_one]) (by rw [← Finset.mul_sum, hs2, mul_one]) hb1 hb2
    (fun j hj => by simp only [mul_assoc, ← Finset.mul_sum]; rw [hmom j hj]) T
  set d : ℕ → ℝ := fun m => ∑ i, W*ω₁ i*(c+Δ*s₁ i)^m-∑ i, W*ω₂ i*(c+Δ*s₂ i)^m with hd
  have hG : 2*W*Δ^(2*K-1)*(1/(1-(|c|+Δ))^(2*K-1+1)) ≤ 2*W*Δ^(2*K-1)/μ^(2*K) := by
    rw [abs_of_nonneg hc, show 2*K-1+1 = 2*K by omega, mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hμ.le (by linarith) _)
  have hsq : (∑ t ∈ Finset.range T, (d t)^2) ≤ (2*W*Δ^(2*K-1)/μ^(2*K))^2 := by
    calc (∑ t ∈ Finset.range T, (d t)^2) ≤ (∑ t ∈ Finset.range T, |d t|)^2 := by
          rw [show (∑ t ∈ Finset.range T, (d t)^2) = ∑ t ∈ Finset.range T, |d t|^2 from
            Finset.sum_congr rfl fun t _ => (sq_abs _).symm]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hl1.trans hG) 2
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htest
  rw [le_div_iff₀ (by positivity)] at hle
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hv2 : (v:ℝ) ≤ 2*N*(2*W*Δ^(2*K-1)/μ^(2*K))^2 := by nlinarith [mul_le_mul_of_nonneg_left hsq hN]
  rw [div_div, div_le_iff₀ (by positivity)]
  have e1 : (Δ^(2*K-1))^2 = Δ^(4*K-2) := by rw [← pow_mul]; congr 1; omega
  have e2 : (μ^(2*K))^2 = μ^(4*K) := by rw [← pow_mul]; congr 1; omega
  have e3 : 2*N*(2*W*Δ^(2*K-1)/μ^(2*K))^2*μ^(4*K) = N*(8*W^2*Δ^(4*K-2)) := by
    rw [div_pow, mul_pow, mul_pow, e1, e2]; field_simp; ring
  calc (v:ℝ)*μ^(4*K) ≤ 2*N*(2*W*Δ^(2*K-1)/μ^(2*K))^2*μ^(4*K) := mul_le_mul_of_nonneg_right hv2 (by positivity)
    _ = _ := e3

/-- A test with values in `[0, 1]` and both errors at most `1/4` forces divergence at least `1/2`. -/
theorem kl_of_randomized {X : Type*} [MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (φ : X → ℝ) (hφ : Measurable φ) (h01 : ∀ y, φ y ∈ Icc (0:ℝ) 1) (h0 : ∫ y, φ y ∂P ≤ 1/4)
    (h1 : ∫ y, (1-φ y) ∂Q ≤ 1/4) : ENNReal.ofReal (2 * (1 - 1 / 4 - 1 / 4) ^ 2) ≤ InformationTheory.klDiv P Q :=
  Paper1Revision53b.kl_lower_bound_randomized_test P Q φ hφ (fun y => (h01 y).1) (fun y => (h01 y).2) (1/4) (1/4)
    (by norm_num) h0 h1

/-- The law of a passive record of a cohort economy, in the form used by the lower bounds. -/
theorem passive_record_stationary_law {K : ℕ} (a κ b m : ℝ) (w r : Fin K → ℝ) (σ : ℝ≥0) (n : ℕ) (ha : 0 ≤ a)
    (hκ : 0 < κ) (hm : 0 < m) (hb1 : b < 1) (hσ : 0 < σ) (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, r i ∈ Icc 0 b)
    (hS : a+κ*∑ i, w i/(1-r i) ≤ 1-m) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {e x : ℤ → Ω → ℝ} (h : PassiveProcess P Finset.univ w r a κ e x) (he : GaussianShocks P e σ) (o : ℤ) :
    P.map (errorRecord x n o) = stationaryRecordLaw a κ (fun i => w i/(1-r i)) (fun i => 1-r i) σ n := by
  rw [passive_record_law h hσ he ha hκ.le hm hb1 (fun i _ => hw i) (fun i _ => hr i) hS _ response_zero
    response_step n o]
  exact Paper1Revision51.recordLaw_eq_stationaryRecordLaw n a κ hκ.ne' _ _ w r
    (fun i => div_mul_cancel₀ _ (by have := (hr i).2; intro h; linarith)) (fun i => by ring) σ _ response_zero
    response_step

/-- **Sample sizes for randomized tests, any moment-matched pair.** Two rules with `K` nodes in `[-1, 1]`, weights of
unit mass and equal moments below `2K - 1`; economies with weights `W ω` and memory rates `c + Δ s`. A measurable `φ :
record → [0, 1]` with both errors at most `1/4` needs `n ≥ (1-S)¹⁰ μ^{4K}/(4096 κ² W²) Δ^{-(4K-2)}` observations of
one passive record of the processes, or `N ≥ v μ^{4K} (1-S)⁴/(16 κ⁴ W²) Δ^{-(4K-2)}` reset records, or `N ≥ v
μ^{4K}/(8 W²) Δ^{-(4K-2)}` tap records. -/
theorem matched_pair_randomized (K : ℕ) (hK : 1 ≤ K) (s₁ ω₁ s₂ ω₂ : Fin K → ℝ) (hb1 : ∀ i, |s₁ i| ≤ 1)
    (hb2 : ∀ i, |s₂ i| ≤ 1) (hp1 : ∀ i, 0 ≤ ω₁ i) (hp2 : ∀ i, 0 ≤ ω₂ i) (hs1 : ∑ i, ω₁ i = 1) (hs2 : ∑ i, ω₂ i = 1)
    (hmom : ∀ j < 2*K-1, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) (a κ W μ S c Δ : ℝ) (σ : ℝ≥0) (ha : 0 ≤ a) (hκ : 0 < κ)
    (hW : 0 < W) (hμ : 0 < μ) (hΔ : 0 < Δ) (hΔc : Δ ≤ c) (hwin : c+Δ ≤ 1-μ) (hS : a+κ*(W/μ) ≤ S) (hS1 : S < 1)
    (hσ : 0 < σ) :
    let r₁ := fun i => c+Δ*s₁ i
    let r₂ := fun i => c+Δ*s₂ i
    (∀ {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
      [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (e x : ℤ → Ω → ℝ) (e' x' : ℤ → Ω' → ℝ) (o : ℤ) (n : ℕ),
      PassiveProcess P Finset.univ (fun i => W*ω₁ i) r₁ a κ e x → GaussianShocks P e σ →
      PassiveProcess P' Finset.univ (fun i => W*ω₂ i) r₂ a κ e' x' → GaussianShocks P' e' σ →
      ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
        ∫ ω, φ (errorRecord x n o ω) ∂P ≤ 1/4 → ∫ ω, (1-φ (errorRecord x' n o ω)) ∂P' ≤ 1/4 →
        (1-S)^10*μ^(4*K)/(4096*κ^2*W^2)/Δ^(4*K-2) ≤ n) ∧
    (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : ObservationRecord (N*T) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
      ∫ y, φ y ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T (actualCohortImpulse a κ (fun i => W*ω₁ i/(1-r₁ i))
        fun i => 1-r₁ i)) v) ≤ 1/4 →
      ∫ y, (1-φ y) ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T (actualCohortImpulse a κ (fun i => W*ω₂ i/(1-r₂ i))
        fun i => 1-r₂ i)) v) ≤ 1/4 →
      (v:ℝ)*μ^(4*K)*(1-S)^4/(16*κ^4*W^2)/Δ^(4*K-2) ≤ N) ∧
    (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : ObservationRecord (N*T) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
      ∫ y, φ y ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ω₁ i*r₁ i^j) v) ≤ 1/4 →
      ∫ y, (1-φ y) ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ω₂ i*r₂ i^j) v) ≤ 1/4 →
      (v:ℝ)*μ^(4*K)/(8*W^2)/Δ^(4*K-2) ≤ N) := by
  intro r₁ r₂
  have hc : 0 ≤ c := hΔ.le.trans hΔc
  have hmem (s : Fin K → ℝ) (hs : ∀ i, |s i| ≤ 1) (i : Fin K) : c+Δ*s i ∈ Icc 0 (1-μ) := by
    obtain ⟨h1, h2⟩ := abs_le.mp (hs i)
    constructor <;> nlinarith
  have hne (s : Fin K → ℝ) (hs : ∀ i, |s i| ≤ 1) (i : Fin K) : 1-(c+Δ*s i) ≠ 0 := by
    have := (hmem s hs i).2; intro h; linarith
  have hWsum (ω : Fin K → ℝ) (h : ∑ i, ω i = 1) : ∑ i, W*ω i ≤ W := by rw [← Finset.mul_sum, h, mul_one]
  have hSa : |a|+κ*(W/μ) ≤ S := by rw [abs_of_nonneg ha]; exact hS
  have e1 : 2*(2*K-1+1) = 4*K := by omega
  have e2 : 2*(2*K-1) = 4*K-2 := by omega
  have hσr : (0:ℝ) < σ := hσ
  refine ⟨?_, ?_, ?_⟩
  · intro Ω Ω' _ _ P P' _ _ e x e' x' o n hx he hx' he' φ hφ h01 h0 h1
    have l1 := passive_record_stationary_law a κ (1-μ) (1-S) (fun i => W*ω₁ i) r₁ σ n ha hκ (by linarith)
      (by linarith) hσ
      (fun i => mul_nonneg hW.le (hp1 i)) (hmem s₁ hb1) (budget_margin a κ W μ S _ r₁ hκ hμ
        (fun i => mul_nonneg hW.le (hp1 i)) (hWsum ω₁ hs1) (fun i => (hmem s₁ hb1 i).2) hS) P hx he o
    have l2 := passive_record_stationary_law a κ (1-μ) (1-S) (fun i => W*ω₂ i) r₂ σ n ha hκ (by linarith)
      (by linarith) hσ
      (fun i => mul_nonneg hW.le (hp2 i)) (hmem s₂ hb2) (budget_margin a κ W μ S _ r₂ hκ hμ
        (fun i => mul_nonneg hW.le (hp2 i)) (hWsum ω₂ hs2) (fun i => (hmem s₂ hb2 i).2) hS) P' hx' he' o
    have h0' : ∫ y, φ y ∂(P.map (errorRecord x n o)) ≤ 1/4 := by
      rw [integral_map (passive_record_aemeasurable hx n o) hφ.aestronglyMeasurable]; exact h0
    have h1' : ∫ y, (1-φ y) ∂(P'.map (errorRecord x' n o)) ≤ 1/4 := by
      have hφ' : Measurable fun y => 1-φ y := measurable_const.sub hφ
      rw [integral_map (passive_record_aemeasurable hx' n o) hφ'.aestronglyMeasurable]; exact h1
    rw [l1] at h0'
    rw [l2] at h1'
    have h := stationary_matched_length_of_kl (2*K-1) a κ c Δ W μ S σ hκ hW hμ hc hΔ hwin hSa hS1 hσr
      (fun i => W*ω₁ i/(1-r₁ i)) (fun i => 1-r₁ i) (fun i => W*ω₂ i/(1-r₂ i)) (fun i => 1-r₂ i) ω₁ s₁ ω₂ s₂
      (fun i => by simp [r₁]) (fun i => by simp [r₂]) (fun i => div_mul_cancel₀ _ (hne s₁ hb1 i))
      (fun i => div_mul_cancel₀ _ (hne s₂ hb2 i)) hp1 hp2 hs1 hs2 hb1 hb2 hmom n (kl_of_randomized _ _ φ hφ h01 h0' h1')
    rwa [e1, e2] at h
  · intro N T v hv φ hφ h01 h0 h1
    have h := reset_matched_count_of_kl (2*K-1) a κ c Δ W μ S hκ hW hμ hc hΔ hwin hSa hS1
      (fun i => W*ω₁ i/(1-r₁ i)) (fun i => 1-r₁ i) (fun i => W*ω₂ i/(1-r₂ i)) (fun i => 1-r₂ i) ω₁ s₁ ω₂ s₂
      (fun i => by simp [r₁]) (fun i => by simp [r₂]) (fun i => div_mul_cancel₀ _ (hne s₁ hb1 i))
      (fun i => div_mul_cancel₀ _ (hne s₂ hb2 i)) hp1 hp2 hs1 hs2 hb1 hb2 hmom N T v hv
      (kl_of_randomized _ _ φ hφ h01 h0 h1)
    rwa [e1, e2] at h
  · intro N T v hv φ hφ h01 h0 h1
    exact tap_record_lower_of_kl K hK s₁ ω₁ s₂ ω₂ hb1 hb2 hp1 hp2 hs1 hs2 hmom W μ c Δ hW hμ hΔ hc hwin N T v hv
      ((ENNReal.ofReal_le_ofReal (by norm_num)).trans (kl_of_randomized _ _ φ hφ h01 h0 h1))

/-- **Proposition 7.2(ii) and Theorems 7.1(ii)-(iii), 7.5(i), halting the largest group, for randomized tests.** As
`main_7_2_ii`, with a measurable `φ : record → [0, 1]` in place of a rejection region and the same constants. -/
theorem main_7_2_ii_randomized (K : ℕ) (hK : 2 ≤ K) :
    ∃ s₁ ω₁ s₂ ω₂ : Fin K → ℝ, StrictMono s₁ ∧ StrictMono s₂ ∧ (∀ i, |s₁ i| ≤ 1) ∧ (∀ i, |s₂ i| ≤ 1) ∧
      (∀ i, 0 < ω₁ i) ∧ (∀ i, 0 < ω₂ i) ∧ (∑ i, ω₁ i = 1) ∧ (∑ i, ω₂ i = 1) ∧
      (∀ j < 2*K-1, ∑ i, ω₁ i*s₁ i^j = ∑ i, ω₂ i*s₂ i^j) ∧
      (∀ hne : (Finset.univ : Finset (Fin K)).Nonempty, Finset.univ.sup' hne ω₁ < Finset.univ.sup' hne ω₂) ∧
      ∀ (a κ W μ S rc : ℝ) (σ : ℝ≥0), 0 ≤ a → 0 < κ → 0 < W → 0 < μ → rc < 1 → a+κ*(W/μ) ≤ S → S < 1 → 0 < σ →
      ∃ δ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ → Δ ≤ rc → rc+Δ ≤ 1-μ →
        let r₁ := fun i => rc+Δ*s₁ i
        let r₂ := fun i => rc+Δ*s₂ i
        let q₁ := fun i => W*ω₁ i/(1-r₁ i)
        let q₂ := fun i => W*ω₂ i/(1-r₂ i)
        ∀ hne : (Finset.univ : Finset (Fin K)).Nonempty,
        |econBudget a κ q₁-econBudget a κ q₂| ≤ 2*κ*W*Δ^(2*K-1)/μ^(2*K) ∧
        econBudget a κ q₂-κ*Finset.univ.sup' hne q₂ < econBudget a κ q₁-κ*Finset.univ.sup' hne q₁ ∧
        (∀ sbar, econBudget a κ q₂-κ*Finset.univ.sup' hne q₂ ≤ sbar →
          sbar < econBudget a κ q₁-κ*Finset.univ.sup' hne q₁ →
          econBudget a κ q₂-κ*Finset.univ.sup' hne q₂ ≤ sbar ∧ ¬ econBudget a κ q₁-κ*Finset.univ.sup' hne q₁ ≤ sbar) ∧
        (∀ {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
          [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (e x : ℤ → Ω → ℝ) (e' x' : ℤ → Ω' → ℝ) (o : ℤ) (n : ℕ),
          PassiveProcess P Finset.univ (fun i => W*ω₁ i) r₁ a κ e x → GaussianShocks P e σ →
          PassiveProcess P' Finset.univ (fun i => W*ω₂ i) r₂ a κ e' x' → GaussianShocks P' e' σ →
          ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
            ∫ ω, φ (errorRecord x n o ω) ∂P ≤ 1/4 → ∫ ω, (1-φ (errorRecord x' n o ω)) ∂P' ≤ 1/4 →
            (1-S)^10*μ^(4*K)/(4096*κ^2*W^2)/Δ^(4*K-2) ≤ n) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : ObservationRecord (N*T) → ℝ, Measurable φ →
          (∀ y, φ y ∈ Icc (0:ℝ) 1) →
          ∫ y, φ y ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T (actualCohortImpulse a κ q₁ fun i => 1-r₁ i)) v)
            ≤ 1/4 →
          ∫ y, (1-φ y) ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T (actualCohortImpulse a κ q₂ fun i => 1-r₂ i)) v)
            ≤ 1/4 →
          (v:ℝ)*μ^(4*K)*(1-S)^4/(16*κ^4*W^2)/Δ^(4*K-2) ≤ N) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : ObservationRecord (N*T) → ℝ, Measurable φ →
          (∀ y, φ y ∈ Icc (0:ℝ) 1) →
          ∫ y, φ y ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ω₁ i*r₁ i^j) v) ≤ 1/4 →
          ∫ y, (1-φ y) ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ω₂ i*r₂ i^j) v) ≤ 1/4 →
          (v:ℝ)*μ^(4*K)/(8*W^2)/Δ^(4*K-2) ≤ N) := by
  obtain ⟨s₁, ω₁, s₂, ω₂, hm1, hm2, hb1, hb2, hp1, hp2, hs1, hs2, hmom, hmax, hall⟩ := main_7_2_ii.{u} K hK
  refine ⟨s₁, ω₁, s₂, ω₂, hm1, hm2, hb1, hb2, hp1, hp2, hs1, hs2, hmom, hmax, ?_⟩
  intro a κ W μ S rc σ ha hκ hW hμ hrc1 hS hS1 hσ
  obtain ⟨δ, hδ, hbody⟩ := hall a κ W μ S rc σ ha hκ hW hμ hrc1 hS hS1 hσ
  refine ⟨δ, hδ, fun Δ hΔ hΔδ hΔrc hwin => ?_⟩
  intro r₁ r₂ q₁ q₂ hne
  obtain ⟨g1, g2, g3, -⟩ := hbody Δ hΔ hΔδ hΔrc hwin hne
  obtain ⟨f1, f2, f3⟩ := matched_pair_randomized.{u} K (by omega) s₁ ω₁ s₂ ω₂ hb1 hb2 (fun i => (hp1 i).le)
    (fun i => (hp2 i).le) hs1 hs2 hmom a κ W μ S rc Δ σ ha hκ hW hμ hΔ hΔrc hwin hS hS1 hσ
  exact ⟨g1, g2, g3, f1, f2, f3⟩

/-- **Proposition 7.2(iii) and Theorems 7.1(ii)-(iii), 7.5(i), halting all memories below a cutoff, for randomized
tests.** As `main_7_2_iii`, with a measurable `φ : record → [0, 1]` in place of a rejection region and the same
constants. -/
theorem main_7_2_iii_randomized (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ), StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧ (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧
      (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧ (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2*K-1, ∑ i, ωG i*sG i^j = ∑ i, ωR i*sR i^j) ∧
      ∀ (a κ W μ S rcut Δ : ℝ) (σ : ℝ≥0), 0 ≤ a → 0 < κ → 0 < W → 0 < μ → 0 < Δ → Δ ≤ rcut → rcut+2*Δ ≤ 1-μ →
        a+κ*(W/μ) ≤ S → S < 1 → 0 < σ →
        let c := rcut+Δ*(1-sG ⟨0, by omega⟩)/2
        let r₁ := fun i => c+Δ*sG i
        let r₂ := fun i => c+Δ*sR i
        let q₁ := fun i => W*ωG i/(1-r₁ i)
        let q₂ := fun i => W*ωR i/(1-r₂ i)
        (∀ i, r₁ i ∈ Icc (rcut-Δ) (rcut+2*Δ)) ∧ (∀ i, r₂ i ∈ Icc (rcut-Δ) (rcut+2*Δ)) ∧
        |econBudget a κ q₁-econBudget a κ q₂| ≤ 2*κ*W*Δ^(2*K-1)/μ^(2*K) ∧
        horizonRemoved κ rcut q₁ (fun i => 1-r₁ i) = 0 ∧ κ*W/(K:ℝ)^2 ≤ horizonRemoved κ rcut q₂ (fun i => 1-r₂ i) ∧
        (2*Δ^(2*K-1) < μ^(2*K)/(K:ℝ)^2 →
          econBudget a κ q₂-horizonRemoved κ rcut q₂ (fun i => 1-r₂ i) <
            econBudget a κ q₁-horizonRemoved κ rcut q₁ (fun i => 1-r₁ i) ∧
          ∀ sbar, econBudget a κ q₂-horizonRemoved κ rcut q₂ (fun i => 1-r₂ i) ≤ sbar →
            sbar < econBudget a κ q₁-horizonRemoved κ rcut q₁ (fun i => 1-r₁ i) →
            econBudget a κ q₂-horizonRemoved κ rcut q₂ (fun i => 1-r₂ i) ≤ sbar ∧
            ¬ econBudget a κ q₁-horizonRemoved κ rcut q₁ (fun i => 1-r₁ i) ≤ sbar) ∧
        (∀ {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
          [IsProbabilityMeasure P] [IsProbabilityMeasure P'] (e x : ℤ → Ω → ℝ) (e' x' : ℤ → Ω' → ℝ) (o : ℤ) (n : ℕ),
          PassiveProcess P Finset.univ (fun i => W*ωG i) r₁ a κ e x → GaussianShocks P e σ →
          PassiveProcess P' Finset.univ (fun i => W*ωR i) r₂ a κ e' x' → GaussianShocks P' e' σ →
          ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
            ∫ ω, φ (errorRecord x n o ω) ∂P ≤ 1/4 → ∫ ω, (1-φ (errorRecord x' n o ω)) ∂P' ≤ 1/4 →
            (1-S)^10*μ^(4*K)/(4096*κ^2*W^2)/Δ^(4*K-2) ≤ n) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : ObservationRecord (N*T) → ℝ, Measurable φ →
          (∀ y, φ y ∈ Icc (0:ℝ) 1) →
          ∫ y, φ y ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T (actualCohortImpulse a κ q₁ fun i => 1-r₁ i)) v)
            ≤ 1/4 →
          ∫ y, (1-φ y) ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T (actualCohortImpulse a κ q₂ fun i => 1-r₂ i)) v)
            ≤ 1/4 →
          (v:ℝ)*μ^(4*K)*(1-S)^4/(16*κ^4*W^2)/Δ^(4*K-2) ≤ N) ∧
        (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : ObservationRecord (N*T) → ℝ, Measurable φ →
          (∀ y, φ y ∈ Icc (0:ℝ) 1) →
          ∫ y, φ y ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ωG i*r₁ i^j) v) ≤ 1/4 →
          ∫ y, (1-φ y) ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T fun j => ∑ i, W*ωR i*r₂ i^j) v) ≤ 1/4 →
          (v:ℝ)*μ^(4*K)/(8*W^2)/Δ^(4*K-2) ≤ N) := by
  obtain ⟨sG, ωG, sR, ωR, hm1, hm2, hR0, hin, hb1, hb2, hp1, hp2, hs1, hs2, hmom, hall⟩ := main_7_2_iii.{u} K hK
  refine ⟨sG, ωG, sR, ωR, hm1, hm2, hR0, hin, hb1, hb2, hp1, hp2, hs1, hs2, hmom, ?_⟩
  intro a κ W μ S rcut Δ σ ha hκ hW hμ hΔ hΔr hwin hS hS1 hσ c r₁ r₂ q₁ q₂
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := hall a κ W μ S rcut Δ σ ha hκ hW hμ hΔ hΔr hwin hS hS1 hσ
  have hg0 := hin ⟨0, by omega⟩
  have hc1 : Δ ≤ c := by
    have : 0 < Δ*(1-sG ⟨0, by omega⟩) := mul_pos hΔ (by linarith [hg0.2])
    simp only [c]; linarith
  have hc2 : c+Δ ≤ 1-μ := by
    have h3 : Δ*(1-sG ⟨0, by omega⟩)/2 ≤ Δ := by nlinarith [hg0.1]
    simp only [c]; linarith
  obtain ⟨f1, f2, f3⟩ := matched_pair_randomized.{u} K (by omega) sG ωG sR ωR hb1 hb2 (fun i => (hp1 i).le)
    (fun i => (hp2 i).le) hs1 hs2 hmom a κ W μ S c Δ σ ha hκ hW hμ hΔ hc1 hc2 hS hS1 hσ
  exact ⟨g1, g2, g3, g4, g5, g6, f1, f2, f3⟩

end Randomized

end Paper1Revision86
