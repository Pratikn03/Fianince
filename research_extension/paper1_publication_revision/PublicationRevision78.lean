import PublicationRevision54d
import CurrentProofs.Paper1QuadratureAndStatisticalClosure
import PublicationRevision38g
import PublicationRevision40

/-!
# Revision 78: Theorem `n:crowding`(iv) (Supplement Theorem `n:recordvalue`(iii)) at every exponent `n ≥ 3`

Blind panel of 5 December 2026, defect R1-020. Main Theorem 7.7(iv) says that, against the test of part (ii) and
the group's best response to it, the gain of any policy based on `N` price observations stays strictly below the
value `V*` of an owner-linked record at every `N`, and that an owner-linked record costing less than `V*` is strictly
better once `N` is large. Revision 54d proves both statements at the benchmark exponent `n = 4`
(`recordvalue_iii`) and, at a general integer exponent `n ≥ 3`, only the non-strict bound of part (ii)
(`recordvalue_ii_general`). This file proves the two statements at every integer exponent `n ≥ 3`:

* `recordvalue_iii_strict_general`: the gain is strictly below `V*` at every `N` (this needs only that the record's
  divergence is finite) and at most the bound of part (ii);
* `bound_tendsto_zero`: the bound of part (ii), `V* {cN (B/(cN))^{n/(n-2)}/2}^{1/2}`, tends to zero as `N → ∞`;
* `recordvalue_iii_choice_general`: there is a record length `N₀` such that for every `N ≥ N₀`, every optimal
  distance of the group at that `N`, every record whose laws satisfy `KL(P₁ ‖ P₀) ≤ cNδⁿ` and every policy, the
  gain is strictly below `V* - F_A`; so an owner-linked record that costs `F_A < V*` is strictly better.

Defect R1-019. The declarations cited for the lower bounds of Main Theorem 6.1 (`p1_thm_passive_cost_gauss_radau_every_K`
and `p1_thm_kcohort_gauss_radau_every_K`) quantify over the nodes of the pair without stating that they lie in
`[-1, 1]`, which is what places the memory rates in the window `r_c + Δη[-1, 1]` of the printed theorem. The pair
they use is that of `p1_gauss_radau_general_K_exists`, which does prove it. `thm61_passive_window` and
`thm61_reset_window` restate the two declarations with the window and the matched moments in their conclusions; the
proofs are those of the earlier declarations.

Defect R1-021. `thm73iv_nonvacuous` exhibits dealer primitives, a cut, margins, a one-group population and an
innovation sequence that satisfy every hypothesis of `Paper1Revision40.uniform_finite_population_error_rate`, the
declaration cited for Main Theorem 7.3(iv), so that theorem is not vacuous. The population is the example of
Revision 38g (`ex_class`).

Defect R3-007 (finance reviewer). Main Theorem 7.7(iii) concerns a supervisor paid for detection only. If the
supervisor also values the distortion it deters, at `v > 0` per unit of `δ₀ - δ`, then under commitment at a
monitoring level of cost `C < v δ₀`, its payoff is positive for every large record length, whatever the detection
term (which is nonnegative): `deterrence_pays` (Technical Appendix Proposition `prop:deterrence`). The only input
from the model is the crowding bound `δ^{n-2} ≤ B/N` of part (ii) (`Paper1Revision54.crowding_of_optimal`).
-/

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Paper1Revision78

open Paper1Revision42 Paper1Revision52 Paper1Revision54

/-- The bound of part (ii) tends to zero with the record length, for every exponent `n ≥ 3`. -/
theorem bound_tendsto_zero {a d c : ℝ} {n : ℕ} (hn : 3 ≤ n) (ha : 0 ≤ a) (hd : 0 < d) (hc : 0 < c) :
    Tendsto (fun N : ℝ => Real.sqrt (c * N * (a / (d * c * N)) ^ ((n : ℝ) / ((n : ℝ) - 2)) / 2)) atTop
      (𝓝 0) := by
  set m : ℝ := (n : ℝ) / ((n : ℝ) - 2) with hm
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) - 2 := by linarith
  have hm1 : 0 < m - 1 := by
    rw [hm, sub_pos, one_lt_div hden]; linarith
  set q : ℝ := a / (d * c) with hq
  have hq0 : 0 ≤ q := div_nonneg ha (mul_pos hd hc).le
  -- for `N > 0` the expression inside the root is `c q^m N^{-(m-1)} / 2`
  have heq : ∀ᶠ N : ℝ in atTop,
      c * q ^ m * N ^ (-(m - 1)) / 2 = c * N * (a / (d * c * N)) ^ m / 2 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h1 : a / (d * c * N) = q / N := by
      rw [hq, div_div]
    rw [h1, Real.div_rpow hq0 hN.le, Real.rpow_neg hN.le, Real.rpow_sub hN, Real.rpow_one]
    field_simp
  have hlim : Tendsto (fun N : ℝ => c * q ^ m * N ^ (-(m - 1)) / 2) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop hm1).const_mul (c * q ^ m)
    rw [mul_zero] at h
    simpa using h.div_const 2
  have hlim' := hlim.congr' heq
  have hs := (Real.continuous_sqrt.tendsto 0).comp hlim'
  simpa [Function.comp_def, Real.sqrt_zero] using hs

section Gain

variable {X : Type*} [MeasurableSpace X] {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
  [MeasurableSpace Θ] [OpensMeasurableSpace Θ]

/-- **Theorem `n:crowding`(iv), strict part, at every exponent `n ≥ 3`.** Against the test of part (ii) and the
group's optimal distance, the gain of any policy based on the price record is strictly below `V* > 0` at every record
length, and at most the bound of part (ii). -/
theorem recordvalue_iii_strict_general {P : ℝ → ℝ} {α β Jbar k L δ0 c N : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c) (hN : 0 < N)
    (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar) {δ : ℝ}
    (hopt : IsOptimalDistance P k L δ0 c N n δ)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1]
    (hKL : klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ n)) (pol : X → Θ) (hpol : Measurable pol)
    (hV : 0 < valueOfState W0 W1) :
    policyGain W0 W1 P0 P1 pol < valueOfState W0 W1 ∧
    policyGain W0 W1 P0 P1 pol ≤ valueOfState W0 W1 *
      Real.sqrt (c * N * (4 * k ^ 2 * δ0 ^ 2 / (L ^ 2 * β ^ 2 * c * N)) ^ ((n : ℝ) / ((n : ℝ) - 2)) / 2) :=
  ⟨policyGain_lt_valueOfState W0 W1 hW0 hW1 P0 P1 pol hpol hV (ac_of_klDiv_le hKL),
    (recordvalue_ii_general hn hk hδ0 hL hβ hc hN hP0 henv hstakes hopt W0 W1 hW0 hW1 P0 P1 hKL pol hpol).2⟩

/-- **Theorem `n:crowding`(iv), record choice, at every exponent `n ≥ 3`.** If `V* > 0` and an owner-linked record
costs `F_A < V*`, there is a record length `N₀` beyond which every policy based on the price record, against the test
and the group's optimal distance at that record length, gains strictly less than `V* - F_A`. -/
theorem recordvalue_iii_choice_general {P : ℝ → ℝ} {α β Jbar k L δ0 c FA : ℝ} {n : ℕ} (hn : 3 ≤ n)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ : 0 < β) (hc : 0 < c)
    (hP0 : P 0 = α)
    (henv : ∀ J, 0 ≤ J → β * min (Real.sqrt J) (Real.sqrt Jbar) ≤ P J - α)
    (hstakes : k * δ0 ^ 2 < L * β * Real.sqrt Jbar)
    (W0 W1 : Θ → ℝ) (hW0 : Continuous W0) (hW1 : Continuous W1)
    (hV : 0 < valueOfState W0 W1) (hFA : FA < valueOfState W0 W1) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N, N₀ ≤ N → ∀ δ, IsOptimalDistance P k L δ0 c N n δ →
      ∀ (P0 P1 : Measure X) [IsProbabilityMeasure P0] [IsProbabilityMeasure P1],
      klDiv P1 P0 ≤ ENNReal.ofReal (c * N * δ ^ n) →
      ∀ pol : X → Θ, Measurable pol → policyGain W0 W1 P0 P1 pol < valueOfState W0 W1 - FA := by
  have hlim := (bound_tendsto_zero (a := 4 * k ^ 2 * δ0 ^ 2) (d := L ^ 2 * β ^ 2) hn (by positivity)
    (by positivity) hc).const_mul (valueOfState W0 W1)
  rw [mul_zero] at hlim
  have hev := (hlim.eventually (gt_mem_nhds (sub_pos.mpr hFA))).and (eventually_gt_atTop (0 : ℝ))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine ⟨max N₀ 1, by positivity, fun N hN δ hopt P0 P1 _ _ hKL pol hpol => ?_⟩
  have hN' := hN₀ N ((le_max_left _ _).trans hN)
  have hb := (recordvalue_iii_strict_general hn hk hδ0 hL hβ hc hN'.2 hP0 henv hstakes hopt W0 W1 hW0 hW1
    P0 P1 hKL pol hpol hV).2
  exact hb.trans_lt hN'.1

end Gain

section Window

open CurrentMM Finset BigOperators Polynomial

/-! ## Main Theorem 6.1 with the nodes in the window (R1-019) -/

theorem thm61_passive_window (K : ℕ) (hK : 2 ≤ K)
    (a κ c d W s : ℝ) (hκ : 0 < κ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcd : c + d < 1) (hW0 : 0 ≤ W) (hs : |a| + κ * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) :
    ∃ (sG wG sR wR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧ (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧
      (∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j) ∧
      (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧ (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = c + d * sG i) → (∀ i, 1 - rate' i = c + d * sR i) →
        (∀ i, q i * rate i = W * wG i) → (∀ i, q' i * rate' i = W * wR i) →
        ∀ (M T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ (Ev : Set (Fin T → ℝ)), MeasurableSet Ev →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q rate j / κ)).real Ev ≤ 1 / 4 →
          (obsLaw M T v (fun j => actualCohortImpulse a κ q' rate' j / κ)).real Evᶜ ≤ 1 / 4 →
          1 ≤ 2 * (1 + s) ^ 2 *
            (κ * (2 * W * d ^ (2 * K - 1) * (1 / (1 - (c + d)) ^ (2 * K))) / (1 - s) ^ 2) ^ 2 * T := by
  obtain ⟨sG, wG, sR, wR, hsGm, hsRm, hsR0, _, hsGb, hsRb, hwGp, hwRp, hwGs, hwRs, hmom, _⟩ :=
    p1_gauss_radau_general_K_exists K hK
  refine ⟨sG, wG, sR, wR, hsGm, hsRm, hsR0, hsGb, hsRb, hmom, hwGp, hwRp, hwGs, hwRs, ?_⟩
  intro q rate q' rate' hr hr' hq hq' M T v hv Ev hEv herr1 herr0
  have hJ : (2 * K - 1) + 1 = 2 * K := by omega
  have hres := p1_thm_passive_cost_matched (2 * K - 1) a κ c d W s hκ hc hd hcd hW0 hs hs1
    q rate q' rate' (fun i => W * wG i) sG (fun i => W * wR i) sR hr hr' hq hq'
    (fun i => mul_nonneg hW0 (hwGp i).le) (fun i => mul_nonneg hW0 (hwRp i).le)
    (by rw [← mul_sum, hwGs, mul_one]) (by rw [← mul_sum, hwRs, mul_one]) hsGb hsRb
    (fun j hj => by simp_rw [mul_assoc, ← mul_sum]; rw [hmom j hj]) M T v hv Ev hEv herr1 herr0
  rwa [hJ] at hres

theorem thm61_reset_window (K : ℕ) (hK : 2 ≤ K)
    (a κ c d W s : ℝ) (hκ : κ ≠ 0) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd0 : 0 < c + d)
    (hcd : c + d < 1) (hW : 0 < W) (hs : |a| + |κ| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1) :
    ∃ (sG wG sR wR : Fin K → ℝ) (gK : ℝ),
      0 < gK ∧ StrictMono sG ∧ StrictMono sR ∧ (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧
      (∀ j < 2 * K - 1, ∑ i, wG i * sG i ^ j = ∑ i, wR i * sR i ^ j) ∧
      (∀ i, 0 < wG i) ∧ (∀ i, 0 < wR i) ∧ (∑ i, wG i = 1) ∧ (∑ i, wR i = 1) ∧
      ∀ (q rate q' rate' : Fin K → ℝ),
        (∀ i, 1 - rate i = c + d * sG i) → (∀ i, 1 - rate' i = c + d * sR i) →
        (∀ i, q i * rate i = W * wG i) → (∀ i, q' i * rate' i = W * wR i) →
        (∀ T : ℕ, 2 * K + 1 ≤ T →
          κ ^ 2 * (W * gK) * d ^ (2 * K - 1) ≤
            Real.sqrt (∑ t ∈ range T, (actualCohortImpulse a κ q rate t -
              actualCohortImpulse a κ q' rate' t) ^ 2)) ∧
        (∀ (N T : ℕ) (variance : NNReal), variance ≠ 0 →
          ∀ (α₀ β₀ : ℝ), α₀ + β₀ ≤ 1 →
            ∀ (Ev : Set (ObservationRecord (N * T))), MeasurableSet Ev →
              (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q rate))
                variance).real Ev ≤ α₀ →
              (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse a κ q' rate'))
                variance).real Evᶜ ≤ β₀ →
              4 * (variance : ℝ) * (1 - α₀ - β₀) ^ 2 ≤
                N * (2 * κ ^ 2 * W / ((1 - (c + d)) ^ (2 * K) * (1 - s) ^ 2) * d ^ (2 * K - 1)) ^ 2) := by
  obtain ⟨sG, wG, sR, wR, hsGm, hsRm, _, _, hsGb, hsRb, hwGp, hwRp, hwGs, hwRs, hmom, hgap_ne⟩ :=
    p1_gauss_radau_general_K_exists K hK
  let gK : ℝ := |∑ i, wG i * sG i ^ (2 * K - 1) - ∑ i, wR i * sR i ^ (2 * K - 1)|
  have hgK_pos : 0 < gK := abs_pos.mpr (sub_ne_zero.mpr hgap_ne)
  refine ⟨sG, wG, sR, wR, gK, hgK_pos, hsGm, hsRm, hsGb, hsRb, hmom, hwGp, hwRp, hwGs, hwRs, ?_⟩
  intro q rate q' rate' hr hr' hq hq'
  have hmomW : ∀ j < 2 * K - 1, ∑ i, (W * wG i) * sG i ^ j = ∑ i, (W * wR i) * sR i ^ j := by
    intro j hj
    simp_rw [mul_assoc, ← mul_sum]
    rw [hmom j hj]
  refine ⟨?_, ?_⟩
  · intro T hT
    have hlow := p1_kcohort_response_l2_lower_bound (2 * K - 1) T a κ c d q rate q' rate'
      (fun i => W * wG i) sG (fun i => W * wR i) sR hr hr' hq hq' hmomW hd (by omega)
    have hWgap : |∑ i, (W * wG i) * sG i ^ (2 * K - 1) - ∑ i, (W * wR i) * sR i ^ (2 * K - 1)| = W * gK := by
      simp_rw [mul_assoc, ← mul_sum]
      rw [← mul_sub, abs_mul, abs_of_pos hW]
    rwa [hWgap] at hlow
  · intro N T variance hv α₀ β₀ hab Ev hEv herr0 herr1
    let w : Fin K → ℝ := fun i => W * wG i
    let w' : Fin K → ℝ := fun i => W * wR i
    have hw_nn : ∀ i, 0 ≤ w i := fun i => mul_nonneg hW.le (hwGp i).le
    have hw'_nn : ∀ i, 0 ≤ w' i := fun i => mul_nonneg hW.le (hwRp i).le
    have hsum_le : ∑ i, w i ≤ W := by dsimp [w]; rw [← mul_sum, hwGs, mul_one]
    have hsum'_le : ∑ i, w' i ≤ W := by dsimp [w']; rw [← mul_sum, hwRs, mul_one]
    have hk : ∀ m, cohortKernel q rate m = mgKernel univ w sG c d m := fun m => by
      unfold cohortKernel mgKernel
      exact sum_congr rfl (fun i _ => by rw [hq i, hr i])
    have hk' : ∀ m, cohortKernel q' rate' m = mgKernel univ w' sR c d m := fun m => by
      unfold cohortKernel mgKernel
      exact sum_congr rfl (fun i _ => by rw [hq' i, hr' i])
    let K1 := W / (1 - (c + d))
    have hK1 : ∀ n, ∑ m ∈ range n, |cohortKernel q rate m| ≤ K1 := fun n => by
      simp only [hk, mgKernel]
      exact p1_population_kernel_l1 w sG c d W hc hd hcd hw_nn hsum_le hsGb n
    have hK1' : ∀ n, ∑ m ∈ range n, |cohortKernel q' rate' m| ≤ K1 := fun n => by
      simp only [hk', mgKernel]
      exact p1_population_kernel_l1 w' sR c d W hc hd hcd hw'_nn hsum'_le hsRb n
    let E := 2 * W * d ^ (2 * K - 1) / (1 - (c + d)) ^ ((2 * K - 1) + 1)
    have hE : ∀ n, ∑ m ∈ range n, |cohortKernel q rate m - cohortKernel q' rate' m| ≤ E := fun n => by
      simp only [hk, hk']
      exact p1_kc_kernel_gap_l1 univ univ w sG w' sR c d W (2 * K - 1) hc hd hcd0 hcd
        (fun i _ => hw_nn i) (fun i _ => hw'_nn i) (fun i _ => hsGb i) (fun i _ => hsRb i)
        hsum_le hsum'_le (fun j hj => by simpa [mgMoment] using hmomW j hj) n
    have hH1 := p1_response_l1 a κ K1 s (cohortKernel q' rate') _ (p1_impulse_zero a κ q' rate')
      (p1_impulse_closed_loop_recursion a κ q' rate') hK1' hs hs1
    have hD := p1_response_diff_l1 a κ K1 s E (|κ| / (1 - s)) (cohortKernel q rate) (cohortKernel q' rate')
      _ _ (p1_impulse_zero a κ _ _) (p1_impulse_zero a κ _ _)
      (p1_impulse_closed_loop_recursion a κ _ _) (p1_impulse_closed_loop_recursion a κ _ _)
      hK1 hs hs1 hE hH1
    have h1s : 0 < 1 - s := by linarith
    have h1x : 0 < 1 - (c + d) := by linarith
    have hpow_eq : (2 * K - 1) + 1 = 2 * K := by omega
    have hDval : |κ| * E * (|κ| / (1 - s)) / (1 - s) =
        2 * κ ^ 2 * W / ((1 - (c + d)) ^ (2 * K) * (1 - s) ^ 2) * d ^ (2 * K - 1) := by
      dsimp [E]
      rw [hpow_eq, ← sq_abs κ]
      field_simp [h1s.ne', h1x.ne']
    have hl2_le_l1 : ∑ t ∈ range T,
        (actualCohortImpulse a κ q rate t - actualCohortImpulse a κ q' rate' t) ^ 2 ≤
        (2 * κ ^ 2 * W / ((1 - (c + d)) ^ (2 * K) * (1 - s) ^ 2) * d ^ (2 * K - 1)) ^ 2 := by
      refine (p1_sq_sum_le_sq_abs_sum _ _).trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => abs_nonneg _)) ?_ 2)
      rw [← hDval]
      exact hD T
    have htest := p1_test_error_kl_lower_bound_general _ _ hEv α₀ β₀ hab herr0 herr1
    rw [p1_repeated_record_kl N T _ _ variance hv] at htest
    have hvpos : 0 < (variance : ℝ) := by positivity
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htest
    rw [le_div_iff₀ (by positivity)] at hle
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_left hl2_le_l1 hN]

end Window

section Deterrence

/-- **Technical Appendix Proposition `prop:deterrence`.** If the group's distance satisfies the crowding bound
`δ^{n-2} ≤ B/N` (`0 ≤ δ`; any `n`), a supervisor whose payoff adds `v (δ₀ - δ)` (with `v > 0`) to a nonnegative
detection term `det`, and whose monitoring costs `C < v δ₀`, has a positive payoff for every `N ≥ N₀`, with
`N₀ = B / ε^{n-2} + 1` and `ε = (v δ₀ - C)/(2v)`. -/
theorem deterrence_pays {v δ0 C B : ℝ} {n : ℕ} (hv : 0 < v) (hB : 0 ≤ B) (hC : C < v * δ0) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N δ det : ℝ, N₀ ≤ N → 0 ≤ δ → δ ^ (n - 2) ≤ B / N → 0 ≤ det →
      0 < v * (δ0 - δ) + det - C := by
  set ε := (v * δ0 - C) / (2 * v) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by positivity)
  have hεn : 0 < ε ^ (n - 2) := pow_pos hε0 _
  refine ⟨B / ε ^ (n - 2) + 1, by positivity, fun N δ det hN hδ hcr hdet => ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hδε : δ < ε := by
    by_contra h
    push Not at h
    have h1 : ε ^ (n - 2) ≤ δ ^ (n - 2) := pow_le_pow_left₀ hε0.le h _
    have h2 : ε ^ (n - 2) ≤ B / N := h1.trans hcr
    rw [le_div_iff₀ hNpos] at h2
    have h4 : N ≤ B / ε ^ (n - 2) := by
      rw [le_div_iff₀ hεn, mul_comm]; exact h2
    linarith
  have hve : v * ε = (v * δ0 - C) / 2 := by rw [hε]; field_simp
  nlinarith [mul_lt_mul_of_pos_left hδε hv]

end Deterrence

section NonVacuous

open Set Paper1Revision33 Paper1Revision38

/-- The sequence `ψ₀ = 1`, `ψ_{j+1} = Σ_{k ≤ j} g_k ψ_{j-k}` (the innovation filter of a record with taps `g`). -/
noncomputable def convSeq (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => ∑ k ∈ (Finset.range (j + 1)).attach, g k * convSeq g (j - k)
decreasing_by all_goals omega

theorem convSeq_succ (g : ℕ → ℝ) (j : ℕ) :
    convSeq g (j + 1) = ∑ k ∈ Finset.range (j + 1), g k * convSeq g (j - k) := by
  rw [convSeq]
  exact Finset.sum_attach (Finset.range (j + 1)) (fun k => g k * convSeq g (j - k))

/-- **Main Theorem 7.3(iv) is not vacuous.** There are dealer primitives, a cut, margins, a one-group population
and an innovation sequence meeting every hypothesis of `uniform_finite_population_error_rate`. -/
theorem thm73iv_nonvacuous :
    ∃ (a t c θ b μ f δ ν M U m : ℝ) (s : Finset Unit) (w r : Unit → ℝ) (D R : ℝ) (ψ : ℕ → ℝ),
      0 ≤ a ∧ 0 < t ∧ 0 < c ∧ 0 < θ ∧ θ < 1 ∧ 0 < b ∧ f < 1 ∧ a + t < f ∧ b + μ ≤ f ∧ 0 < μ ∧
      0 < δ ∧ 0 < ν ∧ 0 < M ∧ M ≤ U ∧ 0 < m ∧
      D ∈ Icc f 1 ∧ R ∈ Icc f 1 ∧ f ≤ R - δ ∧ M ≤ ∑ i ∈ s, w i ∧ (∑ i ∈ s, w i) ≤ U ∧
      (∀ i ∈ s, 0 < w i) ∧ (∀ i ∈ s, r i ∈ Icc 0 b) ∧
      D - 1 + dealerImpact a t c D * finiteStieltjes s w r D = 0 ∧
      R - 1 + θ * dealerImpact a t c R * finiteStieltjes s w r R = 0 ∧
      (∀ z ∈ interior (Icc (R - δ) 1),
        ν ≤ deriv (fun u => u - 1 + θ * dealerImpact a t c u * finiteStieltjes s w r u) z) ∧
      ψ 0 = 1 ∧
      (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
        populationTap s w r D a (dealerImpact a t c D) k * ψ (j - k)) ∧
      a / D + (dealerImpact a t c D / D) * finiteStieltjes s (effectiveMass w r D a) r 1 ≤ 1 - m := by
  obtain ⟨hw, hr, hD, hDroot, -, hR, hfR, hRroot, hderiv, -, hbud⟩ := ex_class
  have hsum : ∑ i ∈ (Finset.univ : Finset Unit), exW i = 18 / 85 := by
    simp [exW]
  refine ⟨0, 2/5, 1, 19/45, 1/5, 1/2, 3/4, 7/36, 3/4, 18/85, 18/85, 1/2, Finset.univ, exW, exR,
    17/20, 17/18, convSeq (populationTap Finset.univ exW exR (17/20) 0 (dealerImpact 0 (2/5) 1 (17/20))),
    le_rfl, by norm_num, one_pos, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num,
    hD, hR, hfR, hsum.ge, hsum.le, fun i _ => by simp only [exW]; norm_num, hr, hDroot, hRroot, ?_,
    by rw [convSeq], fun j => convSeq_succ _ j, hbud⟩
  intro z hz
  rw [interior_Icc] at hz
  exact hderiv z hz

end NonVacuous

end Paper1Revision78
