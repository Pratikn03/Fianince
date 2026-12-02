import PublicationRevision51b
import PublicationRevision41j

/-!
# Paper 1, Theorem 7.1(ii) for the cutoff (horizon) rule: margins uniform in `Δη`, decision, one law

Theorem 7.1(ii): "On these classes, such a record also suffices to decide, with both error probabilities at most
`1/4`, for every ceiling at a fixed distance from the post-restriction budget. For the cutoff rule, this guarantee
also assumes that every memory lies at a fixed multiple of `Δη` from the cutoff." Revision 48 (note, item 4) proved
the decision theorem for the horizon rule given the two margins (`thm_7_1_ii_decide(_logconf)`, horizon conjunct),
but did not show that the hard pair of Proposition 7.2(iii) has them. This file does.

The hard pair: Gauss–Legendre `(s^G, ω^G)` against the left Gauss–Radau rule `(s^R, ω^R)` (`s^R_0 = −1`,
`ω^R_0 = 1/K²`), both on `[−1, 1]` with moments equal through degree `2K − 2` (`gauss_radau_paper_pair`, file 41j),
placed at memories `r_c + Δ s_i` with `r_c = r̂ + Δ(1 − s^G_0)/2` (`horizonCentre`), as in `horizon_of_rules` (41b).

* `poly_moment_match`: equal moments below `J` give equal sums of every polynomial of degree `< J`;
* `radau_node_above_gauss`: **every Gauss–Radau node other than `−1` lies strictly above the smallest Gauss node**
  (from the matched moments and positive weights alone, with the test polynomial
  `(x − s^G_0) ∏_{i ≥ 2} (x − s^R_i)²` of degree `2K − 3`);
* `horizon_node_margin`: hence (a) every memory of both economies is at distance at least `ν Δ` from the cutoff,
  `ν = (1 + s^G_0)/2 > 0`, a constant of the rule;
* `horizonBudget_cohort`: `horizonBudget` of the composition is `S − (removed budget)` (`econBudget − horizonRemoved`);
* `horizon_pair_decides_of_rules`: (b) for all `Δ < δ` the post-restriction budgets differ by at least
  `κ W ω^R_0 / 2` (removal `≥ κ W ω^R_0` in one economy, none in the other, budgets within
  `2κWΔ^{2K−1}/μ^{2K}`), so the midpoint ceiling is at distance `≥ κ W ω^R_0/4` from both; and (c) the plug-in
  decision at the midpoint errs with probability at most `β` in each economy from
  `n ≥ L + B L (1 + log(2(L² + L)/β))² Δ^{-(4K−2)}`, `L ≤ A(1 + log(1/Δ))` (file 48e's horizon conjunct);
* `thm_7_1_ii_horizon_hard_pair_decides`: the above on the paper's pair, with `ω^R_0 = 1/K²` (margin `κW/(2K²)`);
* `thm_7_1_ii_horizon_one_law`: the one-law form: Proposition 7.2(iii)'s clauses, both margins, the lower bound
  (`n ≥ c Δ^{-(4K−2)}` for any test with both errors at most `1/4`) and the upper bound, all for the same
  economies and the same law `stationaryRecordLaw` (via file 51b's filter identification).
-/

open MeasureTheory ProbabilityTheory Finset Set Polynomial
open scoped NNReal ENNReal

namespace Paper1Revision51

open Paper1Revision41 Paper1Revision48 CurrentMM

/-- The centring of the horizon hard pair: `r_c = r̂ + Δ(1 − g₀)/2`, `g₀` the smallest Gauss node (placement of
`horizon_of_rules`). -/
noncomputable def horizonCentre (g0 rhat Δ : ℝ) : ℝ := rhat + Δ * (1 - g0) / 2

/-- **Matched moments integrate polynomials alike**: moments equal below `J` give equal weighted sums of every
polynomial of degree `< J`. -/
theorem poly_moment_match {K : ℕ} (J : ℕ) (s₁ ω₁ s₂ ω₂ : Fin K → ℝ)
    (hmom : ∀ j < J, ∑ i, ω₁ i * s₁ i ^ j = ∑ i, ω₂ i * s₂ i ^ j) (p : ℝ[X]) (hp : p.natDegree < J) :
    ∑ i, ω₁ i * p.eval (s₁ i) = ∑ i, ω₂ i * p.eval (s₂ i) := by
  simp_rw [eval_eq_sum_range' hp, mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have h := hmom k (Finset.mem_range.1 hk)
  calc ∑ i, ω₁ i * (p.coeff k * s₁ i ^ k) = p.coeff k * ∑ i, ω₁ i * s₁ i ^ k := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ = p.coeff k * ∑ i, ω₂ i * s₂ i ^ k := by rw [h]
    _ = ∑ i, ω₂ i * (p.coeff k * s₂ i ^ k) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

/-- **Every Gauss–Radau node other than `−1` lies above the smallest Gauss node.** For any two `K`-node rules with
positive weights and moments equal through degree `2K − 2`, the first rule's nodes increasing and above `−1`, the
second's increasing from `−1`: `s^G_0 < s^R_i` for every `i ≠ 0`. Proof: if `s^R_1 ≤ s^G_0`, the polynomial
`p(x) = (x − s^G_0) ∏_{i ≥ 2} (x − s^R_i)²` (degree `2K − 3`) is `≥ 0` at every node of the first rule and `≤ 0` at
every node of the second, `< 0` at `−1`, contradicting the matched moments. -/
theorem radau_node_above_gauss {K : ℕ} (hK : 2 ≤ K) (sG ωG sR ωR : Fin K → ℝ)
    (hsGm : StrictMono sG) (hsRm : StrictMono sR) (hsR0 : sR ⟨0, by omega⟩ = -1)
    (hsG0 : -1 < sG ⟨0, by omega⟩) (hωGp : ∀ i, 0 < ωG i) (hωRp : ∀ i, 0 < ωR i)
    (hmom : ∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) :
    ∀ i : Fin K, i ≠ ⟨0, by omega⟩ → sG ⟨0, by omega⟩ < sR i := by
  set i0 : Fin K := ⟨0, by omega⟩ with hi0
  set i1 : Fin K := ⟨1, by omega⟩ with hi1
  have hi10 : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [hi0, hi1] at this
  suffices h1 : sG i0 < sR i1 by
    intro i hi
    have hle : i1 ≤ i := by
      rw [Fin.le_iff_val_le_val]
      have : i.val ≠ 0 := fun h => hi (Fin.ext h)
      show 1 ≤ i.val
      omega
    exact lt_of_lt_of_le h1 (hsRm.monotone hle)
  by_contra hcon
  have hcon' : sR i1 ≤ sG i0 := not_lt.1 hcon
  set I2 : Finset (Fin K) := (univ.erase i0).erase i1 with hI2
  have hcard : I2.card = K - 2 := by
    have h1 : i1 ∈ univ.erase i0 := mem_erase.2 ⟨hi10, mem_univ _⟩
    rw [hI2, card_erase_of_mem h1, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  set p : ℝ[X] := (X - C (sG i0)) * ∏ i ∈ I2, (X - C (sR i)) ^ 2 with hp
  have hdeg : p.natDegree < 2 * K - 1 := by
    have h1 : p.natDegree ≤ 1 + ∑ i ∈ I2, 2 := by
      refine natDegree_mul_le.trans (add_le_add (natDegree_X_sub_C _).le ?_)
      refine le_trans (natDegree_prod_le I2 _) (sum_le_sum fun i _ => ?_)
      refine le_trans natDegree_pow_le ?_
      rw [natDegree_X_sub_C]
    rw [sum_const, smul_eq_mul, hcard] at h1
    omega
  have heq := poly_moment_match (2 * K - 1) sG ωG sR ωR hmom p hdeg
  have heval : ∀ x, p.eval x = (x - sG i0) * ∏ i ∈ I2, (x - sR i) ^ 2 := by
    intro x; simp [hp, eval_prod]
  have hG : 0 ≤ ∑ i, ωG i * p.eval (sG i) := by
    refine sum_nonneg fun i _ => ?_
    rw [heval]
    have hmono : sG i0 ≤ sG i := hsGm.monotone (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
    exact mul_nonneg (hωGp i).le (mul_nonneg (sub_nonneg.2 hmono) (prod_nonneg fun j _ => sq_nonneg _))
  have hR : ∑ i, ωR i * p.eval (sR i) < 0 := by
    have hterm : ∀ i ∈ (univ : Finset (Fin K)), ωR i * p.eval (sR i) ≤ (fun _ => (0 : ℝ)) i := by
      intro i _
      rw [heval]
      by_cases h0 : i = i0
      · rw [h0, hsR0]
        have hneg : -1 - sG i0 < 0 := by linarith
        have hprod : 0 ≤ ∏ j ∈ I2, (-1 - sR j) ^ 2 := prod_nonneg fun j _ => sq_nonneg _
        have := mul_nonpos_of_nonpos_of_nonneg hneg.le hprod
        exact mul_nonpos_of_nonneg_of_nonpos (hωRp i0).le this
      · by_cases h1 : i = i1
        · rw [h1]
          have hprod : 0 ≤ ∏ j ∈ I2, (sR i1 - sR j) ^ 2 := prod_nonneg fun j _ => sq_nonneg _
          have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hcon') hprod
          exact mul_nonpos_of_nonneg_of_nonpos (hωRp i1).le this
        · have hmem : i ∈ I2 := mem_erase.2 ⟨h1, mem_erase.2 ⟨h0, mem_univ _⟩⟩
          have hz : ∏ j ∈ I2, (sR i - sR j) ^ 2 = 0 := prod_eq_zero hmem (by ring)
          rw [hz]; simp
    have hstrict : ∃ i ∈ (univ : Finset (Fin K)), ωR i * p.eval (sR i) < (fun _ => (0 : ℝ)) i := by
      refine ⟨i0, mem_univ _, ?_⟩
      rw [heval, hsR0]
      have hneg : -1 - sG i0 < 0 := by linarith
      have hprod : 0 < ∏ j ∈ I2, (-1 - sR j) ^ 2 := by
        refine prod_pos fun j hj => ?_
        have hj0 : j ≠ i0 := (mem_erase.1 (mem_erase.1 hj).2).1
        have hne : sR j ≠ sR i0 := fun h => hj0 (hsRm.injective h)
        rw [hsR0] at hne
        have : -1 - sR j ≠ 0 := fun h => hne (by linarith)
        positivity
      have := mul_neg_of_neg_of_pos hneg hprod
      exact mul_neg_of_pos_of_neg (hωRp i0) this
    have := sum_lt_sum hterm hstrict
    simpa using this
  linarith

/-- **(a) The node margin, rescaled.** On the horizon placement every node of both rules is at rescaled distance at
least `ν = (1 + s^G_0)/2 > 0` from the cutoff: `ν ≤ |(1 − s^G_0)/2 + s_i|`. -/
theorem horizon_node_margin {K : ℕ} (hK : 2 ≤ K) (sG ωG sR ωR : Fin K → ℝ)
    (hsGm : StrictMono sG) (hsRm : StrictMono sR) (hsR0 : sR ⟨0, by omega⟩ = -1)
    (hsG0 : -1 < sG ⟨0, by omega⟩) (hωGp : ∀ i, 0 < ωG i) (hωRp : ∀ i, 0 < ωR i)
    (hmom : ∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) :
    0 < (1 + sG ⟨0, by omega⟩) / 2 ∧
    (∀ i, (1 + sG ⟨0, by omega⟩) / 2 ≤ |(1 - sG ⟨0, by omega⟩) / 2 + sG i|) ∧
    (∀ i, (1 + sG ⟨0, by omega⟩) / 2 ≤ |(1 - sG ⟨0, by omega⟩) / 2 + sR i|) := by
  set i0 : Fin K := ⟨0, by omega⟩ with hi0
  have habove := radau_node_above_gauss hK sG ωG sR ωR hsGm hsRm hsR0 hsG0 hωGp hωRp hmom
  refine ⟨by linarith, fun i => ?_, fun i => ?_⟩
  · have hmono : sG i0 ≤ sG i := hsGm.monotone (Fin.le_iff_val_le_val.2 (Nat.zero_le _))
    exact le_abs.2 (Or.inl (by linarith))
  · by_cases h0 : i = i0
    · rw [h0, hsR0]
      exact le_abs.2 (Or.inr (by linarith))
    · have := habove i h0
      exact le_abs.2 (Or.inl (by linarith))

/-- **(a) The node margin in memory units**: `ν Δ ≤ |r_c + Δ s_i − r̂|` for `r_c = horizonCentre`. -/
theorem horizon_node_margin_memory {g0 ν rhat Δ x : ℝ} (hΔ : 0 ≤ Δ) (h : ν ≤ |(1 - g0) / 2 + x|) :
    ν * Δ ≤ |horizonCentre g0 rhat Δ + Δ * x - rhat| := by
  have e : horizonCentre g0 rhat Δ + Δ * x - rhat = Δ * ((1 - g0) / 2 + x) := by
    unfold horizonCentre; ring
  rw [e, abs_mul, abs_of_nonneg hΔ, mul_comm]
  exact mul_le_mul_of_nonneg_left h hΔ

/-- `horizonBudget` of a cohort economy's composition is its budget minus the budget the restriction removes. -/
theorem horizonBudget_cohort {K : ℕ} (a κ rc Δ rcut W : ℝ) (s ω q rate : Fin K → ℝ)
    (hr : ∀ i, 1 - rate i = rc + Δ * s i) (hq : ∀ i, q i * rate i = W * ω i) (hrate : ∀ i, rate i ≠ 0) :
    horizonBudget a κ rc Δ rcut (s, fun i => W * ω i) = econBudget a κ q - horizonRemoved κ rcut q rate := by
  have hload : ∀ i, groupLoad rc Δ (s, fun i => W * ω i) i = q i := by
    intro i
    unfold groupLoad
    simp only
    rw [show 1 - (rc + Δ * s i) = rate i by linarith [hr i], ← hq i, mul_div_assoc, div_self (hrate i), mul_one]
  have hfilt : univ.filter (fun i => rcut ≤ rc + Δ * s i) = univ.filter (fun i => ¬ (1 - rate i < rcut)) :=
    filter_congr fun i _ => by rw [hr i, not_lt]
  have hsum : ∑ i, q i = ∑ i ∈ univ.filter (fun i => 1 - rate i < rcut), q i +
      ∑ i ∈ univ.filter (fun i => ¬ (1 - rate i < rcut)), q i :=
    (sum_filter_add_sum_filter_not univ _ q).symm
  unfold horizonBudget econBudget horizonRemoved
  simp only
  rw [hfilt, hsum, sum_congr rfl fun i _ => hload i]
  ring

/-- **Theorem 7.1(ii) for the cutoff rule, on a given horizon hard pair**: margins (a), (b) uniform in `Δ`, and the
decision (c) at the midpoint ceiling, for any filters `ψ₁, ψ₂` satisfying the hypotheses of the 48-series theorems.
The rules: Gauss-type `(s^G, ω^G)` above `−1` and Radau-type `(s^R, ω^R)` from `s^R_0 = −1`, unit mass, positive
weights, moments equal through degree `2K − 2` (the hypotheses of `horizon_of_rules`). -/
theorem horizon_pair_decides_of_rules (K : ℕ) (hK : 2 ≤ K) (sG ωG sR ωR : Fin K → ℝ)
    (hsGm : StrictMono sG) (hsRm : StrictMono sR) (hsR0 : sR ⟨0, by omega⟩ = -1)
    (hsGin0 : -1 < sG ⟨0, by omega⟩ ∧ sG ⟨0, by omega⟩ < 1)
    (hsGb : ∀ i, |sG i| ≤ 1) (hsRb : ∀ i, |sR i| ≤ 1) (hωGp : ∀ i, 0 < ωG i) (hωRp : ∀ i, 0 < ωR i)
    (hωGs : ∑ i, ωG i = 1) (hωRs : ∑ i, ωR i = 1)
    (hmom : ∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) :
    ∀ (a κ W μ s : ℝ), 0 ≤ a → 0 < κ → 0 < W → 0 < μ → μ < 1 → a + κ * (W / μ) ≤ s → s < 1 →
    ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ →
      ∃ L : ℕ, ∃ hL : 0 < L, (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
      ∀ rhat : ℝ, Δ ≤ rhat → rhat + 2 * Δ ≤ 1 - μ →
        (∀ i, (1 + sG ⟨0, by omega⟩) / 2 * Δ ≤
          |horizonCentre (sG ⟨0, by omega⟩) rhat Δ + Δ * sG i - rhat|) ∧
        (∀ i, (1 + sG ⟨0, by omega⟩) / 2 * Δ ≤
          |horizonCentre (sG ⟨0, by omega⟩) rhat Δ + Δ * sR i - rhat|) ∧
        κ * W * ωR ⟨0, by omega⟩ / 2 ≤
          horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat (sG, fun i => W * ωG i) -
            horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat (sR, fun i => W * ωR i) ∧
        ∀ β : ℝ, 0 < β → β ≤ 1 →
        ∀ n : ℕ, (L : ℝ) + B * L * (1 + confLog L β) ^ 2 / Δ ^ (4 * K - 2) ≤ n →
        ∀ (σ : ℝ), 0 < σ →
        ∀ (ψ₁ ψ₂ : ℕ → ℝ),
          ψ₁ 0 = 1 → (∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
            Paper1Revision40.passiveAR univ (fun i => W * ωG i)
              (fun i => horizonCentre (sG ⟨0, by omega⟩) rhat Δ + Δ * sG i) a κ k * ψ₁ (j - k)) →
          ψ₂ 0 = 1 → (∀ j, ψ₂ (j + 1) = ∑ k ∈ Finset.range (j + 1),
            Paper1Revision40.passiveAR univ (fun i => W * ωR i)
              (fun i => horizonCentre (sG ⟨0, by omega⟩) rhat Δ + Δ * sR i) a κ k * ψ₂ (j - k)) →
          (recordLaw n ψ₁ σ).real {y | horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
              (pronyEstimate K (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ (passiveTapSeq n L hL a κ y)) ≤
            (horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat (sG, fun i => W * ωG i) +
              horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                (sR, fun i => W * ωR i)) / 2} ≤ β ∧
          (recordLaw n ψ₂ σ).real {y | ¬ horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
              (pronyEstimate K (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ (passiveTapSeq n L hL a κ y)) ≤
            (horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat (sG, fun i => W * ωG i) +
              horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                (sR, fun i => W * ωR i)) / 2} ≤ β := by
  intro a κ W μ s ha hκ hW hμ hμ1 hs hs1
  set i0 : Fin K := ⟨0, by omega⟩ with hi0
  set g0 := sG i0 with hg0
  obtain ⟨hν, hnG, hnR⟩ := horizon_node_margin hK sG ωG sR ωR hsGm hsRm hsR0 hsGin0.1 hωGp hωRp hmom
  obtain ⟨C, hC1, hC2, hw1, hw2⟩ := pair_in_class hK sG sR ωG ωR W hsGm hsRm hsGb hsRb hωGp hωRp hωGs hωRs hW
  have hω0 : 0 < ωR i0 := hωRp i0
  set μd : ℝ := κ * W * ωR i0 / 4 with hμd_def
  have hμd : 0 < μd := by positivity
  have hm : 0 < 1 - s := by linarith
  obtain ⟨A, hA, B, hB, hdec⟩ := thm_7_1_ii_decide_logconf (by omega : 1 ≤ K) C κ (1 - s) (1 - μ) W μd
    ((1 + g0) / 2) hκ hm (by linarith) (by linarith) hW.le hμd hν
  have hδpos : 0 < ωR i0 * μ ^ (2 * K) / 4 := by positivity
  refine ⟨min 1 (ωR i0 * μ ^ (2 * K) / 4), lt_min one_pos hδpos, A, hA, B, hB, ?_⟩
  intro Δ hΔ hΔδ
  have hΔ1 : Δ < 1 := lt_of_lt_of_le hΔδ (min_le_left _ _)
  have hΔsmall : Δ < ωR i0 * μ ^ (2 * K) / 4 := lt_of_lt_of_le hΔδ (min_le_right _ _)
  obtain ⟨L, hL, -, hLA, hrest⟩ := hdec Δ hΔ hΔ1.le
  refine ⟨L, hL, hLA, ?_⟩
  intro rhat hΔr hwin
  set rc := horizonCentre g0 rhat Δ with hrc
  have hrc_ge : rhat ≤ rc := by
    have : 0 ≤ Δ * (1 - g0) / 2 := by have := hsGin0.2; have := hΔ.le; positivity
    rw [hrc]; unfold horizonCentre; linarith
  have hrc_le : rc + Δ ≤ 1 - μ := by
    have : Δ * (1 - g0) / 2 ≤ Δ := by nlinarith [hsGin0.1]
    rw [hrc]; unfold horizonCentre; linarith
  have hrc0 : 0 < rc := by linarith
  have hrc_abs : |rc| < 1 := by rw [abs_of_pos hrc0]; linarith
  have hΔrc_abs : Δ ≤ 1 - |rc| := by rw [abs_of_pos hrc0]; linarith
  -- (a) node margins
  have hnodeG : ∀ i, (1 + g0) / 2 * Δ ≤ |rc + Δ * sG i - rhat| := fun i =>
    horizon_node_margin_memory hΔ.le (hnG i)
  have hnodeR : ∀ i, (1 + g0) / 2 * Δ ≤ |rc + Δ * sR i - rhat| := fun i =>
    horizon_node_margin_memory hΔ.le (hnR i)
  -- the two economies as cohort economies
  obtain ⟨hmemG, hstabG⟩ := economy_bounds_of_window κ W μ rc Δ hκ hW hμ hΔ (by linarith) hrc_le sG ωG hsGb
    hωGp hωGs
  obtain ⟨hmemR, hstabR⟩ := economy_bounds_of_window κ W μ rc Δ hκ hW hμ hΔ (by linarith) hrc_le sR ωR hsRb
    hωRp hωRs
  set rate : Fin K → ℝ := fun i => 1 - (rc + Δ * sG i) with hrate_def
  set rate' : Fin K → ℝ := fun i => 1 - (rc + Δ * sR i) with hrate'_def
  have hrpos : ∀ i, 0 < rate i := fun i => by
    have := (hmemG i).2; simp only [hrate_def]; linarith
  have hrpos' : ∀ i, 0 < rate' i := fun i => by
    have := (hmemR i).2; simp only [hrate'_def]; linarith
  set q : Fin K → ℝ := fun i => W * ωG i / rate i with hq_def
  set q' : Fin K → ℝ := fun i => W * ωR i / rate' i with hq'_def
  have hq : ∀ i, q i * rate i = W * ωG i := fun i => by
    simp only [hq_def]; field_simp [(hrpos i).ne']
  have hq' : ∀ i, q' i * rate' i = W * ωR i := fun i => by
    simp only [hq'_def]; field_simp [(hrpos' i).ne']
  have hr1 : ∀ i, 1 - rate i = rc + Δ * sG i := fun i => by simp only [hrate_def]; ring
  have hr1' : ∀ i, 1 - rate' i = rc + Δ * sR i := fun i => by simp only [hrate'_def]; ring
  have hr2 : ∀ i, 1 - rate i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sG i := fun i => by
    rw [hr1 i, hrc]; rfl
  have hr2' : ∀ i, 1 - rate' i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sR i := fun i => by
    rw [hr1' i, hrc]; rfl
  obtain ⟨-, -, hgap, hremG, hremR, -, -, -⟩ := horizon_of_rules K hK sG ωG sR ωR hsGm hsR0 hsGin0 hsGb hsRb
    hωGp hωRp hωGs hωRs hmom a κ W μ s rhat Δ hκ hW hμ hΔ hΔr hwin (by rw [abs_of_nonneg ha]; exact hs) hs1
    q rate q' rate' hr2 hr2' hq hq'
  have hPG := horizonBudget_cohort a κ rc Δ rhat W sG ωG q rate hr1 hq (fun i => (hrpos i).ne')
  have hPR := horizonBudget_cohort a κ rc Δ rhat W sR ωR q' rate' hr1' hq' (fun i => (hrpos' i).ne')
  -- (b) the budget margin
  have hpow : Δ ^ (2 * K - 1) ≤ Δ := pow_le_of_le_one hΔ.le hΔ1.le (by omega)
  have hμK : 0 < μ ^ (2 * K) := by positivity
  have hgapsmall : 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) ≤ κ * W * ωR i0 / 2 := by
    rw [div_le_iff₀ hμK]
    have h1 : Δ ^ (2 * K - 1) ≤ ωR i0 * μ ^ (2 * K) / 4 := hpow.trans hΔsmall.le
    have hκW : 0 ≤ 2 * κ * W := by positivity
    have := mul_le_mul_of_nonneg_left h1 hκW
    nlinarith
  have hmargin : κ * W * ωR i0 / 2 ≤
      horizonBudget a κ rc Δ rhat (sG, fun i => W * ωG i) - horizonBudget a κ rc Δ rhat (sR, fun i => W * ωR i) := by
    rw [hPG, hPR, hremG]
    have := (abs_le.1 hgap).1
    have hκW0 : κ * W * ωR i0 ≤ horizonRemoved κ rhat q' rate' := by
      have := hremR; linarith
    linarith
  refine ⟨hnodeG, hnodeR, hmargin, ?_⟩
  -- (c) the decision
  intro β hβ hβ1 n hn σ hσ ψ₁ ψ₂ hψ1 hrec1 hψ2 hrec2
  set PG := horizonBudget a κ rc Δ rhat (sG, fun i => W * ωG i) with hPGdef
  set PR := horizonBudget a κ rc Δ rhat (sR, fun i => W * ωR i) with hPRdef
  have hWs1 : ∑ i, W * ωG i ≤ W := by rw [← mul_sum, hωGs, mul_one]
  have hWs2 : ∑ i, W * ωR i ≤ W := by rw [← mul_sum, hωRs, mul_one]
  have hS1 : a + κ * ∑ i, W * ωG i / (1 - (rc + Δ * sG i)) ≤ 1 - (1 - s) := by linarith
  have hS2 : a + κ * ∑ i, W * ωR i / (1 - (rc + Δ * sR i)) ≤ 1 - (1 - s) := by linarith
  have hmG : μd ≤ |PG - (PG + PR) / 2| := by
    rw [abs_of_nonneg (by linarith)]; rw [hμd_def]; linarith
  have hmR : μd ≤ |PR - (PG + PR) / 2| := by
    rw [abs_of_nonpos (by linarith)]; rw [hμd_def]; linarith
  have hd1 := (hrest β hβ hβ1 n hn rc hrc_abs hΔrc_abs sG hC1 (fun i => W * ωG i) hw1 a σ ha hσ hmemG hWs1 hS1
    ψ₁ hψ1 hrec1).2 rhat ((PG + PR) / 2) hnodeG hmG
  have hd2 := (hrest β hβ hβ1 n hn rc hrc_abs hΔrc_abs sR hC2 (fun i => W * ωR i) hw2 a σ ha hσ hmemR hWs2 hS2
    ψ₂ hψ2 hrec2).2 rhat ((PG + PR) / 2) hnodeR hmR
  constructor
  · refine (measureReal_mono ?_).trans hd1
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    intro hiff
    have : PG ≤ (PG + PR) / 2 := hiff.1 hy
    linarith
  · refine (measureReal_mono ?_).trans hd2
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    intro hiff
    exact hy (hiff.2 (by linarith))

/-- **Theorem 7.1(ii) for the cutoff rule on the paper's hard pair** (Gauss–Legendre against left Gauss–Radau,
endpoint weight `1/K²`, the pair of Proposition 7.2(iii) / `prop_7_2_iii_horizon_gauss_paper`): every Radau node
other than `−1` lies above the smallest Gauss node, and with `ν = (1 + s^G_0)/2 > 0` (a constant of the rule):
(a) every memory of both economies is at distance at least `ν Δ` from the cutoff; (b) for all `Δ < δ` the
post-restriction budgets differ by at least `κ W/(2K²)`; (c) the plug-in decision at the midpoint ceiling errs with
probability at most `β` in each economy from `n ≥ L + B L (1 + log(2(L² + L)/β))² Δ^{-(4K−2)}`,
`L ≤ A(1 + log(1/Δ))`, for every filter satisfying the hypotheses of the 48-series theorems. -/
theorem thm_7_1_ii_horizon_hard_pair_decides (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧
      (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) ∧
      ωR ⟨0, by omega⟩ = 1 / (K : ℝ) ^ 2 ∧
      (∀ i : Fin K, i ≠ ⟨0, by omega⟩ → sG ⟨0, by omega⟩ < sR i) ∧
      0 < (1 + sG ⟨0, by omega⟩) / 2 ∧
      ∀ (a κ W μ s : ℝ), 0 ≤ a → 0 < κ → 0 < W → 0 < μ → μ < 1 → a + κ * (W / μ) ≤ s → s < 1 →
      ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ →
        ∃ L : ℕ, ∃ hL : 0 < L, (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
        ∀ rhat : ℝ, Δ ≤ rhat → rhat + 2 * Δ ≤ 1 - μ →
          (∀ i, (1 + sG ⟨0, by omega⟩) / 2 * Δ ≤
            |horizonCentre (sG ⟨0, by omega⟩) rhat Δ + Δ * sG i - rhat|) ∧
          (∀ i, (1 + sG ⟨0, by omega⟩) / 2 * Δ ≤
            |horizonCentre (sG ⟨0, by omega⟩) rhat Δ + Δ * sR i - rhat|) ∧
          κ * W / (2 * (K : ℝ) ^ 2) ≤
            horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat (sG, fun i => W * ωG i) -
              horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat (sR, fun i => W * ωR i) ∧
          ∀ β : ℝ, 0 < β → β ≤ 1 →
          ∀ n : ℕ, (L : ℝ) + B * L * (1 + confLog L β) ^ 2 / Δ ^ (4 * K - 2) ≤ n →
          ∀ (σ : ℝ), 0 < σ →
          ∀ (ψ₁ ψ₂ : ℕ → ℝ),
            ψ₁ 0 = 1 → (∀ j, ψ₁ (j + 1) = ∑ k ∈ Finset.range (j + 1),
              Paper1Revision40.passiveAR univ (fun i => W * ωG i)
                (fun i => horizonCentre (sG ⟨0, by omega⟩) rhat Δ + Δ * sG i) a κ k * ψ₁ (j - k)) →
            ψ₂ 0 = 1 → (∀ j, ψ₂ (j + 1) = ∑ k ∈ Finset.range (j + 1),
              Paper1Revision40.passiveAR univ (fun i => W * ωR i)
                (fun i => horizonCentre (sG ⟨0, by omega⟩) rhat Δ + Δ * sR i) a κ k * ψ₂ (j - k)) →
            (recordLaw n ψ₁ σ).real {y | horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                (pronyEstimate K (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ (passiveTapSeq n L hL a κ y)) ≤
              (horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat (sG, fun i => W * ωG i) +
                horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                  (sR, fun i => W * ωR i)) / 2} ≤ β ∧
            (recordLaw n ψ₂ σ).real {y | ¬ horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                (pronyEstimate K (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ (passiveTapSeq n L hL a κ y)) ≤
              (horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat (sG, fun i => W * ωG i) +
                horizonBudget a κ (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                  (sR, fun i => W * ωR i)) / 2} ≤ β := by
  obtain ⟨sG, ωG, sR, ωR, hsGm, hsRm, hsR0, hinG, hsGb, hsRb, hωGp, hωRp, hωGs, hωRs, hmom, hw0⟩ :=
    gauss_radau_paper_pair K hK
  have hsGin0 := hinG ⟨0, by omega⟩
  have habove := radau_node_above_gauss hK sG ωG sR ωR hsGm hsRm hsR0 hsGin0.1 hωGp hωRp hmom
  obtain ⟨hν, -, -⟩ := horizon_node_margin hK sG ωG sR ωR hsGm hsRm hsR0 hsGin0.1 hωGp hωRp hmom
  refine ⟨sG, ωG, sR, ωR, hsGm, hsRm, hsR0, hinG, hsGb, hsRb, hωGp, hωRp, hωGs, hωRs, hmom, hw0, habove, hν, ?_⟩
  intro a κ W μ s ha hκ hW hμ hμ1 hs hs1
  obtain ⟨δ, hδ, A, hA, B, hB, hmain⟩ := horizon_pair_decides_of_rules K hK sG ωG sR ωR hsGm hsRm hsR0 hsGin0
    hsGb hsRb hωGp hωRp hωGs hωRs hmom a κ W μ s ha hκ hW hμ hμ1 hs hs1
  refine ⟨δ, hδ, A, hA, B, hB, fun Δ hΔ hΔδ => ?_⟩
  obtain ⟨L, hL, hLA, hrest⟩ := hmain Δ hΔ hΔδ
  refine ⟨L, hL, hLA, fun rhat hΔr hwin => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hrest rhat hΔr hwin
  refine ⟨h1, h2, ?_, h4⟩
  have e : κ * W / (2 * (K : ℝ) ^ 2) = κ * W * ωR ⟨0, by omega⟩ / 2 := by
    rw [hw0]; ring
  rw [e]; exact h3

/-- **Theorem 7.1(ii) for the cutoff rule, lower and upper bound for the same record law.** On the paper's pair of
Proposition 7.2(iii) (Gauss–Legendre against left Gauss–Radau, endpoint weight `1/K²`), for primitives `a ≥ 0`,
`κ, W > 0`, `0 < μ < 1`, `a + κW/μ ≤ s < 1`, `σ > 0`, there are `δ, A, B > 0` such that for every spacing `Δ < δ`
some depth `L ≤ A(1 + log(1/Δ))` works, and for every cutoff `r̂` with `Δ ≤ r̂`, `r̂ + 2Δ ≤ 1 − μ` and the two cohort
economies placed as in `horizon_of_rules`:

* Proposition 7.2(iii): memories in `[r̂ − Δ, r̂ + 2Δ]`, budgets within `2κWΔ^{2K−1}/μ^{2K}`, the restriction removes
  nothing in the Gauss economy and at least `κW/K²` in the Radau economy;
* (a) every memory is at distance at least `ν Δ` from the cutoff, `ν = (1 + s^G_0)/2 > 0`;
* (b) the post-restriction budgets differ by at least `κ W/(2K²)` (so every ceiling in `[P', P)` is met in the
  Radau economy and breached in the Gauss economy, and the midpoint is at distance `≥ κW/(4K²)` from both);
* **lower bound**: any test with both errors at most `1/4` under `stationaryRecordLaw` needs
  `n ≥ (1 − s)^{10} μ^{4K}/(4096 κ² W²) · Δ^{-(4K−2)}`;
* **upper bound, same law**: for every `β ∈ (0, 1]` and `n ≥ L + B L (1 + log(2(L² + L)/β))² Δ^{-(4K−2)}` the
  plug-in decision at the midpoint ceiling errs with probability at most `β` in each economy under
  `stationaryRecordLaw`. -/
theorem thm_7_1_ii_horizon_one_law (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧
      (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) ∧
      ωR ⟨0, by omega⟩ = 1 / (K : ℝ) ^ 2 ∧
      0 < (1 + sG ⟨0, by omega⟩) / 2 ∧
      ∀ (a κ W μ s σ : ℝ), 0 ≤ a → 0 < κ → 0 < W → 0 < μ → μ < 1 → a + κ * (W / μ) ≤ s → s < 1 → 0 < σ →
      ∃ δ > 0, ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ < δ →
        ∃ L : ℕ, ∃ hL : 0 < L, (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
        ∀ rhat : ℝ, Δ ≤ rhat → rhat + 2 * Δ ≤ 1 - μ →
        ∀ (q rate q' rate' : Fin K → ℝ),
          (∀ i, 1 - rate i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sG i) →
          (∀ i, 1 - rate' i = rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 + Δ * sR i) →
          (∀ i, q i * rate i = W * ωG i) → (∀ i, q' i * rate' i = W * ωR i) →
          (∀ i, rhat - Δ ≤ 1 - rate i ∧ 1 - rate i ≤ rhat + 2 * Δ) ∧
          (∀ i, rhat - Δ ≤ 1 - rate' i ∧ 1 - rate' i ≤ rhat + 2 * Δ) ∧
          |econBudget a κ q - econBudget a κ q'| ≤ 2 * κ * W * Δ ^ (2 * K - 1) / μ ^ (2 * K) ∧
          horizonRemoved κ rhat q rate = 0 ∧
          κ * W / (K : ℝ) ^ 2 ≤ horizonRemoved κ rhat q' rate' ∧
          (∀ i, (1 + sG ⟨0, by omega⟩) / 2 * Δ ≤ |(1 - rate i) - rhat|) ∧
          (∀ i, (1 + sG ⟨0, by omega⟩) / 2 * Δ ≤ |(1 - rate' i) - rhat|) ∧
          κ * W / (2 * (K : ℝ) ^ 2) ≤
            (econBudget a κ q - horizonRemoved κ rhat q rate) -
              (econBudget a κ q' - horizonRemoved κ rhat q' rate') ∧
          (∀ sbar, econBudget a κ q' - horizonRemoved κ rhat q' rate' ≤ sbar →
            sbar < econBudget a κ q - horizonRemoved κ rhat q rate →
            econBudget a κ q' - horizonRemoved κ rhat q' rate' ≤ sbar ∧
            ¬ (econBudget a κ q - horizonRemoved κ rhat q rate ≤ sbar)) ∧
          (∀ (n : ℕ) (Acc : Set (EuclideanSpace ℝ (Fin n))), MeasurableSet Acc →
            (stationaryRecordLaw a κ q rate σ n).real Acc ≤ 1 / 4 →
            (stationaryRecordLaw a κ q' rate' σ n).real Accᶜ ≤ 1 / 4 →
            (1 - s) ^ 10 * μ ^ (4 * K) / (4096 * κ ^ 2 * W ^ 2) / Δ ^ (4 * K - 2) ≤ n) ∧
          (∀ β : ℝ, 0 < β → β ≤ 1 →
            ∀ n : ℕ, (L : ℝ) + B * L * (1 + confLog L β) ^ 2 / Δ ^ (4 * K - 2) ≤ n →
            (stationaryRecordLaw a κ q rate σ n).real {y | horizonBudget a κ
                (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                (pronyEstimate K (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ (passiveTapSeq n L hL a κ y)) ≤
              ((econBudget a κ q - horizonRemoved κ rhat q rate) +
                (econBudget a κ q' - horizonRemoved κ rhat q' rate')) / 2} ≤ β ∧
            (stationaryRecordLaw a κ q' rate' σ n).real {y | ¬ horizonBudget a κ
                (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ rhat
                (pronyEstimate K (horizonCentre (sG ⟨0, by omega⟩) rhat Δ) Δ (passiveTapSeq n L hL a κ y)) ≤
              ((econBudget a κ q - horizonRemoved κ rhat q rate) +
                (econBudget a κ q' - horizonRemoved κ rhat q' rate')) / 2} ≤ β) := by
  obtain ⟨sG, ωG, sR, ωR, hsGm, hsRm, hsR0, hinG, hsGb, hsRb, hωGp, hωRp, hωGs, hωRs, hmom, hw0⟩ :=
    gauss_radau_paper_pair K hK
  have hsGin0 := hinG ⟨0, by omega⟩
  obtain ⟨hν, -, -⟩ := horizon_node_margin hK sG ωG sR ωR hsGm hsRm hsR0 hsGin0.1 hωGp hωRp hmom
  refine ⟨sG, ωG, sR, ωR, hsGm, hsRm, hsR0, hinG, hsGb, hsRb, hωGp, hωRp, hωGs, hωRs, hmom, hw0, hν, ?_⟩
  intro a κ W μ s σ ha hκ hW hμ hμ1 hs hs1 hσ
  obtain ⟨δ, hδ, A, hA, B, hB, hmain⟩ := horizon_pair_decides_of_rules K hK sG ωG sR ωR hsGm hsRm hsR0 hsGin0
    hsGb hsRb hωGp hωRp hωGs hωRs hmom a κ W μ s ha hκ hW hμ hμ1 hs hs1
  refine ⟨δ, hδ, A, hA, B, hB, fun Δ hΔ hΔδ => ?_⟩
  obtain ⟨L, hL, hLA, hrest⟩ := hmain Δ hΔ hΔδ
  refine ⟨L, hL, hLA, ?_⟩
  intro rhat hΔr hwin q rate q' rate' hr hr' hq hq'
  set g0 := sG ⟨0, by omega⟩ with hg0
  set rc := horizonCentre g0 rhat Δ with hrc
  have hsabs : |a| + κ * (W / μ) ≤ s := by rw [abs_of_nonneg ha]; exact hs
  obtain ⟨c1, c2, c3, c4, c5, -, -, -⟩ := horizon_of_rules K hK sG ωG sR ωR hsGm hsR0 hsGin0 hsGb hsRb
    hωGp hωRp hωGs hωRs hmom a κ W μ s rhat Δ hκ hW hμ hΔ hΔr hwin hsabs hs1 q rate q' rate' hr hr' hq hq'
  obtain ⟨hnodeG, hnodeR, hmargin, hdec⟩ := hrest rhat hΔr hwin
  have hr1 : ∀ i, 1 - rate i = rc + Δ * sG i := fun i => by rw [hr i, hrc]; rfl
  have hr1' : ∀ i, 1 - rate' i = rc + Δ * sR i := fun i => by rw [hr' i, hrc]; rfl
  have hrate : ∀ i, rate i ≠ 0 := fun i => by
    have := (c1 i).2; intro h0; rw [h0] at this; linarith
  have hrate' : ∀ i, rate' i ≠ 0 := fun i => by
    have := (c2 i).2; intro h0; rw [h0] at this; linarith
  have hPG := horizonBudget_cohort a κ rc Δ rhat W sG ωG q rate hr1 hq hrate
  have hPR := horizonBudget_cohort a κ rc Δ rhat W sR ωR q' rate' hr1' hq' hrate'
  have hw0' : ωR ⟨0, by omega⟩ = 1 / (K : ℝ) ^ 2 := hw0
  have c5' : κ * W / (K : ℝ) ^ 2 ≤ horizonRemoved κ rhat q' rate' := by
    rw [hw0'] at c5; rw [← mul_one_div]; exact c5
  have hmargin' : κ * W / (2 * (K : ℝ) ^ 2) ≤
      (econBudget a κ q - horizonRemoved κ rhat q rate) - (econBudget a κ q' - horizonRemoved κ rhat q' rate') := by
    rw [← hPG, ← hPR]
    have e : κ * W / (2 * (K : ℝ) ^ 2) = κ * W * ωR ⟨0, by omega⟩ / 2 := by rw [hw0']; ring
    rw [e]; exact hmargin
  have hKpos : 0 < κ * W / (2 * (K : ℝ) ^ 2) := by
    have : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    positivity
  refine ⟨c1, c2, c3, c4, c5', fun i => ?_, fun i => ?_, hmargin', ?_, ?_, ?_⟩
  · rw [hr1 i]; exact hnodeG i
  · rw [hr1' i]; exact hnodeR i
  · intro sbar h1 h2
    exact ⟨h1, not_le.2 h2⟩
  · -- lower bound, as in `prop_7_2_iii_horizon_stationary`
    intro n Acc hAcc herr1 herr0
    have hA1 := mul_pos hΔ (sub_pos.2 hsGin0.2)
    have hA2 := mul_pos hΔ (show 0 < 1 + sG ⟨0, by omega⟩ by linarith [hsGin0.1])
    have hc0 : 0 ≤ rc := by rw [hrc]; unfold horizonCentre; nlinarith
    have hcΔ : rc + Δ ≤ 1 - μ := by rw [hrc]; unfold horizonCentre; nlinarith
    have h := stationary_matched_length (2 * K - 1) a κ rc Δ W μ s σ hκ hW hμ hc0 hΔ hcΔ hsabs hs1 hσ
      q rate q' rate' ωG sG ωR sR hr1 hr1' hq hq'
      (fun i => (hωGp i).le) (fun i => (hωRp i).le) hωGs hωRs hsGb hsRb hmom n Acc hAcc herr1 herr0
    have e1 : 2 * (2 * K - 1 + 1) = 4 * K := by omega
    have e2 : 2 * (2 * K - 1) = 4 * K - 2 := by omega
    rwa [e1, e2] at h
  · -- upper bound for the same law
    intro β hβ hβ1 n hn
    have hκ0 : κ ≠ 0 := hκ.ne'
    obtain ⟨hψ1, hrec1⟩ := cohortFilter_passive_recursion a κ hκ0 q rate (fun i => W * ωG i)
      (fun i => rc + Δ * sG i) hq hr1
    obtain ⟨hψ2, hrec2⟩ := cohortFilter_passive_recursion a κ hκ0 q' rate' (fun i => W * ωR i)
      (fun i => rc + Δ * sR i) hq' hr1'
    have hd := hdec β hβ hβ1 n hn σ hσ (cohortFilter a κ q rate) (cohortFilter a κ q' rate') hψ1 hrec1 hψ2 hrec2
    rw [recordLaw_cohortFilter, recordLaw_cohortFilter, hPG, hPR] at hd
    exact hd

end Paper1Revision51
