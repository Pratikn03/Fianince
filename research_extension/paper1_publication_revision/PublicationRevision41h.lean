import PublicationRevision41g

/-!
# Paper 1, Proposition 7.2(iii) with the paper's removal constant `κ W/K²`

The pair: the left Gauss–Radau rule `R` (endpoint `−1`, weight exactly `1/K²`, `radau_rule`) and its reflection
`R⁻` (the right Gauss–Radau rule, endpoint `+1`). Both integrate every polynomial of degree `≤ 2K − 2` exactly
against the uniform probability on `[-1, 1]`, so their moments agree through degree `2K − 2`, and every node of
`R⁻` lies strictly above `−1`. `prop_7_2_iii_horizon_paper` places the pair as in the Online Supplement and proves
every clause of Proposition 7.2(iii), with the restriction removing at least `κ W/K²` in the Gauss–Radau economy,
and both comparators (one stationary passive record, and reset records).
-/

open Finset Polynomial MeasureTheory
open scoped NNReal

namespace Paper1Revision41

open CurrentMM

/-- **The left/right Gauss–Radau pair.** -/
theorem radau_pair (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (-1 < sG ⟨0, by omega⟩ ∧ sG ⟨0, by omega⟩ < 1) ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧
      (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) ∧
      ωR ⟨0, by omega⟩ = 1 / (K : ℝ) ^ 2 := by
  obtain ⟨sR, hmono, h0, habs, hlt1, hex, hsum, hpos, hw0⟩ := radau_rule K hK
  set w : Fin K → ℝ := fun i => polyDefInt (lagrangeBasis sR i) / 2 with hw
  refine ⟨fun i => -sR (Fin.rev i), fun i => w (Fin.rev i), sR, w, ?_, hmono, h0, ?_, ?_, habs, ?_, hpos,
    ?_, hsum, ?_, hw0⟩
  · intro i j hij
    have := hmono (Fin.rev_lt_rev.2 hij)
    simp only; linarith
  · have hlast : Fin.rev (⟨0, by omega⟩ : Fin K) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega
    have hgt : sR ⟨0, by omega⟩ < sR (Fin.rev ⟨0, by omega⟩) :=
      hmono (lt_of_le_of_ne (Fin.le_iff_val_le_val.2 (Nat.zero_le _)) (fun e => hlast e.symm))
    rw [h0] at hgt
    constructor
    · have := hlt1 (Fin.rev ⟨0, by omega⟩); simp only; linarith
    · simp only; linarith
  · intro i; simp only [abs_neg]; exact habs _
  · intro i; exact hpos _
  · exact (Equiv.sum_comp Fin.revPerm w).trans hsum
  · intro j hj
    have hrefl : ∑ i, w (Fin.rev i) * (-sR (Fin.rev i)) ^ j = ∑ i, w i * (-sR i) ^ j :=
      Equiv.sum_comp Fin.revPerm (fun i => w i * (-sR i) ^ j)
    simp only
    rw [hrefl]
    have hdeg : (X ^ j : ℝ[X]).natDegree ≤ 2 * K - 2 := by rw [natDegree_X_pow]; omega
    have e1 := hex (X ^ j) hdeg
    simp only [eval_pow, eval_X] at e1
    have hcomp : ((X ^ j : ℝ[X]).comp (-X)) = C ((-1) ^ j) * X ^ j := by
      rw [pow_comp, X_comp, neg_pow, C_pow, C_neg, C_1]
    have hsymm := polyDefInt_comp_neg (X ^ j)
    rw [hcomp, polyDefInt_C_mul] at hsymm
    have e2 : ∑ i, w i * (-sR i) ^ j = (-1) ^ j * ∑ i, w i * sR i ^ j := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [neg_pow]; ring
    rw [e2, e1]
    calc (-1) ^ j * (polyDefInt (X ^ j) / 2) = ((-1) ^ j * polyDefInt (X ^ j)) / 2 := by ring
      _ = polyDefInt (X ^ j) / 2 := by rw [hsymm]

/-- **Proposition 7.2(iii) (restriction by horizon), every `K ≥ 2`, with the paper's constant.** On the
right/left Gauss–Radau pair (rules depending only on `K`, moments equal through degree `2K − 2`), placed at memories
`r_c + Δ s` with `r_c = r̂ + Δ(1 − s^G_0)/2` and total merged weight `W`: memories lie in `[r̂ − Δ, r̂ + 2Δ]`; the
budgets differ by at most `2κWΔ^{2K−1}/μ^{2K}`; halting every group with memory below `r̂` removes nothing in one
economy and **at least `κ W/K²`** in the other; once `2Δ^{2K−1} < μ^{2K}/K²` every ceiling in the resulting nonempty
interval is met in one economy and breached in the other; deciding which with both error probabilities at most
`1/4` requires `n ≥ (1 − s)^{10} μ^{4K}/(4096 κ² W²) · Δ^{-(4K−2)}` from one stationary record and
`N ≥ σ² μ^{4K}(1 − s)⁴/(16 κ⁴ W²) · Δ^{-(4K−2)}` reset records. -/
theorem prop_7_2_iii_horizon_paper (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧
      (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) ∧
      ωR ⟨0, by omega⟩ = 1 / (K : ℝ) ^ 2 ∧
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
        κ * W / (K : ℝ) ^ 2 ≤ horizonRemoved κ rhat q' rate' ∧
        (2 * Δ ^ (2 * K - 1) < μ ^ (2 * K) / (K : ℝ) ^ 2 →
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
  obtain ⟨sG, ωG, sR, ωR, hsGm, hsRm, hsR0, hsGin0, hsGb, hsRb, hωGp, hωRp, hωGs, hωRs, hmom, hw0⟩ :=
    radau_pair K hK
  refine ⟨sG, ωG, sR, ωR, hsGm, hsRm, hsR0, hsGb, hsRb, hωGp, hωRp, hωGs, hωRs, hmom, hw0, ?_⟩
  intro a κ W μ s rhat Δ σ hκ hW hμ hΔ hΔr hwin hs hs1 hσ q rate q' rate' hr hr' hq hq'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := horizon_of_rules K hK sG ωG sR ωR hsGm hsR0 hsGin0 hsGb hsRb
    hωGp hωRp hωGs hωRs hmom a κ W μ s rhat Δ hκ hW hμ hΔ hΔr hwin hs hs1 q rate q' rate' hr hr' hq hq'
  rw [hw0] at h5 h6
  refine ⟨h1, h2, h3, h4, by rw [← mul_one_div]; exact h5, fun hsm => h6 (by
      rw [show 1 / (K : ℝ) ^ 2 * μ ^ (2 * K) = μ ^ (2 * K) / (K : ℝ) ^ 2 by ring]; exact hsm),
    ?_, h8⟩
  intro n A hA herr1 herr0
  set c := rhat + Δ * (1 - sG ⟨0, by omega⟩) / 2 with hcdef
  have hA1 := mul_pos hΔ (sub_pos.2 hsGin0.2)
  have hA2 := mul_pos hΔ (show 0 < 1 + sG ⟨0, by omega⟩ by linarith [hsGin0.1])
  have hc0 : 0 ≤ c := by rw [hcdef]; nlinarith
  have hcΔ : c + Δ ≤ 1 - μ := by rw [hcdef]; nlinarith
  have h := stationary_matched_length (2 * K - 1) a κ c Δ W μ s σ hκ hW hμ hc0 hΔ hcΔ hs hs1 hσ
    q rate q' rate' ωG sG ωR sR (fun i => by rw [hr i]) (fun i => by rw [hr' i]) hq hq'
    (fun i => (hωGp i).le) (fun i => (hωRp i).le) hωGs hωRs hsGb hsRb hmom n A hA herr1 herr0
  have e1 : 2 * (2 * K - 1 + 1) = 4 * K := by omega
  have e2 : 2 * (2 * K - 1) = 4 * K - 2 := by omega
  rwa [e1, e2] at h

end Paper1Revision41
