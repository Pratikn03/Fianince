import PublicationRevision41h

/-!
# Paper 1, Proposition 7.2(iii) on the paper's own hard pair (Gauss–Legendre vs Gauss–Radau) with constant `κW/K²`

File 41h proved Proposition 7.2(iii) with the removal constant `κW/K²` on the (right Gauss–Radau, left Gauss–Radau)
pair. The manuscript's proof and Section 6 use the pair (Gauss–Legendre, left Gauss–Radau). Here:

* `gauss_rule`: the `K`-point Gauss–Legendre rule (nodes: zeros of `D^K[(X − 1)^K (X + 1)^K]`, all strictly inside
  `(−1, 1)`; weights `∫ℓ_i/2`) integrates every polynomial of degree `≤ 2K − 1` exactly against the uniform
  probability on `[−1, 1]`, with positive weights of unit mass. The node construction is the one inside
  `CurrentMM.p1_gauss_radau_general_K_exists` (which is existential and does not expose exactness).
* `gauss_radau_paper_pair`: Gauss–Legendre and the left Gauss–Radau rule of `radau_rule` agree in moments
  `0, …, 2K − 2`, and the Radau endpoint weight is exactly `1/K²`.
* `prop_7_2_iii_horizon_gauss_paper`: every clause of Proposition 7.2(iii) on that pair, with removal `≥ κW/K²`.
-/

open Finset Polynomial MeasureTheory
open scoped NNReal

namespace Paper1Revision41

open CurrentMM

/-- **The Gauss–Legendre rule** for the uniform probability on `[-1, 1]`. -/
theorem gauss_rule (K : ℕ) (hK : 2 ≤ K) :
    ∃ sG : Fin K → ℝ, StrictMono sG ∧ (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2 * K - 1 →
        ∑ i, polyDefInt (lagrangeBasis sG i) / 2 * p.eval (sG i) = polyDefInt p / 2) ∧
      (∑ i, polyDefInt (lagrangeBasis sG i) / 2 = 1) ∧ (∀ i, 0 < polyDefInt (lagrangeBasis sG i) / 2) := by
  -- 1. Gauss–Legendre from Rodrigues `R_G = (X - 1)^K * (X + 1)^K`
  let RG : ℝ[X] := (X - C 1) ^ K * (X + C 1) ^ K
  have hRG_monic : RG.Monic :=
    (monic_X_sub_C 1 |>.pow K).mul ((monic_X_add_C 1).pow K)
  have hRG_deg : RG.natDegree = 2 * K := by
    unfold RG
    rw [(monic_X_sub_C 1 |>.pow K).natDegree_mul ((monic_X_add_C 1).pow K),
      (monic_X_sub_C 1).natDegree_pow K, (monic_X_add_C 1).natDegree_pow K,
      natDegree_X_sub_C, natDegree_X_add_C]
    ring
  have hRG_van : ∀ j < K, (Polynomial.derivative^[j] RG).eval (-1) = 0 ∧
      (Polynomial.derivative^[j] RG).eval 1 = 0 := by
    intro j hj
    have hdvd1 : (X - C 1) ^ (K - j) ∣ Polynomial.derivative^[j] RG :=
      p1_pow_sub_C_dvd_iterate_deriv 1 j K RG (by omega) (dvd_mul_right _ _)
    have hdvdm1 : (X - C (-1)) ^ (K - j) ∣ Polynomial.derivative^[j] RG := by
      have hrew : (X + C 1 : ℝ[X]) = X - C (-1) := by rw [C_neg, sub_neg_eq_add]
      exact p1_pow_sub_C_dvd_iterate_deriv (-1) j K RG (by omega) (by rw [← hrew]; exact dvd_mul_left _ _)
    have h1 : (X - C 1) ^ 1 ∣ Polynomial.derivative^[j] RG :=
      dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ K - j)) hdvd1
    have hm1 : (X - C (-1)) ^ 1 ∣ Polynomial.derivative^[j] RG :=
      dvd_trans (pow_dvd_pow _ (by omega : 1 ≤ K - j)) hdvdm1
    exact ⟨p1_eval_eq_zero_of_dvd_sub_C hm1, p1_eval_eq_zero_of_dvd_sub_C h1⟩
  obtain ⟨sG, hsG_mono, hsG_in, hsG_root⟩ := p1_iterated_rolle_interior RG K hRG_van
  let PG : ℝ[X] := Polynomial.derivative^[K] RG
  obtain ⟨hPG_deg, hPG_ne⟩ := p1_iterate_deriv_natDegree K RG (by omega) hRG_monic.ne_zero
  have hPG_degK : PG.natDegree = K := by rw [hPG_deg, hRG_deg]; omega
  -- `PG = CPG * ∏ i, (X - C (sG i))` since `PG` has degree `K` and vanishes at the `K` distinct `sG i`!
  have hPG_factor : PG = C PG.leadingCoeff * ∏ i, (X - C (sG i)) := by
    have hmon_prod : (∏ i, (X - C (sG i))).Monic :=
      monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
    have hprod_deg : (∏ i, (X - C (sG i))).natDegree = K := by
      rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]; simp
    let diff := PG - C PG.leadingCoeff * ∏ i, (X - C (sG i))
    by_cases hd0 : diff = 0
    · linear_combination hd0
    · exfalso
      have hdiff_deg : diff.natDegree < K := by
        have hle : diff.natDegree ≤ K := by
          dsimp [diff]
          refine le_trans (natDegree_sub_le _ _) (max_le (le_of_eq hPG_degK) ?_)
          exact le_trans (natDegree_C_mul_le _ _) (le_of_eq hprod_deg)
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · exfalso
          have hPG_lc : PG.coeff K = PG.leadingCoeff := by rw [← hPG_degK, coeff_natDegree]
          have hprod_lc : (∏ i, (X - C (sG i))).coeff K = 1 := by
            have h1 := hmon_prod.leadingCoeff
            rw [leadingCoeff, hprod_deg] at h1
            exact h1
          have hcK : diff.coeff K = 0 := by
            dsimp [diff]
            rw [coeff_sub, coeff_C_mul, hPG_lc, hprod_lc, mul_one, sub_self]
          exact leadingCoeff_ne_zero.mpr hd0 (by rw [← coeff_natDegree, heq, hcK])
      let Spts : Finset ℝ := univ.image sG
      have hcard : Spts.card = K := by
        rw [card_image_of_injective univ hsG_mono.injective, card_univ, Fintype.card_fin]
      have hsub : Spts.val ⊆ diff.roots := by
        rw [Multiset.subset_iff]
        intro x hx
        rcases mem_image.mp (Finset.mem_def.mpr hx) with ⟨i, _, rfl⟩
        apply (mem_roots hd0).mpr
        dsimp [diff]
        rw [IsRoot, eval_sub, eval_mul, eval_C, eval_prod, hsG_root i,
          prod_eq_zero (mem_univ i) (by simp), mul_zero, sub_zero]
      have hle : Spts.card ≤ diff.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset Spts.nodup).mpr hsub)
      have hroots := Polynomial.card_roots' diff
      omega
  have hPG_lc_ne : PG.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hPG_ne
  have hG_orth : ∀ q : ℝ[X], q.natDegree ≤ K - 1 → polyDefInt (q * ∏ i, (X - C (sG i))) = 0 := by
    intro q hq
    have hmul : C PG.leadingCoeff * (q * ∏ i : Fin K, (X - C (sG i))) = q * PG := by
      conv_rhs => rw [hPG_factor]
      ring
    have hparts := polyDefInt_iterated_parts K q RG (fun j hj => ⟨(hRG_van j hj).2, (hRG_van j hj).1⟩)
    have hdq0 : Polynomial.derivative^[K] q = 0 := by
      have hdeg_drop : ∀ (l : ℕ) (p : ℝ[X]), p = 0 ∨ p.natDegree < l → Polynomial.derivative^[l] p = 0 := by
        intro l
        induction l with
        | zero =>
          intro p hp
          rcases hp with rfl | hlt
          · simp
          · omega
        | succ l ihl =>
          intro p hp
          rw [Function.iterate_succ_apply Polynomial.derivative l p]
          rcases hp with rfl | hlt
          · simp
          · by_cases hdeg0 : p.natDegree = 0
            · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hdeg0
              rw [derivative_C]; exact ihl 0 (Or.inl rfl)
            · have hp0 : p ≠ 0 := fun h => by rw [h, natDegree_zero] at hdeg0; exact hdeg0 rfl
              have h1 := natDegree_derivative_lt (by omega : p.natDegree ≠ 0)
              exact ihl _ (Or.inr (by omega))
      exact hdeg_drop K q (Or.inr (by omega))
    rw [hdq0, zero_mul] at hparts
    have hz0 : polyDefInt 0 = 0 := by
      simpa using polyDefInt_eq_of_derivative_eq 0 0 derivative_zero
    rw [hz0, mul_zero] at hparts
    have hscaled : PG.leadingCoeff * polyDefInt (q * ∏ i, (X - C (sG i))) = 0 := by
      rw [← polyDefInt_C_mul, hmul]; exact hparts
    exact (mul_eq_zero.mp hscaled).resolve_left hPG_lc_ne
  obtain ⟨hex, hsum, hpos⟩ := p1_quasi_orthog_quadrature_exact hK (K - 1) sG hsG_mono.injective hG_orth
  exact ⟨sG, hsG_mono, hsG_in, fun p hp => hex p (by omega), hsum, hpos (by omega)⟩

/-- **The paper's hard pair with the explicit endpoint weight.** Gauss–Legendre (`sG, ωG`) and left Gauss–Radau
(`sR, ωR`, `sR 0 = −1`, `ωR 0 = 1/K²`) on `[-1, 1]`: both exact through degree `2K − 2` for the uniform
probability, hence equal moments `0, …, 2K − 2`. -/
theorem gauss_radau_paper_pair (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ i, |sG i| ≤ 1) ∧ (∀ i, |sR i| ≤ 1) ∧ (∀ i, 0 < ωG i) ∧ (∀ i, 0 < ωR i) ∧
      (∑ i, ωG i = 1) ∧ (∑ i, ωR i = 1) ∧
      (∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j) ∧
      ωR ⟨0, by omega⟩ = 1 / (K : ℝ) ^ 2 := by
  obtain ⟨sR, hmono, h0, habs, -, hexR, hsumR, hposR, hw0⟩ := radau_rule K hK
  obtain ⟨sG, hmonoG, hinG, hexG, hsumG, hposG⟩ := gauss_rule K hK
  refine ⟨sG, fun i => polyDefInt (lagrangeBasis sG i) / 2, sR, fun i => polyDefInt (lagrangeBasis sR i) / 2,
    hmonoG, hmono, h0, hinG, fun i => abs_le.2 ⟨(hinG i).1.le, (hinG i).2.le⟩, habs, hposG, hposR, hsumG, hsumR,
    ?_, hw0⟩
  intro j hj
  have hdeg : (X ^ j : ℝ[X]).natDegree ≤ 2 * K - 2 := by rw [natDegree_X_pow]; omega
  have e1 := hexG (X ^ j) (by omega)
  have e2 := hexR (X ^ j) hdeg
  simp only [eval_pow, eval_X] at e1 e2
  rw [e1, e2]

/-- **Proposition 7.2(iii) (restriction by horizon) on the paper's pair, with the paper's constant `κW/K²`.**
Identical in content to `prop_7_2_iii_horizon_paper` (file 41h), but the first economy is the Gauss–Legendre
economy (as in the Online Supplement and Section 6), not the reflected Radau economy. -/
theorem prop_7_2_iii_horizon_gauss_paper (K : ℕ) (hK : 2 ≤ K) :
    ∃ (sG ωG sR ωR : Fin K → ℝ),
      StrictMono sG ∧ StrictMono sR ∧ sR ⟨0, by omega⟩ = -1 ∧
      (∀ i, -1 < sG i ∧ sG i < 1) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2 * K - 1 → ∑ i, ωG i * p.eval (sG i) = polyDefInt p / 2) ∧
      (∀ p : ℝ[X], p.natDegree ≤ 2 * K - 2 → ∑ i, ωR i * p.eval (sR i) = polyDefInt p / 2) ∧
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
  obtain ⟨sR, hsRm, hsR0, hsRb, -, hexR, hωRs, hωRp, hw0⟩ := radau_rule K hK
  obtain ⟨sG, hsGm, hinG, hexG, hωGs, hωGp⟩ := gauss_rule K hK
  set ωG : Fin K → ℝ := fun i => polyDefInt (lagrangeBasis sG i) / 2
  set ωR : Fin K → ℝ := fun i => polyDefInt (lagrangeBasis sR i) / 2
  have hsGb : ∀ i, |sG i| ≤ 1 := fun i => abs_le.2 ⟨(hinG i).1.le, (hinG i).2.le⟩
  have hmom : ∀ j < 2 * K - 1, ∑ i, ωG i * sG i ^ j = ∑ i, ωR i * sR i ^ j := by
    intro j hj
    have hdeg : (X ^ j : ℝ[X]).natDegree ≤ 2 * K - 2 := by rw [natDegree_X_pow]; omega
    have e1 := hexG (X ^ j) (by omega)
    have e2 := hexR (X ^ j) hdeg
    simp only [eval_pow, eval_X] at e1 e2
    rw [e1, e2]
  have hsGin0 := hinG ⟨0, by omega⟩
  refine ⟨sG, ωG, sR, ωR, hsGm, hsRm, hsR0, hinG, hexG, hexR, hsGb, hsRb, hωGp, hωRp, hωGs, hωRs, hmom, hw0, ?_⟩
  intro a κ W μ s rhat Δ σ hκ hW hμ hΔ hΔr hwin hs hs1 hσ q rate q' rate' hr hr' hq hq'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := horizon_of_rules K hK sG ωG sR ωR hsGm hsR0 hsGin0 hsGb hsRb
    hωGp hωRp hωGs hωRs hmom a κ W μ s rhat Δ hκ hW hμ hΔ hΔr hwin hs hs1 q rate q' rate' hr hr' hq hq'
  have hw0' : ωR ⟨0, by omega⟩ = 1 / (K : ℝ) ^ 2 := hw0
  rw [hw0'] at h5 h6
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
