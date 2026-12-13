import PublicationRevision95b9
import PublicationRevision95b17

/-!
# Paper 1, Revision 95b19: the hypotheses of Corollary S8.2(ii) can be met

* `supp_S8_2_ii_witness`: for every `K ≥ 2` and every centre `0 < r_c < 1` there are effective parameters, dealer
  variances, a rich class, intervals for the true weights and accuracies that satisfy the hypotheses of
  `supp_S8_2_ii_weights` and `supp_S8_2_ii_rates` together. In particular the true weights of the two equilibria differ
  by a fixed amount at every spacing.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95B

open CurrentMM Paper1Revision41

/-- **The hypotheses of Corollary S8.2(ii) can be met.** -/
theorem supp_S8_2_ii_witness (K : ℕ) (hK : 2 ≤ K) (rc : ℝ) (hrc0 : 0 < rc) (hrc1 : rc < 1) :
    ∃ (C : PronyClass K) (sG ωG sR ωR : Fin K → ℝ) (as ks W sF sX Δm vmin vmax tol c₀ ϱ : ℝ) (sc : Fin K → ℝ),
      IsGaussRule sG ωG ∧ IsRadauRule sR ωR ∧ 0 ≤ as ∧ 0 < ks ∧ 0 < W ∧ 0 < sF ∧ 0 < sX ∧ 0 < Δm ∧ Δm < rc ∧ Δm < 1-rc ∧
      as+ks*W/(1-rc-Δm) < 1 ∧ sG ∈ C.S ∧ sR ∈ C.S ∧
      (∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax) ∧ (∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax) ∧ 0 < vmin ∧ vmin ≤ vmax ∧
      (∀ i, ∀ z ∈ Icc (rc-Δm) (rc+Δm), trueWeight as ks W (W*ωG i) z ∈ Icc vmin vmax) ∧
      (∀ i, ∀ z ∈ Icc (rc-Δm) (rc+Δm), trueWeight as ks W (W*ωR i) z ∈ Icc vmin vmax) ∧ 0 < tol ∧
      (∀ Δ ∈ Ioc 0 Δm, ∃ i, 2*tol < |trueWeight as ks W (W*ωG i) (rate rc Δ sG i)-
        trueWeight as ks W (W*ωR i) (rate rc Δ sR i)|) ∧ 0 < c₀ ∧ c₀ < ϱ ∧
      {s : Fin K → ℝ | ∑ i, (s i-sc i)^2 < ϱ^2} ⊆ C.S ∧ ∃ i, 2*c₀ < |sG i-sR i| := by
  have h1r : 0 < 1-rc := by linarith
  have hW0 : 0 < (1-rc)/4 := by positivity
  obtain ⟨C, sG, ωG, sR, ωR, sc, hG, hR, h1, h2, -, hCW, h4, h5, h6, g1, g2⟩ := rich_class K hK _ hW0
  set W := (1-rc)/4 with hW
  set i0 : Fin K := ⟨0, by omega⟩ with hi0
  have hK0 : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set D : ℝ := 1-W with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  have hDrc : (1-rc)*(3/4) = D-rc := by rw [hD, hW]; ring
  set g := W*(ωG i0-ωR i0) with hg
  have hg0 : 0 < g := mul_pos hW0 (sub_pos.mpr g2)
  have gs : 0 < sG i0-sR i0 := sub_pos.mpr g1
  set Δm := min (min rc (1-rc)/2) (g*(D-rc)/(4*W)) with hΔm
  have hDr0 : 0 < D-rc := by rw [← hDrc]; positivity
  have hΔ0 : 0 < Δm := by positivity
  have hΔ1 : Δm ≤ rc/2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hΔ2 : Δm ≤ (1-rc)/2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hΔ3 : Δm*(4*W) ≤ g*(D-rc) := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have htw (u z : ℝ) : trueWeight 0 1 W u z = u*(D-z)/D := by
    unfold trueWeight pairD; rw [hD]; norm_num
  have hbox (u z : ℝ) (hu : u ∈ Icc C.ωmin C.ωmax) (hz : z ∈ Icc (rc-Δm) (rc+Δm)) :
      trueWeight 0 1 W u z ∈ Icc (C.ωmin*((1-rc)/4)/D) (W/D) := by
    rw [htw]
    have hu0 : 0 < u := C.ωmin_pos.trans_le hu.1
    have a1 : (1-rc)/4 ≤ D-z := by linarith [hz.2]
    have a2 : D-z ≤ 1 := by linarith [hz.1]
    refine ⟨div_le_div_of_nonneg_right (mul_le_mul hu.1 a1 hW0.le hu0.le) hD0.le, div_le_div_of_nonneg_right ?_ hD0.le⟩
    have : u ≤ W := by rw [← hCW]; exact hu.2
    nlinarith
  refine ⟨C, sG, ωG, sR, ωR, 0, 1, W, 1, 1, Δm, C.ωmin*((1-rc)/4)/D, W/D, g*(D-rc)/(8*D),
      min (1/(4*K)) ((sG i0-sR i0)/4),
    1/(2*K), sc, hG, hR, le_rfl, one_pos, hW0, one_pos, one_pos, hΔ0, by linarith, by linarith, ?_, h1, h2, h4, h5,
    by have := C.ωmin_pos; positivity, ?_, fun i z hz => hbox _ z (h4 i) hz,
        fun i z hz => hbox _ z (h5 i) hz, by positivity,
    fun Δ hΔ => ⟨i0, ?_⟩, by positivity, ?_, h6, ⟨i0, ?_⟩⟩
  · rw [zero_add, one_mul, div_lt_one (by linarith)]; linarith
  · refine div_le_div_of_nonneg_right ?_ hD0.le
    have : C.ωmin ≤ W := by rw [← hCW]; exact C.ωle
    nlinarith [C.ωmin_pos]
  · rw [htw, htw, ← sub_div]
    have e : W*ωG i0*(D-rate rc Δ sG i0)-W*ωR i0*(D-rate rc Δ sR i0) =
        g*(D-rc)-Δ*(W*ωG i0*sG i0-W*ωR i0*sR i0) := by unfold rate; rw [hg]; ring
    have b1 := abs_le.mp (C.box sG h1 i0)
    have b2 := abs_le.mp (C.box sR h2 i0)
    have c1 : W*ωG i0 ≤ W ∧ 0 < W*ωG i0 := ⟨by have := (h4 i0).2; rwa [hCW] at this, C.ωmin_pos.trans_le (h4 i0).1⟩
    have c2 : W*ωR i0 ≤ W ∧ 0 < W*ωR i0 := ⟨by have := (h5 i0).2; rwa [hCW] at this, C.ωmin_pos.trans_le (h5 i0).1⟩
    have d1 : W*ωG i0*sG i0-W*ωR i0*sR i0 ≤ 2*W := by nlinarith
    have d2 : Δ*(W*ωG i0*sG i0-W*ωR i0*sR i0) ≤ g*(D-rc)/2 := by
      calc Δ*(W*ωG i0*sG i0-W*ωR i0*sR i0) ≤ Δ*(2*W) := mul_le_mul_of_nonneg_left d1 hΔ.1.le
        _ ≤ Δm*(2*W) := mul_le_mul_of_nonneg_right hΔ.2 (by positivity)
        _ ≤ _ := by linarith
    have hpos : 0 < g*(D-rc) := by positivity
    rw [e, abs_of_pos (div_pos (by linarith) hD0), lt_div_iff₀ hD0]
    have e2 : 2*(g*(D-rc)/(8*D))*D = g*(D-rc)/4 := by field_simp; ring
    rw [e2]; linarith
  · refine lt_of_le_of_lt (min_le_left _ _) ?_
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · rw [abs_of_pos gs]
    have := min_le_right (1/(4*(K:ℝ))) ((sG i0-sR i0)/4)
    linarith

end Paper1Revision95B
