import PublicationRevision95d10

/-!
# Paper 1, Revision 95D, part 18: the post-cut question is not parametric

The last sentence of Main Theorem 7.3(iv). The Stieltjes transform at `z ∈ (r̄, 1)` has tap coefficients `z^{-(t+1)}`, which are not
square-summable, so by Proposition S10.2 it has no parametric cost even when the taps are measured directly.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision95D

open CurrentMM Paper1Revision52 Paper1Revision69
open Paper1Revision42 (zq zq_pos)

/-- The question `g(r) = 1/(z - r)` on `[0, r̄]`, `r̄ < z`; its answer is `S_M(z)`. -/
noncomputable def stieltjesQuestion (rbar z : ℝ) (h : rbar < z) : C(Icc (0:ℝ) rbar, ℝ) :=
  ⟨fun r => 1/(z-r), by
    refine continuous_const.div (by fun_prop) fun r => ?_
    have := r.2.2; intro h0; linarith⟩

variable {rbar W : ℝ}

/-- With no depth the modulus does not depend on `δ`. -/
theorem modulus_depth_zero (W : ℝ) (g : C(Icc (0:ℝ) rbar, ℝ)) (δ : ℝ) : modulus W g 0 δ = modulus W g 0 1 := by
  have h (M0 M1 : Measure (Icc (0:ℝ) rbar)) : tapGap 0 M0 M1 = 0 := by unfold tapGap; simp
  unfold modulus
  simp only [h, sq_nonneg, true_and]

/-- If `N ≤ C σ²/ε²` experiments, at some depth, certify every accuracy `ε ≤ 1`, then `ω_∞(δ)/δ` is bounded. -/
theorem parametric_of_cost (hr : 0 ≤ rbar) (hW : 0 ≤ W) (g : C(Icc (0:ℝ) rbar, ℝ)) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (α : ℝ)
    (hα0 : 0 < α) (hα : α < 1/2) (C : ℝ)
    (h : ∀ ε, 0 < ε → ε ≤ 1 → ∃ L N : ℕ, (N:ℝ) ≤ C*σ2/ε^2 ∧ CertifiesAnswer W g σ2 α L ε N) :
    ∃ C', ∀ δ, 0 < δ → δ ≤ 1 → modulusInf W g δ/δ ≤ C' := by
  have hσ' : (0:ℝ) < σ2 := by exact_mod_cast pos_iff_ne_zero.mpr hσ
  set s := 2*zq α*Real.sqrt σ2 with hs
  have hs0 : 0 < s := by have := zq_pos hα0 hα; positivity
  set C1 := max C 1 with hC1
  have hC10 : 0 < C1 := lt_max_of_lt_right one_pos
  set q := Real.sqrt (C1*σ2)/s with hq
  have hq0 : 0 < q := by positivity
  have hq2 : q^2 = C1*σ2/s^2 := by rw [hq, div_pow, Real.sq_sqrt (by positivity)]
  have hB0 : 0 ≤ modulus W g 0 1 := modulus_nonneg hr hW 0 zero_le_one
  refine ⟨max (2*q) (modulus W g 0 1*q), fun δ hδ hδ1 => ?_⟩
  have hinf (L : ℕ) : modulusInf W g δ ≤ modulus W g L δ :=
    ciInf_le ⟨0, by rintro _ ⟨L, rfl⟩; exact modulus_nonneg hr hW L hδ.le⟩ L
  rw [div_le_iff₀ hδ]
  by_cases hε1 : δ*q ≤ 1
  · obtain ⟨L, N, hN, hcert⟩ := h (δ*q) (by positivity) hε1
    have hmod := modulus_of_certifies σ2 hσ α hα0 hα L (δ*q) (by positivity) N hcert
    obtain ⟨M0, M1, h0, h1, h2, h3⟩ := (modulus_greatest (g := g) hr hW L hδ.le).1.1
    have h4 : (N:ℝ)*δ^2 ≤ s^2 := by
      have a1 : (N:ℝ) ≤ C1*σ2/(δ*q)^2 :=
        hN.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hσ'.le) (by positivity))
      calc (N:ℝ)*δ^2 ≤ C1*σ2/(δ*q)^2*δ^2 := mul_le_mul_of_nonneg_right a1 (by positivity)
        _ = C1*σ2/q^2 := by field_simp
        _ = s^2 := by rw [hq2]; field_simp
    have h5 := hmod M0 M1 h0 h1 ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N)).trans h4)
    rw [← h3] at h5
    calc modulusInf W g δ ≤ 2*(δ*q) := (hinf L).trans h5
      _ = 2*q*δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le
  · rw [not_le] at hε1
    calc modulusInf W g δ ≤ modulus W g 0 1 := (hinf 0).trans_eq (modulus_depth_zero W g δ)
      _ ≤ modulus W g 0 1*(δ*q) := le_mul_of_one_le_right hB0 hε1.le
      _ = modulus W g 0 1*q*δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le

/-- **Main Theorem 7.3(iv), last sentence.** For `0 < r̄ < z < 1` the question `S_M(z)` has the tap coefficients `z^{-(t+1)}`.
They are not square-summable, the modulus `ω_∞(δ)/δ` is unbounded, and no constant `C` makes `C σ²/ε²` direct tap
experiments, of whatever depth, enough to certify `S_M(z)` to every accuracy `ε ≤ 1`. -/
theorem main_7_3_iv_not_parametric (z : ℝ) (hr : 0 < rbar) (hz : rbar < z) (hz1 : z < 1) (hW : 0 < W) :
    AgreesWith (stieltjesQuestion rbar z hz) (fun t => (z^(t+1))⁻¹) ∧ (¬ Summable fun t : ℕ => ((z^(t+1))⁻¹)^2) ∧
    (¬ ∃ C, ∀ δ, 0 < δ → δ ≤ 1 → modulusInf W (stieltjesQuestion rbar z hz) δ/δ ≤ C) ∧
    ∀ (σ2 : ℝ≥0) (α : ℝ), σ2 ≠ 0 → 0 < α → α < 1/2 → ¬ ∃ C : ℝ, ∀ ε, 0 < ε → ε ≤ 1 → ∃ L N : ℕ,
      (N:ℝ) ≤ C*σ2/ε^2 ∧ CertifiesAnswer W (stieltjesQuestion rbar z hz) σ2 α L ε N := by
  have hz0 : 0 < z := hr.trans hz
  have hag : AgreesWith (stieltjesQuestion rbar z hz) (fun t => (z^(t+1))⁻¹) := fun r => by
    have h1 : |(r:ℝ)/z| < 1 := by
      rw [abs_of_nonneg (div_nonneg r.2.1 hz0.le), div_lt_one hz0]; exact r.2.2.trans_lt hz
    have h2 := (hasSum_geometric_of_abs_lt_one h1).mul_left z⁻¹
    have h3 : z-(r:ℝ) ≠ 0 := by have := r.2.2; intro h; linarith
    convert h2 using 1
    · funext t
      change (z^(t+1))⁻¹*(r:ℝ)^t = z⁻¹*((r:ℝ)/z)^t
      rw [div_pow, pow_succ]; field_simp
    · change 1/(z-(r:ℝ)) = _; field_simp
  have hns : ¬ Summable fun t : ℕ => ((z^(t+1))⁻¹)^2 := fun h => by
    have h1 := h.tendsto_atTop_zero
    have h2 : ∀ t : ℕ, (1:ℝ) ≤ ((z^(t+1))⁻¹)^2 := fun t => by
      refine one_le_pow₀ ((one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hz0.le hz1.le))
    linarith [ge_of_tendsto' h1 h2]
  have hnp : ¬ ∃ C, ∀ δ, 0 < δ → δ ≤ 1 → modulusInf W (stieltjesQuestion rbar z hz) δ/δ ≤ C := fun h =>
    hns ((supp_S10_2_taylor hr (hz.trans hz1) hW _ _ hag).mp h)
  refine ⟨hag, hns, hnp, fun σ2 α hσ hα0 hα ⟨C, hC⟩ => hnp ?_⟩
  exact parametric_of_cost hr.le hW.le _ σ2 hσ α hα0 hα C hC

end Paper1Revision95D
