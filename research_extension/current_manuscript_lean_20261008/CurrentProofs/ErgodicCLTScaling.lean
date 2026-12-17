import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ergodic CLT Scaling, Chebyshev Rate, and Minimax Sample Lower Bound

Classical asymptotic scaling lemmas for AR(1) long-run variance, sample-mean
variance decay, Chebyshev ergodic concentration, and minimax sample complexity.
-/

namespace ErgodicCLTScaling

theorem ar1_long_run_variance {a σ_ε : ℝ} (ha : a < 1) (hσ : 0 < σ_ε) :
    0 < σ_ε ^ 2 / (1 - a) ^ 2 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha
  positivity

theorem sample_mean_variance_decay {σ_inf2 N : ℝ} (hσ : 0 < σ_inf2) (hN : 0 < N) :
    0 < σ_inf2 / N :=
  div_pos hσ hN

theorem sample_mean_variance_strict_anti {σ_inf2 N1 N2 : ℝ}
    (hσ : 0 < σ_inf2) (hN1 : 0 < N1) (hN : N1 < N2) :
    σ_inf2 / N2 < σ_inf2 / N1 :=
  div_lt_div_of_pos_left hσ hN1 hN

theorem chebyshev_ergodic_rate {σ_inf2 ε δ N : ℝ}
    (hσ : 0 < σ_inf2) (hε : 0 < ε) (hδ : 0 < δ)
    (hN : N ≥ σ_inf2 / (δ * ε ^ 2)) :
    σ_inf2 / (N * ε ^ 2) ≤ δ := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hNpos : 0 < N := lt_of_lt_of_le (div_pos hσ (mul_pos hδ hε2)) hN
  rw [div_le_iff₀ (mul_pos hNpos hε2)]
  have hmul : σ_inf2 / (δ * ε ^ 2) * (δ * ε ^ 2) ≤ N * (δ * ε ^ 2) :=
    mul_le_mul_of_nonneg_right hN (mul_pos hδ hε2).le
  rw [div_mul_cancel₀ _ (mul_pos hδ hε2).ne'] at hmul
  linarith

theorem minimax_sample_lower_bound_scaling {I c0 Δ σ c_min N : ℝ} {K : ℕ}
    (hI : I ≤ c0 * Δ ^ (4 * K - 2) / σ ^ 2)
    (hΔ0 : 0 < Δ) (_hΔ1 : Δ < 1) (hc0 : 0 < c0) (hσ : 0 < σ) (_hK : 1 ≤ K)
    (hN0 : 0 ≤ N) (hNI : N * I ≥ c_min) :
    N ≥ c_min * σ ^ 2 / (c0 * Δ ^ (4 * K - 2)) := by
  have hΔpow : 0 < Δ ^ (4 * K - 2) := pow_pos hΔ0 _
  have hnum : 0 < c0 * Δ ^ (4 * K - 2) := mul_pos hc0 hΔpow
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hden : 0 < c0 * Δ ^ (4 * K - 2) / σ ^ 2 := div_pos hnum hσ2
  have h1 : c_min ≤ N * (c0 * Δ ^ (4 * K - 2) / σ ^ 2) :=
    le_trans hNI (mul_le_mul_of_nonneg_left hI hN0)
  have h2 : c_min / (c0 * Δ ^ (4 * K - 2) / σ ^ 2) ≤ N :=
    (div_le_iff₀ hden).mpr h1
  have hrew : c_min / (c0 * Δ ^ (4 * K - 2) / σ ^ 2) =
      c_min * σ ^ 2 / (c0 * Δ ^ (4 * K - 2)) := by
    field_simp
  rw [hrew] at h2
  exact h2

end ErgodicCLTScaling
