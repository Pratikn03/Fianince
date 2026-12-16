import CurrentProofs.Paper1PronyUpper
import CurrentProofs.Paper1MergedModel

/-!
# Paper 1 / Workstream S21 (`thm:ia_minimax_lecam`): Uniform Finite-Sample Parameter-Blind `K = 2` Prony Estimator

Closes the remaining gap on `thm:ia_minimax_lecam`: a uniform finite-sample guarantee for the fully
parameter-blind nonlinear `K = 2` Prony–Hankel estimator, including explicit estimated-pole errors and
estimated-pole Vandermonde weight errors.

* **Constructive parameter-blind estimator** (`blindPronyEstimate2`, `blindPronyEstimate2Moments`):
  takes only `(a, κ)` and observed impulse taps `hhat` (zero knowledge of `w_1, w_2, η_1, η_2, r_c, Δ`),
  deconvolves `k_j = deconv a κ hhat j`, transforms to attrition moments
  `M_m = ∑_{j ≤ m} C(m,j) (-1)^j k_j` (`m = 0,1,2,3`), solves the `2 × 2` Hankel system by Cramer's
  rule, extracts the quadratic roots `(η̂_1, η̂_2)`, and solves the **estimated-pole** Vandermonde
  system for `(ŵ_1, ŵ_2)`.
* **Exact deterministic perturbation theorem** (`p1_blind_prony2_moments_perturb`,
  `p1_blind_prony2_taps_perturb`): over `wmin ≤ w_1, w_2 ≤ wmax` (`0 < wmin`) and `0 ≤ η_1 < η_2 ≤ 1`
  with `Δ = η_2 - η_1`, whenever `ε_M ≤ c_0 Δ^3`, the Hankel determinant is at least
  `(1/2) wmin^2 Δ^2 > 0`, the quadratic discriminant is at least `Δ^2 / 4 > 0`, the estimated poles
  are real and separated by `≥ Δ / 2` with `|η̂_i - η_i| ≤ C_η ε_M / Δ^2 ≤ C_η ε_M / Δ^3`, and the
  estimated-pole Vandermonde weights satisfy `|ŵ_i - w_i| ≤ C_w ε_M / Δ^3` with constants
  `(c_0, C_η, C_w)` depending only on `(wmin, wmax)` (not on `Δ`).
* **End-to-end finite-sample guarantee** (`p1_s21_blind_prony_upper_bound`,
  `p1_s21_blind_prony_sample_complexity`, `p1_s21_blind_prony_gaussian_cohort_model`): for `N` i.i.d.
  resets with sub-Gaussian (and Gaussian) noise of variance proxy `v`, once
  `√v N^{-1/2} Δ^{-3} ≤ c_blind / √(log(16/β))` (equivalently `N ≥ C_sample v log(16/β) Δ^{-6}`),
  with probability at least `1 - β`, the completely parameter-blind estimator produces separated real
  roots, positive weights, and uniformly recovers both poles and weights within
  `C_blind √(log(16/β)) √v N^{-1/2} Δ^{-3}`.
* **General-`K` companion** (`blind_prony_general_K_at_unit_scale`): parameter-blind unit-scale
  specialization of `p1_thm_prony_upper_bound` (`rc = 0`, `Δ = 1`) at fixed separation `γ`.
-/

namespace CurrentMM

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Constructive `K = 2` Parameter-Blind Prony–Hankel Estimator -/

/-- `2 × 2` Hankel determinant `M_0 M_2 - M_1^2`. -/
def hankelDet2 (M0 M1 M2 : ℝ) : ℝ :=
  M0 * M2 - M1 ^ 2

/-- Cramer's rule constant coefficient `c_0 = (M_1 M_3 - M_2^2) / (M_0 M_2 - M_1^2)` of the Prony polynomial. -/
noncomputable def pronyC0Hat (M0 M1 M2 M3 : ℝ) : ℝ :=
  (M1 * M3 - M2 ^ 2) / hankelDet2 M0 M1 M2

/-- Cramer's rule linear coefficient `c_1 = (M_1 M_2 - M_0 M_3) / (M_0 M_2 - M_1^2)` of the Prony polynomial. -/
noncomputable def pronyC1Hat (M0 M1 M2 M3 : ℝ) : ℝ :=
  (M1 * M2 - M0 * M3) / hankelDet2 M0 M1 M2

/-- Quadratic discriminant `c_1^2 - 4 c_0` of the estimated Prony polynomial `X^2 + c_1 X + c_0`. -/
noncomputable def pronyDisc2 (M0 M1 M2 M3 : ℝ) : ℝ :=
  (pronyC1Hat M0 M1 M2 M3) ^ 2 - 4 * pronyC0Hat M0 M1 M2 M3

/-- Smaller estimated pole `(-c_1 - √disc) / 2`. -/
noncomputable def pronyEta1Hat (M0 M1 M2 M3 : ℝ) : ℝ :=
  (-pronyC1Hat M0 M1 M2 M3 - Real.sqrt (pronyDisc2 M0 M1 M2 M3)) / 2

/-- Larger estimated pole `(-c_1 + √disc) / 2`. -/
noncomputable def pronyEta2Hat (M0 M1 M2 M3 : ℝ) : ℝ :=
  (-pronyC1Hat M0 M1 M2 M3 + Real.sqrt (pronyDisc2 M0 M1 M2 M3)) / 2

/-- First estimated weight from the **estimated-pole** `2 × 2` Vandermonde system. -/
noncomputable def pronyW1Hat (M0 M1 M2 M3 : ℝ) : ℝ :=
  (pronyEta2Hat M0 M1 M2 M3 * M0 - M1) / (pronyEta2Hat M0 M1 M2 M3 - pronyEta1Hat M0 M1 M2 M3)

/-- Second estimated weight from the **estimated-pole** `2 × 2` Vandermonde system. -/
noncomputable def pronyW2Hat (M0 M1 M2 M3 : ℝ) : ℝ :=
  (M1 - pronyEta1Hat M0 M1 M2 M3 * M0) / (pronyEta2Hat M0 M1 M2 M3 - pronyEta1Hat M0 M1 M2 M3)

/-- Output of the parameter-blind `K = 2` Prony–Hankel estimator: `(η̂_1, η̂_2, ŵ_1, ŵ_2)`. -/
@[ext]
structure BlindProny2Result where
  eta1 : ℝ
  eta2 : ℝ
  w1 : ℝ
  w2 : ℝ

/-- Constructive parameter-blind `K = 2` Prony–Hankel estimator from four moments `(M_0, M_1, M_2, M_3)`. -/
noncomputable def blindPronyEstimate2Moments (M0 M1 M2 M3 : ℝ) : BlindProny2Result where
  eta1 := pronyEta1Hat M0 M1 M2 M3
  eta2 := pronyEta2Hat M0 M1 M2 M3
  w1 := pronyW1Hat M0 M1 M2 M3
  w2 := pronyW2Hat M0 M1 M2 M3

/-- Binomial transform sending persistence kernel values `k_j = ∑ w_i (1 - η_i)^j` to attrition moments
`M_m = ∑ w_i η_i^m`. -/
def etaMomentFromKernel (k : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (-1 : ℝ) ^ j * k j

/-- End-to-end constructive parameter-blind `K = 2` Prony–Hankel estimator from `(a, κ)` and observed price taps
`hhat`, using zero knowledge of `(w_1, w_2, η_1, η_2, r_c, Δ)`. -/
noncomputable def blindPronyEstimate2 (a κ : ℝ) (hhat : ℕ → ℝ) : BlindProny2Result :=
  let k := deconv a κ hhat
  blindPronyEstimate2Moments
    (etaMomentFromKernel k 0)
    (etaMomentFromKernel k 1)
    (etaMomentFromKernel k 2)
    (etaMomentFromKernel k 3)

/-! ### Exact Identities and Moment Bridges -/

/-- On a 2-cohort persistence kernel `k_j = w_1 (1 - η_1)^j + w_2 (1 - η_2)^j`, the binomial transform returns
`w_1 η_1^m + w_2 η_2^m`. -/
theorem etaMomentFromKernel_true (w1 w2 eta1 eta2 : ℝ) (k : ℕ → ℝ)
    (hk : ∀ j, k j = w1 * (1 - eta1) ^ j + w2 * (1 - eta2) ^ j) (m : ℕ) :
    etaMomentFromKernel k m = w1 * eta1 ^ m + w2 * eta2 ^ m := by
  have hid : ∀ η : ℝ,
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (-1 : ℝ) ^ j * (1 - η) ^ j = η ^ m := by
    intro η
    have hpow := add_pow (-(1 - η)) (1 : ℝ) m
    rw [show -(1 - η) + 1 = η by ring] at hpow
    rw [hpow]
    refine sum_congr rfl (fun j _ => ?_)
    rw [one_pow, mul_one, show -(1 - η) = (-1 : ℝ) * (1 - η) by ring, mul_pow]
    ring
  unfold etaMomentFromKernel
  have hsplit :
      ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (-1 : ℝ) ^ j * k j =
        w1 * (∑ j ∈ range (m + 1), (m.choose j : ℝ) * (-1 : ℝ) ^ j * (1 - eta1) ^ j) +
          w2 * (∑ j ∈ range (m + 1), (m.choose j : ℝ) * (-1 : ℝ) ^ j * (1 - eta2) ^ j) := by
    simp_rw [hk, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl (fun j _ => by ring)
  rw [hsplit, hid eta1, hid eta2]

/-- The deconvolved binomial transform equals `pronyMomentEstimate 2 a κ 1 (-1) hhat`. -/
theorem etaMomentFromKernel_eq_pronyMomentEstimate (a κ : ℝ) (hhat : ℕ → ℝ) (m : Fin 4) :
    etaMomentFromKernel (deconv a κ hhat) (m : ℕ) = pronyMomentEstimate 2 a κ 1 (-1) hhat m := by
  unfold etaMomentFromKernel pronyMomentEstimate
  have hinv : ((-1 : ℝ) ^ (m : ℕ))⁻¹ = (-1 : ℝ) ^ (m : ℕ) := by
    rcases neg_one_pow_eq_or ℝ (m : ℕ) with h | h <;> simp [h]
  rw [hinv, mul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  have hjle : j ≤ (m : ℕ) := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hsign : (-1 : ℝ) ^ (m : ℕ) * (-1 : ℝ) ^ ((m : ℕ) - j) = (-1 : ℝ) ^ j := by
    rw [← pow_add]
    have hexp : (m : ℕ) + ((m : ℕ) - j) = 2 * ((m : ℕ) - j) + j := by omega
    rw [hexp, pow_add, pow_mul]
    norm_num
  calc ((m : ℕ).choose j : ℝ) * (-1 : ℝ) ^ j * deconv a κ hhat j
      = ((m : ℕ).choose j : ℝ) * ((-1 : ℝ) ^ (m : ℕ) * (-1 : ℝ) ^ ((m : ℕ) - j)) * deconv a κ hhat j := by
        rw [hsign]
    _ = (-1 : ℝ) ^ (m : ℕ) * (((m : ℕ).choose j : ℝ) * (-1 : ℝ) ^ ((m : ℕ) - j) * deconv a κ hhat j) := by
        ring

/-- Stability of the binomial transform: kernel errors of size at most `err` induce moment errors of at most
`2^m * err`. -/
theorem etaMomentFromKernel_perturb (k k' : ℕ → ℝ) (m : ℕ) (err : ℝ)
    (hk : ∀ j ≤ m, |k' j - k j| ≤ err) :
    |etaMomentFromKernel k' m - etaMomentFromKernel k m| ≤ 2 ^ m * err := by
  unfold etaMomentFromKernel
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ range (m + 1),
        |(m.choose j : ℝ) * (-1 : ℝ) ^ j * k' j - (m.choose j : ℝ) * (-1 : ℝ) ^ j * k j|
      ≤ ∑ j ∈ range (m + 1), (m.choose j : ℝ) * 1 ^ j * 1 ^ (m - j) * err := by
        refine sum_le_sum (fun j hj => ?_)
        have hjle : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [← mul_sub, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, Nat.abs_cast,
          one_pow, mul_one, mul_one]
        exact mul_le_mul_of_nonneg_left (hk j hjle) (Nat.cast_nonneg _)
    _ = (1 + 1 : ℝ) ^ m * err := by
        rw [add_pow, sum_mul]
        refine sum_congr rfl (fun j _ => by ring)
    _ = 2 ^ m * err := by norm_num

/-- Exact Hankel determinant identity `M_0 M_2 - M_1^2 = w_1 w_2 (η_2 - η_1)^2`. -/
theorem hankelDet2_true (w1 w2 eta1 eta2 : ℝ) :
    hankelDet2 (w1 + w2) (w1 * eta1 + w2 * eta2) (w1 * eta1 ^ 2 + w2 * eta2 ^ 2) =
      w1 * w2 * (eta2 - eta1) ^ 2 := by
  unfold hankelDet2
  ring

/-- Whenever `hankelDet2 M_0 M_1 M_2 ≠ 0` and `0 < pronyDisc2 M_0 M_1 M_2 M_3`, the constructive estimator
`(η̂_1, η̂_2, ŵ_1, ŵ_2)` solves the Hankel system, the quadratic Prony polynomial, the estimated-pole
Vandermonde system, and matches all four moments `M_0, M_1, M_2, M_3`. -/
theorem blindPronyEstimate2Moments_solves_prony (M0 M1 M2 M3 : ℝ)
    (hdet : hankelDet2 M0 M1 M2 ≠ 0) (hdisc : 0 < pronyDisc2 M0 M1 M2 M3) :
    let c0 := pronyC0Hat M0 M1 M2 M3
    let c1 := pronyC1Hat M0 M1 M2 M3
    let est := blindPronyEstimate2Moments M0 M1 M2 M3
    (M0 * c0 + M1 * c1 = -M2) ∧
    (M1 * c0 + M2 * c1 = -M3) ∧
    (est.eta1 ^ 2 + c1 * est.eta1 + c0 = 0) ∧
    (est.eta2 ^ 2 + c1 * est.eta2 + c0 = 0) ∧
    (est.eta1 < est.eta2) ∧
    (est.w1 + est.w2 = M0) ∧
    (est.eta1 * est.w1 + est.eta2 * est.w2 = M1) ∧
    (momentMap 2 (![est.eta1, est.eta2], ![est.w1, est.w2]) = ![M0, M1, M2, M3]) := by
  dsimp only
  set det := hankelDet2 M0 M1 M2
  set c0 := pronyC0Hat M0 M1 M2 M3
  set c1 := pronyC1Hat M0 M1 M2 M3
  set disc := pronyDisc2 M0 M1 M2 M3
  set sd := Real.sqrt disc
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hdisc
  have hsd_sq : sd ^ 2 = disc := Real.sq_sqrt hdisc.le
  have hH0 : M0 * c0 + M1 * c1 = -M2 := by
    change M0 * ((M1 * M3 - M2 ^ 2) / det) + M1 * ((M1 * M2 - M0 * M3) / det) = -M2
    field_simp [hdet]
    rw [show det = M0 * M2 - M1 ^ 2 from rfl]
    ring
  have hH1 : M1 * c0 + M2 * c1 = -M3 := by
    change M1 * ((M1 * M3 - M2 ^ 2) / det) + M2 * ((M1 * M2 - M0 * M3) / det) = -M3
    field_simp [hdet]
    rw [show det = M0 * M2 - M1 ^ 2 from rfl]
    ring
  have hr1 : pronyEta1Hat M0 M1 M2 M3 ^ 2 + c1 * pronyEta1Hat M0 M1 M2 M3 + c0 = 0 := by
    change ((-c1 - sd) / 2) ^ 2 + c1 * ((-c1 - sd) / 2) + c0 = 0
    have hdisc_def : c1 ^ 2 - 4 * c0 = disc := rfl
    linarith [show ((-c1 - sd) / 2) ^ 2 + c1 * ((-c1 - sd) / 2) + c0 =
      (sd ^ 2 - (c1 ^ 2 - 4 * c0)) / 4 by ring, hsd_sq]
  have hr2 : pronyEta2Hat M0 M1 M2 M3 ^ 2 + c1 * pronyEta2Hat M0 M1 M2 M3 + c0 = 0 := by
    change ((-c1 + sd) / 2) ^ 2 + c1 * ((-c1 + sd) / 2) + c0 = 0
    have hdisc_def : c1 ^ 2 - 4 * c0 = disc := rfl
    linarith [show ((-c1 + sd) / 2) ^ 2 + c1 * ((-c1 + sd) / 2) + c0 =
      (sd ^ 2 - (c1 ^ 2 - 4 * c0)) / 4 by ring, hsd_sq]
  have hgap : pronyEta2Hat M0 M1 M2 M3 - pronyEta1Hat M0 M1 M2 M3 = sd := by
    change (-c1 + sd) / 2 - (-c1 - sd) / 2 = sd
    ring
  have hlt : pronyEta1Hat M0 M1 M2 M3 < pronyEta2Hat M0 M1 M2 M3 := by linarith
  have hgap_ne : pronyEta2Hat M0 M1 M2 M3 - pronyEta1Hat M0 M1 M2 M3 ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hw0 : pronyW1Hat M0 M1 M2 M3 + pronyW2Hat M0 M1 M2 M3 = M0 := by
    change (pronyEta2Hat M0 M1 M2 M3 * M0 - M1) / (pronyEta2Hat M0 M1 M2 M3 - pronyEta1Hat M0 M1 M2 M3) +
        (M1 - pronyEta1Hat M0 M1 M2 M3 * M0) / (pronyEta2Hat M0 M1 M2 M3 - pronyEta1Hat M0 M1 M2 M3) = M0
    field_simp [hgap_ne]
    ring
  have hw1 :
      pronyEta1Hat M0 M1 M2 M3 * pronyW1Hat M0 M1 M2 M3 +
        pronyEta2Hat M0 M1 M2 M3 * pronyW2Hat M0 M1 M2 M3 = M1 := by
    change pronyEta1Hat M0 M1 M2 M3 *
          ((pronyEta2Hat M0 M1 M2 M3 * M0 - M1) / (pronyEta2Hat M0 M1 M2 M3 - pronyEta1Hat M0 M1 M2 M3)) +
        pronyEta2Hat M0 M1 M2 M3 *
          ((M1 - pronyEta1Hat M0 M1 M2 M3 * M0) / (pronyEta2Hat M0 M1 M2 M3 - pronyEta1Hat M0 M1 M2 M3)) = M1
    field_simp [hgap_ne]
    ring
  have hw2 :
      pronyW1Hat M0 M1 M2 M3 * pronyEta1Hat M0 M1 M2 M3 ^ 2 +
        pronyW2Hat M0 M1 M2 M3 * pronyEta2Hat M0 M1 M2 M3 ^ 2 = M2 := by
    have he1 : pronyEta1Hat M0 M1 M2 M3 ^ 2 = -(c1 * pronyEta1Hat M0 M1 M2 M3 + c0) := by linarith
    have he2 : pronyEta2Hat M0 M1 M2 M3 ^ 2 = -(c1 * pronyEta2Hat M0 M1 M2 M3 + c0) := by linarith
    calc pronyW1Hat M0 M1 M2 M3 * pronyEta1Hat M0 M1 M2 M3 ^ 2 +
          pronyW2Hat M0 M1 M2 M3 * pronyEta2Hat M0 M1 M2 M3 ^ 2
        = -(c1 * (pronyEta1Hat M0 M1 M2 M3 * pronyW1Hat M0 M1 M2 M3 +
              pronyEta2Hat M0 M1 M2 M3 * pronyW2Hat M0 M1 M2 M3) +
            c0 * (pronyW1Hat M0 M1 M2 M3 + pronyW2Hat M0 M1 M2 M3)) := by
          rw [he1, he2]; ring
      _ = -(c1 * M1 + c0 * M0) := by rw [hw0, hw1]
      _ = M2 := by linarith [hH0]
  have hw3 :
      pronyW1Hat M0 M1 M2 M3 * pronyEta1Hat M0 M1 M2 M3 ^ 3 +
        pronyW2Hat M0 M1 M2 M3 * pronyEta2Hat M0 M1 M2 M3 ^ 3 = M3 := by
    have he1 : pronyEta1Hat M0 M1 M2 M3 ^ 3 =
        -(c1 * pronyEta1Hat M0 M1 M2 M3 ^ 2 + c0 * pronyEta1Hat M0 M1 M2 M3) := by
      have := congrArg (fun x => pronyEta1Hat M0 M1 M2 M3 * x) hr1
      linarith
    have he2 : pronyEta2Hat M0 M1 M2 M3 ^ 3 =
        -(c1 * pronyEta2Hat M0 M1 M2 M3 ^ 2 + c0 * pronyEta2Hat M0 M1 M2 M3) := by
      have := congrArg (fun x => pronyEta2Hat M0 M1 M2 M3 * x) hr2
      linarith
    calc pronyW1Hat M0 M1 M2 M3 * pronyEta1Hat M0 M1 M2 M3 ^ 3 +
          pronyW2Hat M0 M1 M2 M3 * pronyEta2Hat M0 M1 M2 M3 ^ 3
        = -(c1 * (pronyW1Hat M0 M1 M2 M3 * pronyEta1Hat M0 M1 M2 M3 ^ 2 +
              pronyW2Hat M0 M1 M2 M3 * pronyEta2Hat M0 M1 M2 M3 ^ 2) +
            c0 * (pronyEta1Hat M0 M1 M2 M3 * pronyW1Hat M0 M1 M2 M3 +
              pronyEta2Hat M0 M1 M2 M3 * pronyW2Hat M0 M1 M2 M3)) := by
          rw [he1, he2]; ring
      _ = -(c1 * M2 + c0 * M1) := by rw [hw1, hw2]
      _ = M3 := by linarith [hH1]
  refine ⟨hH0, hH1, hr1, hr2, hlt, hw0, hw1, ?_⟩
  ext m
  fin_cases m
  · simpa [blindPronyEstimate2Moments, momentMap, Fin.sum_univ_two] using hw0
  · simpa [blindPronyEstimate2Moments, momentMap, Fin.sum_univ_two, mul_comm] using hw1
  · simpa [blindPronyEstimate2Moments, momentMap, Fin.sum_univ_two] using hw2
  · simpa [blindPronyEstimate2Moments, momentMap, Fin.sum_univ_two] using hw3

/-- Exact recovery on noise-free moments `(M_0, M_1, M_2, M_3)` for any distinct poles `η_1 < η_2` and nonzero
weights `w_1, w_2 ≠ 0`. -/
theorem blindPronyEstimate2Moments_exact (w1 w2 eta1 eta2 : ℝ)
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) (heta : eta1 < eta2) :
    let M0 := w1 + w2
    let M1 := w1 * eta1 + w2 * eta2
    let M2 := w1 * eta1 ^ 2 + w2 * eta2 ^ 2
    let M3 := w1 * eta1 ^ 3 + w2 * eta2 ^ 3
    hankelDet2 M0 M1 M2 = w1 * w2 * (eta2 - eta1) ^ 2 ∧
    pronyDisc2 M0 M1 M2 M3 = (eta2 - eta1) ^ 2 ∧
    blindPronyEstimate2Moments M0 M1 M2 M3 = ⟨eta1, eta2, w1, w2⟩ := by
  dsimp only
  set M0 := w1 + w2
  set M1 := w1 * eta1 + w2 * eta2
  set M2 := w1 * eta1 ^ 2 + w2 * eta2 ^ 2
  set M3 := w1 * eta1 ^ 3 + w2 * eta2 ^ 3
  have hsep : eta2 - eta1 ≠ 0 := sub_ne_zero.mpr heta.ne'
  have hdet_eq : hankelDet2 M0 M1 M2 = w1 * w2 * (eta2 - eta1) ^ 2 :=
    hankelDet2_true w1 w2 eta1 eta2
  have hdet_ne : hankelDet2 M0 M1 M2 ≠ 0 := by
    rw [hdet_eq]
    exact mul_ne_zero (mul_ne_zero hw1 hw2) (pow_ne_zero 2 hsep)
  have hc0 : pronyC0Hat M0 M1 M2 M3 = eta1 * eta2 := by
    unfold pronyC0Hat
    rw [hdet_eq]
    have hnum : M1 * M3 - M2 ^ 2 = (w1 * w2 * (eta2 - eta1) ^ 2) * (eta1 * eta2) := by
      dsimp only [M1, M2, M3]; ring
    rw [hnum, mul_div_cancel_left₀ _ (by rw [← hdet_eq]; exact hdet_ne)]
  have hc1 : pronyC1Hat M0 M1 M2 M3 = -(eta1 + eta2) := by
    unfold pronyC1Hat
    rw [hdet_eq]
    have hnum : M1 * M2 - M0 * M3 = (w1 * w2 * (eta2 - eta1) ^ 2) * (-(eta1 + eta2)) := by
      dsimp only [M0, M1, M2, M3]; ring
    rw [hnum, mul_div_cancel_left₀ _ (by rw [← hdet_eq]; exact hdet_ne)]
  have hdisc : pronyDisc2 M0 M1 M2 M3 = (eta2 - eta1) ^ 2 := by
    unfold pronyDisc2
    rw [hc0, hc1]
    ring
  have hsd : Real.sqrt (pronyDisc2 M0 M1 M2 M3) = eta2 - eta1 := by
    rw [hdisc, Real.sqrt_sq (by linarith)]
  have he1 : pronyEta1Hat M0 M1 M2 M3 = eta1 := by
    unfold pronyEta1Hat
    rw [hc1, hsd]
    ring
  have he2 : pronyEta2Hat M0 M1 M2 M3 = eta2 := by
    unfold pronyEta2Hat
    rw [hc1, hsd]
    ring
  have hw1_eq : pronyW1Hat M0 M1 M2 M3 = w1 := by
    unfold pronyW1Hat
    rw [he1, he2]
    have hnum : eta2 * M0 - M1 = w1 * (eta2 - eta1) := by dsimp only [M0, M1]; ring
    rw [hnum, mul_div_cancel_right₀ _ hsep]
  have hw2_eq : pronyW2Hat M0 M1 M2 M3 = w2 := by
    unfold pronyW2Hat
    rw [he1, he2]
    have hnum : M1 - eta1 * M0 = w2 * (eta2 - eta1) := by dsimp only [M0, M1]; ring
    rw [hnum, mul_div_cancel_right₀ _ hsep]
  refine ⟨hdet_eq, hdisc, ?_⟩
  ext <;> simp only [blindPronyEstimate2Moments, he1, he2, hw1_eq, hw2_eq]

/-- Exact recovery on noise-free impulse response taps `h` satisfying the closed-loop recursion. -/
theorem blindPronyEstimate2_exact (a κ w1 w2 eta1 eta2 : ℝ) (hκ : κ ≠ 0)
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0) (heta : eta1 < eta2) (h : ℕ → ℝ) (h0 : h 0 = κ)
    (hrec : ∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ range (t + 1),
      (w1 * (1 - eta1) ^ j + w2 * (1 - eta2) ^ j) * h (t - j)) :
    blindPronyEstimate2 a κ h = ⟨eta1, eta2, w1, w2⟩ := by
  have hk : ∀ j, deconv a κ h j = w1 * (1 - eta1) ^ j + w2 * (1 - eta2) ^ j :=
    p1_deconv_true a κ hκ _ h h0 hrec
  have hm : ∀ m, etaMomentFromKernel (deconv a κ h) m = w1 * eta1 ^ m + w2 * eta2 ^ m :=
    etaMomentFromKernel_true w1 w2 eta1 eta2 _ hk
  unfold blindPronyEstimate2
  simp only [hm 0, hm 1, hm 2, hm 3, pow_zero, mul_one, pow_one]
  exact (blindPronyEstimate2Moments_exact w1 w2 eta1 eta2 hw1 hw2 heta).2.2

/-- Exact recovery directly on the state-space cohort impulse response `actualCohortImpulse a κ q rate`. -/
theorem blindPronyEstimate2_cohort_exact (a κ : ℝ) (hκ : κ ≠ 0) (q rate : Fin 2 → ℝ)
    (hw0 : q 0 * rate 0 ≠ 0) (hw1 : q 1 * rate 1 ≠ 0) (heta : rate 0 < rate 1) :
    blindPronyEstimate2 a κ (actualCohortImpulse a κ q rate) =
      ⟨rate 0, rate 1, q 0 * rate 0, q 1 * rate 1⟩ := by
  refine blindPronyEstimate2_exact a κ (q 0 * rate 0) (q 1 * rate 1) (rate 0) (rate 1)
    hκ hw0 hw1 heta _ (p1_impulse_zero a κ q rate) (fun t => ?_)
  rw [p1_impulse_closed_loop_recursion]
  congr 2
  refine sum_congr rfl (fun j _ => ?_)
  simp [cohortKernel, Fin.sum_univ_two, mul_assoc]

/-! ### Explicit Class Constants and Uniform Deterministic Perturbation Theorem (`K = 2`) -/

/-- Explicit discriminant perturbation constant depending only on `(wmin, wmax)`. -/
noncomputable def blindKDisc (wmin wmax : ℝ) : ℝ :=
  32 * wmax / wmin ^ 2 + 128 / wmin ^ 2 + (48 * wmax / wmin ^ 2) ^ 2

/-- Explicit estimated-pole error constant `C_η` depending only on `(wmin, wmax)`. -/
noncomputable def blindCEta (wmin wmax : ℝ) : ℝ :=
  (48 * wmax / wmin ^ 2 + blindKDisc wmin wmax) / 2

/-- Explicit estimated-weight error constant `C_w` depending only on `(wmin, wmax)`. -/
noncomputable def blindCW (wmin wmax : ℝ) : ℝ :=
  2 * (2 * wmax * blindCEta wmin wmax + 3)

/-- Explicit perturbation threshold constant `c_0` depending only on `(wmin, wmax)`. -/
noncomputable def blindC0 (wmin wmax : ℝ) : ℝ :=
  min 1 (min wmax (min (wmin ^ 2 / (20 * wmax))
    (min (3 / (4 * blindKDisc wmin wmax))
      (min (1 / blindCEta wmin wmax) (wmin / (2 * blindCW wmin wmax))))))

theorem blindKDisc_pos {wmin wmax : ℝ} (hwmin : 0 < wmin) (hwle : wmin ≤ wmax) :
    0 < blindKDisc wmin wmax := by
  have hwmax : 0 < wmax := hwmin.trans_le hwle
  unfold blindKDisc
  positivity

theorem blindCEta_pos {wmin wmax : ℝ} (hwmin : 0 < wmin) (hwle : wmin ≤ wmax) :
    0 < blindCEta wmin wmax := by
  have hkd := blindKDisc_pos hwmin hwle
  have hwmax : 0 < wmax := hwmin.trans_le hwle
  unfold blindCEta
  positivity

theorem blindCW_pos {wmin wmax : ℝ} (hwmin : 0 < wmin) (hwle : wmin ≤ wmax) :
    0 < blindCW wmin wmax := by
  have hce := blindCEta_pos hwmin hwle
  have hwmax : 0 < wmax := hwmin.trans_le hwle
  unfold blindCW
  positivity

theorem blindC0_pos {wmin wmax : ℝ} (hwmin : 0 < wmin) (hwle : wmin ≤ wmax) :
    0 < blindC0 wmin wmax := by
  have hwmax : 0 < wmax := hwmin.trans_le hwle
  have hkd := blindKDisc_pos hwmin hwle
  have hce := blindCEta_pos hwmin hwle
  have hcw := blindCW_pos hwmin hwle
  unfold blindC0
  positivity

private lemma blindProny2_det_and_disc_bounds
    (wmin wmax w1 w2 eta1 eta2 Mhat0 Mhat1 Mhat2 Mhat3 epsM : ℝ)
    (hwmin : 0 < wmin) (hwle : wmin ≤ wmax)
    (hw1lo : wmin ≤ w1) (hw1hi : w1 ≤ wmax)
    (hw2lo : wmin ≤ w2) (hw2hi : w2 ≤ wmax)
    (hη1 : 0 ≤ eta1) (hη12 : eta1 < eta2) (hη2 : eta2 ≤ 1)
    (heps0 : 0 ≤ epsM)
    (hm0 : |Mhat0 - (w1 + w2)| ≤ epsM)
    (hm1 : |Mhat1 - (w1 * eta1 + w2 * eta2)| ≤ epsM)
    (hm2 : |Mhat2 - (w1 * eta1 ^ 2 + w2 * eta2 ^ 2)| ≤ epsM)
    (hm3 : |Mhat3 - (w1 * eta1 ^ 3 + w2 * eta2 ^ 3)| ≤ epsM)
    (hsmall : epsM ≤ blindC0 wmin wmax * (eta2 - eta1) ^ 3) :
    let Δ := eta2 - eta1
    (1 / 2 : ℝ) * wmin ^ 2 * Δ ^ 2 ≤ hankelDet2 Mhat0 Mhat1 Mhat2 ∧
    0 < hankelDet2 Mhat0 Mhat1 Mhat2 ∧
    |pronyC1Hat Mhat0 Mhat1 Mhat2 Mhat3 - (-(eta1 + eta2))| ≤
      48 * wmax / wmin ^ 2 * (epsM / Δ ^ 2) ∧
    |pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 - Δ ^ 2| ≤ blindKDisc wmin wmax * (epsM / Δ) ∧
    Δ ^ 2 / 4 ≤ pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
    0 < pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 := by
  dsimp only
  set Δ := eta2 - eta1
  have hΔ0 : 0 < Δ := sub_pos.mpr hη12
  have hΔ1 : Δ ≤ 1 := by linarith
  have hΔ2_pos : 0 < Δ ^ 2 := pow_pos hΔ0 2
  have hΔ3_pos : 0 < Δ ^ 3 := pow_pos hΔ0 3
  have hwmax : 0 < wmax := hwmin.trans_le hwle
  have hc0_pos := blindC0_pos hwmin hwle
  have hkd_pos := blindKDisc_pos hwmin hwle
  have hc0_le_one : blindC0 wmin wmax ≤ 1 := min_le_left _ _
  have hc0_le_wmax : blindC0 wmin wmax ≤ wmax := (min_le_right _ _).trans (min_le_left _ _)
  have hc0_le_det : blindC0 wmin wmax ≤ wmin ^ 2 / (20 * wmax) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc0_le_disc : blindC0 wmin wmax ≤ 3 / (4 * blindKDisc wmin wmax) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hΔ2_le_one : Δ ^ 2 ≤ 1 := pow_le_one₀ hΔ0.le hΔ1
  have hΔ3_le_Δ2 : Δ ^ 3 ≤ Δ ^ 2 := by
    calc Δ ^ 3 = Δ ^ 2 * Δ := by ring
      _ ≤ Δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hΔ1 hΔ2_pos.le
      _ = Δ ^ 2 := mul_one _
  have hΔ3_le_one : Δ ^ 3 ≤ 1 := hΔ3_le_Δ2.trans hΔ2_le_one
  have heps_le_c0 : epsM ≤ blindC0 wmin wmax :=
    hsmall.trans (mul_le_of_le_one_right hc0_pos.le hΔ3_le_one)
  have heps_le_wmax : epsM ≤ wmax := heps_le_c0.trans hc0_le_wmax
  have heps_Δ2 : epsM ≤ blindC0 wmin wmax * Δ ^ 2 :=
    hsmall.trans (mul_le_mul_of_nonneg_left hΔ3_le_Δ2 hc0_pos.le)
  have hη1_le1 : eta1 ≤ 1 := hη12.le.trans hη2
  have hη2_nn : 0 ≤ eta2 := hη1.trans hη12.le
  have hw1_pos : 0 < w1 := lt_of_lt_of_le hwmin hw1lo
  have hw2_pos : 0 < w2 := lt_of_lt_of_le hwmin hw2lo
  -- True moments
  set M0 := w1 + w2
  set M1 := w1 * eta1 + w2 * eta2
  set M2 := w1 * eta1 ^ 2 + w2 * eta2 ^ 2
  set M3 := w1 * eta1 ^ 3 + w2 * eta2 ^ 3
  set dM0 := Mhat0 - M0
  set dM1 := Mhat1 - M1
  set dM2 := Mhat2 - M2
  set dM3 := Mhat3 - M3
  have hM0_bnd : |M0| ≤ 2 * wmax := by
    have hnn : 0 ≤ M0 := add_nonneg hw1_pos.le hw2_pos.le
    rw [abs_of_nonneg hnn]
    calc M0 = w1 + w2 := rfl
      _ ≤ wmax + wmax := add_le_add hw1hi hw2hi
      _ = 2 * wmax := by ring
  have hM1_bnd : |M1| ≤ 2 * wmax := by
    have h1 : 0 ≤ w1 * eta1 := mul_nonneg hw1_pos.le hη1
    have h2 : 0 ≤ w2 * eta2 := mul_nonneg hw2_pos.le hη2_nn
    rw [abs_of_nonneg (add_nonneg h1 h2)]
    have b1 : w1 * eta1 ≤ wmax * 1 := mul_le_mul hw1hi hη1_le1 hη1 hwmax.le
    have b2 : w2 * eta2 ≤ wmax * 1 := mul_le_mul hw2hi hη2 hη2_nn hwmax.le
    linarith
  have hM2_bnd : |M2| ≤ 2 * wmax := by
    have h1 : 0 ≤ w1 * eta1 ^ 2 := mul_nonneg hw1_pos.le (sq_nonneg _)
    have h2 : 0 ≤ w2 * eta2 ^ 2 := mul_nonneg hw2_pos.le (sq_nonneg _)
    rw [abs_of_nonneg (add_nonneg h1 h2)]
    have s1 : eta1 ^ 2 ≤ 1 := pow_le_one₀ hη1 hη1_le1
    have s2 : eta2 ^ 2 ≤ 1 := pow_le_one₀ hη2_nn hη2
    have b1 : w1 * eta1 ^ 2 ≤ wmax * 1 := mul_le_mul hw1hi s1 (sq_nonneg _) hwmax.le
    have b2 : w2 * eta2 ^ 2 ≤ wmax * 1 := mul_le_mul hw2hi s2 (sq_nonneg _) hwmax.le
    linarith
  -- Step 1: Determinant
  set det0 := hankelDet2 M0 M1 M2
  set detH := hankelDet2 Mhat0 Mhat1 Mhat2
  have hdet0_eq : det0 = w1 * w2 * Δ ^ 2 := hankelDet2_true w1 w2 eta1 eta2
  have hdet0_lb : wmin ^ 2 * Δ ^ 2 ≤ det0 := by
    rw [hdet0_eq]
    have hwprod : wmin ^ 2 ≤ w1 * w2 := by
      rw [sq]; exact mul_le_mul hw1lo hw2lo hwmin.le hw1_pos.le
    exact mul_le_mul_of_nonneg_right hwprod hΔ2_pos.le
  have hdet_diff_eq :
      detH - det0 = M0 * dM2 + M2 * dM0 - 2 * M1 * dM1 + dM0 * dM2 - dM1 ^ 2 := by
    change (Mhat0 * Mhat2 - Mhat1 ^ 2) - (M0 * M2 - M1 ^ 2) = _
    dsimp only [dM0, dM1, dM2]; ring
  have hdet_diff : |detH - det0| ≤ 10 * wmax * epsM := by
    rw [hdet_diff_eq]
    have h1 : |M0 * dM2| ≤ 2 * wmax * epsM := by
      rw [abs_mul]; exact mul_le_mul hM0_bnd hm2 (abs_nonneg _) (by positivity)
    have h2 : |M2 * dM0| ≤ 2 * wmax * epsM := by
      rw [abs_mul]; exact mul_le_mul hM2_bnd hm0 (abs_nonneg _) (by positivity)
    have h3 : |2 * M1 * dM1| ≤ 4 * wmax * epsM := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h13 : |M1| * |dM1| ≤ (2 * wmax) * epsM :=
        mul_le_mul hM1_bnd hm1 (abs_nonneg _) (by positivity)
      linarith
    have h4 : |dM0 * dM2| ≤ wmax * epsM := by
      rw [abs_mul]
      calc |dM0| * |dM2| ≤ epsM * epsM := mul_le_mul hm0 hm2 (abs_nonneg _) heps0
        _ ≤ wmax * epsM := mul_le_mul_of_nonneg_right heps_le_wmax heps0
    have h5 : |dM1 ^ 2| ≤ wmax * epsM := by
      rw [abs_pow]
      calc |dM1| ^ 2 ≤ epsM ^ 2 := by gcongr
        _ = epsM * epsM := sq epsM
        _ ≤ wmax * epsM := mul_le_mul_of_nonneg_right heps_le_wmax heps0
    have tri1 := abs_sub (M0 * dM2 + M2 * dM0 - 2 * M1 * dM1 + dM0 * dM2) (dM1 ^ 2)
    have tri2 := abs_add_le (M0 * dM2 + M2 * dM0 - 2 * M1 * dM1) (dM0 * dM2)
    have tri3 := abs_sub (M0 * dM2 + M2 * dM0) (2 * M1 * dM1)
    have tri4 := abs_add_le (M0 * dM2) (M2 * dM0)
    linarith
  have hdet_err_lb : |detH - det0| ≤ (1 / 2 : ℝ) * wmin ^ 2 * Δ ^ 2 := by
    calc |detH - det0| ≤ 10 * wmax * epsM := hdet_diff
      _ ≤ 10 * wmax * (blindC0 wmin wmax * Δ ^ 2) := mul_le_mul_of_nonneg_left heps_Δ2 (by positivity)
      _ ≤ 10 * wmax * (wmin ^ 2 / (20 * wmax) * Δ ^ 2) := by gcongr
      _ = (1 / 2 : ℝ) * wmin ^ 2 * Δ ^ 2 := by field_simp; ring
  have hdetH_lb : (1 / 2 : ℝ) * wmin ^ 2 * Δ ^ 2 ≤ detH := by
    have := (abs_le.mp hdet_err_lb).1
    linarith
  have hdetH_pos : 0 < detH := lt_of_lt_of_le (by positivity) hdetH_lb
  -- Step 2: Prony linear system residuals and dc0, dc1
  set c0 := eta1 * eta2
  set c1 := -(eta1 + eta2)
  set c0H := pronyC0Hat Mhat0 Mhat1 Mhat2 Mhat3
  set c1H := pronyC1Hat Mhat0 Mhat1 Mhat2 Mhat3
  set dc0 := c0H - c0
  set dc1 := c1H - c1
  set R0 := Mhat0 * c0 + Mhat1 * c1 + Mhat2
  set R1 := Mhat1 * c0 + Mhat2 * c1 + Mhat3
  have hR0_eq : R0 = c0 * dM0 + c1 * dM1 + dM2 := by
    dsimp only [R0, dM0, dM1, dM2, M0, M1, M2, c0, c1]; ring
  have hR1_eq : R1 = c0 * dM1 + c1 * dM2 + dM3 := by
    dsimp only [R1, dM1, dM2, dM3, M1, M2, M3, c0, c1]; ring
  have hc0_bnd : |c0| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hη1 hη2_nn)]
    calc eta1 * eta2 ≤ 1 * 1 := mul_le_mul hη1_le1 hη2 hη2_nn zero_le_one
      _ = 1 := one_mul 1
  have hc1_bnd : |c1| ≤ 2 := by
    dsimp only [c1]
    rw [abs_neg, abs_of_nonneg (add_nonneg hη1 hη2_nn)]
    linarith
  have hR0_bnd : |R0| ≤ 4 * epsM := by
    rw [hR0_eq]
    have h1 : |c0 * dM0| ≤ 1 * epsM := by
      rw [abs_mul]; exact mul_le_mul hc0_bnd hm0 (abs_nonneg _) zero_le_one
    have h2 : |c1 * dM1| ≤ 2 * epsM := by
      rw [abs_mul]; exact mul_le_mul hc1_bnd hm1 (abs_nonneg _) (by norm_num)
    have tri1 := abs_add_le (c0 * dM0 + c1 * dM1) dM2
    have tri2 := abs_add_le (c0 * dM0) (c1 * dM1)
    linarith [show |dM2| ≤ epsM from hm2]
  have hR1_bnd : |R1| ≤ 4 * epsM := by
    rw [hR1_eq]
    have h1 : |c0 * dM1| ≤ 1 * epsM := by
      rw [abs_mul]; exact mul_le_mul hc0_bnd hm1 (abs_nonneg _) zero_le_one
    have h2 : |c1 * dM2| ≤ 2 * epsM := by
      rw [abs_mul]; exact mul_le_mul hc1_bnd hm2 (abs_nonneg _) (by norm_num)
    have tri1 := abs_add_le (c0 * dM1 + c1 * dM2) dM3
    have tri2 := abs_add_le (c0 * dM1) (c1 * dM2)
    linarith [show |dM3| ≤ epsM from hm3]
  have hdc0_eq : dc0 = (Mhat1 * R1 - Mhat2 * R0) / detH := by
    dsimp only [dc0, c0H, pronyC0Hat, R0, R1]
    change (Mhat1 * Mhat3 - Mhat2 ^ 2) / detH - c0 = _
    field_simp [hdetH_pos.ne']
    rw [show detH = Mhat0 * Mhat2 - Mhat1 ^ 2 from rfl]
    ring
  have hdc1_eq : dc1 = (Mhat1 * R0 - Mhat0 * R1) / detH := by
    dsimp only [dc1, c1H, pronyC1Hat, R0, R1]
    change (Mhat1 * Mhat2 - Mhat0 * Mhat3) / detH - c1 = _
    field_simp [hdetH_pos.ne']
    rw [show detH = Mhat0 * Mhat2 - Mhat1 ^ 2 from rfl]
    ring
  have hMhat0_bnd : |Mhat0| ≤ 3 * wmax := by
    have tri := abs_add_le M0 dM0
    have heq : Mhat0 = M0 + dM0 := by dsimp only [dM0]; ring
    rw [heq]
    have hd : |dM0| ≤ epsM := hm0
    linarith
  have hMhat1_bnd : |Mhat1| ≤ 3 * wmax := by
    have tri := abs_add_le M1 dM1
    have heq : Mhat1 = M1 + dM1 := by dsimp only [dM1]; ring
    rw [heq]
    have hd : |dM1| ≤ epsM := hm1
    linarith
  have hdc1_bnd : |dc1| ≤ 48 * wmax / wmin ^ 2 * (epsM / Δ ^ 2) := by
    rw [hdc1_eq, abs_div, abs_of_pos hdetH_pos]
    have hnum : |Mhat1 * R0 - Mhat0 * R1| ≤ 24 * wmax * epsM := by
      have h1 : |Mhat1 * R0| ≤ 12 * wmax * epsM := by
        rw [abs_mul]
        calc |Mhat1| * |R0| ≤ (3 * wmax) * (4 * epsM) :=
              mul_le_mul hMhat1_bnd hR0_bnd (abs_nonneg _) (by positivity)
          _ = 12 * wmax * epsM := by ring
      have h2 : |Mhat0 * R1| ≤ 12 * wmax * epsM := by
        rw [abs_mul]
        calc |Mhat0| * |R1| ≤ (3 * wmax) * (4 * epsM) :=
              mul_le_mul hMhat0_bnd hR1_bnd (abs_nonneg _) (by positivity)
          _ = 12 * wmax * epsM := by ring
      exact (abs_sub _ _).trans (by linarith)
    calc |Mhat1 * R0 - Mhat0 * R1| / detH
        ≤ (24 * wmax * epsM) / ((1 / 2 : ℝ) * wmin ^ 2 * Δ ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hdetH_lb
      _ = 48 * wmax / wmin ^ 2 * (epsM / Δ ^ 2) := by field_simp; ring
  -- Step 3: Discriminant cancellation
  set discH := pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3
  have hdisc0 : c1 ^ 2 - 4 * c0 = Δ ^ 2 := by dsimp only [c0, c1, Δ]; ring
  have hdisc_diff_eq : discH - Δ ^ 2 = (2 * c1 * dc1 - 4 * dc0) + dc1 ^ 2 := by
    dsimp only [discH, pronyDisc2]
    change c1H ^ 2 - 4 * c0H - Δ ^ 2 = _
    rw [← hdisc0]
    dsimp only [dc0, dc1]; ring
  have hlin_eq :
      detH * (2 * c1 * dc1 - 4 * dc0) =
        2 * Δ * ((w2 * eta2 - w1 * eta1) * R0 - (w2 - w1) * R1) +
          ((2 * c1 * dM1 + 4 * dM2) * R0 - (2 * c1 * dM0 + 4 * dM1) * R1) := by
    rw [hdc0_eq, hdc1_eq]
    have hsub :
        detH * (2 * c1 * ((Mhat1 * R0 - Mhat0 * R1) / detH) - 4 * ((Mhat1 * R1 - Mhat2 * R0) / detH)) =
          (2 * c1 * Mhat1 + 4 * Mhat2) * R0 - (2 * c1 * Mhat0 + 4 * Mhat1) * R1 := by
      field_simp [hdetH_pos.ne']; ring
    rw [hsub]
    have hm_split0 : Mhat0 = M0 + dM0 := by dsimp only [dM0]; ring
    have hm_split1 : Mhat1 = M1 + dM1 := by dsimp only [dM1]; ring
    have hm_split2 : Mhat2 = M2 + dM2 := by dsimp only [dM2]; ring
    rw [hm_split0, hm_split1, hm_split2]
    have hid1 : 2 * c1 * M1 + 4 * M2 = 2 * Δ * (w2 * eta2 - w1 * eta1) := by
      dsimp only [c1, M1, M2, Δ]; ring
    have hid2 : 2 * c1 * M0 + 4 * M1 = 2 * Δ * (w2 - w1) := by
      dsimp only [c1, M0, M1, Δ]; ring
    calc (2 * c1 * (M1 + dM1) + 4 * (M2 + dM2)) * R0 -
          (2 * c1 * (M0 + dM0) + 4 * (M1 + dM1)) * R1
        = ((2 * c1 * M1 + 4 * M2) * R0 - (2 * c1 * M0 + 4 * M1) * R1) +
            ((2 * c1 * dM1 + 4 * dM2) * R0 - (2 * c1 * dM0 + 4 * dM1) * R1) := by ring
      _ = 2 * Δ * ((w2 * eta2 - w1 * eta1) * R0 - (w2 - w1) * R1) +
            ((2 * c1 * dM1 + 4 * dM2) * R0 - (2 * c1 * dM0 + 4 * dM1) * R1) := by
          rw [hid1, hid2]; ring
  have hlin_bnd :
      |2 * c1 * dc1 - 4 * dc0| ≤ 32 * wmax / wmin ^ 2 * (epsM / Δ) + 128 / wmin ^ 2 * (epsM ^ 2 / Δ ^ 2) := by
    have hwe_diff : |w2 * eta2 - w1 * eta1| ≤ wmax := by
      have h1nn : 0 ≤ w1 * eta1 := mul_nonneg hw1_pos.le hη1
      have h2nn : 0 ≤ w2 * eta2 := mul_nonneg hw2_pos.le hη2_nn
      have h1le : w1 * eta1 ≤ wmax := by simpa using mul_le_mul hw1hi hη1_le1 hη1 hwmax.le
      have h2le : w2 * eta2 ≤ wmax := by simpa using mul_le_mul hw2hi hη2 hη2_nn hwmax.le
      rw [abs_le]; constructor <;> linarith
    have hw_diff : |w2 - w1| ≤ wmax := by
      rw [abs_le]; constructor <;> linarith
    have hterm1 : |2 * Δ * ((w2 * eta2 - w1 * eta1) * R0 - (w2 - w1) * R1)| ≤ 16 * wmax * Δ * epsM := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Δ)]
      have hin : |(w2 * eta2 - w1 * eta1) * R0 - (w2 - w1) * R1| ≤ 8 * wmax * epsM := by
        have ha : |(w2 * eta2 - w1 * eta1) * R0| ≤ 4 * wmax * epsM := by
          rw [abs_mul]
          calc |w2 * eta2 - w1 * eta1| * |R0| ≤ wmax * (4 * epsM) :=
                mul_le_mul hwe_diff hR0_bnd (abs_nonneg _) hwmax.le
            _ = 4 * wmax * epsM := by ring
        have hb : |(w2 - w1) * R1| ≤ 4 * wmax * epsM := by
          rw [abs_mul]
          calc |w2 - w1| * |R1| ≤ wmax * (4 * epsM) :=
                mul_le_mul hw_diff hR1_bnd (abs_nonneg _) hwmax.le
            _ = 4 * wmax * epsM := by ring
        exact (abs_sub _ _).trans (by linarith)
      calc 2 * Δ * |(w2 * eta2 - w1 * eta1) * R0 - (w2 - w1) * R1|
          ≤ 2 * Δ * (8 * wmax * epsM) := mul_le_mul_of_nonneg_left hin (by positivity)
        _ = 16 * wmax * Δ * epsM := by ring
    have hterm2 : |(2 * c1 * dM1 + 4 * dM2) * R0 - (2 * c1 * dM0 + 4 * dM1) * R1| ≤ 64 * epsM ^ 2 := by
      have ha1 : |2 * c1 * dM1 + 4 * dM2| ≤ 8 * epsM := by
        have x1 : |2 * c1 * dM1| ≤ 4 * epsM := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |c1| * |dM1| ≤ 2 * 2 * epsM := by gcongr
            _ = 4 * epsM := by ring
        have x2 : |4 * dM2| ≤ 4 * epsM := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          exact mul_le_mul_of_nonneg_left hm2 (by norm_num)
        exact (abs_add_le _ _).trans (by linarith)
      have hb1 : |2 * c1 * dM0 + 4 * dM1| ≤ 8 * epsM := by
        have x1 : |2 * c1 * dM0| ≤ 4 * epsM := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc 2 * |c1| * |dM0| ≤ 2 * 2 * epsM := by gcongr
            _ = 4 * epsM := by ring
        have x2 : |4 * dM1| ≤ 4 * epsM := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          exact mul_le_mul_of_nonneg_left hm1 (by norm_num)
        exact (abs_add_le _ _).trans (by linarith)
      have ha : |(2 * c1 * dM1 + 4 * dM2) * R0| ≤ 32 * epsM ^ 2 := by
        rw [abs_mul]
        calc _ ≤ (8 * epsM) * (4 * epsM) := mul_le_mul ha1 hR0_bnd (abs_nonneg _) (by positivity)
          _ = 32 * epsM ^ 2 := by ring
      have hb : |(2 * c1 * dM0 + 4 * dM1) * R1| ≤ 32 * epsM ^ 2 := by
        rw [abs_mul]
        calc _ ≤ (8 * epsM) * (4 * epsM) := mul_le_mul hb1 hR1_bnd (abs_nonneg _) (by positivity)
          _ = 32 * epsM ^ 2 := by ring
      exact (abs_sub _ _).trans (by linarith)
    have hprod_bnd : |detH * (2 * c1 * dc1 - 4 * dc0)| ≤ 16 * wmax * Δ * epsM + 64 * epsM ^ 2 := by
      rw [hlin_eq]
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    rw [abs_mul, abs_of_pos hdetH_pos] at hprod_bnd
    have hdiv : |2 * c1 * dc1 - 4 * dc0| ≤ (16 * wmax * Δ * epsM + 64 * epsM ^ 2) / detH :=
      (le_div_iff₀ hdetH_pos).mpr (by rw [mul_comm]; exact hprod_bnd)
    calc |2 * c1 * dc1 - 4 * dc0|
        ≤ (16 * wmax * Δ * epsM + 64 * epsM ^ 2) / ((1 / 2 : ℝ) * wmin ^ 2 * Δ ^ 2) :=
          hdiv.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hdetH_lb)
      _ = 32 * wmax / wmin ^ 2 * (epsM / Δ) + 128 / wmin ^ 2 * (epsM ^ 2 / Δ ^ 2) := by
          field_simp; ring
  have heps_div_Δ3 : epsM / Δ ^ 3 ≤ blindC0 wmin wmax := (div_le_iff₀ hΔ3_pos).mpr hsmall
  have heps_div_Δ' : epsM / Δ ≤ blindC0 wmin wmax * Δ ^ 2 := by
    rw [div_le_iff₀ hΔ0]
    calc epsM ≤ blindC0 wmin wmax * Δ ^ 3 := hsmall
      _ = blindC0 wmin wmax * Δ ^ 2 * Δ := by ring
  have heps_sq_Δ2 : epsM ^ 2 / Δ ^ 2 ≤ epsM / Δ := by
    rw [show epsM ^ 2 / Δ ^ 2 = (epsM / Δ) * (epsM / Δ) by field_simp]
    have h1 : epsM / Δ ≤ 1 := by
      calc epsM / Δ ≤ blindC0 wmin wmax * Δ ^ 2 := heps_div_Δ'
        _ ≤ 1 * 1 := mul_le_mul hc0_le_one hΔ2_le_one hΔ2_pos.le zero_le_one
        _ = 1 := one_mul 1
    exact mul_le_of_le_one_right (by positivity) h1
  have heps_sq_Δ4 : epsM ^ 2 / Δ ^ 4 ≤ epsM / Δ := by
    rw [show epsM ^ 2 / Δ ^ 4 = (epsM / Δ) * (epsM / Δ ^ 3) by field_simp]
    exact mul_le_of_le_one_right (by positivity) (heps_div_Δ3.trans hc0_le_one)
  have hdc1_sq_bnd : |dc1 ^ 2| ≤ (48 * wmax / wmin ^ 2) ^ 2 * (epsM / Δ) := by
    rw [abs_pow]
    calc |dc1| ^ 2 ≤ (48 * wmax / wmin ^ 2 * (epsM / Δ ^ 2)) ^ 2 := by gcongr
      _ = (48 * wmax / wmin ^ 2) ^ 2 * (epsM ^ 2 / Δ ^ 4) := by field_simp
      _ ≤ (48 * wmax / wmin ^ 2) ^ 2 * (epsM / Δ) := by gcongr
  have hdisc_err : |discH - Δ ^ 2| ≤ blindKDisc wmin wmax * (epsM / Δ) := by
    rw [hdisc_diff_eq]
    have htri := abs_add_le (2 * c1 * dc1 - 4 * dc0) (dc1 ^ 2)
    have hlin2 : |2 * c1 * dc1 - 4 * dc0| ≤ (32 * wmax / wmin ^ 2 + 128 / wmin ^ 2) * (epsM / Δ) := by
      have hmul := mul_le_mul_of_nonneg_left heps_sq_Δ2 (by positivity : 0 ≤ 128 / wmin ^ 2)
      linarith [hlin_bnd]
    have hsum : (32 * wmax / wmin ^ 2 + 128 / wmin ^ 2) * (epsM / Δ) +
        (48 * wmax / wmin ^ 2) ^ 2 * (epsM / Δ) = blindKDisc wmin wmax * (epsM / Δ) := by
      unfold blindKDisc; ring
    linarith
  have hdisc_err_34 : |discH - Δ ^ 2| ≤ (3 / 4 : ℝ) * Δ ^ 2 := by
    calc |discH - Δ ^ 2| ≤ blindKDisc wmin wmax * (epsM / Δ) := hdisc_err
      _ ≤ blindKDisc wmin wmax * (blindC0 wmin wmax * Δ ^ 2) :=
          mul_le_mul_of_nonneg_left heps_div_Δ' hkd_pos.le
      _ ≤ blindKDisc wmin wmax * (3 / (4 * blindKDisc wmin wmax) * Δ ^ 2) := by gcongr
      _ = (3 / 4 : ℝ) * Δ ^ 2 := by field_simp
  have hdiscH_lb : Δ ^ 2 / 4 ≤ discH := by
    have := (abs_le.mp hdisc_err_34).1
    linarith
  have hdiscH_pos : 0 < discH := lt_of_lt_of_le (by positivity) hdiscH_lb
  exact ⟨hdetH_lb, hdetH_pos, hdc1_bnd, hdisc_err, hdiscH_lb, hdiscH_pos⟩

private lemma blindProny2_pole_bounds
    (wmin wmax eta1 eta2 Mhat0 Mhat1 Mhat2 Mhat3 epsM : ℝ)
    (hwmin : 0 < wmin) (hwle : wmin ≤ wmax)
    (hη12 : eta1 < eta2) (hη2 : eta2 ≤ 1) (hη1 : 0 ≤ eta1)
    (heps0 : 0 ≤ epsM)
    (hdc1_bnd : |pronyC1Hat Mhat0 Mhat1 Mhat2 Mhat3 - (-(eta1 + eta2))| ≤
      48 * wmax / wmin ^ 2 * (epsM / (eta2 - eta1) ^ 2))
    (hdisc_err : |pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 - (eta2 - eta1) ^ 2| ≤
      blindKDisc wmin wmax * (epsM / (eta2 - eta1)))
    (hdiscH_lb : (eta2 - eta1) ^ 2 / 4 ≤ pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3)
    (hsmall : epsM ≤ blindC0 wmin wmax * (eta2 - eta1) ^ 3) :
    let Δ := eta2 - eta1
    let est := blindPronyEstimate2Moments Mhat0 Mhat1 Mhat2 Mhat3
    Δ / 2 ≤ est.eta2 - est.eta1 ∧
    |est.eta1 - eta1| ≤ blindCEta wmin wmax * epsM / Δ ^ 2 ∧
    |est.eta2 - eta2| ≤ blindCEta wmin wmax * epsM / Δ ^ 2 ∧
    |est.eta1 - eta1| ≤ blindCEta wmin wmax * epsM / Δ ^ 3 ∧
    |est.eta2 - eta2| ≤ blindCEta wmin wmax * epsM / Δ ^ 3 ∧
    |est.eta1| ≤ 2 ∧
    |est.eta2| ≤ 2 := by
  dsimp only
  set Δ := eta2 - eta1
  have hΔ0 : 0 < Δ := sub_pos.mpr hη12
  have hΔ1 : Δ ≤ 1 := by linarith
  have hΔ2_pos : 0 < Δ ^ 2 := pow_pos hΔ0 2
  have hΔ3_pos : 0 < Δ ^ 3 := pow_pos hΔ0 3
  have hΔ3_le_Δ2 : Δ ^ 3 ≤ Δ ^ 2 := by
    calc Δ ^ 3 = Δ ^ 2 * Δ := by ring
      _ ≤ Δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hΔ1 hΔ2_pos.le
      _ = Δ ^ 2 := mul_one _
  have hc0_pos := blindC0_pos hwmin hwle
  have hce_pos := blindCEta_pos hwmin hwle
  have hc0_le_eta : blindC0 wmin wmax ≤ 1 / blindCEta wmin wmax :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hdiscH_pos : 0 < pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 :=
    lt_of_lt_of_le (by positivity) hdiscH_lb
  set sdH := Real.sqrt (pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3)
  have hsdH_lb : Δ / 2 ≤ sdH := by
    rw [show Δ / 2 = Real.sqrt (Δ ^ 2 / 4) by
      rw [show Δ ^ 2 / 4 = (Δ / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt hdiscH_lb
  have hsd_diff : |sdH - Δ| ≤ blindKDisc wmin wmax * (epsM / Δ ^ 2) := by
    have hmul : (sdH - Δ) * (sdH + Δ) = pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 - Δ ^ 2 := by
      have hsq : sdH ^ 2 = pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 := Real.sq_sqrt hdiscH_pos.le
      linarith [show (sdH - Δ) * (sdH + Δ) = sdH ^ 2 - Δ ^ 2 by ring]
    have hden_pos : 0 < sdH + Δ := by linarith
    have hden_lb : Δ ≤ sdH + Δ := by linarith
    have hdiv : |sdH - Δ| = |pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 - Δ ^ 2| / (sdH + Δ) := by
      rw [← hmul, abs_mul, abs_of_pos hden_pos, mul_div_cancel_right₀ _ hden_pos.ne']
    rw [hdiv]
    have hkd_pos := blindKDisc_pos hwmin hwle
    calc |pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 - Δ ^ 2| / (sdH + Δ)
        ≤ (blindKDisc wmin wmax * (epsM / Δ)) / (sdH + Δ) :=
          div_le_div_of_nonneg_right hdisc_err hden_pos.le
      _ ≤ (blindKDisc wmin wmax * (epsM / Δ)) / Δ :=
          div_le_div_of_nonneg_left (by positivity) hΔ0 hden_lb
      _ = blindKDisc wmin wmax * (epsM / Δ ^ 2) := by field_simp
  set est := blindPronyEstimate2Moments Mhat0 Mhat1 Mhat2 Mhat3
  set dc1 := pronyC1Hat Mhat0 Mhat1 Mhat2 Mhat3 - (-(eta1 + eta2))
  have heta1_eq : eta1 = (-(-(eta1 + eta2)) - Δ) / 2 := by dsimp only [Δ]; ring
  have heta2_eq : eta2 = (-(-(eta1 + eta2)) + Δ) / 2 := by dsimp only [Δ]; ring
  have heta_gap : est.eta2 - est.eta1 = sdH := by
    change (-pronyC1Hat Mhat0 Mhat1 Mhat2 Mhat3 + sdH) / 2 -
        (-pronyC1Hat Mhat0 Mhat1 Mhat2 Mhat3 - sdH) / 2 = sdH
    ring
  have heta_gap_lb : Δ / 2 ≤ est.eta2 - est.eta1 := by rw [heta_gap]; exact hsdH_lb
  have heta1_bnd2 : |est.eta1 - eta1| ≤ blindCEta wmin wmax * epsM / Δ ^ 2 := by
    have heq : est.eta1 - eta1 = (-dc1 - (sdH - Δ)) / 2 := by
      change (-pronyC1Hat Mhat0 Mhat1 Mhat2 Mhat3 - sdH) / 2 - eta1 = _
      rw [heta1_eq]; dsimp only [dc1]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub (-dc1) (sdH - Δ)
    rw [abs_neg] at htri
    have hsum : |dc1| + |sdH - Δ| ≤ (48 * wmax / wmin ^ 2 + blindKDisc wmin wmax) * (epsM / Δ ^ 2) := by
      linarith [hdc1_bnd, hsd_diff]
    calc |-dc1 - (sdH - Δ)| / 2
        ≤ (|dc1| + |sdH - Δ|) / 2 := div_le_div_of_nonneg_right htri (by norm_num)
      _ ≤ ((48 * wmax / wmin ^ 2 + blindKDisc wmin wmax) * (epsM / Δ ^ 2)) / 2 :=
          div_le_div_of_nonneg_right hsum (by norm_num)
      _ = blindCEta wmin wmax * epsM / Δ ^ 2 := by unfold blindCEta; ring
  have heta2_bnd2 : |est.eta2 - eta2| ≤ blindCEta wmin wmax * epsM / Δ ^ 2 := by
    have heq : est.eta2 - eta2 = (-dc1 + (sdH - Δ)) / 2 := by
      change (-pronyC1Hat Mhat0 Mhat1 Mhat2 Mhat3 + sdH) / 2 - eta2 = _
      rw [heta2_eq]; dsimp only [dc1]; ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le (-dc1) (sdH - Δ)
    rw [abs_neg] at htri
    have hsum : |dc1| + |sdH - Δ| ≤ (48 * wmax / wmin ^ 2 + blindKDisc wmin wmax) * (epsM / Δ ^ 2) := by
      linarith [hdc1_bnd, hsd_diff]
    calc |-dc1 + (sdH - Δ)| / 2
        ≤ (|dc1| + |sdH - Δ|) / 2 := div_le_div_of_nonneg_right htri (by norm_num)
      _ ≤ ((48 * wmax / wmin ^ 2 + blindKDisc wmin wmax) * (epsM / Δ ^ 2)) / 2 :=
          div_le_div_of_nonneg_right hsum (by norm_num)
      _ = blindCEta wmin wmax * epsM / Δ ^ 2 := by unfold blindCEta; ring
  have hinv_le : (Δ ^ 2)⁻¹ ≤ (Δ ^ 3)⁻¹ := inv_anti₀ hΔ3_pos hΔ3_le_Δ2
  have heta1_bnd3 : |est.eta1 - eta1| ≤ blindCEta wmin wmax * epsM / Δ ^ 3 := by
    calc |est.eta1 - eta1| ≤ blindCEta wmin wmax * epsM * (Δ ^ 2)⁻¹ := by
          simpa [div_eq_mul_inv] using heta1_bnd2
      _ ≤ blindCEta wmin wmax * epsM * (Δ ^ 3)⁻¹ := by gcongr
      _ = blindCEta wmin wmax * epsM / Δ ^ 3 := by rw [div_eq_mul_inv]
  have heta2_bnd3 : |est.eta2 - eta2| ≤ blindCEta wmin wmax * epsM / Δ ^ 3 := by
    calc |est.eta2 - eta2| ≤ blindCEta wmin wmax * epsM * (Δ ^ 2)⁻¹ := by
          simpa [div_eq_mul_inv] using heta2_bnd2
      _ ≤ blindCEta wmin wmax * epsM * (Δ ^ 3)⁻¹ := by gcongr
      _ = blindCEta wmin wmax * epsM / Δ ^ 3 := by rw [div_eq_mul_inv]
  have heps_div_Δ2 : epsM / Δ ^ 2 ≤ blindC0 wmin wmax := by
    rw [div_le_iff₀ hΔ2_pos]
    calc epsM ≤ blindC0 wmin wmax * Δ ^ 3 := hsmall
      _ = blindC0 wmin wmax * Δ ^ 2 * Δ := by ring
      _ ≤ blindC0 wmin wmax * Δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hΔ1 (by positivity)
      _ = blindC0 wmin wmax * Δ ^ 2 := mul_one _
  have heta1_le1 : |est.eta1 - eta1| ≤ 1 := by
    calc |est.eta1 - eta1| ≤ blindCEta wmin wmax * (epsM / Δ ^ 2) := by
          simpa [mul_div_assoc] using heta1_bnd2
      _ ≤ blindCEta wmin wmax * blindC0 wmin wmax := mul_le_mul_of_nonneg_left heps_div_Δ2 hce_pos.le
      _ ≤ blindCEta wmin wmax * (1 / blindCEta wmin wmax) := mul_le_mul_of_nonneg_left hc0_le_eta hce_pos.le
      _ = 1 := mul_one_div_cancel hce_pos.ne'
  have heta2_le1 : |est.eta2 - eta2| ≤ 1 := by
    calc |est.eta2 - eta2| ≤ blindCEta wmin wmax * (epsM / Δ ^ 2) := by
          simpa [mul_div_assoc] using heta2_bnd2
      _ ≤ blindCEta wmin wmax * blindC0 wmin wmax := mul_le_mul_of_nonneg_left heps_div_Δ2 hce_pos.le
      _ ≤ blindCEta wmin wmax * (1 / blindCEta wmin wmax) := mul_le_mul_of_nonneg_left hc0_le_eta hce_pos.le
      _ = 1 := mul_one_div_cancel hce_pos.ne'
  have heta1_abs : |est.eta1| ≤ 2 := by
    have htri := abs_add_le (est.eta1 - eta1) eta1
    have heq : est.eta1 = (est.eta1 - eta1) + eta1 := by ring
    rw [heq]
    have hη1_abs : |eta1| ≤ 1 := by rw [abs_of_nonneg hη1]; exact hη12.le.trans hη2
    linarith
  have heta2_abs : |est.eta2| ≤ 2 := by
    have htri := abs_add_le (est.eta2 - eta2) eta2
    have heq : est.eta2 = (est.eta2 - eta2) + eta2 := by ring
    rw [heq]
    have hη2_abs : |eta2| ≤ 1 := by rw [abs_of_nonneg (hη1.trans hη12.le)]; exact hη2
    linarith
  exact ⟨heta_gap_lb, heta1_bnd2, heta2_bnd2, heta1_bnd3, heta2_bnd3, heta1_abs, heta2_abs⟩

/-- **Deterministic perturbation theorem for the fully parameter-blind `K = 2` Prony–Hankel estimator**,
including **estimated-pole errors** and **estimated-pole Vandermonde weight errors**, with explicit
constants `(blindC0, blindCEta, blindCW)` depending only on `(wmin, wmax)` (independent of `Δ = η_2 - η_1`). -/
theorem p1_blind_prony2_moments_perturb (wmin wmax : ℝ) (hwmin : 0 < wmin) (hwle : wmin ≤ wmax)
    (w1 w2 eta1 eta2 : ℝ) (hw1lo : wmin ≤ w1) (hw1hi : w1 ≤ wmax)
    (hw2lo : wmin ≤ w2) (hw2hi : w2 ≤ wmax)
    (hη1 : 0 ≤ eta1) (hη12 : eta1 < eta2) (hη2 : eta2 ≤ 1)
    (Mhat0 Mhat1 Mhat2 Mhat3 epsM : ℝ) (heps0 : 0 ≤ epsM)
    (hm0 : |Mhat0 - (w1 + w2)| ≤ epsM)
    (hm1 : |Mhat1 - (w1 * eta1 + w2 * eta2)| ≤ epsM)
    (hm2 : |Mhat2 - (w1 * eta1 ^ 2 + w2 * eta2 ^ 2)| ≤ epsM)
    (hm3 : |Mhat3 - (w1 * eta1 ^ 3 + w2 * eta2 ^ 3)| ≤ epsM)
    (hsmall : epsM ≤ blindC0 wmin wmax * (eta2 - eta1) ^ 3) :
    let Δ := eta2 - eta1
    let est := blindPronyEstimate2Moments Mhat0 Mhat1 Mhat2 Mhat3
    (1 / 2 : ℝ) * wmin ^ 2 * Δ ^ 2 ≤ hankelDet2 Mhat0 Mhat1 Mhat2 ∧
    0 < hankelDet2 Mhat0 Mhat1 Mhat2 ∧
    Δ ^ 2 / 4 ≤ pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
    0 < pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
    Δ / 2 ≤ est.eta2 - est.eta1 ∧
    wmin / 2 ≤ est.w1 ∧
    wmin / 2 ≤ est.w2 ∧
    |est.eta1 - eta1| ≤ blindCEta wmin wmax * epsM / Δ ^ 2 ∧
    |est.eta2 - eta2| ≤ blindCEta wmin wmax * epsM / Δ ^ 2 ∧
    |est.eta1 - eta1| ≤ blindCEta wmin wmax * epsM / Δ ^ 3 ∧
    |est.eta2 - eta2| ≤ blindCEta wmin wmax * epsM / Δ ^ 3 ∧
    |est.w1 - w1| ≤ blindCW wmin wmax * epsM / Δ ^ 3 ∧
    |est.w2 - w2| ≤ blindCW wmin wmax * epsM / Δ ^ 3 ∧
    momentMap 2 (![est.eta1, est.eta2], ![est.w1, est.w2]) = ![Mhat0, Mhat1, Mhat2, Mhat3] := by
  dsimp only
  set Δ := eta2 - eta1
  have hΔ0 : 0 < Δ := sub_pos.mpr hη12
  have hΔ1 : Δ ≤ 1 := by linarith
  have hΔ2_pos : 0 < Δ ^ 2 := pow_pos hΔ0 2
  have hΔ3_pos : 0 < Δ ^ 3 := pow_pos hΔ0 3
  have hwmax : 0 < wmax := hwmin.trans_le hwle
  have hcw_pos := blindCW_pos hwmin hwle
  have hc0_le_w : blindC0 wmin wmax ≤ wmin / (2 * blindCW wmin wmax) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hdetH_lb, hdetH_pos, hdc1_bnd, hdisc_err, hdiscH_lb, hdiscH_pos⟩ :=
    blindProny2_det_and_disc_bounds wmin wmax w1 w2 eta1 eta2 Mhat0 Mhat1 Mhat2 Mhat3 epsM
      hwmin hwle hw1lo hw1hi hw2lo hw2hi hη1 hη12 hη2 heps0 hm0 hm1 hm2 hm3 hsmall
  obtain ⟨heta_gap_lb, heta1_bnd2, heta2_bnd2, heta1_bnd3, heta2_bnd3, heta1_abs, heta2_abs⟩ :=
    blindProny2_pole_bounds wmin wmax eta1 eta2 Mhat0 Mhat1 Mhat2 Mhat3 epsM
      hwmin hwle hη12 hη2 hη1 heps0 hdc1_bnd hdisc_err hdiscH_lb hsmall
  set est := blindPronyEstimate2Moments Mhat0 Mhat1 Mhat2 Mhat3
  set dM0 := Mhat0 - (w1 + w2)
  set dM1 := Mhat1 - (w1 * eta1 + w2 * eta2)
  have heta_gap_pos : 0 < est.eta2 - est.eta1 := lt_of_lt_of_le (by linarith) heta_gap_lb
  have hw1_diff_eq :
      (est.eta2 - est.eta1) * (est.w1 - w1) =
        w1 * (est.eta1 - eta1) + w2 * (est.eta2 - eta2) + est.eta2 * dM0 - dM1 := by
    change (est.eta2 - est.eta1) * ((est.eta2 * Mhat0 - Mhat1) / (est.eta2 - est.eta1) - w1) = _
    have hm0_split : Mhat0 = w1 + w2 + dM0 := by dsimp only [dM0]; ring
    have hm1_split : Mhat1 = w1 * eta1 + w2 * eta2 + dM1 := by dsimp only [dM1]; ring
    rw [mul_sub, mul_div_cancel₀ _ heta_gap_pos.ne', hm0_split, hm1_split]
    ring
  have hw2_diff_eq :
      (est.eta2 - est.eta1) * (est.w2 - w2) =
        -w1 * (est.eta1 - eta1) - w2 * (est.eta2 - eta2) + dM1 - est.eta1 * dM0 := by
    change (est.eta2 - est.eta1) * ((Mhat1 - est.eta1 * Mhat0) / (est.eta2 - est.eta1) - w2) = _
    have hm0_split : Mhat0 = w1 + w2 + dM0 := by dsimp only [dM0]; ring
    have hm1_split : Mhat1 = w1 * eta1 + w2 * eta2 + dM1 := by dsimp only [dM1]; ring
    rw [mul_sub, mul_div_cancel₀ _ heta_gap_pos.ne', hm0_split, hm1_split]
    ring
  have hΔ2_le_one : Δ ^ 2 ≤ 1 := pow_le_one₀ hΔ0.le hΔ1
  have heps_le_div2 : epsM ≤ epsM / Δ ^ 2 := by
    calc epsM = epsM * 1 := (mul_one _).symm
      _ ≤ epsM * (Δ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left
          (one_le_inv₀ hΔ2_pos |>.mpr hΔ2_le_one) heps0
      _ = epsM / Δ ^ 2 := (div_eq_mul_inv epsM (Δ ^ 2)).symm
  have hw1_bnd : |est.w1 - w1| ≤ blindCW wmin wmax * epsM / Δ ^ 3 := by
    have hnum : |w1 * (est.eta1 - eta1) + w2 * (est.eta2 - eta2) + est.eta2 * dM0 - dM1| ≤
        (2 * wmax * blindCEta wmin wmax + 3) * (epsM / Δ ^ 2) := by
      have ha : |w1 * (est.eta1 - eta1)| ≤ wmax * (blindCEta wmin wmax * epsM / Δ ^ 2) := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hwmin hw1lo)]
        exact mul_le_mul hw1hi heta1_bnd2 (abs_nonneg _) hwmax.le
      have hb : |w2 * (est.eta2 - eta2)| ≤ wmax * (blindCEta wmin wmax * epsM / Δ ^ 2) := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hwmin hw2lo)]
        exact mul_le_mul hw2hi heta2_bnd2 (abs_nonneg _) hwmax.le
      have hc : |est.eta2 * dM0| ≤ 2 * (epsM / Δ ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul heta2_abs (hm0.trans heps_le_div2) (abs_nonneg _) (by norm_num)
      have hd : |dM1| ≤ epsM / Δ ^ 2 := hm1.trans heps_le_div2
      have tri1 := abs_sub (w1 * (est.eta1 - eta1) + w2 * (est.eta2 - eta2) + est.eta2 * dM0) dM1
      have tri2 := abs_add_le (w1 * (est.eta1 - eta1) + w2 * (est.eta2 - eta2)) (est.eta2 * dM0)
      have tri3 := abs_add_le (w1 * (est.eta1 - eta1)) (w2 * (est.eta2 - eta2))
      linarith [show wmax * (blindCEta wmin wmax * epsM / Δ ^ 2) +
        wmax * (blindCEta wmin wmax * epsM / Δ ^ 2) + 2 * (epsM / Δ ^ 2) + epsM / Δ ^ 2 =
        (2 * wmax * blindCEta wmin wmax + 3) * (epsM / Δ ^ 2) by ring]
    have hprod : (est.eta2 - est.eta1) * |est.w1 - w1| ≤
        (2 * wmax * blindCEta wmin wmax + 3) * (epsM / Δ ^ 2) := by
      rw [← abs_of_pos heta_gap_pos, ← abs_mul, hw1_diff_eq]
      exact hnum
    have hdiv : |est.w1 - w1| ≤
        ((2 * wmax * blindCEta wmin wmax + 3) * (epsM / Δ ^ 2)) / (est.eta2 - est.eta1) :=
      (le_div_iff₀ heta_gap_pos).mpr (by rw [mul_comm]; exact hprod)
    have hce_pos := blindCEta_pos hwmin hwle
    calc |est.w1 - w1|
        ≤ ((2 * wmax * blindCEta wmin wmax + 3) * (epsM / Δ ^ 2)) / (Δ / 2) :=
          hdiv.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) heta_gap_lb)
      _ = blindCW wmin wmax * epsM / Δ ^ 3 := by unfold blindCW; field_simp
  have hw2_bnd : |est.w2 - w2| ≤ blindCW wmin wmax * epsM / Δ ^ 3 := by
    have hnum : |-w1 * (est.eta1 - eta1) - w2 * (est.eta2 - eta2) + dM1 - est.eta1 * dM0| ≤
        (2 * wmax * blindCEta wmin wmax + 3) * (epsM / Δ ^ 2) := by
      have ha : |-w1 * (est.eta1 - eta1)| ≤ wmax * (blindCEta wmin wmax * epsM / Δ ^ 2) := by
        rw [abs_mul, abs_neg, abs_of_pos (lt_of_lt_of_le hwmin hw1lo)]
        exact mul_le_mul hw1hi heta1_bnd2 (abs_nonneg _) hwmax.le
      have hb : |w2 * (est.eta2 - eta2)| ≤ wmax * (blindCEta wmin wmax * epsM / Δ ^ 2) := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hwmin hw2lo)]
        exact mul_le_mul hw2hi heta2_bnd2 (abs_nonneg _) hwmax.le
      have hc : |est.eta1 * dM0| ≤ 2 * (epsM / Δ ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul heta1_abs (hm0.trans heps_le_div2) (abs_nonneg _) (by norm_num)
      have hd : |dM1| ≤ epsM / Δ ^ 2 := hm1.trans heps_le_div2
      have hre : -w1 * (est.eta1 - eta1) - w2 * (est.eta2 - eta2) + dM1 - est.eta1 * dM0 =
          (-w1 * (est.eta1 - eta1) + -(w2 * (est.eta2 - eta2))) + (dM1 - est.eta1 * dM0) := by ring
      rw [hre]
      have tri1 := abs_add_le (-w1 * (est.eta1 - eta1) + -(w2 * (est.eta2 - eta2))) (dM1 - est.eta1 * dM0)
      have tri2 := abs_add_le (-w1 * (est.eta1 - eta1)) (-(w2 * (est.eta2 - eta2)))
      have tri3 := abs_sub dM1 (est.eta1 * dM0)
      rw [abs_neg] at tri2
      linarith [show wmax * (blindCEta wmin wmax * epsM / Δ ^ 2) +
        wmax * (blindCEta wmin wmax * epsM / Δ ^ 2) + 2 * (epsM / Δ ^ 2) + epsM / Δ ^ 2 =
        (2 * wmax * blindCEta wmin wmax + 3) * (epsM / Δ ^ 2) by ring]
    have hprod : (est.eta2 - est.eta1) * |est.w2 - w2| ≤
        (2 * wmax * blindCEta wmin wmax + 3) * (epsM / Δ ^ 2) := by
      rw [← abs_of_pos heta_gap_pos, ← abs_mul, hw2_diff_eq]
      exact hnum
    have hdiv : |est.w2 - w2| ≤
        ((2 * wmax * blindCEta wmin wmax + 3) * (epsM / Δ ^ 2)) / (est.eta2 - est.eta1) :=
      (le_div_iff₀ heta_gap_pos).mpr (by rw [mul_comm]; exact hprod)
    have hce_pos := blindCEta_pos hwmin hwle
    calc |est.w2 - w2|
        ≤ ((2 * wmax * blindCEta wmin wmax + 3) * (epsM / Δ ^ 2)) / (Δ / 2) :=
          hdiv.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) heta_gap_lb)
      _ = blindCW wmin wmax * epsM / Δ ^ 3 := by unfold blindCW; field_simp
  have heps_div_Δ3 : epsM / Δ ^ 3 ≤ blindC0 wmin wmax := (div_le_iff₀ hΔ3_pos).mpr hsmall
  have hcw_le_half : blindCW wmin wmax * epsM / Δ ^ 3 ≤ wmin / 2 := by
    calc blindCW wmin wmax * epsM / Δ ^ 3
        = blindCW wmin wmax * (epsM / Δ ^ 3) := by ring
      _ ≤ blindCW wmin wmax * blindC0 wmin wmax := mul_le_mul_of_nonneg_left heps_div_Δ3 hcw_pos.le
      _ ≤ blindCW wmin wmax * (wmin / (2 * blindCW wmin wmax)) :=
          mul_le_mul_of_nonneg_left hc0_le_w hcw_pos.le
      _ = wmin / 2 := by field_simp
  have hw1_pos : wmin / 2 ≤ est.w1 := by
    have := (abs_le.mp (hw1_bnd.trans hcw_le_half)).1
    linarith
  have hw2_pos : wmin / 2 ≤ est.w2 := by
    have := (abs_le.mp (hw2_bnd.trans hcw_le_half)).1
    linarith
  have hmatch := (blindPronyEstimate2Moments_solves_prony Mhat0 Mhat1 Mhat2 Mhat3
    hdetH_pos.ne' hdiscH_pos).2.2.2.2.2.2.2
  exact ⟨hdetH_lb, hdetH_pos, hdiscH_lb, hdiscH_pos, heta_gap_lb, hw1_pos, hw2_pos,
    heta1_bnd2, heta2_bnd2, heta1_bnd3, heta2_bnd3, hw1_bnd, hw2_bnd, hmatch⟩

/-- **Deterministic tap-to-estimator perturbation theorem** for the fully parameter-blind `K = 2` Prony–Hankel
estimator `blindPronyEstimate2 a κ hhat`, combining `p1_response_bound`, `p1_deconv_perturb`,
`etaMomentFromKernel_perturb`, and `p1_blind_prony2_moments_perturb`. Constants `c_tap, C_tap > 0`
depend only on `(a, κ, wmin, wmax)` and are completely independent of `Δ = η_2 - η_1`. -/
theorem p1_blind_prony2_taps_perturb (a κ : ℝ) (hκ : κ ≠ 0) (wmin wmax : ℝ)
    (hwmin : 0 < wmin) (hwle : wmin ≤ wmax) :
    ∃ c_tap > 0, ∃ C_tap > 0,
      ∀ (w1 w2 eta1 eta2 : ℝ), wmin ≤ w1 → w1 ≤ wmax → wmin ≤ w2 → w2 ≤ wmax →
      0 ≤ eta1 → eta1 < eta2 → eta2 ≤ 1 →
      ∀ (h : ℕ → ℝ), h 0 = κ →
      (∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ range (t + 1),
        (w1 * (1 - eta1) ^ j + w2 * (1 - eta2) ^ j) * h (t - j)) →
      ∀ (hhat : ℕ → ℝ) (e : ℝ), 0 ≤ e → e ≤ 1 →
      (∀ t ≤ 4, |hhat t - h t| ≤ e) →
      e ≤ c_tap * (eta2 - eta1) ^ 3 →
      let Δ := eta2 - eta1
      let k := deconv a κ hhat
      let Mhat0 := etaMomentFromKernel k 0
      let Mhat1 := etaMomentFromKernel k 1
      let Mhat2 := etaMomentFromKernel k 2
      let Mhat3 := etaMomentFromKernel k 3
      let est := blindPronyEstimate2 a κ hhat
      (1 / 2 : ℝ) * wmin ^ 2 * Δ ^ 2 ≤ hankelDet2 Mhat0 Mhat1 Mhat2 ∧
      0 < hankelDet2 Mhat0 Mhat1 Mhat2 ∧
      Δ ^ 2 / 4 ≤ pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
      0 < pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
      Δ / 2 ≤ est.eta2 - est.eta1 ∧
      wmin / 2 ≤ est.w1 ∧
      wmin / 2 ≤ est.w2 ∧
      |est.eta1 - eta1| ≤ C_tap * e / Δ ^ 3 ∧
      |est.eta2 - eta2| ≤ C_tap * e / Δ ^ 3 ∧
      |est.w1 - w1| ≤ C_tap * e / Δ ^ 3 ∧
      |est.w2 - w2| ≤ C_tap * e / Δ ^ 3 ∧
      momentMap 2 (![est.eta1, est.eta2], ![est.w1, est.w2]) = ![Mhat0, Mhat1, Mhat2, Mhat3] := by
  have hwmax : 0 < wmax := hwmin.trans_le hwle
  set A : ℝ := 2 * wmax
  have hA : 0 ≤ A := by positivity
  obtain ⟨B, hB0, hBnd⟩ := p1_response_bound a κ A hA 4
  obtain ⟨Cdec, _hCdec0, hCp⟩ := p1_deconv_perturb a κ A B hκ hA hB0 4 4
  set M_const : ℝ := 8 * (Cdec + 1)
  have hM_pos : 0 < M_const := by positivity
  have hc0_pos := blindC0_pos hwmin hwle
  have hce_pos := blindCEta_pos hwmin hwle
  have hcw_pos := blindCW_pos hwmin hwle
  set c_tap : ℝ := blindC0 wmin wmax / M_const
  set C_tap : ℝ := max (blindCEta wmin wmax) (blindCW wmin wmax) * M_const
  refine ⟨c_tap, by positivity, C_tap, by positivity, ?_⟩
  intro w1 w2 eta1 eta2 hw1lo hw1hi hw2lo hw2hi hη1 hη12 hη2 h h0 hrec hhat e he0 he1 hclose he_small
  dsimp only
  set Δ := eta2 - eta1
  have hη1_le1 : eta1 ≤ 1 := hη12.le.trans hη2
  have hη2_nn : 0 ≤ eta2 := hη1.trans hη12.le
  set kern : ℕ → ℝ := fun j => w1 * (1 - eta1) ^ j + w2 * (1 - eta2) ^ j
  have hkA : ∀ j, |kern j| ≤ A := by
    intro j
    have h1 : |1 - eta1| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : |1 - eta2| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have h1p : |(1 - eta1) ^ j| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h1
    have h2p : |(1 - eta2) ^ j| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h2
    have ha : |w1 * (1 - eta1) ^ j| ≤ wmax := by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le hwmin hw1lo)]
      calc w1 * |(1 - eta1) ^ j| ≤ wmax * 1 := mul_le_mul hw1hi h1p (abs_nonneg _) hwmax.le
        _ = wmax := mul_one _
    have hb : |w2 * (1 - eta2) ^ j| ≤ wmax := by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le hwmin hw2lo)]
      calc w2 * |(1 - eta2) ^ j| ≤ wmax * 1 := mul_le_mul hw2hi h2p (abs_nonneg _) hwmax.le
        _ = wmax := mul_one _
    calc |w1 * (1 - eta1) ^ j + w2 * (1 - eta2) ^ j|
        ≤ |w1 * (1 - eta1) ^ j| + |w2 * (1 - eta2) ^ j| := abs_add_le _ _
      _ ≤ wmax + wmax := add_le_add ha hb
      _ = A := by dsimp only [A]; ring
  have hdec_true : ∀ j, deconv a κ h j = kern j := p1_deconv_true a κ hκ kern h h0 hrec
  have hhB : ∀ t ≤ 4, |h t| ≤ B := hBnd kern h h0 hrec hkA
  have hk_trueB : ∀ t < 4, |deconv a κ h t| ≤ A := fun t _ => by rw [hdec_true]; exact hkA t
  have hk_err : ∀ j < 4, |deconv a κ hhat j - deconv a κ h j| ≤ Cdec * e :=
    fun j hj => hCp h hhat e he0 he1 hclose hhB hk_trueB j hj hj
  have hM_true : ∀ m, etaMomentFromKernel (deconv a κ h) m = w1 * eta1 ^ m + w2 * eta2 ^ m :=
    etaMomentFromKernel_true w1 w2 eta1 eta2 (deconv a κ h) hdec_true
  have hM_err : ∀ m < 4,
      |etaMomentFromKernel (deconv a κ hhat) m - (w1 * eta1 ^ m + w2 * eta2 ^ m)| ≤ 8 * Cdec * e := by
    intro m hm
    rw [← hM_true m]
    have h2m : (2 : ℝ) ^ m ≤ 8 := by
      have : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
    calc |etaMomentFromKernel (deconv a κ hhat) m - etaMomentFromKernel (deconv a κ h) m|
        ≤ 2 ^ m * (Cdec * e) := etaMomentFromKernel_perturb (deconv a κ h) (deconv a κ hhat) m
            (Cdec * e) (fun j hj => hk_err j (by omega))
      _ ≤ 8 * (Cdec * e) := mul_le_mul_of_nonneg_right h2m (by positivity)
      _ = 8 * Cdec * e := by ring
  set epsM := M_const * e
  have heps0 : 0 ≤ epsM := by positivity
  have h8_le_M : 8 * Cdec * e ≤ epsM := by
    dsimp only [epsM, M_const]
    linarith [show 8 * (Cdec + 1) * e = 8 * Cdec * e + 8 * e by ring]
  have hm0 : |etaMomentFromKernel (deconv a κ hhat) 0 - (w1 + w2)| ≤ epsM := by
    simpa using (hM_err 0 (by norm_num)).trans h8_le_M
  have hm1 : |etaMomentFromKernel (deconv a κ hhat) 1 - (w1 * eta1 + w2 * eta2)| ≤ epsM := by
    simpa using (hM_err 1 (by norm_num)).trans h8_le_M
  have hm2 : |etaMomentFromKernel (deconv a κ hhat) 2 - (w1 * eta1 ^ 2 + w2 * eta2 ^ 2)| ≤ epsM := by
    simpa using (hM_err 2 (by norm_num)).trans h8_le_M
  have hm3 : |etaMomentFromKernel (deconv a κ hhat) 3 - (w1 * eta1 ^ 3 + w2 * eta2 ^ 3)| ≤ epsM := by
    simpa using (hM_err 3 (by norm_num)).trans h8_le_M
  have hsmall : epsM ≤ blindC0 wmin wmax * Δ ^ 3 := by
    calc epsM = M_const * e := rfl
      _ ≤ M_const * (c_tap * Δ ^ 3) := mul_le_mul_of_nonneg_left he_small hM_pos.le
      _ = blindC0 wmin wmax * Δ ^ 3 := by dsimp only [c_tap]; field_simp
  have hres := p1_blind_prony2_moments_perturb wmin wmax hwmin hwle w1 w2 eta1 eta2
    hw1lo hw1hi hw2lo hw2hi hη1 hη12 hη2
    (etaMomentFromKernel (deconv a κ hhat) 0)
    (etaMomentFromKernel (deconv a κ hhat) 1)
    (etaMomentFromKernel (deconv a κ hhat) 2)
    (etaMomentFromKernel (deconv a κ hhat) 3)
    epsM heps0 hm0 hm1 hm2 hm3 hsmall
  have hΔ3_pos : 0 < Δ ^ 3 := pow_pos (sub_pos.mpr hη12) 3
  have hCeta_le : blindCEta wmin wmax * epsM / Δ ^ 3 ≤ C_tap * e / Δ ^ 3 := by
    have hmul : blindCEta wmin wmax * epsM ≤ C_tap * e := by
      dsimp only [C_tap, epsM]
      calc blindCEta wmin wmax * (M_const * e)
          = (blindCEta wmin wmax * M_const) * e := by ring
        _ ≤ (max (blindCEta wmin wmax) (blindCW wmin wmax) * M_const) * e := by
            gcongr; exact le_max_left _ _
    exact div_le_div_of_nonneg_right hmul hΔ3_pos.le
  have hCW_le : blindCW wmin wmax * epsM / Δ ^ 3 ≤ C_tap * e / Δ ^ 3 := by
    have hmul : blindCW wmin wmax * epsM ≤ C_tap * e := by
      dsimp only [C_tap, epsM]
      calc blindCW wmin wmax * (M_const * e)
          = (blindCW wmin wmax * M_const) * e := by ring
        _ ≤ (max (blindCEta wmin wmax) (blindCW wmin wmax) * M_const) * e := by
            gcongr; exact le_max_right _ _
    exact div_le_div_of_nonneg_right hmul hΔ3_pos.le
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, _, h10, h11, h12, h13, h14⟩ := hres
  exact ⟨h1, h2, h3, h4, h5, h6, h7,
    h10.trans hCeta_le, h11.trans hCeta_le, h12.trans hCW_le, h13.trans hCW_le, h14⟩

/-! ### End-to-End Finite-Sample Parameter-Blind Probability Guarantee (`N = Ω(Δ^{-6} log(16/β))`) -/

/-- **Workstream S21 (`thm:ia_minimax_lecam`): Uniform finite-sample parameter-blind `K = 2` Prony upper bound.**
There exist class constants `c_blind, C_blind > 0`, depending only on `(a, κ, wmin, wmax)` (not on
`Δ = η_2 - η_1`, `N`, `v`, or `β`), such that for every separated two-cohort economy with
`w_1, w_2 ∈ [wmin, wmax]` and `0 ≤ η_1 < η_2 ≤ 1`, every `N` i.i.d. resets with sub-Gaussian noise of
variance proxy `v`, and every `β ∈ (0, 1)`:
whenever `√v / √N * (Δ ^ 3)⁻¹ ≤ c_blind / √(log(16 / β))`, with probability at least `1 - β`, the
completely parameter-blind estimator `blindPronyEstimate2 a κ hhat` succeeds (positive Hankel determinant,
positive discriminant, real roots separated by `≥ Δ / 2`, positive weights `≥ wmin / 2`, matching all four
moments) and uniformly recovers **both estimated poles** `(η̂_1, η̂_2)` and **estimated-pole Vandermonde
weights** `(ŵ_1, ŵ_2)` within `C_blind √(log(16/β)) √v N^{-1/2} Δ^{-3}`. -/
theorem p1_s21_blind_prony_upper_bound (a κ : ℝ) (hκ : κ ≠ 0) (wmin wmax : ℝ)
    (hwmin : 0 < wmin) (hwle : wmin ≤ wmax) :
    ∃ c_blind > 0, ∃ C_blind > 0,
      ∀ (w1 w2 eta1 eta2 : ℝ), wmin ≤ w1 → w1 ≤ wmax → wmin ≤ w2 → w2 ≤ wmax →
      0 ≤ eta1 → eta1 < eta2 → eta2 ≤ 1 →
      ∀ (h : ℕ → ℝ), h 0 = κ →
      (∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ range (t + 1),
        (w1 * (1 - eta1) ^ j + w2 * (1 - eta2) ^ j) * h (t - j)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {N : ℕ}, 0 < N → ∀ (ξ : Fin N → ℕ → Ω → ℝ) (v : ℝ≥0), 0 < v →
        (∀ t, iIndepFun (fun n => ξ n t) P) → (∀ n t, HasSubgaussianMGF (ξ n t) v P) →
        ∀ β : ℝ, 0 < β → β < 1 →
        Real.sqrt v / Real.sqrt N * ((eta2 - eta1) ^ 3)⁻¹ ≤ c_blind / Real.sqrt (Real.log (16 / β)) →
        let Δ := eta2 - eta1
        let εN := Real.sqrt v / Real.sqrt N * (Δ ^ 3)⁻¹
        let lam := Real.sqrt (Real.log (16 / β))
        let good : Ω → Prop := fun ω' =>
          let hhat := observedTaps κ h (fun t => (∑ n, ξ n t ω') / N)
          let k := deconv a κ hhat
          let Mhat0 := etaMomentFromKernel k 0
          let Mhat1 := etaMomentFromKernel k 1
          let Mhat2 := etaMomentFromKernel k 2
          let Mhat3 := etaMomentFromKernel k 3
          let est := blindPronyEstimate2 a κ hhat
          (1 / 2 : ℝ) * wmin ^ 2 * Δ ^ 2 ≤ hankelDet2 Mhat0 Mhat1 Mhat2 ∧
          0 < hankelDet2 Mhat0 Mhat1 Mhat2 ∧
          Δ ^ 2 / 4 ≤ pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
          0 < pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
          Δ / 2 ≤ est.eta2 - est.eta1 ∧
          wmin / 2 ≤ est.w1 ∧
          wmin / 2 ≤ est.w2 ∧
          |est.eta1 - eta1| ≤ C_blind * lam * εN ∧
          |est.eta2 - eta2| ≤ C_blind * lam * εN ∧
          |est.w1 - w1| ≤ C_blind * lam * εN ∧
          |est.w2 - w2| ≤ C_blind * lam * εN ∧
          momentMap 2 (![est.eta1, est.eta2], ![est.w1, est.w2]) = ![Mhat0, Mhat1, Mhat2, Mhat3]
        P.real {ω' | ¬ good ω'} ≤ β ∧ 1 - β ≤ P.real {ω' | good ω'} := by
  obtain ⟨c_tap, hc_tap, C_tap, hC_tap, hdet⟩ :=
    p1_blind_prony2_taps_perturb a κ hκ wmin wmax hwmin hwle
  set c_blind : ℝ := min (c_tap / Real.sqrt 2) (1 / Real.sqrt 2)
  set C_blind : ℝ := C_tap * Real.sqrt 2
  refine ⟨c_blind, by positivity, C_blind, by positivity, ?_⟩
  intro w1 w2 eta1 eta2 hw1lo hw1hi hw2lo hw2hi hη1 hη12 hη2 h h0 hrec
    Ω _ P _ N hN ξ v hv hind hsub β hβ hβ1 hεN
  dsimp only
  set Δ := eta2 - eta1
  have hΔ0 : 0 < Δ := sub_pos.mpr hη12
  have hΔ1 : Δ ≤ 1 := by linarith
  have hΔ3_pos : 0 < Δ ^ 3 := pow_pos hΔ0 3
  have hΔ3_le1 : Δ ^ 3 ≤ 1 := pow_le_one₀ hΔ0.le hΔ1
  set lg8 := Real.log (4 * (2 : ℕ) / β)
  set lg16 := Real.log (16 / β)
  have h8_gt1 : (1 : ℝ) < 4 * (2 : ℕ) / β := by
    rw [lt_div_iff₀ hβ]; norm_num; linarith
  have hlg8_pos : 0 < lg8 := Real.log_pos h8_gt1
  have hlg8_le_lg16 : lg8 ≤ lg16 := by
    apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_right (by norm_num) hβ.le
  set lam := Real.sqrt lg16
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr (lt_of_lt_of_le hlg8_pos hlg8_le_lg16)
  have hsqrt_lg_le : Real.sqrt lg8 ≤ lam := Real.sqrt_le_sqrt hlg8_le_lg16
  set εN := Real.sqrt v / Real.sqrt N * (Δ ^ 3)⁻¹
  set e := Real.sqrt 2 * Real.sqrt lg8 * Real.sqrt v / Real.sqrt N
  have he0 : 0 ≤ e := by positivity
  have hlame : lam * εN ≤ c_blind := by
    rw [le_div_iff₀ hlam0] at hεN
    linarith
  have he_le_lam : e ≤ Real.sqrt 2 * (lam * εN) * Δ ^ 3 := by
    have hmul : Real.sqrt 2 * lam * (Real.sqrt v / Real.sqrt N) =
        Real.sqrt 2 * (lam * εN) * Δ ^ 3 := by
      dsimp only [εN]
      field_simp [hΔ3_pos.ne']
    calc e = Real.sqrt 2 * Real.sqrt lg8 * (Real.sqrt v / Real.sqrt N) := by
          dsimp only [e]; ring
      _ ≤ Real.sqrt 2 * lam * (Real.sqrt v / Real.sqrt N) := by
          gcongr
      _ = Real.sqrt 2 * (lam * εN) * Δ ^ 3 := hmul
  have he1 : e ≤ 1 := by
    have hs2 : 0 < Real.sqrt 2 := by positivity
    calc e ≤ Real.sqrt 2 * (lam * εN) * Δ ^ 3 := he_le_lam
      _ ≤ Real.sqrt 2 * (1 / Real.sqrt 2) * 1 := by
          gcongr
          exact hlame.trans (min_le_right _ _)
      _ = 1 := by field_simp
  have he_small : e ≤ c_tap * Δ ^ 3 := by
    calc e ≤ Real.sqrt 2 * (lam * εN) * Δ ^ 3 := he_le_lam
      _ ≤ Real.sqrt 2 * (c_tap / Real.sqrt 2) * Δ ^ 3 := by
          gcongr
          exact hlame.trans (min_le_left _ _)
      _ = c_tap * Δ ^ 3 := by field_simp
  set badSet : Set Ω := {ω' | ∃ t ∈ Icc 1 (2 * (2 : ℕ)), e ≤ |(∑ n, ξ n t ω') / N|}
  have hbad_prob : P.real badSet ≤ β :=
    p1_noise_union P hN ξ v hv hind hsub (by norm_num : 1 ≤ 2) hβ hβ1
  have hbad_null : NullMeasurableSet badSet P := by
    have hterm : ∀ t ∈ Icc 1 (2 * (2 : ℕ)),
        NullMeasurableSet {ω' | e ≤ |(∑ n, ξ n t ω') / N|} P := by
      intro t _
      have hae_sum : AEStronglyMeasurable (fun ω' => ∑ n, ξ n t ω') P :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ (fun n _ => (hsub n t).aestronglyMeasurable)
      have hae_abs : AEStronglyMeasurable (fun ω' => |(∑ n, ξ n t ω') / N|) P :=
        continuous_abs.comp_aestronglyMeasurable
          (AEStronglyMeasurable.div₀ hae_sum aestronglyMeasurable_const)
      exact aestronglyMeasurable_const.nullMeasurableSet_le hae_abs
    have hEq : badSet = ⋃ t ∈ Icc 1 (2 * (2 : ℕ)), {ω' | e ≤ |(∑ n, ξ n t ω') / N|} := by
      ext ω'; simp [badSet]
    rw [hEq]
    exact NullMeasurableSet.biUnion (Finset.countable_toSet _) hterm
  set good : Ω → Prop := fun ω' =>
    let hhat := observedTaps κ h (fun t => (∑ n, ξ n t ω') / N)
    let k := deconv a κ hhat
    let Mhat0 := etaMomentFromKernel k 0
    let Mhat1 := etaMomentFromKernel k 1
    let Mhat2 := etaMomentFromKernel k 2
    let Mhat3 := etaMomentFromKernel k 3
    let est := blindPronyEstimate2 a κ hhat
    (1 / 2 : ℝ) * wmin ^ 2 * Δ ^ 2 ≤ hankelDet2 Mhat0 Mhat1 Mhat2 ∧
    0 < hankelDet2 Mhat0 Mhat1 Mhat2 ∧
    Δ ^ 2 / 4 ≤ pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
    0 < pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
    Δ / 2 ≤ est.eta2 - est.eta1 ∧
    wmin / 2 ≤ est.w1 ∧
    wmin / 2 ≤ est.w2 ∧
    |est.eta1 - eta1| ≤ C_blind * lam * εN ∧
    |est.eta2 - eta2| ≤ C_blind * lam * εN ∧
    |est.w1 - w1| ≤ C_blind * lam * εN ∧
    |est.w2 - w2| ≤ C_blind * lam * εN ∧
    momentMap 2 (![est.eta1, est.eta2], ![est.w1, est.w2]) = ![Mhat0, Mhat1, Mhat2, Mhat3]
  have hcomp_sub : badSetᶜ ⊆ {ω' | good ω'} := by
    intro ω' hgood
    simp only [Set.mem_compl_iff, badSet, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hgood
    have hclose : ∀ t ≤ 4,
        |observedTaps κ h (fun t => (∑ n, ξ n t ω') / N) t - h t| ≤ e := by
      intro t ht
      unfold observedTaps
      split_ifs with h0t
      · subst h0t; rw [h0, sub_self, abs_zero]; exact he0
      · rw [add_sub_cancel_left]
        exact (hgood t (mem_Icc.mpr ⟨by omega, by omega⟩)).le
    have hres := hdet w1 w2 eta1 eta2 hw1lo hw1hi hw2lo hw2hi hη1 hη12 hη2
      h h0 hrec _ e he0 he1 hclose he_small
    have hCerr : C_tap * e / Δ ^ 3 ≤ C_blind * lam * εN := by
      have h1 : C_tap * e ≤ C_tap * (Real.sqrt 2 * (lam * εN) * Δ ^ 3) :=
        mul_le_mul_of_nonneg_left he_le_lam hC_tap.le
      calc C_tap * e / Δ ^ 3
          ≤ (C_tap * (Real.sqrt 2 * (lam * εN) * Δ ^ 3)) / Δ ^ 3 :=
            div_le_div_of_nonneg_right h1 hΔ3_pos.le
        _ = C_blind * lam * εN := by
            dsimp only [C_blind]
            field_simp [hΔ3_pos.ne']
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := hres
    exact ⟨g1, g2, g3, g4, g5, g6, g7,
      g8.trans hCerr, g9.trans hCerr, g10.trans hCerr, g11.trans hCerr, g12⟩
  have hnot_sub : {ω' | ¬ good ω'} ⊆ badSet := by
    intro ω' hneg
    by_contra hnb
    exact hneg (hcomp_sub hnb)
  refine ⟨(measureReal_mono hnot_sub).trans hbad_prob, ?_⟩
  have hgood_lb : 1 - P.real badSet ≤ P.real {ω' | good ω'} := by
    rw [← probReal_compl_eq_one_sub₀ hbad_null]
    exact measureReal_mono hcomp_sub
  linarith

/-- **Explicit `N ≥ C_sample * v * log(16/β) * Δ^{-6}` sample-complexity corollary** of
`p1_s21_blind_prony_upper_bound`. -/
theorem p1_s21_blind_prony_sample_complexity (a κ : ℝ) (hκ : κ ≠ 0) (wmin wmax : ℝ)
    (hwmin : 0 < wmin) (hwle : wmin ≤ wmax) :
    ∃ C_sample > 0, ∃ C_blind > 0,
      ∀ (w1 w2 eta1 eta2 : ℝ), wmin ≤ w1 → w1 ≤ wmax → wmin ≤ w2 → w2 ≤ wmax →
      0 ≤ eta1 → eta1 < eta2 → eta2 ≤ 1 →
      ∀ (h : ℕ → ℝ), h 0 = κ →
      (∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ range (t + 1),
        (w1 * (1 - eta1) ^ j + w2 * (1 - eta2) ^ j) * h (t - j)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {N : ℕ}, 0 < N → ∀ (ξ : Fin N → ℕ → Ω → ℝ) (v : ℝ≥0), 0 < v →
        (∀ t, iIndepFun (fun n => ξ n t) P) → (∀ n t, HasSubgaussianMGF (ξ n t) v P) →
        ∀ β : ℝ, 0 < β → β < 1 →
        C_sample * (v : ℝ) * Real.log (16 / β) * ((eta2 - eta1) ^ 6)⁻¹ ≤ (N : ℝ) →
        let Δ := eta2 - eta1
        let εN := Real.sqrt v / Real.sqrt N * (Δ ^ 3)⁻¹
        let lam := Real.sqrt (Real.log (16 / β))
        let good : Ω → Prop := fun ω' =>
          let hhat := observedTaps κ h (fun t => (∑ n, ξ n t ω') / N)
          let k := deconv a κ hhat
          let Mhat0 := etaMomentFromKernel k 0
          let Mhat1 := etaMomentFromKernel k 1
          let Mhat2 := etaMomentFromKernel k 2
          let Mhat3 := etaMomentFromKernel k 3
          let est := blindPronyEstimate2 a κ hhat
          (1 / 2 : ℝ) * wmin ^ 2 * Δ ^ 2 ≤ hankelDet2 Mhat0 Mhat1 Mhat2 ∧
          0 < hankelDet2 Mhat0 Mhat1 Mhat2 ∧
          Δ ^ 2 / 4 ≤ pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
          0 < pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
          Δ / 2 ≤ est.eta2 - est.eta1 ∧
          wmin / 2 ≤ est.w1 ∧
          wmin / 2 ≤ est.w2 ∧
          |est.eta1 - eta1| ≤ C_blind * lam * εN ∧
          |est.eta2 - eta2| ≤ C_blind * lam * εN ∧
          |est.w1 - w1| ≤ C_blind * lam * εN ∧
          |est.w2 - w2| ≤ C_blind * lam * εN ∧
          momentMap 2 (![est.eta1, est.eta2], ![est.w1, est.w2]) = ![Mhat0, Mhat1, Mhat2, Mhat3]
        P.real {ω' | ¬ good ω'} ≤ β ∧ 1 - β ≤ P.real {ω' | good ω'} := by
  obtain ⟨c_blind, hc_blind, C_blind, hC_blind, hmain⟩ :=
    p1_s21_blind_prony_upper_bound a κ hκ wmin wmax hwmin hwle
  refine ⟨(c_blind ^ 2)⁻¹, by positivity, C_blind, hC_blind, ?_⟩
  intro w1 w2 eta1 eta2 hw1lo hw1hi hw2lo hw2hi hη1 hη12 hη2 h h0 hrec
    Ω _ P _ N hN ξ v hv hind hsub β hβ hβ1 hN_req
  dsimp only
  set Δ := eta2 - eta1
  have hΔ0 : 0 < Δ := sub_pos.mpr hη12
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hlg_pos : 0 < Real.log (16 / β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
  have hlam_pos : 0 < Real.sqrt (Real.log (16 / β)) := Real.sqrt_pos.mpr hlg_pos
  have hεN_le : Real.sqrt v / Real.sqrt N * (Δ ^ 3)⁻¹ ≤ c_blind / Real.sqrt (Real.log (16 / β)) := by
    rw [le_div_iff₀ hlam_pos]
    have hsq_le : (Real.sqrt v / Real.sqrt N * (Δ ^ 3)⁻¹ * Real.sqrt (Real.log (16 / β))) ^ 2 ≤
        c_blind ^ 2 := by
      have hlhs : (Real.sqrt v / Real.sqrt N * (Δ ^ 3)⁻¹ * Real.sqrt (Real.log (16 / β))) ^ 2 =
          (v : ℝ) * Real.log (16 / β) * (Δ ^ 6)⁻¹ / (N : ℝ) := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hvpos.le, Real.sq_sqrt hNpos.le,
          Real.sq_sqrt hlg_pos.le]
        field_simp [hΔ0.ne', hNpos.ne']
      rw [hlhs, div_le_iff₀ hNpos]
      have hmul := mul_le_mul_of_nonneg_left hN_req (sq_pos_of_pos hc_blind).le
      calc (v : ℝ) * Real.log (16 / β) * (Δ ^ 6)⁻¹
          = c_blind ^ 2 * ((c_blind ^ 2)⁻¹ * (v : ℝ) * Real.log (16 / β) * (Δ ^ 6)⁻¹) := by
            field_simp [hc_blind.ne']
        _ ≤ c_blind ^ 2 * (N : ℝ) := hmul
    exact le_of_sq_le_sq hsq_le hc_blind.le
  exact hmain w1 w2 eta1 eta2 hw1lo hw1hi hw2lo hw2hi hη1 hη12 hη2 h h0 hrec
    P hN ξ v hv hind hsub β hβ hβ1 hεN_le

/-- **Gaussian cohort specialization**: for `actualCohortImpulse a κ q rate` with independent centered
Gaussian noise of variance `v`, `p1_gaussian_hasSubgaussianMGF` yields the full `N = Ω(Δ^{-6} log(16/β))`
parameter-blind recovery guarantee. -/
theorem p1_s21_blind_prony_gaussian_cohort_model (a κ : ℝ) (hκ : κ ≠ 0) (wmin wmax : ℝ)
    (hwmin : 0 < wmin) (hwle : wmin ≤ wmax) :
    ∃ c_blind > 0, ∃ C_blind > 0,
      ∀ (q rate : Fin 2 → ℝ),
      wmin ≤ q 0 * rate 0 → q 0 * rate 0 ≤ wmax →
      wmin ≤ q 1 * rate 1 → q 1 * rate 1 ≤ wmax →
      0 ≤ rate 0 → rate 0 < rate 1 → rate 1 ≤ 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {N : ℕ}, 0 < N → ∀ (ξ : Fin N → ℕ → Ω → ℝ) (v : ℝ≥0), 0 < v →
        (∀ t, iIndepFun (fun n => ξ n t) P) →
        (∀ n t, AEMeasurable (ξ n t) P) →
        (∀ n t, Measure.map (ξ n t) P = gaussianReal 0 v) →
        ∀ β : ℝ, 0 < β → β < 1 →
        Real.sqrt v / Real.sqrt N * ((rate 1 - rate 0) ^ 3)⁻¹ ≤ c_blind / Real.sqrt (Real.log (16 / β)) →
        let Δ := rate 1 - rate 0
        let εN := Real.sqrt v / Real.sqrt N * (Δ ^ 3)⁻¹
        let lam := Real.sqrt (Real.log (16 / β))
        let h := actualCohortImpulse a κ q rate
        let good : Ω → Prop := fun ω' =>
          let hhat := observedTaps κ h (fun t => (∑ n, ξ n t ω') / N)
          let est := blindPronyEstimate2 a κ hhat
          Δ / 2 ≤ est.eta2 - est.eta1 ∧
          wmin / 2 ≤ est.w1 ∧
          wmin / 2 ≤ est.w2 ∧
          |est.eta1 - rate 0| ≤ C_blind * lam * εN ∧
          |est.eta2 - rate 1| ≤ C_blind * lam * εN ∧
          |est.w1 - q 0 * rate 0| ≤ C_blind * lam * εN ∧
          |est.w2 - q 1 * rate 1| ≤ C_blind * lam * εN
        P.real {ω' | ¬ good ω'} ≤ β ∧ 1 - β ≤ P.real {ω' | good ω'} := by
  obtain ⟨c_blind, hc_blind, C_blind, hC_blind, hmain⟩ :=
    p1_s21_blind_prony_upper_bound a κ hκ wmin wmax hwmin hwle
  refine ⟨c_blind, hc_blind, C_blind, hC_blind, ?_⟩
  intro q rate hq0lo hq0hi hq1lo hq1hi hr0 hr01 hr1
    Ω _ P _ N hN ξ v hv hind hmeas hlaw β hβ hβ1 hεN
  dsimp only
  have hsub : ∀ n t, HasSubgaussianMGF (ξ n t) v P := fun n t =>
    (HasSubgaussianMGF.id_map_iff (hmeas n t)).mp
      ((hlaw n t).symm ▸ p1_gaussian_hasSubgaussianMGF v)
  have hrec : ∀ t, actualCohortImpulse a κ q rate (t + 1) =
      a * actualCohortImpulse a κ q rate t + κ * ∑ j ∈ range (t + 1),
        (q 0 * rate 0 * (1 - rate 0) ^ j + q 1 * rate 1 * (1 - rate 1) ^ j) *
          actualCohortImpulse a κ q rate (t - j) := by
    intro t
    rw [p1_impulse_closed_loop_recursion]
    congr 2
    refine sum_congr rfl (fun j _ => ?_)
    simp [cohortKernel, Fin.sum_univ_two, mul_assoc]
  obtain ⟨hbad, hgood⟩ := hmain (q 0 * rate 0) (q 1 * rate 1) (rate 0) (rate 1)
    hq0lo hq0hi hq1lo hq1hi hr0 hr01 hr1 (actualCohortImpulse a κ q rate)
    (p1_impulse_zero a κ q rate) hrec P hN ξ v hv hind hsub β hβ hβ1 hεN
  set Δ := rate 1 - rate 0
  set εN := Real.sqrt v / Real.sqrt N * (Δ ^ 3)⁻¹
  set lam := Real.sqrt (Real.log (16 / β))
  have hsub_good :
      {ω' |
        let hhat := observedTaps κ (actualCohortImpulse a κ q rate) (fun t => (∑ n, ξ n t ω') / N)
        let k := deconv a κ hhat
        let Mhat0 := etaMomentFromKernel k 0
        let Mhat1 := etaMomentFromKernel k 1
        let Mhat2 := etaMomentFromKernel k 2
        let Mhat3 := etaMomentFromKernel k 3
        let est := blindPronyEstimate2 a κ hhat
        (1 / 2 : ℝ) * wmin ^ 2 * Δ ^ 2 ≤ hankelDet2 Mhat0 Mhat1 Mhat2 ∧
        0 < hankelDet2 Mhat0 Mhat1 Mhat2 ∧
        Δ ^ 2 / 4 ≤ pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
        0 < pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
        Δ / 2 ≤ est.eta2 - est.eta1 ∧
        wmin / 2 ≤ est.w1 ∧
        wmin / 2 ≤ est.w2 ∧
        |est.eta1 - rate 0| ≤ C_blind * lam * εN ∧
        |est.eta2 - rate 1| ≤ C_blind * lam * εN ∧
        |est.w1 - q 0 * rate 0| ≤ C_blind * lam * εN ∧
        |est.w2 - q 1 * rate 1| ≤ C_blind * lam * εN ∧
        momentMap 2 (![est.eta1, est.eta2], ![est.w1, est.w2]) = ![Mhat0, Mhat1, Mhat2, Mhat3]} ⊆
      {ω' |
        let hhat := observedTaps κ (actualCohortImpulse a κ q rate) (fun t => (∑ n, ξ n t ω') / N)
        let est := blindPronyEstimate2 a κ hhat
        Δ / 2 ≤ est.eta2 - est.eta1 ∧
        wmin / 2 ≤ est.w1 ∧
        wmin / 2 ≤ est.w2 ∧
        |est.eta1 - rate 0| ≤ C_blind * lam * εN ∧
        |est.eta2 - rate 1| ≤ C_blind * lam * εN ∧
        |est.w1 - q 0 * rate 0| ≤ C_blind * lam * εN ∧
        |est.w2 - q 1 * rate 1| ≤ C_blind * lam * εN} := by
    intro ω' hω'
    exact ⟨hω'.2.2.2.2.1, hω'.2.2.2.2.2.1, hω'.2.2.2.2.2.2.1,
      hω'.2.2.2.2.2.2.2.1, hω'.2.2.2.2.2.2.2.2.1, hω'.2.2.2.2.2.2.2.2.2.1,
      hω'.2.2.2.2.2.2.2.2.2.2.1⟩
  have hsub_bad :
      {ω' | ¬ (
        let hhat := observedTaps κ (actualCohortImpulse a κ q rate) (fun t => (∑ n, ξ n t ω') / N)
        let est := blindPronyEstimate2 a κ hhat
        Δ / 2 ≤ est.eta2 - est.eta1 ∧
        wmin / 2 ≤ est.w1 ∧
        wmin / 2 ≤ est.w2 ∧
        |est.eta1 - rate 0| ≤ C_blind * lam * εN ∧
        |est.eta2 - rate 1| ≤ C_blind * lam * εN ∧
        |est.w1 - q 0 * rate 0| ≤ C_blind * lam * εN ∧
        |est.w2 - q 1 * rate 1| ≤ C_blind * lam * εN)} ⊆
      {ω' | ¬ (
        let hhat := observedTaps κ (actualCohortImpulse a κ q rate) (fun t => (∑ n, ξ n t ω') / N)
        let k := deconv a κ hhat
        let Mhat0 := etaMomentFromKernel k 0
        let Mhat1 := etaMomentFromKernel k 1
        let Mhat2 := etaMomentFromKernel k 2
        let Mhat3 := etaMomentFromKernel k 3
        let est := blindPronyEstimate2 a κ hhat
        (1 / 2 : ℝ) * wmin ^ 2 * Δ ^ 2 ≤ hankelDet2 Mhat0 Mhat1 Mhat2 ∧
        0 < hankelDet2 Mhat0 Mhat1 Mhat2 ∧
        Δ ^ 2 / 4 ≤ pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
        0 < pronyDisc2 Mhat0 Mhat1 Mhat2 Mhat3 ∧
        Δ / 2 ≤ est.eta2 - est.eta1 ∧
        wmin / 2 ≤ est.w1 ∧
        wmin / 2 ≤ est.w2 ∧
        |est.eta1 - rate 0| ≤ C_blind * lam * εN ∧
        |est.eta2 - rate 1| ≤ C_blind * lam * εN ∧
        |est.w1 - q 0 * rate 0| ≤ C_blind * lam * εN ∧
        |est.w2 - q 1 * rate 1| ≤ C_blind * lam * εN ∧
        momentMap 2 (![est.eta1, est.eta2], ![est.w1, est.w2]) = ![Mhat0, Mhat1, Mhat2, Mhat3])} :=
    fun _ hneg hfull => hneg (hsub_good hfull)
  exact ⟨(measureReal_mono hsub_bad).trans hbad, hgood.trans (measureReal_mono hsub_good)⟩

/-! ### General-`K` Parameter-Blind Fixed-Class Companion Theorem (`rc = 0`, `Δ_scale = 1`) -/

/-- At unit centring/scaling (`rc = 0`, `Δ_scale = 1`), `pronyMomentEstimate` is completely parameter-blind
and equals the raw deconvolved kernel values `deconv a κ hhat`. -/
theorem pronyMomentEstimate_unit_scale (K : ℕ) (a κ : ℝ) (hhat : ℕ → ℝ) :
    pronyMomentEstimate K a κ 0 1 hhat = fun m : Fin (2 * K) => deconv a κ hhat (m : ℕ) := by
  funext m
  unfold pronyMomentEstimate
  rw [one_pow, inv_one, one_mul, sum_eq_single (m : ℕ)]
  · simp
  · intro j hj hne
    have hjle : j < (m : ℕ) := by
      have := mem_range.mp hj
      omega
    have hsub_ne : (m : ℕ) - j ≠ 0 := by omega
    rw [neg_zero, zero_pow hsub_ne]
    ring
  · intro hnot
    exact absurd (mem_range.mpr (Nat.lt_succ_self _)) hnot

/-- **General-`K` parameter-blind fixed-class companion theorem (`rc = 0`, `Δ_scale = 1`)**, specializing
`p1_thm_prony_upper_bound` to the parameter-blind deconvolved moment vector `fun m => deconv a κ hhat m`
on any compact `γ`-separated node class `S ⊆ [-1, 1]^K` and certifying Prony's polynomial root recovery
via `p1_prony_polynomial`. -/
theorem blind_prony_general_K_at_unit_scale {K : ℕ} (hK : 1 ≤ K) (a κ : ℝ) (hκ : κ ≠ 0)
    (S : Set (Fin K → ℝ)) (hS : IsCompact S) (γ : ℝ) (hγ : 0 < γ)
    (hSsep : ∀ s ∈ S, ∀ i j, i < j → γ ≤ s j - s i) (hSbox : ∀ s ∈ S, ∀ i, |s i| ≤ 1)
    (ωmin ωmax : ℝ) (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax) :
    ∃ c₀ > 0, ∃ Cst > 0,
      ∀ s ∈ S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc ωmin ωmax) →
      ∀ h : ℕ → ℝ, h 0 = κ →
      (∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ range (t + 1), (∑ i, ω i * s i ^ j) * h (t - j)) →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        {N : ℕ}, 0 < N → ∀ (ξ : Fin N → ℕ → Ω → ℝ) (v : ℝ≥0), 0 < v →
        (∀ t, iIndepFun (fun n => ξ n t) P) → (∀ n t, HasSubgaussianMGF (ξ n t) v P) →
        ∀ β : ℝ, 0 < β → β < 1 →
        Real.sqrt v / Real.sqrt N ≤ c₀ / Real.sqrt (Real.log (4 * K / β)) →
        P.real {ω' | ¬ (
          let k_hat : Fin (2 * K) → ℝ := fun m =>
            deconv a κ (observedTaps κ h (fun t => (∑ n, ξ n t ω') / N)) (m : ℕ)
          (∃ x : PronyParam K, StrictMono x.1 ∧ (∀ i, x.2 i ≠ 0) ∧ momentMap K x = k_hat) ∧
          ∀ x : PronyParam K, StrictMono x.1 → (∀ i, x.2 i ≠ 0) → momentMap K x = k_hat →
            (∀ i, |x.2 i - ω i| ≤ Cst * Real.sqrt (Real.log (4 * K / β)) * (Real.sqrt v / Real.sqrt N)) ∧
            (∀ c : Fin K → ℝ, (pronyHankel k_hat).mulVec c = pronyRhs k_hat →
              ∀ z : ℝ, (pronyPoly c).eval z = 0 ↔ ∃ i, x.1 i = z))} ≤ β := by
  obtain ⟨c₀, hc₀, Cst, hCst, hbound⟩ :=
    p1_thm_prony_upper_bound hK a κ hκ S hS γ hγ hSsep hSbox ωmin ωmax hωmin hωle 0 (by norm_num)
  refine ⟨c₀, hc₀, Cst, hCst, ?_⟩
  intro s hs ω hω h h0 hrec Ω _ P _ N hN ξ v hv hind hsub β hβ hβ1 hrate
  have hrec' : ∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ range (t + 1),
      (∑ i, ω i * (0 + 1 * s i) ^ j) * h (t - j) := by
    intro t
    simpa [zero_add, one_mul] using hrec t
  have hrate' : Real.sqrt v / Real.sqrt N * ((1 : ℝ) ^ (2 * K - 1))⁻¹ ≤
      c₀ / Real.sqrt (Real.log (4 * K / β)) := by
    simpa [one_pow, inv_one, mul_one] using hrate
  have hprob := hbound 1 zero_lt_one (by norm_num) s hs ω hω h h0 hrec' P hN ξ v hv hind hsub
    β hβ hβ1 hrate'
  refine (measureReal_mono ?_).trans hprob
  intro ω' hneg hgood
  apply hneg
  simp only at hgood ⊢
  set hhat := observedTaps κ h (fun t => (∑ n, ξ n t ω') / N)
  have hest_eq : pronyMomentEstimate K a κ 0 1 hhat = fun m : Fin (2 * K) => deconv a κ hhat (m : ℕ) :=
    pronyMomentEstimate_unit_scale K a κ hhat
  obtain ⟨hex, huniq⟩ := hgood
  rw [hest_eq] at hex huniq
  refine ⟨hex, fun x hxm hxw hxf => ⟨fun i => ?_, fun c hc z => ?_⟩⟩
  · simpa [one_pow, inv_one, mul_one] using huniq x hxm hxw hxf i
  · rw [← hxf] at hc
    exact (p1_prony_polynomial x hxm.injective hxw c hc).2 z

end CurrentMM
