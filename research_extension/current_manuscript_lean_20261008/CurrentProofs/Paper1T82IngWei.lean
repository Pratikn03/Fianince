import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Paper 1, Technical Appendix Theorem T8.2(ii) (`appendix/n:irr/ii-rate`): Ing & Wei (2005, Proposition 2)

This file formalizes Ing and Wei (2005, Proposition 2) — the same-realization common-row
`AR(L_T)` least-squares forecasting risk expansion — for a stationary Gaussian causal `AR(∞)`
pricing-error process:
- innovations `e : ℤ → Ω → ℝ` are i.i.d. `N(0, v)` with `0 < v` (`v = σ²`),
- AR(`∞`) taps `φ : ℕ → ℝ` are nonnegative with `∑' j, φ j ≤ 1 - m` (`0 < m`) and geometric tail
  `φ j ≤ A * rbar^j` (`0 < rbar < 1`),
- MA(`∞`) filter `ψ : ℕ → ℝ` satisfies `ψ 0 = 1` and `ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j)`,
- stationary process `x t =ᵐ[P] ∑' k, ψ k * e (t - k)`,
- common-row parameters `L_T = ⌈c * log T⌉` (`c * log(1 / rbar) > 1 / 2`) and
  `K_T = ⌊T ^ (1 / (2 + ε))⌋` (`ε > 0`), with `N_T = T - K_T` origins `K_T, …, T - 1`,
- Ing & Wei (2005) Eq. (2.4)/(2.7) screened OLS predictor `φ̂_T` (`Γ̂_T⁻¹ v_T` on the
  nonsingular bounded-norm event `{ λ_min(Γ̂_T) ≥ v/8 ∧ ‖φ̂_T‖₂ ≤ R_cut }` with `R_cut ≥ 2`,
  falling back to `0` on the negligible singular event of probability `O(T⁻⁴)`).

Main results:
- `ingWei_causalInverse_decay`: geometric decay `0 ≤ ψ k ≤ ρ^k` (`rbar < ρ < 1`) from `φ`.
- `ingWei_popGram_spectral_bounds`: `v / 4 ≤ λ_min(Γ_L)` and `λ_max(Γ_L) ≤ v / m²`.
- `ingWei_goodEvent_prob_tail`: the screened event holds with probability `1 - O(T⁻⁴)`.
- `ingWei_proposition2_mse_rate`:
  `(T / (v * L_T)) * (E[(x_{T+1} - x̂_{T+1})²] - v) → 1` as `T → ∞`.
-/

namespace CurrentMM

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Topology NNReal ENNReal

section ARMAConvolution

/-- Nonnegativity of the causal inverse `ψ` from nonnegative taps `φ`. -/
lemma causalInverse_nonneg {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) (k : ℕ) : 0 ≤ ψ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [hψ0]; exact zero_le_one
    | succ k =>
      rw [hψ_rec]
      exact Finset.sum_nonneg fun j hj =>
        mul_nonneg (hφ_nonneg j) (ih (k - j) (by rw [Finset.mem_range] at hj; omega))

/-- **Theorem (`ingWei_causalInverse_decay`).**
From `0 ≤ φ j`, `∑' j, φ j ≤ 1 - m` (`0 < m`), and `φ j ≤ A * rbar^j` (`0 ≤ A`, `0 < rbar < 1`),
the causal inverse `ψ` satisfies `0 ≤ ψ k ≤ ρ ^ k` for some `ρ ∈ (rbar, 1)`. -/
theorem ingWei_causalInverse_decay {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j) :
    ∃ ρ : ℝ, rbar < ρ ∧ ρ < 1 ∧ ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k := by
  have hφ_summ : Summable φ :=
    ((summable_geometric_of_lt_one hrbar0.le hrbar1).mul_left A).of_nonneg_of_le
      hφ_nonneg hφ_decay
  let R1 : ℝ := (1 + rbar⁻¹) / 2
  have hrbar_inv : 1 < rbar⁻¹ := one_lt_inv₀ hrbar0 |>.mpr hrbar1
  have hR1_gt : 1 < R1 := by dsimp [R1]; linarith
  have hR1_lt : R1 < rbar⁻¹ := by dsimp [R1]; linarith
  have hR1_prod : rbar * R1 < 1 := by
    calc rbar * R1 < rbar * rbar⁻¹ := mul_lt_mul_of_pos_left hR1_lt hrbar0
      _ = 1 := mul_inv_cancel₀ hrbar0.ne'
  have hrR1_nonneg : 0 ≤ rbar * R1 := mul_nonneg hrbar0.le (by positivity)
  let bound : ℕ → ℝ := fun j => (A * R1) * (rbar * R1) ^ j
  have hbound_summ : Summable bound :=
    (summable_geometric_of_lt_one hrR1_nonneg hR1_prod).mul_left (A * R1)
  have hdom : ∀ R ∈ Set.Icc (1 : ℝ) R1, ∀ j : ℕ, ‖φ j * R ^ (j + 1)‖ ≤ bound j := by
    intro R hR j
    have hR0 : 0 ≤ R := by linarith [hR.1]
    have hpow : 0 ≤ R ^ (j + 1) := pow_nonneg hR0 _
    rw [Real.norm_of_nonneg (mul_nonneg (hφ_nonneg j) hpow)]
    calc φ j * R ^ (j + 1)
        ≤ (A * rbar ^ j) * R ^ (j + 1) := mul_le_mul_of_nonneg_right (hφ_decay j) hpow
      _ ≤ (A * rbar ^ j) * R1 ^ (j + 1) := by
          gcongr; exact hR.2
      _ = (A * R1) * (rbar * R1) ^ j := by rw [pow_succ, mul_pow]; ring
  have htend : Tendsto (fun R : ℝ => ∑' j, φ j * R ^ (j + 1)) (𝓝[Set.Icc 1 R1] 1)
      (𝓝 (∑' j, φ j * (1 : ℝ) ^ (j + 1))) := by
    refine tendsto_tsum_of_dominated_convergence hbound_summ ?_ ?_
    · intro j
      exact (continuous_const.mul ((continuous_id).pow (j + 1))).continuousWithinAt
    · exact eventually_mem_nhdsWithin.mono fun R hR => fun j => hdom R hR j
  have hsum1 : ∑' j, φ j * (1 : ℝ) ^ (j + 1) ≤ 1 - m := by
    simpa only [one_pow, mul_one] using hφ_sum
  have hev : ∀ᶠ R in 𝓝[Set.Icc 1 R1] 1, ∑' j, φ j * R ^ (j + 1) < 1 :=
    htend.eventually (gt_mem_nhds (lt_of_le_of_lt hsum1 (by linarith)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let R : ℝ := min ((1 + R1) / 2) (1 + δ / 2)
  have hR_Ioo : R ∈ Set.Ioo 1 R1 := by
    refine ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
  have hR_Icc : R ∈ Set.Icc 1 R1 := ⟨hR_Ioo.1.le, hR_Ioo.2.le⟩
  have hR_dist : dist R 1 < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hR_Ioo.1])]
    have : R ≤ 1 + δ / 2 := min_le_right _ _
    linarith
  have hsum_R_le : ∑' j, φ j * R ^ (j + 1) ≤ 1 := (hδ hR_dist hR_Icc).le
  have hR_pos : 0 < R := by linarith [hR_Ioo.1]
  have hR_summ : Summable (fun j => φ j * R ^ (j + 1)) := by
    refine hbound_summ.of_nonneg_of_le (fun j => mul_nonneg (hφ_nonneg j) (pow_nonneg hR_pos.le _))
      (fun j => ?_)
    have := hdom R hR_Icc j
    rwa [Real.norm_of_nonneg (mul_nonneg (hφ_nonneg j) (pow_nonneg hR_pos.le _))] at this
  let ρ : ℝ := R⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr hR_pos
  have hρ_lt1 : ρ < 1 := inv_lt_one_of_one_lt₀ hR_Ioo.1
  have hrbar_lt_ρ : rbar < ρ := by
    rw [← inv_inv rbar]
    exact inv_strictAnti₀ hR_pos (hR_Ioo.2.trans hR1_lt)
  refine ⟨ρ, hrbar_lt_ρ, hρ_lt1, fun k => ⟨causalInverse_nonneg hψ0 hψ_rec hφ_nonneg k, ?_⟩⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [hψ0, pow_zero]
    | succ k =>
      rw [hψ_rec]
      calc ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j)
          ≤ ∑ j ∈ Finset.range (k + 1), φ j * ρ ^ (k - j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hk : k - j < k + 1 := by rw [Finset.mem_range] at hj; omega
            exact mul_le_mul_of_nonneg_left (ih (k - j) hk) (hφ_nonneg j)
        _ = ρ ^ (k + 1) * ∑ j ∈ Finset.range (k + 1), φ j * R ^ (j + 1) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            have hjk : k + 1 = (k - j) + (j + 1) := by omega
            have hρR : ρ * R = 1 := inv_mul_cancel₀ hR_pos.ne'
            calc φ j * ρ ^ (k - j)
                = φ j * (ρ ^ (k - j) * (ρ * R) ^ (j + 1)) := by rw [hρR, one_pow, mul_one]
              _ = ρ ^ ((k - j) + (j + 1)) * (φ j * R ^ (j + 1)) := by
                  rw [mul_pow, pow_add]; ring
              _ = ρ ^ (k + 1) * (φ j * R ^ (j + 1)) := by rw [← hjk]
        _ ≤ ρ ^ (k + 1) * ∑' j, φ j * R ^ (j + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ_pos.le _)
            exact hR_summ.sum_le_tsum (Finset.range (k + 1)) fun j _ =>
              mul_nonneg (hφ_nonneg j) (pow_nonneg hR_pos.le _)
        _ ≤ ρ ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left hsum_R_le (pow_nonneg hρ_pos.le _)
        _ = ρ ^ (k + 1) := mul_one _

/-- Stationary autocovariance `γ(d) = v * ∑' n, ψ n * ψ (n + |d|)`. -/
noncomputable def lagCov (ψ : ℕ → ℝ) (v : ℝ) (d : ℤ) : ℝ :=
  v * ∑' n : ℕ, ψ n * ψ (n + d.natAbs)

lemma lagCov_neg (ψ : ℕ → ℝ) (v : ℝ) (d : ℤ) : lagCov ψ v (-d) = lagCov ψ v d := by
  simp [lagCov, Int.natAbs_neg]

/-- Population `L × L` Toeplitz Gram matrix `(Γ_L)_{i,j} = γ(i - j)`. -/
noncomputable def popGram (ψ : ℕ → ℝ) (v : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  fun i j => lagCov ψ v ((i : ℤ) - (j : ℤ))

lemma popGram_transpose (ψ : ℕ → ℝ) (v : ℝ) (L : ℕ) :
    (popGram ψ v L)ᵀ = popGram ψ v L := by
  ext i j
  simp only [transpose_apply, popGram]
  rw [← lagCov_neg, neg_sub]

/-- Squared Euclidean norm `u ⬝ᵥ u`. -/
noncomputable def vecNormSq {L : ℕ} (u : Fin L → ℝ) : ℝ := u ⬝ᵥ u

/-- Euclidean `ℓ²` norm `√(u ⬝ᵥ u)`. -/
noncomputable def vecNorm {L : ℕ} (u : Fin L → ℝ) : ℝ := Real.sqrt (u ⬝ᵥ u)

lemma vecNorm_nonneg {L : ℕ} (u : Fin L → ℝ) : 0 ≤ vecNorm u := Real.sqrt_nonneg _

lemma vecNorm_sq {L : ℕ} (u : Fin L → ℝ) : (vecNorm u) ^ 2 = u ⬝ᵥ u := by
  rw [vecNorm, Real.sq_sqrt]
  simpa [dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

lemma dotProduct_le_vecNorm_mul {L : ℕ} (u w : Fin L → ℝ) :
    |u ⬝ᵥ w| ≤ vecNorm u * vecNorm w := by
  have h1 : (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w
  have h2 : |u ⬝ᵥ w| ≤ Real.sqrt ((u ⬝ᵥ u) * (w ⬝ᵥ w)) :=
    Real.abs_le_sqrt h1
  rwa [Real.sqrt_mul (by simpa [dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))] at h2

/-- Frobenius squared norm of a matrix. -/
noncomputable def frobNormSq {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, (A i j) ^ 2

/-- Frobenius norm of a matrix. -/
noncomputable def frobNorm {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) : ℝ :=
  Real.sqrt (frobNormSq A)

lemma frobNormSq_nonneg {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNorm_mulVec_le {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (u : Fin L → ℝ) :
    vecNorm (A *ᵥ u) ≤ frobNorm A * vecNorm u := by
  have hsq : (A *ᵥ u) ⬝ᵥ (A *ᵥ u) ≤ frobNormSq A * (u ⬝ᵥ u) := by
    simp only [dotProduct, mulVec]
    calc ∑ i : Fin L, (∑ j : Fin L, A i j * u j) * (∑ j : Fin L, A i j * u j)
        = ∑ i : Fin L, (∑ j : Fin L, A i j * u j) ^ 2 := by simp_rw [sq]
      _ ≤ ∑ i : Fin L, (∑ j : Fin L, (A i j) ^ 2) * (∑ j : Fin L, (u j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) u
      _ = frobNormSq A * (u ⬝ᵥ u) := by
          rw [← Finset.sum_mul]
          simp [frobNormSq, dotProduct, sq]
  calc vecNorm (A *ᵥ u)
      = Real.sqrt ((A *ᵥ u) ⬝ᵥ (A *ᵥ u)) := rfl
    _ ≤ Real.sqrt (frobNormSq A * (u ⬝ᵥ u)) := Real.sqrt_le_sqrt hsq
    _ = frobNorm A * vecNorm u := Real.sqrt_mul (frobNormSq_nonneg A) _

/-- Spectral minimum-eigenvalue / Rayleigh floor condition `∀ u, floor * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u)`. -/
def MinEigFloor {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) (floor : ℝ) : Prop :=
  ∀ u : Fin L → ℝ, floor * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M *ᵥ u)

lemma minEigFloor_posDef {L : ℕ} {M : Matrix (Fin L) (Fin L) ℝ} {c : ℝ}
    (hSymm : Mᵀ = M) (hc : 0 < c) (hM : MinEigFloor M c) : M.PosDef := by
  refine ⟨by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hSymm, fun x hx => ?_⟩
  let u : Fin L → ℝ := fun i => x i
  have hu : u ≠ 0 := fun hu0 => hx (Finsupp.ext fun i => congrFun hu0 i)
  have hxx : 0 < u ⬝ᵥ u := by
    by_contra hle
    push Not at hle
    have h0 : u ⬝ᵥ u = 0 := le_antisymm hle
      (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
    have hui : ∀ i, u i = 0 := fun i => by
      have hterm : u i * u i ≤ 0 := by
        calc u i * u i ≤ ∑ j : Fin L, u j * u j :=
            Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
          _ = 0 := h0
      exact mul_self_eq_zero.mp (le_antisymm hterm (mul_self_nonneg (u i)))
    exact hu (funext hui)
  have h1 := hM u
  have heq : x.sum (fun i xi => x.sum fun j xj => star xi * M i j * xj) = u ⬝ᵥ (M *ᵥ u) := by
    rw [Finsupp.sum_fintype x _ (fun _ => by simp)]
    simp only [dotProduct, mulVec, star_trivial, u]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype x _ (fun _ => by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  exact lt_of_lt_of_le (mul_pos hc hxx) h1

lemma minEigFloor_inv_mulVec_norm_le {L : ℕ} {M : Matrix (Fin L) (Fin L) ℝ} {c : ℝ}
    (hSymm : Mᵀ = M) (hc : 0 < c) (hM : MinEigFloor M c) (w : Fin L → ℝ) :
    vecNorm (M⁻¹ *ᵥ w) ≤ c⁻¹ * vecNorm w := by
  let y := M⁻¹ *ᵥ w
  have hPD : M.PosDef := minEigFloor_posDef hSymm hc hM
  have hDet : IsUnit M.det := (M.isUnit_iff_isUnit_det).mp hPD.isUnit
  have hMy : M *ᵥ y = w := by
    dsimp [y]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv M hDet, one_mulVec]
  have hy_bound : c * (vecNorm y) ^ 2 ≤ vecNorm y * vecNorm w := by
    calc c * (vecNorm y) ^ 2
        = c * (y ⬝ᵥ y) := by rw [vecNorm_sq]
      _ ≤ y ⬝ᵥ (M *ᵥ y) := hM y
      _ = y ⬝ᵥ w := by rw [hMy]
      _ ≤ |y ⬝ᵥ w| := le_abs_self _
      _ ≤ vecNorm y * vecNorm w := dotProduct_le_vecNorm_mul y w
  by_cases hy0 : vecNorm y = 0
  · rw [show vecNorm (M⁻¹ *ᵥ w) = vecNorm y from rfl, hy0]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (vecNorm_nonneg w)
  · have hy_pos : 0 < vecNorm y := lt_of_le_of_ne (vecNorm_nonneg y) (Ne.symm hy0)
    have h1 : c * vecNorm y ≤ vecNorm w := by
      nlinarith
    rw [show vecNorm (M⁻¹ *ᵥ w) = vecNorm y from rfl, inv_mul_eq_div, le_div_iff₀' hc]
    exact h1

lemma minEigFloor_of_frob_le {L : ℕ} {M G : Matrix (Fin L) (Fin L) ℝ} {c δ : ℝ}
    (hG : MinEigFloor G c) (hδ : frobNorm (M - G) ≤ δ) :
    MinEigFloor M (c - δ) := by
  intro u
  have hdiff : |u ⬝ᵥ ((M - G) *ᵥ u)| ≤ δ * (u ⬝ᵥ u) := by
    calc |u ⬝ᵥ ((M - G) *ᵥ u)|
        ≤ vecNorm u * vecNorm ((M - G) *ᵥ u) := dotProduct_le_vecNorm_mul u _
      _ ≤ vecNorm u * (frobNorm (M - G) * vecNorm u) :=
          mul_le_mul_of_nonneg_left (frobNorm_mulVec_le _ _) (vecNorm_nonneg u)
      _ = frobNorm (M - G) * (vecNorm u) ^ 2 := by ring
      _ ≤ δ * (vecNorm u) ^ 2 :=
          mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
      _ = δ * (u ⬝ᵥ u) := by rw [vecNorm_sq]
  have h1 : -(δ * (u ⬝ᵥ u)) ≤ u ⬝ᵥ ((M - G) *ᵥ u) := (abs_le.mp hdiff).1
  have hsplit : u ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (G *ᵥ u) + u ⬝ᵥ ((M - G) *ᵥ u) := by
    rw [sub_mulVec, dotProduct_sub]; ring
  linarith [hG u]

lemma minEigFloor_inv_sub_inv_mulVec_norm_le {L : ℕ} {M G : Matrix (Fin L) (Fin L) ℝ} {cM cG : ℝ}
    (hMs : Mᵀ = M) (hGs : Gᵀ = G) (hcM : 0 < cM) (hcG : 0 < cG)
    (hM : MinEigFloor M cM) (hG : MinEigFloor G cG) (w : Fin L → ℝ) :
    vecNorm ((M⁻¹ - G⁻¹) *ᵥ w) ≤ cM⁻¹ * cG⁻¹ * frobNorm (M - G) * vecNorm w := by
  have hMdet : IsUnit M.det := (M.isUnit_iff_isUnit_det).mp (minEigFloor_posDef hMs hcM hM).isUnit
  have hGdet : IsUnit G.det := (G.isUnit_iff_isUnit_det).mp (minEigFloor_posDef hGs hcG hG).isUnit
  have h_id : M⁻¹ - G⁻¹ = M⁻¹ * (G - M) * G⁻¹ := by
    calc M⁻¹ - G⁻¹
        = M⁻¹ * 1 - 1 * G⁻¹ := by rw [Matrix.mul_one, Matrix.one_mul]
      _ = M⁻¹ * (G * G⁻¹) - (M⁻¹ * M) * G⁻¹ := by
          rw [Matrix.mul_nonsing_inv G hGdet, Matrix.nonsing_inv_mul M hMdet]
      _ = M⁻¹ * (G - M) * G⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h_id, ← mulVec_mulVec, ← mulVec_mulVec]
  have hfrob : frobNorm (G - M) = frobNorm (M - G) := by
    simp only [frobNorm, frobNormSq, Matrix.sub_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  calc vecNorm (M⁻¹ *ᵥ ((G - M) *ᵥ (G⁻¹ *ᵥ w)))
      ≤ cM⁻¹ * vecNorm ((G - M) *ᵥ (G⁻¹ *ᵥ w)) := minEigFloor_inv_mulVec_norm_le hMs hcM hM _
    _ ≤ cM⁻¹ * (frobNorm (G - M) * vecNorm (G⁻¹ *ᵥ w)) :=
        mul_le_mul_of_nonneg_left (frobNorm_mulVec_le _ _) (inv_nonneg.mpr hcM.le)
    _ ≤ cM⁻¹ * (frobNorm (M - G) * (cG⁻¹ * vecNorm w)) := by
        rw [hfrob]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hcM.le)
        exact mul_le_mul_of_nonneg_left (minEigFloor_inv_mulVec_norm_le hGs hcG hG w)
          (Real.sqrt_nonneg _)
    _ = cM⁻¹ * cG⁻¹ * frobNorm (M - G) * vecNorm w := by ring

/-- **Theorem (`ingWei_popGram_spectral_bounds`).**
For any `L : ℕ`, the Toeplitz population Gram matrix `Γ_L = popGram ψ v L` satisfies
`(v / 4) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Γ_L *ᵥ u) ≤ (v / m²) * (u ⬝ᵥ u)` for all `u : Fin L → ℝ`. -/
theorem ingWei_popGram_spectral_bounds {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j) {v : ℝ} (hv : 0 ≤ v) (L : ℕ) (u : Fin L → ℝ) :
    (v / 4) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (popGram ψ v L *ᵥ u) ∧
      u ⬝ᵥ (popGram ψ v L *ᵥ u) ≤ (v / m ^ 2) * (u ⬝ᵥ u) := by
  obtain ⟨ρ, hrbar_ρ, hρ1, hψb⟩ :=
    ingWei_causalInverse_decay hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay
  have hρ0 : 0 ≤ ρ := (hrbar0.trans hrbar_ρ).le
  have hφ_summ : Summable φ :=
    ((summable_geometric_of_lt_one hrbar0.le hrbar1).mul_left A).of_nonneg_of_le
      hφ_nonneg hφ_decay
  have hm1 : m ≤ 1 := by
    have : 0 ≤ ∑' j, φ j := tsum_nonneg hφ_nonneg
    linarith
  let w : ℕ → ℝ := fun n => ∑ i : Fin L, if (i : ℕ) ≤ n then u i * ψ (n - i) else 0
  have hψ_sq_summ : Summable (fun k : ℕ => (ψ k) ^ 2) := by
    refine (summable_geometric_of_lt_one (sq_nonneg ρ) (by nlinarith)).of_nonneg_of_le
      (fun _ => sq_nonneg _) (fun k => ?_)
    calc (ψ k) ^ 2 ≤ (ρ ^ k) ^ 2 := pow_le_pow_left₀ (hψb k).1 (hψb k).2 2
      _ = (ρ ^ 2) ^ k := by ring
  have hw_summ : Summable (fun n : ℕ => (w n) ^ 2) := by
    have hL_bound : ∀ n : ℕ, (w n) ^ 2 ≤
        (L : ℝ) * ∑ i : Fin L, (u i) ^ 2 * (if (i : ℕ) ≤ n then (ψ (n - i)) ^ 2 else 0) := by
      intro n
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
        (fun _ => (1 : ℝ)) (fun i => if (i : ℕ) ≤ n then u i * ψ (n - i) else 0)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      refine hcs.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have hs_each : ∀ i : Fin L,
        Summable (fun n : ℕ => (u i) ^ 2 * (if (i : ℕ) ≤ n then (ψ (n - i)) ^ 2 else 0)) := by
      intro i
      refine Summable.mul_left _ ?_
      rw [← summable_nat_add_iff (i : ℕ)]
      simpa using hψ_sq_summ
    refine ((summable_sum fun i _ => hs_each i).mul_left (L : ℝ)).of_nonneg_of_le
      (fun _ => sq_nonneg _) hL_bound
  have h_quad_eq : u ⬝ᵥ (popGram ψ v L *ᵥ u) = v * ∑' n : ℕ, (w n) ^ 2 := by
    have h_pair : ∀ i j : Fin L,
        ∑' n : ℕ, (if (i : ℕ) ≤ n then u i * ψ (n - i) else 0) *
            (if (j : ℕ) ≤ n then u j * ψ (n - j) else 0) =
          u i * u j * ∑' n : ℕ, ψ n * ψ (n + ((i : ℤ) - (j : ℤ)).natAbs) := by
      intro i j
      have h_pair_summ : Summable (fun n : ℕ => ψ n * ψ (n + ((i : ℤ) - (j : ℤ)).natAbs)) := by
        refine (summable_geometric_of_lt_one (sq_nonneg ρ) (by nlinarith)).of_nonneg_of_le
          (fun n => mul_nonneg (hψb n).1 (hψb _).1)
          (fun n => ?_)
        calc ψ n * ψ (n + ((i : ℤ) - (j : ℤ)).natAbs)
            ≤ ρ ^ n * ρ ^ (n + ((i : ℤ) - (j : ℤ)).natAbs) :=
              mul_le_mul (hψb n).2 (hψb _).2 (hψb _).1 (pow_nonneg hρ0 _)
          _ ≤ ρ ^ n * ρ ^ n :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_add_right _ _)) (pow_nonneg hρ0 _)
          _ = (ρ ^ 2) ^ n := by ring
      let k0 : ℕ := max (i : ℕ) (j : ℕ)
      have h_eq_shifted : ∀ m : ℕ,
          (if (i : ℕ) ≤ m + k0 then u i * ψ (m + k0 - i) else 0) *
            (if (j : ℕ) ≤ m + k0 then u j * ψ (m + k0 - j) else 0) =
            (u i * u j) * (ψ m * ψ (m + ((i : ℤ) - (j : ℤ)).natAbs)) := by
        intro m
        have hi : (i : ℕ) ≤ m + k0 := (le_max_left _ _).trans (Nat.le_add_left _ _)
        have hj : (j : ℕ) ≤ m + k0 := (le_max_right _ _).trans (Nat.le_add_left _ _)
        simp only [hi, hj, ↓reduceIte]
        rcases le_or_gt (i : ℕ) (j : ℕ) with hij | hij
        · have hk0 : k0 = (j : ℕ) := max_eq_right hij
          have hd : ((i : ℤ) - (j : ℤ)).natAbs = (j : ℕ) - (i : ℕ) := by omega
          have hsub : m + k0 - i = m + ((i : ℤ) - (j : ℤ)).natAbs := by omega
          have hsub2 : m + k0 - j = m := by omega
          rw [hsub, hsub2]
          ring
        · have hk0 : k0 = (i : ℕ) := max_eq_left hij.le
          have hd : ((i : ℤ) - (j : ℤ)).natAbs = (i : ℕ) - (j : ℕ) := by omega
          have hsub : m + k0 - i = m := by omega
          have hsub2 : m + k0 - j = m + ((i : ℤ) - (j : ℤ)).natAbs := by omega
          rw [hsub, hsub2]
          ring
      have h_zero_below : ∀ n ∈ Finset.range k0,
          (if (i : ℕ) ≤ n then u i * ψ (n - i) else 0) *
            (if (j : ℕ) ≤ n then u j * ψ (n - j) else 0) = 0 := by
        intro n hn
        rw [Finset.mem_range] at hn
        rcases lt_max_iff.mp hn with hni | hnj
        · have h1 : ¬ (i : ℕ) ≤ n := not_le.mpr hni
          simp [h1]
        · have h1 : ¬ (j : ℕ) ≤ n := not_le.mpr hnj
          simp [h1]
      have h_shift_summ : Summable (fun m : ℕ =>
          (if (i : ℕ) ≤ m + k0 then u i * ψ (m + k0 - i) else 0) *
            (if (j : ℕ) ≤ m + k0 then u j * ψ (m + k0 - j) else 0)) := by
        simp_rw [h_eq_shifted]
        exact h_pair_summ.mul_left (u i * u j)
      have h_full_summ : Summable (fun n : ℕ =>
          (if (i : ℕ) ≤ n then u i * ψ (n - i) else 0) *
            (if (j : ℕ) ≤ n then u j * ψ (n - j) else 0)) :=
        (summable_nat_add_iff k0).mp h_shift_summ
      rw [← h_full_summ.sum_add_tsum_nat_add k0, Finset.sum_eq_zero h_zero_below, zero_add]
      simp_rw [h_eq_shifted, tsum_mul_left]
    have h_summ_ij : ∀ i j : Fin L, Summable (fun n : ℕ =>
        (if (i : ℕ) ≤ n then u i * ψ (n - i) else 0) *
          (if (j : ℕ) ≤ n then u j * ψ (n - j) else 0)) := by
      intro i j
      have h_eq : (fun n : ℕ => (if (i : ℕ) ≤ n then u i * ψ (n - i) else 0) *
          (if (j : ℕ) ≤ n then u j * ψ (n - j) else 0)) =
          (fun n : ℕ => if max (i : ℕ) (j : ℕ) ≤ n then
            (u i * u j) * (ψ (n - max (i : ℕ) (j : ℕ)) *
              ψ (n - max (i : ℕ) (j : ℕ) + ((i : ℤ) - (j : ℤ)).natAbs)) else 0) := by
        ext n
        by_cases hn : max (i : ℕ) (j : ℕ) ≤ n
        · have hi : (i : ℕ) ≤ n := le_trans (le_max_left _ _) hn
          have hj : (j : ℕ) ≤ n := le_trans (le_max_right _ _) hn
          simp only [hn, hi, hj, ↓reduceIte]
          rcases le_or_gt (i : ℕ) (j : ℕ) with hij | hij
          · have hmax : max (i : ℕ) (j : ℕ) = (j : ℕ) := max_eq_right hij
            have h1 : n - (i : ℕ) = n - (j : ℕ) + ((i : ℤ) - (j : ℤ)).natAbs := by omega
            rw [hmax, h1]; ring
          · have hmax : max (i : ℕ) (j : ℕ) = (i : ℕ) := max_eq_left hij.le
            have h1 : n - (j : ℕ) = n - (i : ℕ) + ((i : ℤ) - (j : ℤ)).natAbs := by omega
            rw [hmax, h1]; ring
        · simp only [hn, ↓reduceIte]
          rcases not_le.mp hn |> lt_max_iff.mp with hni | hnj
          · have h1 : ¬ (i : ℕ) ≤ n := not_le.mpr hni
            simp [h1]
          · have h1 : ¬ (j : ℕ) ≤ n := not_le.mpr hnj
            simp [h1]
      rw [h_eq, ← summable_nat_add_iff (max (i : ℕ) (j : ℕ))]
      refine ((summable_geometric_of_lt_one (sq_nonneg ρ) (by nlinarith)).mul_left
        |u i * u j|).of_norm_bounded ?_
      intro m
      have hm_le : max (i : ℕ) (j : ℕ) ≤ m + max (i : ℕ) (j : ℕ) := Nat.le_add_left _ _
      simp only [hm_le, ↓reduceIte, Nat.add_sub_cancel]
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
      rw [abs_of_nonneg (mul_nonneg (hψb m).1 (hψb _).1)]
      calc ψ m * ψ (m + ((i : ℤ) - (j : ℤ)).natAbs)
          ≤ ρ ^ m * ρ ^ (m + ((i : ℤ) - (j : ℤ)).natAbs) :=
            mul_le_mul (hψb m).2 (hψb _).2 (hψb _).1 (pow_nonneg hρ0 _)
        _ ≤ ρ ^ m * ρ ^ m :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_add_right _ _)) (pow_nonneg hρ0 _)
        _ = (ρ ^ 2) ^ m := by ring
    have h_tsum_w : ∑' n : ℕ, (w n) ^ 2 =
        ∑ i : Fin L, ∑ j : Fin L, u i * u j * ∑' n : ℕ, ψ n * ψ (n + ((i : ℤ) - (j : ℤ)).natAbs) := by
      have h_expand : ∀ n : ℕ, (w n) ^ 2 = ∑ i : Fin L, ∑ j : Fin L,
          (if (i : ℕ) ≤ n then u i * ψ (n - i) else 0) *
            (if (j : ℕ) ≤ n then u j * ψ (n - j) else 0) := by
        intro n
        dsimp [w]
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      simp_rw [h_expand]
      rw [Summable.tsum_finsetSum fun i _ =>
          summable_sum fun j _ => h_summ_ij i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Summable.tsum_finsetSum fun j _ => h_summ_ij i j]
      exact Finset.sum_congr rfl fun j _ => h_pair i j
    rw [h_tsum_w]
    simp only [dotProduct, mulVec, popGram, lagCov]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  -- Now prove the finite-horizon shift identity on `Fin (N + 1)` for any `N ≥ L`.
  let z : ℕ → ℝ := fun n => if n = 0 then 0 else ∑ j ∈ Finset.range n, φ j * w (n - 1 - j)
  have h_shift_id : ∀ n : ℕ, w n - z n = if h : n < L then u ⟨n, h⟩ else 0 := by
    intro n
    dsimp [w, z]
    by_cases hn0 : n = 0
    · subst hn0
      simp only [ite_true, sub_zero, nonpos_iff_eq_zero]
      by_cases hL : 0 < L
      · simp only [hL, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨0, hL⟩]
        · simp [hψ0]
        · intro i _ hi
          have hi0 : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
          simp [hi0]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hL, ↓reduceDIte]
        exact Finset.sum_eq_zero fun i _ => by
          have : ¬ (i : ℕ) = 0 := by omega
          simp [this]
    · simp only [hn0, ↓reduceIte]
      have h_z_swap : (∑ j ∈ Finset.range n, φ j *
          ∑ i : Fin L, if (i : ℕ) ≤ n - 1 - j then u i * ψ (n - 1 - j - i) else 0) =
          ∑ i : Fin L, u i * ∑ j ∈ Finset.range n,
            (if (i : ℕ) ≤ n - 1 - j then φ j * ψ (n - 1 - j - i) else 0) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [h_z_swap, ← Finset.sum_sub_distrib]
      have h_term : ∀ i : Fin L,
          (if (i : ℕ) ≤ n then u i * ψ (n - i) else 0) -
            u i * ∑ j ∈ Finset.range n,
              (if (i : ℕ) ≤ n - 1 - j then φ j * ψ (n - 1 - j - i) else 0) =
            if (i : ℕ) = n then u i else 0 := by
        intro i
        rcases lt_trichotomy (i : ℕ) n with hin | hin | hin
        · have hle : (i : ℕ) ≤ n := hin.le
          have hne : (i : ℕ) ≠ n := hin.ne
          simp only [hle, hne, ↓reduceIte]
          have hn1 : n - (i : ℕ) = (n - 1 - i) + 1 := by omega
          have h_filter : ∑ j ∈ Finset.range n,
              (if (i : ℕ) ≤ n - 1 - j then φ j * ψ (n - 1 - j - i) else 0) =
              ∑ j ∈ Finset.range ((n - 1 - i) + 1), φ j * ψ ((n - 1 - i) - j) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun j hj => ?_
            · ext j
              simp only [Finset.mem_filter, Finset.mem_range]
              omega
            · simp only [Finset.mem_range] at hj
              congr 2; omega
          rw [h_filter, ← hψ_rec, ← hn1, sub_self]
        · simp only [hin, le_refl, ↓reduceIte, Nat.sub_self, hψ0, mul_one]
          have h_zero : ∑ j ∈ Finset.range n,
              (if n ≤ n - 1 - j then φ j * ψ (n - 1 - j - n) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have h1 : ¬ n ≤ n - 1 - j := by omega
            simp [h1]
          rw [h_zero, mul_zero, sub_zero]
        · have h1 : ¬ (i : ℕ) ≤ n := not_le.mpr hin
          have h2 : (i : ℕ) ≠ n := hin.ne'
          simp only [h1, h2, ↓reduceIte]
          have h_zero : ∑ j ∈ Finset.range n,
              (if (i : ℕ) ≤ n - 1 - j then φ j * ψ (n - 1 - j - i) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            have h3 : ¬ (i : ℕ) ≤ n - 1 - j := by omega
            simp [h3]
          rw [h_zero, mul_zero, zero_sub, neg_zero]
      simp_rw [h_term]
      by_cases hL : n < L
      · simp only [hL, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨n, hL⟩]
        · simp
        · intro i _ hi
          have h1 : (i : ℕ) ≠ n := fun h => hi (Fin.ext h)
          simp [h1]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · simp only [hL, ↓reduceDIte]
        exact Finset.sum_eq_zero fun i _ => by
          have h1 : (i : ℕ) ≠ n := by omega
          simp [h1]
  have h_fin_bound : ∀ N : ℕ, L ≤ N →
      (1 / 4 : ℝ) * (u ⬝ᵥ u) ≤ ∑ n ∈ Finset.range (N + 1), (w n) ^ 2 ∧
        m ^ 2 * ∑ n ∈ Finset.range (N + 1), (w n) ^ 2 ≤ u ⬝ᵥ u := by
    intro N hLN
    let W : EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 (fun n : Fin (N + 1) => w n)
    let Z : EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 (fun n : Fin (N + 1) => z n)
    let U : EuclideanSpace ℝ (Fin (N + 1)) :=
      WithLp.toLp 2 (fun n : Fin (N + 1) => if h : (n : ℕ) < L then u ⟨n, h⟩ else 0)
    have hW_sq : ‖W‖ ^ 2 = ∑ n ∈ Finset.range (N + 1), (w n) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [W, Real.norm_eq_abs, sq_abs]
      exact Fin.sum_univ_eq_sum_range (fun n => (w n) ^ 2) (N + 1)
    have hU_sq : ‖U‖ ^ 2 = u ⬝ᵥ u := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [U, Real.norm_eq_abs, sq_abs, dotProduct, ← sq]
      calc ∑ n : Fin (N + 1), (if h : (n : ℕ) < L then u ⟨n, h⟩ else 0) ^ 2
          = ∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) => (n : ℕ) < L),
              (if h : (n : ℕ) < L then u ⟨n, h⟩ else 0) ^ 2 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun n : Fin (N + 1) => (n : ℕ) < L)]
            have h0 : ∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) => ¬ (n : ℕ) < L),
                (if h : (n : ℕ) < L then u ⟨n, h⟩ else 0) ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun n hn => ?_
              rw [Finset.mem_filter] at hn
              simp [hn.2]
            rw [h0, add_zero]
        _ = ∑ i : Fin L, (u i) ^ 2 := by
            refine Finset.sum_bij (fun n hn => ⟨n, (Finset.mem_filter.mp hn).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun n₁ _ n₂ _ h => Fin.ext (Fin.mk.inj h))
              (fun i _ => ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
              (fun n hn => ?_)
            simp [(Finset.mem_filter.mp hn).2]
    have hWZU : W - Z = U := by
      ext n
      simpa [W, Z, U] using h_shift_id n
    let V : ℕ → EuclideanSpace ℝ (Fin (N + 1)) := fun j =>
      WithLp.toLp 2 (fun n : Fin (N + 1) => if j + 1 ≤ (n : ℕ) then w (n - 1 - j) else 0)
    have hZ_sum : Z = ∑ j ∈ Finset.range N, φ j • V j := by
      ext n
      simp only [Z, V, z]
      change (if (n : ℕ) = 0 then 0 else ∑ j ∈ Finset.range n, φ j * w (n - 1 - j)) =
        (∑ j ∈ Finset.range N, φ j • V j).ofLp n
      have h_eval : (∑ j ∈ Finset.range N, φ j • V j).ofLp n =
          ∑ j ∈ Finset.range N, φ j * (if j + 1 ≤ (n : ℕ) then w (n - 1 - j) else 0) := by
        simp [V]
      rw [h_eval]
      by_cases hn0 : (n : ℕ) = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte]
        have hsub : (Finset.range N).filter (fun j => j + 1 ≤ (n : ℕ)) = Finset.range n := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          have : (n : ℕ) ≤ N := Nat.lt_succ_iff.mp n.isLt
          omega
        calc ∑ j ∈ Finset.range n, φ j * w (n - 1 - j)
            = ∑ j ∈ (Finset.range N).filter (fun j => j + 1 ≤ (n : ℕ)),
                φ j * (if j + 1 ≤ (n : ℕ) then w (n - 1 - j) else 0) := by
              rw [hsub]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_range] at hj
              have hle : j + 1 ≤ (n : ℕ) := by omega
              simp [hle]
          _ = ∑ j ∈ Finset.range N, φ j * (if j + 1 ≤ (n : ℕ) then w (n - 1 - j) else 0) := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j => j + 1 ≤ (n : ℕ))]
              have h0 : ∑ j ∈ (Finset.range N).filter (fun j => ¬ j + 1 ≤ (n : ℕ)),
                  φ j * (if j + 1 ≤ (n : ℕ) then w (n - 1 - j) else 0) = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                rw [Finset.mem_filter] at hj
                simp [hj.2]
              rw [h0, add_zero]
    have hV_norm : ∀ j, ‖V j‖ ≤ ‖W‖ := by
      intro j
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, hW_sq]
      simp only [V, Real.norm_eq_abs, sq_abs]
      let S : Finset (Fin (N + 1)) := Finset.univ.filter (fun n : Fin (N + 1) => j + 1 ≤ (n : ℕ))
      calc ∑ n : Fin (N + 1), (if j + 1 ≤ (n : ℕ) then w (n - 1 - j) else 0) ^ 2
          = ∑ n ∈ S, (w (n - 1 - j)) ^ 2 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun n : Fin (N + 1) => j + 1 ≤ (n : ℕ))]
            have h0 : ∑ n ∈ Finset.univ.filter (fun n : Fin (N + 1) => ¬ j + 1 ≤ (n : ℕ)),
                (if j + 1 ≤ (n : ℕ) then w (n - 1 - j) else 0) ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun n hn => ?_
              rw [Finset.mem_filter] at hn
              simp [hn.2]
            rw [h0, add_zero]
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [Finset.mem_filter] at hn
            simp [hn.2]
        _ = ∑ k ∈ S.image (fun n : Fin (N + 1) => (n : ℕ) - 1 - j), (w k) ^ 2 := by
            symm
            refine Finset.sum_image fun n₁ hn₁ n₂ hn₂ heq => ?_
            rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
            exact Fin.ext (by omega)
        _ ≤ ∑ k ∈ Finset.range (N + 1), (w k) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
            intro k hk
            rw [Finset.mem_image] at hk
            obtain ⟨n, hn, rfl⟩ := hk
            rw [Finset.mem_range]
            have := n.isLt
            omega
    have hZ_norm : ‖Z‖ ≤ (1 - m) * ‖W‖ := by
      calc ‖Z‖ = ‖∑ j ∈ Finset.range N, φ j • V j‖ := by rw [hZ_sum]
        _ ≤ ∑ j ∈ Finset.range N, ‖φ j • V j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range N, φ j * ‖V j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (hφ_nonneg j)]
        _ ≤ ∑ j ∈ Finset.range N, φ j * ‖W‖ := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hV_norm j) (hφ_nonneg j)
        _ = (∑ j ∈ Finset.range N, φ j) * ‖W‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑' j, φ j) * ‖W‖ :=
            mul_le_mul_of_nonneg_right (hφ_summ.sum_le_tsum _ fun j _ => hφ_nonneg j) (norm_nonneg _)
        _ ≤ (1 - m) * ‖W‖ := mul_le_mul_of_nonneg_right hφ_sum (norm_nonneg _)
    have h_upper_U : ‖U‖ ≤ (2 - m) * ‖W‖ := by
      calc ‖U‖ = ‖W - Z‖ := by rw [hWZU]
        _ ≤ ‖W‖ + ‖Z‖ := norm_sub_le W Z
        _ ≤ ‖W‖ + (1 - m) * ‖W‖ := by linarith
        _ = (2 - m) * ‖W‖ := by ring
    have h_upper_U2 : ‖U‖ ≤ 2 * ‖W‖ :=
      h_upper_U.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have h_lower_W : m * ‖W‖ ≤ ‖U‖ := by
      have htri : ‖W‖ - ‖Z‖ ≤ ‖W - Z‖ := norm_sub_norm_le W Z
      rw [hWZU] at htri
      linarith
    constructor
    · have hsq : ‖U‖ ^ 2 ≤ (2 * ‖W‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_upper_U2 2
      rw [hU_sq, mul_pow, hW_sq] at hsq
      linarith
    · have hsq : (m * ‖W‖) ^ 2 ≤ ‖U‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg _)) h_lower_W 2
      rw [mul_pow, hW_sq, hU_sq] at hsq
      exact hsq
  rw [h_quad_eq]
  constructor
  · have hL := (h_fin_bound L le_rfl).1
    have hsum_le : ∑ n ∈ Finset.range (L + 1), (w n) ^ 2 ≤ ∑' n : ℕ, (w n) ^ 2 :=
      hw_summ.sum_le_tsum _ fun _ _ => sq_nonneg _
    have h1 : (1 / 4 : ℝ) * (u ⬝ᵥ u) ≤ ∑' n : ℕ, (w n) ^ 2 := hL.trans hsum_le
    nlinarith
  · have h_le_all : ∀ N : ℕ, m ^ 2 * ∑ n ∈ Finset.range (N + 1), (w n) ^ 2 ≤ u ⬝ᵥ u := by
      intro N
      by_cases hLN : L ≤ N
      · exact (h_fin_bound N hLN).2
      · have h_sub : ∑ n ∈ Finset.range (N + 1), (w n) ^ 2 ≤
            ∑ n ∈ Finset.range (L + 1), (w n) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ => sq_nonneg _
        exact (mul_le_mul_of_nonneg_left h_sub (sq_nonneg m)).trans (h_fin_bound L le_rfl).2
    have h_tsum_le : ∑' n : ℕ, m ^ 2 * (w n) ^ 2 ≤ u ⬝ᵥ u := by
      refine (hw_summ.mul_left (m ^ 2)).tsum_le_of_sum_range_le fun N => ?_
      rw [← Finset.mul_sum]
      cases N with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
        simpa [dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
      | succ k => exact h_le_all k
    rw [tsum_mul_left] at h_tsum_le
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
    have h2 : ∑' n : ℕ, (w n) ^ 2 ≤ (u ⬝ᵥ u) / m ^ 2 := (le_div_iff₀ hm2).mpr (by linarith)
    calc v * ∑' n : ℕ, (w n) ^ 2 ≤ v * ((u ⬝ᵥ u) / m ^ 2) := mul_le_mul_of_nonneg_left h2 hv
      _ = (v / m ^ 2) * (u ⬝ᵥ u) := by ring

end ARMAConvolution

section GaussianConcentration

/-- Standard normal `p`-th raw moment `E[Z^p]`, `Z ~ N(0, 1)`. -/
noncomputable def gaussStdMoment (p : ℕ) : ℝ := ∫ z : ℝ, z ^ p ∂(gaussianReal 0 1)

lemma gaussStdMoment_even_nonneg (k : ℕ) : 0 ≤ gaussStdMoment (2 * k) := by
  refine integral_nonneg fun z => ?_
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg z) k

lemma memLp_pow_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {s : ℝ≥0} (hX : HasLaw X (gaussianReal 0 s) P) (p : ℕ) :
    MemLp X p P :=
  hX.memLp (memLp_id_gaussianReal' p (ENNReal.natCast_ne_top p))

lemma integrable_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {p : ℕ} (hX : MemLp X p P) :
    Integrable (fun ω => X ω ^ p) P := by
  refine (hX.integrable_norm_pow' (p := p)).mono'
    (hX.aemeasurable.pow_const p).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs]

lemma integral_gaussianReal_zero_even {s : ℝ≥0} (k : ℕ) :
    ∫ w : ℝ, w ^ (2 * k) ∂(gaussianReal 0 s) = (s : ℝ) ^ k * gaussStdMoment (2 * k) := by
  have hmap : gaussianReal 0 s = (gaussianReal 0 1).map (fun z => Real.sqrt (s : ℝ) * z) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp only [NNReal.coe_mk]
    exact (Real.sq_sqrt s.2).symm
  rw [hmap, integral_map (by fun_prop) (by fun_prop)]
  have hpow : ∀ z : ℝ, (Real.sqrt (s : ℝ) * z) ^ (2 * k) = (s : ℝ) ^ k * z ^ (2 * k) := by
    intro z
    rw [mul_pow, pow_mul (Real.sqrt (s : ℝ)) 2 k, Real.sq_sqrt (NNReal.coe_nonneg s)]
  simp_rw [hpow]
  rw [integral_const_mul]
  rfl

lemma integral_gaussianReal_zero_odd {s : ℝ≥0} (k : ℕ) :
    ∫ w : ℝ, w ^ (2 * k + 1) ∂(gaussianReal 0 s) = 0 := by
  have hneg : (gaussianReal 0 s).map (fun x : ℝ => -x) = gaussianReal 0 s := by
    simpa using gaussianReal_map_neg (μ := 0) (v := s)
  have heq : ∫ w : ℝ, w ^ (2 * k + 1) ∂(gaussianReal 0 s) =
      - ∫ w : ℝ, w ^ (2 * k + 1) ∂(gaussianReal 0 s) := by
    conv_lhs => rw [← hneg]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [Odd.neg_pow (⟨k, rfl⟩ : Odd (2 * k + 1)), integral_neg]
  linarith

lemma integral_hasLaw_gaussianReal_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {s : ℝ≥0} (hX : HasLaw X (gaussianReal 0 s) P) (k : ℕ) :
    ∫ ω, X ω ^ (2 * k) ∂P = (s : ℝ) ^ k * gaussStdMoment (2 * k) := by
  have h := hX.integral_comp (f := fun w : ℝ => w ^ (2 * k)) (by fun_prop)
  simpa [Function.comp_def] using h.trans (integral_gaussianReal_zero_even k)

lemma integral_hasLaw_gaussianReal_odd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {s : ℝ≥0} (hX : HasLaw X (gaussianReal 0 s) P) (k : ℕ) :
    ∫ ω, X ω ^ (2 * k + 1) ∂P = 0 := by
  have h := hX.integral_comp (f := fun w : ℝ => w ^ (2 * k + 1)) (by fun_prop)
  simpa [Function.comp_def] using h.trans (integral_gaussianReal_zero_odd k)

lemma integral_hasLaw_gaussianReal_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {s : ℝ≥0} (hX : HasLaw X (gaussianReal 0 s) P) :
    ∫ ω, X ω ^ 2 ∂P = (s : ℝ) := by
  have h := hX.integral_comp (f := fun w : ℝ => w ^ 2) (by fun_prop)
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := s)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simp only [sub_zero] at hvar
  simpa [Function.comp_def] using h.trans hvar

/-- Elementary scalar bound `exp(-u - u²) ≤ 1 - u` for `|u| ≤ 1/2`. -/
lemma scalar_exp_neg_sub_sq_le_one_sub {u : ℝ} (hu : |u| ≤ 1 / 2) :
    Real.exp (-u - u ^ 2) ≤ 1 - u := by
  have hu_le : u ≤ 1 / 2 := (abs_le.mp hu).2
  have hu_ge : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
  have h1u : 0 < 1 - u := by linarith
  rw [← Real.log_le_log_iff (Real.exp_pos _) h1u, Real.log_exp]
  -- Equivalently, `0 ≤ u + u^2 + log(1 - u)` on `Icc (-1/2) (1/2)`.
  let f : ℝ → ℝ := fun x => x + x ^ 2 + Real.log (1 - x)
  have hderiv : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt f (1 + 2 * x - (1 - x)⁻¹) x := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun x : ℝ => x + x ^ 2) (1 + 2 * x) x :=
      ((hasDerivAt_id x).fun_add (hasDerivAt_pow 2 x)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - x)⁻¹ * (-1)) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hx1).congr_deriv (by simp; ring)
    exact (hd1.fun_add hd2).congr_deriv (by ring)
  have hcont : ContinuousOn f (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  have hf0 : f 0 = 0 := by simp [f]
  have hf_nonneg : 0 ≤ f u := by
    rcases le_or_gt 0 u with hu0 | hu0
    · have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          (hcont.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩)
          (fun x hx => by
            rw [interior_Icc] at hx
            exact (hderiv x ⟨by linarith [hx.1], hx.2.le⟩).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [interior_Icc] at hx
        have hx1 : 0 < 1 - x := by linarith [hx.2]
        rw [(hderiv x ⟨by linarith [hx.1], hx.2.le⟩).deriv]
        have hnum : 1 + 2 * x - (1 - x)⁻¹ = x * (1 - 2 * x) / (1 - x) := by
          field_simp; ring
        rw [hnum]
        exact div_nonneg (mul_nonneg hx.1.le (by linarith [hx.2])) hx1.le
      rw [← hf0]
      exact hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu_le⟩ hu0
    · have hanti : AntitoneOn f (Set.Icc (-(1 / 2 : ℝ)) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2)) 0)
          (hcont.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
          (fun x hx => by
            rw [interior_Icc] at hx
            exact (hderiv x ⟨hx.1.le, by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt)
          (fun x hx => ?_)
        rw [interior_Icc] at hx
        have hx1 : 0 < 1 - x := by linarith [hx.2]
        rw [(hderiv x ⟨hx.1.le, by linarith [hx.2]⟩).deriv]
        have hnum : 1 + 2 * x - (1 - x)⁻¹ = x * (1 - 2 * x) / (1 - x) := by
          field_simp; ring
        rw [hnum]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.2])) hx1.le
      rw [← hf0]
      exact hanti ⟨hu_ge, hu0.le⟩ ⟨by norm_num, le_rfl⟩ hu0.le
  dsimp [f] at hf_nonneg
  linarith

/-- Sub-exponential MGF bound for `Z² - 1` when `Z ~ N(0, 1)` and `|t| ≤ 1/4`. -/
lemma integral_gaussianReal_zero_one_sq_sub_one_exp {t : ℝ} (ht : |t| ≤ 1 / 4) :
    Integrable (fun z : ℝ => Real.exp (t * (z ^ 2 - 1))) (gaussianReal 0 1) ∧
      ∫ z : ℝ, Real.exp (t * (z ^ 2 - 1)) ∂(gaussianReal 0 1) ≤ Real.exp (2 * t ^ 2) := by
  have ht_pos : 0 < 1 / 2 - t := by linarith [(abs_le.mp ht).2]
  have h_eq_integrand : ∀ z : ℝ,
      gaussianPDFReal 0 1 z * Real.exp (t * (z ^ 2 - 1)) =
        (1 / Real.sqrt (2 * Real.pi) * Real.exp (-t)) * Real.exp (-(1 / 2 - t) * z ^ 2) := by
    intro z
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) * Real.exp (t * (z ^ 2 - 1))
        = (1 / Real.sqrt (2 * Real.pi)) * (Real.exp (-z ^ 2 / 2) * Real.exp (t * (z ^ 2 - 1))) := by
          rw [one_div, mul_assoc]
      _ = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t + -(1 / 2 - t) * z ^ 2) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = (1 / Real.sqrt (2 * Real.pi) * Real.exp (-t)) * Real.exp (-(1 / 2 - t) * z ^ 2) := by
          rw [Real.exp_add, mul_assoc]
  have hint_vol : Integrable (fun z : ℝ => gaussianPDFReal 0 1 z * Real.exp (t * (z ^ 2 - 1)))
      volume := by
    simp_rw [h_eq_integrand]
    exact (integrable_exp_neg_mul_sq ht_pos).const_mul _
  have hint : Integrable (fun z : ℝ => Real.exp (t * (z ^ 2 - 1))) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    refine hint_vol.congr (ae_of_all _ fun z => ?_)
    simp only [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z)]
    rw [mul_comm]
  refine ⟨hint, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, h_eq_integrand, integral_const_mul, integral_gaussian (1 / 2 - t)]
  have h12t : 0 < 1 - 2 * t := by linarith [(abs_le.mp ht).2]
  have hval : (1 / Real.sqrt (2 * Real.pi) * Real.exp (-t)) * Real.sqrt (Real.pi / (1 / 2 - t)) =
      Real.exp (-t) / Real.sqrt (1 - 2 * t) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsplit : Real.pi / (1 / 2 - t) = (2 * Real.pi) / (1 - 2 * t) := by
      field_simp
    rw [hsplit, Real.sqrt_div (by positivity)]
    have hsq2 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp
  rw [hval]
  have h_scalar := scalar_exp_neg_sub_sq_le_one_sub (u := 2 * t) (by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith)
  have h_sq_le : (Real.exp (-t) / Real.sqrt (1 - 2 * t)) ^ 2 ≤ (Real.exp (2 * t ^ 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt h12t.le, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have h_mul : Real.exp (↑2 * -t) / (1 - 2 * t) ≤ Real.exp (↑2 * (2 * t ^ 2)) := by
      rw [div_le_iff₀ h12t]
      calc Real.exp (↑2 * -t)
          = Real.exp (-(2 * t) - (2 * t) ^ 2) * Real.exp (↑2 * (2 * t ^ 2)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ (1 - 2 * t) * Real.exp (↑2 * (2 * t ^ 2)) :=
            mul_le_mul_of_nonneg_right h_scalar (Real.exp_pos _).le
        _ = Real.exp (↑2 * (2 * t ^ 2)) * (1 - 2 * t) := mul_comm _ _
    exact h_mul
  exact (sq_le_sq₀ (by positivity) (Real.exp_pos _).le).mp h_sq_le

/-- Sub-exponential MGF bound for `W² - s` when `W ~ N(0, s)` and `|t| * s ≤ 1/4`. -/
lemma integral_gaussianReal_zero_sq_sub_var_exp {s : ℝ≥0} {t : ℝ}
    (ht : |t| * (s : ℝ) ≤ 1 / 4) :
    Integrable (fun w : ℝ => Real.exp (t * (w ^ 2 - (s : ℝ)))) (gaussianReal 0 s) ∧
      ∫ w : ℝ, Real.exp (t * (w ^ 2 - (s : ℝ))) ∂(gaussianReal 0 s) ≤
        Real.exp (2 * t ^ 2 * (s : ℝ) ^ 2) := by
  have hmap : gaussianReal 0 s = (gaussianReal 0 1).map (fun z => Real.sqrt (s : ℝ) * z) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; simp only [NNReal.coe_mk]; exact (Real.sq_sqrt s.2).symm
  have hts : |t * (s : ℝ)| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg s)]
    exact ht
  have h1 := integral_gaussianReal_zero_one_sq_sub_one_exp hts
  have hcomp : ∀ z : ℝ, Real.exp (t * ((Real.sqrt (s : ℝ) * z) ^ 2 - (s : ℝ))) =
      Real.exp ((t * (s : ℝ)) * (z ^ 2 - 1)) := by
    intro z
    congr 1
    rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg s)]
    ring
  rw [hmap, integrable_map_measure (by fun_prop) (by fun_prop)]
  refine ⟨?_, ?_⟩
  · simpa [Function.comp_def, hcomp] using h1.1
  · rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [hcomp]
    calc ∫ z : ℝ, Real.exp ((t * (s : ℝ)) * (z ^ 2 - 1)) ∂(gaussianReal 0 1)
        ≤ Real.exp (2 * (t * (s : ℝ)) ^ 2) := h1.2
      _ = Real.exp (2 * t ^ 2 * (s : ℝ) ^ 2) := by ring_nf

/-- A finite linear combination of independent `N(0, v)` innovations has law `N(0, v ∑ c_s²)`. -/
lemma hasLaw_linearComb_e {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t)) (he_indep : iIndepFun e P)
    {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    (S : Finset ℤ) (c : ℤ → ℝ) :
    HasLaw (fun ω => ∑ s ∈ S, c s * e s ω)
      (gaussianReal 0 ⟨(v : ℝ) * ∑ s ∈ S, (c s) ^ 2,
        mul_nonneg v.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩) P := by
  have hindep_ce : iIndepFun (fun s ω => c s * e s ω) P :=
    he_indep.comp (fun s x => c s * x) (fun s => measurable_const.mul measurable_id)
  have hmeas_ce : ∀ s, Measurable (fun ω => c s * e s ω) := fun s =>
    measurable_const.mul (he_meas s)
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, mul_zero]
    refine ⟨by fun_prop, ?_⟩
    have h0 : (fun _ : Ω => (0 : ℝ)) = fun _ => 0 := rfl
    rw [Measure.map_const, measure_univ, one_smul]
    symm
    exact gaussianReal_zero_var 0
  | @insert a S ha ih =>
    have hsum_eq : (fun ω => ∑ s ∈ insert a S, c s * e s ω) =
        (fun ω => c a * e a ω) + (fun ω => ∑ s ∈ S, c s * e s ω) := by
      ext ω; exact Finset.sum_insert ha
    let ca2 : ℝ≥0 := ⟨(c a) ^ 2, sq_nonneg _⟩
    have ha_law : HasLaw (fun ω => c a * e a ω)
        (gaussianReal 0 (ca2 * v)) P := by
      refine ⟨by fun_prop, ?_⟩
      change P.map ((fun x => c a * x) ∘ e a) = _
      rw [← Measure.map_map (by fun_prop) (he_meas a), (he_law a).map_eq,
        gaussianReal_map_const_mul, mul_zero]
      rfl
    have hind : IndepFun (fun ω => c a * e a ω) (fun ω => ∑ s ∈ S, c s * e s ω) P := by
      have h1 := hindep_ce.indepFun_finsetSum_of_notMem hmeas_ce ha
      convert h1.symm using 1
      ext ω
      simp
    have hadd_map := gaussianReal_add_gaussianReal_of_indepFun hind ha_law ih
    rw [zero_add] at hadd_map
    have hv_eq : ca2 * v +
        ⟨(v : ℝ) * ∑ s ∈ S, (c s) ^ 2,
          mul_nonneg v.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩ =
        ⟨(v : ℝ) * ∑ s ∈ insert a S, (c s) ^ 2,
          mul_nonneg v.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩ := by
      apply Subtype.ext
      change (c a) ^ 2 * (v : ℝ) + (v : ℝ) * ∑ s ∈ S, (c s) ^ 2 =
        (v : ℝ) * ∑ s ∈ insert a S, (c s) ^ 2
      rw [Finset.sum_insert ha]
      ring
    refine ⟨by fun_prop, ?_⟩
    rw [hsum_eq, hadd_map, hv_eq]

/-- Sub-exponential MGF of `U * V - E[U * V]` for finite linear combinations `U, V` of `e`. -/
lemma gaussian_prod_sub_mean_mgf_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    (S : Finset ℤ) (a b : ℤ → ℝ) {C0 : ℝ} (hC0 : 0 < C0)
    (ha_var : (v : ℝ) * ∑ s ∈ S, (a s) ^ 2 ≤ C0)
    (hb_var : (v : ℝ) * ∑ s ∈ S, (b s) ^ 2 ≤ C0)
    {t : ℝ} (ht : |t| ≤ 1 / (8 * C0)) :
    let U : Ω → ℝ := fun ω => ∑ s ∈ S, a s * e s ω
    let V : Ω → ℝ := fun ω => ∑ s ∈ S, b s * e s ω
    Integrable (fun ω => Real.exp (t * (U ω * V ω - ∫ ω', U ω' * V ω' ∂P))) P ∧
      ∫ ω, Real.exp (t * (U ω * V ω - ∫ ω', U ω' * V ω' ∂P)) ∂P ≤
        Real.exp (8 * C0 ^ 2 * t ^ 2) := by
  intro U V
  have hU_law := hasLaw_linearComb_e he_meas he_indep he_law S a
  have hV_law := hasLaw_linearComb_e he_meas he_indep he_law S b
  have hUpV_law : HasLaw (fun ω => U ω + V ω)
      (gaussianReal 0 ⟨(v : ℝ) * ∑ s ∈ S, (a s + b s) ^ 2,
        mul_nonneg v.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩) P := by
    have heq : (fun ω => U ω + V ω) = fun ω => ∑ s ∈ S, (a s + b s) * e s ω := by
      ext ω; simp only [U, V, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [heq]
    exact hasLaw_linearComb_e he_meas he_indep he_law S (fun s => a s + b s)
  have hUmV_law : HasLaw (fun ω => U ω - V ω)
      (gaussianReal 0 ⟨(v : ℝ) * ∑ s ∈ S, (a s - b s) ^ 2,
        mul_nonneg v.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩) P := by
    have heq : (fun ω => U ω - V ω) = fun ω => ∑ s ∈ S, (a s - b s) * e s ω := by
      ext ω; simp only [U, V, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ => by ring
    rw [heq]
    exact hasLaw_linearComb_e he_meas he_indep he_law S (fun s => a s - b s)
  let sPlus : ℝ≥0 := ⟨(v : ℝ) * ∑ s ∈ S, (a s + b s) ^ 2,
    mul_nonneg v.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩
  let sMinus : ℝ≥0 := ⟨(v : ℝ) * ∑ s ∈ S, (a s - b s) ^ 2,
    mul_nonneg v.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩
  have hsPlus_le : (sPlus : ℝ) ≤ 4 * C0 := by
    have hsum : ∑ s ∈ S, (a s + b s) ^ 2 ≤ 2 * (∑ s ∈ S, (a s) ^ 2 + ∑ s ∈ S, (b s) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      nlinarith [sq_nonneg (a s - b s)]
    calc (sPlus : ℝ)
        ≤ (v : ℝ) * (2 * (∑ s ∈ S, (a s) ^ 2 + ∑ s ∈ S, (b s) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum v.2
      _ = 2 * ((v : ℝ) * ∑ s ∈ S, (a s) ^ 2 + (v : ℝ) * ∑ s ∈ S, (b s) ^ 2) := by ring
      _ ≤ 2 * (C0 + C0) := by linarith
      _ = 4 * C0 := by ring
  have hsMinus_le : (sMinus : ℝ) ≤ 4 * C0 := by
    have hsum : ∑ s ∈ S, (a s - b s) ^ 2 ≤ 2 * (∑ s ∈ S, (a s) ^ 2 + ∑ s ∈ S, (b s) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      nlinarith [sq_nonneg (a s + b s)]
    calc (sMinus : ℝ)
        ≤ (v : ℝ) * (2 * (∑ s ∈ S, (a s) ^ 2 + ∑ s ∈ S, (b s) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum v.2
      _ = 2 * ((v : ℝ) * ∑ s ∈ S, (a s) ^ 2 + (v : ℝ) * ∑ s ∈ S, (b s) ^ 2) := by ring
      _ ≤ 2 * (C0 + C0) := by linarith
      _ = 4 * C0 := by ring
  have hUV_int : Integrable (fun ω => U ω * V ω) P :=
    (show MemLp U (2 : ℝ≥0∞) P from by simpa using memLp_pow_of_hasLaw_gaussianReal hU_law 2).integrable_mul
      (show MemLp V (2 : ℝ≥0∞) P from by simpa using memLp_pow_of_hasLaw_gaussianReal hV_law 2)
  have hUpV_sq_int : Integrable (fun ω => (U ω + V ω) ^ 2) P :=
    integrable_pow_of_memLp (memLp_pow_of_hasLaw_gaussianReal hUpV_law 2)
  have hUmV_sq_int : Integrable (fun ω => (U ω - V ω) ^ 2) P :=
    integrable_pow_of_memLp (memLp_pow_of_hasLaw_gaussianReal hUmV_law 2)
  have h_mean_id : ∫ ω, U ω * V ω ∂P = ((sPlus : ℝ) - (sMinus : ℝ)) / 4 := by
    have h_pol : (fun ω => U ω * V ω) =
        fun ω => ((U ω + V ω) ^ 2 - (U ω - V ω) ^ 2) / 4 := by
      ext ω; ring
    rw [h_pol, integral_div, integral_sub hUpV_sq_int hUmV_sq_int,
      integral_hasLaw_gaussianReal_sq hUpV_law, integral_hasLaw_gaussianReal_sq hUmV_law]
  have h_ptwise : ∀ ω, t * (U ω * V ω - ∫ ω', U ω' * V ω' ∂P) =
      (t / 4) * ((U ω + V ω) ^ 2 - (sPlus : ℝ)) +
        ((-t / 4) * ((U ω - V ω) ^ 2 - (sMinus : ℝ))) := by
    intro ω
    rw [h_mean_id]
    ring
  have ht2_plus : |t / 2| * (sPlus : ℝ) ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |t| / 2 * (sPlus : ℝ)
        ≤ (1 / (8 * C0)) / 2 * (4 * C0) :=
          mul_le_mul (div_le_div_of_nonneg_right ht (by norm_num)) hsPlus_le sPlus.2 (by positivity)
      _ = 1 / 4 := by field_simp; ring
  have ht2_minus : |-t / 2| * (sMinus : ℝ) ≤ 1 / 4 := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |t| / 2 * (sMinus : ℝ)
        ≤ (1 / (8 * C0)) / 2 * (4 * C0) :=
          mul_le_mul (div_le_div_of_nonneg_right ht (by norm_num)) hsMinus_le sMinus.2 (by positivity)
      _ = 1 / 4 := by field_simp; ring
  have hMGF_plus := integral_gaussianReal_zero_sq_sub_var_exp ht2_plus
  have hMGF_minus := integral_gaussianReal_zero_sq_sub_var_exp ht2_minus
  let f : Ω → ℝ := fun ω => Real.exp ((t / 4) * ((U ω + V ω) ^ 2 - (sPlus : ℝ)))
  let g : Ω → ℝ := fun ω => Real.exp ((-t / 4) * ((U ω - V ω) ^ 2 - (sMinus : ℝ)))
  have hf_meas : Measurable f := by
    have : Measurable U := Finset.measurable_fun_sum _ fun s _ =>
      measurable_const.mul (he_meas s)
    have : Measurable V := Finset.measurable_fun_sum _ fun s _ =>
      measurable_const.mul (he_meas s)
    fun_prop
  have hg_meas : Measurable g := by
    have : Measurable U := Finset.measurable_fun_sum _ fun s _ =>
      measurable_const.mul (he_meas s)
    have : Measurable V := Finset.measurable_fun_sum _ fun s _ =>
      measurable_const.mul (he_meas s)
    fun_prop
  have hf_sq_int : Integrable (fun ω => (f ω) ^ 2) P := by
    have hsq : (fun ω => (f ω) ^ 2) = fun ω =>
        Real.exp ((t / 2) * ((U ω + V ω) ^ 2 - (sPlus : ℝ))) := by
      ext ω; dsimp [f]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq]
    exact hUpV_law.integrable_comp hMGF_plus.1
  have hg_sq_int : Integrable (fun ω => (g ω) ^ 2) P := by
    have hsq : (fun ω => (g ω) ^ 2) = fun ω =>
        Real.exp ((-t / 2) * ((U ω - V ω) ^ 2 - (sMinus : ℝ))) := by
      ext ω; dsimp [g]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hsq]
    exact hUmV_law.integrable_comp hMGF_minus.1
  have hf_memLp : MemLp f 2 P := by
    rw [memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable]
    exact hf_sq_int
  have hg_memLp : MemLp g 2 P := by
    rw [memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable]
    exact hg_sq_int
  have hfg_int : Integrable (fun ω => f ω * g ω) P := hf_memLp.integrable_mul hg_memLp
  have hfg_eq : (fun ω => Real.exp (t * (U ω * V ω - ∫ ω', U ω' * V ω' ∂P))) =
      fun ω => f ω * g ω := by
    ext ω
    dsimp [f, g]
    rw [← Real.exp_add, h_ptwise]
  rw [hfg_eq]
  refine ⟨hfg_int, ?_⟩
  have h22 : Real.HolderConjugate 2 2 := by
    have h := Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 2)
    rwa [show (Real.conjExponent 2 : ℝ) = 2 by rw [Real.conjExponent]; norm_num] at h
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg h22
    (ae_of_all _ fun ω => (Real.exp_pos _).le) (ae_of_all _ fun ω => (Real.exp_pos _).le)
    (by convert hf_memLp using 1; norm_num) (by convert hg_memLp using 1; norm_num)
  have hf_val : ∫ ω, f ω ^ (2 : ℝ) ∂P ≤ Real.exp (2 * (t / 2) ^ 2 * (sPlus : ℝ) ^ 2) := by
    have h_eq1 : (fun ω => f ω ^ (2 : ℝ)) = fun ω =>
        Real.exp ((t / 2) * ((U ω + V ω) ^ 2 - (sPlus : ℝ))) := by
      ext ω; dsimp [f]; rw [Real.rpow_two, ← Real.exp_nat_mul]; congr 1; ring
    rw [h_eq1]
    have hcomp := hUpV_law.integral_comp (f := fun w => Real.exp ((t / 2) * (w ^ 2 - (sPlus : ℝ))))
      (by fun_prop)
    simpa [Function.comp_def] using hcomp.le.trans hMGF_plus.2
  have hg_val : ∫ ω, g ω ^ (2 : ℝ) ∂P ≤ Real.exp (2 * (-t / 2) ^ 2 * (sMinus : ℝ) ^ 2) := by
    have h_eq1 : (fun ω => g ω ^ (2 : ℝ)) = fun ω =>
        Real.exp ((-t / 2) * ((U ω - V ω) ^ 2 - (sMinus : ℝ))) := by
      ext ω; dsimp [g]; rw [Real.rpow_two, ← Real.exp_nat_mul]; congr 1; ring
    rw [h_eq1]
    have hcomp := hUmV_law.integral_comp (f := fun w => Real.exp ((-t / 2) * (w ^ 2 - (sMinus : ℝ))))
      (by fun_prop)
    simpa [Function.comp_def] using hcomp.le.trans hMGF_minus.2
  have hf_bound : (∫ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ Real.exp (4 * C0 ^ 2 * t ^ 2) := by
    calc (∫ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)
        ≤ (Real.exp (2 * (t / 2) ^ 2 * (sPlus : ℝ) ^ 2)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (Real.exp_pos _).le _)
            hf_val (by norm_num)
      _ = Real.exp ((2 * (t / 2) ^ 2 * (sPlus : ℝ) ^ 2) * (1 / 2)) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (4 * C0 ^ 2 * t ^ 2) := by
          rw [Real.exp_le_exp]
          have hs2 : (sPlus : ℝ) ^ 2 ≤ (4 * C0) ^ 2 := pow_le_pow_left₀ sPlus.2 hsPlus_le 2
          nlinarith [sq_nonneg t]
  have hg_bound : (∫ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ Real.exp (4 * C0 ^ 2 * t ^ 2) := by
    calc (∫ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)
        ≤ (Real.exp (2 * (-t / 2) ^ 2 * (sMinus : ℝ) ^ 2)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (Real.exp_pos _).le _)
            hg_val (by norm_num)
      _ = Real.exp ((2 * (-t / 2) ^ 2 * (sMinus : ℝ) ^ 2) * (1 / 2)) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (4 * C0 ^ 2 * t ^ 2) := by
          rw [Real.exp_le_exp]
          have hs2 : (sMinus : ℝ) ^ 2 ≤ (4 * C0) ^ 2 := pow_le_pow_left₀ sMinus.2 hsMinus_le 2
          nlinarith [sq_nonneg t]
  calc ∫ ω, f ω * g ω ∂P
      ≤ (∫ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * (∫ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := hCS
    _ ≤ Real.exp (4 * C0 ^ 2 * t ^ 2) * Real.exp (4 * C0 ^ 2 * t ^ 2) :=
        mul_le_mul hf_bound hg_bound (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
          (Real.exp_pos _).le
    _ = Real.exp (8 * C0 ^ 2 * t ^ 2) := by rw [← Real.exp_add]; congr 1; ring

/-- Congruence-class block Chernoff bound for sample cross-products of short-memory Gaussian sums.
Each term `U t * V t - E[U t * V t]` uses innovations only in `Ioc (t - B, t + 1]`. -/
lemma gaussian_prod_block_chernoff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    (B K T : ℕ) (a b : ℕ → ℤ → ℝ) {C0 ε : ℝ} (hC0 : 0 < C0) (hε : 0 < ε)
    (hN : B + 1 ≤ T - K)
    (ha_var : ∀ t ∈ Finset.Ico K T,
      (v : ℝ) * ∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), (a t s) ^ 2 ≤ C0)
    (hb_var : ∀ t ∈ Finset.Ico K T,
      (v : ℝ) * ∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), (b t s) ^ 2 ≤ C0) :
    let W : ℕ → Finset ℤ := fun t => Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1)
    let U : ℕ → Ω → ℝ := fun t ω => ∑ s ∈ W t, a t s * e s ω
    let V : ℕ → Ω → ℝ := fun t ω => ∑ s ∈ W t, b t s * e s ω
    let Y : ℕ → Ω → ℝ := fun t ω => U t ω * V t ω - ∫ ω', U t ω' * V t ω' ∂P
    P.real {ω | ε ≤ |(∑ t ∈ Finset.Ico K T, Y t ω) / ((T - K : ℕ) : ℝ)|} ≤
      2 * ((B + 1 : ℕ) : ℝ) * Real.exp
        (- min (ε ^ 2 / (64 * C0 ^ 2)) (ε / (16 * C0)) *
          (((T - K : ℕ) : ℝ) / (2 * ((B + 1 : ℕ) : ℝ)))) := by
  intro W U V Y
  let N : ℕ := T - K
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos B) hN
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let M : ℕ := B + 1
  have hM_pos : 0 < M := Nat.succ_pos B
  have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have h_mod_step : ∀ {t1 t2 : ℕ}, t1 < t2 → t1 % M = t2 % M → t1 + M ≤ t2 := by
    intro t1 t2 hlt hmod
    have h1 : M * (t1 / M) + t1 % M = t1 := Nat.div_add_mod t1 M
    have h2 : M * (t2 / M) + t2 % M = t2 := Nat.div_add_mod t2 M
    have hd : t1 / M + 1 ≤ t2 / M := by
      by_contra hle
      push Not at hle
      have hmul : M * (t2 / M) ≤ M * (t1 / M) := Nat.mul_le_mul_left M (by omega)
      omega
    have hmul : M * (t1 / M + 1) ≤ M * (t2 / M) := Nat.mul_le_mul_left M hd
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  let S : Fin M → Finset ℕ := fun r => (Finset.Ico K T).filter (fun t => t % M = r.1)
  have h_disj : ∀ r : Fin M, ∀ t1 ∈ S r, ∀ t2 ∈ S r, t1 ≠ t2 → Disjoint (W t1) (W t2) := by
    intro r t1 ht1 t2 ht2 hne
    rw [Finset.mem_filter] at ht1 ht2
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [W, Finset.mem_Ioc] at hs1 hs2
    have hmod : t1 % M = t2 % M := ht1.2.trans ht2.2.symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : t1 + M ≤ t2 := h_mod_step hlt hmod
      omega
    · have hstep : t2 + M ≤ t1 := h_mod_step hgt hmod.symm
      omega
  have hS_card : ∀ r : Fin M, (S r).card ≤ 2 * (N / M) := by
    intro r
    have hinj : (S r).card ≤ N / M + 1 := by
      let f : ℕ → ℕ := fun t => (t - K) / M
      calc (S r).card
          = ((S r).image f).card := by
            symm
            refine Finset.card_image_of_injOn ?_
            intro t1 ht1 t2 ht2 heq
            rw [Finset.mem_coe] at ht1 ht2
            by_contra hne
            have h1 := (Finset.mem_filter.mp ht1).1
            have h2 := (Finset.mem_filter.mp ht2).1
            rw [Finset.mem_Ico] at h1 h2
            have hmod := ((Finset.mem_filter.mp ht1).2).trans ((Finset.mem_filter.mp ht2).2).symm
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hstep : t1 + M ≤ t2 := h_mod_step hlt hmod
              have hdiv : (t1 - K) / M + 1 ≤ (t2 - K) / M := by
                have : (t1 - K + M) / M ≤ (t2 - K) / M := Nat.div_le_div_right (by omega)
                rwa [Nat.add_div_right _ hM_pos] at this
              dsimp [f] at heq
              omega
            · have hstep : t2 + M ≤ t1 := h_mod_step hgt hmod.symm
              have hdiv : (t2 - K) / M + 1 ≤ (t1 - K) / M := by
                have : (t2 - K + M) / M ≤ (t1 - K) / M := Nat.div_le_div_right (by omega)
                rwa [Nat.add_div_right _ hM_pos] at this
              dsimp [f] at heq
              omega
        _ ≤ (Finset.range (N / M + 1)).card := by
            refine Finset.card_le_card ?_
            intro q hq
            rw [Finset.mem_image] at hq
            obtain ⟨t, ht, rfl⟩ := hq
            have h1 := (Finset.mem_filter.mp ht).1
            rw [Finset.mem_Ico] at h1
            rw [Finset.mem_range]
            dsimp [f]
            have : t - K < N := by omega
            have : (t - K) / M ≤ N / M := Nat.div_le_div_right (by omega)
            omega
        _ = N / M + 1 := Finset.card_range _
    have h1_le : 1 ≤ N / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by dsimp [M, N]; omega)
    omega
  have hS_card_real : ∀ r : Fin M, ((S r).card : ℝ) ≤ 2 * ((N : ℝ) / (M : ℝ)) := by
    intro r
    have h1 : ((S r).card : ℝ) ≤ 2 * ((N / M : ℕ) : ℝ) := by exact_mod_cast hS_card r
    have h2 : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_real]
      exact_mod_cast Nat.div_mul_le_self N M
    linarith
  have h_block_mgf : ∀ (r : Fin M) (A : Finset ℕ), A ⊆ S r → ∀ {u : ℝ}, |u| ≤ 1 / (8 * C0) →
      Integrable (fun ω => Real.exp (u * ∑ t ∈ A, Y t ω)) P ∧
        ∫ ω, Real.exp (u * ∑ t ∈ A, Y t ω) ∂P ≤ Real.exp ((A.card : ℝ) * (8 * C0 ^ 2 * u ^ 2)) := by
    intro r A hAS u hu
    induction A using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, mul_zero, Real.exp_zero, Finset.card_empty, Nat.cast_zero,
        zero_mul, integrable_const, integral_const, smul_eq_mul, mul_one, probReal_univ]
      exact ⟨trivial, le_rfl⟩
    | @insert t0 A ht0 ih =>
      have ht0S : t0 ∈ S r := hAS (Finset.mem_insert_self t0 A)
      have hAS' : A ⊆ S r := Finset.Subset.trans (Finset.subset_insert t0 A) hAS
      obtain ⟨ih_int, ih_le⟩ := ih hAS'
      have ht0_Ico : t0 ∈ Finset.Ico K T := (Finset.mem_filter.mp ht0S).1
      have h1 := gaussian_prod_sub_mean_mgf_le he_meas he_indep he_law (W t0) (a t0) (b t0) hC0
        (ha_var t0 ht0_Ico) (hb_var t0 ht0_Ico) hu
      have hdisj_bi : Disjoint (W t0) (A.biUnion W) := by
        rw [Finset.disjoint_biUnion_right]
        intro t htA
        exact h_disj r t0 ht0S t (hAS' htA) (fun heq => ht0 (heq ▸ htA))
      have hind_blocks := he_indep.indepFun_finset (W t0) (A.biUnion W) hdisj_bi he_meas
      let Φ1 : (W t0 → ℝ) → ℝ := fun z =>
        Real.exp (u * ((∑ s : W t0, a t0 s * z s) * (∑ s : W t0, b t0 s * z s) -
          ∫ ω', U t0 ω' * V t0 ω' ∂P))
      let Φ2 : (A.biUnion W → ℝ) → ℝ := fun z =>
        Real.exp (u * ∑ t : A,
          ((∑ s : W t.1, a t.1 s * z ⟨s.1, Finset.mem_biUnion.mpr ⟨t.1, t.2, s.2⟩⟩) *
            (∑ s : W t.1, b t.1 s * z ⟨s.1, Finset.mem_biUnion.mpr ⟨t.1, t.2, s.2⟩⟩) -
            ∫ ω', U t.1 ω' * V t.1 ω' ∂P))
      have hΦ1_meas : Measurable Φ1 := by fun_prop
      have hΦ2_meas : Measurable Φ2 := by fun_prop
      have hind_exp : IndepFun (fun ω => Real.exp (u * Y t0 ω))
          (fun ω => Real.exp (u * ∑ t ∈ A, Y t ω)) P := by
        have hc := hind_blocks.comp hΦ1_meas hΦ2_meas
        have hcomp1 : Φ1 ∘ (fun ω (i : W t0) => e i ω) = fun ω => Real.exp (u * Y t0 ω) := by
          ext ω
          simp only [Function.comp_def, Φ1, Y, U, V]
          congr 2
          rw [Finset.sum_coe_sort (W t0) (fun s => a t0 s * e s ω),
            Finset.sum_coe_sort (W t0) (fun s => b t0 s * e s ω)]
        have hcomp2 : Φ2 ∘ (fun ω (i : A.biUnion W) => e i ω) =
            fun ω => Real.exp (u * ∑ t ∈ A, Y t ω) := by
          ext ω
          simp only [Function.comp_def, Φ2, Y, U, V]
          congr 2
          rw [← Finset.sum_coe_sort A]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_coe_sort (W t.1) (fun s => a t.1 s * e s ω),
            Finset.sum_coe_sort (W t.1) (fun s => b t.1 s * e s ω)]
        rwa [hcomp1, hcomp2] at hc
      have hsum_exp : (fun ω => Real.exp (u * ∑ t ∈ insert t0 A, Y t ω)) =
          (fun ω => Real.exp (u * Y t0 ω)) * (fun ω => Real.exp (u * ∑ t ∈ A, Y t ω)) := by
        ext ω
        simp only [Pi.mul_apply, Finset.sum_insert ht0, mul_add, Real.exp_add]
      rw [hsum_exp]
      refine ⟨hind_exp.integrable_mul h1.1 ih_int, ?_⟩
      have hprod := hind_exp.integral_mul_eq_mul_integral
        h1.1.aestronglyMeasurable ih_int.aestronglyMeasurable
      change ∫ ω, ((fun ω => Real.exp (u * Y t0 ω)) *
        (fun ω => Real.exp (u * ∑ t ∈ A, Y t ω))) ω ∂P ≤ _
      rw [hprod]
      calc (∫ ω, Real.exp (u * Y t0 ω) ∂P) * (∫ ω, Real.exp (u * ∑ t ∈ A, Y t ω) ∂P)
          ≤ Real.exp (8 * C0 ^ 2 * u ^ 2) * Real.exp ((A.card : ℝ) * (8 * C0 ^ 2 * u ^ 2)) :=
            mul_le_mul h1.2 ih_le (integral_nonneg fun _ => (Real.exp_pos _).le)
              (Real.exp_pos _).le
        _ = Real.exp (((insert t0 A).card : ℝ) * (8 * C0 ^ 2 * u ^ 2)) := by
            rw [← Real.exp_add, Finset.card_insert_of_notMem ht0, Nat.cast_add, Nat.cast_one]
            congr 1; ring
  let δ : ℝ := (N : ℝ) * ε / (M : ℝ)
  have hδ_pos : 0 < δ := by positivity
  let rate : ℝ := min (ε ^ 2 / (64 * C0 ^ 2)) (ε / (16 * C0)) * ((N : ℝ) / (2 * (M : ℝ)))
  have h_class_tail : ∀ r : Fin M,
      P.real {ω | δ ≤ |∑ t ∈ S r, Y t ω|} ≤ 2 * Real.exp (-rate) := by
    intro r
    by_cases hSr0 : (S r).card = 0
    · have hS_empty : S r = ∅ := Finset.card_eq_zero.mp hSr0
      have h_empty_set : {ω | δ ≤ |∑ t ∈ S r, Y t ω|} = ∅ := by
        ext ω; simp [hS_empty, hδ_pos]
      rw [h_empty_set, measureReal_empty]
      positivity
    · have hSr_pos : 0 < ((S r).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hSr0)
      let c_r : ℝ := ((S r).card : ℝ) * (8 * C0 ^ 2)
      have hcr_pos : 0 < c_r := by positivity
      let u0 : ℝ := min (δ / (2 * c_r)) (1 / (8 * C0))
      have hu0_pos : 0 < u0 := lt_min (by positivity) (by positivity)
      have hu0_abs : |u0| ≤ 1 / (8 * C0) := by
        rw [abs_of_pos hu0_pos]
        exact min_le_right _ _
      have hu0_neg_abs : |-u0| ≤ 1 / (8 * C0) := by rwa [abs_neg]
      have h_exp_pos_bound : -u0 * δ + c_r * u0 ^ 2 ≤ -rate := by
        have h_quad : c_r * u0 ^ 2 ≤ (u0 * δ) / 2 := by
          have hu_le : u0 ≤ δ / (2 * c_r) := min_le_left _ _
          have h1 : u0 * (2 * c_r) ≤ δ := (le_div_iff₀ (by positivity)).mp hu_le
          nlinarith [hu0_pos.le]
        have h_half : -u0 * δ + c_r * u0 ^ 2 ≤ -(u0 * δ) / 2 := by linarith
        have h_u0_ge : min (δ / (2 * c_r)) (1 / (8 * C0)) * δ / 2 ≥ rate := by
          dsimp [rate]
          have h_left : (δ / (2 * c_r)) * δ / 2 ≥ (ε ^ 2 / (64 * C0 ^ 2)) * ((N : ℝ) / (2 * (M : ℝ))) := by
            have hc_le : c_r ≤ (2 * ((N : ℝ) / (M : ℝ))) * (8 * C0 ^ 2) :=
              mul_le_mul_of_nonneg_right (hS_card_real r) (by positivity)
            calc (δ / (2 * c_r)) * δ / 2
                = δ ^ 2 / (4 * c_r) := by ring
              _ ≥ δ ^ 2 / (4 * ((2 * ((N : ℝ) / (M : ℝ))) * (8 * C0 ^ 2))) := by
                  gcongr
              _ = (ε ^ 2 / (64 * C0 ^ 2)) * ((N : ℝ) / (M : ℝ)) := by
                  dsimp [δ]; field_simp; ring
              _ ≥ (ε ^ 2 / (64 * C0 ^ 2)) * ((N : ℝ) / (2 * (M : ℝ))) := by
                  have : (N : ℝ) / (2 * (M : ℝ)) ≤ (N : ℝ) / (M : ℝ) := by
                    rw [div_le_div_iff_of_pos_left hN_real (by positivity) hM_real]; linarith
                  exact mul_le_mul_of_nonneg_left this (by positivity)
          have h_right : (1 / (8 * C0)) * δ / 2 = (ε / (16 * C0)) * ((N : ℝ) / (M : ℝ)) := by
            dsimp [δ]; field_simp; ring
          have h_right2 : (1 / (8 * C0)) * δ / 2 ≥ (ε / (16 * C0)) * ((N : ℝ) / (2 * (M : ℝ))) := by
            rw [h_right]
            have : (N : ℝ) / (2 * (M : ℝ)) ≤ (N : ℝ) / (M : ℝ) := by
              rw [div_le_div_iff_of_pos_left hN_real (by positivity) hM_real]; linarith
            exact mul_le_mul_of_nonneg_left this (by positivity)
          rcases min_cases (δ / (2 * c_r)) (1 / (8 * C0)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin]
            exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h_left
          · rw [hmin]
            exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans h_right2
        linarith
      have h_upper : P.real {ω | δ ≤ ∑ t ∈ S r, Y t ω} ≤ Real.exp (-rate) := by
        obtain ⟨hint, hmgf⟩ := h_block_mgf r (S r) Subset.rfl hu0_abs
        have hmarkov := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun ω => (Real.exp_pos (u0 * ∑ t ∈ S r, Y t ω)).le) hint (Real.exp (u0 * δ))
        have hset : {ω | Real.exp (u0 * δ) ≤ Real.exp (u0 * ∑ t ∈ S r, Y t ω)} =
            {ω | δ ≤ ∑ t ∈ S r, Y t ω} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
          exact mul_le_mul_iff_right₀ hu0_pos
        rw [hset] at hmarkov
        have hmul : Real.exp (u0 * δ) * P.real {ω | δ ≤ ∑ t ∈ S r, Y t ω} ≤
            Real.exp (((S r).card : ℝ) * (8 * C0 ^ 2 * u0 ^ 2)) := hmarkov.trans hmgf
        have hle : P.real {ω | δ ≤ ∑ t ∈ S r, Y t ω} ≤
            Real.exp (((S r).card : ℝ) * (8 * C0 ^ 2 * u0 ^ 2)) / Real.exp (u0 * δ) :=
          (le_div_iff₀' (Real.exp_pos _)).mpr hmul
        rw [← Real.exp_sub] at hle
        refine hle.trans ?_
        rw [Real.exp_le_exp]
        have heq : ((S r).card : ℝ) * (8 * C0 ^ 2 * u0 ^ 2) - u0 * δ = -u0 * δ + c_r * u0 ^ 2 := by
          dsimp [c_r]; ring
        rwa [heq]
      have h_lower : P.real {ω | δ ≤ -(∑ t ∈ S r, Y t ω)} ≤ Real.exp (-rate) := by
        obtain ⟨hint, hmgf⟩ := h_block_mgf r (S r) Subset.rfl hu0_neg_abs
        have hmarkov := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun ω => (Real.exp_pos (-u0 * ∑ t ∈ S r, Y t ω)).le) hint (Real.exp (u0 * δ))
        have hset : {ω | Real.exp (u0 * δ) ≤ Real.exp (-u0 * ∑ t ∈ S r, Y t ω)} =
            {ω | δ ≤ -(∑ t ∈ S r, Y t ω)} := by
          ext ω
          simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
          constructor
          · intro h; nlinarith
          · intro h; nlinarith
        rw [hset] at hmarkov
        have hmul : Real.exp (u0 * δ) * P.real {ω | δ ≤ -(∑ t ∈ S r, Y t ω)} ≤
            Real.exp (((S r).card : ℝ) * (8 * C0 ^ 2 * (-u0) ^ 2)) := hmarkov.trans hmgf
        have hle : P.real {ω | δ ≤ -(∑ t ∈ S r, Y t ω)} ≤
            Real.exp (((S r).card : ℝ) * (8 * C0 ^ 2 * (-u0) ^ 2)) / Real.exp (u0 * δ) :=
          (le_div_iff₀' (Real.exp_pos _)).mpr hmul
        rw [← Real.exp_sub] at hle
        refine hle.trans ?_
        rw [Real.exp_le_exp]
        have heq : ((S r).card : ℝ) * (8 * C0 ^ 2 * (-u0) ^ 2) - u0 * δ = -u0 * δ + c_r * u0 ^ 2 := by
          dsimp [c_r]; ring
        rwa [heq]
      have hsub : {ω | δ ≤ |∑ t ∈ S r, Y t ω|} ⊆
          {ω | δ ≤ ∑ t ∈ S r, Y t ω} ∪ {ω | δ ≤ -(∑ t ∈ S r, Y t ω)} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        rcases le_abs.mp hω with h | h
        · exact Or.inl h
        · exact Or.inr h
      calc P.real {ω | δ ≤ |∑ t ∈ S r, Y t ω|}
          ≤ P.real ({ω | δ ≤ ∑ t ∈ S r, Y t ω} ∪ {ω | δ ≤ -(∑ t ∈ S r, Y t ω)}) :=
            measureReal_mono hsub
        _ ≤ P.real {ω | δ ≤ ∑ t ∈ S r, Y t ω} + P.real {ω | δ ≤ -(∑ t ∈ S r, Y t ω)} :=
            measureReal_union_le _ _
        _ ≤ Real.exp (-rate) + Real.exp (-rate) := add_le_add h_upper h_lower
        _ = 2 * Real.exp (-rate) := by ring
  have h_sum_split : ∀ ω, ∑ t ∈ Finset.Ico K T, Y t ω = ∑ r : Fin M, ∑ t ∈ S r, Y t ω := by
    intro ω
    have h_fiber : ∑ t ∈ Finset.Ico K T, Y t ω =
        ∑ r ∈ Finset.range M, ∑ t ∈ (Finset.Ico K T).filter (fun t => t % M = r), Y t ω := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun t _ => ?_) _
      rw [Finset.mem_range]
      exact Nat.mod_lt t hM_pos
    rw [h_fiber, ← Fin.sum_univ_eq_sum_range]
  have h_union_sub : {ω | ε ≤ |(∑ t ∈ Finset.Ico K T, Y t ω) / (N : ℝ)|} ⊆
      ⋃ r : Fin M, {ω | δ ≤ |∑ t ∈ S r, Y t ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    rw [abs_div, abs_of_pos hN_real, le_div_iff₀ hN_real] at hω
    rw [h_sum_split] at hω
    by_contra hnone
    push Not at hnone
    have hsum_lt : |∑ r : Fin M, ∑ t ∈ S r, Y t ω| < ε * (N : ℝ) := by
      calc |∑ r : Fin M, ∑ t ∈ S r, Y t ω|
          ≤ ∑ r : Fin M, |∑ t ∈ S r, Y t ω| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _r : Fin M, δ := by
            refine Finset.sum_lt_sum (fun r _ => (hnone r).le) ?_
            exact ⟨⟨0, hM_pos⟩, Finset.mem_univ _, hnone ⟨0, hM_pos⟩⟩
        _ = (M : ℝ) * δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ε * (N : ℝ) := by dsimp [δ]; field_simp
    linarith
  calc P.real {ω | ε ≤ |(∑ t ∈ Finset.Ico K T, Y t ω) / (N : ℝ)|}
      ≤ P.real (⋃ r : Fin M, {ω | δ ≤ |∑ t ∈ S r, Y t ω|}) := measureReal_mono h_union_sub
    _ ≤ ∑ r : Fin M, P.real {ω | δ ≤ |∑ t ∈ S r, Y t ω|} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _r : Fin M, (2 * Real.exp (-rate)) := Finset.sum_le_sum fun r _ => h_class_tail r
    _ = (M : ℝ) * (2 * Real.exp (-rate)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 2 * ((B + 1 : ℕ) : ℝ) * Real.exp
          (- min (ε ^ 2 / (64 * C0 ^ 2)) (ε / (16 * C0)) *
            (((T - K : ℕ) : ℝ) / (2 * ((B + 1 : ℕ) : ℝ)))) := by
        dsimp [M, rate, N]
        rw [neg_mul]
        ring

end GaussianConcentration

section CommonRowOLS

/-- Common-row lag order `L_T = ⌈c * log T⌉`. -/
noncomputable def ingWeiLag (c : ℝ) (T : ℕ) : ℕ :=
  Nat.ceil (c * Real.log T)

/-- Common-row warm-up origin `K_T = ⌊T ^ (1 / (2 + ε))⌋`. -/
noncomputable def ingWeiOrigin (ε : ℝ) (T : ℕ) : ℕ :=
  Nat.floor ((T : ℝ) ^ (1 / (2 + ε)))

/-- Common-row sample size `N_T = T - K_T`. -/
noncomputable def ingWeiSampleSize (ε : ℝ) (T : ℕ) : ℕ :=
  T - ingWeiOrigin ε T

/-- Lag vector `X_t = (x_t, x_{t-1}, ..., x_{t - L + 1})`. -/
def lagVec {Ω : Type*} (x : ℤ → Ω → ℝ) (L : ℕ) (t : ℤ) (ω : Ω) : Fin L → ℝ :=
  fun i => x (t - (i : ℕ)) ω

/-- Common-row sample Gram matrix `Γ̂_T = N_T⁻¹ ∑_{t ∈ [K_T, T)} X_t X_tᵀ`. -/
noncomputable def sampleGram {Ω : Type*} (x : ℤ → Ω → ℝ) (c ε : ℝ) (T : ℕ) (ω : Ω) :
    Matrix (Fin (ingWeiLag c T)) (Fin (ingWeiLag c T)) ℝ :=
  fun i j => (∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T,
    x ((t : ℤ) - (i : ℕ)) ω * x ((t : ℤ) - (j : ℕ)) ω) / ((ingWeiSampleSize ε T : ℕ) : ℝ)

/-- Common-row sample score vector `v_T = N_T⁻¹ ∑_{t ∈ [K_T, T)} X_t x_{t+1}`. -/
noncomputable def sampleScore {Ω : Type*} (x : ℤ → Ω → ℝ) (c ε : ℝ) (T : ℕ) (ω : Ω) :
    Fin (ingWeiLag c T) → ℝ :=
  fun i => (∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T,
    x ((t : ℤ) - (i : ℕ)) ω * x ((t : ℤ) + 1) ω) / ((ingWeiSampleSize ε T : ℕ) : ℝ)

/-- Ing & Wei (2005) Eq. (2.4)/(2.7) good screening event:
`λ_min(Γ̂_T) ≥ v/8` (as Rayleigh floor) and `‖Γ̂_T⁻¹ v_T‖₂ ≤ R_cut`. -/
def ingWeiGoodEvent {Ω : Type*} (x : ℤ → Ω → ℝ) (c ε R_cut v : ℝ) (T : ℕ) (ω : Ω) : Prop :=
  MinEigFloor (sampleGram x c ε T ω) (v / 8) ∧
    vecNorm ((sampleGram x c ε T ω)⁻¹ *ᵥ (sampleScore x c ε T ω)) ≤ R_cut

/-- Screened common-row OLS coefficient vector `φ̂_T`. -/
noncomputable def ingWeiFit {Ω : Type*} (x : ℤ → Ω → ℝ) (c ε R_cut v : ℝ) (T : ℕ) (ω : Ω) :
    Fin (ingWeiLag c T) → ℝ := by
  classical
  exact if ingWeiGoodEvent x c ε R_cut v T ω then
    (sampleGram x c ε T ω)⁻¹ *ᵥ (sampleScore x c ε T ω)
  else 0

/-- Screened common-row `AR(L_T)` predictor `x̂_{T+1} = φ̂_T ⬝ X_T`. -/
noncomputable def ingWeiPred {Ω : Type*} (x : ℤ → Ω → ℝ) (c ε R_cut v : ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  ingWeiFit x c ε R_cut v T ω ⬝ᵥ lagVec x (ingWeiLag c T) (T : ℤ) ω

/-- Population `L`-lag score vector `(γ_L)_i = γ(i + 1)`. -/
noncomputable def popScore (ψ : ℕ → ℝ) (v : ℝ) (L : ℕ) : Fin L → ℝ :=
  fun i => lagCov ψ v ((i : ℤ) + 1)

/-- Population `AR(L)` linear projection coefficients `φ_L = Γ_L⁻¹ γ_L`. -/
noncomputable def popARProj (ψ : ℕ → ℝ) (v : ℝ) (L : ℕ) : Fin L → ℝ :=
  (popGram ψ v L)⁻¹ *ᵥ popScore ψ v L

lemma sampleGram_transpose {Ω : Type*} (x : ℤ → Ω → ℝ) (c ε : ℝ) (T : ℕ) (ω : Ω) :
    (sampleGram x c ε T ω)ᵀ = sampleGram x c ε T ω := by
  ext i j
  simp only [transpose_apply, sampleGram]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma vecNorm_ingWeiFit_le {Ω : Type*} (x : ℤ → Ω → ℝ) (c ε R_cut v : ℝ)
    (hR : 0 ≤ R_cut) (T : ℕ) (ω : Ω) :
    vecNorm (ingWeiFit x c ε R_cut v T ω) ≤ R_cut := by
  classical
  dsimp [ingWeiFit]
  split_ifs with h
  · exact h.2
  · simpa [vecNorm, dotProduct] using hR

lemma minEigFloor_iff_rat {L : ℕ} (M : Matrix (Fin L) (Fin L) ℝ) (c : ℝ) :
    MinEigFloor M c ↔
      ∀ q : Fin L → ℚ,
        c * ((fun i => (q i : ℝ)) ⬝ᵥ (fun i => (q i : ℝ))) ≤
          (fun i => (q i : ℝ)) ⬝ᵥ (M *ᵥ (fun i => (q i : ℝ))) := by
  constructor
  · intro h q
    exact h (fun i => (q i : ℝ))
  · intro h u
    have hq : ∀ i : Fin L, ∀ n : ℕ, ∃ r : ℚ, u i - 1 / ((n : ℝ) + 1) < (r : ℝ) ∧
        (r : ℝ) < u i + 1 / ((n : ℝ) + 1) := fun i n =>
      exists_rat_btwn (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    choose q hq_lo hq_hi using hq
    have h_tend : ∀ i : Fin L, Tendsto (fun n : ℕ => (q i n : ℝ)) atTop (𝓝 (u i)) := by
      intro i
      refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun n hn => ?_⟩
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) < δ := by
        have hN_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2 : 1 / δ < (n : ℝ) + 1 := hN.trans (by exact_mod_cast (by omega : N < n + 1))
        rw [div_lt_iff₀ hN_pos]
        rw [div_lt_iff₀ hδ] at h2
        linarith
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hq_lo i n, hq_hi i n]
    have h_lhs : Tendsto (fun n : ℕ => c * ((fun i => (q i n : ℝ)) ⬝ᵥ (fun i => (q i n : ℝ))))
        atTop (𝓝 (c * (u ⬝ᵥ u))) := by
      simp only [dotProduct]
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ => ?_)
      exact (h_tend i).mul (h_tend i)
    have h_rhs : Tendsto (fun n : ℕ =>
        (fun i => (q i n : ℝ)) ⬝ᵥ (M *ᵥ (fun i => (q i n : ℝ))))
        atTop (𝓝 (u ⬝ᵥ (M *ᵥ u))) := by
      simp only [dotProduct, mulVec]
      refine tendsto_finsetSum _ fun i _ => (h_tend i).mul ?_
      exact tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (h_tend j)
    exact le_of_tendsto_of_tendsto' h_lhs h_rhs fun n => h (fun i => q i n)

lemma measurableSet_minEigFloor {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {M : Ω → Matrix (Fin L) (Fin L) ℝ} (hM : ∀ i j, Measurable (fun ω => M ω i j)) (c : ℝ) :
    MeasurableSet {ω | MinEigFloor (M ω) c} := by
  have heq : {ω | MinEigFloor (M ω) c} =
      ⋂ q : Fin L → ℚ, {ω | c * ((fun i => (q i : ℝ)) ⬝ᵥ (fun i => (q i : ℝ))) ≤
        (fun i => (q i : ℝ)) ⬝ᵥ (M ω *ᵥ (fun i => (q i : ℝ)))} := by
    ext ω
    simp [minEigFloor_iff_rat]
  rw [heq]
  refine MeasurableSet.iInter fun q => ?_
  have hmeas_rhs : Measurable (fun ω =>
      (fun i => (q i : ℝ)) ⬝ᵥ (M ω *ᵥ (fun i => (q i : ℝ)))) := by
    simp only [dotProduct, mulVec]
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    exact Finset.measurable_sum _ fun j _ => (hM i j).mul measurable_const
  exact measurableSet_le measurable_const hmeas_rhs

lemma measurable_matrix_det {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {M : Ω → Matrix (Fin L) (Fin L) ℝ} (hM : ∀ i j, Measurable (fun ω => M ω i j)) :
    Measurable (fun ω => (M ω).det) := by
  simp_rw [Matrix.det_apply']
  refine Finset.measurable_sum _ fun σ _ => ?_
  have hprod : Measurable (fun ω => ∏ i : Fin L, M ω (σ i) i) :=
    Finset.measurable_prod _ fun i _ => hM (σ i) i
  have hsmul : Measurable (fun ω => (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin L, M ω (σ i) i)) :=
    hprod.const_smul (Equiv.Perm.sign σ : ℤ)
  simpa [Units.smul_def] using hsmul

lemma measurable_matrix_inv {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    {M : Ω → Matrix (Fin L) (Fin L) ℝ} (hM : ∀ i j, Measurable (fun ω => M ω i j))
    (i j : Fin L) : Measurable (fun ω => (M ω)⁻¹ i j) := by
  have h_eq : (fun ω => (M ω)⁻¹ i j) =
      fun ω => ((M ω).det)⁻¹ * ((M ω).updateRow j (Pi.single i (1 : ℝ))).det := by
    ext ω
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
      Matrix.adjugate_apply]
  rw [h_eq]
  refine (measurable_matrix_det hM).inv.mul (measurable_matrix_det fun a b => ?_)
  by_cases ha : a = j
  · subst ha
    simp only [Matrix.updateRow_self]
    exact measurable_const
  · simp only [Matrix.updateRow_apply, ha, ↓reduceIte]
    exact hM a b

lemma measurable_sampleGram {Ω : Type*} [MeasurableSpace Ω] {x : ℤ → Ω → ℝ}
    (hx : ∀ t, Measurable (x t)) (c ε : ℝ) (T : ℕ) (i j : Fin (ingWeiLag c T)) :
    Measurable (fun ω => sampleGram x c ε T ω i j) := by
  dsimp [sampleGram]
  exact (Finset.measurable_sum _ fun t _ => (hx _).mul (hx _)).div_const _

lemma measurable_sampleScore {Ω : Type*} [MeasurableSpace Ω] {x : ℤ → Ω → ℝ}
    (hx : ∀ t, Measurable (x t)) (c ε : ℝ) (T : ℕ) (i : Fin (ingWeiLag c T)) :
    Measurable (fun ω => sampleScore x c ε T ω i) := by
  dsimp [sampleScore]
  exact (Finset.measurable_sum _ fun t _ => (hx _).mul (hx _)).div_const _

lemma measurableSet_ingWeiGoodEvent {Ω : Type*} [MeasurableSpace Ω] {x : ℤ → Ω → ℝ}
    (hx : ∀ t, Measurable (x t)) (c ε R_cut v : ℝ) (T : ℕ) :
    MeasurableSet {ω | ingWeiGoodEvent x c ε R_cut v T ω} := by
  refine (measurableSet_minEigFloor (measurable_sampleGram hx c ε T) (v / 8)).inter ?_
  have hmeas_vec : ∀ i : Fin (ingWeiLag c T),
      Measurable (fun ω => ((sampleGram x c ε T ω)⁻¹ *ᵥ (sampleScore x c ε T ω)) i) := by
    intro i
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_matrix_inv (measurable_sampleGram hx c ε T) i j).mul
        (measurable_sampleScore hx c ε T j)
  have hmeas_norm : Measurable (fun ω =>
      vecNorm ((sampleGram x c ε T ω)⁻¹ *ᵥ (sampleScore x c ε T ω))) := by
    dsimp [vecNorm, dotProduct]
    exact (Finset.measurable_sum _ fun i _ => (hmeas_vec i).mul (hmeas_vec i)).sqrt
  exact measurableSet_le hmeas_norm measurable_const

lemma measurable_ingWeiFit {Ω : Type*} [MeasurableSpace Ω] {x : ℤ → Ω → ℝ}
    (hx : ∀ t, Measurable (x t)) (c ε R_cut v : ℝ) (T : ℕ) (i : Fin (ingWeiLag c T)) :
    Measurable (fun ω => ingWeiFit x c ε R_cut v T ω i) := by
  classical
  have hset := measurableSet_ingWeiGoodEvent hx c ε R_cut v T
  have hmeas_val : Measurable (fun ω =>
      ((sampleGram x c ε T ω)⁻¹ *ᵥ (sampleScore x c ε T ω)) i) := by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ =>
      (measurable_matrix_inv (measurable_sampleGram hx c ε T) i j).mul
        (measurable_sampleScore hx c ε T j)
  have heq : (fun ω => ingWeiFit x c ε R_cut v T ω i) =
      Set.piecewise {ω | ingWeiGoodEvent x c ε R_cut v T ω}
        (fun ω => ((sampleGram x c ε T ω)⁻¹ *ᵥ (sampleScore x c ε T ω)) i)
        (fun _ => 0) := by
    ext ω
    dsimp [ingWeiFit, Set.piecewise]
    split_ifs <;> rfl
  rw [heq]
  exact Measurable.piecewise hset hmeas_val measurable_const

lemma measurable_ingWeiPred {Ω : Type*} [MeasurableSpace Ω] {x : ℤ → Ω → ℝ}
    (hx : ∀ t, Measurable (x t)) (c ε R_cut v : ℝ) (T : ℕ) :
    Measurable (ingWeiPred x c ε R_cut v T) := by
  unfold ingWeiPred lagVec dotProduct
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_ingWeiFit hx c ε R_cut v T i).mul (hx _)

lemma ingWeiGoodEvent_ae_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x x' : ℤ → Ω → ℝ} (hx : ∀ t : ℤ, x t =ᵐ[P] x' t) (c ε R_cut v : ℝ) (T : ℕ) :
    ∀ᵐ ω ∂P, (ingWeiGoodEvent x c ε R_cut v T ω ↔ ingWeiGoodEvent x' c ε R_cut v T ω) ∧
      ingWeiPred x c ε R_cut v T ω = ingWeiPred x' c ε R_cut v T ω := by
  filter_upwards [ae_all_iff.mpr hx] with ω hω
  have hG : sampleGram x c ε T ω = sampleGram x' c ε T ω := by
    ext i j
    simp only [sampleGram, hω]
  have hS : sampleScore x c ε T ω = sampleScore x' c ε T ω := by
    ext i
    simp only [sampleScore, hω]
  have hL : lagVec x (ingWeiLag c T) (T : ℤ) ω = lagVec x' (ingWeiLag c T) (T : ℤ) ω := by
    ext i
    simp only [lagVec, hω]
  have hEv : ingWeiGoodEvent x c ε R_cut v T ω ↔ ingWeiGoodEvent x' c ε R_cut v T ω := by
    simp only [ingWeiGoodEvent, hG, hS]
  refine ⟨hEv, ?_⟩
  classical
  simp only [ingWeiPred, ingWeiFit, hG, hS, hL, hEv]

lemma ingWeiLag_ge_one {c : ℝ} (hc : 0 < c) : ∀ᶠ T : ℕ in atTop, 1 ≤ ingWeiLag c T := by
  rw [eventually_atTop]
  refine ⟨2, fun T hT => ?_⟩
  have hlog : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  exact Nat.one_le_ceil_iff.mpr (mul_pos hc hlog)

lemma ingWeiLag_le_mul_log {c : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, (ingWeiLag c T : ℝ) ≤ 2 * c * Real.log T := by
  have htend : Tendsto (fun T : ℕ => c * Real.log T) atTop atTop :=
    Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [htend.eventually_ge_atTop 1] with T hT
  have hceil : (ingWeiLag c T : ℝ) < c * Real.log T + 1 := Nat.ceil_lt_add_one (by linarith)
  linarith

lemma tendsto_ingWeiLag_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℕ => (ingWeiLag c T : ℝ)) atTop atTop := by
  have htend : Tendsto (fun T : ℕ => c * Real.log T) atTop atTop :=
    Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono (fun T => Nat.le_ceil _) htend

lemma log_le_rpow_eventually {r : ℝ} (hr : 0 < r) :
    ∀ᶠ T : ℕ in atTop, Real.log T ≤ (T : ℝ) ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [(tendsto_natCast_atTop_atTop).eventually h,
    eventually_ge_atTop 2] with T hT1 hT2
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hrpow_nn : 0 ≤ (T : ℝ) ^ r := Real.rpow_nonneg hTpos.le _
  simpa [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn] using hT1

lemma ingWeiOrigin_le_rpow (ε : ℝ) (T : ℕ) :
    (ingWeiOrigin ε T : ℝ) ≤ (T : ℝ) ^ (1 / (2 + ε)) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg T) _)

lemma ingWeiOrigin_div_tendsto_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ => (ingWeiOrigin ε T : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
  have hexp : 1 / (2 + ε) - 1 < 0 := by
    rw [sub_lt_zero, div_lt_one (by linarith)]; linarith
  have htend : Tendsto (fun T : ℕ => (T : ℝ) ^ (1 / (2 + ε) - 1)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - 1 / (2 + ε))).comp
      tendsto_natCast_atTop_atTop
    refine h1.congr fun T => ?_
    simp only [Function.comp_def, neg_sub]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (eventually_ge_atTop 1 |>.mono fun T hT => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  calc (ingWeiOrigin ε T : ℝ) / (T : ℝ)
      ≤ (T : ℝ) ^ (1 / (2 + ε)) / (T : ℝ) :=
        div_le_div_of_nonneg_right (ingWeiOrigin_le_rpow ε T) hTpos.le
    _ = (T : ℝ) ^ (1 / (2 + ε) - 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
        rw [← Real.rpow_sub hTpos]

lemma ingWeiSampleSize_div_tendsto_one {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ => ((ingWeiSampleSize ε T : ℕ) : ℝ) / (T : ℝ)) atTop (𝓝 1) := by
  have hle : ∀ᶠ T : ℕ in atTop, ingWeiOrigin ε T ≤ T := by
    have h0 := (ingWeiOrigin_div_tendsto_zero hε).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h0, eventually_ge_atTop 1] with T hT1 hT2
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    rw [div_lt_one hTpos] at hT1
    exact_mod_cast hT1.le
  have heq : (fun T : ℕ => ((ingWeiSampleSize ε T : ℕ) : ℝ) / (T : ℝ)) =ᶠ[atTop]
      fun T : ℕ => 1 - (ingWeiOrigin ε T : ℝ) / (T : ℝ) := by
    filter_upwards [hle, eventually_ge_atTop 1] with T hT1 hT2
    have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
    dsimp [ingWeiSampleSize]
    rw [Nat.cast_sub hT1]
    field_simp
  refine Tendsto.congr' heq.symm ?_
  simpa using tendsto_const_nhds.sub (ingWeiOrigin_div_tendsto_zero hε)

lemma ingWeiSampleSize_ge_half {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (T : ℝ) / 2 ≤ ((ingWeiSampleSize ε T : ℕ) : ℝ) := by
  have h1 := (ingWeiSampleSize_div_tendsto_one hε).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [h1, eventually_ge_atTop 1] with T hT1 hT2
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  rw [lt_div_iff₀ hTpos] at hT1
  linarith

lemma tendsto_T_mul_L_mul_rpow {c rbar : ℝ} (hr0 : 0 < rbar) (hr1 : rbar < 1)
    (hc : 1 / 2 < c * Real.log (1 / rbar)) :
    Tendsto (fun T : ℕ => (T : ℝ) * (ingWeiLag c T : ℝ) * rbar ^ (2 * ingWeiLag c T))
      atTop (𝓝 0) := by
  have hlog_pos : 0 < Real.log (1 / rbar) := Real.log_pos (one_lt_one_div hr0 hr1)
  have hc_pos : 0 < c := by nlinarith
  set α : ℝ := 2 * c * Real.log (1 / rbar) - 1
  have hα : 0 < α := by dsimp [α]; linarith
  have htend_rpow : Tendsto (fun T : ℕ => 2 * c * Real.log T * (T : ℝ) ^ (-α)) atTop (𝓝 0) := by
    have h1 := (log_le_rpow_eventually (r := α / 2) (by linarith))
    have htend2 : Tendsto (fun T : ℕ => 2 * c * (T : ℝ) ^ (-(α / 2))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop (by linarith : 0 < α / 2)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend2 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with T hT
      have hlog : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
      positivity
    · filter_upwards [h1, eventually_ge_atTop 1] with T hT hT1
      have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
      calc 2 * c * Real.log T * (T : ℝ) ^ (-α)
          ≤ 2 * c * (T : ℝ) ^ (α / 2) * (T : ℝ) ^ (-α) := by
            gcongr
        _ = 2 * c * ((T : ℝ) ^ (α / 2) * (T : ℝ) ^ (-α)) := by ring
        _ = 2 * c * (T : ℝ) ^ (-(α / 2)) := by
            rw [← Real.rpow_add hTpos]; congr 2; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rpow ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with T hT
    positivity
  · filter_upwards [ingWeiLag_le_mul_log hc_pos, eventually_ge_atTop 2] with T hL hT2
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hL_ge : c * Real.log T ≤ (ingWeiLag c T : ℝ) := Nat.le_ceil _
    have hrpow_le : rbar ^ (2 * ingWeiLag c T) ≤ (T : ℝ) ^ (-2 * c * Real.log (1 / rbar)) := by
      rw [← Real.rpow_natCast rbar (2 * ingWeiLag c T), Real.rpow_def_of_pos hr0,
        Real.rpow_def_of_pos hTpos]
      rw [Real.exp_le_exp]
      have hlog_rbar : Real.log rbar = -Real.log (1 / rbar) := by
        rw [one_div, Real.log_inv, neg_neg]
      rw [hlog_rbar]
      have hcast : ((2 * ingWeiLag c T : ℕ) : ℝ) = 2 * (ingWeiLag c T : ℝ) := by push_cast; ring
      rw [hcast]
      have hmul : 2 * c * Real.log T ≤ 2 * (ingWeiLag c T : ℝ) := by linarith
      nlinarith
    calc (T : ℝ) * (ingWeiLag c T : ℝ) * rbar ^ (2 * ingWeiLag c T)
        ≤ (T : ℝ) * (2 * c * Real.log T) * (T : ℝ) ^ (-2 * c * Real.log (1 / rbar)) := by
          gcongr
      _ = 2 * c * Real.log T * ((T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (-2 * c * Real.log (1 / rbar))) := by
          rw [Real.rpow_one]; ring
      _ = 2 * c * Real.log T * (T : ℝ) ^ (-α) := by
          rw [← Real.rpow_add hTpos]; congr 2; ring

lemma tendsto_exp_block_poly {c ε C0 C_M : ℝ} (hc : 0 < c) (hε : 0 < ε) (hC0 : 0 < C0)
    (hCM : 0 < C_M) (p : ℕ) :
    Tendsto (fun T : ℕ =>
      (T : ℝ) ^ p *
        (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ) *
          Real.exp (-min (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) ^ 2 / (64 * C0 ^ 2))
            (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) / (16 * C0)) *
            (((ingWeiSampleSize ε T : ℕ) : ℝ) /
              (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ))))))
      atTop (𝓝 0) := by
  let C_B : ℝ := 2 * c + 2 * C_M + 1
  have hC_B : 0 < C_B := by positivity
  let κ0 : ℝ := 1 / (4096 * C0 ^ 2 * C_B)
  have hκ0 : 0 < κ0 := by positivity
  have htend_dom : Tendsto (fun T : ℕ =>
      2 * C_B * (T : ℝ) ^ (p + 1) * Real.exp (-(κ0 * (T : ℝ) ^ (1 / 8 : ℝ)))) atTop (𝓝 0) := by
    have h_base : Tendsto (fun u : ℝ => u ^ (8 * (p + 1)) * Real.exp (-(κ0 * u))) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (8 * (p + 1))).comp
        (Tendsto.const_mul_atTop hκ0 tendsto_id)
      have h_eq : (fun u : ℝ => u ^ (8 * (p + 1)) * Real.exp (-(κ0 * u))) =
          fun u => κ0⁻¹ ^ (8 * (p + 1)) * ((κ0 * u) ^ (8 * (p + 1)) * Real.exp (-(κ0 * u))) := by
        ext u
        symm
        rw [← mul_assoc, ← mul_pow, ← mul_assoc, inv_mul_cancel₀ hκ0.ne', one_mul]
      rw [h_eq]
      simpa using tendsto_const_nhds.mul h0
    have h_comp := h_base.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      tendsto_natCast_atTop_atTop)
    have h_eq2 : (fun T : ℕ =>
        2 * C_B * (T : ℝ) ^ (p + 1) * Real.exp (-(κ0 * (T : ℝ) ^ (1 / 8 : ℝ)))) =ᶠ[atTop]
          fun T : ℕ => 2 * C_B * (((T : ℝ) ^ (1 / 8 : ℝ)) ^ (8 * (p + 1)) *
            Real.exp (-(κ0 * (T : ℝ) ^ (1 / 8 : ℝ)))) := by
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT0 : (0 : ℝ) ≤ T := by positivity
      rw [← Real.rpow_natCast ((T : ℝ) ^ (1 / 8 : ℝ)) (8 * (p + 1)),
        ← Real.rpow_mul hT0]
      have hpow : (1 / 8 : ℝ) * ((8 * (p + 1) : ℕ) : ℝ) = ((p + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hpow, Real.rpow_natCast]
      ring
    have htend2 : Tendsto (fun T : ℕ =>
        2 * C_B * (((T : ℝ) ^ (1 / 8 : ℝ)) ^ (8 * (p + 1)) *
          Real.exp (-(κ0 * (T : ℝ) ^ (1 / 8 : ℝ))))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * C_B)).mul h_comp
    exact Tendsto.congr' h_eq2.symm htend2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_dom ?_ ?_
  · filter_upwards with T; positivity
  · have hε_ev : ∀ᶠ T : ℕ in atTop, (T : ℝ) ^ (-3 / 8 : ℝ) / 4 ≤ 4 * C0 := by
      have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
        tendsto_natCast_atTop_atTop).div_const 4
      have ht' : Tendsto (fun T : ℕ => (T : ℝ) ^ (-3 / 8 : ℝ) / 4) atTop (𝓝 0) := by
        simpa [neg_div] using ht
      exact (ht'.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 4 * C0))).mono fun T hT => hT
    have hlog_ge1_ev : ∀ᶠ T : ℕ in atTop, 1 ≤ Real.log T :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    filter_upwards [ingWeiLag_le_mul_log hc, ingWeiLag_le_mul_log hCM,
      log_le_rpow_eventually (r := 1 / 8) (by norm_num), ingWeiSampleSize_ge_half hε,
      hε_ev, hlog_ge1_ev, eventually_ge_atTop 1] with T hL hM hlog hN hε0_le hlog_ge1 hT1
    have hTpos : (0 : ℝ) < T := by positivity
    have hB_le : (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ) ≤
        C_B * Real.log T := by
      have hM' : (Nat.ceil (C_M * Real.log T) : ℝ) ≤ 2 * C_M * Real.log T := hM
      have hL' : (ingWeiLag c T : ℝ) ≤ 2 * c * Real.log T := hL
      push_cast
      dsimp [C_B]
      nlinarith
    have hB_rpow : (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ) ≤
        C_B * (T : ℝ) ^ (1 / 8 : ℝ) :=
      hB_le.trans (mul_le_mul_of_nonneg_left hlog hC_B.le)
    have hB_T : (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ) ≤
        C_B * (T : ℝ) := by
      refine hB_rpow.trans (mul_le_mul_of_nonneg_left ?_ hC_B.le)
      have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ T) : (1 : ℝ) ≤ T)
        (by norm_num : (1 / 8 : ℝ) ≤ 1)
      simpa using this
    have hmin_eq : min (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) ^ 2 / (64 * C0 ^ 2))
        (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) / (16 * C0)) =
        ((T : ℝ) ^ (-3 / 8 : ℝ) / 4) ^ 2 / (64 * C0 ^ 2) := by
      refine min_eq_left ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hx0 : 0 ≤ (T : ℝ) ^ (-3 / 8 : ℝ) / 4 := by positivity
      have hsq_x : ((T : ℝ) ^ (-3 / 8 : ℝ) / 4) ^ 2 ≤
          ((T : ℝ) ^ (-3 / 8 : ℝ) / 4) * (4 * C0) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left hε0_le hx0
      nlinarith
    have hsq_rpow : ((T : ℝ) ^ (-3 / 8 : ℝ) / 4) ^ 2 = (T : ℝ) ^ (-3 / 4 : ℝ) / 16 := by
      rw [div_pow, ← Real.rpow_natCast ((T : ℝ) ^ (-3 / 8 : ℝ)) 2, ← Real.rpow_mul hTpos.le]
      norm_num
    have hexp_ge : κ0 * (T : ℝ) ^ (1 / 8 : ℝ) ≤
        min (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) ^ 2 / (64 * C0 ^ 2))
          (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) / (16 * C0)) *
          (((ingWeiSampleSize ε T : ℕ) : ℝ) /
            (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ))) := by
      rw [hmin_eq, hsq_rpow]
      have hB_pos : (0 : ℝ) < (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ) := by
        positivity
      have hratio : (T : ℝ) / (4 * (C_B * (T : ℝ) ^ (1 / 8 : ℝ))) ≤
          ((ingWeiSampleSize ε T : ℕ) : ℝ) /
            (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ)) := by
        calc (T : ℝ) / (4 * (C_B * (T : ℝ) ^ (1 / 8 : ℝ)))
            = ((T : ℝ) / 2) / (2 * (C_B * (T : ℝ) ^ (1 / 8 : ℝ))) := by ring
          _ ≤ ((ingWeiSampleSize ε T : ℕ) : ℝ) /
                (2 * (C_B * (T : ℝ) ^ (1 / 8 : ℝ))) :=
              div_le_div_of_nonneg_right hN (by positivity)
          _ ≤ ((ingWeiSampleSize ε T : ℕ) : ℝ) /
                (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hB_rpow (by norm_num))
      have hprod : ((T : ℝ) ^ (-3 / 4 : ℝ) / 16 / (64 * C0 ^ 2)) *
            ((T : ℝ) / (4 * (C_B * (T : ℝ) ^ (1 / 8 : ℝ)))) =
          κ0 * (T : ℝ) ^ (1 / 8 : ℝ) := by
        have hpow_comb : (T : ℝ) ^ (-3 / 4 : ℝ) * (T : ℝ) / (T : ℝ) ^ (1 / 8 : ℝ) =
            (T : ℝ) ^ (1 / 8 : ℝ) := by
          conv_lhs => lhs; rhs; rw [← Real.rpow_one (T : ℝ)]
          rw [← Real.rpow_add hTpos, ← Real.rpow_sub hTpos]
          congr 1; norm_num
        dsimp [κ0]
        calc ((T : ℝ) ^ (-3 / 4 : ℝ) / 16 / (64 * C0 ^ 2)) *
              ((T : ℝ) / (4 * (C_B * (T : ℝ) ^ (1 / 8 : ℝ))))
            = (1 / (4096 * C0 ^ 2 * C_B)) *
                ((T : ℝ) ^ (-3 / 4 : ℝ) * (T : ℝ) / (T : ℝ) ^ (1 / 8 : ℝ)) := by ring
          _ = (1 / (4096 * C0 ^ 2 * C_B)) * (T : ℝ) ^ (1 / 8 : ℝ) := by rw [hpow_comb]
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    calc (T : ℝ) ^ p *
          (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ) *
            Real.exp (-min (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) ^ 2 / (64 * C0 ^ 2))
              (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) / (16 * C0)) *
              (((ingWeiSampleSize ε T : ℕ) : ℝ) /
                (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ)))))
        ≤ (T : ℝ) ^ p * (2 * (C_B * (T : ℝ)) * Real.exp (-(κ0 * (T : ℝ) ^ (1 / 8 : ℝ)))) := by
          gcongr
          rw [neg_mul]
          linarith
      _ = 2 * C_B * (T : ℝ) ^ (p + 1) * Real.exp (-(κ0 * (T : ℝ) ^ (1 / 8 : ℝ))) := by
          rw [pow_succ]; ring

/-- Measurable canonical representative of the infinite MA filter `∑' k, a k * e (t - k)`. -/
noncomputable def exactFilter {Ω : Type*} (a : ℕ → ℝ) (e : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  (Filter.liminf (fun N : ℕ => ((∑ k ∈ Finset.range N, a k * e (t - k) ω : ℝ) : EReal)) atTop).toReal

/-- One-step-ahead true conditional mean `∑' k, ψ (k + 1) * e (t - k)`. -/
noncomputable def trueCondMean {Ω : Type*} (ψ : ℕ → ℝ) (e : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  exactFilter (fun k => ψ (k + 1)) e t ω

lemma measurable_exactFilter_of_measurable {Ω : Type*} (mS : MeasurableSpace Ω) (a : ℕ → ℝ)
    {e : ℤ → Ω → ℝ} (t : ℤ) (hS : ∀ k : ℕ, Measurable[mS] (e (t - k))) :
    Measurable[mS] (exactFilter a e t) := by
  have hmS_part : ∀ N : ℕ, Measurable[mS] (fun ω => ∑ k ∈ Finset.range N, a k * e (t - k) ω) :=
    fun N => Finset.measurable_sum _ fun k _ => measurable_const.mul (hS k)
  exact (Measurable.liminf fun N => (hmS_part N).coe_real_ereal).ereal_toReal

lemma measurable_exactFilter_set {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → ℝ)
    {e : ℤ → Ω → ℝ} (t : ℤ) (S : Set ℤ) (hS : ∀ k : ℕ, t - k ∈ S) :
    Measurable[⨆ s ∈ S, MeasurableSpace.comap (e s) inferInstance] (exactFilter a e t) :=
  measurable_exactFilter_of_measurable _ a t fun k =>
    (comap_measurable (e (t - k))).mono (le_iSup₂_of_le (t - k) (hS k) le_rfl) le_rfl

lemma measurable_exactFilter {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → ℝ)
    {e : ℤ → Ω → ℝ} (he_meas : ∀ s, Measurable (e s)) (t : ℤ) :
    Measurable (exactFilter a e t) := by
  have hm : ∀ N : ℕ, Measurable (fun ω => ∑ k ∈ Finset.range N, a k * e (t - k) ω) :=
    fun N => Finset.measurable_sum _ fun k _ => measurable_const.mul (he_meas _)
  exact (Measurable.liminf fun N => (hm N).coe_real_ereal).ereal_toReal

lemma abs_integral_le_sqrt_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  let μ : ℝ := ∫ ω, |f ω| ∂P
  have hf1 : Integrable (fun ω => |f ω|) P := (hf.integrable one_le_two).abs
  have hf2 : Integrable (fun ω => f ω ^ 2) P := integrable_pow_of_memLp hf
  have hsq_nonneg : 0 ≤ ∫ ω, (|f ω| - μ) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hexpand : (fun ω => (|f ω| - μ) ^ 2) =
      fun ω => (f ω ^ 2 - (2 * μ) * |f ω|) + μ ^ 2 := by
    ext ω; rw [sub_sq, sq_abs]; ring
  have hint_sub : Integrable (fun ω => f ω ^ 2 - (2 * μ) * |f ω|) P :=
    hf2.sub (hf1.const_mul (2 * μ))
  have h1 : ∫ ω, (|f ω| - μ) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P - (2 * μ) * ∫ ω, |f ω| ∂P) + μ ^ 2 := by
    rw [hexpand, integral_add (f := fun ω => f ω ^ 2 - (2 * μ) * |f ω|)
      (g := fun _ => μ ^ 2) hint_sub (integrable_const _),
      integral_sub (f := fun ω => f ω ^ 2) (g := fun ω => (2 * μ) * |f ω|) hf2
        (hf1.const_mul (2 * μ)),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
  rw [h1] at hsq_nonneg
  have hμ_sq : μ ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by dsimp [μ] at *; linarith
  exact Real.le_sqrt_of_sq_le hμ_sq

lemma summable_series_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (t : ℤ) :
    ∀ᵐ ω ∂P, Summable (fun k : ℕ => a k * e (t - k) ω) := by
  have he_abs : ∀ s : ℤ, ∫⁻ ω, ENNReal.ofReal |e s ω| ∂P ≤ ENNReal.ofReal (Real.sqrt v) := by
    intro s
    have hmem : MemLp (e s) 2 P := memLp_pow_of_hasLaw_gaussianReal (he_law s) 2
    have h1 : ∫⁻ ω, ENNReal.ofReal |e s ω| ∂P = ENNReal.ofReal (∫ ω, |e s ω| ∂P) := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((hmem.integrable one_le_two).abs)
        (ae_of_all _ fun _ => abs_nonneg _)]
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ ω, |e s ω| ∂P ≤ Real.sqrt (∫ ω, e s ω ^ 2 ∂P) := abs_integral_le_sqrt_sq hmem
      _ = Real.sqrt (v : ℝ) := by rw [integral_hasLaw_gaussianReal_sq (he_law s)]
  have hmeas_abs_term : ∀ k : ℕ, Measurable (fun ω => ENNReal.ofReal |a k * e (t - k) ω|) :=
    fun k => (continuous_abs.measurable.comp (measurable_const.mul (he_meas _))).ennreal_ofReal
  have hlint_lt : ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal |a k * e (t - k) ω| ∂P < ⊤ := by
    rw [lintegral_tsum fun k => (hmeas_abs_term k).aemeasurable]
    have hterm : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal |a k * e (t - k) ω| ∂P ≤
        ENNReal.ofReal (|a k| * Real.sqrt v) := by
      intro k
      calc ∫⁻ ω, ENNReal.ofReal |a k * e (t - k) ω| ∂P
          = ∫⁻ ω, ENNReal.ofReal |a k| * ENNReal.ofReal |e (t - k) ω| ∂P := by
            refine lintegral_congr fun ω => ?_
            rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
        _ = ENNReal.ofReal |a k| * ∫⁻ ω, ENNReal.ofReal |e (t - k) ω| ∂P :=
            lintegral_const_mul _ (continuous_abs.measurable.comp (he_meas _)).ennreal_ofReal
        _ ≤ ENNReal.ofReal |a k| * ENNReal.ofReal (Real.sqrt v) := by
            gcongr; exact he_abs (t - k)
        _ = ENNReal.ofReal (|a k| * Real.sqrt v) :=
            (ENNReal.ofReal_mul (abs_nonneg _)).symm
    calc ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal |a k * e (t - k) ω| ∂P
        ≤ ∑' k : ℕ, ENNReal.ofReal (|a k| * Real.sqrt v) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' k : ℕ, |a k| * Real.sqrt v) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
            (ha.mul_right _)]
      _ < ⊤ := ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hmeas_abs_term) hlint_lt.ne] with ω hω
  let nn : ℕ → ℝ≥0 := fun k => (|a k * e (t - k) ω|).toNNReal
  have hcoe : (∑' k : ℕ, (nn k : ℝ≥0∞)) ≠ ⊤ := by
    simpa [nn, ENNReal.ofReal] using hω.ne
  have hsum_nn : Summable nn := ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe
  have hsum_abs : Summable (fun k : ℕ => |a k * e (t - k) ω|) := by
    refine (NNReal.summable_coe.mpr hsum_nn).congr fun k => ?_
    exact Real.coe_toNNReal _ (abs_nonneg _)
  exact hsum_abs.of_abs

lemma exactFilter_ae_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (t : ℤ) :
    exactFilter a e t =ᵐ[P] fun ω => ∑' k : ℕ, a k * e (t - k) ω := by
  filter_upwards [summable_series_ae he_meas he_law ha t] with ω hω
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, a k * e (t - k) ω) atTop
      (𝓝 (∑' k : ℕ, a k * e (t - k) ω)) := hω.hasSum.tendsto_sum_nat
  have htend_ereal : Tendsto (fun N : ℕ => ((∑ k ∈ Finset.range N, a k * e (t - k) ω : ℝ) : EReal))
      atTop (𝓝 ((∑' k : ℕ, a k * e (t - k) ω : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp htend
  dsimp [exactFilter]
  rw [htend_ereal.liminf_eq, EReal.toReal_coe]

lemma abs_integral_sq_diff_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g f : Ω → ℝ} (hg : MemLp g 2 P) (hf : MemLp f 2 P) :
    |∫ ω, g ω ^ 2 ∂P - ∫ ω, f ω ^ 2 ∂P| ≤
      Real.sqrt (∫ ω, (g ω - f ω) ^ 2 ∂P) *
        Real.sqrt (2 * ∫ ω, (g ω - f ω) ^ 2 ∂P + 8 * ∫ ω, f ω ^ 2 ∂P) := by
  have hg_sq : Integrable (fun ω => g ω ^ 2) P := integrable_pow_of_memLp hg
  have hf_sq : Integrable (fun ω => f ω ^ 2) P := integrable_pow_of_memLp hf
  rw [← integral_sub hg_sq hf_sq]
  have h_abs : |∫ ω, (g ω ^ 2 - f ω ^ 2) ∂P| ≤ ∫ ω, |g ω - f ω| * |g ω + f ω| ∂P := by
    refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun ω => ?_))
    dsimp only
    rw [show g ω ^ 2 - f ω ^ 2 = (g ω - f ω) * (g ω + f ω) by ring, abs_mul]
  have h22 : Real.HolderConjugate 2 2 := by
    have h := Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 2)
    rwa [show (Real.conjExponent 2 : ℝ) = 2 by rw [Real.conjExponent]; norm_num] at h
  have hm1 : MemLp (fun ω => |g ω - f ω|) (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat]
    change MemLp |fun ω => g ω - f ω| 2 P
    exact (hg.sub hf).abs
  have hm2 : MemLp (fun ω => |g ω + f ω|) (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat]
    change MemLp |fun ω => g ω + f ω| 2 P
    exact (hg.add hf).abs
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg h22
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _) hm1 hm2
  have h1 : (∫ ω, |g ω - f ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) =
      Real.sqrt (∫ ω, (g ω - f ω) ^ 2 ∂P) := by
    rw [Real.sqrt_eq_rpow]
    congr 1; exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [Real.rpow_two, sq_abs])
  have h2 : (∫ ω, |g ω + f ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) =
      Real.sqrt (∫ ω, (g ω + f ω) ^ 2 ∂P) := by
    rw [Real.sqrt_eq_rpow]
    congr 1; exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [Real.rpow_two, sq_abs])
  rw [h1, h2] at hCS
  have h3 : Real.sqrt (∫ ω, (g ω + f ω) ^ 2 ∂P) ≤
      Real.sqrt (2 * ∫ ω, (g ω - f ω) ^ 2 ∂P + 8 * ∫ ω, f ω ^ 2 ∂P) := by
    refine Real.sqrt_le_sqrt ?_
    have hpt : ∀ ω, (g ω + f ω) ^ 2 ≤ 2 * (g ω - f ω) ^ 2 + 8 * f ω ^ 2 := by
      intro ω; nlinarith [sq_nonneg (g ω - 3 * f ω)]
    calc ∫ ω, (g ω + f ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (g ω - f ω) ^ 2 + 8 * f ω ^ 2) ∂P :=
          integral_mono (integrable_pow_of_memLp (hg.add hf))
            (((integrable_pow_of_memLp (hg.sub hf)).const_mul 2).add (hf_sq.const_mul 8)) hpt
      _ = 2 * ∫ ω, (g ω - f ω) ^ 2 ∂P + 8 * ∫ ω, f ω ^ 2 ∂P := by
          rw [integral_add (f := fun ω => 2 * (g ω - f ω) ^ 2) (g := fun ω => 8 * f ω ^ 2)
            ((integrable_pow_of_memLp (hg.sub hf)).const_mul 2) (hf_sq.const_mul 8),
            integral_const_mul, integral_const_mul]
  exact (h_abs.trans hCS).trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))

lemma hasLaw_L2_limit_of_linearComb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {f : Ω → ℝ} {σ2 : ℕ → ℝ≥0}
    (hS_law : ∀ N, HasLaw (S N) (gaussianReal 0 (σ2 N)) P)
    (hf_mem : MemLp f 2 P)
    (hL2 : Tendsto (fun N : ℕ => ∫ ω, (S N ω - f ω) ^ 2 ∂P) atTop (𝓝 0)) :
    HasLaw f (gaussianReal 0 ⟨∫ ω, f ω ^ 2 ∂P, integral_nonneg fun _ => sq_nonneg _⟩) P ∧
      ∫ ω, f ω ∂P = 0 := by
  let s_inf : ℝ≥0 := ⟨∫ ω, f ω ^ 2 ∂P, integral_nonneg fun _ => sq_nonneg _⟩
  have hS_mem : ∀ N, MemLp (S N) 2 P := fun N => memLp_pow_of_hasLaw_gaussianReal (hS_law N) 2
  have hvar_tend : Tendsto (fun N => (σ2 N : ℝ)) atTop (𝓝 (s_inf : ℝ)) := by
    have heq_var : ∀ N, (σ2 N : ℝ) = ∫ ω, S N ω ^ 2 ∂P :=
      fun N => (integral_hasLaw_gaussianReal_sq (hS_law N)).symm
    simp_rw [heq_var]
    have hdiff : Tendsto (fun N => ∫ ω, S N ω ^ 2 ∂P - ∫ ω, f ω ^ 2 ∂P) atTop (𝓝 0) := by
      have htend_rhs : Tendsto (fun N => Real.sqrt (∫ ω, (S N ω - f ω) ^ 2 ∂P) *
          Real.sqrt (2 * ∫ ω, (S N ω - f ω) ^ 2 ∂P + 8 * ∫ ω, f ω ^ 2 ∂P)) atTop (𝓝 0) := by
        have h_left : Tendsto (fun N => Real.sqrt (∫ ω, (S N ω - f ω) ^ 2 ∂P)) atTop (𝓝 0) := by
          simpa using hL2.sqrt
        have h_right : Tendsto (fun N => Real.sqrt (2 * ∫ ω, (S N ω - f ω) ^ 2 ∂P + 8 * ∫ ω, f ω ^ 2 ∂P))
            atTop (𝓝 (Real.sqrt (8 * ∫ ω, f ω ^ 2 ∂P))) := by
          refine Tendsto.sqrt ?_
          simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hL2).add tendsto_const_nhds
        simpa using h_left.mul h_right
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
        (fun _ => norm_nonneg _) (fun N => by
          simpa [Real.norm_eq_abs] using abs_integral_sq_diff_le (hS_mem N) hf_mem)
    have hadd : Tendsto (fun N => ∫ ω, S N ω ^ 2 ∂P) atTop (𝓝 (0 + ∫ ω, f ω ^ 2 ∂P)) :=
      (hdiff.add (tendsto_const_nhds (x := ∫ ω, f ω ^ 2 ∂P))).congr (fun N => by ring)
    have h_lim : 0 + ∫ ω, f ω ^ 2 ∂P = (s_inf : ℝ) := zero_add _
    exact h_lim ▸ hadd
  have hlaw_eq : P.map f = gaussianReal 0 s_inf := by
    refine Measure.ext_of_charFun (funext fun ξ => ?_)
    have h_eq : ∀ g : Ω → ℝ, AEMeasurable g P →
        charFun (P.map g) ξ = ∫ ω, Complex.exp ((ξ : ℂ) * (g ω : ℂ) * Complex.I) ∂P := by
      intro g hg
      rw [charFun_apply_real, integral_map hg (by fun_prop)]
    have hint_cexp : ∀ g : Ω → ℝ, AEMeasurable g P →
        Integrable (fun ω => Complex.exp ((ξ : ℂ) * (g ω : ℂ) * Complex.I)) P := by
      intro g hg
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω => ?_)
      have h1 : Complex.exp ((ξ : ℂ) * (g ω : ℂ) * Complex.I) =
          Complex.exp (((ξ * g ω : ℝ) : ℂ) * Complex.I) := by
        push_cast; rfl
      rw [h1, Complex.norm_exp_ofReal_mul_I]
    have hchar_f : Tendsto (fun N => charFun (P.map (S N)) ξ) atTop (𝓝 (charFun (P.map f) ξ)) := by
      rw [h_eq f hf_mem.aestronglyMeasurable.aemeasurable]
      have hbound : ∀ N, ‖charFun (P.map (S N)) ξ -
          ∫ ω, Complex.exp ((ξ : ℂ) * (f ω : ℂ) * Complex.I) ∂P‖ ≤
          |ξ| * Real.sqrt (∫ ω, (S N ω - f ω) ^ 2 ∂P) := by
        intro N
        rw [h_eq (S N) (hS_law N).aemeasurable,
          ← integral_sub (hint_cexp (S N) (hS_law N).aemeasurable)
            (hint_cexp f hf_mem.aestronglyMeasurable.aemeasurable)]
        have hpt : ∀ ω, ‖Complex.exp ((ξ : ℂ) * (S N ω : ℂ) * Complex.I) -
            Complex.exp ((ξ : ℂ) * (f ω : ℂ) * Complex.I)‖ ≤ |ξ| * |S N ω - f ω| := by
          intro ω
          have hfac : Complex.exp ((ξ : ℂ) * (S N ω : ℂ) * Complex.I) -
              Complex.exp ((ξ : ℂ) * (f ω : ℂ) * Complex.I) =
              Complex.exp (((ξ * f ω : ℝ) : ℂ) * Complex.I) *
                (Complex.exp (Complex.I * ((ξ * (S N ω - f ω) : ℝ) : ℂ)) - 1) := by
            rw [mul_sub, mul_one, ← Complex.exp_add]
            push_cast
            congr 1; ring
          rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := ξ * (S N ω - f ω))).trans ?_
          rw [Real.norm_eq_abs, abs_mul]
        have hint_abs : Integrable (fun ω => |ξ| * |S N ω - f ω|) P :=
          (((hS_mem N).sub hf_mem).integrable one_le_two).abs.const_mul |ξ|
        calc ‖∫ ω, (Complex.exp ((ξ : ℂ) * (S N ω : ℂ) * Complex.I) -
              Complex.exp ((ξ : ℂ) * (f ω : ℂ) * Complex.I)) ∂P‖
            ≤ ∫ ω, ‖Complex.exp ((ξ : ℂ) * (S N ω : ℂ) * Complex.I) -
                Complex.exp ((ξ : ℂ) * (f ω : ℂ) * Complex.I)‖ ∂P :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ ω, |ξ| * |S N ω - f ω| ∂P :=
              integral_mono ((hint_cexp (S N) (hS_law N).aemeasurable).sub
                (hint_cexp f hf_mem.aestronglyMeasurable.aemeasurable)).norm hint_abs hpt
          _ = |ξ| * ∫ ω, |S N ω - f ω| ∂P := integral_const_mul _ _
          _ ≤ |ξ| * Real.sqrt (∫ ω, (S N ω - f ω) ^ 2 ∂P) :=
              mul_le_mul_of_nonneg_left (abs_integral_le_sqrt_sq ((hS_mem N).sub hf_mem))
                (abs_nonneg ξ)
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := |ξ|)).mul hL2.sqrt)
        (fun _ => norm_nonneg _) hbound
    have hchar_g : Tendsto (fun N => charFun (P.map (S N)) ξ) atTop
        (𝓝 (charFun (gaussianReal 0 s_inf) ξ)) := by
      have h_lhs : (fun N => charFun (P.map (S N)) ξ) =
          fun N => Complex.exp (-((σ2 N : ℝ) : ℂ) * (ξ : ℂ) ^ 2 / 2) := by
        ext N
        rw [(hS_law N).map_eq, charFun_gaussianReal]
        congr 1; simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]; ring
      rw [h_lhs, charFun_gaussianReal]
      have h1 : Tendsto (fun N => ((σ2 N : ℝ) : ℂ)) atTop (𝓝 ((s_inf : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hvar_tend
      have h2 : Tendsto (fun N => -((σ2 N : ℝ) : ℂ) * (ξ : ℂ) ^ 2 / 2) atTop
          (𝓝 (-((s_inf : ℝ) : ℂ) * (ξ : ℂ) ^ 2 / 2)) :=
        (h1.neg.mul tendsto_const_nhds).div_const 2
      rw [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
      have heq_lim : -((s_inf : ℝ) : ℂ) * (ξ : ℂ) ^ 2 / 2 =
          -(((s_inf : ℝ) : ℂ) * (ξ : ℂ) ^ 2 / 2) := by ring
      rw [← heq_lim]
      exact Complex.continuous_exp.continuousAt.tendsto.comp h2
    exact tendsto_nhds_unique hchar_f hchar_g
  have hf_law : HasLaw f (gaussianReal 0 s_inf) P :=
    ⟨hf_mem.aestronglyMeasurable.aemeasurable, hlaw_eq⟩
  refine ⟨hf_law, ?_⟩
  rw [hf_law.integral_eq, integral_id_gaussianReal]

lemma integral_linearComb_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    (S : Finset ℤ) (a b : ℤ → ℝ) :
    ∫ ω, (∑ s ∈ S, a s * e s ω) * (∑ s ∈ S, b s * e s ω) ∂P =
      (v : ℝ) * ∑ s ∈ S, a s * b s := by
  have h1 : (fun ω => (∑ s ∈ S, a s * e s ω) * (∑ s ∈ S, b s * e s ω)) =
      fun ω => ∑ s ∈ S, ∑ t ∈ S, (a s * b t) * (e s ω * e t ω) := by
    ext ω
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hint_prod : ∀ s t : ℤ, Integrable (fun ω => e s ω * e t ω) P := fun s t =>
    (show MemLp (e s) (2 : ℝ≥0∞) P from by simpa using memLp_pow_of_hasLaw_gaussianReal (he_law s) 2).integrable_mul
      (show MemLp (e t) (2 : ℝ≥0∞) P from by simpa using memLp_pow_of_hasLaw_gaussianReal (he_law t) 2)
  have hcov_e : ∀ s t : ℤ, ∫ ω, e s ω * e t ω ∂P = if s = t then (v : ℝ) else 0 := by
    intro s t
    by_cases hst : s = t
    · subst hst
      rw [ite_eq_left rfl]
      simpa [pow_two] using integral_hasLaw_gaussianReal_sq (he_law s)
    · rw [ite_eq_right hst]
      have hind := he_indep.indepFun hst
      change ∫ ω, (e s * e t) ω ∂P = 0
      rw [hind.integral_mul_eq_mul_integral (he_meas s).aestronglyMeasurable
        (he_meas t).aestronglyMeasurable, (he_law s).integral_eq, integral_id_gaussianReal,
        zero_mul]
  rw [h1, integral_finsetSum _ fun s _ =>
    integrable_finsetSum _ fun t _ => (hint_prod s t).const_mul _]
  simp_rw [integral_finsetSum _ fun t _ => (hint_prod _ t).const_mul _, integral_const_mul,
    hcov_e]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_eq_single s (fun t _ hts => by simp [Ne.symm hts]) (fun h => absurd hs h)]
  simp only [↓reduceIte]; ring

lemma exactFilter_memLp_two_and_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (t : ℤ) :
    MemLp (exactFilter a e t) 2 P ∧
      Summable (fun k => a k ^ 2) ∧
      (∀ N, ∫ ω, (exactFilter a e t ω - ∑ k ∈ Finset.range N, a k * e (t - k) ω) ^ 2 ∂P ≤
        (v : ℝ) * ∑' k, a (k + N) ^ 2) ∧
      HasLaw (exactFilter a e t)
        (gaussianReal 0 ⟨(v : ℝ) * ∑' k, a k ^ 2,
          mul_nonneg v.2 (tsum_nonneg fun _ => sq_nonneg _)⟩) P := by
  have ha_sq : Summable (fun k => a k ^ 2) := by
    refine (ha.mul_left (∑' k, |a k|)).of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
    have hle := ha.le_tsum k (fun _ _ => abs_nonneg _)
    calc a k ^ 2 = |a k| * |a k| := by rw [← sq_abs (a k), sq]
      _ ≤ (∑' k, |a k|) * |a k| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  let S : ℕ → Ω → ℝ := fun N ω => ∑ k ∈ Finset.range N, a k * e (t - k) ω
  have hS_law : ∀ N, HasLaw (S N) (gaussianReal 0 ⟨(v : ℝ) * ∑ k ∈ Finset.range N, a k ^ 2,
      mul_nonneg v.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩) P := by
    intro N
    let c : ℤ → ℝ := fun s => a (t - s).toNat
    have hEq : S N = fun ω => ∑ s ∈ Finset.Ioc (t - N) t, c s * e s ω := by
      ext ω
      dsimp [S]
      refine Finset.sum_bij (fun k _ => t - (k : ℤ))
        (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
        (fun k1 _ k2 _ h => by omega)
        (fun s hs => by
          rw [Finset.mem_Ioc] at hs
          refine ⟨(t - s).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun k _ => by
          have hkn : (t - (t - (k : ℤ))).toNat = k := by omega
          simp [c])
    have hSumEq : ∑ s ∈ Finset.Ioc (t - N) t, c s ^ 2 = ∑ k ∈ Finset.range N, a k ^ 2 := by
      symm
      refine Finset.sum_bij (fun k _ => t - (k : ℤ))
        (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
        (fun k1 _ k2 _ h => by omega)
        (fun s hs => by
          rw [Finset.mem_Ioc] at hs
          refine ⟨(t - s).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun k _ => by
          have hkn : (t - (t - (k : ℤ))).toNat = k := by omega
          simp [c])
    have hnn_eq : (⟨(v : ℝ) * ∑ s ∈ Finset.Ioc (t - N) t, c s ^ 2,
          mul_nonneg v.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩ : ℝ≥0) =
        ⟨(v : ℝ) * ∑ k ∈ Finset.range N, a k ^ 2,
          mul_nonneg v.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩ :=
      Subtype.ext (congrArg ((v : ℝ) * ·) hSumEq)
    rw [hEq, ← hnn_eq]
    exact hasLaw_linearComb_e he_meas he_indep he_law (Finset.Ioc (t - N) t) c
  have hDiff_sq : ∀ N M : ℕ, N ≤ M →
      ∫ ω, (S M ω - S N ω) ^ 2 ∂P = (v : ℝ) * ∑ k ∈ Finset.Ico N M, a k ^ 2 := by
    intro N M hNM
    let c : ℤ → ℝ := fun s => a (t - s).toNat
    have hEq : (fun ω => S M ω - S N ω) =
        fun ω => ∑ s ∈ Finset.Ioc (t - M) (t - N), c s * e s ω := by
      ext ω
      have hsplit : S M ω - S N ω = ∑ k ∈ Finset.Ico N M, a k * e (t - k) ω := by
        dsimp [S]
        rw [← Finset.sum_range_add_sum_Ico _ hNM]
        ring
      rw [hsplit]
      refine Finset.sum_bij (fun k _ => t - (k : ℤ))
        (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Ioc]; omega)
        (fun k1 _ k2 _ h => by omega)
        (fun s hs => by
          rw [Finset.mem_Ioc] at hs
          refine ⟨(t - s).toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k _ => by
          have hkn : (t - (t - (k : ℤ))).toNat = k := by omega
          simp [c])
    have hSumEq : ∑ s ∈ Finset.Ioc (t - M) (t - N), c s ^ 2 = ∑ k ∈ Finset.Ico N M, a k ^ 2 := by
      symm
      refine Finset.sum_bij (fun k _ => t - (k : ℤ))
        (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Ioc]; omega)
        (fun k1 _ k2 _ h => by omega)
        (fun s hs => by
          rw [Finset.mem_Ioc] at hs
          refine ⟨(t - s).toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k _ => by
          have hkn : (t - (t - (k : ℤ))).toNat = k := by omega
          simp [c])
    have hsq_eq : (fun ω => (S M ω - S N ω) ^ 2) =
        fun ω => (∑ s ∈ Finset.Ioc (t - M) (t - N), c s * e s ω) ^ 2 := by
      ext ω; rw [congrFun hEq ω]
    rw [hsq_eq]
    have hD_law := hasLaw_linearComb_e he_meas he_indep he_law (Finset.Ioc (t - M) (t - N)) c
    rw [integral_hasLaw_gaussianReal_sq hD_law]
    exact congrArg ((v : ℝ) * ·) hSumEq
  have hTail_lint : ∀ N : ℕ,
      ∫⁻ ω, ENNReal.ofReal ((exactFilter a e t ω - S N ω) ^ 2) ∂P ≤
        ENNReal.ofReal ((v : ℝ) * ∑' k, a (k + N) ^ 2) := by
    intro N
    have h_ae_conv : ∀ᵐ ω ∂P, Tendsto (fun M : ℕ => ENNReal.ofReal ((S (M + N) ω - S N ω) ^ 2))
        atTop (𝓝 (ENNReal.ofReal ((exactFilter a e t ω - S N ω) ^ 2))) := by
      filter_upwards [exactFilter_ae_eq_tsum he_meas he_law ha t,
        summable_series_ae he_meas he_law ha t] with ω h_ex h_sum
      have htend : Tendsto (fun M : ℕ => S (M + N) ω) atTop (𝓝 (exactFilter a e t ω)) := by
        rw [h_ex]
        exact h_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat N)
      exact (ENNReal.continuous_ofReal.comp ((continuous_id.sub continuous_const).pow 2)).continuousAt.tendsto.comp htend
    have hmeas_F : ∀ M : ℕ, Measurable (fun ω => ENNReal.ofReal ((S (M + N) ω - S N ω) ^ 2)) := by
      intro M
      have hS_meas : ∀ K, Measurable (S K) := fun K =>
        Finset.measurable_sum _ fun k _ => measurable_const.mul (he_meas _)
      exact (((hS_meas (M + N)).sub (hS_meas N)).pow_const 2).ennreal_ofReal
    have hliminf_ae : (fun ω => ENNReal.ofReal ((exactFilter a e t ω - S N ω) ^ 2)) =ᵐ[P]
        fun ω => Filter.liminf (fun M : ℕ => ENNReal.ofReal ((S (M + N) ω - S N ω) ^ 2)) atTop := by
      filter_upwards [h_ae_conv] with ω hω
      exact hω.liminf_eq.symm
    rw [lintegral_congr_ae hliminf_ae]
    refine (lintegral_liminf_le hmeas_F).trans ?_
    refine liminf_le_of_frequently_le (Eventually.of_forall fun M => ?_).frequently
    have hint_diff : Integrable (fun ω => (S (M + N) ω - S N ω) ^ 2) P := by
      have hS_meas : ∀ K, MemLp (S K) 2 P := fun K => memLp_pow_of_hasLaw_gaussianReal (hS_law K) 2
      exact integrable_pow_of_memLp ((hS_meas (M + N)).sub (hS_meas N))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ => sq_nonneg _),
      hDiff_sq N (M + N) (by omega)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ v.2)
    have hsum_shift : Summable (fun k => a (k + N) ^ 2) := (summable_nat_add_iff N).mpr ha_sq
    have heq_ico : ∑ k ∈ Finset.Ico N (M + N), a k ^ 2 = ∑ k ∈ Finset.range M, a (k + N) ^ 2 := by
      refine Finset.sum_bij (fun k _ => k - N)
        (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
        (fun k1 hk1 k2 hk2 h => by
          rw [Finset.mem_Ico] at hk1 hk2; omega)
        (fun k hk => by
          rw [Finset.mem_range] at hk
          exact ⟨k + N, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun k hk => by
          rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hk).1])
    rw [heq_ico]
    exact hsum_shift.sum_le_tsum (Finset.range M) fun _ _ => sq_nonneg _
  have hDiff_mem : ∀ N : ℕ, MemLp (fun ω => exactFilter a e t ω - S N ω) 2 P := by
    intro N
    have hS_meas : Measurable (S N) :=
      Finset.measurable_sum _ fun k _ => measurable_const.mul (he_meas _)
    have hmeas_fn : Measurable (fun ω => exactFilter a e t ω - S N ω) :=
      (measurable_exactFilter a he_meas t).sub hS_meas
    rw [memLp_two_iff_integrable_sq hmeas_fn.aestronglyMeasurable]
    refine ⟨(hmeas_fn.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
    exact (hTail_lint N).trans_lt ENNReal.ofReal_lt_top
  have hf_mem : MemLp (exactFilter a e t) 2 P := by
    have hsum_fn : (fun ω => (exactFilter a e t ω - S 0 ω) + S 0 ω) = exactFilter a e t := by
      ext ω; ring
    have h0 := (hDiff_mem 0).add (memLp_pow_of_hasLaw_gaussianReal (hS_law 0) 2)
    change MemLp (fun ω => (exactFilter a e t ω - S 0 ω) + S 0 ω) 2 P at h0
    rwa [hsum_fn] at h0
  have hTail_int : ∀ N : ℕ,
      ∫ ω, (exactFilter a e t ω - S N ω) ^ 2 ∂P ≤ (v : ℝ) * ∑' k, a (k + N) ^ 2 := by
    intro N
    have hint_diff : Integrable (fun ω => (exactFilter a e t ω - S N ω) ^ 2) P :=
      integrable_pow_of_memLp (hDiff_mem N)
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg v.2 (tsum_nonneg fun _ => sq_nonneg _))).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ => sq_nonneg _)]
    exact hTail_lint N
  have hL2_tend : Tendsto (fun N : ℕ => ∫ ω, (S N ω - exactFilter a e t ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have htail_tend : Tendsto (fun N : ℕ => (v : ℝ) * ∑' k, a (k + N) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_sum_nat_add (fun k => a k ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail_tend
      (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun N => ?_)
    have heq : (fun ω => (S N ω - exactFilter a e t ω) ^ 2) =
        fun ω => (exactFilter a e t ω - S N ω) ^ 2 := by
      ext ω; ring
    rw [heq]
    exact hTail_int N
  obtain ⟨hf_law, _⟩ := hasLaw_L2_limit_of_linearComb hS_law hf_mem hL2_tend
  have hvar_eq : ∫ ω, exactFilter a e t ω ^ 2 ∂P = (v : ℝ) * ∑' k, a k ^ 2 := by
    have hS_sq_tend : Tendsto (fun N => ∫ ω, S N ω ^ 2 ∂P) atTop (𝓝 ((v : ℝ) * ∑' k, a k ^ 2)) := by
      have heq_var : (fun N => ∫ ω, S N ω ^ 2 ∂P) = fun N => (v : ℝ) * ∑ k ∈ Finset.range N, a k ^ 2 := by
        ext N
        exact integral_hasLaw_gaussianReal_sq (hS_law N)
      rw [heq_var]
      exact tendsto_const_nhds.mul ha_sq.hasSum.tendsto_sum_nat
    have h_int_tend : Tendsto (fun N => ∫ ω, S N ω ^ 2 ∂P) atTop
        (𝓝 (∫ ω, exactFilter a e t ω ^ 2 ∂P)) := by
      have h_sub : Tendsto (fun N => ∫ ω, S N ω ^ 2 ∂P - ∫ ω, exactFilter a e t ω ^ 2 ∂P) atTop (𝓝 0) := by
        have hS_mem : ∀ N, MemLp (S N) 2 P := fun N => memLp_pow_of_hasLaw_gaussianReal (hS_law N) 2
        have htend_rhs : Tendsto (fun N =>
            Real.sqrt (∫ ω, (S N ω - exactFilter a e t ω) ^ 2 ∂P) *
              Real.sqrt (2 * ∫ ω, (S N ω - exactFilter a e t ω) ^ 2 ∂P +
                8 * ∫ ω, exactFilter a e t ω ^ 2 ∂P)) atTop (𝓝 0) := by
          have h_left : Tendsto (fun N => Real.sqrt (∫ ω, (S N ω - exactFilter a e t ω) ^ 2 ∂P))
              atTop (𝓝 0) := by simpa using hL2_tend.sqrt
          have h_right : Tendsto (fun N =>
              Real.sqrt (2 * ∫ ω, (S N ω - exactFilter a e t ω) ^ 2 ∂P +
                8 * ∫ ω, exactFilter a e t ω ^ 2 ∂P))
              atTop (𝓝 (Real.sqrt (8 * ∫ ω, exactFilter a e t ω ^ 2 ∂P))) := by
            refine Tendsto.sqrt ?_
            simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hL2_tend).add tendsto_const_nhds
          simpa using h_left.mul h_right
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
          (fun _ => norm_nonneg _) (fun N => by
            simpa [Real.norm_eq_abs] using abs_integral_sq_diff_le (hS_mem N) hf_mem)
      have hadd : Tendsto (fun N => ∫ ω, S N ω ^ 2 ∂P) atTop
          (𝓝 (0 + ∫ ω, exactFilter a e t ω ^ 2 ∂P)) :=
        (h_sub.add (tendsto_const_nhds (x := ∫ ω, exactFilter a e t ω ^ 2 ∂P))).congr
          (fun N => by ring)
      simpa using hadd
    exact tendsto_nhds_unique h_int_tend hS_sq_tend
  refine ⟨hf_mem, ha_sq, hTail_int, ?_⟩
  have hsub : (⟨∫ ω, exactFilter a e t ω ^ 2 ∂P, integral_nonneg fun _ => sq_nonneg _⟩ : ℝ≥0) =
      ⟨(v : ℝ) * ∑' k, a k ^ 2, mul_nonneg v.2 (tsum_nonneg fun _ => sq_nonneg _)⟩ := by
    apply Subtype.ext
    exact hvar_eq
  rwa [← hsub]

lemma indepFun_of_measurable_disjoint_e {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : ℤ → Ω → ℝ} (he_meas : ∀ s, Measurable (e s)) (he_indep : iIndepFun e P)
    {S T : Set ℤ} (hST : Disjoint S T) {f g : Ω → ℝ}
    (hf : Measurable[⨆ s ∈ S, MeasurableSpace.comap (e s) inferInstance] f)
    (hg : Measurable[⨆ s ∈ T, MeasurableSpace.comap (e s) inferInstance] g) :
    IndepFun f g P := by
  have h_le : ∀ s : ℤ, MeasurableSpace.comap (e s) inferInstance ≤ ‹MeasurableSpace Ω› :=
    fun s => (he_meas s).comap_le
  have h_ind := indep_iSup_of_disjoint h_le he_indep.iIndep hST
  exact indep_of_indep_of_le h_ind hf.comap_le hg.comap_le

lemma indepFun_of_measurable_disjoint_e' {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {e : ℤ → Ω → ℝ} (he_meas : ∀ s, Measurable (e s)) (he_indep : iIndepFun e P)
    {S T : Set ℤ} (hST : Disjoint S T) {f : Ω → α} {g : Ω → β}
    (hf : Measurable[⨆ s ∈ S, MeasurableSpace.comap (e s) inferInstance] f)
    (hg : Measurable[⨆ s ∈ T, MeasurableSpace.comap (e s) inferInstance] g) :
    IndepFun f g P := by
  have h_le : ∀ s : ℤ, MeasurableSpace.comap (e s) inferInstance ≤ ‹MeasurableSpace Ω› :=
    fun s => (he_meas s).comap_le
  have h_ind := indep_iSup_of_disjoint h_le he_indep.iIndep hST
  exact indep_of_indep_of_le h_ind hf.comap_le hg.comap_le

lemma exactFilter_shift_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (t : ℤ) (d : ℕ) :
    exactFilter a e (t + d) =ᵐ[P] fun ω =>
      (∑ k ∈ Finset.range d, a k * e (t + d - k) ω) +
        exactFilter (fun k => a (k + d)) e t ω := by
  have ha_shift : Summable (fun k => |a (k + d)|) := (summable_nat_add_iff d).mpr ha
  filter_upwards [exactFilter_ae_eq_tsum he_meas he_law ha (t + d),
    summable_series_ae he_meas he_law ha (t + d),
    exactFilter_ae_eq_tsum he_meas he_law ha_shift t] with ω h1 hsum h2
  rw [h1, h2, ← hsum.sum_add_tsum_nat_add d]
  congr 1
  refine tsum_congr fun k => ?_
  have hidx : (t + (d : ℤ)) - ((k + d : ℕ) : ℤ) = t - (k : ℤ) := by push_cast; ring
  rw [hidx]

lemma exactFilter_shift_down_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (t : ℤ) (j : ℕ) :
    exactFilter a e (t - j) =ᵐ[P]
      exactFilter (fun k => if j ≤ k then a (k - j) else 0) e t := by
  let b : ℕ → ℝ := fun k => if j ≤ k then a (k - j) else 0
  have hb : Summable (fun k => |b k|) := by
    rw [← summable_nat_add_iff j]
    refine ha.congr fun k => ?_
    simp [b]
  filter_upwards [exactFilter_ae_eq_tsum he_meas he_law ha (t - j),
    summable_series_ae he_meas he_law hb t,
    exactFilter_ae_eq_tsum he_meas he_law hb t] with ω h1 hsum_b h2
  rw [h1, h2, ← hsum_b.sum_add_tsum_nat_add j]
  have hzero : ∑ k ∈ Finset.range j, b k * e (t - k) ω = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hnot : ¬ j ≤ k := not_le.mpr hk
    simp [b, hnot]
  rw [hzero, zero_add]
  refine tsum_congr fun k => ?_
  have hle : j ≤ k + j := Nat.le_add_left j k
  have hidx : t - ((k + j : ℕ) : ℤ) = (t - (j : ℤ)) - (k : ℤ) := by push_cast; ring
  simp only [b, hle, ↓reduceIte, Nat.add_sub_cancel]
  rw [hidx]

lemma integral_exactFilter_mul_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {a b : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (hb : Summable (fun k => |b k|))
    (t : ℤ) :
    ∫ ω, exactFilter a e t ω * exactFilter b e t ω ∂P = (v : ℝ) * ∑' k, a k * b k := by
  have ha_info := exactFilter_memLp_two_and_hasLaw he_meas he_indep he_law ha t
  have hb_info := exactFilter_memLp_two_and_hasLaw he_meas he_indep he_law hb t
  let fa := exactFilter a e t
  let fb := exactFilter b e t
  let Sa : ℕ → Ω → ℝ := fun N ω => ∑ k ∈ Finset.range N, a k * e (t - k) ω
  let Sb : ℕ → Ω → ℝ := fun N ω => ∑ k ∈ Finset.range N, b k * e (t - k) ω
  have hab_summ : Summable (fun k => a k * b k) := by
    refine (hb.mul_left (∑' k, |a k|)).of_norm_bounded fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (ha.le_tsum k fun _ _ => abs_nonneg _) (abs_nonneg _)
  have hS_prod : ∀ N, ∫ ω, Sa N ω * Sb N ω ∂P = (v : ℝ) * ∑ k ∈ Finset.range N, a k * b k := by
    intro N
    let ca : ℤ → ℝ := fun s => a (t - s).toNat
    let cb : ℤ → ℝ := fun s => b (t - s).toNat
    have hEqA : Sa N = fun ω => ∑ s ∈ Finset.Ioc (t - N) t, ca s * e s ω := by
      ext ω; dsimp [Sa]
      refine Finset.sum_bij (fun k _ => t - (k : ℤ))
        (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
        (fun _ _ _ _ h => by omega)
        (fun s hs => by rw [Finset.mem_Ioc] at hs; exact ⟨(t - s).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun k _ => by simp [ca])
    have hEqB : Sb N = fun ω => ∑ s ∈ Finset.Ioc (t - N) t, cb s * e s ω := by
      ext ω; dsimp [Sb]
      refine Finset.sum_bij (fun k _ => t - (k : ℤ))
        (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
        (fun _ _ _ _ h => by omega)
        (fun s hs => by rw [Finset.mem_Ioc] at hs; exact ⟨(t - s).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun k _ => by simp [cb])
    have hSumEq : ∑ s ∈ Finset.Ioc (t - N) t, ca s * cb s = ∑ k ∈ Finset.range N, a k * b k := by
      symm
      refine Finset.sum_bij (fun k _ => t - (k : ℤ))
        (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
        (fun _ _ _ _ h => by omega)
        (fun s hs => by rw [Finset.mem_Ioc] at hs; exact ⟨(t - s).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun k _ => by simp [ca, cb])
    have hmul_fn : (fun ω => Sa N ω * Sb N ω) =
        fun ω => (∑ s ∈ Finset.Ioc (t - N) t, ca s * e s ω) *
          (∑ s ∈ Finset.Ioc (t - N) t, cb s * e s ω) := by
      ext ω; rw [congrFun hEqA ω, congrFun hEqB ω]
    rw [hmul_fn, integral_linearComb_mul he_meas he_indep he_law, hSumEq]
  have hRHS_tend : Tendsto (fun N => ∫ ω, Sa N ω * Sb N ω ∂P) atTop
      (𝓝 ((v : ℝ) * ∑' k, a k * b k)) := by
    simp_rw [hS_prod]
    exact tendsto_const_nhds.mul hab_summ.hasSum.tendsto_sum_nat
  have hLHS_tend : Tendsto (fun N => ∫ ω, Sa N ω * Sb N ω ∂P) atTop
      (𝓝 (∫ ω, fa ω * fb ω ∂P)) := by
    have hSa_mem : ∀ N, MemLp (Sa N) 2 P := fun N =>
      memLp_finsetSum _ fun k _ => (memLp_pow_of_hasLaw_gaussianReal (he_law _) 2).const_mul _
    have hSb_mem : ∀ N, MemLp (Sb N) 2 P := fun N =>
      memLp_finsetSum _ fun k _ => (memLp_pow_of_hasLaw_gaussianReal (he_law _) 2).const_mul _
    have h22 : Real.HolderConjugate 2 2 := by
      have h := Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 2)
      rwa [show (Real.conjExponent 2 : ℝ) = 2 by rw [Real.conjExponent]; norm_num] at h
    have hbound : ∀ N, |∫ ω, Sa N ω * Sb N ω ∂P - ∫ ω, fa ω * fb ω ∂P| ≤
        Real.sqrt (∫ ω, (Sa N ω - fa ω) ^ 2 ∂P) * Real.sqrt (∫ ω, Sb N ω ^ 2 ∂P) +
          Real.sqrt (∫ ω, fa ω ^ 2 ∂P) * Real.sqrt (∫ ω, (Sb N ω - fb ω) ^ 2 ∂P) := by
      intro N
      have hsub_int : ∫ ω, Sa N ω * Sb N ω ∂P - ∫ ω, fa ω * fb ω ∂P =
          ∫ ω, (Sa N ω * Sb N ω - fa ω * fb ω) ∂P :=
        (integral_sub ((hSa_mem N).integrable_mul (hSb_mem N))
          (ha_info.1.integrable_mul hb_info.1)).symm
      rw [hsub_int]
      have hsplit : ∀ ω, Sa N ω * Sb N ω - fa ω * fb ω =
          (Sa N ω - fa ω) * Sb N ω + fa ω * (Sb N ω - fb ω) := fun ω => by ring
      simp_rw [hsplit]
      have hadd_int : ∫ ω, (Sa N ω - fa ω) * Sb N ω + fa ω * (Sb N ω - fb ω) ∂P =
          (∫ ω, (Sa N ω - fa ω) * Sb N ω ∂P) + (∫ ω, fa ω * (Sb N ω - fb ω) ∂P) :=
        integral_add (((hSa_mem N).sub ha_info.1).integrable_mul (hSb_mem N))
          (ha_info.1.integrable_mul ((hSb_mem N).sub hb_info.1))
      rw [hadd_int]
      have hCS_fn : ∀ {u w : Ω → ℝ}, MemLp u 2 P → MemLp w 2 P →
          |∫ ω, u ω * w ω ∂P| ≤ Real.sqrt (∫ ω, u ω ^ 2 ∂P) * Real.sqrt (∫ ω, w ω ^ 2 ∂P) := by
        intro u w hu hw
        have h1 : |∫ ω, u ω * w ω ∂P| ≤ ∫ ω, |u ω| * |w ω| ∂P :=
          abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun ω => abs_mul _ _))
        have hm_u : MemLp (fun ω => |u ω|) (ENNReal.ofReal 2) P := by
          rw [ENNReal.ofReal_ofNat]; change MemLp |u| 2 P; exact hu.abs
        have hm_w : MemLp (fun ω => |w ω|) (ENNReal.ofReal 2) P := by
          rw [ENNReal.ofReal_ofNat]; change MemLp |w| 2 P; exact hw.abs
        have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg h22
          (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _) hm_u hm_w
        have hu2 : (∫ ω, |u ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt (∫ ω, u ω ^ 2 ∂P) := by
          rw [Real.sqrt_eq_rpow]
          congr 1; exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [Real.rpow_two, sq_abs])
        have hw2 : (∫ ω, |w ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt (∫ ω, w ω ^ 2 ∂P) := by
          rw [Real.sqrt_eq_rpow]
          congr 1; exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [Real.rpow_two, sq_abs])
        rw [hu2, hw2] at hcs
        exact h1.trans hcs
      exact (abs_add_le _ _).trans (add_le_add
        (hCS_fn ((hSa_mem N).sub ha_info.1) (hSb_mem N))
        (hCS_fn ha_info.1 ((hSb_mem N).sub hb_info.1)))
    have hSa_tail : Tendsto (fun N => Real.sqrt (∫ ω, (Sa N ω - fa ω) ^ 2 ∂P)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N => (v : ℝ) * ∑' k, a (k + N) ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_sum_nat_add (fun k => a k ^ 2))
      have hle : Tendsto (fun N => ∫ ω, (Sa N ω - fa ω) ^ 2 ∂P) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
          (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun N => by
            have heq : (fun ω => (Sa N ω - fa ω) ^ 2) =
                fun ω => (exactFilter a e t ω - ∑ k ∈ Finset.range N, a k * e (t - k) ω) ^ 2 := by
              ext ω; dsimp [fa, Sa]; ring
            rw [heq]
            exact ha_info.2.2.1 N)
      simpa using hle.sqrt
    have hSb_tail : Tendsto (fun N => Real.sqrt (∫ ω, (Sb N ω - fb ω) ^ 2 ∂P)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N => (v : ℝ) * ∑' k, b (k + N) ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_sum_nat_add (fun k => b k ^ 2))
      have hle : Tendsto (fun N => ∫ ω, (Sb N ω - fb ω) ^ 2 ∂P) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
          (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun N => by
            have heq : (fun ω => (Sb N ω - fb ω) ^ 2) =
                fun ω => (exactFilter b e t ω - ∑ k ∈ Finset.range N, b k * e (t - k) ω) ^ 2 := by
              ext ω; dsimp [fb, Sb]; ring
            rw [heq]
            exact hb_info.2.2.1 N)
      simpa using hle.sqrt
    have hSb_bound : ∀ N, Real.sqrt (∫ ω, Sb N ω ^ 2 ∂P) ≤ Real.sqrt ((v : ℝ) * ∑' k, b k ^ 2) := by
      intro N
      refine Real.sqrt_le_sqrt ?_
      have heq_b : ∫ ω, Sb N ω ^ 2 ∂P = (v : ℝ) * ∑ k ∈ Finset.range N, b k ^ 2 := by
        let cb : ℤ → ℝ := fun s => b (t - s).toNat
        have hEqB : Sb N = fun ω => ∑ s ∈ Finset.Ioc (t - N) t, cb s * e s ω := by
          ext ω; dsimp [Sb]
          refine Finset.sum_bij (fun k _ => t - (k : ℤ))
            (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
            (fun _ _ _ _ h => by omega)
            (fun s hs => by
              rw [Finset.mem_Ioc] at hs
              exact ⟨(t - s).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
            (fun k _ => by simp [cb])
        have hSumEq : ∑ s ∈ Finset.Ioc (t - N) t, cb s * cb s = ∑ k ∈ Finset.range N, b k ^ 2 := by
          symm
          refine Finset.sum_bij (fun k _ => t - (k : ℤ))
            (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
            (fun _ _ _ _ h => by omega)
            (fun s hs => by
              rw [Finset.mem_Ioc] at hs
              exact ⟨(t - s).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
            (fun k _ => by simp [cb, sq])
        have hmul_fn : (fun ω => Sb N ω ^ 2) =
            fun ω => (∑ s ∈ Finset.Ioc (t - N) t, cb s * e s ω) *
              (∑ s ∈ Finset.Ioc (t - N) t, cb s * e s ω) := by
          ext ω; rw [congrFun hEqB ω, sq]
        rw [hmul_fn, integral_linearComb_mul he_meas he_indep he_law, hSumEq]
      rw [heq_b]
      exact mul_le_mul_of_nonneg_left
        (hb_info.2.1.sum_le_tsum (Finset.range N) fun _ _ => sq_nonneg _) v.2
    have hRHS_bound_tend : Tendsto (fun N =>
        Real.sqrt (∫ ω, (Sa N ω - fa ω) ^ 2 ∂P) * Real.sqrt ((v : ℝ) * ∑' k, b k ^ 2) +
          Real.sqrt (∫ ω, fa ω ^ 2 ∂P) * Real.sqrt (∫ ω, (Sb N ω - fb ω) ^ 2 ∂P)) atTop (𝓝 0) := by
      simpa using (hSa_tail.mul tendsto_const_nhds).add (tendsto_const_nhds.mul hSb_tail)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS_bound_tend
      (fun _ => norm_nonneg _) (fun N => ?_)
    rw [Real.norm_eq_abs]
    refine (hbound N).trans (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left (hSb_bound N) (Real.sqrt_nonneg _)
  exact tendsto_nhds_unique hLHS_tend hRHS_tend

lemma integral_exactFilter_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {a b : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (hb : Summable (fun k => |b k|))
    {t1 t2 : ℤ} (ht : t1 ≤ t2) :
    ∫ ω, exactFilter a e t1 ω * exactFilter b e t2 ω ∂P =
      (v : ℝ) * ∑' k : ℕ, a k * b (k + (t2 - t1).toNat) := by
  let d : ℕ := (t2 - t1).toNat
  have ht1 : t1 = t2 - (d : ℤ) := by omega
  let a' : ℕ → ℝ := fun k => if d ≤ k then a (k - d) else 0
  have ha' : Summable (fun k => |a' k|) := by
    rw [← summable_nat_add_iff d]
    exact ha.congr fun k => by simp [a']
  have hshift := exactFilter_shift_down_ae he_meas he_law ha t2 d
  rw [← ht1] at hshift
  have hcongr : ∫ ω, exactFilter a e t1 ω * exactFilter b e t2 ω ∂P =
      ∫ ω, exactFilter a' e t2 ω * exactFilter b e t2 ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hshift] with ω hω
    rw [hω]
  rw [hcongr, integral_exactFilter_mul_zero he_meas he_indep he_law ha' hb t2]
  congr 1
  have hsumm : Summable (fun k => a' k * b k) := by
    refine (hb.mul_left (∑' k, |a' k|)).of_norm_bounded fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (ha'.le_tsum k fun _ _ => abs_nonneg _) (abs_nonneg _)
  rw [← hsumm.sum_add_tsum_nat_add d]
  have hzero : ∑ k ∈ Finset.range d, a' k * b k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hnot : ¬ d ≤ k := not_le.mpr hk
    simp [a', hnot]
  rw [hzero, zero_add]
  refine tsum_congr fun k => ?_
  have hle : d ≤ k + d := Nat.le_add_left d k
  dsimp only [a']
  simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
  rfl

lemma cov_exactFilter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k => |ψ k|))
    {x : ℤ → Ω → ℝ} (hx_eq : ∀ t, x t =ᵐ[P] exactFilter ψ e t) (s t : ℤ) :
    ∫ ω, x s ω * x t ω ∂P = lagCov ψ (v : ℝ) (t - s) := by
  have hcongr : ∫ ω, x s ω * x t ω ∂P =
      ∫ ω, exactFilter ψ e s ω * exactFilter ψ e t ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hx_eq s, hx_eq t] with ω hs ht
    rw [hs, ht]
  rw [hcongr]
  rcases le_or_gt s t with hst | hts
  · rw [integral_exactFilter_mul he_meas he_indep he_law hψ hψ hst]
    have hnat : (t - s).toNat = (t - s).natAbs := by omega
    rw [hnat, lagCov]
  · have hcomm : (fun ω => exactFilter ψ e s ω * exactFilter ψ e t ω) =
        fun ω => exactFilter ψ e t ω * exactFilter ψ e s ω := by
      ext ω; ring
    rw [hcomm, integral_exactFilter_mul he_meas he_indep he_law hψ hψ hts.le]
    have hnat : (s - t).toNat = (t - s).natAbs := by omega
    rw [hnat, lagCov]

lemma memLp_exactFilter_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (t : ℤ) (p : ℕ) :
    MemLp (exactFilter a e t) p P := by
  have hinfo := exactFilter_memLp_two_and_hasLaw he_meas he_indep he_law ha t
  exact memLp_pow_of_hasLaw_gaussianReal hinfo.2.2.2 p

lemma exactFilter_one_step_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1) (hψ : Summable (fun k => |ψ k|)) (t : ℤ) :
    exactFilter ψ e (t + 1) =ᵐ[P] fun ω => e (t + 1) ω + trueCondMean ψ e t ω := by
  have hshift := exactFilter_shift_ae he_meas he_law hψ t 1
  filter_upwards [hshift] with ω hω
  rw [show t + (1 : ℕ) = t + 1 by norm_cast] at hω
  rw [hω]
  simp [hψ0, trueCondMean]

lemma exactFilter_add_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {a b : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (hb : Summable (fun k => |b k|))
    (t : ℤ) :
    (fun ω => exactFilter a e t ω + exactFilter b e t ω) =ᵐ[P]
      exactFilter (fun k => a k + b k) e t := by
  have hab : Summable (fun k => |a k + b k|) :=
    (ha.add hb).of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => abs_add_le _ _)
  filter_upwards [exactFilter_ae_eq_tsum he_meas he_law ha t,
    exactFilter_ae_eq_tsum he_meas he_law hb t,
    exactFilter_ae_eq_tsum he_meas he_law hab t,
    summable_series_ae he_meas he_law ha t,
    summable_series_ae he_meas he_law hb t] with ω hfa hfb hfab hsa hsb
  rw [hfa, hfb, hfab, ← hsa.tsum_add hsb]
  exact tsum_congr fun k => by ring

lemma exactFilter_sub_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {a b : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (hb : Summable (fun k => |b k|))
    (t : ℤ) :
    (fun ω => exactFilter a e t ω - exactFilter b e t ω) =ᵐ[P]
      exactFilter (fun k => a k - b k) e t := by
  have hab : Summable (fun k => |a k - b k|) :=
    (ha.add hb).of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => abs_sub _ _)
  filter_upwards [exactFilter_ae_eq_tsum he_meas he_law ha t,
    exactFilter_ae_eq_tsum he_meas he_law hb t,
    exactFilter_ae_eq_tsum he_meas he_law hab t,
    summable_series_ae he_meas he_law ha t,
    summable_series_ae he_meas he_law hb t] with ω hfa hfb hfab hsa hsb
  rw [hfa, hfb, hfab, ← hsa.tsum_sub hsb]
  exact tsum_congr fun k => by ring

lemma exactFilter_const_mul_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    (c : ℝ) {a : ℕ → ℝ} (ha : Summable (fun k => |a k|)) (t : ℤ) :
    (fun ω => c * exactFilter a e t ω) =ᵐ[P] exactFilter (fun k => c * a k) e t := by
  have hca : Summable (fun k => |c * a k|) :=
    (ha.mul_left |c|).congr fun k => (abs_mul c (a k)).symm
  filter_upwards [exactFilter_ae_eq_tsum he_meas he_law ha t,
    exactFilter_ae_eq_tsum he_meas he_law hca t] with ω hfa hca_eq
  rw [hfa, hca_eq, ← tsum_mul_left]
  exact tsum_congr fun k => by ring

lemma exactFilter_finsetSum_ae {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    (S : Finset ι) (a : ι → ℕ → ℝ) (ha : ∀ i ∈ S, Summable (fun k => |a i k|)) (t : ℤ) :
    (fun ω => ∑ i ∈ S, exactFilter (a i) e t ω) =ᵐ[P]
      exactFilter (fun k => ∑ i ∈ S, a i k) e t := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have h0 : Summable (fun _ : ℕ => |(0 : ℝ)|) := by simp [summable_zero]
      filter_upwards [exactFilter_ae_eq_tsum he_meas he_law h0 t] with ω hω
      simp [hω]
  | insert i S hi ih =>
      have haS : ∀ j ∈ S, Summable (fun k => |a j k|) :=
        fun j hj => ha j (Finset.mem_insert_of_mem hj)
      have hai : Summable (fun k => |a i k|) := ha i (Finset.mem_insert_self i S)
      have ha_sum : Summable (fun k => |∑ j ∈ S, a j k|) := by
        refine (summable_sum fun j hj => haS j hj).of_nonneg_of_le (fun _ => abs_nonneg _)
          (fun k => Finset.abs_sum_le_sum_abs _ _)
      have hadd := exactFilter_add_ae he_meas he_law hai ha_sum t
      filter_upwards [ih haS, hadd] with ω hih hω
      simp only [Finset.sum_insert hi]
      rw [hih]
      exact hω

lemma trunc_proj_mse_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ}
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j)
    {A rbar : ℝ} (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (L : ℕ) (t : ℤ) :
    ∫ ω, (trueCondMean ψ e t ω - ∑ j : Fin L, φ j * exactFilter ψ e (t - j) ω) ^ 2 ∂P ≤
      (v : ℝ) * ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * L)) := by
  have hψ_summ : Summable (fun k => |ψ k|) := by
    refine (summable_geometric_of_lt_one hρ0 hρ1).of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun k => by rw [abs_of_nonneg (hψb k).1]; exact (hψb k).2)
  have hψ1_summ : Summable (fun k => |ψ (k + 1)|) := (summable_nat_add_iff 1).mpr hψ_summ
  let aTerm : Fin L → ℕ → ℝ := fun j k => φ j * (if (j : ℕ) ≤ k then ψ (k - j) else 0)
  have haTerm_summ : ∀ j : Fin L, Summable (fun k => |aTerm j k|) := by
    intro j
    have hshift : Summable (fun k => |if (j : ℕ) ≤ k then ψ (k - j) else 0|) := by
      rw [← summable_nat_add_iff (j : ℕ)]
      exact hψ_summ.congr fun k => by simp
    exact (hshift.mul_left |φ j|).congr fun k => by rw [← abs_mul]
  let φ_trunc : ℕ → ℝ := fun k => ∑ j : Fin L, aTerm j k
  have hφ_trunc_summ : Summable (fun k => |φ_trunc k|) :=
    (summable_sum fun j _ => haTerm_summ j).of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun k => Finset.abs_sum_le_sum_abs _ _)
  let δ : ℕ → ℝ := fun k => ψ (k + 1) - φ_trunc k
  have hδ_summ : Summable (fun k => |δ k|) :=
    (hψ1_summ.add hφ_trunc_summ).of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun k => abs_sub _ _)
  have hae_term : ∀ j : Fin L,
      (fun ω => φ j * exactFilter ψ e (t - j) ω) =ᵐ[P] exactFilter (aTerm j) e t := by
    intro j
    have h1 := exactFilter_shift_down_ae he_meas he_law hψ_summ t j
    have hshift_summ : Summable (fun k => |if (j : ℕ) ≤ k then ψ (k - j) else 0|) := by
      rw [← summable_nat_add_iff (j : ℕ)]
      exact hψ_summ.congr fun k => by simp
    have h2 := exactFilter_const_mul_ae he_meas he_law (φ j) hshift_summ t
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1]
    exact hω2
  have hae_finset : (fun ω => ∑ j : Fin L, φ j * exactFilter ψ e (t - j) ω) =ᵐ[P]
      exactFilter φ_trunc e t := by
    have hsum_ae := exactFilter_finsetSum_ae he_meas he_law Finset.univ aTerm
      (fun j _ => haTerm_summ j) t
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin L, φ j * exactFilter ψ e (t - j) ω = exactFilter (aTerm j) e t ω :=
      ae_all_iff.mpr hae_term
    filter_upwards [hall, hsum_ae] with ω hω hsum
    rw [Finset.sum_congr rfl fun j _ => hω j]
    exact hsum
  have hae_diff : (fun ω => trueCondMean ψ e t ω - ∑ j : Fin L, φ j * exactFilter ψ e (t - j) ω) =ᵐ[P]
      exactFilter δ e t := by
    have hsub := exactFilter_sub_ae he_meas he_law hψ1_summ hφ_trunc_summ t
    filter_upwards [hae_finset, hsub] with ω hω1 hω2
    dsimp only [trueCondMean] at hω2 ⊢
    rw [hω1]
    exact hω2
  have hint_eq : ∫ ω, (trueCondMean ψ e t ω - ∑ j : Fin L, φ j * exactFilter ψ e (t - j) ω) ^ 2 ∂P =
      (v : ℝ) * ∑' k, δ k ^ 2 := by
    have h1 : ∫ ω, (trueCondMean ψ e t ω - ∑ j : Fin L, φ j * exactFilter ψ e (t - j) ω) ^ 2 ∂P =
        ∫ ω, exactFilter δ e t ω * exactFilter δ e t ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hae_diff] with ω hω
      rw [hω, sq]
    rw [h1, integral_exactFilter_mul_zero he_meas he_indep he_law hδ_summ hδ_summ t]
    simp_rw [sq]
  rw [hint_eq]
  refine mul_le_mul_of_nonneg_left ?_ v.2
  have hδ_lt : ∀ k, k < L → δ k = 0 := by
    intro k hk
    dsimp only [δ, φ_trunc, aTerm]
    rw [hψ_rec k, sub_eq_zero]
    have hpull : ∑ i ∈ Finset.range L, φ i * (if i ≤ k then ψ (k - i) else 0) =
        ∑ i ∈ Finset.range L, (if i ≤ k then φ i * ψ (k - i) else 0) :=
      Finset.sum_congr rfl fun i _ => mul_ite_zero _ _ _
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => φ j * (if j ≤ k then ψ (k - j) else 0)) L,
      hpull, ← Finset.sum_filter]
    symm
    refine Finset.sum_congr ?_ fun j hj => ?_
    · ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · simp only [Finset.mem_range] at hj
      have hle : j ≤ k := by omega
      simp
  have hδ_ge : ∀ n : ℕ, δ (n + L) = ∑ m ∈ Finset.range (n + 1), φ (m + L) * ψ (n - m) := by
    intro n
    dsimp only [δ, φ_trunc, aTerm]
    rw [hψ_rec (n + L),
      Fin.sum_univ_eq_sum_range (fun j : ℕ => φ j * (if j ≤ n + L then ψ (n + L - j) else 0)) L]
    have hfilt : ∑ j ∈ Finset.range L, φ j * (if j ≤ n + L then ψ (n + L - j) else 0) =
        ∑ j ∈ Finset.range L, φ j * ψ (n + L - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hle : j ≤ n + L := by omega
      simp [hle]
    rw [hfilt, ← Finset.sum_range_add_sum_Ico _ (by omega : L ≤ n + L + 1), add_sub_cancel_left]
    refine Finset.sum_bij (fun j _ => j - L)
      (fun j hj => by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
      (fun j1 hj1 j2 hj2 h => by rw [Finset.mem_Ico] at hj1 hj2; omega)
      (fun m hm => by
        rw [Finset.mem_range] at hm
        exact ⟨m + L, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun j hj => by
        rw [Finset.mem_Ico] at hj
        have h1 : j - L + L = j := by omega
        have h2 : n - (j - L) = n + L - j := by omega
        rw [h1, h2])
  let τ : ℕ → ℝ := fun m => φ (m + L)
  have hτ_nonneg : ∀ m, 0 ≤ τ m := fun m => hφ_nonneg (m + L)
  have hτ_decay : ∀ m, τ m ≤ (A * rbar ^ L) * rbar ^ m := by
    intro m
    calc τ m = φ (m + L) := rfl
      _ ≤ A * rbar ^ (m + L) := hφ_decay (m + L)
      _ = (A * rbar ^ L) * rbar ^ m := by rw [pow_add]; ring
  have hτ_summ : Summable τ :=
    ((summable_geometric_of_lt_one hrbar0.le hrbar1).mul_left (A * rbar ^ L)).of_nonneg_of_le
      hτ_nonneg hτ_decay
  have hτ_tsum : ∑' m, τ m ≤ A / (1 - rbar) * rbar ^ L := by
    have hgeom : Summable (fun m => (A * rbar ^ L) * rbar ^ m) :=
      (summable_geometric_of_lt_one hrbar0.le hrbar1).mul_left (A * rbar ^ L)
    calc ∑' m, τ m
        ≤ ∑' m, (A * rbar ^ L) * rbar ^ m := hτ_summ.tsum_le_tsum hτ_decay hgeom
      _ = (A * rbar ^ L) * (1 - rbar)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hrbar0.le hrbar1]
      _ = A / (1 - rbar) * rbar ^ L := by ring
  have hψ_sq_summ : Summable (fun k => ψ k ^ 2) := by
    have hr2 : ρ ^ 2 < 1 := by nlinarith
    refine (summable_geometric_of_lt_one (sq_nonneg ρ) hr2).of_nonneg_of_le
      (fun _ => sq_nonneg _) (fun k => ?_)
    calc ψ k ^ 2 ≤ (ρ ^ k) ^ 2 := pow_le_pow_left₀ (hψb k).1 (hψb k).2 2
      _ = (ρ ^ 2) ^ k := by ring
  have hψ_sq_tsum : ∑' k, ψ k ^ 2 ≤ (1 - ρ ^ 2)⁻¹ := by
    have hr2 : ρ ^ 2 < 1 := by nlinarith
    have hgeom := summable_geometric_of_lt_one (sq_nonneg ρ) hr2
    calc ∑' k, ψ k ^ 2 ≤ ∑' k, (ρ ^ 2) ^ k :=
          hψ_sq_summ.tsum_le_tsum (fun k => by
            calc ψ k ^ 2 ≤ (ρ ^ k) ^ 2 := pow_le_pow_left₀ (hψb k).1 (hψb k).2 2
              _ = (ρ ^ 2) ^ k := by ring) hgeom
      _ = (1 - ρ ^ 2)⁻¹ := tsum_geometric_of_lt_one (sq_nonneg ρ) hr2
  have hδ_sq_summ : Summable (fun k => δ k ^ 2) := by
    refine (hδ_summ.mul_left (∑' k, |δ k|)).of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
    rw [sq, ← abs_mul_abs_self (δ k)]
    exact mul_le_mul_of_nonneg_right (hδ_summ.le_tsum k fun _ _ => abs_nonneg _) (abs_nonneg _)
  rw [← hδ_sq_summ.sum_add_tsum_nat_add L]
  have hzero_lt : ∑ k ∈ Finset.range L, δ k ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [hδ_lt k (Finset.mem_range.mp hk), sq, mul_zero]
  rw [hzero_lt, zero_add]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, δ (n + L) ^ 2 ≤
      (∑' m, τ m) ^ 2 * ∑' k, ψ k ^ 2 := by
    intro N
    have hrow : ∀ n, δ (n + L) ^ 2 ≤
        (∑ m ∈ Finset.range (n + 1), τ m) * ∑ m ∈ Finset.range (n + 1), τ m * ψ (n - m) ^ 2 := by
      intro n
      rw [hδ_ge n]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
        (fun m => Real.sqrt (τ m)) (fun m => Real.sqrt (τ m) * ψ (n - m))
      have h1 : (∑ m ∈ Finset.range (n + 1), Real.sqrt (τ m) * (Real.sqrt (τ m) * ψ (n - m))) ^ 2 =
          (∑ m ∈ Finset.range (n + 1), τ m * ψ (n - m)) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hτ_nonneg m)]
      have h2 : ∑ m ∈ Finset.range (n + 1), Real.sqrt (τ m) ^ 2 = ∑ m ∈ Finset.range (n + 1), τ m :=
        Finset.sum_congr rfl fun m _ => Real.sq_sqrt (hτ_nonneg m)
      have h3 : ∑ m ∈ Finset.range (n + 1), (Real.sqrt (τ m) * ψ (n - m)) ^ 2 =
          ∑ m ∈ Finset.range (n + 1), τ m * ψ (n - m) ^ 2 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_pow, Real.sq_sqrt (hτ_nonneg m)]
      rwa [h1, h2, h3] at hcs
    have hτ_le_tsum : ∀ n, ∑ m ∈ Finset.range (n + 1), τ m ≤ ∑' m, τ m :=
      fun n => hτ_summ.sum_le_tsum _ fun _ _ => hτ_nonneg _
    calc ∑ n ∈ Finset.range N, δ (n + L) ^ 2
        ≤ ∑ n ∈ Finset.range N,
            (∑' m, τ m) * ∑ m ∈ Finset.range (n + 1), τ m * ψ (n - m) ^ 2 := by
          refine Finset.sum_le_sum fun n _ => (hrow n).trans ?_
          exact mul_le_mul_of_nonneg_right (hτ_le_tsum n)
            (Finset.sum_nonneg fun m _ => mul_nonneg (hτ_nonneg m) (sq_nonneg _))
      _ = (∑' m, τ m) * ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1), τ m * ψ (n - m) ^ 2 := by
          rw [Finset.mul_sum]
      _ = (∑' m, τ m) * ∑ n ∈ Finset.range N,
            ∑ m ∈ Finset.range N, (if m ≤ n then τ m * ψ (n - m) ^ 2 else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.mem_range] at hn
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun m _ => rfl
          ext m
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
      _ = (∑' m, τ m) * ∑ m ∈ Finset.range N,
            τ m * ∑ n ∈ Finset.range N, (if m ≤ n then ψ (n - m) ^ 2 else 0) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> ring
      _ ≤ (∑' m, τ m) * ∑ m ∈ Finset.range N, τ m * ∑' k, ψ k ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_)
            (tsum_nonneg hτ_nonneg)
          refine mul_le_mul_of_nonneg_left ?_ (hτ_nonneg m)
          have hshift_eq : ∑ n ∈ Finset.range N, (if m ≤ n then ψ (n - m) ^ 2 else 0) =
              ∑ k ∈ Finset.range (N - m), ψ k ^ 2 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun n _ => n - m)
              (fun n hn => by
                rw [Finset.mem_filter, Finset.mem_range] at hn
                rw [Finset.mem_range]; omega)
              (fun n1 hn1 n2 hn2 h => by
                rw [Finset.mem_filter] at hn1 hn2; omega)
              (fun k hk => by
                rw [Finset.mem_range] at hk
                exact ⟨k + m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
                  Nat.le_add_left m k⟩, Nat.add_sub_cancel k m⟩)
              (fun _ _ => rfl)
          rw [hshift_eq]
          exact hψ_sq_summ.sum_le_tsum _ fun _ _ => sq_nonneg _
      _ = (∑' m, τ m) * ((∑ m ∈ Finset.range N, τ m) * ∑' k, ψ k ^ 2) := by
          rw [← Finset.sum_mul]
      _ ≤ (∑' m, τ m) * ((∑' m, τ m) * ∑' k, ψ k ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (tsum_nonneg hτ_nonneg)
          exact mul_le_mul_of_nonneg_right (hτ_summ.sum_le_tsum _ fun _ _ => hτ_nonneg _)
            (tsum_nonneg fun _ => sq_nonneg _)
      _ = (∑' m, τ m) ^ 2 * ∑' k, ψ k ^ 2 := by ring
  have hδ_shift_summ : Summable (fun n => δ (n + L) ^ 2) :=
    (summable_nat_add_iff L).mpr hδ_sq_summ
  have htsum_bound : ∑' n, δ (n + L) ^ 2 ≤ (∑' m, τ m) ^ 2 * ∑' k, ψ k ^ 2 :=
    hδ_shift_summ.tsum_le_of_sum_le fun s => by
      obtain ⟨N, hN⟩ := s.exists_nat_subset_range
      exact (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => sq_nonneg _).trans (hpart N)
  refine htsum_bound.trans ?_
  calc (∑' m, τ m) ^ 2 * ∑' k, ψ k ^ 2
      ≤ (A / (1 - rbar) * rbar ^ L) ^ 2 * (1 - ρ ^ 2)⁻¹ :=
        mul_le_mul (pow_le_pow_left₀ (tsum_nonneg hτ_nonneg) hτ_tsum 2)
          hψ_sq_tsum (tsum_nonneg fun _ => sq_nonneg _) (by positivity)
    _ = (A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * L) := by ring

lemma popARProj_mulVec {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j) {v : ℝ} (hv : 0 < v) (L : ℕ) :
    popGram ψ v L *ᵥ popARProj ψ v L = popScore ψ v L := by
  have hfloor : MinEigFloor (popGram ψ v L) (v / 4) := fun u =>
    (ingWei_popGram_spectral_bounds hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay
      hv.le L u).1
  have hdet : IsUnit (popGram ψ v L).det :=
    ((popGram ψ v L).isUnit_iff_isUnit_det).mp
      (minEigFloor_posDef (popGram_transpose ψ v L) (by linarith) hfloor).isUnit
  dsimp [popARProj]
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]

lemma popARProj_orth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    (hψ_summ : Summable (fun k => |ψ k|)) (L : ℕ) (t : ℤ) (i : Fin L) :
    ∫ ω, (trueCondMean ψ e t ω - ∑ j : Fin L, popARProj ψ (v : ℝ) L j * exactFilter ψ e (t - j) ω) *
      exactFilter ψ e (t - i) ω ∂P = 0 := by
  let xE : ℤ → Ω → ℝ := exactFilter ψ e
  have hxi_mem : ∀ s : ℤ, MemLp (xE s) 2 P := fun s => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ s 2
  have hψ1_summ : Summable (fun k => |ψ (k + 1)|) := (summable_nat_add_iff 1).mpr hψ_summ
  have hM_mem : MemLp (trueCondMean ψ e t) 2 P :=
    memLp_exactFilter_pow he_meas he_indep he_law hψ1_summ t 2
  have he_mem : MemLp (e (t + 1)) 2 P := memLp_pow_of_hasLaw_gaussianReal (he_law (t + 1)) 2
  have hstep_int : ∫ ω, trueCondMean ψ e t ω * xE (t - i) ω ∂P =
      ∫ ω, xE (t + 1) ω * xE (t - i) ω ∂P := by
    have h1 : ∫ ω, xE (t + 1) ω * xE (t - i) ω ∂P =
        ∫ ω, (e (t + 1) ω + trueCondMean ψ e t ω) * xE (t - i) ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [exactFilter_one_step_ae he_meas he_law hψ0 hψ_summ t] with ω hω
      dsimp only [xE]
      rw [hω]
    have h2 : (fun ω => (e (t + 1) ω + trueCondMean ψ e t ω) * xE (t - i) ω) =
        fun ω => e (t + 1) ω * xE (t - i) ω + trueCondMean ψ e t ω * xE (t - i) ω := by
      ext ω; ring
    have hadd_step : ∫ ω, e (t + 1) ω * xE (t - i) ω + trueCondMean ψ e t ω * xE (t - i) ω ∂P =
        ∫ ω, e (t + 1) ω * xE (t - i) ω ∂P + ∫ ω, trueCondMean ψ e t ω * xE (t - i) ω ∂P :=
      integral_add (he_mem.integrable_mul (hxi_mem (t - i)))
        (hM_mem.integrable_mul (hxi_mem (t - i)))
    rw [h1, h2, hadd_step]
    have hind : IndepFun (e (t + 1)) (xE (t - i)) P := by
      refine indepFun_of_measurable_disjoint_e' he_meas he_indep (S := {t + 1}) (T := Set.Iic t)
        (by simp [Set.disjoint_singleton_left]) ?_ ?_
      · exact Measurable.of_comap_le (le_iSup₂ (f := fun s _ => MeasurableSpace.comap (e s) inferInstance)
          (t + 1) (Set.mem_singleton (t + 1)))
      · exact measurable_exactFilter_set ψ (t - i) (Set.Iic t) (fun k => by
          simp only [Set.mem_Iic]; omega)
    have hzero : ∫ ω, e (t + 1) ω * xE (t - i) ω ∂P = 0 := by
      have hmul_eq : ∫ ω, e (t + 1) ω * xE (t - i) ω ∂P =
          (∫ ω, e (t + 1) ω ∂P) * ∫ ω, xE (t - i) ω ∂P :=
        hind.integral_mul_eq_mul_integral he_mem.aestronglyMeasurable
          (hxi_mem (t - i)).aestronglyMeasurable
      rw [hmul_eq, (he_law (t + 1)).integral_eq, integral_id_gaussianReal, zero_mul]
    rw [hzero, zero_add]
  have hM_cov : ∫ ω, trueCondMean ψ e t ω * xE (t - i) ω ∂P = popScore ψ (v : ℝ) L i := by
    rw [hstep_int, cov_exactFilter he_meas he_indep he_law hψ_summ (fun _ => Filter.EventuallyEq.rfl)]
    have hdiff : (t - (i : ℤ)) - (t + 1) = -((i : ℤ) + 1) := by ring
    rw [hdiff, lagCov_neg]
    rfl
  have hsum_cov : ∫ ω, (∑ j : Fin L, popARProj ψ (v : ℝ) L j * xE (t - j) ω) * xE (t - i) ω ∂P =
      ∑ j : Fin L, popARProj ψ (v : ℝ) L j * popGram ψ (v : ℝ) L i j := by
    have hsplit : (fun ω => (∑ j : Fin L, popARProj ψ (v : ℝ) L j * xE (t - j) ω) * xE (t - i) ω) =
        fun ω => ∑ j : Fin L, (popARProj ψ (v : ℝ) L j * (xE (t - j) ω * xE (t - i) ω)) := by
      ext ω
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsum_int : ∫ ω, ∑ j : Fin L, (popARProj ψ (v : ℝ) L j * (xE (t - j) ω * xE (t - i) ω)) ∂P =
        ∑ j : Fin L, ∫ ω, popARProj ψ (v : ℝ) L j * (xE (t - j) ω * xE (t - i) ω) ∂P :=
      integral_finsetSum Finset.univ fun j _ =>
        ((hxi_mem (t - j)).integrable_mul (hxi_mem (t - i))).const_mul _
    rw [hsplit, hsum_int]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, cov_exactFilter he_meas he_indep he_law hψ_summ
      (fun _ => Filter.EventuallyEq.rfl)]
    have hdiff : (t - (i : ℤ)) - (t - (j : ℤ)) = (j : ℤ) - (i : ℤ) := by ring
    rw [hdiff, ← lagCov_neg, neg_sub]
    rfl
  have hsub_int : ∫ ω, (trueCondMean ψ e t ω - ∑ j : Fin L, popARProj ψ (v : ℝ) L j * xE (t - j) ω) *
      xE (t - i) ω ∂P =
      ∫ ω, trueCondMean ψ e t ω * xE (t - i) ω ∂P -
        ∫ ω, (∑ j : Fin L, popARProj ψ (v : ℝ) L j * xE (t - j) ω) * xE (t - i) ω ∂P := by
    have hfun : (fun ω => (trueCondMean ψ e t ω - ∑ j : Fin L, popARProj ψ (v : ℝ) L j * xE (t - j) ω) *
        xE (t - i) ω) =
        fun ω => trueCondMean ψ e t ω * xE (t - i) ω -
          (∑ j : Fin L, popARProj ψ (v : ℝ) L j * xE (t - j) ω) * xE (t - i) ω := by
      ext ω; ring
    have hmem_sum : MemLp (fun ω => ∑ j : Fin L, popARProj ψ (v : ℝ) L j * xE (t - j) ω) 2 P :=
      memLp_finsetSum _ fun j _ => (hxi_mem (t - j)).const_mul _
    rw [hfun]
    exact integral_sub (hM_mem.integrable_mul (hxi_mem (t - i)))
      (hmem_sum.integrable_mul (hxi_mem (t - i)))
  rw [hsub_int, hM_cov, hsum_cov]
  have hmv := congrFun (popARProj_mulVec hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay hv L) i
  have hgram_eq : ∑ j : Fin L, popARProj ψ (v : ℝ) L j * popGram ψ (v : ℝ) L i j =
      (popGram ψ (v : ℝ) L *ᵥ popARProj ψ (v : ℝ) L) i := by
    simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hgram_eq, hmv, sub_self]

lemma popARProj_mse_and_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (L : ℕ) (t : ℤ) :
    ∫ ω, (trueCondMean ψ e t ω -
        popARProj ψ (v : ℝ) L ⬝ᵥ lagVec (exactFilter ψ e) L t ω) ^ 2 ∂P ≤
        (v : ℝ) * ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * L)) ∧
      vecNorm (popARProj ψ (v : ℝ) L) ≤
        (1 - m) + 2 * Real.sqrt ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * L)) := by
  have hψ_summ : Summable (fun k => |ψ k|) := by
    refine (summable_geometric_of_lt_one hρ0 hρ1).of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun k => by rw [abs_of_nonneg (hψb k).1]; exact (hψb k).2)
  have hψ1_summ : Summable (fun k => |ψ (k + 1)|) := (summable_nat_add_iff 1).mpr hψ_summ
  have hM_mem : MemLp (trueCondMean ψ e t) 2 P :=
    memLp_exactFilter_pow he_meas he_indep he_law hψ1_summ t 2
  have hx_mem : ∀ j : Fin L, MemLp (exactFilter ψ e (t - j)) 2 P :=
    fun j => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ (t - j) 2
  let φL := popARProj ψ (v : ℝ) L
  let φT : Fin L → ℝ := fun j => φ j
  let R : Ω → ℝ := fun ω => trueCondMean ψ e t ω - ∑ j : Fin L, φL j * exactFilter ψ e (t - j) ω
  let D : Ω → ℝ := fun ω => ∑ j : Fin L, (φL j - φT j) * exactFilter ψ e (t - j) ω
  have hR_mem : MemLp R 2 P :=
    hM_mem.sub (memLp_finsetSum _ fun j _ => (hx_mem j).const_mul _)
  have hD_mem : MemLp D 2 P :=
    memLp_finsetSum _ fun j _ => (hx_mem j).const_mul _
  have hRD_orth : ∫ ω, R ω * D ω ∂P = 0 := by
    have hsplit : (fun ω => R ω * D ω) =
        fun ω => ∑ j : Fin L, (φL j - φT j) * (R ω * exactFilter ψ e (t - j) ω) := by
      ext ω; dsimp [D]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsum_int : ∫ ω, ∑ j : Fin L, (φL j - φT j) * (R ω * exactFilter ψ e (t - j) ω) ∂P =
        ∑ j : Fin L, ∫ ω, (φL j - φT j) * (R ω * exactFilter ψ e (t - j) ω) ∂P :=
      integral_finsetSum Finset.univ fun j _ =>
        (hR_mem.integrable_mul (hx_mem j)).const_mul _
    rw [hsplit, hsum_int]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, popARProj_orth he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg
      hm hφ_sum hA hrbar0 hrbar1 hφ_decay hψ_summ L t j, mul_zero]
  have hpyth : ∫ ω, (trueCondMean ψ e t ω - ∑ j : Fin L, φT j * exactFilter ψ e (t - j) ω) ^ 2 ∂P =
      ∫ ω, R ω ^ 2 ∂P + ∫ ω, D ω ^ 2 ∂P := by
    have hsplit : (fun ω => (trueCondMean ψ e t ω - ∑ j : Fin L, φT j * exactFilter ψ e (t - j) ω) ^ 2) =
        fun ω => R ω ^ 2 + 2 * (R ω * D ω) + D ω ^ 2 := by
      ext ω
      have hsum_eq : ∑ j : Fin L, φL j * exactFilter ψ e (t - j) ω -
          ∑ j : Fin L, φT j * exactFilter ψ e (t - j) ω = D ω := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hlin : trueCondMean ψ e t ω - ∑ j : Fin L, φT j * exactFilter ψ e (t - j) ω = R ω + D ω := by
        dsimp [R]; linarith
      rw [hlin]; ring
    have hadd1 : ∫ ω, R ω ^ 2 + 2 * (R ω * D ω) + D ω ^ 2 ∂P =
        (∫ ω, R ω ^ 2 + 2 * (R ω * D ω) ∂P) + ∫ ω, D ω ^ 2 ∂P :=
      integral_add ((integrable_pow_of_memLp hR_mem).add ((hR_mem.integrable_mul hD_mem).const_mul 2))
        (integrable_pow_of_memLp hD_mem)
    have hadd2 : ∫ ω, R ω ^ 2 + 2 * (R ω * D ω) ∂P =
        ∫ ω, R ω ^ 2 ∂P + ∫ ω, 2 * (R ω * D ω) ∂P :=
      integral_add (integrable_pow_of_memLp hR_mem) ((hR_mem.integrable_mul hD_mem).const_mul 2)
    rw [hsplit, hadd1, hadd2, integral_const_mul, hRD_orth, mul_zero, add_zero]
  have htrunc := trunc_proj_mse_le he_meas he_indep he_law hψ_rec hφ_nonneg
    hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb L t
  have hR_le : ∫ ω, R ω ^ 2 ∂P ≤
      (v : ℝ) * ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * L)) := by
    have hD_nn : 0 ≤ ∫ ω, D ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    linarith [hpyth, htrunc]
  have hD_le : ∫ ω, D ω ^ 2 ∂P ≤
      (v : ℝ) * ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * L)) := by
    have hR_nn : 0 ≤ ∫ ω, R ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
    linarith [hpyth, htrunc]
  have hR_eq : (fun ω => (trueCondMean ψ e t ω - φL ⬝ᵥ lagVec (exactFilter ψ e) L t ω) ^ 2) =
      fun ω => R ω ^ 2 := by
    ext ω; simp [R, φL, dotProduct, lagVec]
  refine ⟨by rwa [hR_eq], ?_⟩
  have hD_quad : ∫ ω, D ω ^ 2 ∂P = (φL - φT) ⬝ᵥ (popGram ψ (v : ℝ) L *ᵥ (φL - φT)) := by
    have hexp : (fun ω => D ω ^ 2) = fun ω =>
        ∑ i : Fin L, ∑ j : Fin L, ((φL i - φT i) * (φL j - φT j)) *
          (exactFilter ψ e (t - i) ω * exactFilter ψ e (t - j) ω) := by
      ext ω; dsimp [D]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsum1 : ∫ ω, ∑ i : Fin L, ∑ j : Fin L, ((φL i - φT i) * (φL j - φT j)) *
          (exactFilter ψ e (t - i) ω * exactFilter ψ e (t - j) ω) ∂P =
        ∑ i : Fin L, ∫ ω, ∑ j : Fin L, ((φL i - φT i) * (φL j - φT j)) *
          (exactFilter ψ e (t - i) ω * exactFilter ψ e (t - j) ω) ∂P :=
      integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
        ((hx_mem i).integrable_mul (hx_mem j)).const_mul _
    have hsum2 : ∀ i : Fin L, ∫ ω, ∑ j : Fin L, ((φL i - φT i) * (φL j - φT j)) *
          (exactFilter ψ e (t - i) ω * exactFilter ψ e (t - j) ω) ∂P =
        ∑ j : Fin L, ∫ ω, ((φL i - φT i) * (φL j - φT j)) *
          (exactFilter ψ e (t - i) ω * exactFilter ψ e (t - j) ω) ∂P := fun i =>
      integral_finsetSum Finset.univ fun j _ =>
        ((hx_mem i).integrable_mul (hx_mem j)).const_mul _
    rw [hexp, hsum1]
    simp_rw [hsum2, integral_const_mul]
    simp only [dotProduct, mulVec, popGram]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cov_exactFilter he_meas he_indep he_law hψ_summ (fun _ => Filter.EventuallyEq.rfl)]
    have hdiff : (t - (j : ℤ)) - (t - (i : ℤ)) = (i : ℤ) - (j : ℤ) := by ring
    rw [hdiff]
    simp only [Pi.sub_apply]
    ring
  have hfloor := (ingWei_popGram_spectral_bounds hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1
    hφ_decay hv.le L (φL - φT)).1
  have hdiff_sq : vecNorm (φL - φT) ^ 2 ≤
      4 * ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * L)) := by
    rw [vecNorm_sq]
    have h1 : ((v : ℝ) / 4) * ((φL - φT) ⬝ᵥ (φL - φT)) ≤
        (v : ℝ) * ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * L)) := by
      linarith [hfloor, hD_quad, hD_le]
    nlinarith [hv]
  have hdiff_norm : vecNorm (φL - φT) ≤
      2 * Real.sqrt ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * L)) := by
    have hρ2 : 0 ≤ (1 - ρ ^ 2)⁻¹ := inv_nonneg.mpr (by nlinarith)
    have hrhs_nn : 0 ≤ 2 * Real.sqrt ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * L)) :=
      mul_nonneg zero_le_two (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (vecNorm_nonneg _), ← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt (hdiff_sq.trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (sq_nonneg _) hρ2) (pow_nonneg hrbar0.le _))]
    ring
  have hφT_norm : vecNorm φT ≤ 1 - m := by
    have hφ_summ : Summable φ :=
      hφ_sum_summable_of_nonneg_decay hφ_nonneg hA hrbar0 hrbar1 hφ_decay
    have h1 : vecNorm φT ^ 2 ≤ (1 - m) ^ 2 := by
      rw [vecNorm_sq]
      calc φT ⬝ᵥ φT = ∑ j : Fin L, φ (j : ℕ) ^ 2 := by
            dsimp only [dotProduct, φT]; simp_rw [← sq]
        _ ≤ (∑ j : Fin L, φ j) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_le_sum fun j _ => ?_
            rw [sq]
            have hle_j : φ ↑j ≤ ∑ k : Fin L, φ ↑k :=
              Finset.single_le_sum (f := fun k : Fin L => φ ↑k)
                (fun k _ => hφ_nonneg ↑k) (Finset.mem_univ j)
            exact mul_le_mul_of_nonneg_left hle_j (hφ_nonneg ↑j)
        _ ≤ (∑' j, φ j) ^ 2 := by
            refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hφ_nonneg _) ?_ 2
            rw [Fin.sum_univ_eq_sum_range]
            exact hφ_summ.sum_le_tsum _ fun _ _ => hφ_nonneg _
        _ ≤ (1 - m) ^ 2 :=
            pow_le_pow_left₀ (tsum_nonneg hφ_nonneg) hφ_sum 2
    have h1m : 0 ≤ 1 - m := le_trans (tsum_nonneg hφ_nonneg) hφ_sum
    rw [← Real.sqrt_sq (vecNorm_nonneg _), ← Real.sqrt_sq h1m]
    exact Real.sqrt_le_sqrt h1
  have htri : vecNorm φL ≤ vecNorm φT + vecNorm (φL - φT) := by
    let uL : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 φL
    let uT : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 φT
    have huL : ‖uL‖ = vecNorm φL := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [uL, vecNorm, dotProduct, sq, Real.norm_eq_abs]
    have huT : ‖uT‖ = vecNorm φT := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [uT, vecNorm, dotProduct, sq, Real.norm_eq_abs]
    have huD : ‖uL - uT‖ = vecNorm (φL - φT) := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [uL, uT, vecNorm, dotProduct, sq, Real.norm_eq_abs]
    rw [← huL, ← huT, ← huD]
    have hsplit : uL = uT + (uL - uT) := by abel
    conv_lhs => rw [hsplit]
    exact norm_add_le uT (uL - uT)
  exact htri.trans (add_le_add hφT_norm hdiff_norm)
where
  hφ_sum_summable_of_nonneg_decay {φ : ℕ → ℝ} (hφ_nonneg : ∀ j, 0 ≤ φ j)
      {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
      (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j) : Summable φ :=
    ((summable_geometric_of_lt_one hrbar0.le hrbar1).mul_left A).of_nonneg_of_le
      hφ_nonneg hφ_decay

end CommonRowOLS

section IngWeiMain

/-- Finite `M`-lag truncation of `exactFilter ψ e t`. -/
noncomputable def truncFilter {Ω : Type*} (ψ : ℕ → ℝ) (e : ℤ → Ω → ℝ) (M : ℕ) (t : ℤ)
    (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range M, ψ k * e (t - k) ω

/-- Sample innovation score `(1 / N_T) ∑_{t ∈ Ico K_T T} e_{t+1} x_{t-i}`. -/
noncomputable def innovScore {Ω : Type*} (x e : ℤ → Ω → ℝ) (c ε : ℝ) (T : ℕ) (ω : Ω)
    (i : Fin (ingWeiLag c T)) : ℝ :=
  (∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T, e ((t : ℤ) + 1) ω * x ((t : ℤ) - i) ω) /
    ((ingWeiSampleSize ε T : ℕ) : ℝ)

lemma measurable_truncFilter {Ω : Type*} [MeasurableSpace Ω] (ψ : ℕ → ℝ)
    {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t)) (M : ℕ) (t : ℤ) :
    Measurable (truncFilter ψ e M t) :=
  Finset.measurable_sum _ fun _ _ => measurable_const.mul (he_meas _)

lemma measurable_truncFilter_set {Ω : Type*} [MeasurableSpace Ω] (ψ : ℕ → ℝ)
    {e : ℤ → Ω → ℝ} (M : ℕ) (t : ℤ) (S : Set ℤ) (hS : ∀ k ∈ Finset.range M, t - k ∈ S) :
    Measurable[⨆ s ∈ S, MeasurableSpace.comap (e s) inferInstance] (truncFilter ψ e M t) :=
  Finset.measurable_sum _ fun k hk =>
    measurable_const.mul ((comap_measurable (e (t - k))).mono
      (le_iSup₂_of_le (t - k) (hS k hk) le_rfl) le_rfl)

lemma measurable_innovScore {Ω : Type*} [MeasurableSpace Ω] {x e : ℤ → Ω → ℝ}
    (hx : ∀ t, Measurable (x t)) (he : ∀ t, Measurable (e t)) (c ε : ℝ) (T : ℕ)
    (i : Fin (ingWeiLag c T)) :
    Measurable (fun ω => innovScore x e c ε T ω i) :=
  (Finset.measurable_sum _ fun _ _ => (he _).mul (hx _)).div_const _

lemma markov_abs_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {s : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 s) P) {u : ℝ} (hu : 0 < u)
    {k : ℕ} (hk : 0 < k) :
    P.real {ω | u ≤ |Z ω|} ≤ (s : ℝ) ^ k * gaussStdMoment (2 * k) / u ^ (2 * k) := by
  have hint : Integrable (fun ω => Z ω ^ (2 * k)) P :=
    integrable_pow_of_memLp (memLp_pow_of_hasLaw_gaussianReal hZ (2 * k))
  have hnonneg : 0 ≤ᵐ[P] fun ω => Z ω ^ (2 * k) := ae_of_all _ fun ω => by
    dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k
  have hsub : {ω | u ≤ |Z ω|} ⊆ {ω | u ^ (2 * k) ≤ Z ω ^ (2 * k)} := by
    intro ω hω
    have hp : u ^ (2 * k) ≤ |Z ω| ^ (2 * k) := pow_le_pow_left₀ hu.le hω (2 * k)
    simpa [pow_mul, sq_abs] using hp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg hint (u ^ (2 * k))
  rw [integral_hasLaw_gaussianReal_even hZ k] at hmarkov
  have hupos : 0 < u ^ (2 * k) := pow_pos hu (2 * k)
  have _ := hk
  calc P.real {ω | u ≤ |Z ω|}
      ≤ P.real {ω | u ^ (2 * k) ≤ Z ω ^ (2 * k)} := measureReal_mono hsub
    _ ≤ ((s : ℝ) ^ k * gaussStdMoment (2 * k)) / u ^ (2 * k) :=
        (le_div_iff₀' hupos).mpr hmarkov

lemma finite_avg_sq_le {ι : Type*} (S : Finset ι) (hS : 0 < S.card) (f : ι → ℝ) :
    ((∑ t ∈ S, f t) / (S.card : ℝ)) ^ 2 ≤ (∑ t ∈ S, f t ^ 2) / (S.card : ℝ) := by
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [div_pow, div_le_div_iff₀ (pow_pos hcard 2) hcard]
  nlinarith

lemma finite_avg_pow_four_le {ι : Type*} (S : Finset ι) (hS : 0 < S.card) (f : ι → ℝ) :
    ((∑ t ∈ S, |f t|) / (S.card : ℝ)) ^ 4 ≤ (∑ t ∈ S, f t ^ 4) / (S.card : ℝ) := by
  have h2 := finite_avg_sq_le S hS (fun t => |f t|)
  have h2' : ((∑ t ∈ S, |f t|) / (S.card : ℝ)) ^ 2 ≤ (∑ t ∈ S, f t ^ 2) / (S.card : ℝ) := by
    simpa [sq_abs] using h2
  have h4 := finite_avg_sq_le S hS (fun t => f t ^ 2)
  have h4' : ((∑ t ∈ S, f t ^ 2) / (S.card : ℝ)) ^ 2 ≤ (∑ t ∈ S, f t ^ 4) / (S.card : ℝ) := by
    refine h4.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  calc ((∑ t ∈ S, |f t|) / (S.card : ℝ)) ^ 4
      = (((∑ t ∈ S, |f t|) / (S.card : ℝ)) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ t ∈ S, f t ^ 2) / (S.card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h2' 2
    _ ≤ (∑ t ∈ S, f t ^ 4) / (S.card : ℝ) := h4'

lemma finite_avg_pow_eight_le {ι : Type*} (S : Finset ι) (hS : 0 < S.card) (f : ι → ℝ) :
    ((∑ t ∈ S, |f t|) / (S.card : ℝ)) ^ 8 ≤ (∑ t ∈ S, f t ^ 8) / (S.card : ℝ) := by
  have h4 := finite_avg_pow_four_le S hS f
  have h2 := finite_avg_sq_le S hS (fun t => f t ^ 4)
  have h2' : ((∑ t ∈ S, f t ^ 4) / (S.card : ℝ)) ^ 2 ≤ (∑ t ∈ S, f t ^ 8) / (S.card : ℝ) := by
    refine h2.trans_eq ?_
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  calc ((∑ t ∈ S, |f t|) / (S.card : ℝ)) ^ 8
      = (((∑ t ∈ S, |f t|) / (S.card : ℝ)) ^ 4) ^ 2 := by ring
    _ ≤ ((∑ t ∈ S, f t ^ 4) / (S.card : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Nat.cast_nonneg _)) 4) h4 2
    _ ≤ (∑ t ∈ S, f t ^ 8) / (S.card : ℝ) := h2'

lemma vecNorm_pow_four_le {L : ℕ} (w : Fin L → ℝ) :
    vecNorm w ^ 4 ≤ (L : ℝ) * ∑ i : Fin L, w i ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, vecNorm_sq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
    (fun _ => (1 : ℝ)) (fun i => w i ^ 2)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  refine le_trans ?_ (hcs.trans_eq ?_)
  · simp [dotProduct, sq]
  · congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

lemma vecNorm_pow_eight_le {L : ℕ} (w : Fin L → ℝ) :
    vecNorm w ^ 8 ≤ (L : ℝ) ^ 3 * ∑ i : Fin L, w i ^ 8 := by
  by_cases hL : L = 0
  · subst hL; simp [vecNorm, dotProduct]
  have h4 := vecNorm_pow_four_le w
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
    (fun _ => (1 : ℝ)) (fun i => w i ^ 4)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  calc vecNorm w ^ 8
      = (vecNorm w ^ 4) ^ 2 := by ring
    _ ≤ ((L : ℝ) * ∑ i : Fin L, w i ^ 4) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (vecNorm_nonneg w) 4) h4 2
    _ = (L : ℝ) ^ 2 * (∑ i : Fin L, w i ^ 4) ^ 2 := by ring
    _ ≤ (L : ℝ) ^ 2 * ((L : ℝ) * ∑ i : Fin L, (w i ^ 4) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (L : ℝ) ^ 3 * ∑ i : Fin L, w i ^ 8 := by
        have : ∑ i : Fin L, (w i ^ 4) ^ 2 = ∑ i : Fin L, w i ^ 8 :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [this]; ring

lemma memLp_mul_of_memLp_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {p : ℕ} (hp : 0 < p) (hf : MemLp f (2 * p : ℕ) P) (hg : MemLp g (2 * p : ℕ) P) :
    MemLp (fun ω => f ω * g ω) (p : ℕ) P := by
  have h2ne : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have htrip : ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) := by
    refine ⟨?_⟩
    push_cast
    rw [ENNReal.mul_inv (Or.inl h2ne) (Or.inl h2top), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel h2ne h2top, one_mul]
  have _ := hp
  exact MemLp.fun_mul hf hg (hpqr := htrip)

lemma integral_sq_prod_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    ∫ ω, f ω ^ 2 * g ω ^ 2 ∂P ≤
      Real.sqrt (∫ ω, f ω ^ 4 ∂P) * Real.sqrt (∫ ω, g ω ^ 4 ∂P) := by
  have h22 : Real.HolderConjugate 2 2 := by
    have h := Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 2)
    rwa [show (Real.conjExponent 2 : ℝ) = 2 by rw [Real.conjExponent]; norm_num] at h
  have hf2 : MemLp (fun ω => f ω ^ 2) (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat]
    simpa [sq] using memLp_mul_of_memLp_two_mul (p := 2) (by norm_num) hf hf
  have hg2 : MemLp (fun ω => g ω ^ 2) (ENNReal.ofReal 2) P := by
    rw [ENNReal.ofReal_ofNat]
    simpa [sq] using memLp_mul_of_memLp_two_mul (p := 2) (by norm_num) hg hg
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg h22
    (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => sq_nonneg _) hf2 hg2
  have h1 : (∫ ω, (f ω ^ 2) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt (∫ ω, f ω ^ 4 ∂P) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [Real.rpow_two]
    ring
  have h2 : (∫ ω, (g ω ^ 2) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt (∫ ω, g ω ^ 4 ∂P) := by
    rw [Real.sqrt_eq_rpow]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    rw [Real.rpow_two]
    ring
  rwa [h1, h2] at hcs

lemma integral_four_prod_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f g : Ω → ℝ} (hf : MemLp f 8 P) (hg : MemLp g 8 P) :
    ∫ ω, f ω ^ 4 * g ω ^ 4 ∂P ≤
      Real.sqrt (∫ ω, f ω ^ 8 ∂P) * Real.sqrt (∫ ω, g ω ^ 8 ∂P) := by
  have hf4 : MemLp (fun ω => f ω ^ 2) 4 P := by
    simpa [sq] using memLp_mul_of_memLp_two_mul (p := 4) (by norm_num) hf hf
  have hg4 : MemLp (fun ω => g ω ^ 2) 4 P := by
    simpa [sq] using memLp_mul_of_memLp_two_mul (p := 4) (by norm_num) hg hg
  have hpow24 : ∀ x : ℝ, (x ^ 2) ^ 4 = x ^ 8 := fun x => by ring
  have hpow22 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
  simpa [hpow24, hpow22] using integral_sq_prod_le hf4 hg4

/-- High-probability concentration event on `[-(T : ℤ), (T : ℤ) + 1]` and `[K_T, T)`. -/
def hiEvent {Ω : Type*} (ψ : ℕ → ℝ) (e : ℤ → Ω → ℝ) (v C_M c ε : ℝ) (T : ℕ) (ω : Ω) : Prop :=
  let xE := exactFilter ψ e
  let M := Nat.ceil (C_M * Real.log T)
  let L := ingWeiLag c T
  (∀ s ∈ Finset.Icc (-(T : ℤ)) ((T : ℤ) + 1),
      |truncFilter ψ e M s ω| ≤ (T : ℝ) ^ (1 / 2 : ℝ) ∧
        |xE s ω - truncFilter ψ e M s ω| ≤ (T : ℝ) ^ (-2 : ℝ) ∧
        |e s ω| ≤ (T : ℝ) ^ (1 / 2 : ℝ)) ∧
    (∀ i j : Fin L, |sampleGram xE c ε T ω i j - popGram ψ v L i j| ≤ (T : ℝ) ^ (-3 / 8 : ℝ)) ∧
    (∀ i : Fin L, |sampleScore xE c ε T ω i - popScore ψ v L i| ≤ (T : ℝ) ^ (-3 / 8 : ℝ)) ∧
    (∀ i : Fin L, |innovScore xE e c ε T ω i| ≤ (T : ℝ) ^ (-3 / 8 : ℝ))

lemma measurableSet_hiEvent {Ω : Type*} [MeasurableSpace Ω] (ψ : ℕ → ℝ)
    {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t)) (v C_M c ε : ℝ) (T : ℕ) :
    MeasurableSet {ω | hiEvent ψ e v C_M c ε T ω} := by
  have hxE : ∀ s, Measurable (exactFilter ψ e s) := measurable_exactFilter ψ he_meas
  have heq : {ω | hiEvent ψ e v C_M c ε T ω} =
      (⋂ s ∈ Finset.Icc (-(T : ℤ)) ((T : ℤ) + 1),
        {ω | |truncFilter ψ e (Nat.ceil (C_M * Real.log T)) s ω| ≤ (T : ℝ) ^ (1 / 2 : ℝ)} ∩
          ({ω | |exactFilter ψ e s ω - truncFilter ψ e (Nat.ceil (C_M * Real.log T)) s ω| ≤
            (T : ℝ) ^ (-2 : ℝ)} ∩
          {ω | |e s ω| ≤ (T : ℝ) ^ (1 / 2 : ℝ)})) ∩
      ((⋂ i : Fin (ingWeiLag c T), ⋂ j : Fin (ingWeiLag c T),
        {ω | |sampleGram (exactFilter ψ e) c ε T ω i j -
          popGram ψ v (ingWeiLag c T) i j| ≤ (T : ℝ) ^ (-3 / 8 : ℝ)}) ∩
      ((⋂ i : Fin (ingWeiLag c T),
        {ω | |sampleScore (exactFilter ψ e) c ε T ω i -
          popScore ψ v (ingWeiLag c T) i| ≤ (T : ℝ) ^ (-3 / 8 : ℝ)}) ∩
      (⋂ i : Fin (ingWeiLag c T),
        {ω | |innovScore (exactFilter ψ e) e c ε T ω i| ≤ (T : ℝ) ^ (-3 / 8 : ℝ)}))) := by
    ext ω
    simp only [hiEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · refine MeasurableSet.biInter (Finset.countable_toSet _) fun s _ => ?_
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_le
        (continuous_abs.measurable.comp (measurable_truncFilter ψ he_meas _ s)) measurable_const
    · exact measurableSet_le
        (continuous_abs.measurable.comp ((hxE s).sub (measurable_truncFilter ψ he_meas _ s)))
        measurable_const
    · exact measurableSet_le (continuous_abs.measurable.comp (he_meas s)) measurable_const
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    exact measurableSet_le
      (continuous_abs.measurable.comp ((measurable_sampleGram hxE c ε T i j).sub measurable_const))
      measurable_const
  · refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_le
      (continuous_abs.measurable.comp ((measurable_sampleScore hxE c ε T i).sub measurable_const))
      measurable_const
  · refine MeasurableSet.iInter fun i => ?_
    exact measurableSet_le
      (continuous_abs.measurable.comp (measurable_innovScore hxE he_meas c ε T i))
      measurable_const

private lemma diff_pt_bound {a1 a2 b1 b2 u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hb1 : |b1| ≤ u) (hr1 : |a1 - b1| ≤ v) (hb2 : |b2| ≤ u) (hr2 : |a2 - b2| ≤ v)
    (huv : 2 * u * v + v ^ 2 ≤ r) :
    |a1 * a2 - b1 * b2| ≤ r := by
  have hsp : a1 * a2 - b1 * b2 = (a1 - b1) * b2 + b1 * (a2 - b2) + (a1 - b1) * (a2 - b2) := by ring
  rw [hsp]
  calc |(a1 - b1) * b2 + b1 * (a2 - b2) + (a1 - b1) * (a2 - b2)|
      ≤ |(a1 - b1) * b2 + b1 * (a2 - b2)| + |(a1 - b1) * (a2 - b2)| := abs_add_le _ _
    _ ≤ |(a1 - b1) * b2| + |b1 * (a2 - b2)| + |(a1 - b1) * (a2 - b2)| := by
        linarith [abs_add_le ((a1 - b1) * b2) (b1 * (a2 - b2))]
    _ = |a1 - b1| * |b2| + |b1| * |a2 - b2| + |a1 - b1| * |a2 - b2| := by simp only [abs_mul]
    _ ≤ v * u + u * v + v * v := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul hr1 hb2 (abs_nonneg _) hv
        · exact mul_le_mul hb1 hr2 (abs_nonneg _) hu
        · exact mul_le_mul hr1 hr2 (abs_nonneg _) hv
    _ = 2 * u * v + v ^ 2 := by ring
    _ ≤ r := huv

private lemma avg_tri_bound (S : Finset ℕ) {N ε0 r : ℝ} (hN : 0 < N) (hS : (S.card : ℝ) = N)
    (hεr : 3 * ε0 ≤ r) (f g mean_g target : ℕ → ℝ)
    (h1 : ∀ t ∈ S, |f t - g t| ≤ ε0)
    (h2 : |(∑ t ∈ S, (g t - mean_g t)) / N| < ε0)
    (h3 : ∀ t ∈ S, |mean_g t - target t| ≤ ε0) :
    |(∑ t ∈ S, f t) / N - (∑ t ∈ S, target t) / N| ≤ r := by
  have hsplit : (∑ t ∈ S, f t) / N - (∑ t ∈ S, target t) / N =
      (∑ t ∈ S, (f t - g t)) / N + (∑ t ∈ S, (g t - mean_g t)) / N +
        (∑ t ∈ S, (mean_g t - target t)) / N := by
    rw [← sub_div, ← add_div, ← add_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  have h1_avg : |(∑ t ∈ S, (f t - g t)) / N| ≤ ε0 := by
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    calc |∑ t ∈ S, (f t - g t)|
        ≤ ∑ t ∈ S, |f t - g t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ S, ε0 := Finset.sum_le_sum h1
      _ = ε0 * N := by rw [Finset.sum_const, nsmul_eq_mul, hS, mul_comm]
  have h3_avg : |(∑ t ∈ S, (mean_g t - target t)) / N| ≤ ε0 := by
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    calc |∑ t ∈ S, (mean_g t - target t)|
        ≤ ∑ t ∈ S, |mean_g t - target t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ S, ε0 := Finset.sum_le_sum h3
      _ = ε0 * N := by rw [Finset.sum_const, nsmul_eq_mul, hS, mul_comm]
  rw [hsplit]
  calc |(∑ t ∈ S, (f t - g t)) / N + (∑ t ∈ S, (g t - mean_g t)) / N +
          (∑ t ∈ S, (mean_g t - target t)) / N|
      ≤ |(∑ t ∈ S, (f t - g t)) / N + (∑ t ∈ S, (g t - mean_g t)) / N| +
          |(∑ t ∈ S, (mean_g t - target t)) / N| := abs_add_le _ _
    _ ≤ ε0 + ε0 + ε0 := by
        linarith [abs_add_le ((∑ t ∈ S, (f t - g t)) / N) ((∑ t ∈ S, (g t - mean_g t)) / N)]
    _ = 3 * ε0 := by ring
    _ ≤ r := hεr

private lemma cov_exactFilter_popGram {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k => |ψ k|)) (L : ℕ) (t : ℤ) (i j : Fin L) :
    ∫ ω, exactFilter ψ e (t - i) ω * exactFilter ψ e (t - j) ω ∂P =
      popGram ψ (v : ℝ) L i j := by
  rw [cov_exactFilter he_meas he_indep he_law hψ (fun _ => Filter.EventuallyEq.rfl)]
  have hdiff : (t - (j : ℤ)) - (t - (i : ℤ)) = (i : ℤ) - (j : ℤ) := by ring
  rw [hdiff]; rfl

private lemma cov_exactFilter_popScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k => |ψ k|)) (L : ℕ) (t : ℤ) (i : Fin L) :
    ∫ ω, exactFilter ψ e (t + 1) ω * exactFilter ψ e (t - i) ω ∂P =
      popScore ψ (v : ℝ) L i := by
  rw [cov_exactFilter he_meas he_indep he_law hψ (fun _ => Filter.EventuallyEq.rfl)]
  have hdiff : (t - (i : ℤ)) - (t + 1) = -((i : ℤ) + 1) := by ring
  rw [hdiff, lagCov_neg]; rfl

private lemma sqrt_mul_sq_self (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a * b ^ 2) * Real.sqrt a = a * b := by
  rw [Real.sqrt_mul ha (b ^ 2), Real.sqrt_sq hb]
  calc Real.sqrt a * b * Real.sqrt a = Real.sqrt a ^ 2 * b := by ring
    _ = a * b := by rw [Real.sq_sqrt ha]

private lemma integral_e_mul_truncFilter_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    (ψ : ℕ → ℝ) (M : ℕ) (t : ℤ) (k : ℕ) :
    ∫ ω, e (t + 1) ω * truncFilter ψ e M (t - k) ω ∂P = 0 := by
  have hind : IndepFun (e (t + 1)) (truncFilter ψ e M (t - k)) P := by
    refine indepFun_of_measurable_disjoint_e' he_meas he_indep
      (S := {t + 1}) (T := Set.Iic t) (by simp [Set.disjoint_singleton_left]) ?_ ?_
    · exact Measurable.of_comap_le (le_iSup₂ (f := fun s _ =>
        MeasurableSpace.comap (e s) inferInstance) (t + 1) (Set.mem_singleton _))
    · exact measurable_truncFilter_set ψ M (t - k) (Set.Iic t)
        fun j _ => by simp only [Set.mem_Iic]; omega
  have he_mem : MemLp (e (t + 1)) 2 P := memLp_pow_of_hasLaw_gaussianReal (he_law _) 2
  have hxM_mem : MemLp (truncFilter ψ e M (t - k)) 2 P :=
    memLp_finsetSum _ fun j _ => (memLp_pow_of_hasLaw_gaussianReal (he_law _) 2).const_mul _
  have hmul_int : ∫ ω, e (t + 1) ω * truncFilter ψ e M (t - k) ω ∂P =
      (∫ ω, e (t + 1) ω ∂P) * ∫ ω, truncFilter ψ e M (t - k) ω ∂P :=
    hind.integral_mul_eq_mul_integral he_mem.aestronglyMeasurable hxM_mem.aestronglyMeasurable
  rw [hmul_int, (he_law (t + 1)).integral_eq, integral_id_gaussianReal, zero_mul]

private lemma vecNorm_add_le {L : ℕ} (a b : Fin L → ℝ) :
    vecNorm (a + b) ≤ vecNorm a + vecNorm b := by
  let ua : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 a
  let ub : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 b
  have hnorm : ∀ w : Fin L → ℝ, ‖WithLp.toLp 2 w‖ = vecNorm w := by
    intro w
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, vecNorm, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun i _ => sq (w i)
  have hua : ‖ua‖ = vecNorm a := hnorm a
  have hub : ‖ub‖ = vecNorm b := hnorm b
  have huab : ‖ua + ub‖ = vecNorm (a + b) := by
    have hsum : ua + ub = WithLp.toLp 2 (a + b) := rfl
    rw [hsum]
    exact hnorm (a + b)
  rw [← huab, ← hua, ← hub]
  exact norm_add_le ua ub

private lemma hiEvent_prob_tail_fixed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {ψ : ℕ → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|))
    {c ε : ℝ} (T : ℕ) (hT2 : 2 ≤ T)
    (hLM : ingWeiLag c T + Nat.ceil ((6 / Real.log (1 / ρ)) * Real.log T) + 1 ≤
      ingWeiSampleSize ε T ∧ ingWeiLag c T ≤ T)
    (hpt : 2 * (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-2 : ℝ) + ((T : ℝ) ^ (-2 : ℝ)) ^ 2 ≤
        (T : ℝ) ^ (-3 / 8 : ℝ) / 4 ∧
      2 * (v : ℝ) * (1 - ρ ^ 2)⁻¹ * (T : ℝ) ^ (-6 : ℝ) ≤ (T : ℝ) ^ (-3 / 8 : ℝ) / 4)
    (hprob :
      let C_M := 6 / Real.log (1 / ρ)
      let Cψ := (1 - ρ ^ 2)⁻¹
      let C0 := max (v : ℝ) ((v : ℝ) * Cψ)
      let K_M := ((v : ℝ) * Cψ) ^ 6 * gaussStdMoment 12
      let K_e := (v : ℝ) ^ 6 * gaussStdMoment 12
      let K_r := (v : ℝ) * Cψ * gaussStdMoment 2
      (T : ℝ) ^ 4 * (3 * (T : ℝ) * (K_M * (T : ℝ) ^ (-6 : ℝ) + K_e * (T : ℝ) ^ (-6 : ℝ) +
          K_r * (T : ℝ) ^ (-8 : ℝ))) ≤ 1 / 2 ∧
        3 * ((ingWeiLag c T : ℝ) ^ 2 + 2 * (ingWeiLag c T : ℝ)) * (T : ℝ) ^ 4 *
          (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ) *
            Real.exp (-min (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) ^ 2 / (64 * C0 ^ 2))
              (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) / (16 * C0)) *
              (((ingWeiSampleSize ε T : ℕ) : ℝ) /
                (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ))))) ≤
          1 / 2) :
    P.real {ω | hiEvent ψ e (v : ℝ) (6 / Real.log (1 / ρ)) c ε T ω}ᶜ ≤ (T : ℝ) ^ (-4 : ℝ) := by
  have hlogρ_pos : 0 < Real.log (1 / ρ) := Real.log_pos (one_lt_one_div hρ0 hρ1)
  let C_M : ℝ := 6 / Real.log (1 / ρ)
  let xE : ℤ → Ω → ℝ := exactFilter ψ e
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  let Cψ : ℝ := (1 - ρ ^ 2)⁻¹
  have hCψ_pos : 0 < Cψ := inv_pos.mpr (by linarith)
  let C0 : ℝ := max (v : ℝ) ((v : ℝ) * Cψ)
  have hC0 : 0 < C0 := lt_of_lt_of_le (mul_pos hv hCψ_pos) (le_max_right _ _)
  let K_M : ℝ := ((v : ℝ) * Cψ) ^ 6 * gaussStdMoment 12
  let K_e : ℝ := (v : ℝ) ^ 6 * gaussStdMoment 12
  let K_r : ℝ := (v : ℝ) * Cψ * gaussStdMoment 2
  have hK_M_nn : 0 ≤ K_M :=
    mul_nonneg (pow_nonneg (mul_nonneg v.2 hCψ_pos.le) 6) (gaussStdMoment_even_nonneg 6)
  have hK_e_nn : 0 ≤ K_e :=
    mul_nonneg (pow_nonneg v.2 6) (gaussStdMoment_even_nonneg 6)
  have hK_r_nn : 0 ≤ K_r :=
    mul_nonneg (mul_nonneg v.2 hCψ_pos.le) (gaussStdMoment_even_nonneg 1)
  have hψ_sq_sum_le : ∀ M : ℕ, ∑ k ∈ Finset.range M, ψ k ^ 2 ≤ Cψ := by
    intro M
    calc ∑ k ∈ Finset.range M, ψ k ^ 2
        ≤ ∑ k ∈ Finset.range M, (ρ ^ 2) ^ k := Finset.sum_le_sum fun k _ => by
          calc ψ k ^ 2 ≤ (ρ ^ k) ^ 2 := pow_le_pow_left₀ (hψb k).1 (hψb k).2 2
            _ = (ρ ^ 2) ^ k := by ring
      _ ≤ ∑' k : ℕ, (ρ ^ 2) ^ k :=
          (summable_geometric_of_lt_one (sq_nonneg ρ) hρ2).sum_le_tsum _ fun _ _ => pow_nonneg (sq_nonneg _) _
      _ = Cψ := tsum_geometric_of_lt_one (sq_nonneg ρ) hρ2
  have hr_tail_sum : ∀ M : ℕ, ∑' k : ℕ, (if M ≤ k then ψ k else 0) ^ 2 ≤ Cψ * ρ ^ (2 * M) := by
    intro M
    let g : ℕ → ℝ := fun k => (if M ≤ k then ψ k else 0) ^ 2
    have hg_le : ∀ k : ℕ, g k ≤ if M ≤ k then (ρ ^ 2) ^ k else 0 := by
      intro k
      by_cases hk : M ≤ k
      · simp only [g, hk, ↓reduceIte]
        calc ψ k ^ 2 ≤ (ρ ^ k) ^ 2 := pow_le_pow_left₀ (hψb k).1 (hψb k).2 2
          _ = (ρ ^ 2) ^ k := by ring
      · simp [g, hk]
    have hg_summ : Summable g :=
      (summable_geometric_of_lt_one (sq_nonneg ρ) hρ2).of_nonneg_of_le (fun _ => sq_nonneg _)
        fun k => (hg_le k).trans (by split_ifs <;> [exact le_rfl; exact pow_nonneg (sq_nonneg _) _])
    rw [← hg_summ.sum_add_tsum_nat_add M]
    have hz : ∑ k ∈ Finset.range M, g k = 0 := Finset.sum_eq_zero fun k hk => by
      have hnot : ¬ M ≤ k := not_le.mpr (Finset.mem_range.mp hk)
      simp [g, hnot]
    rw [hz, zero_add]
    have hg_shift : ∀ k : ℕ, g (k + M) ≤ ρ ^ (2 * M) * (ρ ^ 2) ^ k := by
      intro k
      calc g (k + M) ≤ (ρ ^ 2) ^ (k + M) := by
            have := hg_le (k + M)
            simpa [Nat.le_add_left M k] using this
        _ = ρ ^ (2 * M) * (ρ ^ 2) ^ k := by ring
    calc ∑' k : ℕ, g (k + M)
        ≤ ∑' k : ℕ, ρ ^ (2 * M) * (ρ ^ 2) ^ k :=
          ((summable_nat_add_iff M).mpr hg_summ).tsum_le_tsum hg_shift
            ((summable_geometric_of_lt_one (sq_nonneg ρ) hρ2).mul_left _)
      _ = ρ ^ (2 * M) * Cψ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg ρ) hρ2]
      _ = Cψ * ρ ^ (2 * M) := by ring
  set L : ℕ := ingWeiLag c T
  set K : ℕ := ingWeiOrigin ε T
  set N : ℕ := ingWeiSampleSize ε T
  set M : ℕ := Nat.ceil (C_M * Real.log T)
  have hTpos : (0 : ℝ) < T := by positivity
  have hNpos : 0 < N := by omega
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hρ_M : ρ ^ M ≤ (T : ℝ) ^ (-6 : ℝ) := by
    have hM_ge : C_M * Real.log T ≤ M := Nat.le_ceil _
    have hmul_ge : 6 * Real.log T ≤ (M : ℝ) * Real.log (1 / ρ) := by
      calc 6 * Real.log T = (C_M * Real.log T) * Real.log (1 / ρ) := by
            dsimp [C_M]; field_simp [hlogρ_pos.ne']
        _ ≤ (M : ℝ) * Real.log (1 / ρ) := mul_le_mul_of_nonneg_right hM_ge hlogρ_pos.le
    rw [← Real.rpow_natCast ρ M, Real.rpow_def_of_pos hρ0, Real.rpow_def_of_pos hTpos,
      Real.exp_le_exp]
    have hlog_neg : Real.log ρ = -Real.log (1 / ρ) := by rw [one_div, Real.log_inv, neg_neg]
    rw [hlog_neg]
    linarith
  -- 1. Bound `P.real {hiEvent}ᶜ ≤ T^(-4)`
  have h_mean_trunc : ∀ u1 u2 : ℤ,
      |∫ ω, xE u1 ω * xE u2 ω ∂P - ∫ ω, truncFilter ψ e M u1 ω * truncFilter ψ e M u2 ω ∂P| ≤
        (T : ℝ) ^ (-3 / 8 : ℝ) / 4 := by
    intro u1 u2
    let χ : ℕ → ℝ := fun k => if k < M then ψ k else 0
    have hχ_summ : Summable (fun k => |χ k|) := by
      refine hψ_summ.of_nonneg_of_le (fun _ => abs_nonneg _) fun k => ?_
      by_cases hk : k < M <;> simp [χ, hk]
    have hxM_eq : ∀ u : ℤ, truncFilter ψ e M u =ᵐ[P] exactFilter χ e u := by
      intro u
      filter_upwards [exactFilter_ae_eq_tsum he_meas he_law hχ_summ u] with ω hω
      rw [hω]
      dsimp [truncFilter]
      have hzero : ∀ k, k ∉ Finset.range M → χ k * e (u - k) ω = 0 := by
        intro k hk
        rw [Finset.mem_range] at hk
        simp [χ, hk]
      rw [tsum_eq_sum (s := Finset.range M) fun k hk => by
        by_cases h : k < M
        · exact absurd (Finset.mem_range.mpr h) hk
        · simp [χ, h]]
      exact Finset.sum_congr rfl fun k hk => by simp [χ, Finset.mem_range.mp hk]
    have hrM_eq : ∀ u : ℤ,
        (fun ω => xE u ω - truncFilter ψ e M u ω) =ᵐ[P]
          exactFilter (fun k => if M ≤ k then ψ k else 0) e u := by
      intro u
      let ρ_tail : ℕ → ℝ := fun k => if M ≤ k then ψ k else 0
      have hρ_tail_summ : Summable (fun k => |ρ_tail k|) := by
        refine hψ_summ.of_nonneg_of_le (fun _ => abs_nonneg _) fun k => ?_
        by_cases hk : M ≤ k <;> simp [ρ_tail, hk]
      have hsub := exactFilter_sub_ae he_meas he_law hψ_summ hχ_summ u
      filter_upwards [hxM_eq u, hsub] with ω h1 h2
      rw [h1]
      refine h2.trans ?_
      congr 1
      ext k
      by_cases hk : k < M
      · simp [χ, hk, show ¬ M ≤ k by omega]
      · simp [χ, hk, show M ≤ k by omega]
    have hxE_mem : ∀ u, MemLp (xE u) 2 P :=
      fun u => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ u 2
    have hxM_mem : ∀ u, MemLp (truncFilter ψ e M u) 2 P := fun u =>
      memLp_finsetSum _ fun k _ => (memLp_pow_of_hasLaw_gaussianReal (he_law _) 2).const_mul _
    have hr_mem : ∀ u, MemLp (fun ω => xE u ω - truncFilter ψ e M u ω) 2 P :=
      fun u => (hxE_mem u).sub (hxM_mem u)
    have hr_sq : ∀ u, ∫ ω, (xE u ω - truncFilter ψ e M u ω) ^ 2 ∂P ≤ (v : ℝ) * Cψ * ρ ^ (2 * M) := by
      intro u
      let ρ_tail : ℕ → ℝ := fun k => if M ≤ k then ψ k else 0
      have hρ_tail_summ : Summable (fun k => |ρ_tail k|) := by
        refine hψ_summ.of_nonneg_of_le (fun _ => abs_nonneg _) fun k => ?_
        by_cases hk : M ≤ k <;> simp [ρ_tail, hk]
      have heq : ∫ ω, (xE u ω - truncFilter ψ e M u ω) ^ 2 ∂P =
          ∫ ω, exactFilter ρ_tail e u ω * exactFilter ρ_tail e u ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hrM_eq u] with ω hω
        rw [hω, sq]
      rw [heq, integral_exactFilter_mul_zero he_meas he_indep he_law hρ_tail_summ hρ_tail_summ u]
      have hsq_rw : ∑' k, ρ_tail k * ρ_tail k = ∑' k, (if M ≤ k then ψ k else 0) ^ 2 :=
        tsum_congr fun k => by dsimp only [ρ_tail]; rw [sq]
      rw [hsq_rw]
      calc (v : ℝ) * ∑' k, (if M ≤ k then ψ k else 0) ^ 2
          ≤ (v : ℝ) * (Cψ * ρ ^ (2 * M)) := mul_le_mul_of_nonneg_left (hr_tail_sum M) v.2
        _ = (v : ℝ) * Cψ * ρ ^ (2 * M) := by ring
    have hxE_sq : ∀ u, ∫ ω, xE u ω ^ 2 ∂P ≤ (v : ℝ) * Cψ := by
      intro u
      have heq : ∫ ω, xE u ω ^ 2 ∂P = ∫ ω, xE u ω * xE u ω ∂P := by
        congr 1; ext ω; ring
      rw [heq, integral_exactFilter_mul_zero he_meas he_indep he_law hψ_summ hψ_summ u]
      refine mul_le_mul_of_nonneg_left ?_ v.2
      have hψ_sq_summ : Summable (fun k => ψ k ^ 2) := by
        refine (summable_geometric_of_lt_one (sq_nonneg ρ) hρ2).of_nonneg_of_le
          (fun _ => sq_nonneg _) fun k => by
          calc ψ k ^ 2 ≤ (ρ ^ k) ^ 2 := pow_le_pow_left₀ (hψb k).1 (hψb k).2 2
            _ = (ρ ^ 2) ^ k := by ring
      have hle : ∑' k, ψ k * ψ k ≤ ∑' k, (ρ ^ 2) ^ k :=
        hψ_sq_summ.congr (fun k => by ring) |>.tsum_le_tsum (fun k => by
          calc ψ k * ψ k = ψ k ^ 2 := by ring
            _ ≤ (ρ ^ k) ^ 2 := pow_le_pow_left₀ (hψb k).1 (hψb k).2 2
            _ = (ρ ^ 2) ^ k := by ring) (summable_geometric_of_lt_one (sq_nonneg ρ) hρ2)
      exact hle.trans_eq (tsum_geometric_of_lt_one (sq_nonneg ρ) hρ2)
    have hxM_sq : ∀ u, ∫ ω, truncFilter ψ e M u ω ^ 2 ∂P ≤ (v : ℝ) * Cψ := by
      intro u
      let c_coeff : ℤ → ℝ := fun s => ψ (u - s).toNat
      have hEq : (fun ω => truncFilter ψ e M u ω) =
          fun ω => ∑ s ∈ Finset.Ioc (u - M) u, c_coeff s * e s ω := by
        ext ω; dsimp [truncFilter]
        refine Finset.sum_bij (fun k _ => u - (k : ℤ))
          (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
          (fun _ _ _ _ h => by omega)
          (fun s hs => by
            rw [Finset.mem_Ioc] at hs
            exact ⟨(u - s).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun k _ => by simp [c_coeff])
      have hSumSq : ∑ s ∈ Finset.Ioc (u - M) u, c_coeff s * c_coeff s =
          ∑ k ∈ Finset.range M, ψ k ^ 2 := by
        symm
        refine Finset.sum_bij (fun k _ => u - (k : ℤ))
          (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
          (fun _ _ _ _ h => by omega)
          (fun s hs => by
            rw [Finset.mem_Ioc] at hs
            exact ⟨(u - s).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun k _ => by simp [c_coeff, sq])
      have hmul : (fun ω => truncFilter ψ e M u ω ^ 2) =
          fun ω => (∑ s ∈ Finset.Ioc (u - M) u, c_coeff s * e s ω) *
            (∑ s ∈ Finset.Ioc (u - M) u, c_coeff s * e s ω) := by
        ext ω; rw [congrFun hEq ω, sq]
      rw [hmul, integral_linearComb_mul he_meas he_indep he_law, hSumSq]
      exact mul_le_mul_of_nonneg_left (hψ_sq_sum_le M) v.2
    have hCS_int : ∀ {f g : Ω → ℝ}, MemLp f 2 P → MemLp g 2 P →
        |∫ ω, f ω * g ω ∂P| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
      intro f g hf hg
      have h22 : Real.HolderConjugate 2 2 := by
        have h := Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 2)
        rwa [show (Real.conjExponent 2 : ℝ) = 2 by rw [Real.conjExponent]; norm_num] at h
      have h1 : |∫ ω, f ω * g ω ∂P| ≤ ∫ ω, |f ω| * |g ω| ∂P :=
        abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun ω => abs_mul _ _))
      have hm_f : MemLp (fun ω => |f ω|) (ENNReal.ofReal 2) P := by
        rw [ENNReal.ofReal_ofNat]; change MemLp |f| 2 P; exact hf.abs
      have hm_g : MemLp (fun ω => |g ω|) (ENNReal.ofReal 2) P := by
        rw [ENNReal.ofReal_ofNat]; change MemLp |g| 2 P; exact hg.abs
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg h22
        (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _) hm_f hm_g
      have hf2 : (∫ ω, |f ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [Real.rpow_two, sq_abs])
      have hg2 : (∫ ω, |g ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [Real.rpow_two, sq_abs])
      rw [hf2, hg2] at hcs
      exact h1.trans hcs
    have hsplit : ∫ ω, xE u1 ω * xE u2 ω ∂P -
        ∫ ω, truncFilter ψ e M u1 ω * truncFilter ψ e M u2 ω ∂P =
        ∫ ω, (xE u1 ω - truncFilter ψ e M u1 ω) * truncFilter ψ e M u2 ω ∂P +
          ∫ ω, xE u1 ω * (xE u2 ω - truncFilter ψ e M u2 ω) ∂P := by
      have hsub := integral_sub ((hxE_mem u1).integrable_mul (hxE_mem u2))
        ((hxM_mem u1).integrable_mul (hxM_mem u2))
      have hadd := integral_add ((hr_mem u1).integrable_mul (hxM_mem u2))
        ((hxE_mem u1).integrable_mul (hr_mem u2))
      have heq_sub : ∫ ω, (xE u1 ω * xE u2 ω - truncFilter ψ e M u1 ω * truncFilter ψ e M u2 ω) ∂P =
          ∫ ω, xE u1 ω * xE u2 ω ∂P -
            ∫ ω, truncFilter ψ e M u1 ω * truncFilter ψ e M u2 ω ∂P := hsub
      have heq_add : ∫ ω, ((xE u1 ω - truncFilter ψ e M u1 ω) * truncFilter ψ e M u2 ω +
            xE u1 ω * (xE u2 ω - truncFilter ψ e M u2 ω)) ∂P =
          ∫ ω, (xE u1 ω - truncFilter ψ e M u1 ω) * truncFilter ψ e M u2 ω ∂P +
            ∫ ω, xE u1 ω * (xE u2 ω - truncFilter ψ e M u2 ω) ∂P := hadd
      rw [← heq_sub, ← heq_add]
      congr 1; ext ω; ring
    have hprod_rt : Real.sqrt ((v : ℝ) * Cψ * ρ ^ (2 * M)) * Real.sqrt ((v : ℝ) * Cψ) =
        (v : ℝ) * Cψ * ρ ^ M := by
      have h1 : (v : ℝ) * Cψ * ρ ^ (2 * M) = ((v : ℝ) * Cψ) * (ρ ^ M) ^ 2 := by ring
      rw [h1]
      exact sqrt_mul_sq_self ((v : ℝ) * Cψ) (ρ ^ M) (mul_nonneg v.2 hCψ_pos.le) (pow_nonneg hρ0.le _)
    calc |∫ ω, xE u1 ω * xE u2 ω ∂P - ∫ ω, truncFilter ψ e M u1 ω * truncFilter ψ e M u2 ω ∂P|
        = |∫ ω, (xE u1 ω - truncFilter ψ e M u1 ω) * truncFilter ψ e M u2 ω ∂P +
            ∫ ω, xE u1 ω * (xE u2 ω - truncFilter ψ e M u2 ω) ∂P| := by rw [hsplit]
      _ ≤ |∫ ω, (xE u1 ω - truncFilter ψ e M u1 ω) * truncFilter ψ e M u2 ω ∂P| +
            |∫ ω, xE u1 ω * (xE u2 ω - truncFilter ψ e M u2 ω) ∂P| := abs_add_le _ _
      _ ≤ Real.sqrt (∫ ω, (xE u1 ω - truncFilter ψ e M u1 ω) ^ 2 ∂P) *
              Real.sqrt (∫ ω, truncFilter ψ e M u2 ω ^ 2 ∂P) +
            Real.sqrt (∫ ω, xE u1 ω ^ 2 ∂P) *
              Real.sqrt (∫ ω, (xE u2 ω - truncFilter ψ e M u2 ω) ^ 2 ∂P) :=
          add_le_add (hCS_int (hr_mem u1) (hxM_mem u2)) (hCS_int (hxE_mem u1) (hr_mem u2))
      _ ≤ Real.sqrt ((v : ℝ) * Cψ * ρ ^ (2 * M)) * Real.sqrt ((v : ℝ) * Cψ) +
            Real.sqrt ((v : ℝ) * Cψ) * Real.sqrt ((v : ℝ) * Cψ * ρ ^ (2 * M)) := by
          gcongr
          · exact hr_sq u1
          · exact hxM_sq u2
          · exact hxE_sq u1
          · exact hr_sq u2
      _ = 2 * ((v : ℝ) * Cψ * ρ ^ M) := by
          rw [hprod_rt, mul_comm (Real.sqrt ((v : ℝ) * Cψ)) _, hprod_rt]; ring
      _ ≤ 2 * (v : ℝ) * Cψ * (T : ℝ) ^ (-6 : ℝ) := by
          have : 2 * ((v : ℝ) * Cψ * ρ ^ M) ≤ 2 * ((v : ℝ) * Cψ * (T : ℝ) ^ (-6 : ℝ)) := by
            gcongr
          linarith
      _ ≤ (T : ℝ) ^ (-3 / 8 : ℝ) / 4 := hpt.2
  -- Chernoff helper for truncations in `Ioc (t - (L + M)) (t + 1)`
  let B : ℕ := L + M
  have hB_N : B + 1 ≤ N := hLM.1
  let ε0 : ℝ := (T : ℝ) ^ (-3 / 8 : ℝ) / 4
  have hε0 : 0 < ε0 := by positivity
  let chernoffTail : ℝ := 2 * ((B + 1 : ℕ) : ℝ) *
    Real.exp (-min (ε0 ^ 2 / (64 * C0 ^ 2)) (ε0 / (16 * C0)) *
      ((N : ℝ) / (2 * ((B + 1 : ℕ) : ℝ))))
  let S_idx : Finset ℤ := Finset.Icc (-(T : ℤ)) ((T : ℤ) + 1)
  have hS_idx_card : (S_idx.card : ℝ) ≤ 3 * (T : ℝ) := by
    have hc_eq : S_idx.card = 2 * T + 2 := by
      dsimp [S_idx]
      rw [Int.card_Icc]
      omega
    rw [hc_eq]
    push_cast
    have hT2_r : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    linarith
  have h_pt_tail : ∀ s ∈ S_idx,
      P.real {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |truncFilter ψ e M s ω|} ≤ K_M * (T : ℝ) ^ (-6 : ℝ) ∧
      P.real {ω | (T : ℝ) ^ (-2 : ℝ) < |xE s ω - truncFilter ψ e M s ω|} ≤ K_r * (T : ℝ) ^ (-8 : ℝ) ∧
      P.real {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |e s ω|} ≤ K_e * (T : ℝ) ^ (-6 : ℝ) := by
    intro s _
    have hT12_pos : (0 : ℝ) < (T : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have hT2_pos : (0 : ℝ) < (T : ℝ) ^ (-2 : ℝ) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · -- `xM s`
      let c_coeff : ℤ → ℝ := fun u => ψ (s - u).toNat
      have hEq : truncFilter ψ e M s = fun ω => ∑ u ∈ Finset.Ioc (s - M) s, c_coeff u * e u ω := by
        ext ω; dsimp [truncFilter]
        refine Finset.sum_bij (fun k _ => s - (k : ℤ))
          (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
          (fun _ _ _ _ h => by omega)
          (fun u hu => by
            rw [Finset.mem_Ioc] at hu
            exact ⟨(s - u).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun k _ => by simp [c_coeff])
      have hlaw := hasLaw_linearComb_e he_meas he_indep he_law (Finset.Ioc (s - M) s) c_coeff
      rw [← hEq] at hlaw
      have hvar_le : (v : ℝ) * ∑ u ∈ Finset.Ioc (s - M) s, c_coeff u ^ 2 ≤ (v : ℝ) * Cψ := by
        refine mul_le_mul_of_nonneg_left ?_ v.2
        have hSumSq : ∑ u ∈ Finset.Ioc (s - M) s, c_coeff u ^ 2 = ∑ k ∈ Finset.range M, ψ k ^ 2 := by
          symm
          refine Finset.sum_bij (fun k _ => s - (k : ℤ))
            (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
            (fun _ _ _ _ h => by omega)
            (fun u hu => by
              rw [Finset.mem_Ioc] at hu
              exact ⟨(s - u).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
            (fun k _ => by simp [c_coeff])
        rw [hSumSq]
        exact hψ_sq_sum_le M
      have hsub : {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |truncFilter ψ e M s ω|} ⊆
          {ω | (T : ℝ) ^ (1 / 2 : ℝ) ≤ |truncFilter ψ e M s ω|} :=
        Set.ofPred_subset_ofPred.mpr fun _ h => le_of_lt h
      have hmk := (measureReal_mono hsub).trans (markov_abs_even hlaw hT12_pos (k := 6) (by norm_num))
      refine hmk.trans ?_
      have hpow12 : ((T : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * 6) = (T : ℝ) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast ((T : ℝ) ^ (1 / 2 : ℝ)) (2 * 6), ← Real.rpow_mul hTpos.le]
        have : (1 / 2 : ℝ) * ((2 * 6 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]
      rw [hpow12, div_eq_mul_inv, ← Real.rpow_natCast (T : ℝ) 6, ← Real.rpow_neg hTpos.le]
      push_cast
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hTpos.le _)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg v.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hvar_le 6) (gaussStdMoment_even_nonneg 6)
    · -- `rM s`
      let ρ_tail : ℕ → ℝ := fun k => if M ≤ k then ψ k else 0
      have hρ_tail_summ : Summable (fun k => |ρ_tail k|) := by
        refine hψ_summ.of_nonneg_of_le (fun _ => abs_nonneg _) fun k => ?_
        by_cases hk : M ≤ k <;> simp [ρ_tail, hk]
      have hinfo := exactFilter_memLp_two_and_hasLaw he_meas he_indep he_law hρ_tail_summ s
      have hrM_ae : (fun ω => xE s ω - truncFilter ψ e M s ω) =ᵐ[P] exactFilter ρ_tail e s := by
        let χ : ℕ → ℝ := fun k => if k < M then ψ k else 0
        have hχ_summ : Summable (fun k => |χ k|) := by
          refine hψ_summ.of_nonneg_of_le (fun _ => abs_nonneg _) fun k => ?_
          by_cases hk : k < M <;> simp [χ, hk]
        have hxM_eq : truncFilter ψ e M s =ᵐ[P] exactFilter χ e s := by
          filter_upwards [exactFilter_ae_eq_tsum he_meas he_law hχ_summ s] with ω hω
          rw [hω]; dsimp [truncFilter]
          rw [tsum_eq_sum (s := Finset.range M) fun k hk => by
            by_cases h : k < M
            · exact absurd (Finset.mem_range.mpr h) hk
            · simp [χ, h]]
          exact Finset.sum_congr rfl fun k hk => by simp [χ, Finset.mem_range.mp hk]
        filter_upwards [hxM_eq, exactFilter_sub_ae he_meas he_law hψ_summ hχ_summ s] with ω h1 h2
        rw [h1]; refine h2.trans ?_; congr 1; ext k
        by_cases hk : k < M
        · simp [χ, ρ_tail, hk, show ¬ M ≤ k by omega]
        · simp [χ, ρ_tail, hk, show M ≤ k by omega]
      have hsub_ae : P.real {ω | (T : ℝ) ^ (-2 : ℝ) < |xE s ω - truncFilter ψ e M s ω|} =
          P.real {ω | (T : ℝ) ^ (-2 : ℝ) < |exactFilter ρ_tail e s ω|} := by
        refine measureReal_congr ?_
        filter_upwards [hrM_ae] with ω hω
        dsimp only [Set.mem_ofPred_eq] at *
        rw [hω]
      rw [hsub_ae]
      have hsub : {ω | (T : ℝ) ^ (-2 : ℝ) < |exactFilter ρ_tail e s ω|} ⊆
          {ω | (T : ℝ) ^ (-2 : ℝ) ≤ |exactFilter ρ_tail e s ω|} :=
        Set.ofPred_subset_ofPred.mpr fun _ h => le_of_lt h
      have hmk := (measureReal_mono hsub).trans (markov_abs_even hinfo.2.2.2 hT2_pos (k := 1) (by norm_num))
      refine hmk.trans ?_
      have hvar_le : (v : ℝ) * ∑' k, ρ_tail k ^ 2 ≤ (v : ℝ) * Cψ * (T : ℝ) ^ (-12 : ℝ) := by
        calc (v : ℝ) * ∑' k, ρ_tail k ^ 2 ≤ (v : ℝ) * (Cψ * ρ ^ (2 * M)) :=
              mul_le_mul_of_nonneg_left (hr_tail_sum M) v.2
          _ = (v : ℝ) * Cψ * (ρ ^ M) ^ 2 := by ring
          _ ≤ (v : ℝ) * Cψ * ((T : ℝ) ^ (-6 : ℝ)) ^ 2 := by
              gcongr
          _ = (v : ℝ) * Cψ * (T : ℝ) ^ (-12 : ℝ) := by
              rw [← Real.rpow_natCast ((T : ℝ) ^ (-6 : ℝ)) 2, ← Real.rpow_mul hTpos.le]
              congr 2; norm_num
      have hpow2 : ((T : ℝ) ^ (-2 : ℝ)) ^ (2 * 1) = (T : ℝ) ^ (-4 : ℝ) := by
        rw [← Real.rpow_natCast ((T : ℝ) ^ (-2 : ℝ)) (2 * 1), ← Real.rpow_mul hTpos.le]
        congr 1; norm_num
      rw [pow_one, hpow2, div_eq_mul_inv, ← Real.rpow_neg hTpos.le]
      calc (v : ℝ) * (∑' k, ρ_tail k ^ 2) * gaussStdMoment 2 * (T : ℝ) ^ (-(-4 : ℝ))
          ≤ ((v : ℝ) * Cψ * (T : ℝ) ^ (-12 : ℝ)) * gaussStdMoment 2 * (T : ℝ) ^ (4 : ℝ) := by
            have : -( -4 : ℝ) = 4 := by ring
            rw [this]
            gcongr
            exact gaussStdMoment_even_nonneg 1
        _ = K_r * ((T : ℝ) ^ (-12 : ℝ) * (T : ℝ) ^ (4 : ℝ)) := by dsimp [K_r]; ring
        _ = K_r * (T : ℝ) ^ (-8 : ℝ) := by
            rw [← Real.rpow_add hTpos]; congr 2; norm_num
    · -- `e s`
      have hsub : {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |e s ω|} ⊆
          {ω | (T : ℝ) ^ (1 / 2 : ℝ) ≤ |e s ω|} :=
        Set.ofPred_subset_ofPred.mpr fun _ h => le_of_lt h
      have hmk := (measureReal_mono hsub).trans (markov_abs_even (he_law s) hT12_pos (k := 6) (by norm_num))
      refine hmk.trans ?_
      have hpow12 : ((T : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * 6) = (T : ℝ) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast ((T : ℝ) ^ (1 / 2 : ℝ)) (2 * 6), ← Real.rpow_mul hTpos.le]
        have : (1 / 2 : ℝ) * ((2 * 6 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]
      rw [hpow12, div_eq_mul_inv, ← Real.rpow_natCast (T : ℝ) 6, ← Real.rpow_neg hTpos.le]
      push_cast
      rfl
  -- Bound the 3 families of Chernoff tails
  let a_lag : ℕ → ℕ → ℤ → ℝ := fun i t s =>
    if (t : ℤ) - i - (M : ℤ) < s ∧ s ≤ (t : ℤ) - i then ψ (((t : ℤ) - i - s).toNat) else 0
  let a_lead : ℕ → ℤ → ℝ := fun t s =>
    if (t : ℤ) + 1 - (M : ℤ) < s ∧ s ≤ (t : ℤ) + 1 then ψ (((t : ℤ) + 1 - s).toNat) else 0
  let a_e : ℕ → ℤ → ℝ := fun t s => if s = (t : ℤ) + 1 then 1 else 0
  have ha_lag_eq : ∀ (i : Fin L), ∀ t ∈ Finset.Ico K T, ∀ ω : Ω,
      ∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lag (i : ℕ) t s * e s ω =
        truncFilter ψ e M ((t : ℤ) - i) ω := by
    intro i t _ ω
    dsimp [truncFilter]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1))
      (fun s => (t : ℤ) - i - (M : ℤ) < s ∧ s ≤ (t : ℤ) - i)]
    have hzero : ∑ s ∈ (Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1)).filter
        (fun s => ¬ ((t : ℤ) - i - (M : ℤ) < s ∧ s ≤ (t : ℤ) - i)),
        a_lag (i : ℕ) t s * e s ω = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.mem_filter] at hs
      simp [a_lag, hs.2]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun s _ => ((t : ℤ) - i - s).toNat)
      (fun s hs => by
        rw [Finset.mem_filter] at hs
        rw [Finset.mem_range]; omega)
      (fun s1 hs1 s2 hs2 h => by
        rw [Finset.mem_filter] at hs1 hs2
        omega)
      (fun k hk => by
        rw [Finset.mem_range] at hk
        refine ⟨(t : ℤ) - i - k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩, by omega⟩
        · have : (i : ℕ) < L := i.isLt
          dsimp [B]; omega
        · omega
        · omega)
      (fun s hs => by
        rw [Finset.mem_filter] at hs
        simp [a_lag, hs.2])
  have ha_lead_eq : ∀ t ∈ Finset.Ico K T, ∀ ω : Ω,
      ∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lead t s * e s ω =
        truncFilter ψ e M ((t : ℤ) + 1) ω := by
    intro t _ ω
    dsimp [truncFilter]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1))
      (fun s => (t : ℤ) + 1 - (M : ℤ) < s ∧ s ≤ (t : ℤ) + 1)]
    have hzero : ∑ s ∈ (Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1)).filter
        (fun s => ¬ ((t : ℤ) + 1 - (M : ℤ) < s ∧ s ≤ (t : ℤ) + 1)),
        a_lead t s * e s ω = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.mem_filter] at hs
      simp [a_lead, hs.2]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun s _ => ((t : ℤ) + 1 - s).toNat)
      (fun s hs => by
        rw [Finset.mem_filter] at hs
        rw [Finset.mem_range]; omega)
      (fun s1 hs1 s2 hs2 h => by
        rw [Finset.mem_filter] at hs1 hs2
        omega)
      (fun k hk => by
        rw [Finset.mem_range] at hk
        refine ⟨(t : ℤ) + 1 - k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩, by omega⟩
        · dsimp [B]; omega
        · omega
        · omega)
      (fun s hs => by
        rw [Finset.mem_filter] at hs
        simp [a_lead, hs.2])
  have ha_e_eq : ∀ t ∈ Finset.Ico K T, ∀ ω : Ω,
      ∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_e t s * e s ω = e ((t : ℤ) + 1) ω := by
    intro t _ ω
    rw [Finset.sum_eq_single ((t : ℤ) + 1)]
    · simp [a_e]
    · intro s _ hs
      simp [a_e, hs]
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_Ioc]
      dsimp [B]; omega
  have ha_lag_var : ∀ (i : Fin L), ∀ t ∈ Finset.Ico K T,
      (v : ℝ) * ∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lag (i : ℕ) t s ^ 2 ≤ C0 := by
    intro i t _
    have hsum_sq : ∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lag (i : ℕ) t s ^ 2 =
        ∑ k ∈ Finset.range M, ψ k ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1))
        (fun s => (t : ℤ) - i - (M : ℤ) < s ∧ s ≤ (t : ℤ) - i)]
      have hzero : ∑ s ∈ (Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1)).filter
          (fun s => ¬ ((t : ℤ) - i - (M : ℤ) < s ∧ s ≤ (t : ℤ) - i)),
          a_lag (i : ℕ) t s ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [Finset.mem_filter] at hs
        simp [a_lag, hs.2]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun s _ => ((t : ℤ) - i - s).toNat)
        (fun s hs => by rw [Finset.mem_filter] at hs; rw [Finset.mem_range]; omega)
        (fun s1 hs1 s2 hs2 h => by rw [Finset.mem_filter] at hs1 hs2; omega)
        (fun k hk => by
          rw [Finset.mem_range] at hk
          refine ⟨(t : ℤ) - i - k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩, by omega⟩
          · have : (i : ℕ) < L := i.isLt; dsimp [B]; omega
          · omega
          · omega)
        (fun s hs => by rw [Finset.mem_filter] at hs; simp [a_lag, hs.2])
    rw [hsum_sq]
    exact (mul_le_mul_of_nonneg_left (hψ_sq_sum_le M) v.2).trans (le_max_right _ _)
  have ha_lead_var : ∀ t ∈ Finset.Ico K T,
      (v : ℝ) * ∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lead t s ^ 2 ≤ C0 := by
    intro t _
    have hsum_sq : ∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lead t s ^ 2 =
        ∑ k ∈ Finset.range M, ψ k ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1))
        (fun s => (t : ℤ) + 1 - (M : ℤ) < s ∧ s ≤ (t : ℤ) + 1)]
      have hzero : ∑ s ∈ (Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1)).filter
          (fun s => ¬ ((t : ℤ) + 1 - (M : ℤ) < s ∧ s ≤ (t : ℤ) + 1)),
          a_lead t s ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [Finset.mem_filter] at hs
        simp [a_lead, hs.2]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun s _ => ((t : ℤ) + 1 - s).toNat)
        (fun s hs => by rw [Finset.mem_filter] at hs; rw [Finset.mem_range]; omega)
        (fun s1 hs1 s2 hs2 h => by rw [Finset.mem_filter] at hs1 hs2; omega)
        (fun k hk => by
          rw [Finset.mem_range] at hk
          refine ⟨(t : ℤ) + 1 - k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩, by omega⟩
          · dsimp [B]; omega
          · omega
          · omega)
        (fun s hs => by rw [Finset.mem_filter] at hs; simp [a_lead, hs.2])
    rw [hsum_sq]
    exact (mul_le_mul_of_nonneg_left (hψ_sq_sum_le M) v.2).trans (le_max_right _ _)
  have ha_e_var : ∀ t ∈ Finset.Ico K T,
      (v : ℝ) * ∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_e t s ^ 2 ≤ C0 := by
    intro t _
    have hsum_sq : ∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_e t s ^ 2 = 1 := by
      rw [Finset.sum_eq_single ((t : ℤ) + 1)]
      · simp [a_e]
      · intro s _ hs; simp [a_e, hs]
      · intro hmem; exfalso; apply hmem; rw [Finset.mem_Ioc]; dsimp [B]; omega
    rw [hsum_sq, mul_one]
    exact le_max_left _ _
  -- Define explicit Chernoff bad sets
  let badGram : Fin L → Fin L → Set Ω := fun i j =>
    {ω | ε0 ≤ |((∑ t ∈ Finset.Ico K T, (truncFilter ψ e M ((t : ℤ) - i) ω *
      truncFilter ψ e M ((t : ℤ) - j) ω -
      ∫ ω', truncFilter ψ e M ((t : ℤ) - i) ω' * truncFilter ψ e M ((t : ℤ) - j) ω' ∂P)) /
      (N : ℝ))|}
  let badScore : Fin L → Set Ω := fun i =>
    {ω | ε0 ≤ |((∑ t ∈ Finset.Ico K T, (truncFilter ψ e M ((t : ℤ) - i) ω *
      truncFilter ψ e M ((t : ℤ) + 1) ω -
      ∫ ω', truncFilter ψ e M ((t : ℤ) - i) ω' * truncFilter ψ e M ((t : ℤ) + 1) ω' ∂P)) /
      (N : ℝ))|}
  let badInnov : Fin L → Set Ω := fun i =>
    {ω | ε0 ≤ |((∑ t ∈ Finset.Ico K T, (e ((t : ℤ) + 1) ω *
      truncFilter ψ e M ((t : ℤ) - i) ω -
      ∫ ω', e ((t : ℤ) + 1) ω' * truncFilter ψ e M ((t : ℤ) - i) ω' ∂P)) /
      (N : ℝ))|}
  have hbadGram_prob : ∀ i j : Fin L, P.real (badGram i j) ≤ chernoffTail := by
    intro i j
    have hch := gaussian_prod_block_chernoff he_meas he_indep he_law B K T
      (a_lag (i : ℕ)) (a_lag (j : ℕ)) hC0 hε0 hB_N (ha_lag_var i) (ha_lag_var j)
    refine (le_of_eq ?_).trans (hch.trans_eq ?_)
    · congr 1; ext ω
      simp only [Set.mem_ofPred_eq, badGram]
      have heq_sum : ∑ t ∈ Finset.Ico K T,
          ((∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lag (i : ℕ) t s * e s ω) *
           (∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lag (j : ℕ) t s * e s ω) -
           ∫ ω', (∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lag (i : ℕ) t s * e s ω') *
            (∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lag (j : ℕ) t s * e s ω') ∂P) =
          ∑ t ∈ Finset.Ico K T, (truncFilter ψ e M ((t : ℤ) - i) ω *
            truncFilter ψ e M ((t : ℤ) - j) ω -
            ∫ ω', truncFilter ψ e M ((t : ℤ) - i) ω' * truncFilter ψ e M ((t : ℤ) - j) ω' ∂P) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        simp_rw [ha_lag_eq i t ht, ha_lag_eq j t ht]
      rw [heq_sum]; rfl
    · dsimp [chernoffTail, N, ingWeiSampleSize]
  have hbadScore_prob : ∀ i : Fin L, P.real (badScore i) ≤ chernoffTail := by
    intro i
    have hch := gaussian_prod_block_chernoff he_meas he_indep he_law B K T
      (a_lag (i : ℕ)) a_lead hC0 hε0 hB_N (ha_lag_var i) ha_lead_var
    refine (le_of_eq ?_).trans (hch.trans_eq ?_)
    · congr 1; ext ω
      simp only [Set.mem_ofPred_eq, badScore]
      have heq_sum : ∑ t ∈ Finset.Ico K T,
          ((∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lag (i : ℕ) t s * e s ω) *
           (∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lead t s * e s ω) -
           ∫ ω', (∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lag (i : ℕ) t s * e s ω') *
            (∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lead t s * e s ω') ∂P) =
          ∑ t ∈ Finset.Ico K T, (truncFilter ψ e M ((t : ℤ) - i) ω *
            truncFilter ψ e M ((t : ℤ) + 1) ω -
            ∫ ω', truncFilter ψ e M ((t : ℤ) - i) ω' * truncFilter ψ e M ((t : ℤ) + 1) ω' ∂P) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        simp_rw [ha_lag_eq i t ht, ha_lead_eq t ht]
      rw [heq_sum]; rfl
    · dsimp [chernoffTail, N, ingWeiSampleSize]
  have hbadInnov_prob : ∀ i : Fin L, P.real (badInnov i) ≤ chernoffTail := by
    intro i
    have hch := gaussian_prod_block_chernoff he_meas he_indep he_law B K T
      a_e (a_lag (i : ℕ)) hC0 hε0 hB_N ha_e_var (ha_lag_var i)
    refine (le_of_eq ?_).trans (hch.trans_eq ?_)
    · congr 1; ext ω
      simp only [Set.mem_ofPred_eq, badInnov]
      have heq_sum : ∑ t ∈ Finset.Ico K T,
          ((∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_e t s * e s ω) *
           (∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lag (i : ℕ) t s * e s ω) -
           ∫ ω', (∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_e t s * e s ω') *
            (∑ s ∈ Finset.Ioc ((t : ℤ) - B) ((t : ℤ) + 1), a_lag (i : ℕ) t s * e s ω') ∂P) =
          ∑ t ∈ Finset.Ico K T, (e ((t : ℤ) + 1) ω *
            truncFilter ψ e M ((t : ℤ) - i) ω -
            ∫ ω', e ((t : ℤ) + 1) ω' * truncFilter ψ e M ((t : ℤ) - i) ω' ∂P) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        simp_rw [ha_e_eq t ht, ha_lag_eq i t ht]
      rw [heq_sum]; rfl
    · dsimp [chernoffTail, N, ingWeiSampleSize]
  -- Pointwise diff lemma on boundedness event
  let badPt : Set Ω :=
    (⋃ s ∈ S_idx, {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |truncFilter ψ e M s ω|}) ∪
    (⋃ s ∈ S_idx, {ω | (T : ℝ) ^ (-2 : ℝ) < |xE s ω - truncFilter ψ e M s ω|}) ∪
    (⋃ s ∈ S_idx, {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |e s ω|})
  let badAll : Set Ω :=
    badPt ∪ (⋃ p : Fin L × Fin L, badGram p.1 p.2) ∪
      (⋃ i : Fin L, badScore i) ∪ (⋃ i : Fin L, badInnov i)
  have hsub_badAll : {ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ ⊆ badAll := by
    intro ω hnot
    by_contra hnbad
    apply hnot
    have hnb : ω ∉ badPt ∧ (∀ i j : Fin L, ω ∉ badGram i j) ∧
        (∀ i : Fin L, ω ∉ badScore i) ∧ (∀ i : Fin L, ω ∉ badInnov i) := by
      simp only [badAll, Set.mem_union, Set.mem_iUnion, not_or, not_exists, Prod.forall] at hnbad
      exact ⟨hnbad.1.1.1, fun i j => hnbad.1.1.2 i j, hnbad.1.2, hnbad.2⟩
    have hpt_ok : ∀ s ∈ S_idx,
        |truncFilter ψ e M s ω| ≤ (T : ℝ) ^ (1 / 2 : ℝ) ∧
        |xE s ω - truncFilter ψ e M s ω| ≤ (T : ℝ) ^ (-2 : ℝ) ∧
        |e s ω| ≤ (T : ℝ) ^ (1 / 2 : ℝ) := by
      intro s hs
      have h1 := hnb.1
      simp only [badPt, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
        not_lt] at h1
      exact ⟨h1.1.1 s hs, h1.1.2 s hs, h1.2 s hs⟩
    have hcard_Ico : ((Finset.Ico K T).card : ℝ) = N := by rw [Nat.card_Ico]; rfl
    have hmem_idx : ∀ t ∈ Finset.Ico K T, ∀ i : Fin L,
        ((t : ℤ) - i) ∈ S_idx ∧ ((t : ℤ) + 1) ∈ S_idx := by
      intro t ht i
      rw [Finset.mem_Ico] at ht
      have hiL : (i : ℕ) < L := i.isLt
      have hLT : L ≤ T := hLM.2
      simp only [S_idx, Finset.mem_Icc]
      constructor <;> constructor <;> omega
    have hdiff_pt : ∀ (a1 a2 b1 b2 : ℝ),
        |b1| ≤ (T : ℝ) ^ (1 / 2 : ℝ) → |a1 - b1| ≤ (T : ℝ) ^ (-2 : ℝ) →
        |b2| ≤ (T : ℝ) ^ (1 / 2 : ℝ) → |a2 - b2| ≤ (T : ℝ) ^ (-2 : ℝ) →
        |a1 * a2 - b1 * b2| ≤ (T : ℝ) ^ (-3 / 8 : ℝ) / 4 :=
      fun _ _ _ _ hb1 hr1 hb2 hr2 =>
        diff_pt_bound (Real.rpow_nonneg hTpos.le _) (Real.rpow_nonneg hTpos.le _)
          hb1 hr1 hb2 hr2 hpt.1
    have havg_tri : ∀ (f g mean_g target : ℕ → ℝ),
        (∀ t ∈ Finset.Ico K T, |f t - g t| ≤ ε0) →
        |(∑ t ∈ Finset.Ico K T, (g t - mean_g t)) / (N : ℝ)| < ε0 →
        (∀ t ∈ Finset.Ico K T, |mean_g t - target t| ≤ ε0) →
        |(∑ t ∈ Finset.Ico K T, f t) / (N : ℝ) - (∑ t ∈ Finset.Ico K T, target t) / (N : ℝ)| ≤
          (T : ℝ) ^ (-3 / 8 : ℝ) :=
      fun f g mean_g target h1 h2 h3 =>
        avg_tri_bound (Finset.Ico K T) hNreal hcard_Ico
          (by dsimp [ε0]; linarith [Real.rpow_nonneg hTpos.le (-3 / 8 : ℝ)])
          f g mean_g target h1 h2 h3
    refine ⟨hpt_ok, ?_, ?_, ?_⟩
    · -- sampleGram
      intro i j
      have hbad := hnb.2.1 i j
      simp only [badGram, Set.mem_ofPred_eq, not_le] at hbad
      have hcov : ∀ t ∈ Finset.Ico K T,
          ∫ ω', xE ((t : ℤ) - i) ω' * xE ((t : ℤ) - j) ω' ∂P =
            popGram ψ (v : ℝ) L i j := fun t _ =>
        cov_exactFilter_popGram he_meas he_indep he_law hψ_summ L (t : ℤ) i j
      have hpop_avg : popGram ψ (v : ℝ) L i j =
          (∑ _t ∈ Finset.Ico K T, popGram ψ (v : ℝ) L i j) / (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico, mul_div_cancel_left₀ _ hNreal.ne']
      rw [hpop_avg]
      dsimp only [sampleGram]
      refine havg_tri
        (fun t => xE ((t : ℤ) - i) ω * xE ((t : ℤ) - j) ω)
        (fun t => truncFilter ψ e M ((t : ℤ) - i) ω * truncFilter ψ e M ((t : ℤ) - j) ω)
        (fun t => ∫ ω', truncFilter ψ e M ((t : ℤ) - i) ω' * truncFilter ψ e M ((t : ℤ) - j) ω' ∂P)
        (fun _ => popGram ψ (v : ℝ) L i j) ?_ hbad ?_
      · intro t ht
        have hi := hpt_ok _ (hmem_idx t ht i).1
        have hj := hpt_ok _ (hmem_idx t ht j).1
        exact hdiff_pt _ _ _ _ hi.1 hi.2.1 hj.1 hj.2.1
      · intro t ht
        rw [← hcov t ht, abs_sub_comm]
        exact h_mean_trunc ((t : ℤ) - i) ((t : ℤ) - j)
    · -- sampleScore
      intro i
      have hbad := hnb.2.2.1 i
      simp only [badScore, Set.mem_ofPred_eq, not_le] at hbad
      have hcov : ∀ t ∈ Finset.Ico K T,
          ∫ ω', xE ((t : ℤ) - i) ω' * xE ((t : ℤ) + 1) ω' ∂P =
            popScore ψ (v : ℝ) L i := by
        intro t _
        rw [show (fun ω' => xE ((t : ℤ) - i) ω' * xE ((t : ℤ) + 1) ω') =
            fun ω' => xE ((t : ℤ) + 1) ω' * xE ((t : ℤ) - i) ω' from funext fun _ => mul_comm _ _]
        exact cov_exactFilter_popScore he_meas he_indep he_law hψ_summ L (t : ℤ) i
      have hpop_avg : popScore ψ (v : ℝ) L i =
          (∑ _t ∈ Finset.Ico K T, popScore ψ (v : ℝ) L i) / (N : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_Ico, mul_div_cancel_left₀ _ hNreal.ne']
      rw [hpop_avg]
      dsimp only [sampleScore]
      refine havg_tri
        (fun t => xE ((t : ℤ) - i) ω * xE ((t : ℤ) + 1) ω)
        (fun t => truncFilter ψ e M ((t : ℤ) - i) ω * truncFilter ψ e M ((t : ℤ) + 1) ω)
        (fun t => ∫ ω', truncFilter ψ e M ((t : ℤ) - i) ω' * truncFilter ψ e M ((t : ℤ) + 1) ω' ∂P)
        (fun _ => popScore ψ (v : ℝ) L i) ?_ hbad ?_
      · intro t ht
        have h1 := hpt_ok _ (hmem_idx t ht i).1
        have h2 := hpt_ok _ (hmem_idx t ht i).2
        exact hdiff_pt _ _ _ _ h1.1 h1.2.1 h2.1 h2.2.1
      · intro t ht
        rw [← hcov t ht, abs_sub_comm]
        exact h_mean_trunc ((t : ℤ) - i) ((t : ℤ) + 1)
    · -- innovScore
      intro i
      have hbad := hnb.2.2.2 i
      simp only [badInnov, Set.mem_ofPred_eq, not_le] at hbad
      have hzero_mean : ∀ t ∈ Finset.Ico K T,
          ∫ ω', e ((t : ℤ) + 1) ω' * truncFilter ψ e M ((t : ℤ) - i) ω' ∂P = 0 := fun t _ =>
        integral_e_mul_truncFilter_zero he_meas he_indep he_law ψ M (t : ℤ) (i : ℕ)
      have hsub0 : innovScore xE e c ε T ω i =
          (∑ t ∈ Finset.Ico K T, e ((t : ℤ) + 1) ω * xE ((t : ℤ) - i) ω) / (N : ℝ) -
            (∑ _t ∈ Finset.Ico K T, (0 : ℝ)) / (N : ℝ) := by
        dsimp only [innovScore]
        rw [Finset.sum_const_zero, zero_div, sub_zero]
      rw [hsub0]
      refine havg_tri
        (fun t => e ((t : ℤ) + 1) ω * xE ((t : ℤ) - i) ω)
        (fun t => e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - i) ω)
        (fun t => ∫ ω', e ((t : ℤ) + 1) ω' * truncFilter ψ e M ((t : ℤ) - i) ω' ∂P)
        (fun _ => 0) ?_ hbad ?_
      · intro t ht
        have he_b := (hpt_ok _ (hmem_idx t ht i).2).2.2
        have hr_b := (hpt_ok _ (hmem_idx t ht i).1).2.1
        calc |e ((t : ℤ) + 1) ω * xE ((t : ℤ) - i) ω -
                e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - i) ω|
            = |e ((t : ℤ) + 1) ω| * |xE ((t : ℤ) - i) ω - truncFilter ψ e M ((t : ℤ) - i) ω| := by
              rw [← mul_sub, abs_mul]
          _ ≤ (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-2 : ℝ) := by gcongr
          _ ≤ 2 * (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-2 : ℝ) + ((T : ℝ) ^ (-2 : ℝ)) ^ 2 := by
              have hnn1 : 0 ≤ (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-2 : ℝ) := by positivity
              have hnn2 : 0 ≤ ((T : ℝ) ^ (-2 : ℝ)) ^ 2 := by positivity
              linarith
          _ ≤ ε0 := hpt.1
      · intro t ht
        rw [hzero_mean t ht, sub_self, abs_zero]
        exact hε0.le
  -- Bound P.real badAll
  have hP_badPt : P.real badPt ≤
      3 * (T : ℝ) * (K_M * (T : ℝ) ^ (-6 : ℝ) + K_e * (T : ℝ) ^ (-6 : ℝ) +
        K_r * (T : ℝ) ^ (-8 : ℝ)) := by
    have hu1 : P.real (⋃ s ∈ S_idx, {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |truncFilter ψ e M s ω|}) ≤
        ∑ s ∈ S_idx, P.real {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |truncFilter ψ e M s ω|} :=
      measureReal_biUnion_finset_le S_idx _
    have hu2 : P.real (⋃ s ∈ S_idx, {ω | (T : ℝ) ^ (-2 : ℝ) < |xE s ω - truncFilter ψ e M s ω|}) ≤
        ∑ s ∈ S_idx, P.real {ω | (T : ℝ) ^ (-2 : ℝ) < |xE s ω - truncFilter ψ e M s ω|} :=
      measureReal_biUnion_finset_le S_idx _
    have hu3 : P.real (⋃ s ∈ S_idx, {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |e s ω|}) ≤
        ∑ s ∈ S_idx, P.real {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |e s ω|} :=
      measureReal_biUnion_finset_le S_idx _
    have hs1 : ∑ s ∈ S_idx, P.real {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |truncFilter ψ e M s ω|} ≤
        (S_idx.card : ℝ) * (K_M * (T : ℝ) ^ (-6 : ℝ)) := by
      calc ∑ s ∈ S_idx, P.real {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |truncFilter ψ e M s ω|}
          ≤ ∑ _s ∈ S_idx, K_M * (T : ℝ) ^ (-6 : ℝ) :=
            Finset.sum_le_sum fun s hs => (h_pt_tail s hs).1
        _ = (S_idx.card : ℝ) * (K_M * (T : ℝ) ^ (-6 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hs2 : ∑ s ∈ S_idx, P.real {ω | (T : ℝ) ^ (-2 : ℝ) < |xE s ω - truncFilter ψ e M s ω|} ≤
        (S_idx.card : ℝ) * (K_r * (T : ℝ) ^ (-8 : ℝ)) := by
      calc ∑ s ∈ S_idx, P.real {ω | (T : ℝ) ^ (-2 : ℝ) < |xE s ω - truncFilter ψ e M s ω|}
          ≤ ∑ _s ∈ S_idx, K_r * (T : ℝ) ^ (-8 : ℝ) :=
            Finset.sum_le_sum fun s hs => (h_pt_tail s hs).2.1
        _ = (S_idx.card : ℝ) * (K_r * (T : ℝ) ^ (-8 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hs3 : ∑ s ∈ S_idx, P.real {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |e s ω|} ≤
        (S_idx.card : ℝ) * (K_e * (T : ℝ) ^ (-6 : ℝ)) := by
      calc ∑ s ∈ S_idx, P.real {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |e s ω|}
          ≤ ∑ _s ∈ S_idx, K_e * (T : ℝ) ^ (-6 : ℝ) :=
            Finset.sum_le_sum fun s hs => (h_pt_tail s hs).2.2
        _ = (S_idx.card : ℝ) * (K_e * (T : ℝ) ^ (-6 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc P.real badPt
        ≤ P.real ((⋃ s ∈ S_idx, {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |truncFilter ψ e M s ω|}) ∪
            (⋃ s ∈ S_idx, {ω | (T : ℝ) ^ (-2 : ℝ) < |xE s ω - truncFilter ψ e M s ω|})) +
            P.real (⋃ s ∈ S_idx, {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |e s ω|}) :=
          measureReal_union_le _ _
      _ ≤ (P.real (⋃ s ∈ S_idx, {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |truncFilter ψ e M s ω|}) +
            P.real (⋃ s ∈ S_idx, {ω | (T : ℝ) ^ (-2 : ℝ) < |xE s ω - truncFilter ψ e M s ω|})) +
            P.real (⋃ s ∈ S_idx, {ω | (T : ℝ) ^ (1 / 2 : ℝ) < |e s ω|}) :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ (S_idx.card : ℝ) * (K_M * (T : ℝ) ^ (-6 : ℝ)) +
            (S_idx.card : ℝ) * (K_r * (T : ℝ) ^ (-8 : ℝ)) +
            (S_idx.card : ℝ) * (K_e * (T : ℝ) ^ (-6 : ℝ)) :=
          add_le_add (add_le_add (hu1.trans hs1) (hu2.trans hs2)) (hu3.trans hs3)
      _ = (S_idx.card : ℝ) * (K_M * (T : ℝ) ^ (-6 : ℝ) + K_e * (T : ℝ) ^ (-6 : ℝ) +
            K_r * (T : ℝ) ^ (-8 : ℝ)) := by ring
      _ ≤ 3 * (T : ℝ) * (K_M * (T : ℝ) ^ (-6 : ℝ) + K_e * (T : ℝ) ^ (-6 : ℝ) +
            K_r * (T : ℝ) ^ (-8 : ℝ)) := by gcongr
  have hP_Gram : P.real (⋃ p : Fin L × Fin L, badGram p.1 p.2) ≤ (L : ℝ) ^ 2 * chernoffTail := by
    calc P.real (⋃ p : Fin L × Fin L, badGram p.1 p.2)
        ≤ ∑ p : Fin L × Fin L, P.real (badGram p.1 p.2) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _p : Fin L × Fin L, chernoffTail := Finset.sum_le_sum fun p _ => hbadGram_prob p.1 p.2
      _ = (L : ℝ) ^ 2 * chernoffTail := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hP_Score : P.real (⋃ i : Fin L, badScore i) ≤ (L : ℝ) * chernoffTail := by
    calc P.real (⋃ i : Fin L, badScore i)
        ≤ ∑ i : Fin L, P.real (badScore i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin L, chernoffTail := Finset.sum_le_sum fun i _ => hbadScore_prob i
      _ = (L : ℝ) * chernoffTail := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hP_Innov : P.real (⋃ i : Fin L, badInnov i) ≤ (L : ℝ) * chernoffTail := by
    calc P.real (⋃ i : Fin L, badInnov i)
        ≤ ∑ i : Fin L, P.real (badInnov i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin L, chernoffTail := Finset.sum_le_sum fun i _ => hbadInnov_prob i
      _ = (L : ℝ) * chernoffTail := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hP_bad : P.real {ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ ≤ (T : ℝ) ^ (-4 : ℝ) := by
    dsimp only at hprob
    have h1 : P.real badAll ≤ P.real badPt +
        ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * chernoffTail := by
      calc P.real badAll
          ≤ P.real (badPt ∪ (⋃ p : Fin L × Fin L, badGram p.1 p.2) ∪
              (⋃ i : Fin L, badScore i)) + P.real (⋃ i : Fin L, badInnov i) :=
            measureReal_union_le _ _
        _ ≤ P.real (badPt ∪ (⋃ p : Fin L × Fin L, badGram p.1 p.2)) +
              P.real (⋃ i : Fin L, badScore i) + P.real (⋃ i : Fin L, badInnov i) :=
            add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ (P.real badPt + P.real (⋃ p : Fin L × Fin L, badGram p.1 p.2)) +
              P.real (⋃ i : Fin L, badScore i) + P.real (⋃ i : Fin L, badInnov i) :=
            add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
        _ ≤ P.real badPt + (L : ℝ) ^ 2 * chernoffTail + (L : ℝ) * chernoffTail +
              (L : ℝ) * chernoffTail := by gcongr
        _ = P.real badPt + ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * chernoffTail := by ring
    have hmulT4 : (T : ℝ) ^ 4 * P.real {ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ ≤ 1 := by
      have hbadAll_le : P.real badAll ≤
          3 * (T : ℝ) * (K_M * (T : ℝ) ^ (-6 : ℝ) + K_e * (T : ℝ) ^ (-6 : ℝ) +
            K_r * (T : ℝ) ^ (-8 : ℝ)) + ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * chernoffTail :=
        h1.trans (add_le_add hP_badPt le_rfl)
      have h2_half : (T : ℝ) ^ 4 * (((L : ℝ) ^ 2 + 2 * (L : ℝ)) * chernoffTail) ≤ 1 / 2 := by
        have hnn : 0 ≤ ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * (T : ℝ) ^ 4 * chernoffTail := by
          dsimp [chernoffTail]; positivity
        have hc3 : (T : ℝ) ^ 4 * (((L : ℝ) ^ 2 + 2 * (L : ℝ)) * chernoffTail) ≤
            3 * ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * (T : ℝ) ^ 4 * chernoffTail := by linarith
        exact hc3.trans hprob.2
      calc (T : ℝ) ^ 4 * P.real {ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ
          ≤ (T : ℝ) ^ 4 * P.real badAll :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub_badAll) (by positivity)
        _ ≤ (T : ℝ) ^ 4 * (3 * (T : ℝ) * (K_M * (T : ℝ) ^ (-6 : ℝ) + K_e * (T : ℝ) ^ (-6 : ℝ) +
              K_r * (T : ℝ) ^ (-8 : ℝ)) + ((L : ℝ) ^ 2 + 2 * (L : ℝ)) * chernoffTail) :=
            mul_le_mul_of_nonneg_left hbadAll_le (by positivity)
        _ = (T : ℝ) ^ 4 * (3 * (T : ℝ) * (K_M * (T : ℝ) ^ (-6 : ℝ) + K_e * (T : ℝ) ^ (-6 : ℝ) +
              K_r * (T : ℝ) ^ (-8 : ℝ))) +
              (T : ℝ) ^ 4 * (((L : ℝ) ^ 2 + 2 * (L : ℝ)) * chernoffTail) := by ring
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hprob.1 h2_half
        _ = 1 := by norm_num
    have hT4_pos : (0 : ℝ) < (T : ℝ) ^ 4 := by positivity
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hTpos.le, Real.rpow_natCast]
    calc P.real {ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ
        = ((T : ℝ) ^ 4)⁻¹ * ((T : ℝ) ^ 4 * P.real {ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hT4_pos.ne', one_mul]
      _ ≤ ((T : ℝ) ^ 4)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmulT4 (by positivity)
      _ = ((T : ℝ) ^ 4)⁻¹ := mul_one _
  exact hP_bad

private lemma hiEvent_implies_good_fixed {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    {c ε R_cut : ℝ} (hR : 2 ≤ R_cut) (T : ℕ)
    (hgn :
      (ingWeiLag c T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ) ≤ (v : ℝ) / 8 ∧
      (1 - m) + 2 * Real.sqrt ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * ingWeiLag c T)) ≤ 1 ∧
      (8 / (v : ℝ)) * Real.sqrt (ingWeiLag c T) * (T : ℝ) ^ (-3 / 8 : ℝ) +
        (8 / (v : ℝ)) * ((ingWeiLag c T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) * 1 ≤ 1)
    (ω : Ω) (hω : hiEvent ψ e (v : ℝ) (6 / Real.log (1 / ρ)) c ε T ω) :
    frobNorm (sampleGram (exactFilter ψ e) c ε T ω - popGram ψ (v : ℝ) (ingWeiLag c T)) ≤
        (ingWeiLag c T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ) ∧
      vecNorm (sampleScore (exactFilter ψ e) c ε T ω - popScore ψ (v : ℝ) (ingWeiLag c T)) ≤
        Real.sqrt (ingWeiLag c T) * (T : ℝ) ^ (-3 / 8 : ℝ) ∧
      vecNorm (innovScore (exactFilter ψ e) e c ε T ω) ≤
        Real.sqrt (ingWeiLag c T) * (T : ℝ) ^ (-3 / 8 : ℝ) ∧
      ingWeiGoodEvent (exactFilter ψ e) c ε R_cut (v : ℝ) T ω := by
  let xE : ℤ → Ω → ℝ := exactFilter ψ e
  set L : ℕ := ingWeiLag c T
  have hfrob : frobNorm (sampleGram xE c ε T ω - popGram ψ (v : ℝ) L) ≤
      (L : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ) := by
    have hsq : frobNormSq (sampleGram xE c ε T ω - popGram ψ (v : ℝ) L) ≤
        ((L : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2 := by
      dsimp [frobNormSq]
      calc ∑ i : Fin L, ∑ j : Fin L, (sampleGram xE c ε T ω i j - popGram ψ (v : ℝ) L i j) ^ 2
          ≤ ∑ _i : Fin L, ∑ _j : Fin L, ((T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hω.2.1 i j) 2
        _ = ((L : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            ring
    calc frobNorm (sampleGram xE c ε T ω - popGram ψ (v : ℝ) L)
        ≤ Real.sqrt (((L : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (L : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ) := Real.sqrt_sq (by positivity)
  have hscore : vecNorm (sampleScore xE c ε T ω - popScore ψ (v : ℝ) L) ≤
      Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ) := by
    have hsq : (sampleScore xE c ε T ω - popScore ψ (v : ℝ) L) ⬝ᵥ
        (sampleScore xE c ε T ω - popScore ψ (v : ℝ) L) ≤
        (Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2 := by
      dsimp [dotProduct]
      calc ∑ i : Fin L, (sampleScore xE c ε T ω i - popScore ψ (v : ℝ) L i) *
              (sampleScore xE c ε T ω i - popScore ψ (v : ℝ) L i)
          ≤ ∑ _i : Fin L, ((T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hω.2.2.1 i) 2
        _ = (L : ℝ) * ((T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ = (Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
    calc vecNorm (sampleScore xE c ε T ω - popScore ψ (v : ℝ) L)
        ≤ Real.sqrt ((Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ) := Real.sqrt_sq (by positivity)
  have hinnov : vecNorm (innovScore xE e c ε T ω) ≤ Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ) := by
    have hsq : innovScore xE e c ε T ω ⬝ᵥ innovScore xE e c ε T ω ≤
        (Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2 := by
      dsimp [dotProduct]
      calc ∑ i : Fin L, innovScore xE e c ε T ω i * innovScore xE e c ε T ω i
          ≤ ∑ _i : Fin L, ((T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hω.2.2.2 i) 2
        _ = (L : ℝ) * ((T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ = (Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg L)]
    calc vecNorm (innovScore xE e c ε T ω)
        ≤ Real.sqrt ((Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ) := Real.sqrt_sq (by positivity)
  have hG_floor : MinEigFloor (popGram ψ (v : ℝ) L) ((v : ℝ) / 4) := fun u =>
    (ingWei_popGram_spectral_bounds hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay
      hv.le L u).1
  have hGhat_floor : MinEigFloor (sampleGram xE c ε T ω) ((v : ℝ) / 8) := by
    have hfloor := minEigFloor_of_frob_le hG_floor (hfrob.trans hgn.1)
    simpa [show (v : ℝ) / 4 - (v : ℝ) / 8 = (v : ℝ) / 8 by ring] using hfloor
  have hφL_norm : vecNorm (popARProj ψ (v : ℝ) L) ≤ 1 :=
    (popARProj_mse_and_norm he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum
      hA hrbar0 hrbar1 hφ_decay hρ0.le hρ1 hψb L 0).2.trans hgn.2.1
  have hφhat_diff : vecNorm ((sampleGram xE c ε T ω)⁻¹ *ᵥ sampleScore xE c ε T ω -
      popARProj ψ (v : ℝ) L) ≤ 1 := by
    let G := popGram ψ (v : ℝ) L
    let Ghat := sampleGram xE c ε T ω
    let vhat := sampleScore xE c ε T ω
    let γ := popScore ψ (v : ℝ) L
    let φL := popARProj ψ (v : ℝ) L
    have hGhat_det : IsUnit Ghat.det :=
      (Ghat.isUnit_iff_isUnit_det).mp (minEigFloor_posDef (sampleGram_transpose xE c ε T ω)
        (by linarith) hGhat_floor).isUnit
    have hid : Ghat⁻¹ *ᵥ vhat - φL = Ghat⁻¹ *ᵥ ((vhat - γ) + (G - Ghat) *ᵥ φL) := by
      have h1 : Ghat⁻¹ *ᵥ (Ghat *ᵥ φL) = φL := by
        rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hGhat_det, one_mulVec]
      have h2 : G *ᵥ φL = γ :=
        popARProj_mulVec hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay hv L
      rw [mulVec_add, mulVec_sub, sub_mulVec, mulVec_sub, h2, h1]
      abel
    have h_inv_norm := minEigFloor_inv_mulVec_norm_le (sampleGram_transpose xE c ε T ω)
      (by linarith : (0 : ℝ) < (v : ℝ) / 8) hGhat_floor ((vhat - γ) + (G - Ghat) *ᵥ φL)
    have hfrob_sym : frobNorm (G - Ghat) = frobNorm (Ghat - G) := by
      simp only [frobNorm, frobNormSq, Matrix.sub_apply]
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    calc vecNorm (Ghat⁻¹ *ᵥ vhat - φL)
        = vecNorm (Ghat⁻¹ *ᵥ ((vhat - γ) + (G - Ghat) *ᵥ φL)) := by rw [hid]
      _ ≤ ((v : ℝ) / 8)⁻¹ * vecNorm ((vhat - γ) + (G - Ghat) *ᵥ φL) := h_inv_norm
      _ ≤ (8 / (v : ℝ)) * (vecNorm (vhat - γ) + vecNorm ((G - Ghat) *ᵥ φL)) := by
          rw [show ((v : ℝ) / 8)⁻¹ = 8 / (v : ℝ) by ring]
          exact mul_le_mul_of_nonneg_left (vecNorm_add_le _ _) (by positivity)
      _ ≤ (8 / (v : ℝ)) * (Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ) +
            frobNorm (G - Ghat) * vecNorm φL) := by
          gcongr
          exact frobNorm_mulVec_le _ _
      _ ≤ (8 / (v : ℝ)) * (Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ) +
            ((L : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) * 1) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
          exact mul_le_mul (hfrob_sym ▸ hfrob) hφL_norm (vecNorm_nonneg _) (by positivity)
      _ = (8 / (v : ℝ)) * Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ) +
            (8 / (v : ℝ)) * ((L : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) * 1 := by ring
      _ ≤ 1 := hgn.2.2
  have hφhat_norm : vecNorm ((sampleGram xE c ε T ω)⁻¹ *ᵥ sampleScore xE c ε T ω) ≤ R_cut := by
    have hsplit_v : (sampleGram xE c ε T ω)⁻¹ *ᵥ sampleScore xE c ε T ω =
        ((sampleGram xE c ε T ω)⁻¹ *ᵥ sampleScore xE c ε T ω - popARProj ψ (v : ℝ) L) +
          popARProj ψ (v : ℝ) L := by
      abel
    calc vecNorm ((sampleGram xE c ε T ω)⁻¹ *ᵥ sampleScore xE c ε T ω)
        = vecNorm (((sampleGram xE c ε T ω)⁻¹ *ᵥ sampleScore xE c ε T ω - popARProj ψ (v : ℝ) L) +
            popARProj ψ (v : ℝ) L) := by rw [← hsplit_v]
      _ ≤ vecNorm ((sampleGram xE c ε T ω)⁻¹ *ᵥ sampleScore xE c ε T ω - popARProj ψ (v : ℝ) L) +
            vecNorm (popARProj ψ (v : ℝ) L) := vecNorm_add_le _ _
      _ ≤ 1 + 1 := add_le_add hφhat_diff hφL_norm
      _ ≤ R_cut := by linarith
  exact ⟨hfrob, hscore, hinnov, ⟨hGhat_floor, hφhat_norm⟩⟩

lemma ingWei_concentration_package {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {c ε R_cut : ℝ} (hc : 0 < c) (hε : 0 < ε) (hR : 2 ≤ R_cut) :
    ∃ ρ : ℝ, rbar < ρ ∧ ρ < 1 ∧
      ∀ᶠ T : ℕ in atTop,
        let C_M := 6 / Real.log (1 / ρ)
        let xE := exactFilter ψ e
        let L := ingWeiLag c T
        P.real {ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ ≤ (T : ℝ) ^ (-4 : ℝ) ∧
        ∀ ω, hiEvent ψ e (v : ℝ) C_M c ε T ω →
          frobNorm (sampleGram xE c ε T ω - popGram ψ (v : ℝ) L) ≤ (L : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ) ∧
          vecNorm (sampleScore xE c ε T ω - popScore ψ (v : ℝ) L) ≤
            Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ) ∧
          vecNorm (innovScore xE e c ε T ω) ≤ Real.sqrt L * (T : ℝ) ^ (-3 / 8 : ℝ) ∧
          ingWeiGoodEvent xE c ε R_cut (v : ℝ) T ω := by
  obtain ⟨ρ, hrbar_ρ, hρ1, hψb⟩ :=
    ingWei_causalInverse_decay hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay
  have hρ0 : 0 < ρ := hrbar0.trans hrbar_ρ
  have hlogρ_pos : 0 < Real.log (1 / ρ) := Real.log_pos (one_lt_one_div hρ0 hρ1)
  let C_M : ℝ := 6 / Real.log (1 / ρ)
  have hCM : 0 < C_M := div_pos (by norm_num) hlogρ_pos
  have hψ_summ : Summable (fun k => |ψ k|) := by
    refine (summable_geometric_of_lt_one hρ0.le hρ1).of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun k => by rw [abs_of_nonneg (hψb k).1]; exact (hψb k).2)
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  let Cψ : ℝ := (1 - ρ ^ 2)⁻¹
  have hCψ_pos : 0 < Cψ := inv_pos.mpr (by linarith)
  let C0 : ℝ := max (v : ℝ) ((v : ℝ) * Cψ)
  have hC0 : 0 < C0 := lt_of_lt_of_le (mul_pos hv hCψ_pos) (le_max_right _ _)
  have ht_exp_gram := tendsto_exp_block_poly hc hε hC0 hCM 6
  have ht_rpow_neg38 : Tendsto (fun T : ℕ => (T : ℝ) ^ (-3 / 8 : ℝ)) atTop (𝓝 0) := by
    simpa [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp tendsto_natCast_atTop_atTop
  have ht_rpow_neg98 : Tendsto (fun T : ℕ => (T : ℝ) ^ (-9 / 8 : ℝ)) atTop (𝓝 0) := by
    simpa [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 8)).comp tendsto_natCast_atTop_atTop
  have ht_L_rpow : Tendsto (fun T : ℕ => (ingWeiLag c T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ))
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun T : ℕ => 2 * c * (T : ℝ) ^ (-1 / 8 : ℝ)) atTop (𝓝 0) := by
      simpa [neg_div] using tendsto_const_nhds.mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (eventually_ge_atTop 1 |>.mono fun _ _ => by positivity) ?_
    filter_upwards [ingWeiLag_le_mul_log hc, log_le_rpow_eventually (r := 1 / 4) (by norm_num),
      eventually_ge_atTop 1] with T hL hlog hT1
    have hTpos : (0 : ℝ) < T := by positivity
    calc (ingWeiLag c T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)
        ≤ (2 * c * Real.log T) * (T : ℝ) ^ (-3 / 8 : ℝ) := by gcongr
      _ ≤ (2 * c * (T : ℝ) ^ (1 / 4 : ℝ)) * (T : ℝ) ^ (-3 / 8 : ℝ) := by gcongr
      _ = 2 * c * ((T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) := by ring
      _ = 2 * c * (T : ℝ) ^ (-1 / 8 : ℝ) := by
          rw [← Real.rpow_add hTpos]; congr 2; norm_num
  have ht_rbarL : Tendsto (fun T : ℕ =>
      2 * Real.sqrt ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * ingWeiLag c T)))
      atTop (𝓝 0) := by
    have hL_nat : Tendsto (fun T : ℕ => ingWeiLag c T) atTop atTop :=
      tendsto_atTop.mpr fun N =>
        (tendsto_ingWeiLag_atTop hc).eventually_ge_atTop (N : ℝ) |>.mono fun _ h =>
          Nat.cast_le.mp h
    have hr2_t : Tendsto (fun T : ℕ => rbar ^ (2 * ingWeiLag c T)) atTop (𝓝 0) := by
      have hr_pow := tendsto_pow_atTop_nhds_zero_of_lt_one (by nlinarith : 0 ≤ rbar ^ 2)
        (by nlinarith : rbar ^ 2 < 1)
      have h_eq : (fun T : ℕ => rbar ^ (2 * ingWeiLag c T)) =
          fun T : ℕ => (rbar ^ 2) ^ ingWeiLag c T := by
        ext T; ring
      rw [h_eq]
      exact hr_pow.comp hL_nat
    have hsqrt : Tendsto (fun T : ℕ =>
        Real.sqrt ((A / (1 - rbar)) ^ 2 * Cψ * rbar ^ (2 * ingWeiLag c T))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hr2_t).sqrt
    simpa [Cψ] using tendsto_const_nhds.mul hsqrt
  let K_M : ℝ := ((v : ℝ) * Cψ) ^ 6 * gaussStdMoment 12
  let K_e : ℝ := (v : ℝ) ^ 6 * gaussStdMoment 12
  let K_r : ℝ := (v : ℝ) * Cψ * gaussStdMoment 2
  have ht_markov : Tendsto (fun T : ℕ => (T : ℝ) ^ 4 *
      (3 * (T : ℝ) * (K_M * (T : ℝ) ^ (-6 : ℝ) + K_e * (T : ℝ) ^ (-6 : ℝ) +
        K_r * (T : ℝ) ^ (-8 : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℕ =>
        3 * (K_M + K_e) * (T : ℝ) ^ (-1 : ℝ) + 3 * K_r * (T : ℝ) ^ (-3 : ℝ)) atTop (𝓝 0) := by
      have ht1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_natCast_atTop_atTop
      have ht3 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp tendsto_natCast_atTop_atTop
      simpa [neg_div] using (tendsto_const_nhds.mul ht1).add (tendsto_const_nhds.mul ht3)
    refine Tendsto.congr' ?_ h1
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < T := by positivity
    have hT4_eq : (T : ℝ) ^ (4 : ℕ) = (T : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast T 4).symm
    have h51 : (T : ℝ) ^ (4 : ℕ) * (T : ℝ) * (T : ℝ) ^ (-6 : ℝ) = (T : ℝ) ^ (-1 : ℝ) := by
      rw [hT4_eq]
      conv_lhs => lhs; rhs; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
      congr 1; norm_num
    have h53 : (T : ℝ) ^ (4 : ℕ) * (T : ℝ) * (T : ℝ) ^ (-8 : ℝ) = (T : ℝ) ^ (-3 : ℝ) := by
      rw [hT4_eq]
      conv_lhs => lhs; rhs; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
      congr 1; norm_num
    symm
    calc (T : ℝ) ^ 4 * (3 * (T : ℝ) *
          (K_M * (T : ℝ) ^ (-6 : ℝ) + K_e * (T : ℝ) ^ (-6 : ℝ) + K_r * (T : ℝ) ^ (-8 : ℝ)))
        = 3 * (K_M + K_e) * ((T : ℝ) ^ (4 : ℕ) * (T : ℝ) * (T : ℝ) ^ (-6 : ℝ)) +
            3 * K_r * ((T : ℝ) ^ (4 : ℕ) * (T : ℝ) * (T : ℝ) ^ (-8 : ℝ)) := by ring
      _ = 3 * (K_M + K_e) * (T : ℝ) ^ (-1 : ℝ) + 3 * K_r * (T : ℝ) ^ (-3 : ℝ) := by
          rw [h51, h53]
  have h_LM_small : ∀ᶠ T : ℕ in atTop,
      ingWeiLag c T + Nat.ceil (C_M * Real.log T) + 1 ≤ ingWeiSampleSize ε T ∧
        ingWeiLag c T ≤ T := by
    have hlog4 := log_le_rpow_eventually (r := 1 / 4) (by norm_num)
    have ht14 : Tendsto (fun T : ℕ => (2 * c + 2 * C_M + 1) * (T : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ))
        atTop (𝓝 0) := by
      have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * c + 2 * C_M + 1)
      refine Tendsto.congr' ?_ (by simpa [neg_div, Function.comp_def] using ht)
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hTpos : (0 : ℝ) < T := by positivity
      have hdiv : (T : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) = (T : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hTpos]
        congr 1; norm_num
      rw [mul_div_assoc, hdiv]
    have ht_log1 : ∀ᶠ T : ℕ in atTop, 1 ≤ Real.log T :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
    filter_upwards [ingWeiLag_le_mul_log hc, ingWeiLag_le_mul_log hCM, hlog4,
      ingWeiSampleSize_ge_half hε, ht_log1,
      ht14.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with T hL hM hlog hN hlog1 hfrac hT1
    have hTpos : (0 : ℝ) < T := by positivity
    have hbound_real : ((ingWeiLag c T + Nat.ceil (C_M * Real.log T) + 1 : ℕ) : ℝ) ≤
        (2 * c + 2 * C_M + 1) * (T : ℝ) ^ (1 / 4 : ℝ) := by
      push_cast
      have : (Nat.ceil (C_M * Real.log T) : ℝ) ≤ 2 * C_M * Real.log T := hM
      calc (ingWeiLag c T : ℝ) + (Nat.ceil (C_M * Real.log T) : ℝ) + 1
          ≤ 2 * c * Real.log T + 2 * C_M * Real.log T + 1 * Real.log T := by linarith
        _ = (2 * c + 2 * C_M + 1) * Real.log T := by ring
        _ ≤ (2 * c + 2 * C_M + 1) * (T : ℝ) ^ (1 / 4 : ℝ) := by gcongr
    rw [div_lt_iff₀ hTpos] at hfrac
    have hnat1 : ((ingWeiLag c T + Nat.ceil (C_M * Real.log T) + 1 : ℕ) : ℝ) ≤
        ((ingWeiSampleSize ε T : ℕ) : ℝ) := by linarith
    have hnat2 : (ingWeiLag c T : ℝ) ≤ (T : ℝ) := by
      have : (ingWeiLag c T : ℝ) ≤ ((ingWeiLag c T + Nat.ceil (C_M * Real.log T) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      linarith
    exact ⟨by exact_mod_cast hnat1, by exact_mod_cast hnat2⟩
  have h_pt_small : ∀ᶠ T : ℕ in atTop,
      2 * (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-2 : ℝ) + ((T : ℝ) ^ (-2 : ℝ)) ^ 2 ≤
        (T : ℝ) ^ (-3 / 8 : ℝ) / 4 ∧
      2 * (v : ℝ) * Cψ * (T : ℝ) ^ (-6 : ℝ) ≤ (T : ℝ) ^ (-3 / 8 : ℝ) / 4 := by
    have ht1 : Tendsto (fun T : ℕ => 3 * (T : ℝ) ^ (-9 / 8 : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul ht_rpow_neg98
    have ht2 : Tendsto (fun T : ℕ => 2 * (v : ℝ) * Cψ * (T : ℝ) ^ (-45 / 8 : ℝ)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 45 / 8)).comp
        tendsto_natCast_atTop_atTop
      simpa [neg_div, Function.comp_def] using tendsto_const_nhds.mul h
    filter_upwards [ht1.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      ht2.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      eventually_ge_atTop 2] with T h1 h2 hT2
    have hTpos : (0 : ℝ) < T := by positivity
    have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    have hrem : 2 * (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-2 : ℝ) + ((T : ℝ) ^ (-2 : ℝ)) ^ 2 ≤
        3 * (T : ℝ) ^ (-3 / 2 : ℝ) := by
      have hA_eq : (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-2 : ℝ) = (T : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_add hTpos]; congr 1; norm_num
      have hB_le : ((T : ℝ) ^ (-2 : ℝ)) ^ 2 ≤ (T : ℝ) ^ (-3 / 2 : ℝ) := by
        have hsq : ((T : ℝ) ^ (-2 : ℝ)) ^ (2 : ℕ) = (T : ℝ) ^ ((-2 : ℝ) * (2 : ℕ)) :=
          (Real.rpow_mul_natCast hTpos.le (-2) 2).symm
        rw [hsq]
        exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
      linarith
    have h32 : (T : ℝ) ^ (-3 / 2 : ℝ) = (T : ℝ) ^ (-9 / 8 : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ) := by
      rw [← Real.rpow_add hTpos]; congr 1; norm_num
    have h6 : (T : ℝ) ^ (-6 : ℝ) = (T : ℝ) ^ (-45 / 8 : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ) := by
      rw [← Real.rpow_add hTpos]; congr 1; norm_num
    refine ⟨?_, ?_⟩
    · calc 2 * (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (-2 : ℝ) + ((T : ℝ) ^ (-2 : ℝ)) ^ 2
          ≤ 3 * ((T : ℝ) ^ (-9 / 8 : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) := by rwa [← h32]
        _ = (3 * (T : ℝ) ^ (-9 / 8 : ℝ)) * (T : ℝ) ^ (-3 / 8 : ℝ) := by ring
        _ ≤ (1 / 4 : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hTpos.le _)
        _ = (T : ℝ) ^ (-3 / 8 : ℝ) / 4 := by ring
    · calc 2 * (v : ℝ) * Cψ * (T : ℝ) ^ (-6 : ℝ)
          = (2 * (v : ℝ) * Cψ * (T : ℝ) ^ (-45 / 8 : ℝ)) * (T : ℝ) ^ (-3 / 8 : ℝ) := by
            rw [h6]; ring
        _ ≤ (1 / 4 : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hTpos.le _)
        _ = (T : ℝ) ^ (-3 / 8 : ℝ) / 4 := by ring
  have h_prob_ev : ∀ᶠ T : ℕ in atTop,
      (T : ℝ) ^ 4 * (3 * (T : ℝ) * (K_M * (T : ℝ) ^ (-6 : ℝ) + K_e * (T : ℝ) ^ (-6 : ℝ) +
          K_r * (T : ℝ) ^ (-8 : ℝ))) ≤ 1 / 2 ∧
        3 * ((ingWeiLag c T : ℝ) ^ 2 + 2 * (ingWeiLag c T : ℝ)) * (T : ℝ) ^ 4 *
          (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ) *
            Real.exp (-min (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) ^ 2 / (64 * C0 ^ 2))
              (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) / (16 * C0)) *
              (((ingWeiSampleSize ε T : ℕ) : ℝ) /
                (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ))))) ≤
          1 / 2 := by
    have hch_prod : Tendsto (fun T : ℕ =>
        3 * ((ingWeiLag c T : ℝ) ^ 2 + 2 * (ingWeiLag c T : ℝ)) * (T : ℝ) ^ 4 *
          (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ) *
            Real.exp (-min (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) ^ 2 / (64 * C0 ^ 2))
              (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) / (16 * C0)) *
              (((ingWeiSampleSize ε T : ℕ) : ℝ) /
                (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ))))))
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun T : ℕ =>
          9 * ((T : ℝ) ^ 6 *
            (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ) *
              Real.exp (-min (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) ^ 2 / (64 * C0 ^ 2))
                (((T : ℝ) ^ (-3 / 8 : ℝ) / 4) / (16 * C0)) *
                (((ingWeiSampleSize ε T : ℕ) : ℝ) /
                  (2 * (((ingWeiLag c T + Nat.ceil (C_M * Real.log T)) + 1 : ℕ) : ℝ)))))))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (9 : ℝ))).mul ht_exp_gram
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
      · filter_upwards with T; positivity
      · filter_upwards [h_LM_small, eventually_ge_atTop 1] with T hLM hT1
        have hL_le_T : (ingWeiLag c T : ℝ) ≤ T := by exact_mod_cast hLM.2
        have hT1_r : (1 : ℝ) ≤ T := by exact_mod_cast hT1
        have hpoly : (ingWeiLag c T : ℝ) ^ 2 + 2 * (ingWeiLag c T : ℝ) ≤ 3 * (T : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (T : ℝ)]
        calc 3 * ((ingWeiLag c T : ℝ) ^ 2 + 2 * (ingWeiLag c T : ℝ)) * (T : ℝ) ^ 4 * _
            ≤ 3 * (3 * (T : ℝ) ^ 2) * (T : ℝ) ^ 4 * _ := by gcongr
          _ = 9 * ((T : ℝ) ^ 6 * _) := by ring
    exact (ht_markov.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (hch_prod.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hgood_norms : ∀ᶠ T : ℕ in atTop,
      (ingWeiLag c T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ) ≤ (v : ℝ) / 8 ∧
      (1 - m) + 2 * Real.sqrt ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * ingWeiLag c T)) ≤ 1 ∧
      (8 / (v : ℝ)) * Real.sqrt (ingWeiLag c T) * (T : ℝ) ^ (-3 / 8 : ℝ) +
        (8 / (v : ℝ)) * ((ingWeiLag c T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) * 1 ≤ 1 := by
    have h1 := ht_L_rpow.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < (v : ℝ) / 8))
    have h2 : ∀ᶠ T : ℕ in atTop,
        2 * Real.sqrt ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * ingWeiLag c T)) ≤ m :=
      ht_rbarL.eventually (Iic_mem_nhds hm)
    have h3 : Tendsto (fun T : ℕ =>
        (8 / (v : ℝ)) * Real.sqrt (ingWeiLag c T) * (T : ℝ) ^ (-3 / 8 : ℝ) +
          (8 / (v : ℝ)) * ((ingWeiLag c T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) * 1) atTop (𝓝 0) := by
      have hs : Tendsto (fun T : ℕ => (8 / (v : ℝ)) * ((ingWeiLag c T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 8 / (v : ℝ))).mul ht_L_rpow
      have hsq_le : ∀ᶠ T : ℕ in atTop,
          (8 / (v : ℝ)) * Real.sqrt (ingWeiLag c T) * (T : ℝ) ^ (-3 / 8 : ℝ) ≤
            (8 / (v : ℝ)) * ((ingWeiLag c T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) := by
        filter_upwards [ingWeiLag_ge_one hc] with T hL1
        have hL1r : (1 : ℝ) ≤ ingWeiLag c T := by exact_mod_cast hL1
        have hsqrtL : Real.sqrt (ingWeiLag c T) ≤ ingWeiLag c T := by
          calc Real.sqrt (ingWeiLag c T) ≤ Real.sqrt ((ingWeiLag c T : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith)
            _ = ingWeiLag c T := Real.sqrt_sq (by linarith)
        calc (8 / (v : ℝ)) * Real.sqrt (ingWeiLag c T) * (T : ℝ) ^ (-3 / 8 : ℝ)
            ≤ (8 / (v : ℝ)) * (ingWeiLag c T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ) := by gcongr
          _ = (8 / (v : ℝ)) * ((ingWeiLag c T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) := by ring
      have hleft : Tendsto (fun T : ℕ =>
          (8 / (v : ℝ)) * Real.sqrt (ingWeiLag c T) * (T : ℝ) ^ (-3 / 8 : ℝ)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
          (eventually_ge_atTop 1 |>.mono fun _ _ => by positivity) hsq_le
      simpa using hleft.add (hs.mul (tendsto_const_nhds (x := (1 : ℝ))))
    filter_upwards [h1, h2, h3.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with T ht1 ht2 ht3
    exact ⟨ht1, by linarith, ht3⟩
  refine ⟨ρ, hrbar_ρ, hρ1, ?_⟩
  filter_upwards [h_LM_small, h_pt_small, h_prob_ev, hgood_norms, eventually_ge_atTop 2]
    with T hLM hpt hprob hgn hT2
  dsimp only
  refine ⟨hiEvent_prob_tail_fixed he_meas he_indep hv he_law hρ0 hρ1 hψb hψ_summ T hT2
      hLM hpt hprob, fun ω hω => ?_⟩
  exact hiEvent_implies_good_fixed he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum
    hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hR T hgn ω hω

/-- **Ing & Wei (2005) good-event probability tail**: the screened common-row OLS event
`ingWeiGoodEvent x c ε R_cut v T` holds with probability at least `1 - T⁻⁴` eventually. -/
theorem ingWei_goodEvent_prob_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {x : ℤ → Ω → ℝ} (hx_eq : ∀ t, x t =ᵐ[P] exactFilter ψ e t)
    {c ε R_cut : ℝ} (hc : 0 < c) (hε : 0 < ε) (hR : 2 ≤ R_cut) :
    ∀ᶠ T : ℕ in atTop,
      1 - (T : ℝ) ^ (-4 : ℝ) ≤ P.real {ω | ingWeiGoodEvent x c ε R_cut (v : ℝ) T ω} := by
  obtain ⟨ρ, _, _, hev⟩ := ingWei_concentration_package he_meas he_indep hv he_law
    hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay hc hε hR
  filter_upwards [hev] with T ⟨hP_bad, hhi⟩
  have hcongr : P.real {ω | ingWeiGoodEvent x c ε R_cut (v : ℝ) T ω} =
      P.real {ω | ingWeiGoodEvent (exactFilter ψ e) c ε R_cut (v : ℝ) T ω} := by
    refine measureReal_congr ?_
    filter_upwards [ingWeiGoodEvent_ae_congr hx_eq c ε R_cut (v : ℝ) T] with ω hω
    exact propext hω.1
  rw [hcongr]
  have hsub : {ω | ingWeiGoodEvent (exactFilter ψ e) c ε R_cut (v : ℝ) T ω}ᶜ ⊆
      {ω | hiEvent ψ e (v : ℝ) (6 / Real.log (1 / ρ)) c ε T ω}ᶜ :=
    Set.compl_subset_compl.mpr fun ω hω => (hhi ω hω).2.2.2
  have hmeas_good : MeasurableSet {ω | ingWeiGoodEvent (exactFilter ψ e) c ε R_cut (v : ℝ) T ω} :=
    measurableSet_ingWeiGoodEvent (measurable_exactFilter ψ he_meas) c ε R_cut (v : ℝ) T
  have hcompl_eq : P.real {ω | ingWeiGoodEvent (exactFilter ψ e) c ε R_cut (v : ℝ) T ω}ᶜ =
      1 - P.real {ω | ingWeiGoodEvent (exactFilter ψ e) c ε R_cut (v : ℝ) T ω} := by
    rw [measureReal_compl hmeas_good, probReal_univ]
  have hle : 1 - P.real {ω | ingWeiGoodEvent (exactFilter ψ e) c ε R_cut (v : ℝ) T ω} ≤
      (T : ℝ) ^ (-4 : ℝ) :=
    hcompl_eq ▸ (measureReal_mono hsub).trans hP_bad
  linarith

private lemma tendsto_sq_add_of_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {scale : ℕ → ℝ} (hscale_nn : ∀ᶠ T in atTop, 0 ≤ scale T)
    {f g : ℕ → Ω → ℝ} (hf : ∀ᶠ T in atTop, MemLp (f T) 2 P)
    (hg : ∀ᶠ T in atTop, MemLp (g T) 2 P) {L0 : ℝ} (hL0 : 0 ≤ L0)
    (hf_tend : Tendsto (fun T : ℕ => scale T * ∫ ω, f T ω ^ 2 ∂P) atTop (𝓝 L0))
    (hg_tend : Tendsto (fun T : ℕ => scale T * ∫ ω, g T ω ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ => scale T * ∫ ω, (f T ω + g T ω) ^ 2 ∂P) atTop (𝓝 L0) := by
  have hdiff_tend : Tendsto (fun T : ℕ =>
      2 * Real.sqrt (scale T * ∫ ω, f T ω ^ 2 ∂P) * Real.sqrt (scale T * ∫ ω, g T ω ^ 2 ∂P) +
        scale T * ∫ ω, g T ω ^ 2 ∂P) atTop (𝓝 0) := by
    simpa [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hf_tend.sqrt).mul hg_tend.sqrt |>.add hg_tend
  have hsub : Tendsto (fun T : ℕ =>
      scale T * ∫ ω, (f T ω + g T ω) ^ 2 ∂P - scale T * ∫ ω, f T ω ^ 2 ∂P) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff_tend
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [hscale_nn, hf, hg] with T hs hft hgt
    rw [Real.norm_eq_abs, ← mul_sub]
    have hsplit_int : ∫ ω, (f T ω + g T ω) ^ 2 ∂P - ∫ ω, f T ω ^ 2 ∂P =
        2 * ∫ ω, f T ω * g T ω ∂P + ∫ ω, g T ω ^ 2 ∂P := by
      have hf2 : Integrable (fun ω => f T ω ^ 2) P := integrable_pow_of_memLp hft
      have hg2 : Integrable (fun ω => g T ω ^ 2) P := integrable_pow_of_memLp hgt
      have hfg : Integrable (fun ω => f T ω * g T ω) P := hft.integrable_mul hgt
      have hfg2 : Integrable (fun ω => (f T ω + g T ω) ^ 2) P :=
        integrable_pow_of_memLp (hft.add hgt)
      have heq : (fun ω => (f T ω + g T ω) ^ 2 - f T ω ^ 2) =
          fun ω => 2 * (f T ω * g T ω) + g T ω ^ 2 := funext fun ω => by ring
      rw [← integral_sub hfg2 hf2, heq, integral_add (hfg.const_mul 2) hg2, integral_const_mul]
    have hCS : |∫ ω, f T ω * g T ω ∂P| ≤
        Real.sqrt (∫ ω, f T ω ^ 2 ∂P) * Real.sqrt (∫ ω, g T ω ^ 2 ∂P) := by
      have h22 : Real.HolderConjugate 2 2 := by
        have h := Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 2)
        rwa [show (Real.conjExponent 2 : ℝ) = 2 by rw [Real.conjExponent]; norm_num] at h
      have h1 : |∫ ω, f T ω * g T ω ∂P| ≤ ∫ ω, |f T ω| * |g T ω| ∂P :=
        abs_integral_le_integral_abs.trans_eq
          (integral_congr_ae (ae_of_all _ fun ω => abs_mul _ _))
      have hmf : MemLp (fun ω => |f T ω|) (ENNReal.ofReal 2) P := by
        rw [ENNReal.ofReal_ofNat]; change MemLp |f T| 2 P; exact hft.abs
      have hmg : MemLp (fun ω => |g T ω|) (ENNReal.ofReal 2) P := by
        rw [ENNReal.ofReal_ofNat]; change MemLp |g T| 2 P; exact hgt.abs
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg h22
        (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _) hmf hmg
      have hf2 : (∫ ω, |f T ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt (∫ ω, f T ω ^ 2 ∂P) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [Real.rpow_two, sq_abs])
      have hg2 : (∫ ω, |g T ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt (∫ ω, g T ω ^ 2 ∂P) := by
        rw [Real.sqrt_eq_rpow]; congr 1
        exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [Real.rpow_two, sq_abs])
      rw [hf2, hg2] at hcs
      exact h1.trans hcs
    rw [abs_mul, abs_of_nonneg hs, hsplit_int]
    have htri : |2 * ∫ ω, f T ω * g T ω ∂P + ∫ ω, g T ω ^ 2 ∂P| ≤
        2 * (Real.sqrt (∫ ω, f T ω ^ 2 ∂P) * Real.sqrt (∫ ω, g T ω ^ 2 ∂P)) +
          ∫ ω, g T ω ^ 2 ∂P := by
      have hg0 : 0 ≤ ∫ ω, g T ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg (g T ω)
      calc |2 * ∫ ω, f T ω * g T ω ∂P + ∫ ω, g T ω ^ 2 ∂P|
          ≤ |2 * ∫ ω, f T ω * g T ω ∂P| + |∫ ω, g T ω ^ 2 ∂P| := abs_add_le _ _
        _ = 2 * |∫ ω, f T ω * g T ω ∂P| + ∫ ω, g T ω ^ 2 ∂P := by
            rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg hg0]
        _ ≤ 2 * (Real.sqrt (∫ ω, f T ω ^ 2 ∂P) * Real.sqrt (∫ ω, g T ω ^ 2 ∂P)) +
              ∫ ω, g T ω ^ 2 ∂P := by gcongr
    calc scale T * |2 * ∫ ω, f T ω * g T ω ∂P + ∫ ω, g T ω ^ 2 ∂P|
        ≤ scale T * (2 * (Real.sqrt (∫ ω, f T ω ^ 2 ∂P) * Real.sqrt (∫ ω, g T ω ^ 2 ∂P)) +
            ∫ ω, g T ω ^ 2 ∂P) := mul_le_mul_of_nonneg_left htri hs
      _ = 2 * ((Real.sqrt (scale T) * Real.sqrt (∫ ω, f T ω ^ 2 ∂P)) *
            (Real.sqrt (scale T) * Real.sqrt (∫ ω, g T ω ^ 2 ∂P))) +
            scale T * ∫ ω, g T ω ^ 2 ∂P := by
          have hsq : Real.sqrt (scale T) * Real.sqrt (scale T) = scale T :=
            Real.mul_self_sqrt hs
          have hrw : 2 * ((Real.sqrt (scale T) * Real.sqrt (∫ ω, f T ω ^ 2 ∂P)) *
                (Real.sqrt (scale T) * Real.sqrt (∫ ω, g T ω ^ 2 ∂P))) +
                scale T * ∫ ω, g T ω ^ 2 ∂P =
              2 * ((Real.sqrt (scale T) * Real.sqrt (scale T)) *
                Real.sqrt (∫ ω, f T ω ^ 2 ∂P) * Real.sqrt (∫ ω, g T ω ^ 2 ∂P)) +
                scale T * ∫ ω, g T ω ^ 2 ∂P := by ring
          rw [hrw, hsq]; ring
      _ = 2 * Real.sqrt (scale T * ∫ ω, f T ω ^ 2 ∂P) * Real.sqrt (scale T * ∫ ω, g T ω ^ 2 ∂P) +
            scale T * ∫ ω, g T ω ^ 2 ∂P := by
          rw [← Real.sqrt_mul hs _, ← Real.sqrt_mul hs _, mul_assoc 2 _ _]
  have _ := hL0
  simpa using hsub.add hf_tend

private lemma exactFilter_moment_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {ψ : ℕ → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|)) :
    let Cψ := (1 - ρ ^ 2)⁻¹
    (∀ (k : ℕ) (u : ℤ), ∫ ω, exactFilter ψ e u ω ^ (2 * k) ∂P ≤
      ((v : ℝ) * Cψ) ^ k * gaussStdMoment (2 * k)) ∧
    (∀ (M k : ℕ) (u : ℤ), ∫ ω, (exactFilter ψ e u ω - truncFilter ψ e M u ω) ^ (2 * k) ∂P ≤
      ((v : ℝ) * Cψ * ρ ^ (2 * M)) ^ k * gaussStdMoment (2 * k)) ∧
    (∀ (M : ℕ) (u1 u2 : ℤ),
      |∫ ω, exactFilter ψ e u1 ω * exactFilter ψ e u2 ω ∂P -
        ∫ ω, truncFilter ψ e M u1 ω * truncFilter ψ e M u2 ω ∂P| ≤
        2 * (v : ℝ) * Cψ * ρ ^ M) := by
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  let Cψ : ℝ := (1 - ρ ^ 2)⁻¹
  have hCψ_pos : 0 < Cψ := inv_pos.mpr (by linarith)
  have hψ_sq_sum_le : ∀ M : ℕ, ∑ k ∈ Finset.range M, ψ k ^ 2 ≤ Cψ := by
    intro M
    calc ∑ k ∈ Finset.range M, ψ k ^ 2
        ≤ ∑ k ∈ Finset.range M, (ρ ^ 2) ^ k := Finset.sum_le_sum fun k _ => by
          calc ψ k ^ 2 ≤ (ρ ^ k) ^ 2 := pow_le_pow_left₀ (hψb k).1 (hψb k).2 2
            _ = (ρ ^ 2) ^ k := by ring
      _ ≤ ∑' k : ℕ, (ρ ^ 2) ^ k :=
          (summable_geometric_of_lt_one (sq_nonneg ρ) hρ2).sum_le_tsum _ fun _ _ => pow_nonneg (sq_nonneg _) _
      _ = Cψ := tsum_geometric_of_lt_one (sq_nonneg ρ) hρ2
  have hr_tail_sum : ∀ M : ℕ, ∑' k : ℕ, (if M ≤ k then ψ k else 0) ^ 2 ≤ Cψ * ρ ^ (2 * M) := by
    intro M
    let g : ℕ → ℝ := fun k => (if M ≤ k then ψ k else 0) ^ 2
    have hg_le : ∀ k : ℕ, g k ≤ if M ≤ k then (ρ ^ 2) ^ k else 0 := fun k => by
      by_cases hk : M ≤ k
      · simp only [g, hk, ↓reduceIte]
        calc ψ k ^ 2 ≤ (ρ ^ k) ^ 2 := pow_le_pow_left₀ (hψb k).1 (hψb k).2 2
          _ = (ρ ^ 2) ^ k := by ring
      · simp [g, hk]
    have hg_summ : Summable g :=
      (summable_geometric_of_lt_one (sq_nonneg ρ) hρ2).of_nonneg_of_le (fun _ => sq_nonneg _)
        fun k => (hg_le k).trans (by split_ifs <;> [exact le_rfl; exact pow_nonneg (sq_nonneg _) _])
    rw [← hg_summ.sum_add_tsum_nat_add M]
    have hz : ∑ k ∈ Finset.range M, g k = 0 := Finset.sum_eq_zero fun k hk => by
      have hnot : ¬ M ≤ k := not_le.mpr (Finset.mem_range.mp hk); simp [g, hnot]
    rw [hz, zero_add]
    have hg_shift : ∀ k : ℕ, g (k + M) ≤ ρ ^ (2 * M) * (ρ ^ 2) ^ k := fun k => by
      calc g (k + M) ≤ (ρ ^ 2) ^ (k + M) := by
            have := hg_le (k + M); simpa [Nat.le_add_left M k] using this
        _ = ρ ^ (2 * M) * (ρ ^ 2) ^ k := by ring
    calc ∑' k : ℕ, g (k + M)
        ≤ ∑' k : ℕ, ρ ^ (2 * M) * (ρ ^ 2) ^ k :=
          ((summable_nat_add_iff M).mpr hg_summ).tsum_le_tsum hg_shift
            ((summable_geometric_of_lt_one (sq_nonneg ρ) hρ2).mul_left _)
      _ = Cψ * ρ ^ (2 * M) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg ρ) hρ2]; ring
  have h1 : ∀ (k : ℕ) (u : ℤ), ∫ ω, exactFilter ψ e u ω ^ (2 * k) ∂P ≤
      ((v : ℝ) * Cψ) ^ k * gaussStdMoment (2 * k) := by
    intro k u
    have hinfo := exactFilter_memLp_two_and_hasLaw he_meas he_indep he_law hψ_summ u
    rw [integral_hasLaw_gaussianReal_even hinfo.2.2.2 k]
    have hψ_sq : ∑' n, ψ n ^ 2 ≤ Cψ := by
      have hsumm_sq : Summable (fun n => ψ n ^ 2) := hinfo.2.1
      have hgeom := summable_geometric_of_lt_one (sq_nonneg ρ) hρ2
      exact (hsumm_sq.tsum_le_tsum (fun n => by
        calc ψ n ^ 2 ≤ (ρ ^ n) ^ 2 := pow_le_pow_left₀ (hψb n).1 (hψb n).2 2
          _ = (ρ ^ 2) ^ n := by ring) hgeom).trans_eq
        (tsum_geometric_of_lt_one (sq_nonneg ρ) hρ2)
    refine mul_le_mul_of_nonneg_right ?_ (gaussStdMoment_even_nonneg k)
    exact pow_le_pow_left₀ (mul_nonneg v.2 (tsum_nonneg fun _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_left hψ_sq v.2) k
  have h2 : ∀ (M k : ℕ) (u : ℤ), ∫ ω, (exactFilter ψ e u ω - truncFilter ψ e M u ω) ^ (2 * k) ∂P ≤
      ((v : ℝ) * Cψ * ρ ^ (2 * M)) ^ k * gaussStdMoment (2 * k) := by
    intro M k u
    let ρ_tail : ℕ → ℝ := fun n => if M ≤ n then ψ n else 0
    have hρ_summ : Summable (fun n => |ρ_tail n|) :=
      hψ_summ.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => by by_cases hn : M ≤ n <;> simp [ρ_tail, hn]
    have hinfo := exactFilter_memLp_two_and_hasLaw he_meas he_indep he_law hρ_summ u
    let χ : ℕ → ℝ := fun n => if n < M then ψ n else 0
    have hχ_summ : Summable (fun n => |χ n|) :=
      hψ_summ.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => by by_cases hn : n < M <;> simp [χ, hn]
    have hxM_eq : truncFilter ψ e M u =ᵐ[P] exactFilter χ e u := by
      filter_upwards [exactFilter_ae_eq_tsum he_meas he_law hχ_summ u] with ω hω
      rw [hω]; dsimp [truncFilter]
      rw [tsum_eq_sum (s := Finset.range M) fun n hn => by
        by_cases h : n < M
        · exact absurd (Finset.mem_range.mpr h) hn
        · simp [χ, h]]
      exact Finset.sum_congr rfl fun n hn => by simp [χ, Finset.mem_range.mp hn]
    have hrM_ae : (fun ω => exactFilter ψ e u ω - truncFilter ψ e M u ω) =ᵐ[P]
        exactFilter ρ_tail e u := by
      filter_upwards [hxM_eq, exactFilter_sub_ae he_meas he_law hψ_summ hχ_summ u] with ω h1 h2
      rw [h1]; refine h2.trans ?_; congr 1; ext n
      by_cases hn : n < M
      · simp [χ, ρ_tail, hn, show ¬ M ≤ n by omega]
      · simp [χ, ρ_tail, hn, show M ≤ n by omega]
    have heq_int : ∫ ω, (exactFilter ψ e u ω - truncFilter ψ e M u ω) ^ (2 * k) ∂P =
        ∫ ω, exactFilter ρ_tail e u ω ^ (2 * k) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hrM_ae] with ω hω
      rw [hω]
    rw [heq_int, integral_hasLaw_gaussianReal_even hinfo.2.2.2 k]
    refine mul_le_mul_of_nonneg_right ?_ (gaussStdMoment_even_nonneg k)
    have hvar : (v : ℝ) * ∑' n, ρ_tail n ^ 2 ≤ (v : ℝ) * Cψ * ρ ^ (2 * M) := by
      calc (v : ℝ) * ∑' n, ρ_tail n ^ 2 ≤ (v : ℝ) * (Cψ * ρ ^ (2 * M)) :=
            mul_le_mul_of_nonneg_left (hr_tail_sum M) v.2
        _ = (v : ℝ) * Cψ * ρ ^ (2 * M) := by ring
    exact pow_le_pow_left₀ (mul_nonneg v.2 (tsum_nonneg fun _ => sq_nonneg _)) hvar k
  refine ⟨h1, h2, fun M u1 u2 => ?_⟩
  have hxE_mem : ∀ u, MemLp (exactFilter ψ e u) 2 P :=
    fun u => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ u 2
  have hxM_mem : ∀ u, MemLp (truncFilter ψ e M u) 2 P := fun u =>
    memLp_finsetSum _ fun n _ => (memLp_pow_of_hasLaw_gaussianReal (he_law _) 2).const_mul _
  have hr_mem : ∀ u, MemLp (fun ω => exactFilter ψ e u ω - truncFilter ψ e M u ω) 2 P :=
    fun u => (hxE_mem u).sub (hxM_mem u)
  have hxM_sq : ∀ u, ∫ ω, truncFilter ψ e M u ω ^ 2 ∂P ≤ (v : ℝ) * Cψ := by
    intro u
    let c_coeff : ℤ → ℝ := fun s => ψ (u - s).toNat
    have hEq : truncFilter ψ e M u = fun ω => ∑ s ∈ Finset.Ioc (u - M) u, c_coeff s * e s ω := by
      ext ω; dsimp [truncFilter]
      refine Finset.sum_bij (fun k _ => u - (k : ℤ))
        (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
        (fun _ _ _ _ h => by omega)
        (fun s hs => by rw [Finset.mem_Ioc] at hs; exact ⟨(u - s).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun k _ => by simp [c_coeff])
    have hSumSq : ∑ s ∈ Finset.Ioc (u - M) u, c_coeff s * c_coeff s = ∑ k ∈ Finset.range M, ψ k ^ 2 := by
      symm
      refine Finset.sum_bij (fun k _ => u - (k : ℤ))
        (fun k hk => by rw [Finset.mem_range] at hk; rw [Finset.mem_Ioc]; omega)
        (fun _ _ _ _ h => by omega)
        (fun s hs => by rw [Finset.mem_Ioc] at hs; exact ⟨(u - s).toNat, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun k _ => by simp [c_coeff, sq])
    have hmul : (fun ω => truncFilter ψ e M u ω ^ 2) =
        fun ω => (∑ s ∈ Finset.Ioc (u - M) u, c_coeff s * e s ω) *
          (∑ s ∈ Finset.Ioc (u - M) u, c_coeff s * e s ω) := by
      ext ω; rw [congrFun hEq ω, sq]
    rw [hmul, integral_linearComb_mul he_meas he_indep he_law, hSumSq]
    exact mul_le_mul_of_nonneg_left (hψ_sq_sum_le M) v.2
  have hCS_int : ∀ {f g : Ω → ℝ}, MemLp f 2 P → MemLp g 2 P →
      |∫ ω, f ω * g ω ∂P| ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
    intro f g hf hg
    have h22 : Real.HolderConjugate 2 2 := by
      have h := Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 2)
      rwa [show (Real.conjExponent 2 : ℝ) = 2 by rw [Real.conjExponent]; norm_num] at h
    have ha : |∫ ω, f ω * g ω ∂P| ≤ ∫ ω, |f ω| * |g ω| ∂P :=
      abs_integral_le_integral_abs.trans_eq (integral_congr_ae (ae_of_all _ fun ω => abs_mul _ _))
    have hmf : MemLp (fun ω => |f ω|) (ENNReal.ofReal 2) P := by
      rw [ENNReal.ofReal_ofNat]; change MemLp |f| 2 P; exact hf.abs
    have hmg : MemLp (fun ω => |g ω|) (ENNReal.ofReal 2) P := by
      rw [ENNReal.ofReal_ofNat]; change MemLp |g| 2 P; exact hg.abs
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg h22
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => abs_nonneg _) hmf hmg
    have hf2 : (∫ ω, |f ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
      rw [Real.sqrt_eq_rpow]; congr 1
      exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [Real.rpow_two, sq_abs])
    have hg2 : (∫ ω, |g ω| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) = Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
      rw [Real.sqrt_eq_rpow]; congr 1
      exact integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [Real.rpow_two, sq_abs])
    rw [hf2, hg2] at hcs
    exact ha.trans hcs
  have hsplit : ∫ ω, exactFilter ψ e u1 ω * exactFilter ψ e u2 ω ∂P -
      ∫ ω, truncFilter ψ e M u1 ω * truncFilter ψ e M u2 ω ∂P =
      ∫ ω, (exactFilter ψ e u1 ω - truncFilter ψ e M u1 ω) * truncFilter ψ e M u2 ω ∂P +
        ∫ ω, exactFilter ψ e u1 ω * (exactFilter ψ e u2 ω - truncFilter ψ e M u2 ω) ∂P := by
    have h1i : Integrable (fun ω => exactFilter ψ e u1 ω * exactFilter ψ e u2 ω) P :=
      (hxE_mem u1).integrable_mul (hxE_mem u2)
    have h2i : Integrable (fun ω => truncFilter ψ e M u1 ω * truncFilter ψ e M u2 ω) P :=
      (hxM_mem u1).integrable_mul (hxM_mem u2)
    have h3i : Integrable (fun ω =>
        (exactFilter ψ e u1 ω - truncFilter ψ e M u1 ω) * truncFilter ψ e M u2 ω) P :=
      (hr_mem u1).integrable_mul (hxM_mem u2)
    have h4i : Integrable (fun ω =>
        exactFilter ψ e u1 ω * (exactFilter ψ e u2 ω - truncFilter ψ e M u2 ω)) P :=
      (hxE_mem u1).integrable_mul (hr_mem u2)
    have heq : (fun ω => exactFilter ψ e u1 ω * exactFilter ψ e u2 ω -
          truncFilter ψ e M u1 ω * truncFilter ψ e M u2 ω) =
        fun ω => (exactFilter ψ e u1 ω - truncFilter ψ e M u1 ω) * truncFilter ψ e M u2 ω +
          exactFilter ψ e u1 ω * (exactFilter ψ e u2 ω - truncFilter ψ e M u2 ω) :=
      funext fun ω => by ring
    rw [← integral_sub h1i h2i, heq, integral_add h3i h4i]
  have hgs2 : gaussStdMoment 2 = 1 := by
    have hid : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨measurable_id.aemeasurable, Measure.map_id⟩
    simpa [gaussStdMoment] using integral_hasLaw_gaussianReal_sq hid
  have hr1' : ∀ u, ∫ ω, (exactFilter ψ e u ω - truncFilter ψ e M u ω) ^ 2 ∂P ≤
      (v : ℝ) * Cψ * (ρ ^ M) ^ 2 := fun u => by
    have := h2 M 1 u
    simp only [mul_one, pow_one, hgs2] at this
    exact this.trans_eq (by ring)
  have hx1' : ∫ ω, exactFilter ψ e u1 ω ^ 2 ∂P ≤ (v : ℝ) * Cψ := by
    have := h1 1 u1
    simp only [mul_one, pow_one, hgs2] at this
    linarith
  have hprt : Real.sqrt ((v : ℝ) * Cψ * (ρ ^ M) ^ 2) * Real.sqrt ((v : ℝ) * Cψ) =
      (v : ℝ) * Cψ * ρ ^ M :=
    sqrt_mul_sq_self ((v : ℝ) * Cψ) (ρ ^ M) (mul_nonneg v.2 hCψ_pos.le) (pow_nonneg hρ0.le _)
  calc |∫ ω, exactFilter ψ e u1 ω * exactFilter ψ e u2 ω ∂P -
          ∫ ω, truncFilter ψ e M u1 ω * truncFilter ψ e M u2 ω ∂P|
      = |∫ ω, (exactFilter ψ e u1 ω - truncFilter ψ e M u1 ω) * truncFilter ψ e M u2 ω ∂P +
          ∫ ω, exactFilter ψ e u1 ω * (exactFilter ψ e u2 ω - truncFilter ψ e M u2 ω) ∂P| := by
          rw [hsplit]
    _ ≤ |∫ ω, (exactFilter ψ e u1 ω - truncFilter ψ e M u1 ω) * truncFilter ψ e M u2 ω ∂P| +
          |∫ ω, exactFilter ψ e u1 ω * (exactFilter ψ e u2 ω - truncFilter ψ e M u2 ω) ∂P| :=
          abs_add_le _ _
    _ ≤ Real.sqrt (∫ ω, (exactFilter ψ e u1 ω - truncFilter ψ e M u1 ω) ^ 2 ∂P) *
            Real.sqrt (∫ ω, truncFilter ψ e M u2 ω ^ 2 ∂P) +
          Real.sqrt (∫ ω, exactFilter ψ e u1 ω ^ 2 ∂P) *
            Real.sqrt (∫ ω, (exactFilter ψ e u2 ω - truncFilter ψ e M u2 ω) ^ 2 ∂P) :=
          add_le_add (hCS_int (hr_mem u1) (hxM_mem u2)) (hCS_int (hxE_mem u1) (hr_mem u2))
    _ ≤ Real.sqrt ((v : ℝ) * Cψ * (ρ ^ M) ^ 2) * Real.sqrt ((v : ℝ) * Cψ) +
          Real.sqrt ((v : ℝ) * Cψ) * Real.sqrt ((v : ℝ) * Cψ * (ρ ^ M) ^ 2) := by
          exact add_le_add
            (mul_le_mul (Real.sqrt_le_sqrt (hr1' u1)) (Real.sqrt_le_sqrt (hxM_sq u2))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (mul_le_mul (Real.sqrt_le_sqrt hx1') (Real.sqrt_le_sqrt (hr1' u2))
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = 2 * (v : ℝ) * Cψ * ρ ^ M := by
          rw [hprt, mul_comm (Real.sqrt ((v : ℝ) * Cψ)) _, hprt]; ring

private lemma frobNorm_mul_le {L : ℕ} (A B : Matrix (Fin L) (Fin L) ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
    dsimp [frobNormSq]
    calc ∑ i : Fin L, ∑ j : Fin L, (A * B) i j ^ 2
        = ∑ i : Fin L, ∑ j : Fin L, (∑ k : Fin L, A i k * B k j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp [Matrix.mul_apply]
      _ ≤ ∑ i : Fin L, ∑ j : Fin L,
            (∑ k : Fin L, A i k ^ 2) * (∑ k : Fin L, B k j ^ 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
      _ = (∑ i : Fin L, ∑ k : Fin L, A i k ^ 2) * (∑ j : Fin L, ∑ k : Fin L, B k j ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : Fin L, ∑ k : Fin L, A i k ^ 2) * (∑ k : Fin L, ∑ j : Fin L, B k j ^ 2) := by
          congr 1; exact Finset.sum_comm
  calc frobNorm (A * B)
      = Real.sqrt (frobNormSq (A * B)) := rfl
    _ ≤ Real.sqrt (frobNormSq A * frobNormSq B) := Real.sqrt_le_sqrt hsq
    _ = frobNorm A * frobNorm B := Real.sqrt_mul (frobNormSq_nonneg A) _

private lemma trace_abs_le_sqrt_frobNorm {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) :
    |∑ i : Fin L, A i i| ≤ Real.sqrt L * frobNorm A := by
  have hsq : (∑ i : Fin L, A i i) ^ 2 ≤ (L : ℝ) * frobNormSq A := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
      (fun _ => (1 : ℝ)) (fun i => A i i)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hdiag : ∑ i : Fin L, A i i ^ 2 ≤ frobNormSq A := by
      dsimp [frobNormSq]
      refine Finset.sum_le_sum fun i _ => ?_
      exact Finset.single_le_sum (f := fun j : Fin L => A i j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    calc (∑ i : Fin L, A i i) ^ 2
        ≤ (L : ℝ) * ∑ i : Fin L, A i i ^ 2 := by simpa [sq] using hcs
      _ ≤ (L : ℝ) * frobNormSq A := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg L)
  calc |∑ i : Fin L, A i i|
      ≤ Real.sqrt ((L : ℝ) * frobNormSq A) := Real.abs_le_sqrt hsq
    _ = Real.sqrt L * frobNorm A := Real.sqrt_mul (Nat.cast_nonneg L) _

private lemma trace_mul_abs_le_frobNormSq {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) :
    |∑ i : Fin L, ∑ j : Fin L, A i j * A j i| ≤ frobNormSq A := by
  have hsq : (∑ i : Fin L, ∑ j : Fin L, A i j * A j i) ^ 2 ≤ frobNormSq A * frobNormSq A := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L × Fin L))
      (fun p => A p.1 p.2) (fun p => A p.2 p.1)
    have hleft : ∑ p : Fin L × Fin L, A p.1 p.2 * A p.2 p.1 =
        ∑ i : Fin L, ∑ j : Fin L, A i j * A j i := Fintype.sum_prod_type _
    have h1 : ∑ p : Fin L × Fin L, A p.1 p.2 ^ 2 = frobNormSq A := by
      simpa [frobNormSq] using Fintype.sum_prod_type (fun p : Fin L × Fin L => A p.1 p.2 ^ 2)
    have h2 : ∑ p : Fin L × Fin L, A p.2 p.1 ^ 2 = frobNormSq A := by
      rw [Fintype.sum_prod_type]; dsimp [frobNormSq]; exact Finset.sum_comm
    rw [hleft, h1, h2] at hcs
    simpa [sq] using hcs
  calc |∑ i : Fin L, ∑ j : Fin L, A i j * A j i|
      ≤ Real.sqrt (frobNormSq A * frobNormSq A) := Real.abs_le_sqrt hsq
    _ = frobNormSq A := Real.sqrt_mul_self (frobNormSq_nonneg A)

private lemma frobNorm_inv_le_of_minEigFloor {L : ℕ} {A : Matrix (Fin L) (Fin L) ℝ} {c : ℝ}
    (hSymm : Aᵀ = A) (hc : 0 < c) (hA : MinEigFloor A c) :
    frobNorm (A⁻¹) ≤ c⁻¹ * Real.sqrt L := by
  have hsq : frobNormSq (A⁻¹) ≤ (c⁻¹ * Real.sqrt L) ^ 2 := by
    have hcol : ∀ j : Fin L, vecNorm (A⁻¹ *ᵥ Pi.single j (1 : ℝ)) ^ 2 ≤ (c⁻¹) ^ 2 := fun j => by
      have hvec := minEigFloor_inv_mulVec_norm_le hSymm hc hA (Pi.single j (1 : ℝ))
      have hunit : vecNorm (Pi.single j (1 : ℝ)) ≤ 1 := by
        rw [← Real.sqrt_sq zero_le_one]
        refine Real.sqrt_le_sqrt ?_
        dsimp [dotProduct]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have h1 : vecNorm (A⁻¹ *ᵥ Pi.single j (1 : ℝ)) ≤ c⁻¹ :=
        hvec.trans (by simpa using mul_le_mul_of_nonneg_left hunit (inv_nonneg.mpr hc.le))
      exact pow_le_pow_left₀ (vecNorm_nonneg _) h1 2
    calc frobNormSq (A⁻¹)
        = ∑ j : Fin L, ∑ i : Fin L, ((A⁻¹) i j) ^ 2 := Finset.sum_comm
      _ = ∑ j : Fin L, vecNorm (A⁻¹ *ᵥ Pi.single j (1 : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [vecNorm_sq]
          dsimp [dotProduct, mulVec]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hj : ∑ k : Fin L, A⁻¹ i k * ((Pi.single j (1 : ℝ) : Fin L → ℝ) k) = A⁻¹ i j := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hk; simp [hk]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          rw [hj, sq]
      _ ≤ ∑ _j : Fin L, (c⁻¹) ^ 2 := Finset.sum_le_sum fun j _ => hcol j
      _ = (L : ℝ) * (c⁻¹) ^ 2 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ = (c⁻¹ * Real.sqrt L) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg L), mul_comm]
  calc frobNorm (A⁻¹)
      = Real.sqrt (frobNormSq (A⁻¹)) := rfl
    _ ≤ Real.sqrt ((c⁻¹ * Real.sqrt L) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = c⁻¹ * Real.sqrt L := Real.sqrt_sq (by positivity)

private lemma ingWeiPred_le_T_eq {Ω : Type*} (x x' : ℤ → Ω → ℝ) (c ε R_cut v : ℝ) (T : ℕ)
    (h_eq : ∀ s : ℤ, s ≤ (T : ℤ) → ∀ ω, x s ω = x' s ω) :
    ingWeiPred x c ε R_cut v T = ingWeiPred x' c ε R_cut v T := by
  classical
  ext ω
  have hG : sampleGram x c ε T ω = sampleGram x' c ε T ω := by
    ext i j
    dsimp [sampleGram]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have htT : t < T := (Finset.mem_Ico.mp ht).2
    rw [h_eq _ (by omega), h_eq _ (by omega)]
  have hS : sampleScore x c ε T ω = sampleScore x' c ε T ω := by
    ext i
    dsimp [sampleScore]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have htT : t < T := (Finset.mem_Ico.mp ht).2
    rw [h_eq _ (by omega), h_eq _ (by omega)]
  have hL : lagVec x (ingWeiLag c T) (T : ℤ) ω = lagVec x' (ingWeiLag c T) (T : ℤ) ω := by
    ext i
    dsimp [lagVec]
    exact h_eq _ (by omega) ω
  have hEv : ingWeiGoodEvent x c ε R_cut v T ω ↔ ingWeiGoodEvent x' c ε R_cut v T ω := by
    simp only [ingWeiGoodEvent, hG, hS]
  simp only [ingWeiPred, ingWeiFit, hG, hS, hL, hEv]

private lemma measurable_ingWeiPred_leT {Ω : Type*} [MeasurableSpace Ω] {e : ℤ → Ω → ℝ}
    (ψ : ℕ → ℝ) (c ε R_cut v : ℝ) (T : ℕ) :
    Measurable[⨆ s ∈ Set.Iic (T : ℤ), MeasurableSpace.comap (e s) inferInstance]
      (ingWeiPred (exactFilter ψ e) c ε R_cut v T) := by
  let mLe : MeasurableSpace Ω := ⨆ s ∈ Set.Iic (T : ℤ), MeasurableSpace.comap (e s) inferInstance
  let xCut : ℤ → Ω → ℝ := fun s ω => if s ≤ (T : ℤ) then exactFilter ψ e s ω else 0
  have hxCut : ∀ s : ℤ, Measurable[mLe] (xCut s) := fun s => by
    dsimp [xCut]
    by_cases hs : s ≤ (T : ℤ)
    · simp only [hs, ↓reduceIte]
      exact measurable_exactFilter_set ψ s (Set.Iic (T : ℤ))
        (fun k => by simp only [Set.mem_Iic]; omega)
    · simp only [hs, ↓reduceIte]; exact measurable_const
  have heq : ingWeiPred (exactFilter ψ e) c ε R_cut v T = ingWeiPred xCut c ε R_cut v T :=
    ingWeiPred_le_T_eq (exactFilter ψ e) xCut c ε R_cut v T fun s hs ω => by
      simp [xCut, hs]
  rw [heq]
  exact @measurable_ingWeiPred Ω mLe xCut hxCut c ε R_cut v T

private lemma ingWeiPred_norm_le {Ω : Type*} (x : ℤ → Ω → ℝ) (c ε R_cut v : ℝ)
    (hR : 0 ≤ R_cut) (T : ℕ) (ω : Ω) :
    |ingWeiPred x c ε R_cut v T ω| ≤ R_cut * vecNorm (lagVec x (ingWeiLag c T) (T : ℤ) ω) := by
  have hfit : vecNorm (ingWeiFit x c ε R_cut v T ω) ≤ R_cut := by
    classical
    by_cases hgood : ingWeiGoodEvent x c ε R_cut v T ω
    · simp only [ingWeiFit, hgood, ↓reduceIte]; exact hgood.2
    · simp only [ingWeiFit, hgood, ↓reduceIte]
      have hz0 : vecNorm (0 : Fin (ingWeiLag c T) → ℝ) = 0 := by
        simp [vecNorm, dotProduct]
      exact hz0.le.trans hR
  calc |ingWeiPred x c ε R_cut v T ω|
      = |ingWeiFit x c ε R_cut v T ω ⬝ᵥ lagVec x (ingWeiLag c T) (T : ℤ) ω| := rfl
    _ ≤ vecNorm (ingWeiFit x c ε R_cut v T ω) *
          vecNorm (lagVec x (ingWeiLag c T) (T : ℤ) ω) := dotProduct_le_vecNorm_mul _ _
    _ ≤ R_cut * vecNorm (lagVec x (ingWeiLag c T) (T : ℤ) ω) :=
        mul_le_mul_of_nonneg_right hfit (vecNorm_nonneg _)

private lemma memLp_lagVec_vecNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {y : ℤ → Ω → ℝ} (hy_mem : ∀ t, MemLp (y t) 8 P)
    (L : ℕ) (t : ℤ) :
    MemLp (fun ω => vecNorm (lagVec y L t ω)) 8 P := by
  have hmeas : AEStronglyMeasurable (fun ω => vecNorm (lagVec y L t ω)) P := by
    have hsq_mem : MemLp (fun ω => ∑ i : Fin L, lagVec y L t ω i * lagVec y L t ω i) 4 P :=
      memLp_finsetSum Finset.univ fun i _ =>
        memLp_mul_of_memLp_two_mul (by norm_num) (hy_mem _) (hy_mem _)
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hsq_mem.aestronglyMeasurable
  have hbound : MemLp (fun ω => ∑ i : Fin L, |lagVec y L t ω i|) 8 P :=
    memLp_finsetSum _ fun i _ => (hy_mem _).abs
  refine hbound.mono hmeas (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (vecNorm_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  have hsq : vecNorm (lagVec y L t ω) ^ 2 ≤ (∑ i : Fin L, |lagVec y L t ω i|) ^ 2 := by
    rw [vecNorm_sq]
    calc lagVec y L t ω ⬝ᵥ lagVec y L t ω
        = ∑ i : Fin L, |lagVec y L t ω i| * |lagVec y L t ω i| := by
          dsimp [dotProduct]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← sq, ← sq_abs, sq]
      _ ≤ (∑ i : Fin L, |lagVec y L t ω i|) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j : Fin L => |lagVec y L t ω j|)
              (fun j _ => abs_nonneg _) (Finset.mem_univ i))
            (abs_nonneg _)
  rw [← Real.sqrt_sq (vecNorm_nonneg _),
    ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma memLp_ingWeiPred {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {ψ : ℕ → ℝ} (hψ_summ : Summable (fun k => |ψ k|))
    (c ε R_cut : ℝ) (hR : 0 ≤ R_cut) (T : ℕ) :
    MemLp (ingWeiPred (exactFilter ψ e) c ε R_cut (v : ℝ) T) 8 P := by
  let xE := exactFilter ψ e
  have hxE_mem : ∀ t, MemLp (xE t) 8 P :=
    fun t => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ t 8
  have hvec := (memLp_lagVec_vecNorm hxE_mem (ingWeiLag c T) (T : ℤ)).const_mul R_cut
  have hm : AEStronglyMeasurable (ingWeiPred xE c ε R_cut (v : ℝ) T) P :=
    (measurable_ingWeiPred (fun s => measurable_exactFilter ψ he_meas s)
      c ε R_cut (v : ℝ) T).aestronglyMeasurable
  refine hvec.mono hm (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hR (vecNorm_nonneg _))]
  exact ingWeiPred_norm_le xE c ε R_cut (v : ℝ) hR T ω

private lemma ingWei_mse_sub_v_eq_condMean_err {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1) (hψ_summ : Summable (fun k => |ψ k|))
    {x : ℤ → Ω → ℝ} (hx_eq : ∀ t, x t =ᵐ[P] exactFilter ψ e t)
    (c ε R_cut : ℝ) (hR : 0 ≤ R_cut) (T : ℕ) :
    ∫ ω, (x (T + 1) ω - ingWeiPred x c ε R_cut (v : ℝ) T ω) ^ 2 ∂P - (v : ℝ) =
      ∫ ω, (trueCondMean ψ e T ω - ingWeiPred (exactFilter ψ e) c ε R_cut (v : ℝ) T ω) ^ 2 ∂P := by
  let xE := exactFilter ψ e
  let P_hat := ingWeiPred xE c ε R_cut (v : ℝ) T
  let D : Ω → ℝ := fun ω => trueCondMean ψ e T ω - P_hat ω
  have hψ_shift : Summable (fun k => |ψ (k + 1)|) := (summable_nat_add_iff 1).mpr hψ_summ
  have hM_mem : MemLp (trueCondMean ψ e T) 2 P :=
    memLp_exactFilter_pow he_meas he_indep he_law hψ_shift T 2
  have hP_mem : MemLp P_hat 2 P :=
    (memLp_ingWeiPred he_meas he_indep he_law hψ_summ c ε R_cut hR T).mono_exponent
      (by norm_num)
  have hD_mem : MemLp D 2 P := hM_mem.sub hP_mem
  have he_mem : MemLp (e ((T : ℤ) + 1)) 2 P :=
    memLp_pow_of_hasLaw_gaussianReal (he_law ((T : ℤ) + 1)) 2
  have hind : IndepFun (e ((T : ℤ) + 1)) D P := by
    refine indepFun_of_measurable_disjoint_e he_meas he_indep
      (S := {(T : ℤ) + 1}) (T := Set.Iic (T : ℤ))
      (by simp [Set.disjoint_singleton_left]) ?_ ?_
    · exact Measurable.of_comap_le (le_iSup₂ (f := fun s _ =>
        MeasurableSpace.comap (e s) inferInstance) ((T : ℤ) + 1) (Set.mem_singleton _))
    · have hm1 : Measurable[⨆ s ∈ Set.Iic (T : ℤ), MeasurableSpace.comap (e s) inferInstance]
          (trueCondMean ψ e T) :=
        measurable_exactFilter_set (fun k => ψ (k + 1)) (T : ℤ) (Set.Iic (T : ℤ))
          (fun k => by simp only [Set.mem_Iic]; omega)
      have hm2 : Measurable[⨆ s ∈ Set.Iic (T : ℤ), MeasurableSpace.comap (e s) inferInstance]
          P_hat := measurable_ingWeiPred_leT ψ c ε R_cut (v : ℝ) T
      exact hm1.sub hm2
  have hcross : ∫ ω, e ((T : ℤ) + 1) ω * D ω ∂P = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral he_mem.aestronglyMeasurable hD_mem.aestronglyMeasurable,
      (he_law ((T : ℤ) + 1)).integral_eq, integral_id_gaussianReal, zero_mul]
  have he_sq : ∫ ω, e ((T : ℤ) + 1) ω ^ 2 ∂P = (v : ℝ) :=
    integral_hasLaw_gaussianReal_sq (he_law _)
  have hae_eq : (fun ω => (x (T + 1) ω - ingWeiPred x c ε R_cut (v : ℝ) T ω) ^ 2) =ᵐ[P]
      fun ω => e ((T : ℤ) + 1) ω ^ 2 + 2 * (e ((T : ℤ) + 1) ω * D ω) + D ω ^ 2 := by
    have hstep := exactFilter_one_step_ae he_meas he_law hψ0 hψ_summ (T : ℤ)
    have hstep' : exactFilter ψ e ((T + 1 : ℕ) : ℤ) =ᵐ[P]
        fun ω => e ((T : ℤ) + 1) ω + trueCondMean ψ e (T : ℤ) ω := by
      simpa [Nat.cast_add, Nat.cast_one] using hstep
    have hpred := (ingWeiGoodEvent_ae_congr hx_eq c ε R_cut (v : ℝ) T).mono fun _ h => h.2
    filter_upwards [hx_eq ((T + 1 : ℕ) : ℤ), hstep', hpred] with ω h1 h2 h3
    have hx_sub : x ((T + 1 : ℕ) : ℤ) ω - ingWeiPred x c ε R_cut (v : ℝ) T ω =
        e ((T : ℤ) + 1) ω + D ω := by
      rw [h1, h2, h3]
      dsimp [D, P_hat]; ring
    have hsub_eq : x ((T : ℤ) + 1) ω - ingWeiPred x c ε R_cut (v : ℝ) T ω =
        x ((T + 1 : ℕ) : ℤ) ω - ingWeiPred x c ε R_cut (v : ℝ) T ω := by
      norm_cast
    rw [hsub_eq, hx_sub]; ring
  have hint_e2 : Integrable (fun ω => e ((T : ℤ) + 1) ω ^ 2) P := integrable_pow_of_memLp he_mem
  have hint_2eD : Integrable (fun ω => 2 * (e ((T : ℤ) + 1) ω * D ω)) P :=
    (he_mem.integrable_mul hD_mem).const_mul 2
  have hint_D2 : Integrable (fun ω => D ω ^ 2) P := integrable_pow_of_memLp hD_mem
  have hadd1 := integral_add (hint_e2.add hint_2eD) hint_D2
  have hadd2 := integral_add hint_e2 hint_2eD
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [integral_congr_ae hae_eq, hadd1, hadd2, integral_const_mul, hcross, he_sq]
  ring

private noncomputable def truncScoreMain {Ω : Type*} (ψ : ℕ → ℝ) (e : ℤ → Ω → ℝ)
    (c ε : ℝ) (M T : ℕ) (ω : Ω) (i : Fin (ingWeiLag c T)) : ℝ :=
  (∑ t ∈ Finset.Ico (ingWeiOrigin ε T) (T - (ingWeiLag c T + M + 2)),
      e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - i) ω) /
    ((ingWeiSampleSize ε T : ℕ) : ℝ)

private noncomputable def covTrunc (ψ : ℕ → ℝ) (M : ℕ) (v : ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  fun i j => ∑ k1 ∈ Finset.range M, ∑ k2 ∈ Finset.range M,
    if (i : ℕ) + k1 = (j : ℕ) + k2 then ψ k1 * ψ k2 * v else 0

private lemma covTrunc_transpose (ψ : ℕ → ℝ) (M : ℕ) (v : ℝ) (L : ℕ) :
    (covTrunc ψ M v L)ᵀ = covTrunc ψ M v L := by
  ext i j
  dsimp [Matrix.transpose_apply, covTrunc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
  by_cases h : (j : ℕ) + k2 = (i : ℕ) + k1
  · rw [ite_eq_left h, ite_eq_left h.symm]
    ring
  · have h' : (i : ℕ) + k1 ≠ (j : ℕ) + k2 := fun hc => h hc.symm
    rw [ite_eq_right h, ite_eq_right h']

private lemma integral_truncFilter_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ s, Measurable (e s))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ s, HasLaw (e s) (gaussianReal 0 v) P)
    (ψ : ℕ → ℝ) (M L : ℕ) (t : ℤ) (i j : Fin L) :
    ∫ ω, truncFilter ψ e M (t - (i : ℕ)) ω * truncFilter ψ e M (t - (j : ℕ)) ω ∂P =
      covTrunc ψ M (v : ℝ) L i j := by
  have he_mem : ∀ s, MemLp (e s) 2 P := fun s => memLp_pow_of_hasLaw_gaussianReal (he_law s) 2
  have hexp : (fun ω => truncFilter ψ e M (t - (i : ℕ)) ω * truncFilter ψ e M (t - (j : ℕ)) ω) =
      fun ω => ∑ k1 ∈ Finset.range M, ∑ k2 ∈ Finset.range M,
        (ψ k1 * ψ k2) * (e (t - (i : ℕ) - k1) ω * e (t - (j : ℕ) - k2) ω) := by
    ext ω
    dsimp [truncFilter]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k2 _ => by ring
  have hint_prod : ∀ k1 k2 : ℕ, Integrable (fun ω =>
      (ψ k1 * ψ k2) * (e (t - (i : ℕ) - k1) ω * e (t - (j : ℕ) - k2) ω)) P :=
    fun k1 k2 => ((he_mem _).integrable_mul (he_mem _)).const_mul _
  rw [hexp, integral_finsetSum (Finset.range M) fun k1 _ =>
    integrable_finsetSum (Finset.range M) fun k2 _ => hint_prod k1 k2]
  dsimp [covTrunc]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [integral_finsetSum (Finset.range M) fun k2 _ => hint_prod k1 k2]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  rw [integral_const_mul]
  have hcov : ∫ ω, e (t - (i : ℕ) - k1) ω * e (t - (j : ℕ) - k2) ω ∂P =
      if (i : ℕ) + k1 = (j : ℕ) + k2 then (v : ℝ) else 0 := by
    by_cases hij : (i : ℕ) + k1 = (j : ℕ) + k2
    · have hid : t - (i : ℕ) - k1 = t - (j : ℕ) - k2 := by omega
      rw [ite_eq_left hij, hid]
      simpa [pow_two] using integral_hasLaw_gaussianReal_sq (he_law (t - (j : ℕ) - k2))
    · have hne : t - (i : ℕ) - k1 ≠ t - (j : ℕ) - k2 := by omega
      rw [ite_eq_right hij]
      have hind := he_indep.indepFun hne
      rw [hind.integral_fun_mul_eq_mul_integral (he_meas _).aemeasurable.aestronglyMeasurable
        (he_meas _).aemeasurable.aestronglyMeasurable,
        (he_law _).integral_eq, integral_id_gaussianReal, zero_mul]
  rw [hcov]
  split_ifs <;> ring

private lemma truncScoreMain_cov_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ s, Measurable (e s))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ s, HasLaw (e s) (gaussianReal 0 v) P)
    (ψ : ℕ → ℝ) (c ε : ℝ) (M T : ℕ) (a b : Fin (ingWeiLag c T)) :
    let T_cut := T - (ingWeiLag c T + M + 2)
    let N_main := (Finset.Ico (ingWeiOrigin ε T) T_cut).card
    ∫ ω, truncScoreMain ψ e c ε M T ω a * truncScoreMain ψ e c ε M T ω b ∂P =
      ((N_main : ℝ) * (v : ℝ) / ((ingWeiSampleSize ε T : ℕ) : ℝ) ^ 2) *
        covTrunc ψ M (v : ℝ) (ingWeiLag c T) a b := by
  intro T_cut N_main
  let N_r : ℝ := ((ingWeiSampleSize ε T : ℕ) : ℝ)
  have he_mem4 : ∀ s, MemLp (e s) 4 P := fun s => memLp_pow_of_hasLaw_gaussianReal (he_law s) 4
  have hxM_mem4 : ∀ u : ℤ, MemLp (truncFilter ψ e M u) 4 P := fun u =>
    memLp_finsetSum _ fun k _ => (he_mem4 _).const_mul _
  have hterm_mem2 : ∀ t : ℕ, ∀ i : Fin (ingWeiLag c T),
      MemLp (fun ω => e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - i) ω) 2 P :=
    fun t i => memLp_mul_of_memLp_two_mul two_pos (he_mem4 _) (hxM_mem4 _)
  by_cases hN0 : ingWeiSampleSize ε T = 0
  · simp [truncScoreMain, hN0]
  have hN_ne : N_r ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hexp : (fun ω => truncScoreMain ψ e c ε M T ω a * truncScoreMain ψ e c ε M T ω b) =
      fun ω => (N_r ^ 2)⁻¹ * ∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
        ∑ s ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
          (e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - a) ω) *
            (e ((s : ℤ) + 1) ω * truncFilter ψ e M ((s : ℤ) - b) ω) := by
    ext ω
    dsimp [truncScoreMain, N_r]
    rw [div_mul_div_comm, ← pow_two, Finset.sum_mul, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
  have hint_prod : ∀ t s : ℕ, Integrable (fun ω =>
      (e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - a) ω) *
        (e ((s : ℤ) + 1) ω * truncFilter ψ e M ((s : ℤ) - b) ω)) P :=
    fun t s => (hterm_mem2 t a).integrable_mul (hterm_mem2 s b)
  rw [hexp, integral_const_mul, integral_finsetSum (Finset.Ico (ingWeiOrigin ε T) T_cut) fun t _ =>
    integrable_finsetSum (Finset.Ico (ingWeiOrigin ε T) T_cut) fun s _ => hint_prod t s]
  have hterm : ∀ t ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
      ∑ s ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
        ∫ ω, (e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - a) ω) *
          (e ((s : ℤ) + 1) ω * truncFilter ψ e M ((s : ℤ) - b) ω) ∂P =
        (v : ℝ) * covTrunc ψ M (v : ℝ) (ingWeiLag c T) a b := by
    intro t ht
    rw [Finset.sum_eq_single t]
    · have hind : IndepFun (fun ω => e ((t : ℤ) + 1) ω ^ 2)
          (fun ω => truncFilter ψ e M ((t : ℤ) - a) ω * truncFilter ψ e M ((t : ℤ) - b) ω) P := by
        refine indepFun_of_measurable_disjoint_e he_meas he_indep
          (S := {(t : ℤ) + 1}) (T := Set.Iic (t : ℤ))
          (by simp [Set.disjoint_singleton_left]) ?_ ?_
        · exact (Measurable.of_comap_le (le_iSup₂ (f := fun u _ =>
            MeasurableSpace.comap (e u) inferInstance) ((t : ℤ) + 1)
            (Set.mem_singleton _))).pow_const 2
        · refine (measurable_truncFilter_set ψ M ((t : ℤ) - a) (Set.Iic (t : ℤ))
            fun k _ => by simp only [Set.mem_Iic]; omega).mul
            (measurable_truncFilter_set ψ M ((t : ℤ) - b) (Set.Iic (t : ℤ))
              fun k _ => by simp only [Set.mem_Iic]; omega)
      have heq_t : (fun ω => (e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - a) ω) *
            (e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - b) ω)) =
          fun ω => e ((t : ℤ) + 1) ω ^ 2 *
            (truncFilter ψ e M ((t : ℤ) - a) ω * truncFilter ψ e M ((t : ℤ) - b) ω) :=
        funext fun ω => by ring
      rw [heq_t, hind.integral_fun_mul_eq_mul_integral
        ((he_meas _).pow_const 2).aemeasurable.aestronglyMeasurable
        (((measurable_truncFilter ψ he_meas M _).mul
          (measurable_truncFilter ψ he_meas M _)).aemeasurable.aestronglyMeasurable),
        integral_hasLaw_gaussianReal_sq (he_law _),
        integral_truncFilter_mul he_meas he_indep he_law ψ M (ingWeiLag c T) t a b]
    · intro s _ hst
      rcases lt_or_gt_of_ne hst with hst_lt | hts_lt
      · have heq_f : (fun ω => (e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - a) ω) *
              (e ((s : ℤ) + 1) ω * truncFilter ψ e M ((s : ℤ) - b) ω)) =
            fun ω => e ((t : ℤ) + 1) ω * (truncFilter ψ e M ((t : ℤ) - a) ω *
              (e ((s : ℤ) + 1) ω * truncFilter ψ e M ((s : ℤ) - b) ω)) :=
          funext fun ω => by ring
        have hind : IndepFun (e ((t : ℤ) + 1)) (fun ω => truncFilter ψ e M ((t : ℤ) - a) ω *
            (e ((s : ℤ) + 1) ω * truncFilter ψ e M ((s : ℤ) - b) ω)) P := by
          refine indepFun_of_measurable_disjoint_e he_meas he_indep
            (S := {(t : ℤ) + 1}) (T := Set.Iic (t : ℤ))
            (by simp [Set.disjoint_singleton_left]) ?_ ?_
          · exact Measurable.of_comap_le (le_iSup₂ (f := fun u _ =>
              MeasurableSpace.comap (e u) inferInstance) ((t : ℤ) + 1) (Set.mem_singleton _))
          · have hm_ta : Measurable[⨆ u ∈ Set.Iic (t : ℤ),
                MeasurableSpace.comap (e u) inferInstance] (truncFilter ψ e M ((t : ℤ) - a)) :=
              measurable_truncFilter_set ψ M ((t : ℤ) - a) (Set.Iic (t : ℤ))
                fun k _ => by simp only [Set.mem_Iic]; omega
            have hm_es : Measurable[⨆ u ∈ Set.Iic (t : ℤ),
                MeasurableSpace.comap (e u) inferInstance] (e ((s : ℤ) + 1)) :=
              Measurable.of_comap_le
                (le_iSup₂_of_le ((s : ℤ) + 1) (by simp only [Set.mem_Iic]; omega) le_rfl)
            have hm_sb : Measurable[⨆ u ∈ Set.Iic (t : ℤ),
                MeasurableSpace.comap (e u) inferInstance] (truncFilter ψ e M ((s : ℤ) - b)) :=
              measurable_truncFilter_set ψ M ((s : ℤ) - b) (Set.Iic (t : ℤ))
                fun k _ => by simp only [Set.mem_Iic]; omega
            exact hm_ta.mul (hm_es.mul hm_sb)
        rw [heq_f, hind.integral_fun_mul_eq_mul_integral (he_meas _).aemeasurable.aestronglyMeasurable
          (((measurable_truncFilter ψ he_meas M _).mul
            ((he_meas _).mul (measurable_truncFilter ψ he_meas M _))).aemeasurable.aestronglyMeasurable),
          (he_law _).integral_eq, integral_id_gaussianReal, zero_mul]
      · have heq_f : (fun ω => (e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - a) ω) *
              (e ((s : ℤ) + 1) ω * truncFilter ψ e M ((s : ℤ) - b) ω)) =
            fun ω => e ((s : ℤ) + 1) ω * ((e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - a) ω) *
              truncFilter ψ e M ((s : ℤ) - b) ω) :=
          funext fun ω => by ring
        have hind : IndepFun (e ((s : ℤ) + 1)) (fun ω => (e ((t : ℤ) + 1) ω *
            truncFilter ψ e M ((t : ℤ) - a) ω) * truncFilter ψ e M ((s : ℤ) - b) ω) P := by
          refine indepFun_of_measurable_disjoint_e he_meas he_indep
            (S := {(s : ℤ) + 1}) (T := Set.Iic (s : ℤ))
            (by simp [Set.disjoint_singleton_left]) ?_ ?_
          · exact Measurable.of_comap_le (le_iSup₂ (f := fun u _ =>
              MeasurableSpace.comap (e u) inferInstance) ((s : ℤ) + 1) (Set.mem_singleton _))
          · have hm_et : Measurable[⨆ u ∈ Set.Iic (s : ℤ),
                MeasurableSpace.comap (e u) inferInstance] (e ((t : ℤ) + 1)) :=
              Measurable.of_comap_le
                (le_iSup₂_of_le ((t : ℤ) + 1) (by simp only [Set.mem_Iic]; omega) le_rfl)
            have hm_ta : Measurable[⨆ u ∈ Set.Iic (s : ℤ),
                MeasurableSpace.comap (e u) inferInstance] (truncFilter ψ e M ((t : ℤ) - a)) :=
              measurable_truncFilter_set ψ M ((t : ℤ) - a) (Set.Iic (s : ℤ))
                fun k _ => by simp only [Set.mem_Iic]; omega
            have hm_sb : Measurable[⨆ u ∈ Set.Iic (s : ℤ),
                MeasurableSpace.comap (e u) inferInstance] (truncFilter ψ e M ((s : ℤ) - b)) :=
              measurable_truncFilter_set ψ M ((s : ℤ) - b) (Set.Iic (s : ℤ))
                fun k _ => by simp only [Set.mem_Iic]; omega
            exact (hm_et.mul hm_ta).mul hm_sb
        rw [heq_f, hind.integral_fun_mul_eq_mul_integral (he_meas _).aemeasurable.aestronglyMeasurable
          ((((he_meas _).mul (measurable_truncFilter ψ he_meas M _)).mul
            (measurable_truncFilter ψ he_meas M _)).aemeasurable.aestronglyMeasurable),
          (he_law _).integral_eq, integral_id_gaussianReal, zero_mul]
    · intro hnot; exact absurd ht hnot
  have h_swap : ∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
        ∫ ω, ∑ s ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
          (e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - a) ω) *
            (e ((s : ℤ) + 1) ω * truncFilter ψ e M ((s : ℤ) - b) ω) ∂P =
      ∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
        ∑ s ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
          ∫ ω, (e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - a) ω) *
            (e ((s : ℤ) + 1) ω * truncFilter ψ e M ((s : ℤ) - b) ω) ∂P :=
    Finset.sum_congr rfl fun t _ =>
      integral_finsetSum (Finset.Ico (ingWeiOrigin ε T) T_cut) fun s _ => hint_prod t s
  have hsum_eq : ∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
      ∑ s ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
        ∫ ω, (e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - a) ω) *
          (e ((s : ℤ) + 1) ω * truncFilter ψ e M ((s : ℤ) - b) ω) ∂P =
      (N_main : ℝ) * ((v : ℝ) * covTrunc ψ M (v : ℝ) (ingWeiLag c T) a b) := by
    calc ∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
          ∑ s ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
            ∫ ω, (e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - a) ω) *
              (e ((s : ℤ) + 1) ω * truncFilter ψ e M ((s : ℤ) - b) ω) ∂P
        = ∑ _t ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
            ((v : ℝ) * covTrunc ψ M (v : ℝ) (ingWeiLag c T) a b) :=
          Finset.sum_congr rfl fun t ht => hterm t ht
      _ = (N_main : ℝ) * ((v : ℝ) * covTrunc ψ M (v : ℝ) (ingWeiLag c T) a b) := by
          simp [N_main, Finset.sum_const, nsmul_eq_mul]
  rw [h_swap, hsum_eq]
  field_simp [hN_ne]
  dsimp [N_r]
  ring

private lemma truncScoreMain_exact_mse_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ s, Measurable (e s))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ s, HasLaw (e s) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (c ε : ℝ) (M T : ℕ)
    (hCut : ingWeiLag c T + M + 2 ≤ T)
    (hCov : ∀ i j : Fin (ingWeiLag c T),
      |covTrunc ψ M (v : ℝ) (ingWeiLag c T) i j - popGram ψ (v : ℝ) (ingWeiLag c T) i j| ≤
        2 * (v : ℝ) * (1 - ρ ^ 2)⁻¹ * ρ ^ M) :
    let L := ingWeiLag c T
    let T_cut := T - (L + M + 2)
    let N_main := (Finset.Ico (ingWeiOrigin ε T) T_cut).card
    let Cψ := (1 - ρ ^ 2)⁻¹
    let G := popGram ψ (v : ℝ) L
    let W := fun ω => lagVec (truncFilter ψ e M) L (T : ℤ) ω
    let α := (N_main : ℝ) * (v : ℝ) / ((ingWeiSampleSize ε T : ℕ) : ℝ) ^ 2
    |∫ ω, ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) ⬝ᵥ W ω) ^ 2 ∂P - α * (L : ℝ)| ≤
      α * (2 * (L : ℝ) ^ 2 * (8 * Cψ * ρ ^ M) + (L : ℝ) ^ 3 * (8 * Cψ * ρ ^ M) ^ 2) := by
  intro L T_cut N_main Cψ G W α
  have he_mem4 : ∀ s, MemLp (e s) 4 P := fun s => memLp_pow_of_hasLaw_gaussianReal (he_law s) 4
  have hxM_mem4 : ∀ u : ℤ, MemLp (truncFilter ψ e M u) 4 P := fun u =>
    memLp_finsetSum _ fun k _ => (he_mem4 _).const_mul _
  have hS_mem2 : ∀ i : Fin L, MemLp (fun ω => truncScoreMain ψ e c ε M T ω i) 2 P := fun i => by
    have h1 : MemLp (fun ω => ((ingWeiSampleSize ε T : ℕ) : ℝ)⁻¹ *
        ∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
          e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - i) ω) 2 P :=
      (memLp_finsetSum (Finset.Ico (ingWeiOrigin ε T) T_cut) fun t _ =>
        memLp_mul_of_memLp_two_mul two_pos (he_mem4 _) (hxM_mem4 _)).const_mul _
    have h2 : (fun ω => truncScoreMain ψ e c ε M T ω i) = fun ω =>
        ((ingWeiSampleSize ε T : ℕ) : ℝ)⁻¹ *
          ∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T_cut,
            e ((t : ℤ) + 1) ω * truncFilter ψ e M ((t : ℤ) - i) ω :=
      funext fun ω => by dsimp [truncScoreMain]; rw [div_eq_inv_mul]
    rwa [h2]
  have hZ_mem2 : ∀ i : Fin L, MemLp (fun ω => (G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) i) 2 P :=
    fun i => by
      simp only [mulVec, dotProduct]
      exact memLp_finsetSum Finset.univ fun j _ => (hS_mem2 j).const_mul _
  have hW_mem2 : ∀ i : Fin L, MemLp (fun ω => W ω i) 2 P :=
    fun i => (hxM_mem4 _).mono_exponent (by norm_num)
  have hind : IndepFun (fun ω => G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) W P := by
    refine indepFun_of_measurable_disjoint_e' he_meas he_indep
      (S := Set.Iic (T_cut : ℤ)) (T := Set.Ioi (T_cut : ℤ))
      (Set.disjoint_left.mpr fun s hs1 hs2 => by
        simp only [Set.mem_Iic] at hs1; simp only [Set.mem_Ioi] at hs2; omega) ?_ ?_
    · rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun i => ?_
      rw [MeasurableSpace.comap_comp, Function.comp_def, ← measurable_iff_comap_le]
      simp only [mulVec, dotProduct]
      refine Finset.measurable_sum _ fun j _ => measurable_const.mul
        ((Finset.measurable_sum _ fun t ht => ?_).div_const _)
      have htT : t < T_cut := (Finset.mem_Ico.mp ht).2
      have hm_e : Measurable[⨆ u ∈ Set.Iic (T_cut : ℤ),
          MeasurableSpace.comap (e u) inferInstance] (e ((t : ℤ) + 1)) :=
        Measurable.of_comap_le (le_iSup₂_of_le ((t : ℤ) + 1)
          (by simp only [Set.mem_Iic]; omega) le_rfl)
      have hm_x : Measurable[⨆ u ∈ Set.Iic (T_cut : ℤ),
          MeasurableSpace.comap (e u) inferInstance] (truncFilter ψ e M ((t : ℤ) - j)) :=
        @measurable_truncFilter_set _ inferInstance ψ e M ((t : ℤ) - j) (Set.Iic (T_cut : ℤ))
          fun k _ => by simp only [Set.mem_Iic]; omega
      exact hm_e.mul hm_x
    · rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun i => ?_
      rw [MeasurableSpace.comap_comp, Function.comp_def, ← measurable_iff_comap_le]
      exact @measurable_truncFilter_set _ inferInstance ψ e M ((T : ℤ) - i) (Set.Ioi (T_cut : ℤ))
        fun k hk => by
          have hkM : k < M := Finset.mem_range.mp hk
          have hiL : (i : ℕ) < L := i.isLt
          simp only [Set.mem_Ioi]
          omega
  have hZ_meas : ∀ i : Fin L, Measurable (fun ω => (G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) i) :=
    fun i => by
      simp only [mulVec, dotProduct]
      exact Finset.measurable_sum _ fun j _ => measurable_const.mul
        ((Finset.measurable_sum _ fun _ _ => (he_meas _).mul
          (measurable_truncFilter ψ he_meas M _)).div_const _)
  have hW_meas : ∀ i : Fin L, Measurable (fun ω => W ω i) :=
    fun i => measurable_truncFilter ψ he_meas M _
  have hint_sq : ∀ i j : Fin L, Integrable (fun ω =>
      ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) i * W ω i) *
        ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) j * W ω j)) P := by
    intro i j
    have hij := hind.comp (measurable_pi_apply i |>.mul (measurable_pi_apply j))
      (measurable_pi_apply i |>.mul (measurable_pi_apply j))
    have hZi : Integrable (fun ω => (G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) i *
        (G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) j) P := (hZ_mem2 i).integrable_mul (hZ_mem2 j)
    have hWi : Integrable (fun ω => W ω i * W ω j) P := (hW_mem2 i).integrable_mul (hW_mem2 j)
    have heq_f : (fun ω => ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) i * W ω i) *
          ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) j * W ω j)) =
        fun ω => ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) i *
          (G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) j) * (W ω i * W ω j) :=
      funext fun ω => by ring
    rw [heq_f]
    exact hij.integrable_mul hZi hWi
  have hexp_dot : (fun ω => ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) ⬝ᵥ W ω) ^ 2) =
      fun ω => ∑ i : Fin L, ∑ j : Fin L,
        ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) i * W ω i) *
          ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) j * W ω j) := by
    ext ω
    dsimp [dotProduct]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  let CM := covTrunc ψ M (v : ℝ) L
  have hEZ : ∀ i j : Fin L,
      ∫ ω, (G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) i *
        (G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) j ∂P =
      α * (G⁻¹ * CM * G⁻¹) i j := by
    intro i j
    have hexpZ : (fun ω => (G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) i *
          (G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) j) =
        fun ω => ∑ a : Fin L, ∑ b : Fin L, (G⁻¹ i a * G⁻¹ j b) *
          (truncScoreMain ψ e c ε M T ω a * truncScoreMain ψ e c ε M T ω b) := by
      ext ω
      simp only [mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hintZ : ∀ a b : Fin L, Integrable (fun ω => (G⁻¹ i a * G⁻¹ j b) *
        (truncScoreMain ψ e c ε M T ω a * truncScoreMain ψ e c ε M T ω b)) P :=
      fun a b => ((hS_mem2 a).integrable_mul (hS_mem2 b)).const_mul _
    rw [hexpZ, integral_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ => hintZ a b]
    have hsumZ : ∑ a : Fin L, ∫ ω, ∑ b : Fin L, (G⁻¹ i a * G⁻¹ j b) *
          (truncScoreMain ψ e c ε M T ω a * truncScoreMain ψ e c ε M T ω b) ∂P =
        ∑ a : Fin L, ∑ b : Fin L, (G⁻¹ i a * G⁻¹ j b) * (α * CM a b) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum Finset.univ fun b _ => hintZ a b]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, truncScoreMain_cov_eq he_meas he_indep he_law ψ c ε M T a b]
    rw [hsumZ]
    have hG_invT : (G⁻¹)ᵀ = G⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, popGram_transpose]
    have hG_inv_sym : ∀ r s : Fin L, G⁻¹ r s = G⁻¹ s r := fun r s => by
      have := congr_fun (congr_fun hG_invT s) r
      simpa [Matrix.transpose_apply] using this
    simp only [Matrix.mul_apply]
    calc ∑ a : Fin L, ∑ b : Fin L, (G⁻¹ i a * G⁻¹ j b) * (α * CM a b)
        = ∑ b : Fin L, ∑ a : Fin L, α * (G⁻¹ i a * CM a b * G⁻¹ b j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          rw [hG_inv_sym j b]; ring
      _ = α * ∑ b : Fin L, ∑ a : Fin L, G⁻¹ i a * CM a b * G⁻¹ b j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
      _ = α * ∑ b : Fin L, (∑ a : Fin L, G⁻¹ i a * CM a b) * G⁻¹ b j := by
          congr 1; refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
  have hEW : ∀ i j : Fin L, ∫ ω, W ω i * W ω j ∂P = CM i j := fun i j =>
    integral_truncFilter_mul he_meas he_indep he_law ψ M L (T : ℤ) i j
  have hdot_eq : ∫ ω, ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) ⬝ᵥ W ω) ^ 2 ∂P =
      α * ∑ i : Fin L, ∑ j : Fin L, (G⁻¹ * CM * G⁻¹) i j * CM j i := by
    rw [hexp_dot, integral_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hint_sq i j]
    calc ∑ i : Fin L, ∫ ω, ∑ j : Fin L,
          ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) i * W ω i) *
            ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) j * W ω j) ∂P
        = ∑ i : Fin L, ∑ j : Fin L,
            (∫ ω, (G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) i *
                (G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) j ∂P) *
              (∫ ω, W ω i * W ω j ∂P) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum Finset.univ fun j _ => hint_sq i j]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hij := hind.comp (measurable_pi_apply i |>.mul (measurable_pi_apply j))
            (measurable_pi_apply i |>.mul (measurable_pi_apply j))
          have heq_f : (fun ω => ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) i * W ω i) *
                ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) j * W ω j)) =
              fun ω => ((G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) i *
                (G⁻¹ *ᵥ truncScoreMain ψ e c ε M T ω) j) * (W ω i * W ω j) :=
            funext fun ω => by ring
          rw [heq_f]
          exact hij.integral_mul_eq_mul_integral
            ((hZ_meas i).mul (hZ_meas j)).aemeasurable.aestronglyMeasurable
            ((hW_meas i).mul (hW_meas j)).aemeasurable.aestronglyMeasurable
      _ = ∑ i : Fin L, ∑ j : Fin L, (α * (G⁻¹ * CM * G⁻¹) i j) * CM j i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hEZ i j, hEW i j]
          have hsym : CM i j = CM j i := by
            have := congr_fun (congr_fun (covTrunc_transpose ψ M (v : ℝ) L) j) i
            simpa [Matrix.transpose_apply] using this
          rw [hsym]
      _ = α * ∑ i : Fin L, ∑ j : Fin L, (G⁻¹ * CM * G⁻¹) i j * CM j i := by
          simp_rw [mul_assoc α, ← Finset.mul_sum]
  -- Express trace `∑ i j, (G⁻¹ * CM * G⁻¹) i j * CM j i = tr((1 + H)^2)` where `H = G⁻¹ * (CM - G)`.
  let E : Matrix (Fin L) (Fin L) ℝ := CM - G
  let H : Matrix (Fin L) (Fin L) ℝ := G⁻¹ * E
  let B : Matrix (Fin L) (Fin L) ℝ := G⁻¹ * CM
  have hG_floor : MinEigFloor G ((v : ℝ) / 4) := fun u =>
    (ingWei_popGram_spectral_bounds hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay
      hv.le L u).1
  have hG_det : IsUnit G.det :=
    (G.isUnit_iff_isUnit_det).mp (minEigFloor_posDef (popGram_transpose ψ (v : ℝ) L)
      (by positivity) hG_floor).isUnit
  have hB_eq : B = (1 : Matrix (Fin L) (Fin L) ℝ) + H := by
    have hCM_split : CM = G + E := by ext i j; simp [E]
    dsimp [B, H]
    rw [hCM_split, Matrix.mul_add, Matrix.nonsing_inv_mul _ hG_det]
  have htr_eq : ∑ i : Fin L, ∑ j : Fin L, (G⁻¹ * CM * G⁻¹) i j * CM j i =
      ∑ i : Fin L, (B * B) i i := by
    calc ∑ i : Fin L, ∑ j : Fin L, (G⁻¹ * CM * G⁻¹) i j * CM j i
        = ∑ i : Fin L, ∑ j : Fin L, ∑ k : Fin L, B i k * G⁻¹ k j * CM j i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [B, Matrix.mul_apply, Finset.sum_mul]
      _ = ∑ i : Fin L, ∑ k : Fin L, B i k * ∑ j : Fin L, G⁻¹ k j * CM j i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin L, ∑ k : Fin L, B i k * B k i := rfl
      _ = ∑ i : Fin L, (B * B) i i := by
          refine Finset.sum_congr rfl fun i _ => ?_; simp [Matrix.mul_apply]
  have htr_expand : ∑ i : Fin L, (B * B) i i - (L : ℝ) =
      2 * (∑ i : Fin L, H i i) + ∑ i : Fin L, ∑ j : Fin L, H i j * H j i := by
    have hBB : ∀ i : Fin L, (B * B) i i = 1 + 2 * H i i + (H * H) i i := fun i => by
      rw [hB_eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul]
      simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte]
      ring
    simp_rw [hBB, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hHH : ∑ i : Fin L, (H * H) i i = ∑ i : Fin L, ∑ j : Fin L, H i j * H j i := by
      refine Finset.sum_congr rfl fun i _ => ?_; simp [Matrix.mul_apply]
    rw [hHH]
    ring
  have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
  have hfrobG : frobNorm (G⁻¹) ≤ ((v : ℝ) / 4)⁻¹ * Real.sqrt L :=
    frobNorm_inv_le_of_minEigFloor (popGram_transpose ψ (v : ℝ) L) (by positivity) hG_floor
  have hfrobE : frobNorm E ≤ (L : ℝ) * (2 * (v : ℝ) * Cψ * ρ ^ M) := by
    have hsq : frobNormSq E ≤ ((L : ℝ) * (2 * (v : ℝ) * Cψ * ρ ^ M)) ^ 2 := by
      dsimp [frobNormSq]
      calc ∑ i : Fin L, ∑ j : Fin L, E i j ^ 2
          ≤ ∑ _i : Fin L, ∑ _j : Fin L, (2 * (v : ℝ) * Cψ * ρ ^ M) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hCov i j) 2
        _ = ((L : ℝ) * (2 * (v : ℝ) * Cψ * ρ ^ M)) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    calc frobNorm E
        = Real.sqrt (frobNormSq E) := rfl
      _ ≤ Real.sqrt (((L : ℝ) * (2 * (v : ℝ) * Cψ * ρ ^ M)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (L : ℝ) * (2 * (v : ℝ) * Cψ * ρ ^ M) :=
          Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg L) (by positivity [hρ0.le]))
  have hfrobH : frobNorm H ≤ (L : ℝ) * Real.sqrt L * (8 * Cψ * ρ ^ M) := by
    calc frobNorm H
        ≤ frobNorm (G⁻¹) * frobNorm E := frobNorm_mul_le _ _
      _ ≤ (((v : ℝ) / 4)⁻¹ * Real.sqrt L) * ((L : ℝ) * (2 * (v : ℝ) * Cψ * ρ ^ M)) :=
          mul_le_mul hfrobG hfrobE (Real.sqrt_nonneg _) (by positivity)
      _ = (L : ℝ) * Real.sqrt L * (8 * Cψ * ρ ^ M) := by field_simp [hv.ne']; ring
  have htr_diff_le : |∑ i : Fin L, (B * B) i i - (L : ℝ)| ≤
      2 * (L : ℝ) ^ 2 * (8 * Cψ * ρ ^ M) + (L : ℝ) ^ 3 * (8 * Cψ * ρ ^ M) ^ 2 := by
    rw [htr_expand]
    have h1 : |2 * ∑ i : Fin L, H i i| ≤ 2 * (L : ℝ) ^ 2 * (8 * Cψ * ρ ^ M) := by
      rw [abs_mul, abs_of_pos two_pos]
      calc 2 * |∑ i : Fin L, H i i|
          ≤ 2 * (Real.sqrt L * frobNorm H) :=
            mul_le_mul_of_nonneg_left (trace_abs_le_sqrt_frobNorm H) zero_le_two
        _ ≤ 2 * (Real.sqrt L * ((L : ℝ) * Real.sqrt L * (8 * Cψ * ρ ^ M))) := by
            gcongr
        _ = 2 * ((Real.sqrt L * Real.sqrt L) * (L : ℝ) * (8 * Cψ * ρ ^ M)) := by ring
        _ = 2 * (L : ℝ) ^ 2 * (8 * Cψ * ρ ^ M) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg L)]; ring
    have h2 : |∑ i : Fin L, ∑ j : Fin L, H i j * H j i| ≤ (L : ℝ) ^ 3 * (8 * Cψ * ρ ^ M) ^ 2 := by
      have hH_sq : frobNormSq H ≤ ((L : ℝ) * Real.sqrt L * (8 * Cψ * ρ ^ M)) ^ 2 := by
        rw [← Real.sq_sqrt (frobNormSq_nonneg H)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hfrobH 2
      have hrhs : ((L : ℝ) * Real.sqrt L * (8 * Cψ * ρ ^ M)) ^ 2 =
          (L : ℝ) ^ 3 * (8 * Cψ * ρ ^ M) ^ 2 := by
        calc ((L : ℝ) * Real.sqrt L * (8 * Cψ * ρ ^ M)) ^ 2
            = (L : ℝ) ^ 2 * (Real.sqrt L) ^ 2 * (8 * Cψ * ρ ^ M) ^ 2 := by ring
          _ = (L : ℝ) ^ 2 * (L : ℝ) * (8 * Cψ * ρ ^ M) ^ 2 := by
              rw [Real.sq_sqrt (Nat.cast_nonneg L)]
          _ = (L : ℝ) ^ 3 * (8 * Cψ * ρ ^ M) ^ 2 := by ring
      exact (trace_mul_abs_le_frobNormSq H).trans (hH_sq.trans_eq hrhs)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have _ := hρ1
  rw [hdot_eq, htr_eq, ← mul_sub, abs_mul, abs_of_nonneg hα_nn]
  exact mul_le_mul_of_nonneg_left htr_diff_le hα_nn

private lemma avg_innov_vecNorm_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ} (S : Finset ℕ) (denom : ℝ) (hden : 0 < denom)
    (f : ℕ → Fin L → Ω → ℝ) (hf_mem : ∀ t ∈ S, ∀ i : Fin L, MemLp (f t i) 4 P)
    {B : ℝ} (hB : 0 ≤ B) (hf_int : ∀ t ∈ S, ∀ i : Fin L, ∫ ω, f t i ω ^ 4 ∂P ≤ B) :
    MemLp (fun ω => vecNorm (fun i => (∑ t ∈ S, f t i ω) / denom)) 4 P ∧
    ∫ ω, vecNorm (fun i => (∑ t ∈ S, f t i ω) / denom) ^ 4 ∂P ≤
      (L : ℝ) ^ 2 * ((S.card : ℝ) / denom) ^ 4 * B := by
  let vω : Ω → Fin L → ℝ := fun ω i => (∑ t ∈ S, f t i ω) / denom
  have hv_mem : ∀ i : Fin L, MemLp (fun ω => vω ω i) 4 P := fun i => by
    have h1 : MemLp (fun ω => denom⁻¹ * ∑ t ∈ S, f t i ω) 4 P :=
      (memLp_finsetSum S fun t ht => hf_mem t ht i).const_mul _
    have h2 : (fun ω => vω ω i) = fun ω => denom⁻¹ * ∑ t ∈ S, f t i ω :=
      funext fun ω => by dsimp [vω]; rw [div_eq_inv_mul]
    rwa [h2]
  have hvec_mem : MemLp (fun ω => vecNorm (vω ω)) 4 P := by
    have hmeas : AEStronglyMeasurable (fun ω => vecNorm (vω ω)) P :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (memLp_finsetSum Finset.univ fun i _ =>
          memLp_mul_of_memLp_two_mul two_pos (hv_mem i) (hv_mem i)).aestronglyMeasurable
    have hdom : MemLp (fun ω => ∑ i : Fin L, |vω ω i|) 4 P :=
      memLp_finsetSum _ fun i _ => (hv_mem i).abs
    refine hdom.mono hmeas (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (vecNorm_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    have hsq : vecNorm (vω ω) ^ 2 ≤ (∑ i : Fin L, |vω ω i|) ^ 2 := by
      rw [vecNorm_sq]
      calc vω ω ⬝ᵥ vω ω
          = ∑ i : Fin L, |vω ω i| * |vω ω i| := by
            dsimp [dotProduct]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← sq, ← sq_abs, sq]
        _ ≤ (∑ i : Fin L, |vω ω i|) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun j : Fin L => |vω ω j|)
                (fun j _ => abs_nonneg _) (Finset.mem_univ i))
              (abs_nonneg _)
    rw [← Real.sqrt_sq (vecNorm_nonneg _),
      ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  refine ⟨hvec_mem, ?_⟩
  have hB0 : 0 ≤ (L : ℝ) ^ 2 * ((S.card : ℝ) / denom) ^ 4 * B :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hden.le) 4)) hB
  by_cases hScard : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hScard
    calc ∫ ω, vecNorm (vω ω) ^ 4 ∂P
        = 0 := by simp [vω, hSe, vecNorm, dotProduct]
      _ ≤ (L : ℝ) ^ 2 * ((S.card : ℝ) / denom) ^ 4 * B := hB0
  have hSpos : 0 < S.card := Nat.pos_of_ne_zero hScard
  have hS_rpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSpos
  have hint4 : ∀ i : Fin L, Integrable (fun ω => vω ω i ^ 4) P :=
    fun i => integrable_pow_of_memLp (hv_mem i)
  have hpt : ∀ ω : Ω, vecNorm (vω ω) ^ 4 ≤ (L : ℝ) * ∑ i : Fin L, vω ω i ^ 4 :=
    fun ω => vecNorm_pow_four_le (vω ω)
  have hpt_avg : ∀ (i : Fin L) (ω : Ω), vω ω i ^ 4 ≤
      ((S.card : ℝ) / denom) ^ 4 * ((∑ t ∈ S, f t i ω ^ 4) / (S.card : ℝ)) := fun i ω => by
    have hfactor : vω ω i = ((S.card : ℝ) / denom) * ((∑ t ∈ S, f t i ω) / (S.card : ℝ)) := by
      dsimp [vω]; field_simp [hS_rpos.ne', hden.ne']
    have habs_avg : ((∑ t ∈ S, f t i ω) / (S.card : ℝ)) ^ 4 ≤
        ((∑ t ∈ S, |f t i ω|) / (S.card : ℝ)) ^ 4 := by
      have h4eq : ∀ r : ℝ, r ^ 4 = |r| ^ 4 := fun r => by
        rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, ← sq_abs r]; ring
      rw [h4eq ((∑ t ∈ S, f t i ω) / (S.card : ℝ))]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
      rw [abs_div, abs_of_pos hS_rpos]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ S) hS_rpos.le
    rw [hfactor, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (habs_avg.trans (finite_avg_pow_four_le S hSpos (fun t => f t i ω))) (by positivity)
  have hint_avg : ∀ i : Fin L, Integrable (fun ω =>
      ((S.card : ℝ) / denom) ^ 4 * ((∑ t ∈ S, f t i ω ^ 4) / (S.card : ℝ))) P := fun i =>
    ((integrable_finsetSum S fun t ht =>
      integrable_pow_of_memLp (hf_mem t ht i)).div_const _).const_mul _
  have hv_int_le : ∀ i : Fin L, ∫ ω, vω ω i ^ 4 ∂P ≤ ((S.card : ℝ) / denom) ^ 4 * B := fun i => by
    calc ∫ ω, vω ω i ^ 4 ∂P
        ≤ ∫ ω, ((S.card : ℝ) / denom) ^ 4 *
            ((∑ t ∈ S, f t i ω ^ 4) / (S.card : ℝ)) ∂P :=
          integral_mono (hint4 i) (hint_avg i) (hpt_avg i)
      _ = ((S.card : ℝ) / denom) ^ 4 *
            ((∑ t ∈ S, ∫ ω, f t i ω ^ 4 ∂P) / (S.card : ℝ)) := by
          rw [integral_const_mul, integral_div,
            integral_finsetSum S fun t ht => integrable_pow_of_memLp (hf_mem t ht i)]
      _ ≤ ((S.card : ℝ) / denom) ^ 4 * ((∑ _t ∈ S, B) / (S.card : ℝ)) := by
          gcongr with t ht
          exact hf_int t ht i
      _ = ((S.card : ℝ) / denom) ^ 4 * B := by
          simp [Finset.sum_const, nsmul_eq_mul, hS_rpos.ne']
  calc ∫ ω, vecNorm (vω ω) ^ 4 ∂P
      ≤ ∫ ω, (L : ℝ) * ∑ i : Fin L, vω ω i ^ 4 ∂P :=
        integral_mono (integrable_pow_of_memLp hvec_mem)
          ((integrable_finsetSum Finset.univ fun i _ => hint4 i).const_mul _) hpt
    _ = (L : ℝ) * ∑ i : Fin L, ∫ ω, vω ω i ^ 4 ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hint4 i]
    _ ≤ (L : ℝ) * ∑ _i : Fin L, ((S.card : ℝ) / denom) ^ 4 * B := by
        gcongr with i _
        exact hv_int_le i
    _ = (L : ℝ) ^ 2 * ((S.card : ℝ) / denom) ^ 4 * B := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma minEigFloor_inv_dot_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ} {G : Matrix (Fin L) (Fin L) ℝ} {cG : ℝ}
    (hSymm : Gᵀ = G) (hcG : 0 < cG) (hFloor : MinEigFloor G cG)
    {w z : Ω → Fin L → ℝ}
    (hw_mem : MemLp (fun ω => vecNorm (w ω)) 4 P)
    (hz_mem : MemLp (fun ω => vecNorm (z ω)) 4 P)
    (hdot_meas : AEStronglyMeasurable (fun ω => (G⁻¹ *ᵥ w ω) ⬝ᵥ z ω) P) :
    MemLp (fun ω => (G⁻¹ *ᵥ w ω) ⬝ᵥ z ω) 2 P ∧
    ∫ ω, ((G⁻¹ *ᵥ w ω) ⬝ᵥ z ω) ^ 2 ∂P ≤
      (cG⁻¹) ^ 2 * Real.sqrt (∫ ω, vecNorm (w ω) ^ 4 ∂P) *
        Real.sqrt (∫ ω, vecNorm (z ω) ^ 4 ∂P) := by
  have hprod_mem : MemLp (fun ω => cG⁻¹ * (vecNorm (w ω) * vecNorm (z ω))) 2 P :=
    (memLp_mul_of_memLp_two_mul two_pos hw_mem hz_mem).const_mul _
  have hpt : ∀ ω : Ω, |((G⁻¹ *ᵥ w ω) ⬝ᵥ z ω)| ≤ cG⁻¹ * (vecNorm (w ω) * vecNorm (z ω)) := fun ω => by
    have h1 := dotProduct_le_vecNorm_mul (G⁻¹ *ᵥ w ω) (z ω)
    have h2 := minEigFloor_inv_mulVec_norm_le hSymm hcG hFloor (w ω)
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (vecNorm_nonneg (z ω))).trans_eq
      (mul_assoc _ _ _))
  have hdot_mem : MemLp (fun ω => (G⁻¹ *ᵥ w ω) ⬝ᵥ z ω) 2 P := by
    refine hprod_mem.mono hdot_meas (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hcG.le)
        (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)))]
    exact hpt ω
  refine ⟨hdot_mem, ?_⟩
  have hpt_sq : ∀ ω : Ω, ((G⁻¹ *ᵥ w ω) ⬝ᵥ z ω) ^ 2 ≤
      (cG⁻¹) ^ 2 * (vecNorm (w ω) ^ 2 * vecNorm (z ω) ^ 2) := fun ω => by
    have h1 : ((G⁻¹ *ᵥ w ω) ⬝ᵥ z ω) ^ 2 ≤
        (cG⁻¹ * (vecNorm (w ω) * vecNorm (z ω))) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt ω) 2
    exact h1.trans_eq (by ring)
  have hint_rhs : Integrable (fun ω =>
      (cG⁻¹) ^ 2 * (vecNorm (w ω) ^ 2 * vecNorm (z ω) ^ 2)) P :=
    ((integrable_pow_of_memLp (memLp_mul_of_memLp_two_mul two_pos hw_mem hz_mem)).congr
      (ae_of_all _ fun ω => by dsimp only; ring)).const_mul _
  calc ∫ ω, ((G⁻¹ *ᵥ w ω) ⬝ᵥ z ω) ^ 2 ∂P
      ≤ ∫ ω, (cG⁻¹) ^ 2 * (vecNorm (w ω) ^ 2 * vecNorm (z ω) ^ 2) ∂P :=
        integral_mono (integrable_pow_of_memLp hdot_mem) hint_rhs hpt_sq
    _ = (cG⁻¹) ^ 2 * ∫ ω, vecNorm (w ω) ^ 2 * vecNorm (z ω) ^ 2 ∂P :=
        integral_const_mul _ _
    _ ≤ (cG⁻¹) ^ 2 * (Real.sqrt (∫ ω, vecNorm (w ω) ^ 4 ∂P) *
          Real.sqrt (∫ ω, vecNorm (z ω) ^ 4 ∂P)) :=
        mul_le_mul_of_nonneg_left (integral_sq_prod_le hw_mem hz_mem) (sq_nonneg _)
    _ = (cG⁻¹) ^ 2 * Real.sqrt (∫ ω, vecNorm (w ω) ^ 4 ∂P) *
          Real.sqrt (∫ ω, vecNorm (z ω) ^ 4 ∂P) := by ring

private lemma lagVec_vecNorm_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (y : ℤ → Ω → ℝ) (hy_mem : ∀ t, MemLp (y t) 4 P)
    {B : ℝ} (hB : 0 ≤ B) (hy_int : ∀ t, ∫ ω, y t ω ^ 4 ∂P ≤ B) (L : ℕ) (t : ℤ) :
    MemLp (fun ω => vecNorm (lagVec y L t ω)) 4 P ∧
    ∫ ω, vecNorm (lagVec y L t ω) ^ 4 ∂P ≤ (L : ℝ) ^ 2 * B := by
  have hy_mem_8 : ∀ s, MemLp (y s) 4 P := hy_mem
  have hv_mem : MemLp (fun ω => vecNorm (lagVec y L t ω)) 4 P := by
    have hmeas : AEStronglyMeasurable (fun ω => vecNorm (lagVec y L t ω)) P :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (memLp_finsetSum Finset.univ fun i _ =>
          memLp_mul_of_memLp_two_mul two_pos (hy_mem _) (hy_mem _)).aestronglyMeasurable
    have hdom : MemLp (fun ω => ∑ i : Fin L, |lagVec y L t ω i|) 4 P :=
      memLp_finsetSum _ fun i _ => (hy_mem _).abs
    refine hdom.mono hmeas (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (vecNorm_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    have hsq : vecNorm (lagVec y L t ω) ^ 2 ≤ (∑ i : Fin L, |lagVec y L t ω i|) ^ 2 := by
      rw [vecNorm_sq]
      calc lagVec y L t ω ⬝ᵥ lagVec y L t ω
          = ∑ i : Fin L, |lagVec y L t ω i| * |lagVec y L t ω i| := by
            dsimp [dotProduct]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← sq, ← sq_abs, sq]
        _ ≤ (∑ i : Fin L, |lagVec y L t ω i|) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun j : Fin L => |lagVec y L t ω j|)
                (fun j _ => abs_nonneg _) (Finset.mem_univ i))
              (abs_nonneg _)
    rw [← Real.sqrt_sq (vecNorm_nonneg _),
      ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have _ := hy_mem_8
  refine ⟨hv_mem, ?_⟩
  by_cases hL0 : L = 0
  · subst hL0
    have hB0 : 0 ≤ ((0 : ℕ) : ℝ) ^ 2 * B := mul_nonneg (sq_nonneg _) hB
    calc ∫ ω, vecNorm (lagVec y 0 t ω) ^ 4 ∂P = 0 := by simp [vecNorm, dotProduct]
      _ ≤ ((0 : ℕ) : ℝ) ^ 2 * B := hB0
  have hint4 : ∀ i : Fin L, Integrable (fun ω => lagVec y L t ω i ^ 4) P :=
    fun i => integrable_pow_of_memLp (hy_mem _)
  calc ∫ ω, vecNorm (lagVec y L t ω) ^ 4 ∂P
      ≤ ∫ ω, (L : ℝ) * ∑ i : Fin L, lagVec y L t ω i ^ 4 ∂P :=
        integral_mono (integrable_pow_of_memLp hv_mem)
          ((integrable_finsetSum Finset.univ fun i _ => hint4 i).const_mul _)
          (fun ω => vecNorm_pow_four_le _)
    _ = (L : ℝ) * ∑ i : Fin L, ∫ ω, lagVec y L t ω i ^ 4 ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hint4 i]
    _ ≤ (L : ℝ) * ∑ _i : Fin L, B := by
        gcongr with i _; exact hy_int _
    _ = (L : ℝ) ^ 2 * B := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma ingWei_leading_sizes_and_tail {ρ c ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : 0 < c) (hε : 0 < ε) :
    let C_M : ℝ := 6 / Real.log (1 / ρ)
    let M : ℕ → ℕ := fun T => Nat.ceil (C_M * Real.log T)
    let L : ℕ → ℕ := ingWeiLag c
    let K : ℕ → ℕ := ingWeiOrigin ε
    let N : ℕ → ℕ := ingWeiSampleSize ε
    let T_cut : ℕ → ℕ := fun T => T - (L T + M T + 2)
    ∀ᶠ T : ℕ in atTop,
      ρ ^ M T ≤ (T : ℝ) ^ (-6 : ℝ) ∧
      1 ≤ L T ∧ 1 ≤ M T ∧ L T + M T + 2 ≤ T ∧ K T ≤ T_cut T ∧
      (T : ℝ) / 2 ≤ (N T : ℝ) ∧ (L T : ℝ) ≤ 2 * c * (T : ℝ) ^ (1 / 4 : ℝ) ∧
      (L T + M T + 2 : ℝ) ≤ (2 * c + 2 * C_M + 2) * (T : ℝ) ^ (1 / 4 : ℝ) := by
  have hlogρ_pos : 0 < Real.log (1 / ρ) := Real.log_pos (one_lt_one_div hρ0 hρ1)
  let C_M : ℝ := 6 / Real.log (1 / ρ)
  have hCM : 0 < C_M := div_pos (by norm_num) hlogρ_pos
  let M : ℕ → ℕ := fun T => Nat.ceil (C_M * Real.log T)
  let L : ℕ → ℕ := ingWeiLag c
  let K : ℕ → ℕ := ingWeiOrigin ε
  let N : ℕ → ℕ := ingWeiSampleSize ε
  let T_cut : ℕ → ℕ := fun T => T - (L T + M T + 2)
  have hρM_tail : ∀ᶠ T : ℕ in atTop, ρ ^ M T ≤ (T : ℝ) ^ (-6 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with T hT2
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hM_ge : C_M * Real.log T ≤ M T := Nat.le_ceil _
    have hlogρ_ne : Real.log ρ ≠ 0 := (Real.log_neg hρ0 hρ1).ne
    have hlog_inv : Real.log (1 / ρ) = -Real.log ρ := by rw [one_div, Real.log_inv]
    calc ρ ^ M T
        = Real.exp ((M T : ℝ) * Real.log ρ) := by
          rw [← Real.rpow_natCast ρ (M T), Real.rpow_def_of_pos hρ0]; ring_nf
      _ ≤ Real.exp (C_M * Real.log T * Real.log ρ) := by
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonpos_right hM_ge (Real.log_neg hρ0 hρ1).le
      _ = Real.exp (Real.log T * (-6 : ℝ)) := by
          congr 1; dsimp [C_M]; rw [hlog_inv]; field_simp [hlogρ_ne]
      _ = (T : ℝ) ^ (-6 : ℝ) := (Real.rpow_def_of_pos hTpos (-6 : ℝ)).symm
  have hK_small : ∀ᶠ T : ℕ in atTop, (K T : ℝ) ≤ (T : ℝ) / 4 := by
    filter_upwards [(ingWeiOrigin_div_tendsto_zero hε).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)), eventually_ge_atTop 1] with T h1 hT1
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    rw [div_le_iff₀ hTpos] at h1
    linarith
  have hM_small : ∀ᶠ T : ℕ in atTop, (M T : ℝ) ≤ 2 * C_M * Real.log T := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp (1 / C_M)) + 2)] with T hT
    have hlog : 1 ≤ C_M * Real.log T := by
      have h1 : Real.exp (1 / C_M) < T := by
        calc Real.exp (1 / C_M) ≤ Nat.ceil (Real.exp (1 / C_M)) := Nat.le_ceil _
          _ < T := by exact_mod_cast (by omega : Nat.ceil (Real.exp (1 / C_M)) < T)
      have hlt : 1 / C_M < Real.log T := by
        rw [← Real.log_exp (1 / C_M)]; exact Real.log_lt_log (Real.exp_pos _) h1
      rw [div_lt_iff₀ hCM] at hlt
      linarith
    calc (M T : ℝ) ≤ C_M * Real.log T + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      _ ≤ 2 * C_M * Real.log T := by linarith
  filter_upwards [hρM_tail, ingWeiLag_ge_one hc, ingWeiLag_le_mul_log hc,
    ingWeiSampleSize_ge_half hε, hK_small, hM_small,
    log_le_rpow_eventually (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_ge_atTop (Nat.ceil ((8 * c + 8 * C_M + 8) ^ (4 / 3 : ℝ)) + 4)]
    with T hρM hL1 hLlog hNhalf hK4 hMlog hlog_rpow hTbig
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hlog_ge : 1 ≤ (T : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
  have hM1 : 1 ≤ M T := by
    have hexp : 1 < T := by omega
    exact Nat.one_le_ceil_iff.mpr (mul_pos hCM (Real.log_pos (by exact_mod_cast hexp)))
  have hLM_rpow : (L T + M T + 2 : ℝ) ≤ (2 * c + 2 * C_M + 2) * (T : ℝ) ^ (1 / 4 : ℝ) := by
    calc (L T + M T + 2 : ℝ) ≤ 2 * c * Real.log T + 2 * C_M * Real.log T + 2 := by linarith
      _ ≤ 2 * c * (T : ℝ) ^ (1 / 4 : ℝ) + 2 * C_M * (T : ℝ) ^ (1 / 4 : ℝ) +
            2 * (T : ℝ) ^ (1 / 4 : ℝ) := by
          gcongr; linarith
      _ = (2 * c + 2 * C_M + 2) * (T : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hbig_bound : (2 * c + 2 * C_M + 2) * (T : ℝ) ^ (1 / 4 : ℝ) ≤ (T : ℝ) / 4 := by
    have hpow : (8 * c + 8 * C_M + 8 : ℝ) ^ (4 / 3 : ℝ) ≤ T := by
      calc (8 * c + 8 * C_M + 8 : ℝ) ^ (4 / 3 : ℝ)
          ≤ Nat.ceil ((8 * c + 8 * C_M + 8 : ℝ) ^ (4 / 3 : ℝ)) := Nat.le_ceil _
        _ ≤ T := by
            exact_mod_cast (by omega : Nat.ceil ((8 * c + 8 * C_M + 8 : ℝ) ^ (4 / 3 : ℝ)) ≤ T)
    have h34 : (8 * c + 8 * C_M + 8 : ℝ) ≤ (T : ℝ) ^ (3 / 4 : ℝ) := by
      calc (8 * c + 8 * C_M + 8 : ℝ)
          = ((8 * c + 8 * C_M + 8 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (T : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right h34 (Real.rpow_nonneg hTpos.le (1 / 4 : ℝ))
    rw [← Real.rpow_add hTpos] at hmul
    norm_num at hmul
    linarith
  have hCut_real : (L T + M T + 2 : ℝ) ≤ (T : ℝ) / 4 := hLM_rpow.trans hbig_bound
  have hCut_nat : L T + M T + 2 ≤ T := by
    have : (L T + M T + 2 : ℝ) ≤ T := by linarith
    exact_mod_cast this
  have hK_cut : K T ≤ T_cut T := by
    dsimp [T_cut]
    have : (K T : ℝ) + (L T + M T + 2 : ℝ) ≤ T := by linarith
    have : K T + (L T + M T + 2) ≤ T := by exact_mod_cast this
    omega
  have hLrpow : (L T : ℝ) ≤ 2 * c * (T : ℝ) ^ (1 / 4 : ℝ) := by
    calc (L T : ℝ) ≤ 2 * c * Real.log T := hLlog
      _ ≤ 2 * c * (T : ℝ) ^ (1 / 4 : ℝ) := by gcongr
  exact ⟨hρM, hL1, hM1, hCut_nat, hK_cut, hNhalf, hLrpow, hLM_rpow⟩

private lemma ingWei_truncFilter_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {ψ : ℕ → ℝ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|)) (M : ℕ) (s : ℤ) :
    ∫ ω, truncFilter ψ e M s ω ^ 4 ∂P ≤
      16 * ((v : ℝ) * (1 - ρ ^ 2)⁻¹) ^ 2 * gaussStdMoment 4 := by
  let Cψ : ℝ := (1 - ρ ^ 2)⁻¹
  have hmom := exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ
  have h4_le : ∀ a b : ℝ, (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := fun a b => by
    have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
    have h2 : (a - b) ^ 4 ≤ 4 * (a ^ 2 + b ^ 2) ^ 2 := by
      calc (a - b) ^ 4 = ((a - b) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
        _ = 4 * (a ^ 2 + b ^ 2) ^ 2 := by ring
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  let xE := exactFilter ψ e
  let xM := truncFilter ψ e M
  have hxE_mem : MemLp (xE s) 4 P := memLp_exactFilter_pow he_meas he_indep he_law hψ_summ s 4
  have hxM_mem : MemLp (xM s) 4 P :=
    memLp_finsetSum _ fun k _ => (memLp_pow_of_hasLaw_gaussianReal (he_law _) 4).const_mul _
  have hr_mem : MemLp (fun ω => xE s ω - xM s ω) 4 P := hxE_mem.sub hxM_mem
  have hint_xE4 : Integrable (fun ω => xE s ω ^ 4) P := integrable_pow_of_memLp hxE_mem
  have hint_r4 : Integrable (fun ω => (xE s ω - xM s ω) ^ 4) P := integrable_pow_of_memLp hr_mem
  have hxE4_le : ∫ ω, xE s ω ^ 4 ∂P ≤ ((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4 := by
    simpa [xE, Cψ] using hmom.1 2 s
  have hr4_le : ∫ ω, (xE s ω - xM s ω) ^ 4 ∂P ≤ ((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4 := by
    have h1 := hmom.2.1 M 2 s
    have hρ_le : ρ ^ (2 * M) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
    calc ∫ ω, (xE s ω - xM s ω) ^ 4 ∂P
        ≤ ((v : ℝ) * Cψ * ρ ^ (2 * M)) ^ 2 * gaussStdMoment 4 := by simpa [xE, xM, Cψ] using h1
      _ ≤ ((v : ℝ) * Cψ * 1) ^ 2 * gaussStdMoment 4 := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀
            (mul_nonneg (mul_nonneg v.2 hCψ_nn) (pow_nonneg hρ0.le _))
            (mul_le_mul_of_nonneg_left hρ_le (mul_nonneg v.2 hCψ_nn)) 2)
            (gaussStdMoment_even_nonneg 2)
      _ = ((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4 := by ring
  calc ∫ ω, xM s ω ^ 4 ∂P
      ≤ ∫ ω, 8 * (xE s ω ^ 4 + (xE s ω - xM s ω) ^ 4) ∂P :=
        integral_mono (integrable_pow_of_memLp hxM_mem) ((hint_xE4.add hint_r4).const_mul _)
          fun ω => by simpa [xM] using h4_le (xE s ω) (xE s ω - xM s ω)
    _ = 8 * (∫ ω, xE s ω ^ 4 ∂P + ∫ ω, (xE s ω - xM s ω) ^ 4 ∂P) := by
        rw [integral_const_mul, integral_add hint_xE4 hint_r4]
    _ ≤ 8 * (((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4 + ((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4) := by
        gcongr
    _ = 16 * ((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4 := by ring

private lemma ingWei_e_mul_pow_four_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    (y : ℤ → Ω → ℝ) (hy_set : ∀ t : ℤ,
      Measurable[⨆ s ∈ Set.Iic t, MeasurableSpace.comap (e s) inferInstance] (y t))
    (hy_mem4 : ∀ t : ℤ, MemLp (y t) 4 P) (t s : ℤ) (hs : s ≤ t) :
    ∫ ω, (e (t + 1) ω * y s ω) ^ 4 ∂P =
      ((v : ℝ) ^ 2 * gaussStdMoment 4) * ∫ ω, y s ω ^ 4 ∂P := by
  have hind : IndepFun (fun ω => e (t + 1) ω ^ 4) (fun ω => y s ω ^ 4) P := by
    refine indepFun_of_measurable_disjoint_e he_meas he_indep
      (S := {t + 1}) (T := Set.Iic s) (Set.disjoint_singleton_left.mpr (by simp; omega)) ?_ ?_
    · exact (Measurable.of_comap_le (le_iSup₂ (f := fun u _ =>
        MeasurableSpace.comap (e u) inferInstance) (t + 1) (Set.mem_singleton _))).pow_const 4
    · exact (hy_set s).pow_const 4
  have hmul : (fun ω => (e (t + 1) ω * y s ω) ^ 4) =
      fun ω => e (t + 1) ω ^ 4 * y s ω ^ 4 := funext fun ω => by ring
  have he4 : ∫ ω, e (t + 1) ω ^ 4 ∂P = (v : ℝ) ^ 2 * gaussStdMoment 4 := by
    simpa using integral_hasLaw_gaussianReal_even (he_law (t + 1)) 2
  rw [hmul, hind.integral_fun_mul_eq_mul_integral
    ((he_meas _).pow_const 4).aemeasurable.aestronglyMeasurable
    ((hy_mem4 s).aestronglyMeasurable.pow 4), he4]

private lemma ingWei_leading_f0_tend {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    let C_M : ℝ := 6 / Real.log (1 / ρ)
    let M : ℕ → ℕ := fun T => Nat.ceil (C_M * Real.log T)
    let L : ℕ → ℕ := ingWeiLag c
    let f0 : ℕ → Ω → ℝ := fun T ω =>
      ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ truncScoreMain ψ e c ε (M T) T ω) ⬝ᵥ
        lagVec (truncFilter ψ e (M T)) (L T) (T : ℤ) ω
    (∀ᶠ T : ℕ in atTop, MemLp (f0 T) 2 P) ∧
    Tendsto (fun T : ℕ => (T : ℝ) / ((v : ℝ) * (L T : ℝ)) * ∫ ω, f0 T ω ^ 2 ∂P) atTop (𝓝 1) := by
  intro C_M M L f0
  let Cψ : ℝ := (1 - ρ ^ 2)⁻¹
  let K : ℕ → ℕ := ingWeiOrigin ε
  let N : ℕ → ℕ := ingWeiSampleSize ε
  let T_cut : ℕ → ℕ := fun T => T - (L T + M T + 2)
  let scale : ℕ → ℝ := fun T => (T : ℝ) / ((v : ℝ) * (L T : ℝ))
  have hlogρ_pos : 0 < Real.log (1 / ρ) := Real.log_pos (one_lt_one_div hρ0 hρ1)
  have hCψ_pos : 0 < Cψ := inv_pos.mpr (by nlinarith)
  have h_sizes := ingWei_leading_sizes_and_tail hρ0 hρ1 hc hε
  dsimp only at h_sizes
  have hmom := exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ
  have hG_floor : ∀ T : ℕ, MinEigFloor (popGram ψ (v : ℝ) (L T)) ((v : ℝ) / 4) := fun T u =>
    (ingWei_popGram_spectral_bounds hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay
      hv.le (L T) u).1
  have he_mem8 : ∀ s : ℤ, MemLp (e s) 8 P :=
    fun s => memLp_pow_of_hasLaw_gaussianReal (he_law s) 8
  have hxM_mem8 : ∀ T : ℕ, ∀ s : ℤ, MemLp (truncFilter ψ e (M T) s) 8 P := fun T s =>
    memLp_finsetSum _ fun k _ => (he_mem8 _).const_mul _
  let Be : ℝ := (v : ℝ) ^ 2 * gaussStdMoment 4
  let Bx : ℝ := ((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4
  let Bprod : ℝ := 16 * Be * Bx
  have hBe_nn : 0 ≤ Be := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
  have hBprod_nn : 0 ≤ Bprod := by
    have : 0 ≤ Bx := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
    dsimp [Bprod]; positivity
  have hf0_mem : ∀ᶠ T : ℕ in atTop, MemLp (f0 T) 2 P := by
    filter_upwards [h_sizes] with T hsz
    have hNpos : (0 : ℝ) < N T := by
      have hTpos : (0 : ℝ) < T := by
        exact_mod_cast (by have := hsz.2.2.2.1; have := hsz.2.1; omega : 0 < T)
      linarith [hsz.2.2.2.2.2.1]
    have hBx_nn : 0 ≤ Bx := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
    have hw := avg_innov_vecNorm_pow_four_le (Finset.Ico (K T) (T_cut T)) (N T : ℝ) hNpos
      (fun t (i : Fin (L T)) ω => e ((t : ℤ) + 1) ω * truncFilter ψ e (M T) ((t : ℤ) - i) ω)
      (fun t _ i => memLp_mul_of_memLp_two_mul (by norm_num) (he_mem8 _) (hxM_mem8 T _))
      hBprod_nn (fun t _ i => by
        have hind_eq := ingWei_e_mul_pow_four_eq he_meas he_indep he_law (truncFilter ψ e (M T))
          (fun u => measurable_truncFilter_set ψ (M T) u (Set.Iic u) fun k _ => by
            simp only [Set.mem_Iic]; omega)
          (fun u => (hxM_mem8 T u).mono_exponent (by norm_num)) (t : ℤ) ((t : ℤ) - i) (by omega)
        have hxm4 := ingWei_truncFilter_pow_four_le he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ
          (M T) ((t : ℤ) - i)
        rw [hind_eq]
        exact (mul_le_mul_of_nonneg_left hxm4 hBe_nn).trans_eq (by simp [Bprod, Be, Bx, Cψ]; ring))
    have hz := lagVec_vecNorm_pow_four_le (truncFilter ψ e (M T))
      (fun u => (hxM_mem8 T u).mono_exponent (by norm_num))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hBx_nn)
      (fun u => (ingWei_truncFilter_pow_four_le he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ (M T) u).trans_eq
        (by dsimp [Bx, Cψ]; ring))
      (L T) (T : ℤ)
    have hdot_meas : AEStronglyMeasurable (f0 T) P := by
      refine (Finset.measurable_sum _ fun i _ => ?_).aestronglyMeasurable
      have hm1 : Measurable (fun ω => ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ
          truncScoreMain ψ e c ε (M T) T ω) i) := by
        simp only [mulVec, dotProduct]
        exact Finset.measurable_sum _ fun j _ => measurable_const.mul
          ((Finset.measurable_sum _ fun _ _ => (he_meas _).mul
            (measurable_truncFilter ψ he_meas (M T) _)).div_const _)
      exact hm1.mul (measurable_truncFilter ψ he_meas (M T) _)
    exact (minEigFloor_inv_dot_sq_integral_le (popGram_transpose ψ (v : ℝ) (L T))
      (by positivity) (hG_floor T) hw.1 hz.1 hdot_meas).1
  have hcov_diff : ∀ T : ℕ, ∀ i j : Fin (L T),
      |covTrunc ψ (M T) (v : ℝ) (L T) i j - popGram ψ (v : ℝ) (L T) i j| ≤
        2 * (v : ℝ) * Cψ * ρ ^ (M T) := fun T i j => by
    have h1 := integral_truncFilter_mul he_meas he_indep he_law ψ (M T) (L T) (T : ℤ) i j
    have h2 := cov_exactFilter he_meas he_indep he_law hψ_summ
      (fun _ => Filter.EventuallyEq.rfl) ((T : ℤ) - i) ((T : ℤ) - j)
    have hdiff : ((T : ℤ) - j) - ((T : ℤ) - i) = (i : ℤ) - (j : ℤ) := by ring
    rw [hdiff] at h2
    have h3 := hmom.2.2 (M T) ((T : ℤ) - i) ((T : ℤ) - j)
    rw [abs_sub_comm] at h3
    simpa [popGram, h1, h2] using h3
  have h_ratio_tend : Tendsto (fun T : ℕ =>
      (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / ((N T : ℝ) ^ 2)) atTop (𝓝 1) := by
    have herr_tend : Tendsto (fun T : ℕ => (L T + M T + 2 : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun T : ℕ =>
          2 * (2 * c + 2 * C_M + 2) * (T : ℝ) ^ (-3 / 4 : ℝ)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
          tendsto_natCast_atTop_atTop
        simpa [neg_div, Function.comp_def] using tendsto_const_nhds.mul h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (eventually_ge_atTop 1 |>.mono fun _ _ => by positivity) ?_
      filter_upwards [h_sizes, eventually_ge_atTop 1] with T hsz hT1
      have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
      have hcomb : (T : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) = (T : ℝ) ^ (-3 / 4 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
        rw [← Real.rpow_sub hTpos]; congr 1; norm_num
      calc (L T + M T + 2 : ℝ) / (T : ℝ)
          ≤ (2 * c + 2 * C_M + 2) * (T : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) :=
            div_le_div_of_nonneg_right hsz.2.2.2.2.2.2.2 hTpos.le
        _ = (2 * c + 2 * C_M + 2) * (T : ℝ) ^ (-3 / 4 : ℝ) := by rw [mul_div_assoc, hcomb]
        _ ≤ 2 * (2 * c + 2 * C_M + 2) * (T : ℝ) ^ (-3 / 4 : ℝ) := by
            have hc_nn : 0 ≤ 2 * c + 2 * C_M + 2 := by positivity
            nlinarith [Real.rpow_nonneg hTpos.le (-3 / 4 : ℝ)]
    have herrN_tend : Tendsto (fun T : ℕ => (L T + M T + 2 : ℝ) / (N T : ℝ)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun T : ℕ => 2 * ((L T + M T + 2 : ℝ) / (T : ℝ))) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul herr_tend
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (eventually_ge_atTop 1 |>.mono fun _ _ => by positivity) ?_
      filter_upwards [h_sizes, eventually_ge_atTop 1] with T hsz hT1
      have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
      calc (L T + M T + 2 : ℝ) / (N T : ℝ)
          ≤ (L T + M T + 2 : ℝ) / ((T : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsz.2.2.2.2.2.1
        _ = 2 * ((L T + M T + 2 : ℝ) / (T : ℝ)) := by ring
    have heq_sub : (fun T : ℕ => ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ)) =ᶠ[atTop]
        fun T : ℕ => 1 - (L T + M T + 2 : ℝ) / (N T : ℝ) := by
      filter_upwards [h_sizes] with T hsz
      have hNpos : (0 : ℝ) < N T := by
        have hTpos : (0 : ℝ) < T := by
          exact_mod_cast (by have := hsz.2.2.2.1; have := hsz.2.1; omega : 0 < T)
        linarith [hsz.2.2.2.2.2.1]
      have hcard : (Finset.Ico (K T) (T_cut T)).card = N T - (L T + M T + 2) := by
        rw [Nat.card_Ico]; dsimp [T_cut, L, M, C_M, K, N, ingWeiSampleSize]; omega
      have hleN : L T + M T + 2 ≤ N T := by
        dsimp [T_cut, L, M, C_M, K, N, ingWeiSampleSize] at *; have := hsz.2.2.2.2.1; omega
      rw [hcard, Nat.cast_sub hleN]
      push_cast; field_simp [hNpos.ne']
    have hcard_tend : Tendsto (fun T : ℕ =>
        ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ)) atTop (𝓝 1) :=
      Tendsto.congr' heq_sub.symm (by simpa using tendsto_const_nhds.sub herrN_tend)
    have hTN_tend : Tendsto (fun T : ℕ => (T : ℝ) / (N T : ℝ)) atTop (𝓝 1) := by
      simpa using (ingWeiSampleSize_div_tendsto_one hε).inv₀ one_ne_zero
    have heq_mul : (fun T : ℕ => (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / ((N T : ℝ) ^ 2)) =
        fun T : ℕ => ((T : ℝ) / (N T : ℝ)) * (((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ)) := by
      ext T; ring
    rw [heq_mul]
    simpa using hTN_tend.mul hcard_tend
  have h_err_tend : Tendsto (fun T : ℕ =>
      (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / ((N T : ℝ) ^ 2) *
        (2 * (L T : ℝ) * (8 * Cψ * ρ ^ M T) + (L T : ℝ) ^ 2 * (8 * Cψ * ρ ^ M T) ^ 2))
      atTop (𝓝 0) := by
    have hsmall : Tendsto (fun T : ℕ => (L T : ℝ) * (8 * Cψ * ρ ^ M T)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun T : ℕ => 16 * c * Cψ * (T : ℝ) ^ (-23 / 4 : ℝ)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 23 / 4)).comp
          tendsto_natCast_atTop_atTop
        simpa [neg_div, Function.comp_def] using tendsto_const_nhds.mul h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (eventually_ge_atTop 1 |>.mono fun _ _ => by positivity [hρ0.le]) ?_
      filter_upwards [h_sizes, eventually_ge_atTop 1] with T hsz hT1
      have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
      have hcomb : (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (-6 : ℝ) = (T : ℝ) ^ (-23 / 4 : ℝ) := by
        rw [← Real.rpow_add hTpos]; congr 1; norm_num
      calc (L T : ℝ) * (8 * Cψ * ρ ^ M T)
          ≤ (2 * c * (T : ℝ) ^ (1 / 4 : ℝ)) * (8 * Cψ * (T : ℝ) ^ (-6 : ℝ)) := by
            gcongr; exact hsz.2.2.2.2.2.2.1; exact hsz.1
        _ = 16 * c * Cψ * ((T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (-6 : ℝ)) := by ring
        _ = 16 * c * Cψ * (T : ℝ) ^ (-23 / 4 : ℝ) := by rw [hcomb]
    have hfac : Tendsto (fun T : ℕ =>
        2 * (L T : ℝ) * (8 * Cψ * ρ ^ M T) + (L T : ℝ) ^ 2 * (8 * Cψ * ρ ^ M T) ^ 2)
        atTop (𝓝 0) := by
      simpa [mul_assoc] using ((tendsto_const_nhds (x := (2 : ℝ))).mul hsmall).add
        ((hsmall.pow 2).congr fun T => by ring)
    simpa using h_ratio_tend.mul hfac
  have hnorm_le : ∀ᶠ T : ℕ in atTop,
      ‖scale T * ∫ ω, f0 T ω ^ 2 ∂P - 1‖ ≤
        ‖(T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / ((N T : ℝ) ^ 2) - 1‖ +
        (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / ((N T : ℝ) ^ 2) *
          (2 * (L T : ℝ) * (8 * Cψ * ρ ^ M T) + (L T : ℝ) ^ 2 * (8 * Cψ * ρ ^ M T) ^ 2) := by
    filter_upwards [h_sizes] with T hsz
    have hbd := truncScoreMain_exact_mse_bound he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg
      hm hφ_sum hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 c ε (M T) T hsz.2.2.2.1 (hcov_diff T)
    dsimp only at hbd
    have hscale_nn : 0 ≤ scale T := div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _))
    have hL_pos : (0 : ℝ) < L T := Nat.cast_pos.mpr hsz.2.1
    have h_id : scale T * (((Finset.Ico (K T) (T_cut T)).card : ℝ) * (v : ℝ) / (N T : ℝ) ^ 2 *
          (L T : ℝ)) =
        (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2 := by
      dsimp [scale]; field_simp [hv.ne', hL_pos.ne']
    have h_id2 : scale T * (((Finset.Ico (K T) (T_cut T)).card : ℝ) * (v : ℝ) / (N T : ℝ) ^ 2 *
          (2 * (L T : ℝ) ^ 2 * (8 * Cψ * ρ ^ M T) + (L T : ℝ) ^ 3 * (8 * Cψ * ρ ^ M T) ^ 2)) =
        (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2 *
          (2 * (L T : ℝ) * (8 * Cψ * ρ ^ M T) + (L T : ℝ) ^ 2 * (8 * Cψ * ρ ^ M T) ^ 2) := by
      dsimp [scale]; field_simp [hv.ne', hL_pos.ne']
    have hstep : |scale T * ∫ ω, f0 T ω ^ 2 ∂P -
          (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2| ≤
        (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2 *
          (2 * (L T : ℝ) * (8 * Cψ * ρ ^ M T) + (L T : ℝ) ^ 2 * (8 * Cψ * ρ ^ M T) ^ 2) := by
      calc |scale T * ∫ ω, f0 T ω ^ 2 ∂P -
              (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2|
          = scale T * |∫ ω, f0 T ω ^ 2 ∂P -
              ((Finset.Ico (K T) (T_cut T)).card : ℝ) * (v : ℝ) / (N T : ℝ) ^ 2 * (L T : ℝ)| := by
              rw [← h_id, ← mul_sub, abs_mul, abs_of_nonneg hscale_nn]
        _ ≤ scale T * (((Finset.Ico (K T) (T_cut T)).card : ℝ) * (v : ℝ) / (N T : ℝ) ^ 2 *
              (2 * (L T : ℝ) ^ 2 * (8 * Cψ * ρ ^ M T) + (L T : ℝ) ^ 3 * (8 * Cψ * ρ ^ M T) ^ 2)) :=
              mul_le_mul_of_nonneg_left hbd hscale_nn
        _ = (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2 *
              (2 * (L T : ℝ) * (8 * Cψ * ρ ^ M T) + (L T : ℝ) ^ 2 * (8 * Cψ * ρ ^ M T) ^ 2) := h_id2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    calc |scale T * ∫ ω, f0 T ω ^ 2 ∂P - 1|
        = |(scale T * ∫ ω, f0 T ω ^ 2 ∂P -
            (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2) +
            ((T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2 - 1)| := by
            congr 1; ring
      _ ≤ |scale T * ∫ ω, f0 T ω ^ 2 ∂P -
            (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2| +
            |(T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2 - 1| :=
            abs_add_le _ _
      _ ≤ |(T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2 - 1| +
            (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2 *
              (2 * (L T : ℝ) * (8 * Cψ * ρ ^ M T) + (L T : ℝ) ^ 2 * (8 * Cψ * ρ ^ M T) ^ 2) := by
            linarith
  have hsum_tend : Tendsto (fun T : ℕ =>
      ‖(T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2 - 1‖ +
        (T : ℝ) * ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ^ 2 *
          (2 * (L T : ℝ) * (8 * Cψ * ρ ^ M T) + (L T : ℝ) ^ 2 * (8 * Cψ * ρ ^ M T) ^ 2))
      atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h_ratio_tend).add h_err_tend
  refine ⟨hf0_mem, tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hnorm_le)⟩

private lemma ingWei_leading_g1_tend {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    let C_M : ℝ := 6 / Real.log (1 / ρ)
    let M : ℕ → ℕ := fun T => Nat.ceil (C_M * Real.log T)
    let L : ℕ → ℕ := ingWeiLag c
    let g1 : ℕ → Ω → ℝ := fun T ω =>
      ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ truncScoreMain ψ e c ε (M T) T ω) ⬝ᵥ
        (lagVec (exactFilter ψ e) (L T) (T : ℤ) ω -
          lagVec (truncFilter ψ e (M T)) (L T) (T : ℤ) ω)
    (∀ᶠ T : ℕ in atTop, MemLp (g1 T) 2 P) ∧
    Tendsto (fun T : ℕ => (T : ℝ) / ((v : ℝ) * (L T : ℝ)) * ∫ ω, g1 T ω ^ 2 ∂P) atTop (𝓝 0) := by
  intro C_M M L g1
  let Cψ : ℝ := (1 - ρ ^ 2)⁻¹
  let K : ℕ → ℕ := ingWeiOrigin ε
  let N : ℕ → ℕ := ingWeiSampleSize ε
  let T_cut : ℕ → ℕ := fun T => T - (L T + M T + 2)
  let scale : ℕ → ℝ := fun T => (T : ℝ) / ((v : ℝ) * (L T : ℝ))
  let xE : ℤ → Ω → ℝ := exactFilter ψ e
  let xM : ℕ → ℤ → Ω → ℝ := fun T => truncFilter ψ e (M T)
  have h_sizes := ingWei_leading_sizes_and_tail hρ0 hρ1 hc hε
  dsimp only at h_sizes
  have hmom := exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ
  have hG_floor : ∀ T : ℕ, MinEigFloor (popGram ψ (v : ℝ) (L T)) ((v : ℝ) / 4) := fun T u =>
    (ingWei_popGram_spectral_bounds hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay
      hv.le (L T) u).1
  have he_mem8 : ∀ s : ℤ, MemLp (e s) 8 P :=
    fun s => memLp_pow_of_hasLaw_gaussianReal (he_law s) 8
  have hxE_mem8 : ∀ s : ℤ, MemLp (xE s) 8 P :=
    fun s => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ s 8
  have hxM_mem8 : ∀ T : ℕ, ∀ s : ℤ, MemLp (xM T s) 8 P := fun T s =>
    memLp_finsetSum _ fun k _ => (he_mem8 _).const_mul _
  let Be : ℝ := (v : ℝ) ^ 2 * gaussStdMoment 4
  let Bx : ℝ := ((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4
  let Bprod : ℝ := 16 * Be * Bx
  have hBe_nn : 0 ≤ Be := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
  have hBprod_nn : 0 ≤ Bprod := by
    have : 0 ≤ Bx := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
    dsimp [Bprod]; positivity
  have hmem_int : ∀ᶠ T : ℕ in atTop, MemLp (g1 T) 2 P ∧
      scale T * ∫ ω, g1 T ω ^ 2 ∂P ≤
        ((4 / (v : ℝ)) ^ 2 / (v : ℝ)) * Real.sqrt Bprod *
          Real.sqrt (gaussStdMoment 4) * ((v : ℝ) * Cψ) *
          ((T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-12 : ℝ)) := by
    filter_upwards [h_sizes] with T hsz
    have hTpos : (0 : ℝ) < T := by
      exact_mod_cast (by have := hsz.2.2.2.1; have := hsz.2.1; omega : 0 < T)
    have hNpos : (0 : ℝ) < N T := lt_of_lt_of_le (by positivity) hsz.2.2.2.2.2.1
    have hw := avg_innov_vecNorm_pow_four_le (Finset.Ico (K T) (T_cut T)) (N T : ℝ) hNpos
      (fun t (i : Fin (L T)) ω => e ((t : ℤ) + 1) ω * xM T ((t : ℤ) - i) ω)
      (fun t _ i => memLp_mul_of_memLp_two_mul (by norm_num) (he_mem8 _) (hxM_mem8 T _))
      hBprod_nn (fun t _ i => by
        have hind_eq := ingWei_e_mul_pow_four_eq he_meas he_indep he_law (xM T)
          (fun u => measurable_truncFilter_set ψ (M T) u (Set.Iic u) fun k _ => by
            simp only [Set.mem_Iic]; omega)
          (fun u => (hxM_mem8 T u).mono_exponent (by norm_num)) (t : ℤ) ((t : ℤ) - i) (by omega)
        have hxm4 := ingWei_truncFilter_pow_four_le he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ
          (M T) ((t : ℤ) - i)
        rw [hind_eq]
        exact (mul_le_mul_of_nonneg_left hxm4 hBe_nn).trans_eq (by simp [Bprod, Be, Bx, Cψ]; ring))
    let rx : ℤ → Ω → ℝ := fun u ω => xE u ω - xM T u ω
    have hrx_mem4 : ∀ u : ℤ, MemLp (rx u) 4 P := fun u =>
      (hxE_mem8 u).mono_exponent (by norm_num) |>.sub ((hxM_mem8 T u).mono_exponent (by norm_num))
    let B_rx : ℝ := ((v : ℝ) * Cψ * (T : ℝ) ^ (-12 : ℝ)) ^ 2 * gaussStdMoment 4
    have hB_rx_nn : 0 ≤ B_rx := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
    have hrx_int4 : ∀ u : ℤ, ∫ ω, rx u ω ^ 4 ∂P ≤ B_rx := fun u => by
      have h1 := hmom.2.1 (M T) 2 u
      have hρ2M : ρ ^ (2 * M T) ≤ (T : ℝ) ^ (-12 : ℝ) := by
        calc ρ ^ (2 * M T) = (ρ ^ M T) ^ 2 := by ring
          _ ≤ ((T : ℝ) ^ (-6 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (pow_nonneg hρ0.le _) hsz.1 2
          _ = (T : ℝ) ^ (-12 : ℝ) := by
              rw [← Real.rpow_mul_natCast hTpos.le (-6) 2]; congr 1; norm_num
      have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
      calc ∫ ω, rx u ω ^ 4 ∂P
          ≤ ((v : ℝ) * Cψ * ρ ^ (2 * M T)) ^ 2 * gaussStdMoment 4 := by
            simpa [rx, Cψ] using h1
        _ ≤ B_rx := by
            dsimp [B_rx]
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀
              (mul_nonneg (mul_nonneg v.2 hCψ_nn) (pow_nonneg hρ0.le _))
              (mul_le_mul_of_nonneg_left hρ2M (mul_nonneg v.2 hCψ_nn)) 2)
              (gaussStdMoment_even_nonneg 2)
    have hz := lagVec_vecNorm_pow_four_le rx hrx_mem4 hB_rx_nn hrx_int4 (L T) (T : ℤ)
    have hdot_meas : AEStronglyMeasurable (g1 T) P := by
      refine (Finset.measurable_sum _ fun i _ => ?_).aestronglyMeasurable
      have hm1 : Measurable (fun ω => ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ
          truncScoreMain ψ e c ε (M T) T ω) i) := by
        simp only [mulVec, dotProduct]
        exact Finset.measurable_sum _ fun j _ => measurable_const.mul
          ((Finset.measurable_sum _ fun _ _ => (he_meas _).mul
            (measurable_truncFilter ψ he_meas (M T) _)).div_const _)
      have hm2 : Measurable (fun ω => lagVec xE (L T) (T : ℤ) ω i -
          lagVec (xM T) (L T) (T : ℤ) ω i) :=
        (measurable_exactFilter ψ he_meas _).sub (measurable_truncFilter ψ he_meas (M T) _)
      exact hm1.mul hm2
    have hlag_eq : ∀ ω : Ω, lagVec xE (L T) (T : ℤ) ω - lagVec (xM T) (L T) (T : ℤ) ω =
        lagVec rx (L T) (T : ℤ) ω := fun ω => by ext i; rfl
    have hg1_eq : g1 T = fun ω =>
        ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ truncScoreMain ψ e c ε (M T) T ω) ⬝ᵥ
          lagVec rx (L T) (T : ℤ) ω := by
      ext ω; dsimp [g1]; rw [hlag_eq ω]
    have hdot := minEigFloor_inv_dot_sq_integral_le (popGram_transpose ψ (v : ℝ) (L T))
      (by positivity) (hG_floor T) hw.1 hz.1 (hg1_eq ▸ hdot_meas)
    refine ⟨hg1_eq ▸ hdot.1, ?_⟩
    have hcard_le : ((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ) ≤ 1 := by
      rw [div_le_one hNpos, Nat.card_Ico]
      have : T_cut T - K T ≤ N T := by dsimp [T_cut, K, N, ingWeiSampleSize]; omega
      exact_mod_cast this
    have hw_int : ∫ ω, vecNorm (truncScoreMain ψ e c ε (M T) T ω) ^ 4 ∂P ≤
        (L T : ℝ) ^ 2 * Bprod := by
      calc ∫ ω, vecNorm (truncScoreMain ψ e c ε (M T) T ω) ^ 4 ∂P
          ≤ (L T : ℝ) ^ 2 * (((Finset.Ico (K T) (T_cut T)).card : ℝ) / (N T : ℝ)) ^ 4 * Bprod :=
            hw.2
        _ ≤ (L T : ℝ) ^ 2 * 1 ^ 4 * Bprod := by
            gcongr
        _ = (L T : ℝ) ^ 2 * Bprod := by ring
    have hsqrt_w : Real.sqrt (∫ ω, vecNorm (truncScoreMain ψ e c ε (M T) T ω) ^ 4 ∂P) ≤
        (L T : ℝ) * Real.sqrt Bprod := by
      calc Real.sqrt _ ≤ Real.sqrt ((L T : ℝ) ^ 2 * Bprod) := Real.sqrt_le_sqrt hw_int
        _ = (L T : ℝ) * Real.sqrt Bprod := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    have hsqrt_z : Real.sqrt (∫ ω, vecNorm (lagVec rx (L T) (T : ℤ) ω) ^ 4 ∂P) ≤
        (L T : ℝ) * ((v : ℝ) * Cψ * (T : ℝ) ^ (-12 : ℝ) * Real.sqrt (gaussStdMoment 4)) := by
      have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
      have hsqrt_B : Real.sqrt B_rx = (v : ℝ) * Cψ * (T : ℝ) ^ (-12 : ℝ) *
          Real.sqrt (gaussStdMoment 4) := by
        dsimp [B_rx]
        rw [Real.sqrt_mul (sq_nonneg _)]
        congr 1
        exact Real.sqrt_sq (mul_nonneg (mul_nonneg hv.le hCψ_nn) (Real.rpow_nonneg hTpos.le (-12 : ℝ)))
      calc Real.sqrt _ ≤ Real.sqrt ((L T : ℝ) ^ 2 * B_rx) := Real.sqrt_le_sqrt hz.2
        _ = (L T : ℝ) * Real.sqrt B_rx := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
        _ = _ := by rw [hsqrt_B]
    have hLpos : (0 : ℝ) < L T := Nat.cast_pos.mpr hsz.2.1
    have hscale_nn : 0 ≤ scale T := div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _))
    have hcG_inv : (((v : ℝ) / 4)⁻¹) ^ 2 = (4 / (v : ℝ)) ^ 2 := by ring
    rw [hg1_eq]
    calc scale T * ∫ ω, ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ
            truncScoreMain ψ e c ε (M T) T ω ⬝ᵥ lagVec rx (L T) (T : ℤ) ω) ^ 2 ∂P
        ≤ scale T * (((4 / (v : ℝ)) ^ 2) * ((L T : ℝ) * Real.sqrt Bprod) *
            ((L T : ℝ) * ((v : ℝ) * Cψ * (T : ℝ) ^ (-12 : ℝ) * Real.sqrt (gaussStdMoment 4)))) := by
          refine mul_le_mul_of_nonneg_left (hdot.2.trans ?_) hscale_nn
          rw [hcG_inv]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_w (sq_nonneg _)) hsqrt_z
            (Real.sqrt_nonneg _) (by positivity)
      _ = ((4 / (v : ℝ)) ^ 2 / (v : ℝ)) * Real.sqrt Bprod * Real.sqrt (gaussStdMoment 4) *
            ((v : ℝ) * Cψ) * ((T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-12 : ℝ)) := by
          dsimp [scale]; field_simp [hv.ne', hLpos.ne']
  have hdom_g1 : Tendsto (fun T : ℕ =>
      ((4 / (v : ℝ)) ^ 2 / (v : ℝ)) * Real.sqrt Bprod *
        Real.sqrt (gaussStdMoment 4) * ((v : ℝ) * Cψ) *
        ((T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-12 : ℝ))) atTop (𝓝 0) := by
    have ht : Tendsto (fun T : ℕ => (T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-12 : ℝ)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun T : ℕ => 2 * c * (T : ℝ) ^ (-43 / 4 : ℝ)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 43 / 4)).comp
          tendsto_natCast_atTop_atTop
        simpa [neg_div, Function.comp_def] using tendsto_const_nhds.mul h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (eventually_ge_atTop 1 |>.mono fun _ _ => by positivity) ?_
      filter_upwards [h_sizes, eventually_ge_atTop 1] with T hsz hT1
      have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
      have hcomb : (T : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (-12 : ℝ) =
          (T : ℝ) ^ (-43 / 4 : ℝ) := by
        conv_lhs => lhs; lhs; rw [← Real.rpow_one (T : ℝ)]
        rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]; congr 1; norm_num
      calc (T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-12 : ℝ)
          ≤ (T : ℝ) * (2 * c * (T : ℝ) ^ (1 / 4 : ℝ)) * (T : ℝ) ^ (-12 : ℝ) := by
            gcongr; exact hsz.2.2.2.2.2.2.1
        _ = 2 * c * ((T : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (-12 : ℝ)) := by ring
        _ = 2 * c * (T : ℝ) ^ (-43 / 4 : ℝ) := by rw [hcomb]
    simpa using tendsto_const_nhds.mul ht
  refine ⟨hmem_int.mono fun _ h => h.1, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hdom_g1 (eventually_ge_atTop 1 |>.mono fun _ _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _)))
        (integral_nonneg fun ω => sq_nonneg (g1 _ ω)))
    (hmem_int.mono fun _ h => h.2)⟩

private lemma ingWei_leading_g2_tend {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    let C_M : ℝ := 6 / Real.log (1 / ρ)
    let M : ℕ → ℕ := fun T => Nat.ceil (C_M * Real.log T)
    let L : ℕ → ℕ := ingWeiLag c
    let g2 : ℕ → Ω → ℝ := fun T ω =>
      ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ
        (innovScore (truncFilter ψ e (M T)) e c ε T ω -
          truncScoreMain ψ e c ε (M T) T ω)) ⬝ᵥ
        lagVec (exactFilter ψ e) (L T) (T : ℤ) ω
    (∀ᶠ T : ℕ in atTop, MemLp (g2 T) 2 P) ∧
    Tendsto (fun T : ℕ => (T : ℝ) / ((v : ℝ) * (L T : ℝ)) * ∫ ω, g2 T ω ^ 2 ∂P) atTop (𝓝 0) := by
  intro C_M M L g2
  let Cψ : ℝ := (1 - ρ ^ 2)⁻¹
  let K : ℕ → ℕ := ingWeiOrigin ε
  let N : ℕ → ℕ := ingWeiSampleSize ε
  let T_cut : ℕ → ℕ := fun T => T - (L T + M T + 2)
  let scale : ℕ → ℝ := fun T => (T : ℝ) / ((v : ℝ) * (L T : ℝ))
  let xE : ℤ → Ω → ℝ := exactFilter ψ e
  let xM : ℕ → ℤ → Ω → ℝ := fun T => truncFilter ψ e (M T)
  have h_sizes := ingWei_leading_sizes_and_tail hρ0 hρ1 hc hε
  dsimp only at h_sizes
  have hmom := exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ
  have hG_floor : ∀ T : ℕ, MinEigFloor (popGram ψ (v : ℝ) (L T)) ((v : ℝ) / 4) := fun T u =>
    (ingWei_popGram_spectral_bounds hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay
      hv.le (L T) u).1
  have he_mem8 : ∀ s : ℤ, MemLp (e s) 8 P :=
    fun s => memLp_pow_of_hasLaw_gaussianReal (he_law s) 8
  have hxE_mem8 : ∀ s : ℤ, MemLp (xE s) 8 P :=
    fun s => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ s 8
  have hxM_mem8 : ∀ T : ℕ, ∀ s : ℤ, MemLp (xM T s) 8 P := fun T s =>
    memLp_finsetSum _ fun k _ => (he_mem8 _).const_mul _
  let Be : ℝ := (v : ℝ) ^ 2 * gaussStdMoment 4
  let Bx : ℝ := ((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4
  let Bprod : ℝ := 16 * Be * Bx
  have hBe_nn : 0 ≤ Be := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
  have hBx_nn : 0 ≤ Bx := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
  have hBprod_nn : 0 ≤ Bprod := by dsimp [Bprod]; positivity
  let Cg2 : ℝ := 2 * (2 * c + 2 * C_M + 2)
  have hmem_int : ∀ᶠ T : ℕ in atTop, MemLp (g2 T) 2 P ∧
      scale T * ∫ ω, g2 T ω ^ 2 ∂P ≤
        ((4 / (v : ℝ)) ^ 2 / (v : ℝ)) * Real.sqrt Bprod * Real.sqrt Bx * Cg2 ^ 2 *
          ((T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-3 / 2 : ℝ)) := by
    filter_upwards [h_sizes] with T hsz
    have hTpos : (0 : ℝ) < T := by
      exact_mod_cast (by have := hsz.2.2.2.1; have := hsz.2.1; omega : 0 < T)
    have hNpos : (0 : ℝ) < N T := lt_of_lt_of_le (by positivity) hsz.2.2.2.2.2.1
    have hsub_eq : ∀ ω : Ω,
        innovScore (xM T) e c ε T ω - truncScoreMain ψ e c ε (M T) T ω =
          fun i : Fin (L T) => (∑ t ∈ Finset.Ico (T_cut T) T,
            e ((t : ℤ) + 1) ω * xM T ((t : ℤ) - i) ω) / (N T : ℝ) := by
      intro ω; ext i
      dsimp [innovScore, truncScoreMain]
      rw [← Finset.sum_Ico_consecutive _ hsz.2.2.2.2.1 (Nat.sub_le T _)]
      ring
    have hw := avg_innov_vecNorm_pow_four_le (Finset.Ico (T_cut T) T) (N T : ℝ) hNpos
      (fun t (i : Fin (L T)) ω => e ((t : ℤ) + 1) ω * xM T ((t : ℤ) - i) ω)
      (fun t _ i => memLp_mul_of_memLp_two_mul (by norm_num) (he_mem8 _) (hxM_mem8 T _))
      hBprod_nn (fun t _ i => by
        have hind_eq := ingWei_e_mul_pow_four_eq he_meas he_indep he_law (xM T)
          (fun u => measurable_truncFilter_set ψ (M T) u (Set.Iic u) fun k _ => by
            simp only [Set.mem_Iic]; omega)
          (fun u => (hxM_mem8 T u).mono_exponent (by norm_num)) (t : ℤ) ((t : ℤ) - i) (by omega)
        have hxm4 := ingWei_truncFilter_pow_four_le he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ
          (M T) ((t : ℤ) - i)
        rw [hind_eq]
        exact (mul_le_mul_of_nonneg_left hxm4 hBe_nn).trans_eq (by simp [Bprod, Be, Bx, Cψ]; ring))
    have hz := lagVec_vecNorm_pow_four_le xE
      (fun u => (hxE_mem8 u).mono_exponent (by norm_num)) hBx_nn
      (fun u => by simpa [Bx, Cψ] using hmom.1 2 u) (L T) (T : ℤ)
    have hdot_meas : AEStronglyMeasurable (g2 T) P := by
      refine (Finset.measurable_sum _ fun i _ => ?_).aestronglyMeasurable
      have hm1 : Measurable (fun ω => ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ
          (innovScore (xM T) e c ε T ω - truncScoreMain ψ e c ε (M T) T ω)) i) := by
        simp only [mulVec, dotProduct]
        exact Finset.measurable_sum _ fun j _ => measurable_const.mul
          (((Finset.measurable_sum _ fun _ _ => (he_meas _).mul
            (measurable_truncFilter ψ he_meas (M T) _)).div_const _).sub
            ((Finset.measurable_sum _ fun _ _ => (he_meas _).mul
              (measurable_truncFilter ψ he_meas (M T) _)).div_const _))
      exact hm1.mul (measurable_exactFilter ψ he_meas _)
    have hg2_eq : g2 T = fun ω =>
        ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ (fun i : Fin (L T) =>
          (∑ t ∈ Finset.Ico (T_cut T) T,
            e ((t : ℤ) + 1) ω * xM T ((t : ℤ) - i) ω) / (N T : ℝ))) ⬝ᵥ
          lagVec xE (L T) (T : ℤ) ω := by
      ext ω; dsimp [g2]; rw [hsub_eq ω]
    have hdot_raw := minEigFloor_inv_dot_sq_integral_le (popGram_transpose ψ (v : ℝ) (L T))
      (by positivity) (hG_floor T) hw.1 hz.1 (hg2_eq ▸ hdot_meas)
    refine ⟨hg2_eq ▸ hdot_raw.1, ?_⟩
    have hcard_eq : (Finset.Ico (T_cut T) T).card = L T + M T + 2 := by
      rw [Nat.card_Ico]; dsimp [T_cut, L, M, C_M] at *; have := hsz.2.2.2.1; omega
    have hratio : ((Finset.Ico (T_cut T) T).card : ℝ) / (N T : ℝ) ≤
        Cg2 * (T : ℝ) ^ (-3 / 4 : ℝ) := by
      have hcomb : (T : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ) = (T : ℝ) ^ (-3 / 4 : ℝ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (T : ℝ)]
        rw [← Real.rpow_sub hTpos]; congr 1; norm_num
      rw [hcard_eq]
      have hCM_nn : 0 ≤ C_M :=
        div_nonneg (by norm_num) (Real.log_pos (one_lt_one_div hρ0 hρ1)).le
      calc ((L T + M T + 2 : ℕ) : ℝ) / (N T : ℝ)
          ≤ ((2 * c + 2 * C_M + 2) * (T : ℝ) ^ (1 / 4 : ℝ)) / ((T : ℝ) / 2) := by
            refine div_le_div₀ (by positivity [hCM_nn]) ?_ (by positivity) hsz.2.2.2.2.2.1
            dsimp [L, M, C_M]; push_cast; exact hsz.2.2.2.2.2.2.2
        _ = Cg2 * ((T : ℝ) ^ (1 / 4 : ℝ) / (T : ℝ)) := by dsimp [Cg2]; ring
        _ = Cg2 * (T : ℝ) ^ (-3 / 4 : ℝ) := by rw [hcomb]
    have hratio2 : (((Finset.Ico (T_cut T) T).card : ℝ) / (N T : ℝ)) ^ 2 ≤
        Cg2 ^ 2 * (T : ℝ) ^ (-3 / 2 : ℝ) := by
      have hpow : ((T : ℝ) ^ (-3 / 4 : ℝ)) ^ (2 : ℕ) = (T : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_mul_natCast hTpos.le (-3 / 4) 2]; congr 1; norm_num
      calc (((Finset.Ico (T_cut T) T).card : ℝ) / (N T : ℝ)) ^ 2
          ≤ (Cg2 * (T : ℝ) ^ (-3 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
        _ = Cg2 ^ 2 * ((T : ℝ) ^ (-3 / 4 : ℝ)) ^ (2 : ℕ) := by ring
        _ = Cg2 ^ 2 * (T : ℝ) ^ (-3 / 2 : ℝ) := by rw [hpow]
    have hsqrt_w : Real.sqrt (∫ ω, vecNorm (fun i : Fin (L T) =>
          (∑ t ∈ Finset.Ico (T_cut T) T,
            e ((t : ℤ) + 1) ω * xM T ((t : ℤ) - i) ω) / (N T : ℝ)) ^ 4 ∂P) ≤
        (L T : ℝ) * (Cg2 ^ 2 * (T : ℝ) ^ (-3 / 2 : ℝ)) * Real.sqrt Bprod := by
      calc Real.sqrt _ ≤ Real.sqrt ((L T : ℝ) ^ 2 *
            ((((Finset.Ico (T_cut T) T).card : ℝ) / (N T : ℝ)) ^ 2) ^ 2 * Bprod) := by
            refine Real.sqrt_le_sqrt (hw.2.trans_eq ?_); ring
        _ = (L T : ℝ) * (((Finset.Ico (T_cut T) T).card : ℝ) / (N T : ℝ)) ^ 2 *
              Real.sqrt Bprod := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_sq (sq_nonneg _)]
        _ ≤ (L T : ℝ) * (Cg2 ^ 2 * (T : ℝ) ^ (-3 / 2 : ℝ)) * Real.sqrt Bprod := by gcongr
    have hsqrt_z : Real.sqrt (∫ ω, vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P) ≤
        (L T : ℝ) * Real.sqrt Bx := by
      calc Real.sqrt _ ≤ Real.sqrt ((L T : ℝ) ^ 2 * Bx) := Real.sqrt_le_sqrt hz.2
        _ = (L T : ℝ) * Real.sqrt Bx := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    have hLpos : (0 : ℝ) < L T := Nat.cast_pos.mpr hsz.2.1
    have hscale_nn : 0 ≤ scale T := div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _))
    have hcG_inv : (((v : ℝ) / 4)⁻¹) ^ 2 = (4 / (v : ℝ)) ^ 2 := by ring
    rw [hg2_eq]
    calc scale T * ∫ ω, ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ (fun i : Fin (L T) =>
            (∑ t ∈ Finset.Ico (T_cut T) T,
              e ((t : ℤ) + 1) ω * xM T ((t : ℤ) - i) ω) / (N T : ℝ)) ⬝ᵥ
            lagVec xE (L T) (T : ℤ) ω) ^ 2 ∂P
        ≤ scale T * (((4 / (v : ℝ)) ^ 2) *
            ((L T : ℝ) * (Cg2 ^ 2 * (T : ℝ) ^ (-3 / 2 : ℝ)) * Real.sqrt Bprod) *
            ((L T : ℝ) * Real.sqrt Bx)) := by
          refine mul_le_mul_of_nonneg_left (hdot_raw.2.trans ?_) hscale_nn
          rw [hcG_inv]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_w (sq_nonneg _)) hsqrt_z
            (Real.sqrt_nonneg _) (by positivity)
      _ = ((4 / (v : ℝ)) ^ 2 / (v : ℝ)) * Real.sqrt Bprod * Real.sqrt Bx * Cg2 ^ 2 *
            ((T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-3 / 2 : ℝ)) := by
          dsimp [scale]; field_simp [hv.ne', hLpos.ne']
  have hdom_g2 : Tendsto (fun T : ℕ =>
      ((4 / (v : ℝ)) ^ 2 / (v : ℝ)) * Real.sqrt Bprod * Real.sqrt Bx * Cg2 ^ 2 *
        ((T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-3 / 2 : ℝ))) atTop (𝓝 0) := by
    have ht : Tendsto (fun T : ℕ => (T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-3 / 2 : ℝ)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun T : ℕ => 2 * c * (T : ℝ) ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop
        simpa [neg_div, Function.comp_def] using tendsto_const_nhds.mul h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (eventually_ge_atTop 1 |>.mono fun _ _ => by positivity) ?_
      filter_upwards [h_sizes, eventually_ge_atTop 1] with T hsz hT1
      have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
      have hcomb : (T : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (-3 / 2 : ℝ) =
          (T : ℝ) ^ (-1 / 4 : ℝ) := by
        conv_lhs => lhs; lhs; rw [← Real.rpow_one (T : ℝ)]
        rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]; congr 1; norm_num
      calc (T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-3 / 2 : ℝ)
          ≤ (T : ℝ) * (2 * c * (T : ℝ) ^ (1 / 4 : ℝ)) * (T : ℝ) ^ (-3 / 2 : ℝ) := by
            gcongr; exact hsz.2.2.2.2.2.2.1
        _ = 2 * c * ((T : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (-3 / 2 : ℝ)) := by ring
        _ = 2 * c * (T : ℝ) ^ (-1 / 4 : ℝ) := by rw [hcomb]
    simpa using tendsto_const_nhds.mul ht
  refine ⟨hmem_int.mono fun _ h => h.1, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hdom_g2 (eventually_ge_atTop 1 |>.mono fun _ _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _)))
        (integral_nonneg fun ω => sq_nonneg (g2 _ ω)))
    (hmem_int.mono fun _ h => h.2)⟩

private lemma ingWei_leading_g3_tend {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    let C_M : ℝ := 6 / Real.log (1 / ρ)
    let M : ℕ → ℕ := fun T => Nat.ceil (C_M * Real.log T)
    let L : ℕ → ℕ := ingWeiLag c
    let g3 : ℕ → Ω → ℝ := fun T ω =>
      ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ
        (innovScore (exactFilter ψ e) e c ε T ω -
          innovScore (truncFilter ψ e (M T)) e c ε T ω)) ⬝ᵥ
        lagVec (exactFilter ψ e) (L T) (T : ℤ) ω
    (∀ᶠ T : ℕ in atTop, MemLp (g3 T) 2 P) ∧
    Tendsto (fun T : ℕ => (T : ℝ) / ((v : ℝ) * (L T : ℝ)) * ∫ ω, g3 T ω ^ 2 ∂P) atTop (𝓝 0) := by
  intro C_M M L g3
  let Cψ : ℝ := (1 - ρ ^ 2)⁻¹
  let K : ℕ → ℕ := ingWeiOrigin ε
  let N : ℕ → ℕ := ingWeiSampleSize ε
  let scale : ℕ → ℝ := fun T => (T : ℝ) / ((v : ℝ) * (L T : ℝ))
  let xE : ℤ → Ω → ℝ := exactFilter ψ e
  let xM : ℕ → ℤ → Ω → ℝ := fun T => truncFilter ψ e (M T)
  have h_sizes := ingWei_leading_sizes_and_tail hρ0 hρ1 hc hε
  dsimp only at h_sizes
  have hmom := exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ
  have hG_floor : ∀ T : ℕ, MinEigFloor (popGram ψ (v : ℝ) (L T)) ((v : ℝ) / 4) := fun T u =>
    (ingWei_popGram_spectral_bounds hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay
      hv.le (L T) u).1
  have he_mem8 : ∀ s : ℤ, MemLp (e s) 8 P :=
    fun s => memLp_pow_of_hasLaw_gaussianReal (he_law s) 8
  have hxE_mem8 : ∀ s : ℤ, MemLp (xE s) 8 P :=
    fun s => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ s 8
  have hxM_mem8 : ∀ T : ℕ, ∀ s : ℤ, MemLp (xM T s) 8 P := fun T s =>
    memLp_finsetSum _ fun k _ => (he_mem8 _).const_mul _
  let Be : ℝ := (v : ℝ) ^ 2 * gaussStdMoment 4
  let Bx : ℝ := ((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4
  have hBe_nn : 0 ≤ Be := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
  have hBx_nn : 0 ≤ Bx := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
  have hmem_int : ∀ᶠ T : ℕ in atTop, MemLp (g3 T) 2 P ∧
      scale T * ∫ ω, g3 T ω ^ 2 ∂P ≤
        ((4 / (v : ℝ)) ^ 2 / (v : ℝ)) * Real.sqrt Be * Real.sqrt (gaussStdMoment 4) *
          ((v : ℝ) * Cψ) * Real.sqrt Bx * ((T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-12 : ℝ)) := by
    filter_upwards [h_sizes] with T hsz
    have hTpos : (0 : ℝ) < T := by
      exact_mod_cast (by have := hsz.2.2.2.1; have := hsz.2.1; omega : 0 < T)
    have hNpos : (0 : ℝ) < N T := lt_of_lt_of_le (by positivity) hsz.2.2.2.2.2.1
    let rx : ℤ → Ω → ℝ := fun u ω => xE u ω - xM T u ω
    have hrx_mem4 : ∀ u : ℤ, MemLp (rx u) 4 P := fun u =>
      (hxE_mem8 u).mono_exponent (by norm_num) |>.sub ((hxM_mem8 T u).mono_exponent (by norm_num))
    have hrx_mem8 : ∀ u : ℤ, MemLp (rx u) 8 P := fun u => (hxE_mem8 u).sub (hxM_mem8 T u)
    let B_rx : ℝ := ((v : ℝ) * Cψ * (T : ℝ) ^ (-12 : ℝ)) ^ 2 * gaussStdMoment 4
    have hB_rx_nn : 0 ≤ B_rx := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
    have hrx_int4 : ∀ u : ℤ, ∫ ω, rx u ω ^ 4 ∂P ≤ B_rx := fun u => by
      have h1 := hmom.2.1 (M T) 2 u
      have hρ2M : ρ ^ (2 * M T) ≤ (T : ℝ) ^ (-12 : ℝ) := by
        calc ρ ^ (2 * M T) = (ρ ^ M T) ^ 2 := by ring
          _ ≤ ((T : ℝ) ^ (-6 : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (pow_nonneg hρ0.le _) hsz.1 2
          _ = (T : ℝ) ^ (-12 : ℝ) := by
              rw [← Real.rpow_mul_natCast hTpos.le (-6) 2]; congr 1; norm_num
      have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
      calc ∫ ω, rx u ω ^ 4 ∂P
          ≤ ((v : ℝ) * Cψ * ρ ^ (2 * M T)) ^ 2 * gaussStdMoment 4 := by
            simpa [rx, Cψ] using h1
        _ ≤ B_rx := by
            dsimp [B_rx]
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀
              (mul_nonneg (mul_nonneg v.2 hCψ_nn) (pow_nonneg hρ0.le _))
              (mul_le_mul_of_nonneg_left hρ2M (mul_nonneg v.2 hCψ_nn)) 2)
              (gaussStdMoment_even_nonneg 2)
    have hsub_eq : ∀ ω : Ω,
        innovScore xE e c ε T ω - innovScore (xM T) e c ε T ω =
          fun i : Fin (L T) => (∑ t ∈ Finset.Ico (K T) T,
            e ((t : ℤ) + 1) ω * rx ((t : ℤ) - i) ω) / (N T : ℝ) := by
      intro ω; ext i
      dsimp [innovScore, rx]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun t _ => by ring
    have hw := avg_innov_vecNorm_pow_four_le (Finset.Ico (K T) T) (N T : ℝ) hNpos
      (fun t (i : Fin (L T)) ω => e ((t : ℤ) + 1) ω * rx ((t : ℤ) - i) ω)
      (fun t _ i => memLp_mul_of_memLp_two_mul (by norm_num) (he_mem8 _) (hrx_mem8 _))
      (mul_nonneg hBe_nn hB_rx_nn) (fun t _ i => by
        have hm_rx : ∀ u : ℤ, Measurable[⨆ s ∈ Set.Iic u,
            MeasurableSpace.comap (e s) inferInstance] (rx u) := fun u =>
          (measurable_exactFilter_set ψ u (Set.Iic u) fun k => by
            simp only [Set.mem_Iic]; omega).sub
            (measurable_truncFilter_set ψ (M T) u (Set.Iic u) fun k _ => by
              simp only [Set.mem_Iic]; omega)
        rw [ingWei_e_mul_pow_four_eq he_meas he_indep he_law rx hm_rx hrx_mem4
          (t : ℤ) ((t : ℤ) - i) (by omega)]
        exact mul_le_mul_of_nonneg_left (hrx_int4 _) hBe_nn)
    have hz := lagVec_vecNorm_pow_four_le xE
      (fun u => (hxE_mem8 u).mono_exponent (by norm_num)) hBx_nn
      (fun u => by simpa [Bx, Cψ] using hmom.1 2 u) (L T) (T : ℤ)
    have hdot_meas : AEStronglyMeasurable (g3 T) P := by
      refine (Finset.measurable_sum _ fun i _ => ?_).aestronglyMeasurable
      have hm1 : Measurable (fun ω => ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ
          (innovScore xE e c ε T ω - innovScore (xM T) e c ε T ω)) i) := by
        simp only [mulVec, dotProduct]
        exact Finset.measurable_sum _ fun j _ => measurable_const.mul
          (((Finset.measurable_sum _ fun _ _ => (he_meas _).mul
            (measurable_exactFilter ψ he_meas _)).div_const _).sub
            ((Finset.measurable_sum _ fun _ _ => (he_meas _).mul
              (measurable_truncFilter ψ he_meas (M T) _)).div_const _))
      exact hm1.mul (measurable_exactFilter ψ he_meas _)
    have hg3_eq : g3 T = fun ω =>
        ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ (fun i : Fin (L T) =>
          (∑ t ∈ Finset.Ico (K T) T,
            e ((t : ℤ) + 1) ω * rx ((t : ℤ) - i) ω) / (N T : ℝ))) ⬝ᵥ
          lagVec xE (L T) (T : ℤ) ω := by
      ext ω; dsimp [g3]; rw [hsub_eq ω]
    have hdot_raw := minEigFloor_inv_dot_sq_integral_le (popGram_transpose ψ (v : ℝ) (L T))
      (by positivity) (hG_floor T) hw.1 hz.1 (hg3_eq ▸ hdot_meas)
    refine ⟨hg3_eq ▸ hdot_raw.1, ?_⟩
    have hcard_eq : ((Finset.Ico (K T) T).card : ℝ) / (N T : ℝ) = 1 := by
      rw [Nat.card_Ico]; dsimp [N, K, ingWeiSampleSize]; exact div_self hNpos.ne'
    have hsqrt_w : Real.sqrt (∫ ω, vecNorm (fun i : Fin (L T) =>
          (∑ t ∈ Finset.Ico (K T) T,
            e ((t : ℤ) + 1) ω * rx ((t : ℤ) - i) ω) / (N T : ℝ)) ^ 4 ∂P) ≤
        (L T : ℝ) * (Real.sqrt Be *
          ((v : ℝ) * Cψ * (T : ℝ) ^ (-12 : ℝ) * Real.sqrt (gaussStdMoment 4))) := by
      have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
      have hB_rx_sqrt : Real.sqrt B_rx =
          (v : ℝ) * Cψ * (T : ℝ) ^ (-12 : ℝ) * Real.sqrt (gaussStdMoment 4) := by
        dsimp [B_rx]
        rw [Real.sqrt_mul (sq_nonneg _)]
        congr 1
        exact Real.sqrt_sq (mul_nonneg (mul_nonneg hv.le hCψ_nn) (Real.rpow_nonneg hTpos.le (-12 : ℝ)))
      have hB : Real.sqrt (Be * B_rx) = Real.sqrt Be *
          ((v : ℝ) * Cψ * (T : ℝ) ^ (-12 : ℝ) * Real.sqrt (gaussStdMoment 4)) := by
        rw [Real.sqrt_mul hBe_nn, hB_rx_sqrt]
      calc Real.sqrt _ ≤ Real.sqrt ((L T : ℝ) ^ 2 * 1 ^ 4 * (Be * B_rx)) := by
            refine Real.sqrt_le_sqrt (hw.2.trans_eq ?_); rw [hcard_eq]
        _ = (L T : ℝ) * Real.sqrt (Be * B_rx) := by
            rw [one_pow, mul_one, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
        _ = _ := by rw [hB]
    have hsqrt_z : Real.sqrt (∫ ω, vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P) ≤
        (L T : ℝ) * Real.sqrt Bx := by
      calc Real.sqrt _ ≤ Real.sqrt ((L T : ℝ) ^ 2 * Bx) := Real.sqrt_le_sqrt hz.2
        _ = (L T : ℝ) * Real.sqrt Bx := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    have hLpos : (0 : ℝ) < L T := Nat.cast_pos.mpr hsz.2.1
    have hscale_nn : 0 ≤ scale T := div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _))
    have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
    have hcG_inv : (((v : ℝ) / 4)⁻¹) ^ 2 = (4 / (v : ℝ)) ^ 2 := by ring
    rw [hg3_eq]
    calc scale T * ∫ ω, ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ (fun i : Fin (L T) =>
            (∑ t ∈ Finset.Ico (K T) T,
              e ((t : ℤ) + 1) ω * rx ((t : ℤ) - i) ω) / (N T : ℝ)) ⬝ᵥ
            lagVec xE (L T) (T : ℤ) ω) ^ 2 ∂P
        ≤ scale T * (((4 / (v : ℝ)) ^ 2) *
            ((L T : ℝ) * (Real.sqrt Be *
              ((v : ℝ) * Cψ * (T : ℝ) ^ (-12 : ℝ) * Real.sqrt (gaussStdMoment 4)))) *
            ((L T : ℝ) * Real.sqrt Bx)) := by
          refine mul_le_mul_of_nonneg_left (hdot_raw.2.trans ?_) hscale_nn
          rw [hcG_inv]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_w (sq_nonneg _)) hsqrt_z
            (Real.sqrt_nonneg _)
            (mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (Real.sqrt_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg v.2 hCψ_nn) (Real.rpow_nonneg hTpos.le _))
                  (Real.sqrt_nonneg _)))))
      _ = ((4 / (v : ℝ)) ^ 2 / (v : ℝ)) * Real.sqrt Be * Real.sqrt (gaussStdMoment 4) *
            ((v : ℝ) * Cψ) * Real.sqrt Bx * ((T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-12 : ℝ)) := by
          dsimp [scale]; field_simp [hv.ne', hLpos.ne']
  have hdom_g3 : Tendsto (fun T : ℕ =>
      ((4 / (v : ℝ)) ^ 2 / (v : ℝ)) * Real.sqrt Be * Real.sqrt (gaussStdMoment 4) *
        ((v : ℝ) * Cψ) * Real.sqrt Bx * ((T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-12 : ℝ)))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun T : ℕ => (T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-12 : ℝ)) atTop (𝓝 0) := by
      have hdom : Tendsto (fun T : ℕ => 2 * c * (T : ℝ) ^ (-43 / 4 : ℝ)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 43 / 4)).comp
          tendsto_natCast_atTop_atTop
        simpa [neg_div, Function.comp_def] using tendsto_const_nhds.mul h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
        (eventually_ge_atTop 1 |>.mono fun _ _ => by positivity) ?_
      filter_upwards [h_sizes, eventually_ge_atTop 1] with T hsz hT1
      have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
      have hcomb : (T : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (-12 : ℝ) =
          (T : ℝ) ^ (-43 / 4 : ℝ) := by
        conv_lhs => lhs; lhs; rw [← Real.rpow_one (T : ℝ)]
        rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]; congr 1; norm_num
      calc (T : ℝ) * (L T : ℝ) * (T : ℝ) ^ (-12 : ℝ)
          ≤ (T : ℝ) * (2 * c * (T : ℝ) ^ (1 / 4 : ℝ)) * (T : ℝ) ^ (-12 : ℝ) := by
            gcongr; exact hsz.2.2.2.2.2.2.1
        _ = 2 * c * ((T : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (-12 : ℝ)) := by ring
        _ = 2 * c * (T : ℝ) ^ (-43 / 4 : ℝ) := by rw [hcomb]
    simpa using tendsto_const_nhds.mul ht
  refine ⟨hmem_int.mono fun _ h => h.1, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hdom_g3 (eventually_ge_atTop 1 |>.mono fun _ _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _)))
        (integral_nonneg fun ω => sq_nonneg (g3 _ ω)))
    (hmem_int.mono fun _ h => h.2)⟩

private lemma ingWei_leading_term_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|))
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Tendsto (fun T : ℕ =>
      (T : ℝ) / ((v : ℝ) * (ingWeiLag c T : ℝ)) *
        ∫ ω, (((popGram ψ (v : ℝ) (ingWeiLag c T))⁻¹ *ᵥ
          innovScore (exactFilter ψ e) e c ε T ω) ⬝ᵥ
          lagVec (exactFilter ψ e) (ingWeiLag c T) (T : ℤ) ω) ^ 2 ∂P) atTop (𝓝 1) := by
  let C_M : ℝ := 6 / Real.log (1 / ρ)
  let M : ℕ → ℕ := fun T => Nat.ceil (C_M * Real.log T)
  let L : ℕ → ℕ := ingWeiLag c
  let scale : ℕ → ℝ := fun T => (T : ℝ) / ((v : ℝ) * (L T : ℝ))
  let xE : ℤ → Ω → ℝ := exactFilter ψ e
  let xM : ℕ → ℤ → Ω → ℝ := fun T => truncFilter ψ e (M T)
  let f0 : ℕ → Ω → ℝ := fun T ω =>
    ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ truncScoreMain ψ e c ε (M T) T ω) ⬝ᵥ
      lagVec (xM T) (L T) (T : ℤ) ω
  let g1 : ℕ → Ω → ℝ := fun T ω =>
    ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ truncScoreMain ψ e c ε (M T) T ω) ⬝ᵥ
      (lagVec xE (L T) (T : ℤ) ω - lagVec (xM T) (L T) (T : ℤ) ω)
  let g2 : ℕ → Ω → ℝ := fun T ω =>
    ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ
      (innovScore (xM T) e c ε T ω - truncScoreMain ψ e c ε (M T) T ω)) ⬝ᵥ
      lagVec xE (L T) (T : ℤ) ω
  let g3 : ℕ → Ω → ℝ := fun T ω =>
    ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ
      (innovScore xE e c ε T ω - innovScore (xM T) e c ε T ω)) ⬝ᵥ
      lagVec xE (L T) (T : ℤ) ω
  have hf0 := ingWei_leading_f0_tend he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum
    hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hψ_summ hc hε
  have hg1 := ingWei_leading_g1_tend he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum
    hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hψ_summ hc hε
  have hg2 := ingWei_leading_g2_tend he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum
    hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hψ_summ hc hε
  have hg3 := ingWei_leading_g3_tend he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum
    hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hψ_summ hc hε
  have hscale_nn : ∀ᶠ T : ℕ in atTop, 0 ≤ scale T :=
    Filter.Eventually.of_forall fun _ =>
      div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _))
  have hs1 := tendsto_sq_add_of_zero hscale_nn hf0.1 hg1.1 zero_le_one hf0.2 hg1.2
  have hs2 := tendsto_sq_add_of_zero hscale_nn (hf0.1.and hg1.1 |>.mono fun _ h => h.1.add h.2)
    hg2.1 zero_le_one hs1 hg2.2
  have hs3 := tendsto_sq_add_of_zero hscale_nn
    ((hf0.1.and hg1.1).and hg2.1 |>.mono fun _ h => (h.1.1.add h.1.2).add h.2)
    hg3.1 zero_le_one hs2 hg3.2
  refine hs3.congr' (Filter.Eventually.of_forall fun T => ?_)
  dsimp only [scale]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only [Pi.add_apply, f0, g1, g2, g3, M, C_M, L, xE, xM]
  have hpt :
      (((popGram ψ (v : ℝ) (ingWeiLag c T))⁻¹ *ᵥ
            truncScoreMain ψ e c ε ⌈6 / Real.log (1 / ρ) * Real.log ↑T⌉₊ T ω ⬝ᵥ
          lagVec (truncFilter ψ e ⌈6 / Real.log (1 / ρ) * Real.log ↑T⌉₊) (ingWeiLag c T) (↑T) ω +
        ((popGram ψ (v : ℝ) (ingWeiLag c T))⁻¹ *ᵥ
            truncScoreMain ψ e c ε ⌈6 / Real.log (1 / ρ) * Real.log ↑T⌉₊ T ω ⬝ᵥ
          (lagVec (exactFilter ψ e) (ingWeiLag c T) (↑T) ω -
            lagVec (truncFilter ψ e ⌈6 / Real.log (1 / ρ) * Real.log ↑T⌉₊) (ingWeiLag c T) (↑T) ω))) +
        ((popGram ψ (v : ℝ) (ingWeiLag c T))⁻¹ *ᵥ
            (innovScore (truncFilter ψ e ⌈6 / Real.log (1 / ρ) * Real.log ↑T⌉₊) e c ε T ω -
              truncScoreMain ψ e c ε ⌈6 / Real.log (1 / ρ) * Real.log ↑T⌉₊ T ω) ⬝ᵥ
          lagVec (exactFilter ψ e) (ingWeiLag c T) (↑T) ω)) +
      ((popGram ψ (v : ℝ) (ingWeiLag c T))⁻¹ *ᵥ
          (innovScore (exactFilter ψ e) e c ε T ω -
            innovScore (truncFilter ψ e ⌈6 / Real.log (1 / ρ) * Real.log ↑T⌉₊) e c ε T ω) ⬝ᵥ
        lagVec (exactFilter ψ e) (ingWeiLag c T) (↑T) ω) =
      ((popGram ψ (v : ℝ) (ingWeiLag c T))⁻¹ *ᵥ
          innovScore (exactFilter ψ e) e c ε T ω) ⬝ᵥ
        lagVec (exactFilter ψ e) (ingWeiLag c T) (↑T) ω := by
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
    ring
  rw [hpt]

private noncomputable def residAR {Ω : Type*} (ψ : ℕ → ℝ) (v : ℝ) (e : ℤ → Ω → ℝ)
    (L : ℕ) (t : ℤ) (ω : Ω) : ℝ :=
  trueCondMean ψ e t ω - popARProj ψ v L ⬝ᵥ lagVec (exactFilter ψ e) L t ω

private noncomputable def residScore {Ω : Type*} (ψ : ℕ → ℝ) (v : ℝ) (e : ℤ → Ω → ℝ)
    (c ε : ℝ) (T : ℕ) (ω : Ω) (i : Fin (ingWeiLag c T)) : ℝ :=
  (∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T,
      exactFilter ψ e ((t : ℤ) - (i : ℕ)) ω * residAR ψ v e (ingWeiLag c T) (t : ℤ) ω) /
    ((ingWeiSampleSize ε T : ℕ) : ℝ)

private lemma measurable_residAR {Ω : Type*} [MeasurableSpace Ω] {e : ℤ → Ω → ℝ}
    (he_meas : ∀ t, Measurable (e t)) (ψ : ℕ → ℝ) (v : ℝ) (L : ℕ) (t : ℤ) :
    Measurable (residAR ψ v e L t) := by
  unfold residAR
  refine (measurable_exactFilter (fun k => ψ (k + 1)) he_meas t).sub ?_
  simp only [dotProduct, lagVec]
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (measurable_exactFilter ψ he_meas (t - j))

private lemma measurable_residScore {Ω : Type*} [MeasurableSpace Ω] {e : ℤ → Ω → ℝ}
    (he_meas : ∀ t, Measurable (e t)) (ψ : ℕ → ℝ) (v c ε : ℝ) (T : ℕ)
    (i : Fin (ingWeiLag c T)) :
    Measurable (fun ω => residScore ψ v e c ε T ω i) := by
  unfold residScore
  refine (Finset.measurable_sum _ fun t _ => ?_).div_const _
  exact (measurable_exactFilter ψ he_meas ((t : ℤ) - (i : ℕ))).mul
    (measurable_residAR he_meas ψ v (ingWeiLag c T) (t : ℤ))

private lemma residAR_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|)) (L : ℕ) (t : ℤ) :
    MemLp (residAR ψ (v : ℝ) e L t) 8 P ∧
      ∫ ω, residAR ψ (v : ℝ) e L t ω ^ 2 ∂P ≤
        (v : ℝ) * ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * L)) ∧
      ∫ ω, residAR ψ (v : ℝ) e L t ω ^ 8 ∂P ≤
        ((v : ℝ) * ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * L))) ^ 4 *
          gaussStdMoment 8 := by
  have hψ1_summ : Summable (fun k => |ψ (k + 1)|) := (summable_nat_add_iff 1).mpr hψ_summ
  let φL := popARProj ψ (v : ℝ) L
  let aTerm : Fin L → ℕ → ℝ := fun j k => φL j * (if (j : ℕ) ≤ k then ψ (k - j) else 0)
  have haTerm_summ : ∀ j : Fin L, Summable (fun k => |aTerm j k|) := fun j => by
    have hshift : Summable (fun k => |if (j : ℕ) ≤ k then ψ (k - j) else 0|) := by
      rw [← summable_nat_add_iff (j : ℕ)]
      exact hψ_summ.congr fun k => by simp
    refine (hshift.mul_left |φL j|).congr fun k => ?_
    dsimp [aTerm]; rw [abs_mul]
  let φ_trunc : ℕ → ℝ := fun k => ∑ j : Fin L, aTerm j k
  have hφ_trunc_summ : Summable (fun k => |φ_trunc k|) :=
    (summable_sum fun j _ => haTerm_summ j).of_nonneg_of_le (fun _ => abs_nonneg _)
      fun k => Finset.abs_sum_le_sum_abs _ _
  let δ : ℕ → ℝ := fun k => ψ (k + 1) - φ_trunc k
  have hδ_summ : Summable (fun k => |δ k|) :=
    (hψ1_summ.add hφ_trunc_summ).of_nonneg_of_le (fun _ => abs_nonneg _) fun k => abs_sub _ _
  have hae_term : ∀ j : Fin L,
      (fun ω => φL j * exactFilter ψ e (t - j) ω) =ᵐ[P] exactFilter (aTerm j) e t := fun j => by
    have h1 := exactFilter_shift_down_ae he_meas he_law hψ_summ t j
    have hshift_summ : Summable (fun k => |if (j : ℕ) ≤ k then ψ (k - j) else 0|) := by
      rw [← summable_nat_add_iff (j : ℕ)]
      exact hψ_summ.congr fun k => by simp
    have h2 := exactFilter_const_mul_ae he_meas he_law (φL j) hshift_summ t
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hω1]; exact hω2
  have hae_finset : (fun ω => φL ⬝ᵥ lagVec (exactFilter ψ e) L t ω) =ᵐ[P]
      exactFilter φ_trunc e t := by
    have hsum_ae := exactFilter_finsetSum_ae he_meas he_law Finset.univ aTerm
      (fun j _ => haTerm_summ j) t
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin L, φL j * exactFilter ψ e (t - j) ω =
        exactFilter (aTerm j) e t ω := ae_all_iff.mpr hae_term
    filter_upwards [hall, hsum_ae] with ω hω hsum
    dsimp [dotProduct, lagVec]
    rw [Finset.sum_congr rfl fun j _ => hω j]
    exact hsum
  have hae_diff : residAR ψ (v : ℝ) e L t =ᵐ[P] exactFilter δ e t := by
    have hsub := exactFilter_sub_ae he_meas he_law hψ1_summ hφ_trunc_summ t
    filter_upwards [hae_finset, hsub] with ω hω1 hω2
    dsimp only [residAR, trueCondMean] at hω2 ⊢
    rw [hω1]
    exact hω2
  have hmem8_δ : MemLp (exactFilter δ e t) 8 P :=
    memLp_exactFilter_pow he_meas he_indep he_law hδ_summ t 8
  have hmem8_res : MemLp (residAR ψ (v : ℝ) e L t) 8 P := hmem8_δ.ae_eq hae_diff.symm
  have hinfo := exactFilter_memLp_two_and_hasLaw he_meas he_indep he_law hδ_summ t
  have hmse := (popARProj_mse_and_norm he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm
    hφ_sum hA hrbar0 hrbar1 hφ_decay hρ0.le hρ1 hψb L t).1
  have hvar_eq : ∫ ω, residAR ψ (v : ℝ) e L t ω ^ 2 ∂P = (v : ℝ) * ∑' k, δ k ^ 2 := by
    have heq2 : ∫ ω, residAR ψ (v : ℝ) e L t ω ^ 2 ∂P =
        ∫ ω, exactFilter δ e t ω ^ 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hae_diff] with ω hω
      rw [hω]
    rw [heq2, integral_hasLaw_gaussianReal_sq hinfo.2.2.2]
    rfl
  have h8_eq : ∫ ω, residAR ψ (v : ℝ) e L t ω ^ 8 ∂P =
      ((v : ℝ) * ∑' k, δ k ^ 2) ^ 4 * gaussStdMoment 8 := by
    have heq8 : ∫ ω, residAR ψ (v : ℝ) e L t ω ^ 8 ∂P =
        ∫ ω, exactFilter δ e t ω ^ (2 * 4) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hae_diff] with ω hω
      rw [hω]
    rw [heq8, integral_hasLaw_gaussianReal_even hinfo.2.2.2 4]
    rfl
  refine ⟨hmem8_res, hmse, ?_⟩
  rw [h8_eq]
  have hvar_nn : 0 ≤ (v : ℝ) * ∑' k, δ k ^ 2 :=
    mul_nonneg v.2 (tsum_nonneg fun _ => sq_nonneg _)
  have hvar_le : (v : ℝ) * ∑' k, δ k ^ 2 ≤
      (v : ℝ) * ((A / (1 - rbar)) ^ 2 * (1 - ρ ^ 2)⁻¹ * rbar ^ (2 * L)) := by
    rw [← hvar_eq]
    exact hmse
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hvar_nn hvar_le 4)
    (gaussStdMoment_even_nonneg 4)

private lemma residScore_vecNorm_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|))
    (c ε : ℝ) {T : ℕ} (hK : ingWeiOrigin ε T ≤ T) (hN : 0 < ingWeiSampleSize ε T) :
    let L := ingWeiLag c T
    let Cψ := (1 - ρ ^ 2)⁻¹
    let C1 := (A / (1 - rbar)) ^ 2 * Cψ
    let B := ((v : ℝ) * Cψ) ^ 2 * ((v : ℝ) * C1) ^ 2 * gaussStdMoment 8
    MemLp (fun ω => vecNorm (residScore ψ (v : ℝ) e c ε T ω)) 4 P ∧
      ∫ ω, vecNorm (residScore ψ (v : ℝ) e c ε T ω) ^ 4 ∂P ≤
        (L : ℝ) ^ 2 * (B * rbar ^ (4 * L)) := by
  intro L Cψ C1 B
  have hN_r : (0 : ℝ) < (ingWeiSampleSize ε T : ℕ) := Nat.cast_pos.mpr hN
  have hcard : (Finset.Ico (ingWeiOrigin ε T) T).card = ingWeiSampleSize ε T := by
    rw [Nat.card_Ico]; rfl
  have hxE_mem8 : ∀ u : ℤ, MemLp (exactFilter ψ e u) 8 P :=
    fun u => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ u 8
  have hxE_int8 : ∀ u : ℤ, ∫ ω, exactFilter ψ e u ω ^ 8 ∂P ≤
      ((v : ℝ) * Cψ) ^ 4 * gaussStdMoment 8 := fun u => by
    simpa [show (2 * 4 : ℕ) = 8 by rfl] using
      (exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ).1 4 u
  have hres_info : ∀ t : ℕ, MemLp (residAR ψ (v : ℝ) e L (t : ℤ)) 8 P ∧
      ∫ ω, residAR ψ (v : ℝ) e L (t : ℤ) ω ^ 8 ∂P ≤
        ((v : ℝ) * C1 * rbar ^ (2 * L)) ^ 4 * gaussStdMoment 8 := fun t => by
    have hm := residAR_moments he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum
      hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hψ_summ L (t : ℤ)
    refine ⟨hm.1, ?_⟩
    simpa [C1, Cψ, mul_assoc] using hm.2.2
  let f : ℕ → Fin L → Ω → ℝ := fun t i ω =>
    exactFilter ψ e ((t : ℤ) - (i : ℕ)) ω * residAR ψ (v : ℝ) e L (t : ℤ) ω
  have hf_mem : ∀ t ∈ Finset.Ico (ingWeiOrigin ε T) T, ∀ i : Fin L, MemLp (f t i) 4 P :=
    fun t _ i => memLp_mul_of_memLp_two_mul (p := 4) (by norm_num) (hxE_mem8 _) (hres_info t).1
  have hB_nn : 0 ≤ B * rbar ^ (4 * L) := by
    have := gaussStdMoment_even_nonneg 4
    have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
    have hC1_nn : 0 ≤ C1 := mul_nonneg (sq_nonneg _) hCψ_nn
    dsimp [B]
    positivity
  have hf_int : ∀ t ∈ Finset.Ico (ingWeiOrigin ε T) T, ∀ i : Fin L,
      ∫ ω, f t i ω ^ 4 ∂P ≤ B * rbar ^ (4 * L) := fun t _ i => by
    have hpow : (fun ω => f t i ω ^ 4) =
        fun ω => exactFilter ψ e ((t : ℤ) - (i : ℕ)) ω ^ 4 *
          residAR ψ (v : ℝ) e L (t : ℤ) ω ^ 4 := by
      ext ω; dsimp [f]; ring
    rw [hpow]
    refine (integral_four_prod_le (hxE_mem8 _) (hres_info t).1).trans ?_
    have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
    have hC1_nn : 0 ≤ C1 := mul_nonneg (sq_nonneg _) hCψ_nn
    have hgm_nn : 0 ≤ gaussStdMoment 8 := by
      simpa using gaussStdMoment_even_nonneg 4
    have hs1 : Real.sqrt (∫ ω, exactFilter ψ e ((t : ℤ) - (i : ℕ)) ω ^ 8 ∂P) ≤
        ((v : ℝ) * Cψ) ^ 2 * Real.sqrt (gaussStdMoment 8) := by
      calc Real.sqrt (∫ ω, exactFilter ψ e ((t : ℤ) - (i : ℕ)) ω ^ 8 ∂P)
          ≤ Real.sqrt (((v : ℝ) * Cψ) ^ 4 * gaussStdMoment 8) := Real.sqrt_le_sqrt (hxE_int8 _)
        _ = Real.sqrt ((((v : ℝ) * Cψ) ^ 2) ^ 2 * gaussStdMoment 8) := by ring_nf
        _ = ((v : ℝ) * Cψ) ^ 2 * Real.sqrt (gaussStdMoment 8) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
    have hs2 : Real.sqrt (∫ ω, residAR ψ (v : ℝ) e L (t : ℤ) ω ^ 8 ∂P) ≤
        ((v : ℝ) * C1 * rbar ^ (2 * L)) ^ 2 * Real.sqrt (gaussStdMoment 8) := by
      calc Real.sqrt (∫ ω, residAR ψ (v : ℝ) e L (t : ℤ) ω ^ 8 ∂P)
          ≤ Real.sqrt (((v : ℝ) * C1 * rbar ^ (2 * L)) ^ 4 * gaussStdMoment 8) :=
            Real.sqrt_le_sqrt (hres_info t).2
        _ = Real.sqrt ((((v : ℝ) * C1 * rbar ^ (2 * L)) ^ 2) ^ 2 * gaussStdMoment 8) := by ring_nf
        _ = ((v : ℝ) * C1 * rbar ^ (2 * L)) ^ 2 * Real.sqrt (gaussStdMoment 8) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
    calc Real.sqrt (∫ ω, exactFilter ψ e ((t : ℤ) - (i : ℕ)) ω ^ 8 ∂P) *
          Real.sqrt (∫ ω, residAR ψ (v : ℝ) e L (t : ℤ) ω ^ 8 ∂P)
        ≤ (((v : ℝ) * Cψ) ^ 2 * Real.sqrt (gaussStdMoment 8)) *
            (((v : ℝ) * C1 * rbar ^ (2 * L)) ^ 2 * Real.sqrt (gaussStdMoment 8)) :=
          mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by positivity)
      _ = ((v : ℝ) * Cψ) ^ 2 * ((v : ℝ) * C1) ^ 2 *
            (Real.sqrt (gaussStdMoment 8) * Real.sqrt (gaussStdMoment 8)) *
            (rbar ^ (2 * L)) ^ 2 := by ring
      _ = B * rbar ^ (4 * L) := by
          rw [Real.mul_self_sqrt hgm_nn]
          dsimp [B]; ring
  have havg := avg_innov_vecNorm_pow_four_le (Finset.Ico (ingWeiOrigin ε T) T)
    ((ingWeiSampleSize ε T : ℕ) : ℝ) hN_r f hf_mem hB_nn hf_int
  have _ := hK
  have hdiv1 : ((Finset.Ico (ingWeiOrigin ε T) T).card : ℝ) / ((ingWeiSampleSize ε T : ℕ) : ℝ) = 1 := by
    rw [hcard, div_self hN_r.ne']
  have heq_fn : (fun ω => vecNorm (fun i : Fin L =>
      (∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T, f t i ω) / ((ingWeiSampleSize ε T : ℕ) : ℝ))) =
      fun ω => vecNorm (residScore ψ (v : ℝ) e c ε T ω) := by
    ext ω; rfl
  rw [heq_fn] at havg
  refine ⟨havg.1, ?_⟩
  refine havg.2.trans_eq ?_
  rw [hdiv1]
  ring

private lemma avg_innov_vecNorm_pow_eight_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ} (S : Finset ℕ) (denom : ℝ) (hden : 0 < denom)
    (f : ℕ → Fin L → Ω → ℝ) (hf_mem : ∀ t ∈ S, ∀ i : Fin L, MemLp (f t i) 8 P)
    {B : ℝ} (hB : 0 ≤ B) (hf_int : ∀ t ∈ S, ∀ i : Fin L, ∫ ω, f t i ω ^ 8 ∂P ≤ B) :
    MemLp (fun ω => vecNorm (fun i => (∑ t ∈ S, f t i ω) / denom)) 8 P ∧
    ∫ ω, vecNorm (fun i => (∑ t ∈ S, f t i ω) / denom) ^ 8 ∂P ≤
      (L : ℝ) ^ 4 * ((S.card : ℝ) / denom) ^ 8 * B := by
  let vω : Ω → Fin L → ℝ := fun ω i => (∑ t ∈ S, f t i ω) / denom
  have hv_mem : ∀ i : Fin L, MemLp (fun ω => vω ω i) 8 P := fun i => by
    have h1 : MemLp (fun ω => denom⁻¹ * ∑ t ∈ S, f t i ω) 8 P :=
      (memLp_finsetSum S fun t ht => hf_mem t ht i).const_mul _
    have h2 : (fun ω => vω ω i) = fun ω => denom⁻¹ * ∑ t ∈ S, f t i ω :=
      funext fun ω => by dsimp [vω]; rw [div_eq_inv_mul]
    rwa [h2]
  have hvec_mem : MemLp (fun ω => vecNorm (vω ω)) 8 P := by
    have hmeas : AEStronglyMeasurable (fun ω => vecNorm (vω ω)) P :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (memLp_finsetSum Finset.univ fun i _ =>
          memLp_mul_of_memLp_two_mul (p := 4) (by norm_num) (hv_mem i) (hv_mem i)).aestronglyMeasurable
    have hdom : MemLp (fun ω => ∑ i : Fin L, |vω ω i|) 8 P :=
      memLp_finsetSum _ fun i _ => (hv_mem i).abs
    refine hdom.mono hmeas (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (vecNorm_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    have hsq : vecNorm (vω ω) ^ 2 ≤ (∑ i : Fin L, |vω ω i|) ^ 2 := by
      rw [vecNorm_sq]
      calc vω ω ⬝ᵥ vω ω
          = ∑ i : Fin L, |vω ω i| * |vω ω i| := by
            dsimp [dotProduct]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← sq, ← sq_abs, sq]
        _ ≤ (∑ i : Fin L, |vω ω i|) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun j : Fin L => |vω ω j|)
                (fun j _ => abs_nonneg _) (Finset.mem_univ i))
              (abs_nonneg _)
    rw [← Real.sqrt_sq (vecNorm_nonneg _),
      ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  refine ⟨hvec_mem, ?_⟩
  have hB0 : 0 ≤ (L : ℝ) ^ 4 * ((S.card : ℝ) / denom) ^ 8 * B :=
    mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4)
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hden.le) 8)) hB
  by_cases hScard : S.card = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp hScard
    calc ∫ ω, vecNorm (vω ω) ^ 8 ∂P
        = 0 := by simp [vω, hSe, vecNorm, dotProduct]
      _ ≤ (L : ℝ) ^ 4 * ((S.card : ℝ) / denom) ^ 8 * B := hB0
  have hSpos : 0 < S.card := Nat.pos_of_ne_zero hScard
  have hS_rpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSpos
  have hint8 : ∀ i : Fin L, Integrable (fun ω => vω ω i ^ 8) P :=
    fun i => integrable_pow_of_memLp (hv_mem i)
  have hpt : ∀ ω : Ω, vecNorm (vω ω) ^ 8 ≤ (L : ℝ) ^ 3 * ∑ i : Fin L, vω ω i ^ 8 :=
    fun ω => vecNorm_pow_eight_le (vω ω)
  have hpt_avg : ∀ (i : Fin L) (ω : Ω), vω ω i ^ 8 ≤
      ((S.card : ℝ) / denom) ^ 8 * ((∑ t ∈ S, f t i ω ^ 8) / (S.card : ℝ)) := fun i ω => by
    have hfactor : vω ω i = ((S.card : ℝ) / denom) * ((∑ t ∈ S, f t i ω) / (S.card : ℝ)) := by
      dsimp [vω]; field_simp [hS_rpos.ne', hden.ne']
    have habs_avg : ((∑ t ∈ S, f t i ω) / (S.card : ℝ)) ^ 8 ≤
        ((∑ t ∈ S, |f t i ω|) / (S.card : ℝ)) ^ 8 := by
      have h8eq : ∀ r : ℝ, r ^ 8 = |r| ^ 8 := fun r => by
        rw [show r ^ 8 = (r ^ 2) ^ 4 by ring, ← sq_abs r]; ring
      rw [h8eq ((∑ t ∈ S, f t i ω) / (S.card : ℝ))]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 8
      rw [abs_div, abs_of_pos hS_rpos]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ S) hS_rpos.le
    rw [hfactor, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (habs_avg.trans (finite_avg_pow_eight_le S hSpos (fun t => f t i ω))) (by positivity)
  have hint_avg : ∀ i : Fin L, Integrable (fun ω =>
      ((S.card : ℝ) / denom) ^ 8 * ((∑ t ∈ S, f t i ω ^ 8) / (S.card : ℝ))) P := fun i =>
    ((integrable_finsetSum S fun t ht =>
      integrable_pow_of_memLp (hf_mem t ht i)).div_const _).const_mul _
  have hv_int_le : ∀ i : Fin L, ∫ ω, vω ω i ^ 8 ∂P ≤ ((S.card : ℝ) / denom) ^ 8 * B := fun i => by
    calc ∫ ω, vω ω i ^ 8 ∂P
        ≤ ∫ ω, ((S.card : ℝ) / denom) ^ 8 *
            ((∑ t ∈ S, f t i ω ^ 8) / (S.card : ℝ)) ∂P :=
          integral_mono (hint8 i) (hint_avg i) (hpt_avg i)
      _ = ((S.card : ℝ) / denom) ^ 8 *
            ((∑ t ∈ S, ∫ ω, f t i ω ^ 8 ∂P) / (S.card : ℝ)) := by
          rw [integral_const_mul, integral_div,
            integral_finsetSum S fun t ht => integrable_pow_of_memLp (hf_mem t ht i)]
      _ ≤ ((S.card : ℝ) / denom) ^ 8 * ((∑ _t ∈ S, B) / (S.card : ℝ)) := by
          gcongr with t ht
          exact hf_int t ht i
      _ = ((S.card : ℝ) / denom) ^ 8 * B := by
          simp [Finset.sum_const, nsmul_eq_mul, hS_rpos.ne']
  calc ∫ ω, vecNorm (vω ω) ^ 8 ∂P
      ≤ ∫ ω, (L : ℝ) ^ 3 * ∑ i : Fin L, vω ω i ^ 8 ∂P :=
        integral_mono (integrable_pow_of_memLp hvec_mem)
          ((integrable_finsetSum Finset.univ fun i _ => hint8 i).const_mul _) hpt
    _ = (L : ℝ) ^ 3 * ∑ i : Fin L, ∫ ω, vω ω i ^ 8 ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hint8 i]
    _ ≤ (L : ℝ) ^ 3 * ∑ _i : Fin L, ((S.card : ℝ) / denom) ^ 8 * B := by
        gcongr with i _
        exact hv_int_le i
    _ = (L : ℝ) ^ 4 * ((S.card : ℝ) / denom) ^ 8 * B := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma lagVec_vecNorm_pow_eight_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (y : ℤ → Ω → ℝ) (hy_mem : ∀ t, MemLp (y t) 8 P)
    {B : ℝ} (hB : 0 ≤ B) (hy_int : ∀ t, ∫ ω, y t ω ^ 8 ∂P ≤ B) (L : ℕ) (t : ℤ) :
    MemLp (fun ω => vecNorm (lagVec y L t ω)) 8 P ∧
    ∫ ω, vecNorm (lagVec y L t ω) ^ 8 ∂P ≤ (L : ℝ) ^ 4 * B := by
  have hv_mem : MemLp (fun ω => vecNorm (lagVec y L t ω)) 8 P := by
    have hmeas : AEStronglyMeasurable (fun ω => vecNorm (lagVec y L t ω)) P :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (memLp_finsetSum Finset.univ fun i _ =>
          memLp_mul_of_memLp_two_mul (p := 4) (by norm_num) (hy_mem _) (hy_mem _)).aestronglyMeasurable
    have hdom : MemLp (fun ω => ∑ i : Fin L, |lagVec y L t ω i|) 8 P :=
      memLp_finsetSum _ fun i _ => (hy_mem _).abs
    refine hdom.mono hmeas (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (vecNorm_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    have hsq : vecNorm (lagVec y L t ω) ^ 2 ≤ (∑ i : Fin L, |lagVec y L t ω i|) ^ 2 := by
      rw [vecNorm_sq]
      calc lagVec y L t ω ⬝ᵥ lagVec y L t ω
          = ∑ i : Fin L, |lagVec y L t ω i| * |lagVec y L t ω i| := by
            dsimp [dotProduct]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← sq, ← sq_abs, sq]
        _ ≤ (∑ i : Fin L, |lagVec y L t ω i|) ^ 2 := by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun j : Fin L => |lagVec y L t ω j|)
                (fun j _ => abs_nonneg _) (Finset.mem_univ i))
              (abs_nonneg _)
    rw [← Real.sqrt_sq (vecNorm_nonneg _),
      ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  refine ⟨hv_mem, ?_⟩
  by_cases hL0 : L = 0
  · subst hL0
    have hB0 : 0 ≤ ((0 : ℕ) : ℝ) ^ 4 * B := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) hB
    calc ∫ ω, vecNorm (lagVec y 0 t ω) ^ 8 ∂P = 0 := by simp [vecNorm, dotProduct]
      _ ≤ ((0 : ℕ) : ℝ) ^ 4 * B := hB0
  have hint8 : ∀ i : Fin L, Integrable (fun ω => lagVec y L t ω i ^ 8) P :=
    fun i => integrable_pow_of_memLp (hy_mem _)
  calc ∫ ω, vecNorm (lagVec y L t ω) ^ 8 ∂P
      ≤ ∫ ω, (L : ℝ) ^ 3 * ∑ i : Fin L, lagVec y L t ω i ^ 8 ∂P :=
        integral_mono (integrable_pow_of_memLp hv_mem)
          ((integrable_finsetSum Finset.univ fun i _ => hint8 i).const_mul _)
          (fun ω => vecNorm_pow_eight_le _)
    _ = (L : ℝ) ^ 3 * ∑ i : Fin L, ∫ ω, lagVec y L t ω i ^ 8 ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => hint8 i]
    _ ≤ (L : ℝ) ^ 3 * ∑ _i : Fin L, B := by
        gcongr with i _; exact hy_int _
    _ = (L : ℝ) ^ 4 * B := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma add3_pow_four_le (a b c : ℝ) :
    (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    have : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
    linarith
  have h2 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    have : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 + (b ^ 2 - c ^ 2) ^ 2 + (c ^ 2 - a ^ 2) ^ 2 := by positivity
    linarith
  calc (a + b + c) ^ 4 = ((a + b + c) ^ 2) ^ 2 := by ring
    _ ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 9 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by ring
    _ ≤ 9 * (3 * (a ^ 4 + b ^ 4 + c ^ 4)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ = 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by ring

open Classical in
private lemma ingWei_proj_err_vanish {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|))
    {C_M c ε : ℝ} (hc_rate : 1 / 2 < c * Real.log (1 / rbar)) :
    let L : ℕ → ℕ := ingWeiLag c
    let err_proj : ℕ → Ω → ℝ := fun T ω =>
      if hiEvent ψ e (v : ℝ) C_M c ε T ω then
        residAR ψ (v : ℝ) e (L T) (T : ℤ) ω
      else 0
    (∀ᶠ T : ℕ in atTop, MemLp (err_proj T) 2 P) ∧
      Tendsto (fun T : ℕ =>
        ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) * ∫ ω, err_proj T ω ^ 2 ∂P) atTop (𝓝 0) := by
  intro L err_proj
  classical
  have hlogr_pos : 0 < Real.log (1 / rbar) := Real.log_pos (one_lt_one_div hrbar0 hrbar1)
  have hc : 0 < c := by nlinarith
  let Cψ : ℝ := (1 - ρ ^ 2)⁻¹
  let C1 : ℝ := (A / (1 - rbar)) ^ 2 * Cψ
  have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
  have hC1_nn : 0 ≤ C1 := mul_nonneg (sq_nonneg _) hCψ_nn
  have hmem : ∀ᶠ T : ℕ in atTop, MemLp (err_proj T) 2 P := by
    filter_upwards with T
    have hm_res : MemLp (residAR ψ (v : ℝ) e (L T) (T : ℤ)) 2 P :=
      (residAR_moments he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum hA
        hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hψ_summ (L T) (T : ℤ)).1.mono_exponent
        (by norm_num)
    have hmeas_ind : Measurable (err_proj T) := by
      dsimp [err_proj]
      exact Measurable.ite (measurableSet_hiEvent ψ he_meas (v : ℝ) C_M c ε T)
        (measurable_residAR he_meas ψ (v : ℝ) (L T) (T : ℤ)) measurable_const
    refine hm_res.mono hmeas_ind.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    dsimp [err_proj]
    split_ifs
    · exact le_rfl
    · simp
  have htend_rpow : Tendsto (fun T : ℕ => C1 * ((T : ℝ) * (L T : ℝ) * rbar ^ (2 * L T)))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C1)).mul (tendsto_T_mul_L_mul_rpow hrbar0 hrbar1 hc_rate)
  refine ⟨hmem, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rpow
    (eventually_ge_atTop 1 |>.mono fun T _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _)))
        (integral_nonneg fun _ => sq_nonneg _)) ?_⟩
  filter_upwards [hmem, ingWeiLag_ge_one hc] with T hmemT hL1
  have hL1_r : (1 : ℝ) ≤ (L T : ℝ) := by exact_mod_cast hL1
  have hres_mom := residAR_moments he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum
    hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hψ_summ (L T) (T : ℤ)
  have hint_err : Integrable (fun ω => err_proj T ω ^ 2) P := integrable_pow_of_memLp hmemT
  have hint_res : Integrable (fun ω => residAR ψ (v : ℝ) e (L T) (T : ℤ) ω ^ 2) P :=
    integrable_pow_of_memLp (hres_mom.1.mono_exponent (by norm_num))
  have hint_le : ∫ ω, err_proj T ω ^ 2 ∂P ≤
      (v : ℝ) * (C1 * rbar ^ (2 * L T)) := by
    calc ∫ ω, err_proj T ω ^ 2 ∂P
        ≤ ∫ ω, residAR ψ (v : ℝ) e (L T) (T : ℤ) ω ^ 2 ∂P :=
          integral_mono hint_err hint_res fun ω => by
            dsimp [err_proj]; split_ifs <;> simp [sq_nonneg]
      _ ≤ (v : ℝ) * (C1 * rbar ^ (2 * L T)) := by
          simpa [C1, Cψ, mul_assoc] using hres_mom.2.1
  have hscale_nn : 0 ≤ (T : ℝ) / ((v : ℝ) * (L T : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _))
  calc ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) * ∫ ω, err_proj T ω ^ 2 ∂P
      ≤ ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) * ((v : ℝ) * (C1 * rbar ^ (2 * L T))) :=
        mul_le_mul_of_nonneg_left hint_le hscale_nn
    _ = ((T : ℝ) / (L T : ℝ)) * (C1 * rbar ^ (2 * L T)) := by
        field_simp [hv.ne', (show (0 : ℝ) < (L T : ℝ) by linarith).ne']
    _ ≤ ((T : ℝ) * (L T : ℝ)) * (C1 * rbar ^ (2 * L T)) := by
        have hdiv : (T : ℝ) / (L T : ℝ) ≤ (T : ℝ) * (L T : ℝ) := by
          calc (T : ℝ) / (L T : ℝ) ≤ (T : ℝ) / 1 :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hL1_r
            _ = (T : ℝ) * 1 := by ring
            _ ≤ (T : ℝ) * (L T : ℝ) := mul_le_mul_of_nonneg_left hL1_r (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right hdiv (mul_nonneg hC1_nn (pow_nonneg hrbar0.le _))
    _ = C1 * ((T : ℝ) * (L T : ℝ) * rbar ^ (2 * L T)) := by ring

open Classical in
private lemma ingWei_mat_err_vanish {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|))
    {C_M c ε R_cut : ℝ} (hc : 0 < c) (hε : 0 < ε) (hR : 2 ≤ R_cut)
    (hc_M : ∀ᶠ T : ℕ in atTop, ∀ ω, hiEvent ψ e (v : ℝ) C_M c ε T ω →
      frobNorm (sampleGram (exactFilter ψ e) c ε T ω - popGram ψ (v : ℝ) (ingWeiLag c T)) ≤
        (ingWeiLag c T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ) ∧
      vecNorm (innovScore (exactFilter ψ e) e c ε T ω) ≤
        Real.sqrt (ingWeiLag c T) * (T : ℝ) ^ (-3 / 8 : ℝ) ∧
      ingWeiGoodEvent (exactFilter ψ e) c ε R_cut (v : ℝ) T ω) :
    let L : ℕ → ℕ := ingWeiLag c
    let xE := exactFilter ψ e
    let err_mat : ℕ → Ω → ℝ := fun T ω =>
      if hiEvent ψ e (v : ℝ) C_M c ε T ω then
        -((((sampleGram xE c ε T ω)⁻¹ - (popGram ψ (v : ℝ) (L T))⁻¹) *ᵥ
            innovScore xE e c ε T ω) ⬝ᵥ
          lagVec xE (L T) (T : ℤ) ω)
      else 0
    (∀ᶠ T : ℕ in atTop, MemLp (err_mat T) 2 P) ∧
      Tendsto (fun T : ℕ =>
        ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) * ∫ ω, err_mat T ω ^ 2 ∂P) atTop (𝓝 0) := by
  intro L xE err_mat
  have _ := hR
  have _ := hε
  let Cψ : ℝ := (1 - ρ ^ 2)⁻¹
  let Bx4 : ℝ := ((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4
  have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
  have hBx4_nn : 0 ≤ Bx4 := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
  have hxE_mem4 : ∀ s : ℤ, MemLp (xE s) 4 P :=
    fun s => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ s 4
  have hxE_int4 : ∀ s : ℤ, ∫ ω, xE s ω ^ 4 ∂P ≤ Bx4 := fun s => by
    simpa [Bx4, Cψ, show (2 * 2 : ℕ) = 4 by rfl] using
      (exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ).1 2 s
  have hbound : ∀ᶠ T : ℕ in atTop, MemLp (err_mat T) 2 P ∧
      ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) * ∫ ω, err_mat T ω ^ 2 ∂P ≤
        ((8 / (v : ℝ)) ^ 4 * (2 * c) ^ 3 * Real.sqrt Bx4 / (v : ℝ)) *
          (T : ℝ) ^ (-5 / 16 : ℝ) := by
    filter_upwards [hc_M, ingWeiLag_ge_one hc, ingWeiLag_le_mul_log hc,
      log_le_rpow_eventually (r := 1 / 16) (by norm_num), eventually_ge_atTop 2]
      with T hhiT hL1 hL_log hlog_rp hT2
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hL_pos : (0 : ℝ) < (L T : ℝ) := Nat.cast_pos.mpr hL1
    have hL_rp : (L T : ℝ) ≤ 2 * c * (T : ℝ) ^ (1 / 16 : ℝ) :=
      hL_log.trans (mul_le_mul_of_nonneg_left hlog_rp (by linarith))
    have hxvec := lagVec_vecNorm_pow_four_le xE hxE_mem4 hBx4_nn hxE_int4 (L T) (T : ℤ)
    let coef : ℝ := ((v : ℝ) / 8)⁻¹ ^ 2 * ((L T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) *
      (Real.sqrt (L T) * (T : ℝ) ^ (-3 / 8 : ℝ))
    have hcoef_nn : 0 ≤ coef := by
      dsimp [coef]; positivity
    have hpt : ∀ ω : Ω, |err_mat T ω| ≤ coef * vecNorm (lagVec xE (L T) (T : ℤ) ω) := fun ω => by
      dsimp [err_mat]
      split_ifs with hω
      · have hhiω := hhiT ω hω
        have hG_floor : MinEigFloor (popGram ψ (v : ℝ) (L T)) ((v : ℝ) / 8) := fun u => by
          have h4 := (ingWei_popGram_spectral_bounds hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0
            hrbar1 hφ_decay hv.le (L T) u).1
          have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
          calc (v : ℝ) / 8 * (u ⬝ᵥ u) ≤ (v : ℝ) / 4 * (u ⬝ᵥ u) :=
                mul_le_mul_of_nonneg_right (by linarith) hu_nn
            _ ≤ u ⬝ᵥ (popGram ψ (v : ℝ) (L T) *ᵥ u) := h4
        have hmat_norm : vecNorm (((sampleGram xE c ε T ω)⁻¹ - (popGram ψ (v : ℝ) (L T))⁻¹) *ᵥ
              innovScore xE e c ε T ω) ≤
            ((v : ℝ) / 8)⁻¹ ^ 2 *
              frobNorm (sampleGram xE c ε T ω - popGram ψ (v : ℝ) (L T)) *
              vecNorm (innovScore xE e c ε T ω) := by
          have h0 := minEigFloor_inv_sub_inv_mulVec_norm_le
            (sampleGram_transpose xE c ε T ω) (popGram_transpose ψ (v : ℝ) (L T))
            (by linarith : 0 < (v : ℝ) / 8) (by linarith : 0 < (v : ℝ) / 8)
            hhiω.2.2.1 hG_floor (innovScore xE e c ε T ω)
          exact h0.trans_eq (by ring)
        have hdot := dotProduct_le_vecNorm_mul
          (((sampleGram xE c ε T ω)⁻¹ - (popGram ψ (v : ℝ) (L T))⁻¹) *ᵥ
            innovScore xE e c ε T ω) (lagVec xE (L T) (T : ℤ) ω)
        rw [abs_neg]
        refine hdot.trans (mul_le_mul_of_nonneg_right ?_ (vecNorm_nonneg _))
        calc vecNorm (((sampleGram xE c ε T ω)⁻¹ - (popGram ψ (v : ℝ) (L T))⁻¹) *ᵥ
              innovScore xE e c ε T ω)
            ≤ ((v : ℝ) / 8)⁻¹ ^ 2 *
                frobNorm (sampleGram xE c ε T ω - popGram ψ (v : ℝ) (L T)) *
                vecNorm (innovScore xE e c ε T ω) := hmat_norm
          _ ≤ ((v : ℝ) / 8)⁻¹ ^ 2 * ((L T : ℝ) * (T : ℝ) ^ (-3 / 8 : ℝ)) *
                (Real.sqrt (L T) * (T : ℝ) ^ (-3 / 8 : ℝ)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hhiω.1 (sq_nonneg _))
                hhiω.2.1 (vecNorm_nonneg _) (by positivity)
      · rw [abs_zero]
        exact mul_nonneg hcoef_nn (vecNorm_nonneg _)
    have hmeas_xE : ∀ s : ℤ, Measurable (xE s) := measurable_exactFilter ψ he_meas
    have hmeas_err : Measurable (err_mat T) := by
      dsimp [err_mat]
      refine Measurable.ite (measurableSet_hiEvent ψ he_meas (v : ℝ) C_M c ε T) ?_ measurable_const
      refine Measurable.neg ?_
      simp only [dotProduct, mulVec, Matrix.sub_apply]
      refine Finset.measurable_sum _ fun i _ => ?_
      refine (Finset.measurable_sum _ fun j _ => ?_).mul
        ((hmeas_xE _))
      have hm_inv := measurable_matrix_inv (measurable_sampleGram hmeas_xE c ε T)
      exact ((hm_inv i j).sub measurable_const).mul (measurable_innovScore hmeas_xE he_meas c ε T j)
    have hdom_mem2 : MemLp (fun ω => coef * vecNorm (lagVec xE (L T) (T : ℤ) ω)) 2 P :=
      (hxvec.1.mono_exponent (by norm_num)).const_mul _
    have herr_mem2 : MemLp (err_mat T) 2 P := by
      refine hdom_mem2.mono hmeas_err.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hcoef_nn (vecNorm_nonneg _))]
      exact hpt ω
    refine ⟨herr_mem2, ?_⟩
    have hpt_sq : ∀ ω : Ω, err_mat T ω ^ 2 ≤
        coef ^ 2 * vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 2 := fun ω => by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hpt ω) 2).trans_eq (by ring)
    have hx2_int : Integrable (fun ω => vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 2) P :=
      integrable_pow_of_memLp (hxvec.1.mono_exponent (by norm_num))
    have hvec2_le : ∫ ω, vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 2 ∂P ≤
        (L T : ℝ) * Real.sqrt Bx4 := by
      have h1 : MemLp (fun _ : Ω => (1 : ℝ)) 4 P := memLp_const 1
      have hcs := integral_sq_prod_le h1 hxvec.1
      simp only [one_pow, one_mul, integral_const, smul_eq_mul, mul_one,
        probReal_univ, Real.sqrt_one] at hcs
      refine hcs.trans ?_
      calc Real.sqrt (∫ ω, vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P)
          ≤ Real.sqrt ((L T : ℝ) ^ 2 * Bx4) := Real.sqrt_le_sqrt hxvec.2
        _ = (L T : ℝ) * Real.sqrt Bx4 := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    have hcoef_sq : coef ^ 2 =
        (8 / (v : ℝ)) ^ 4 * (L T : ℝ) ^ 3 * (T : ℝ) ^ (-3 / 2 : ℝ) := by
      have h8 : ((v : ℝ) / 8)⁻¹ = 8 / (v : ℝ) := by field_simp [hv.ne']
      have hsqL : Real.sqrt (L T) ^ 2 = (L T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have hrp : ((T : ℝ) ^ (-3 / 8 : ℝ)) ^ 4 = (T : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ((T : ℝ) ^ (-3 / 8 : ℝ)) 4, ← Real.rpow_mul hTpos.le]
        congr 1; norm_num
      calc coef ^ 2
          = ((v : ℝ) / 8)⁻¹ ^ 4 * (L T : ℝ) ^ 2 * Real.sqrt (L T) ^ 2 *
              ((T : ℝ) ^ (-3 / 8 : ℝ)) ^ 4 := by dsimp [coef]; ring
        _ = (8 / (v : ℝ)) ^ 4 * (L T : ℝ) ^ 3 * (T : ℝ) ^ (-3 / 2 : ℝ) := by
            rw [h8, hsqL, hrp]; ring
    have hint_err_le : ∫ ω, err_mat T ω ^ 2 ∂P ≤
        (8 / (v : ℝ)) ^ 4 * (L T : ℝ) ^ 4 * (T : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt Bx4 := by
      calc ∫ ω, err_mat T ω ^ 2 ∂P
          ≤ ∫ ω, coef ^ 2 * vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 2 ∂P :=
            integral_mono (integrable_pow_of_memLp herr_mem2) (hx2_int.const_mul _) hpt_sq
        _ = coef ^ 2 * ∫ ω, vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 2 ∂P :=
            integral_const_mul _ _
        _ ≤ coef ^ 2 * ((L T : ℝ) * Real.sqrt Bx4) :=
            mul_le_mul_of_nonneg_left hvec2_le (sq_nonneg _)
        _ = (8 / (v : ℝ)) ^ 4 * (L T : ℝ) ^ 4 * (T : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt Bx4 := by
            rw [hcoef_sq]; ring
    have hrp_comb : (T : ℝ) * (T : ℝ) ^ (-3 / 2 : ℝ) * ((T : ℝ) ^ (1 / 16 : ℝ)) ^ 3 =
        (T : ℝ) ^ (-5 / 16 : ℝ) := by
      conv_lhs => lhs; lhs; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_natCast ((T : ℝ) ^ (1 / 16 : ℝ)) 3, ← Real.rpow_mul hTpos.le,
        ← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
      congr 1; norm_num
    have hL3_rp : (L T : ℝ) ^ 3 ≤ (2 * c) ^ 3 * ((T : ℝ) ^ (1 / 16 : ℝ)) ^ 3 := by
      calc (L T : ℝ) ^ 3
          ≤ (2 * c * (T : ℝ) ^ (1 / 16 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ hL_pos.le hL_rp 3
        _ = (2 * c) ^ 3 * ((T : ℝ) ^ (1 / 16 : ℝ)) ^ 3 := by ring
    have hscale_nn : 0 ≤ (T : ℝ) / ((v : ℝ) * (L T : ℝ)) :=
      div_nonneg hTpos.le (mul_nonneg v.2 hL_pos.le)
    calc ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) * ∫ ω, err_mat T ω ^ 2 ∂P
        ≤ ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) *
            ((8 / (v : ℝ)) ^ 4 * (L T : ℝ) ^ 4 * (T : ℝ) ^ (-3 / 2 : ℝ) * Real.sqrt Bx4) :=
          mul_le_mul_of_nonneg_left hint_err_le hscale_nn
      _ = ((8 / (v : ℝ)) ^ 4 * Real.sqrt Bx4 / (v : ℝ)) *
            ((T : ℝ) * (T : ℝ) ^ (-3 / 2 : ℝ) * (L T : ℝ) ^ 3) := by
          field_simp [hv.ne', hL_pos.ne']
      _ ≤ ((8 / (v : ℝ)) ^ 4 * Real.sqrt Bx4 / (v : ℝ)) *
            ((T : ℝ) * (T : ℝ) ^ (-3 / 2 : ℝ) * ((2 * c) ^ 3 * ((T : ℝ) ^ (1 / 16 : ℝ)) ^ 3)) := by
          gcongr
      _ = ((8 / (v : ℝ)) ^ 4 * (2 * c) ^ 3 * Real.sqrt Bx4 / (v : ℝ)) *
            ((T : ℝ) * (T : ℝ) ^ (-3 / 2 : ℝ) * ((T : ℝ) ^ (1 / 16 : ℝ)) ^ 3) := by ring
      _ = ((8 / (v : ℝ)) ^ 4 * (2 * c) ^ 3 * Real.sqrt Bx4 / (v : ℝ)) *
            (T : ℝ) ^ (-5 / 16 : ℝ) := by rw [hrp_comb]
  have htend_rhs : Tendsto (fun T : ℕ =>
      ((8 / (v : ℝ)) ^ 4 * (2 * c) ^ 3 * Real.sqrt Bx4 / (v : ℝ)) *
        (T : ℝ) ^ (-5 / 16 : ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun T : ℕ => (T : ℝ) ^ (-5 / 16 : ℝ)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 16)).comp
        tendsto_natCast_atTop_atTop
      refine h1.congr fun T => ?_
      simp only [Function.comp_def]
      congr 1; norm_num
    simpa using tendsto_const_nhds.mul ht
  refine ⟨hbound.mono fun _ h => h.1, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htend_rhs (eventually_ge_atTop 1 |>.mono fun _ _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _)))
        (integral_nonneg fun _ => sq_nonneg _))
    (hbound.mono fun _ h => h.2)⟩

open Classical in
private lemma ingWei_res_err_vanish {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|))
    {C_M c ε R_cut : ℝ} (hc_rate : 1 / 2 < c * Real.log (1 / rbar)) (hε : 0 < ε)
    (hc_M : ∀ᶠ T : ℕ in atTop, ∀ ω, hiEvent ψ e (v : ℝ) C_M c ε T ω →
      ingWeiGoodEvent (exactFilter ψ e) c ε R_cut (v : ℝ) T ω) :
    let L : ℕ → ℕ := ingWeiLag c
    let xE := exactFilter ψ e
    let err_res : ℕ → Ω → ℝ := fun T ω =>
      if hiEvent ψ e (v : ℝ) C_M c ε T ω then
        -(((sampleGram xE c ε T ω)⁻¹ *ᵥ residScore ψ (v : ℝ) e c ε T ω) ⬝ᵥ
          lagVec xE (L T) (T : ℤ) ω)
      else 0
    (∀ᶠ T : ℕ in atTop, MemLp (err_res T) 2 P) ∧
      Tendsto (fun T : ℕ =>
        ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) * ∫ ω, err_res T ω ^ 2 ∂P) atTop (𝓝 0) := by
  intro L xE err_res
  classical
  have hlogr_pos : 0 < Real.log (1 / rbar) := Real.log_pos (one_lt_one_div hrbar0 hrbar1)
  have hc : 0 < c := by nlinarith
  let Cψ : ℝ := (1 - ρ ^ 2)⁻¹
  let C1 : ℝ := (A / (1 - rbar)) ^ 2 * Cψ
  let B_res : ℝ := ((v : ℝ) * Cψ) ^ 2 * ((v : ℝ) * C1) ^ 2 * gaussStdMoment 8
  let Bx4 : ℝ := ((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4
  have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
  have hBres_nn : 0 ≤ B_res := by
    have := gaussStdMoment_even_nonneg 4
    have hC1_nn : 0 ≤ C1 := mul_nonneg (sq_nonneg _) hCψ_nn
    dsimp [B_res]
    positivity
  have hBx4_nn : 0 ≤ Bx4 := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
  have hxE_mem4 : ∀ s : ℤ, MemLp (xE s) 4 P :=
    fun s => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ s 4
  have hxE_int4 : ∀ s : ℤ, ∫ ω, xE s ω ^ 4 ∂P ≤ Bx4 := fun s => by
    simpa [Bx4, Cψ, show (2 * 2 : ℕ) = 4 by rfl] using
      (exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ).1 2 s
  have hK_le : ∀ᶠ T : ℕ in atTop, ingWeiOrigin ε T ≤ T ∧ 0 < ingWeiSampleSize ε T := by
    filter_upwards [ingWeiSampleSize_ge_half hε, eventually_ge_atTop 2] with T hN hT2
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hNr_pos : (0 : ℝ) < (ingWeiSampleSize ε T : ℕ) := by linarith
    have hNpos : 0 < ingWeiSampleSize ε T := Nat.cast_pos.mp hNr_pos
    have hKlt : ingWeiOrigin ε T ≤ T := by
      exact (Nat.sub_pos_iff_lt.mp hNpos).le
    exact ⟨hKlt, hNpos⟩
  let C_coef : ℝ := (8 / (v : ℝ)) ^ 2 * Real.sqrt B_res * Real.sqrt Bx4 / (v : ℝ)
  have hbound : ∀ᶠ T : ℕ in atTop, MemLp (err_res T) 2 P ∧
      ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) * ∫ ω, err_res T ω ^ 2 ∂P ≤
        C_coef * ((T : ℝ) * (L T : ℝ) * rbar ^ (2 * L T)) := by
    filter_upwards [hc_M, hK_le, ingWeiLag_ge_one hc, eventually_ge_atTop 2]
      with T hhiT hKN hL1 hT2
    have hL_pos : (0 : ℝ) < (L T : ℝ) := Nat.cast_pos.mpr hL1
    have hxvec := lagVec_vecNorm_pow_four_le xE hxE_mem4 hBx4_nn hxE_int4 (L T) (T : ℤ)
    have hresvec := residScore_vecNorm_pow_four_le he_meas he_indep hv he_law hψ0 hψ_rec
      hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hψ_summ c ε hKN.1 hKN.2
    have hpt : ∀ ω : Ω, |err_res T ω| ≤
        (8 / (v : ℝ)) * (vecNorm (residScore ψ (v : ℝ) e c ε T ω) *
          vecNorm (lagVec xE (L T) (T : ℤ) ω)) := fun ω => by
      dsimp [err_res]
      split_ifs with hω
      · have hhiω := hhiT ω hω
        have hinv := minEigFloor_inv_mulVec_norm_le (sampleGram_transpose xE c ε T ω)
          (by linarith : 0 < (v : ℝ) / 8) hhiω.1 (residScore ψ (v : ℝ) e c ε T ω)
        have hdot := dotProduct_le_vecNorm_mul
          ((sampleGram xE c ε T ω)⁻¹ *ᵥ residScore ψ (v : ℝ) e c ε T ω)
          (lagVec xE (L T) (T : ℤ) ω)
        rw [abs_neg]
        have h8 : ((v : ℝ) / 8)⁻¹ = 8 / (v : ℝ) := by field_simp [hv.ne']
        refine hdot.trans ((mul_le_mul_of_nonneg_right hinv (vecNorm_nonneg _)).trans_eq ?_)
        rw [h8, mul_assoc]
      · rw [abs_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _))
    have hmeas_xE : ∀ s : ℤ, Measurable (xE s) := measurable_exactFilter ψ he_meas
    have hmeas_err : Measurable (err_res T) := by
      dsimp [err_res]
      refine Measurable.ite (measurableSet_hiEvent ψ he_meas (v : ℝ) C_M c ε T) ?_ measurable_const
      refine Measurable.neg ?_
      simp only [dotProduct, mulVec]
      refine Finset.measurable_sum _ fun i _ => ?_
      refine (Finset.measurable_sum _ fun j _ => ?_).mul (hmeas_xE _)
      have hm_inv := measurable_matrix_inv (measurable_sampleGram hmeas_xE c ε T)
      exact (hm_inv i j).mul (measurable_residScore he_meas ψ (v : ℝ) c ε T j)
    have hdom_mem2 : MemLp (fun ω => (8 / (v : ℝ)) * (vecNorm (residScore ψ (v : ℝ) e c ε T ω) *
        vecNorm (lagVec xE (L T) (T : ℤ) ω))) 2 P :=
      (memLp_mul_of_memLp_two_mul two_pos hresvec.1 hxvec.1).const_mul _
    have herr_mem2 : MemLp (err_res T) 2 P := by
      refine hdom_mem2.mono hmeas_err.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)))]
      exact hpt ω
    refine ⟨herr_mem2, ?_⟩
    have hpt_sq : ∀ ω : Ω, err_res T ω ^ 2 ≤
        (8 / (v : ℝ)) ^ 2 * (vecNorm (residScore ψ (v : ℝ) e c ε T ω) ^ 2 *
          vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 2) := fun ω => by
      have h1 : err_res T ω ^ 2 ≤ ((8 / (v : ℝ)) *
          (vecNorm (residScore ψ (v : ℝ) e c ε T ω) *
            vecNorm (lagVec xE (L T) (T : ℤ) ω))) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpt ω) 2
      exact h1.trans_eq (by ring)
    have hint_rhs : Integrable (fun ω =>
        (8 / (v : ℝ)) ^ 2 * (vecNorm (residScore ψ (v : ℝ) e c ε T ω) ^ 2 *
          vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 2)) P :=
      ((integrable_pow_of_memLp (memLp_mul_of_memLp_two_mul two_pos hresvec.1 hxvec.1)).congr
        (ae_of_all _ fun ω => by dsimp only; ring)).const_mul _
    have hs_res : Real.sqrt (∫ ω, vecNorm (residScore ψ (v : ℝ) e c ε T ω) ^ 4 ∂P) ≤
        (L T : ℝ) * Real.sqrt B_res * rbar ^ (2 * L T) := by
      have h4eq : rbar ^ (4 * L T) = (rbar ^ (2 * L T)) ^ 2 := by ring
      calc Real.sqrt (∫ ω, vecNorm (residScore ψ (v : ℝ) e c ε T ω) ^ 4 ∂P)
          ≤ Real.sqrt ((L T : ℝ) ^ 2 * (B_res * rbar ^ (4 * L T))) :=
            Real.sqrt_le_sqrt (by simpa [B_res, C1, Cψ, mul_assoc] using hresvec.2)
        _ = Real.sqrt ((L T : ℝ) ^ 2 * (rbar ^ (2 * L T)) ^ 2 * B_res) := by
            rw [h4eq]; ring_nf
        _ = (L T : ℝ) * rbar ^ (2 * L T) * Real.sqrt B_res := by
            rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
              Real.sqrt_sq (pow_nonneg hrbar0.le _)]
        _ = (L T : ℝ) * Real.sqrt B_res * rbar ^ (2 * L T) := by ring
    have hs_x : Real.sqrt (∫ ω, vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P) ≤
        (L T : ℝ) * Real.sqrt Bx4 := by
      calc Real.sqrt (∫ ω, vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P)
          ≤ Real.sqrt ((L T : ℝ) ^ 2 * Bx4) := Real.sqrt_le_sqrt hxvec.2
        _ = (L T : ℝ) * Real.sqrt Bx4 := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    have hint_le : ∫ ω, err_res T ω ^ 2 ∂P ≤
        (8 / (v : ℝ)) ^ 2 * ((L T : ℝ) ^ 2 * Real.sqrt B_res * Real.sqrt Bx4 *
          rbar ^ (2 * L T)) := by
      calc ∫ ω, err_res T ω ^ 2 ∂P
          ≤ ∫ ω, (8 / (v : ℝ)) ^ 2 * (vecNorm (residScore ψ (v : ℝ) e c ε T ω) ^ 2 *
              vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 2) ∂P :=
            integral_mono (integrable_pow_of_memLp herr_mem2) hint_rhs hpt_sq
        _ = (8 / (v : ℝ)) ^ 2 * ∫ ω, vecNorm (residScore ψ (v : ℝ) e c ε T ω) ^ 2 *
              vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 2 ∂P := integral_const_mul _ _
        _ ≤ (8 / (v : ℝ)) ^ 2 *
              (Real.sqrt (∫ ω, vecNorm (residScore ψ (v : ℝ) e c ε T ω) ^ 4 ∂P) *
                Real.sqrt (∫ ω, vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P)) :=
            mul_le_mul_of_nonneg_left (integral_sq_prod_le hresvec.1 hxvec.1) (sq_nonneg _)
        _ ≤ (8 / (v : ℝ)) ^ 2 *
              (((L T : ℝ) * Real.sqrt B_res * rbar ^ (2 * L T)) *
                ((L T : ℝ) * Real.sqrt Bx4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hs_res hs_x (Real.sqrt_nonneg _)
              (by positivity)) (sq_nonneg _)
        _ = (8 / (v : ℝ)) ^ 2 * ((L T : ℝ) ^ 2 * Real.sqrt B_res * Real.sqrt Bx4 *
              rbar ^ (2 * L T)) := by ring
    have hscale_nn : 0 ≤ (T : ℝ) / ((v : ℝ) * (L T : ℝ)) :=
      div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 hL_pos.le)
    calc ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) * ∫ ω, err_res T ω ^ 2 ∂P
        ≤ ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) *
            ((8 / (v : ℝ)) ^ 2 * ((L T : ℝ) ^ 2 * Real.sqrt B_res * Real.sqrt Bx4 *
              rbar ^ (2 * L T))) :=
          mul_le_mul_of_nonneg_left hint_le hscale_nn
      _ = C_coef * ((T : ℝ) * (L T : ℝ) * rbar ^ (2 * L T)) := by
          dsimp [C_coef]; field_simp [hv.ne', hL_pos.ne']
  have htend_rhs : Tendsto (fun T : ℕ =>
      C_coef * ((T : ℝ) * (L T : ℝ) * rbar ^ (2 * L T))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C_coef)).mul
      (tendsto_T_mul_L_mul_rpow hrbar0 hrbar1 hc_rate)
  refine ⟨hbound.mono fun _ h => h.1, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htend_rhs (eventually_ge_atTop 1 |>.mono fun _ _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _)))
        (integral_nonneg fun _ => sq_nonneg _))
    (hbound.mono fun _ h => h.2)⟩

open Classical in
private lemma ingWei_bad_err_vanish {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hψb : ∀ k, 0 ≤ ψ k ∧ ψ k ≤ ρ ^ k)
    (hψ_summ : Summable (fun k => |ψ k|))
    {C_M c ε R_cut : ℝ} (hc : 0 < c) (hε : 0 < ε) (hR : 0 ≤ R_cut)
    (hP_bad : ∀ᶠ T : ℕ in atTop,
      P.real {ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ ≤ (T : ℝ) ^ (-4 : ℝ)) :
    let L : ℕ → ℕ := ingWeiLag c
    let xE := exactFilter ψ e
    let err_bad : ℕ → Ω → ℝ := fun T ω =>
      if hiEvent ψ e (v : ℝ) C_M c ε T ω then 0
      else trueCondMean ψ e (T : ℤ) ω - ingWeiPred xE c ε R_cut (v : ℝ) T ω +
        (((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ innovScore xE e c ε T ω) ⬝ᵥ
          lagVec xE (L T) (T : ℤ) ω)
    (∀ᶠ T : ℕ in atTop, MemLp (err_bad T) 2 P) ∧
      Tendsto (fun T : ℕ =>
        ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) * ∫ ω, err_bad T ω ^ 2 ∂P) atTop (𝓝 0) := by
  intro L xE err_bad
  let Cψ : ℝ := (1 - ρ ^ 2)⁻¹
  let Bx4 : ℝ := ((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4
  let Bx8 : ℝ := ((v : ℝ) * Cψ) ^ 4 * gaussStdMoment 8
  let Bin8 : ℝ := Real.sqrt ((v : ℝ) ^ 8 * gaussStdMoment 16) *
    Real.sqrt (((v : ℝ) * Cψ) ^ 8 * gaussStdMoment 16)
  have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
  have hBx4_nn : 0 ≤ Bx4 := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
  have hBx8_nn : 0 ≤ Bx8 := mul_nonneg (pow_nonneg (mul_nonneg v.2 hCψ_nn) 4)
    (gaussStdMoment_even_nonneg 4)
  have hBin8_nn : 0 ≤ Bin8 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he_mem16 : ∀ s : ℤ, MemLp (e s) 16 P :=
    fun s => memLp_pow_of_hasLaw_gaussianReal (he_law s) 16
  have hxE_mem4 : ∀ s : ℤ, MemLp (xE s) 4 P :=
    fun s => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ s 4
  have hxE_mem8 : ∀ s : ℤ, MemLp (xE s) 8 P :=
    fun s => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ s 8
  have hxE_mem16 : ∀ s : ℤ, MemLp (xE s) 16 P :=
    fun s => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ s 16
  have hxE_int4 : ∀ s : ℤ, ∫ ω, xE s ω ^ 4 ∂P ≤ Bx4 := fun s => by
    simpa [Bx4, Cψ, show (2 * 2 : ℕ) = 4 by rfl] using
      (exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ).1 2 s
  have hxE_int8 : ∀ s : ℤ, ∫ ω, xE s ω ^ 8 ∂P ≤ Bx8 := fun s => by
    simpa [Bx8, Cψ, show (2 * 4 : ℕ) = 8 by rfl] using
      (exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ).1 4 s
  have hxE_int16 : ∀ s : ℤ, ∫ ω, xE s ω ^ 16 ∂P ≤
      ((v : ℝ) * Cψ) ^ 8 * gaussStdMoment 16 := fun s => by
    simpa [Cψ, show (2 * 8 : ℕ) = 16 by rfl] using
      (exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ).1 8 s
  have he_int16 : ∀ s : ℤ, ∫ ω, e s ω ^ 16 ∂P = (v : ℝ) ^ 8 * gaussStdMoment 16 := fun s => by
    simpa [show (2 * 8 : ℕ) = 16 by rfl] using
      integral_hasLaw_gaussianReal_even (he_law s) 8
  have hψ_shift : Summable (fun k => |ψ (k + 1)|) := (summable_nat_add_iff 1).mpr hψ_summ
  have hM_int4 : ∀ t : ℤ, ∫ ω, trueCondMean ψ e t ω ^ 4 ∂P ≤ Bx4 := fun t => by
    let ψ_s : ℕ → ℝ := fun k => ψ (k + 1)
    have hρ_s : ∀ k, 0 ≤ ψ_s k ∧ ψ_s k ≤ ρ ^ k := fun k =>
      ⟨(hψb (k + 1)).1, (hψb (k + 1)).2.trans
        (pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ k))⟩
    simpa [Bx4, Cψ, trueCondMean, ψ_s, show (2 * 2 : ℕ) = 4 by rfl] using
      (exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hρ_s hψ_shift).1 2 t
  let C_Δ : ℝ := 27 * (Bx4 + R_cut ^ 4 * Bx4 + (4 / (v : ℝ)) ^ 4 * Real.sqrt Bin8 * Real.sqrt Bx8)
  have hC_Δ_nn : 0 ≤ C_Δ := by
    have := gaussStdMoment_even_nonneg 2
    have := gaussStdMoment_even_nonneg 4
    dsimp [C_Δ, Bx4, Bx8]
    positivity
  let Δ : ℕ → Ω → ℝ := fun T ω =>
    trueCondMean ψ e (T : ℤ) ω - ingWeiPred xE c ε R_cut (v : ℝ) T ω +
      (((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ innovScore xE e c ε T ω) ⬝ᵥ
        lagVec xE (L T) (T : ℤ) ω)
  have hbound : ∀ᶠ T : ℕ in atTop, MemLp (err_bad T) 2 P ∧
      ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) * ∫ ω, err_bad T ω ^ 2 ∂P ≤
        (Real.sqrt C_Δ / (v : ℝ) * (2 * c)) * (T : ℝ) ^ (-3 / 4 : ℝ) := by
    filter_upwards [hP_bad, ingWeiSampleSize_ge_half hε, ingWeiLag_ge_one hc,
      ingWeiLag_le_mul_log hc, log_le_rpow_eventually (r := 1 / 4) (by norm_num),
      eventually_ge_atTop 2] with T hbadT hN_half hL1 hL_log hlog_rp hT2
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hL1_r : (1 : ℝ) ≤ (L T : ℝ) := by exact_mod_cast hL1
    have hL_rp : (L T : ℝ) ≤ 2 * c * (T : ℝ) ^ (1 / 4 : ℝ) :=
      hL_log.trans (mul_le_mul_of_nonneg_left hlog_rp (by linarith))
    have hN_pos : (0 : ℝ) < (ingWeiSampleSize ε T : ℕ) := by linarith
    have hS_le_2N : ((Finset.Ico (ingWeiOrigin ε T) T).card : ℝ) /
        ((ingWeiSampleSize ε T : ℕ) : ℝ) = 1 := by
      rw [Nat.card_Ico]; exact div_self hN_pos.ne'
    let f_in : ℕ → Fin (L T) → Ω → ℝ := fun t i ω =>
      e ((t : ℤ) + 1) ω * xE ((t : ℤ) - (i : ℕ)) ω
    have hfin_mem8 : ∀ t ∈ Finset.Ico (ingWeiOrigin ε T) T, ∀ i : Fin (L T),
        MemLp (f_in t i) 8 P := fun t _ i =>
      memLp_mul_of_memLp_two_mul (p := 8) (by norm_num) (he_mem16 _) (hxE_mem16 _)
    have hfin_int8 : ∀ t ∈ Finset.Ico (ingWeiOrigin ε T) T, ∀ i : Fin (L T),
        ∫ ω, f_in t i ω ^ 8 ∂P ≤ Bin8 := fun t _ i => by
      have hpow : (fun ω => f_in t i ω ^ 8) =
          fun ω => (e ((t : ℤ) + 1) ω ^ 2) ^ 4 * (xE ((t : ℤ) - (i : ℕ)) ω ^ 2) ^ 4 := by
        ext ω; dsimp [f_in]; ring
      rw [hpow]
      have he_sq_mem8 : MemLp (fun ω => e ((t : ℤ) + 1) ω ^ 2) 8 P := by
        simpa [sq] using memLp_mul_of_memLp_two_mul (p := 8) (by norm_num) (he_mem16 _) (he_mem16 _)
      have hx_sq_mem8 : MemLp (fun ω => xE ((t : ℤ) - (i : ℕ)) ω ^ 2) 8 P := by
        simpa [sq] using memLp_mul_of_memLp_two_mul (p := 8) (by norm_num) (hxE_mem16 _) (hxE_mem16 _)
      refine (integral_four_prod_le he_sq_mem8 hx_sq_mem8).trans ?_
      have h16e : ∫ ω, (e ((t : ℤ) + 1) ω ^ 2) ^ 8 ∂P = (v : ℝ) ^ 8 * gaussStdMoment 16 := by
        simpa [show ∀ r : ℝ, (r ^ 2) ^ 8 = r ^ 16 from fun r => by ring] using
          he_int16 ((t : ℤ) + 1)
      have h16x : ∫ ω, (xE ((t : ℤ) - (i : ℕ)) ω ^ 2) ^ 8 ∂P ≤
          ((v : ℝ) * Cψ) ^ 8 * gaussStdMoment 16 := by
        simpa [show ∀ r : ℝ, (r ^ 2) ^ 8 = r ^ 16 from fun r => by ring] using
          hxE_int16 ((t : ℤ) - (i : ℕ))
      rw [h16e]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h16x) (Real.sqrt_nonneg _)
    have hin8 := avg_innov_vecNorm_pow_eight_le (Finset.Ico (ingWeiOrigin ε T) T)
      ((ingWeiSampleSize ε T : ℕ) : ℝ) hN_pos f_in hfin_mem8 hBin8_nn hfin_int8
    have hin8' : MemLp (fun ω => vecNorm (innovScore xE e c ε T ω)) 8 P ∧
        ∫ ω, vecNorm (innovScore xE e c ε T ω) ^ 8 ∂P ≤ (L T : ℝ) ^ 4 * Bin8 := by
      have heq_in : (fun ω => vecNorm (fun i : Fin (L T) =>
          (∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T, f_in t i ω) /
            ((ingWeiSampleSize ε T : ℕ) : ℝ))) =
          fun ω => vecNorm (innovScore xE e c ε T ω) := by
        ext ω; rfl
      rw [heq_in] at hin8
      refine ⟨hin8.1, hin8.2.trans_eq ?_⟩
      rw [hS_le_2N, one_pow, mul_one]
    have hx8 := lagVec_vecNorm_pow_eight_le xE hxE_mem8 hBx8_nn hxE_int8 (L T) (T : ℤ)
    have hx4 := lagVec_vecNorm_pow_four_le xE hxE_mem4 hBx4_nn hxE_int4 (L T) (T : ℤ)
    have hM_mem4 : MemLp (trueCondMean ψ e (T : ℤ)) 4 P :=
      memLp_exactFilter_pow he_meas he_indep he_law hψ_shift (T : ℤ) 4
    have hP_mem4 : MemLp (ingWeiPred xE c ε R_cut (v : ℝ) T) 4 P :=
      (memLp_ingWeiPred he_meas he_indep he_law hψ_summ c ε R_cut hR T).mono_exponent
        (by norm_num)
    have hG_floor : MinEigFloor (popGram ψ (v : ℝ) (L T)) ((v : ℝ) / 4) := fun u =>
      (ingWei_popGram_spectral_bounds hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1
        hφ_decay hv.le (L T) u).1
    have hcore_pt : ∀ ω : Ω,
        |((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ innovScore xE e c ε T ω) ⬝ᵥ
            lagVec xE (L T) (T : ℤ) ω| ≤
          (4 / (v : ℝ)) * (vecNorm (innovScore xE e c ε T ω) *
            vecNorm (lagVec xE (L T) (T : ℤ) ω)) := fun ω => by
      have h1 := dotProduct_le_vecNorm_mul
        ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ innovScore xE e c ε T ω)
        (lagVec xE (L T) (T : ℤ) ω)
      have h2 := minEigFloor_inv_mulVec_norm_le (popGram_transpose ψ (v : ℝ) (L T))
        (by linarith : 0 < (v : ℝ) / 4) hG_floor (innovScore xE e c ε T ω)
      have h4 : ((v : ℝ) / 4)⁻¹ = 4 / (v : ℝ) := by field_simp [hv.ne']
      refine h1.trans ((mul_le_mul_of_nonneg_right h2 (vecNorm_nonneg _)).trans_eq ?_)
      rw [h4, mul_assoc]
    have hmeas_xE : ∀ s : ℤ, Measurable (xE s) := measurable_exactFilter ψ he_meas
    have hcore_meas : Measurable (fun ω =>
        ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ innovScore xE e c ε T ω) ⬝ᵥ
          lagVec xE (L T) (T : ℤ) ω) := by
      simp only [dotProduct, mulVec]
      exact Finset.measurable_sum _ fun i _ =>
        (Finset.measurable_sum _ fun j _ =>
          measurable_const.mul (measurable_innovScore hmeas_xE he_meas c ε T j)).mul
          (hmeas_xE _)
    have hcore_mem4 : MemLp (fun ω =>
        ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ innovScore xE e c ε T ω) ⬝ᵥ
          lagVec xE (L T) (T : ℤ) ω) 4 P := by
      have hprod := (memLp_mul_of_memLp_two_mul (p := 4) (by norm_num) hin8'.1 hx8.1).const_mul
        (4 / (v : ℝ))
      refine hprod.mono hcore_meas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)))]
      exact hcore_pt ω
    have hΔ_mem4 : MemLp (Δ T) 4 P := (hM_mem4.sub hP_mem4).add hcore_mem4
    have hΔ_int4 : ∫ ω, Δ T ω ^ 4 ∂P ≤ C_Δ * (L T : ℝ) ^ 4 := by
      have hpt4 : ∀ ω : Ω, Δ T ω ^ 4 ≤
          27 * (trueCondMean ψ e (T : ℤ) ω ^ 4 +
            R_cut ^ 4 * vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 +
            (4 / (v : ℝ)) ^ 4 * (vecNorm (innovScore xE e c ε T ω) ^ 4 *
              vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4)) := fun ω => by
        let a := trueCondMean ψ e (T : ℤ) ω
        let b := -ingWeiPred xE c ε R_cut (v : ℝ) T ω
        let d := ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ innovScore xE e c ε T ω) ⬝ᵥ
          lagVec xE (L T) (T : ℤ) ω
        have h3 : (a + b + d) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + d ^ 4) := add3_pow_four_le a b d
        have hb4 : b ^ 4 ≤ R_cut ^ 4 * vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 := by
          have h1 : |b| ≤ R_cut * vecNorm (lagVec xE (L T) (T : ℤ) ω) := by
            dsimp [b]; rw [abs_neg]
            exact ingWeiPred_norm_le xE c ε R_cut (v : ℝ) hR T ω
          calc b ^ 4 = |b| ^ 4 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, ← sq_abs b]; ring
            _ ≤ (R_cut * vecNorm (lagVec xE (L T) (T : ℤ) ω)) ^ 4 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 4
            _ = R_cut ^ 4 * vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 := by ring
        have hd4 : d ^ 4 ≤ (4 / (v : ℝ)) ^ 4 * (vecNorm (innovScore xE e c ε T ω) ^ 4 *
            vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4) := by
          calc d ^ 4 = |d| ^ 4 := by rw [show d ^ 4 = (d ^ 2) ^ 2 by ring, ← sq_abs d]; ring
            _ ≤ ((4 / (v : ℝ)) * (vecNorm (innovScore xE e c ε T ω) *
                  vecNorm (lagVec xE (L T) (T : ℤ) ω))) ^ 4 :=
                pow_le_pow_left₀ (abs_nonneg _) (hcore_pt ω) 4
            _ = (4 / (v : ℝ)) ^ 4 * (vecNorm (innovScore xE e c ε T ω) ^ 4 *
                  vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4) := by ring
        have hΔeq : Δ T ω = a + b + d := by dsimp [Δ, a, b, d]; ring
        rw [hΔeq]
        exact h3.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hb4) hd4)
          (by norm_num))
      have hint_a : Integrable (fun ω => trueCondMean ψ e (T : ℤ) ω ^ 4) P :=
        integrable_pow_of_memLp hM_mem4
      have hint_b : Integrable (fun ω => R_cut ^ 4 * vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4) P :=
        (integrable_pow_of_memLp hx4.1).const_mul _
      have hint_d : Integrable (fun ω => (4 / (v : ℝ)) ^ 4 *
          (vecNorm (innovScore xE e c ε T ω) ^ 4 * vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4)) P := by
        have h4prod : Integrable (fun ω => (vecNorm (innovScore xE e c ε T ω) *
            vecNorm (lagVec xE (L T) (T : ℤ) ω)) ^ 4) P :=
          integrable_pow_of_memLp (memLp_mul_of_memLp_two_mul (p := 4) (by norm_num) hin8'.1 hx8.1)
        exact (h4prod.congr (ae_of_all _ fun ω => by dsimp only; ring)).const_mul _
      have hint_rhs : Integrable (fun ω => 27 * (trueCondMean ψ e (T : ℤ) ω ^ 4 +
          R_cut ^ 4 * vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 +
          (4 / (v : ℝ)) ^ 4 * (vecNorm (innovScore xE e c ε T ω) ^ 4 *
            vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4))) P :=
        ((hint_a.add hint_b).add hint_d).const_mul _
      have hcs4 := integral_four_prod_le hin8'.1 hx8.1
      have hs_in : Real.sqrt (∫ ω, vecNorm (innovScore xE e c ε T ω) ^ 8 ∂P) ≤
          (L T : ℝ) ^ 2 * Real.sqrt Bin8 := by
        calc Real.sqrt (∫ ω, vecNorm (innovScore xE e c ε T ω) ^ 8 ∂P)
            ≤ Real.sqrt ((L T : ℝ) ^ 4 * Bin8) := Real.sqrt_le_sqrt hin8'.2
          _ = Real.sqrt (((L T : ℝ) ^ 2) ^ 2 * Bin8) := by ring_nf
          _ = (L T : ℝ) ^ 2 * Real.sqrt Bin8 := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
      have hs_x8 : Real.sqrt (∫ ω, vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 8 ∂P) ≤
          (L T : ℝ) ^ 2 * Real.sqrt Bx8 := by
        calc Real.sqrt (∫ ω, vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 8 ∂P)
            ≤ Real.sqrt ((L T : ℝ) ^ 4 * Bx8) := Real.sqrt_le_sqrt hx8.2
          _ = Real.sqrt (((L T : ℝ) ^ 2) ^ 2 * Bx8) := by ring_nf
          _ = (L T : ℝ) ^ 2 * Real.sqrt Bx8 := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
      have hL_le4 : (L T : ℝ) ^ 2 ≤ (L T : ℝ) ^ 4 := by
        have h1L : 1 ≤ (L T : ℝ) ^ 2 := one_le_pow₀ hL1_r
        calc (L T : ℝ) ^ 2 = (L T : ℝ) ^ 2 * 1 := by ring
          _ ≤ (L T : ℝ) ^ 2 * (L T : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left h1L (sq_nonneg _)
          _ = (L T : ℝ) ^ 4 := by ring
      have h1_le4 : (1 : ℝ) ≤ (L T : ℝ) ^ 4 := by
        have : (1 : ℝ) ^ 4 ≤ (L T : ℝ) ^ 4 := pow_le_pow_left₀ zero_le_one hL1_r 4
        simpa using this
      have hd_bound : ∫ ω, vecNorm (innovScore xE e c ε T ω) ^ 4 *
            vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P ≤
          (L T : ℝ) ^ 4 * Real.sqrt Bin8 * Real.sqrt Bx8 := by
        calc ∫ ω, vecNorm (innovScore xE e c ε T ω) ^ 4 *
              vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P
            ≤ ((L T : ℝ) ^ 2 * Real.sqrt Bin8) * ((L T : ℝ) ^ 2 * Real.sqrt Bx8) :=
              hcs4.trans (mul_le_mul hs_in hs_x8 (Real.sqrt_nonneg _) (by positivity))
          _ = (L T : ℝ) ^ 4 * Real.sqrt Bin8 * Real.sqrt Bx8 := by ring
      have hR4_nn : 0 ≤ R_cut ^ 4 := pow_nonneg hR 4
      have h4v_nn : 0 ≤ (4 / (v : ℝ)) ^ 4 := by positivity
      calc ∫ ω, Δ T ω ^ 4 ∂P
          ≤ ∫ ω, 27 * (trueCondMean ψ e (T : ℤ) ω ^ 4 +
              R_cut ^ 4 * vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 +
              (4 / (v : ℝ)) ^ 4 * (vecNorm (innovScore xE e c ε T ω) ^ 4 *
                vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4)) ∂P :=
            integral_mono (integrable_pow_of_memLp hΔ_mem4) hint_rhs hpt4
        _ = 27 * ((∫ ω, trueCondMean ψ e (T : ℤ) ω ^ 4 ∂P) +
              R_cut ^ 4 * (∫ ω, vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P) +
              (4 / (v : ℝ)) ^ 4 * (∫ ω, vecNorm (innovScore xE e c ε T ω) ^ 4 *
                vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P)) := by
            have hint_ab : Integrable (fun ω => trueCondMean ψ e (T : ℤ) ω ^ 4 +
                R_cut ^ 4 * vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4) P := hint_a.add hint_b
            have hsum_ab : ∫ ω, trueCondMean ψ e (T : ℤ) ω ^ 4 +
                  R_cut ^ 4 * vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P =
                ∫ ω, trueCondMean ψ e (T : ℤ) ω ^ 4 ∂P +
                  R_cut ^ 4 * ∫ ω, vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P := by
              rw [integral_add hint_a hint_b, integral_const_mul]
            have hsum_abd : ∫ ω, (trueCondMean ψ e (T : ℤ) ω ^ 4 +
                    R_cut ^ 4 * vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4) +
                  (4 / (v : ℝ)) ^ 4 * (vecNorm (innovScore xE e c ε T ω) ^ 4 *
                    vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4) ∂P =
                (∫ ω, trueCondMean ψ e (T : ℤ) ω ^ 4 +
                    R_cut ^ 4 * vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P) +
                  (4 / (v : ℝ)) ^ 4 * ∫ ω, vecNorm (innovScore xE e c ε T ω) ^ 4 *
                    vecNorm (lagVec xE (L T) (T : ℤ) ω) ^ 4 ∂P := by
              rw [integral_add hint_ab hint_d, integral_const_mul]
            rw [integral_const_mul, hsum_abd, hsum_ab]
        _ ≤ 27 * (Bx4 + R_cut ^ 4 * ((L T : ℝ) ^ 2 * Bx4) +
              (4 / (v : ℝ)) ^ 4 * ((L T : ℝ) ^ 4 * Real.sqrt Bin8 * Real.sqrt Bx8)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hM_int4 (T : ℤ))
              (mul_le_mul_of_nonneg_left hx4.2 hR4_nn))
              (mul_le_mul_of_nonneg_left hd_bound h4v_nn)) (by norm_num)
        _ ≤ 27 * (Bx4 * (L T : ℝ) ^ 4 + R_cut ^ 4 * ((L T : ℝ) ^ 4 * Bx4) +
              (4 / (v : ℝ)) ^ 4 * ((L T : ℝ) ^ 4 * Real.sqrt Bin8 * Real.sqrt Bx8)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) le_rfl) (by norm_num)
            · simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le4 hBx4_nn
            · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_le4 hBx4_nn) hR4_nn
        _ = C_Δ * (L T : ℝ) ^ 4 := by dsimp [C_Δ]; ring
    have hbad_meas : MeasurableSet {ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ :=
      (measurableSet_hiEvent ψ he_meas (v : ℝ) C_M c ε T).compl
    let ind : Ω → ℝ := fun ω => if hiEvent ψ e (v : ℝ) C_M c ε T ω then 0 else 1
    have hind_meas : Measurable ind :=
      Measurable.ite (measurableSet_hiEvent ψ he_meas (v : ℝ) C_M c ε T) measurable_const
        measurable_const
    have hind_mem4 : MemLp ind 4 P := by
      refine MemLp.of_bound hind_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
      dsimp [ind]; split_ifs <;> norm_num
    have herr_eq_mul : (fun ω => err_bad T ω) = fun ω => ind ω * Δ T ω := by
      ext ω; dsimp [err_bad, ind, Δ]; split_ifs <;> ring
    have herr_mem2 : MemLp (err_bad T) 2 P := by
      have herr_fn : err_bad T = fun ω => ind ω * Δ T ω := herr_eq_mul
      rw [herr_fn]
      exact memLp_mul_of_memLp_two_mul two_pos hind_mem4 hΔ_mem4
    refine ⟨herr_mem2, ?_⟩
    have hind4_eq : ∫ ω, ind ω ^ 4 ∂P =
        P.real {ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ := by
      have hind_ind : (fun ω => ind ω ^ 4) =
          ({ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ).indicator (1 : Ω → ℝ) := by
        ext ω
        by_cases h : hiEvent ψ e (v : ℝ) C_M c ε T ω
        · simp [ind, h]
        · simp [ind, h]
      rw [hind_ind, integral_indicator_one hbad_meas]
    have hcs_bad : ∫ ω, err_bad T ω ^ 2 ∂P ≤
        Real.sqrt (P.real {ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ) *
          Real.sqrt (∫ ω, Δ T ω ^ 4 ∂P) := by
      have heq2 : (fun ω => err_bad T ω ^ 2) = fun ω => ind ω ^ 2 * Δ T ω ^ 2 := by
        ext ω; rw [congrFun herr_eq_mul ω]; ring
      rw [integral_congr_ae (ae_of_all _ fun ω => congrFun heq2 ω), ← hind4_eq]
      exact integral_sq_prod_le hind_mem4 hΔ_mem4
    have hsqrt_bad : Real.sqrt (P.real {ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ) ≤
        (T : ℝ) ^ (-2 : ℝ) := by
      have hrp2 : (T : ℝ) ^ (-4 : ℝ) = ((T : ℝ) ^ (-2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((T : ℝ) ^ (-2 : ℝ)) 2, ← Real.rpow_mul hTpos.le]
        congr 1; norm_num
      calc Real.sqrt (P.real {ω | hiEvent ψ e (v : ℝ) C_M c ε T ω}ᶜ)
          ≤ Real.sqrt ((T : ℝ) ^ (-4 : ℝ)) := Real.sqrt_le_sqrt hbadT
        _ = Real.sqrt (((T : ℝ) ^ (-2 : ℝ)) ^ 2) := by rw [hrp2]
        _ = (T : ℝ) ^ (-2 : ℝ) := Real.sqrt_sq (Real.rpow_nonneg hTpos.le _)
    have hsqrt_Δ : Real.sqrt (∫ ω, Δ T ω ^ 4 ∂P) ≤ Real.sqrt C_Δ * (L T : ℝ) ^ 2 := by
      calc Real.sqrt (∫ ω, Δ T ω ^ 4 ∂P)
          ≤ Real.sqrt (C_Δ * (L T : ℝ) ^ 4) := Real.sqrt_le_sqrt hΔ_int4
        _ = Real.sqrt (((L T : ℝ) ^ 2) ^ 2 * C_Δ) := by ring_nf
        _ = (L T : ℝ) ^ 2 * Real.sqrt C_Δ := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
        _ = Real.sqrt C_Δ * (L T : ℝ) ^ 2 := by ring
    have hrp_comb : (T : ℝ) * (T : ℝ) ^ (-2 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) =
        (T : ℝ) ^ (-3 / 4 : ℝ) := by
      conv_lhs => lhs; lhs; rw [← Real.rpow_one (T : ℝ)]
      rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
      congr 1; norm_num
    have hscale_nn : 0 ≤ (T : ℝ) / ((v : ℝ) * (L T : ℝ)) :=
      div_nonneg hTpos.le (mul_nonneg v.2 (Nat.cast_nonneg _))
    calc ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) * ∫ ω, err_bad T ω ^ 2 ∂P
        ≤ ((T : ℝ) / ((v : ℝ) * (L T : ℝ))) *
            ((T : ℝ) ^ (-2 : ℝ) * (Real.sqrt C_Δ * (L T : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hcs_bad.trans (mul_le_mul hsqrt_bad hsqrt_Δ (Real.sqrt_nonneg _)
              (Real.rpow_nonneg hTpos.le _))) hscale_nn
      _ = (Real.sqrt C_Δ / (v : ℝ)) * ((T : ℝ) * (T : ℝ) ^ (-2 : ℝ) * (L T : ℝ)) := by
          field_simp [hv.ne', (show (0 : ℝ) < (L T : ℝ) by linarith).ne']
      _ ≤ (Real.sqrt C_Δ / (v : ℝ)) *
            ((T : ℝ) * (T : ℝ) ^ (-2 : ℝ) * (2 * c * (T : ℝ) ^ (1 / 4 : ℝ))) := by
          gcongr
      _ = (Real.sqrt C_Δ / (v : ℝ) * (2 * c)) *
            ((T : ℝ) * (T : ℝ) ^ (-2 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = (Real.sqrt C_Δ / (v : ℝ) * (2 * c)) * (T : ℝ) ^ (-3 / 4 : ℝ) := by rw [hrp_comb]
  have htend_rhs : Tendsto (fun T : ℕ =>
      (Real.sqrt C_Δ / (v : ℝ) * (2 * c)) * (T : ℝ) ^ (-3 / 4 : ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun T : ℕ => (T : ℝ) ^ (-3 / 4 : ℝ)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        tendsto_natCast_atTop_atTop
      refine h1.congr fun T => ?_
      simp only [Function.comp_def]
      congr 1; norm_num
    simpa using tendsto_const_nhds.mul ht
  refine ⟨hbound.mono fun _ h => h.1, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htend_rhs (eventually_ge_atTop 1 |>.mono fun _ _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _)))
        (integral_nonneg fun _ => sq_nonneg _))
    (hbound.mono fun _ h => h.2)⟩

open Classical in
private lemma ingWei_good_decomp_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P) (hv : 0 < (v : ℝ))
    {ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1) (hψ_summ : Summable (fun k => |ψ k|))
    (C_M c ε R_cut : ℝ)
    (hhi_good : ∀ᶠ T : ℕ in atTop, ∀ ω, hiEvent ψ e (v : ℝ) C_M c ε T ω →
      ingWeiGoodEvent (exactFilter ψ e) c ε R_cut (v : ℝ) T ω) :
    let L : ℕ → ℕ := ingWeiLag c
    let xE := exactFilter ψ e
    ∀ᶠ T : ℕ in atTop,
      (fun ω => trueCondMean ψ e (T : ℤ) ω - ingWeiPred xE c ε R_cut (v : ℝ) T ω) =ᵐ[P]
        fun ω =>
          (-(((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ innovScore xE e c ε T ω) ⬝ᵥ
              lagVec xE (L T) (T : ℤ) ω)) +
            (if hiEvent ψ e (v : ℝ) C_M c ε T ω then
              residAR ψ (v : ℝ) e (L T) (T : ℤ) ω else 0) +
            (if hiEvent ψ e (v : ℝ) C_M c ε T ω then
              -((((sampleGram xE c ε T ω)⁻¹ - (popGram ψ (v : ℝ) (L T))⁻¹) *ᵥ
                  innovScore xE e c ε T ω) ⬝ᵥ lagVec xE (L T) (T : ℤ) ω) else 0) +
            (if hiEvent ψ e (v : ℝ) C_M c ε T ω then
              -(((sampleGram xE c ε T ω)⁻¹ *ᵥ residScore ψ (v : ℝ) e c ε T ω) ⬝ᵥ
                lagVec xE (L T) (T : ℤ) ω) else 0) +
            (if hiEvent ψ e (v : ℝ) C_M c ε T ω then 0 else
              trueCondMean ψ e (T : ℤ) ω - ingWeiPred xE c ε R_cut (v : ℝ) T ω +
                (((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ innovScore xE e c ε T ω) ⬝ᵥ
                  lagVec xE (L T) (T : ℤ) ω)) := by
  intro L xE
  have hall_step : ∀ᵐ ω ∂P, ∀ t : ℕ,
      xE ((t : ℤ) + 1) ω = e ((t : ℤ) + 1) ω + trueCondMean ψ e (t : ℤ) ω :=
    ae_all_iff.mpr fun t => exactFilter_one_step_ae he_meas he_law hψ0 hψ_summ (t : ℤ)
  filter_upwards [hhi_good] with T hhiT
  filter_upwards [hall_step] with ω hstep
  by_cases hhi : hiEvent ψ e (v : ℝ) C_M c ε T ω
  · simp only [hhi, ↓reduceIte, add_zero]
    have hgood := hhiT ω hhi
    let Ghat := sampleGram xE c ε T ω
    let G := popGram ψ (v : ℝ) (L T)
    let φL := popARProj ψ (v : ℝ) (L T)
    have hdet : IsUnit Ghat.det :=
      (Ghat.isUnit_iff_isUnit_det).mp
        (minEigFloor_posDef (sampleGram_transpose xE c ε T ω) (by linarith) hgood.1).isUnit
    have hscore_diff : sampleScore xE c ε T ω - Ghat *ᵥ φL =
        innovScore xE e c ε T ω + residScore ψ (v : ℝ) e c ε T ω := by
      ext i
      dsimp [sampleScore, sampleGram, innovScore, residScore, mulVec, dotProduct, Ghat, φL]
      simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
      rw [← Finset.sum_div, div_sub_div_same]
      conv_rhs => rw [← add_div]
      congr 1
      have hswap : ∑ j : Fin (L T), ∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T,
            xE ((t : ℤ) - (i : ℕ)) ω * xE ((t : ℤ) - (j : ℕ)) ω * φL j =
          ∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T,
            xE ((t : ℤ) - (i : ℕ)) ω *
              (∑ j : Fin (L T), φL j * xE ((t : ℤ) - (j : ℕ)) ω) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hswap, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hst := hstep t
      dsimp [residAR, lagVec, dotProduct]
      rw [hst]
      ring
    have hfit_diff : ingWeiFit xE c ε R_cut (v : ℝ) T ω - φL =
        G⁻¹ *ᵥ innovScore xE e c ε T ω + (Ghat⁻¹ - G⁻¹) *ᵥ innovScore xE e c ε T ω +
          Ghat⁻¹ *ᵥ residScore ψ (v : ℝ) e c ε T ω := by
      have hfit : ingWeiFit xE c ε R_cut (v : ℝ) T ω = Ghat⁻¹ *ᵥ sampleScore xE c ε T ω := by
        dsimp [ingWeiFit]
        split_ifs with hg
        · rfl
        · exact absurd hgood hg
      have hinv_id : Ghat⁻¹ *ᵥ (Ghat *ᵥ φL) = φL := by
        rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
      calc ingWeiFit xE c ε R_cut (v : ℝ) T ω - φL
          = Ghat⁻¹ *ᵥ sampleScore xE c ε T ω - Ghat⁻¹ *ᵥ (Ghat *ᵥ φL) := by rw [hfit, hinv_id]
        _ = Ghat⁻¹ *ᵥ (sampleScore xE c ε T ω - Ghat *ᵥ φL) := by rw [← mulVec_sub]
        _ = Ghat⁻¹ *ᵥ (innovScore xE e c ε T ω + residScore ψ (v : ℝ) e c ε T ω) := by
            rw [hscore_diff]
        _ = Ghat⁻¹ *ᵥ innovScore xE e c ε T ω + Ghat⁻¹ *ᵥ residScore ψ (v : ℝ) e c ε T ω := by
            rw [mulVec_add]
        _ = G⁻¹ *ᵥ innovScore xE e c ε T ω + (Ghat⁻¹ - G⁻¹) *ᵥ innovScore xE e c ε T ω +
              Ghat⁻¹ *ᵥ residScore ψ (v : ℝ) e c ε T ω := by
            simp only [sub_mulVec]; abel
    have hsub_eq : trueCondMean ψ e (T : ℤ) ω - ingWeiPred xE c ε R_cut (v : ℝ) T ω =
        residAR ψ (v : ℝ) e (L T) (T : ℤ) ω -
          ((ingWeiFit xE c ε R_cut (v : ℝ) T ω - φL) ⬝ᵥ lagVec xE (L T) (T : ℤ) ω) := by
      dsimp [residAR, ingWeiPred]
      rw [sub_dotProduct]
      ring
    rw [hsub_eq, hfit_diff]
    simp only [add_dotProduct]
    dsimp [Ghat, G]
    ring
  · simp only [hhi, ↓reduceIte, add_zero]
    ring

/-- **Ing & Wei (2005), Proposition 2 (exact asymptotic MSE rate)**:
for a causal Gaussian linear process with nonnegative exponentially decaying AR coefficients,
the screened common-row OLS `AR(L_T)` predictor with `L_T = ⌈c log T⌉` (`c log(1/r̄) > 1/2`)
and origin `K_T = ⌊T^(1/(2+ε))⌋` achieves exact excess MSE `(v L_T / T) (1 + o(1))`. -/
theorem ingWei_proposition2_mse_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {e : ℤ → Ω → ℝ} (he_meas : ∀ t, Measurable (e t))
    (he_indep : iIndepFun e P) {v : ℝ≥0} (hv : 0 < (v : ℝ))
    (he_law : ∀ t, HasLaw (e t) (gaussianReal 0 v) P)
    {φ ψ : ℕ → ℝ} (hψ0 : ψ 0 = 1)
    (hψ_rec : ∀ k, ψ (k + 1) = ∑ j ∈ Finset.range (k + 1), φ j * ψ (k - j))
    (hφ_nonneg : ∀ j, 0 ≤ φ j) {m : ℝ} (hm : 0 < m) (hφ_sum : (∑' j, φ j) ≤ 1 - m)
    {A rbar : ℝ} (hA : 0 ≤ A) (hrbar0 : 0 < rbar) (hrbar1 : rbar < 1)
    (hφ_decay : ∀ j, φ j ≤ A * rbar ^ j)
    {x : ℤ → Ω → ℝ} (hx_eq : ∀ t, x t =ᵐ[P] exactFilter ψ e t)
    {c ε R_cut : ℝ} (hc_rate : 1 / 2 < c * Real.log (1 / rbar)) (hε : 0 < ε) (hR : 2 ≤ R_cut) :
    Tendsto (fun T : ℕ =>
      (T : ℝ) / ((v : ℝ) * (ingWeiLag c T : ℝ)) *
        ((∫ ω, (x (T + 1) ω - ingWeiPred x c ε R_cut (v : ℝ) T ω) ^ 2 ∂P) - (v : ℝ)))
      atTop (𝓝 1) := by
  classical
  have hlogr_pos : 0 < Real.log (1 / rbar) := Real.log_pos (one_lt_one_div hrbar0 hrbar1)
  have hc : 0 < c := by nlinarith
  have hR0 : 0 ≤ R_cut := by linarith
  obtain ⟨ρ_hi, _, _, hpkg⟩ := ingWei_concentration_package he_meas he_indep hv he_law
    hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay hc hε hR
  obtain ⟨ρ, hrbar_ρ, hρ1, hψb⟩ :=
    ingWei_causalInverse_decay hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1 hφ_decay
  have hρ0 : 0 < ρ := hrbar0.trans hrbar_ρ
  have hψ_summ : Summable (fun k => |ψ k|) := by
    refine (summable_geometric_of_lt_one hρ0.le hρ1).of_nonneg_of_le (fun _ => abs_nonneg _)
      fun k => by rw [abs_of_nonneg (hψb k).1]; exact (hψb k).2
  let C_M : ℝ := 6 / Real.log (1 / ρ_hi)
  let L : ℕ → ℕ := ingWeiLag c
  let scale : ℕ → ℝ := fun T => (T : ℝ) / ((v : ℝ) * (L T : ℝ))
  let xE := exactFilter ψ e
  let f_core : ℕ → Ω → ℝ := fun T ω =>
    ((popGram ψ (v : ℝ) (L T))⁻¹ *ᵥ innovScore xE e c ε T ω) ⬝ᵥ
      lagVec xE (L T) (T : ℤ) ω
  let f_neg : ℕ → Ω → ℝ := fun T ω => -f_core T ω
  let err_proj : ℕ → Ω → ℝ := fun T ω =>
    if hiEvent ψ e (v : ℝ) C_M c ε T ω then residAR ψ (v : ℝ) e (L T) (T : ℤ) ω else 0
  let err_mat : ℕ → Ω → ℝ := fun T ω =>
    if hiEvent ψ e (v : ℝ) C_M c ε T ω then
      -((((sampleGram xE c ε T ω)⁻¹ - (popGram ψ (v : ℝ) (L T))⁻¹) *ᵥ
          innovScore xE e c ε T ω) ⬝ᵥ
        lagVec xE (L T) (T : ℤ) ω)
    else 0
  let err_res : ℕ → Ω → ℝ := fun T ω =>
    if hiEvent ψ e (v : ℝ) C_M c ε T ω then
      -(((sampleGram xE c ε T ω)⁻¹ *ᵥ residScore ψ (v : ℝ) e c ε T ω) ⬝ᵥ
        lagVec xE (L T) (T : ℤ) ω)
    else 0
  let err_bad : ℕ → Ω → ℝ := fun T ω =>
    if hiEvent ψ e (v : ℝ) C_M c ε T ω then 0
    else trueCondMean ψ e (T : ℤ) ω - ingWeiPred xE c ε R_cut (v : ℝ) T ω + f_core T ω
  have hf_neg_mem : ∀ᶠ T : ℕ in atTop, MemLp (f_neg T) 2 P := by
    let Cψ : ℝ := (1 - ρ ^ 2)⁻¹
    let Bx4 : ℝ := ((v : ℝ) * Cψ) ^ 2 * gaussStdMoment 4
    let Bin4 : ℝ := Real.sqrt ((v : ℝ) ^ 4 * gaussStdMoment 8) *
      Real.sqrt (((v : ℝ) * Cψ) ^ 4 * gaussStdMoment 8)
    have he_mem8 : ∀ s : ℤ, MemLp (e s) 8 P :=
      fun s => memLp_pow_of_hasLaw_gaussianReal (he_law s) 8
    have hxE_mem4 : ∀ s : ℤ, MemLp (xE s) 4 P :=
      fun s => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ s 4
    have hxE_mem8 : ∀ s : ℤ, MemLp (xE s) 8 P :=
      fun s => memLp_exactFilter_pow he_meas he_indep he_law hψ_summ s 8
    have hxE_int4 : ∀ s : ℤ, ∫ ω, xE s ω ^ 4 ∂P ≤ Bx4 := fun s => by
      simpa [Bx4, Cψ, show (2 * 2 : ℕ) = 4 by rfl] using
        (exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ).1 2 s
    have hCψ_nn : 0 ≤ Cψ := inv_nonneg.mpr (by nlinarith)
    have hBx4_nn : 0 ≤ Bx4 := mul_nonneg (sq_nonneg _) (gaussStdMoment_even_nonneg 2)
    have hBin4_nn : 0 ≤ Bin4 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    filter_upwards [ingWeiSampleSize_ge_half hε, eventually_ge_atTop 2] with T hN_half hT2
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
    have hN_pos : (0 : ℝ) < (ingWeiSampleSize ε T : ℕ) := by linarith
    let f_in : ℕ → Fin (L T) → Ω → ℝ := fun t i ω =>
      e ((t : ℤ) + 1) ω * xE ((t : ℤ) - (i : ℕ)) ω
    have hfin_mem4 : ∀ t ∈ Finset.Ico (ingWeiOrigin ε T) T, ∀ i : Fin (L T),
        MemLp (f_in t i) 4 P := fun t _ i =>
      memLp_mul_of_memLp_two_mul (p := 4) (by norm_num) (he_mem8 _) (hxE_mem8 _)
    have hfin_int4 : ∀ t ∈ Finset.Ico (ingWeiOrigin ε T) T, ∀ i : Fin (L T),
        ∫ ω, f_in t i ω ^ 4 ∂P ≤ Bin4 := fun t _ i => by
      have hpow : (fun ω => f_in t i ω ^ 4) =
          fun ω => e ((t : ℤ) + 1) ω ^ 4 * xE ((t : ℤ) - (i : ℕ)) ω ^ 4 := by
        ext ω; dsimp [f_in]; ring
      rw [hpow]
      refine (integral_four_prod_le (he_mem8 _) (hxE_mem8 _)).trans ?_
      have he8 : ∫ ω, e ((t : ℤ) + 1) ω ^ 8 ∂P = (v : ℝ) ^ 4 * gaussStdMoment 8 := by
        simpa [show (2 * 4 : ℕ) = 8 by rfl] using integral_hasLaw_gaussianReal_even (he_law _) 4
      have hx8 : ∫ ω, xE ((t : ℤ) - (i : ℕ)) ω ^ 8 ∂P ≤
          ((v : ℝ) * Cψ) ^ 4 * gaussStdMoment 8 := by
        simpa [Cψ, show (2 * 4 : ℕ) = 8 by rfl] using
          (exactFilter_moment_bounds he_meas he_indep he_law hρ0 hρ1 hψb hψ_summ).1 4 _
      rw [he8]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx8) (Real.sqrt_nonneg _)
    have hin4 := avg_innov_vecNorm_pow_four_le (Finset.Ico (ingWeiOrigin ε T) T)
      ((ingWeiSampleSize ε T : ℕ) : ℝ) hN_pos f_in hfin_mem4 hBin4_nn hfin_int4
    have hin4_mem : MemLp (fun ω => vecNorm (innovScore xE e c ε T ω)) 4 P := by
      have heq_in : (fun ω => vecNorm (fun i : Fin (L T) =>
          (∑ t ∈ Finset.Ico (ingWeiOrigin ε T) T, f_in t i ω) /
            ((ingWeiSampleSize ε T : ℕ) : ℝ))) =
          fun ω => vecNorm (innovScore xE e c ε T ω) := by
        ext ω; rfl
      rw [← heq_in]; exact hin4.1
    have hx4 := lagVec_vecNorm_pow_four_le xE hxE_mem4 hBx4_nn hxE_int4 (L T) (T : ℤ)
    have hG_floor : MinEigFloor (popGram ψ (v : ℝ) (L T)) ((v : ℝ) / 4) := fun u =>
      (ingWei_popGram_spectral_bounds hψ0 hψ_rec hφ_nonneg hm hφ_sum hA hrbar0 hrbar1
        hφ_decay hv.le (L T) u).1
    have hmeas_xE : ∀ s : ℤ, Measurable (xE s) := measurable_exactFilter ψ he_meas
    have hf_meas : Measurable (f_core T) := by
      dsimp [f_core]; simp only [dotProduct, mulVec]
      exact Finset.measurable_sum _ fun i _ =>
        (Finset.measurable_sum _ fun j _ =>
          measurable_const.mul (measurable_innovScore hmeas_xE he_meas c ε T j)).mul
          (hmeas_xE _)
    exact (minEigFloor_inv_dot_sq_integral_le (popGram_transpose ψ (v : ℝ) (L T))
      (by linarith : 0 < (v : ℝ) / 4) hG_floor hin4_mem hx4.1
      hf_meas.aestronglyMeasurable).1.neg
  have hf_neg_tend : Tendsto (fun T : ℕ => scale T * ∫ ω, f_neg T ω ^ 2 ∂P) atTop (𝓝 1) := by
    refine (ingWei_leading_term_rate he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum
      hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hψ_summ hc hε).congr fun T => ?_
    dsimp [scale, f_neg, f_core, L, xE]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    ring
  have hproj := ingWei_proj_err_vanish he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum
    hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hψ_summ (C_M := C_M) (ε := ε) hc_rate
  have hmat := ingWei_mat_err_vanish he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum
    hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hψ_summ hc hε hR (hpkg.mono fun _ h ω hω =>
      ⟨(h.2 ω hω).1, (h.2 ω hω).2.2.1, (h.2 ω hω).2.2.2⟩)
  have hres := ingWei_res_err_vanish he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum
    hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hψ_summ hc_rate hε
    (hpkg.mono fun _ h ω hω => (h.2 ω hω).2.2.2)
  have hbad := ingWei_bad_err_vanish he_meas he_indep hv he_law hψ0 hψ_rec hφ_nonneg hm hφ_sum
    hA hrbar0 hrbar1 hφ_decay hρ0 hρ1 hψb hψ_summ hc hε hR0 (hpkg.mono fun _ h => h.1)
  have hscale_nn : ∀ᶠ T : ℕ in atTop, 0 ≤ scale T :=
    Filter.Eventually.of_forall fun _ =>
      div_nonneg (Nat.cast_nonneg _) (mul_nonneg v.2 (Nat.cast_nonneg _))
  have hs1 := tendsto_sq_add_of_zero hscale_nn hf_neg_mem hproj.1 zero_le_one hf_neg_tend hproj.2
  have hs2 := tendsto_sq_add_of_zero hscale_nn
    (hf_neg_mem.and hproj.1 |>.mono fun _ h => h.1.add h.2) hmat.1 zero_le_one hs1 hmat.2
  have hs3 := tendsto_sq_add_of_zero hscale_nn
    ((hf_neg_mem.and hproj.1).and hmat.1 |>.mono fun _ h => (h.1.1.add h.1.2).add h.2)
    hres.1 zero_le_one hs2 hres.2
  have hs4 := tendsto_sq_add_of_zero hscale_nn
    (((hf_neg_mem.and hproj.1).and hmat.1).and hres.1 |>.mono fun _ h =>
      ((h.1.1.1.add h.1.1.2).add h.1.2).add h.2)
    hbad.1 zero_le_one hs3 hbad.2
  have hdecomp := ingWei_good_decomp_ae he_meas he_law hv hψ0 hψ_summ C_M c ε R_cut
    (hpkg.mono fun _ h ω hω => (h.2 ω hω).2.2.2)
  refine hs4.congr' ?_
  filter_upwards [hdecomp] with T hdec
  have hmse_sub := ingWei_mse_sub_v_eq_condMean_err he_meas he_indep he_law hψ0 hψ_summ
    hx_eq c ε R_cut hR0 T
  rw [hmse_sub]
  dsimp [scale, L]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hdec] with ω hω
  have hω' := hω
  dsimp only [C_M, L, xE] at hω'
  dsimp only [Pi.add_apply, f_neg, f_core, err_proj, err_mat, err_res, err_bad, C_M, L, xE]
  conv_rhs => arg 1; rw [hω']

end IngWeiMain

end CurrentMM
