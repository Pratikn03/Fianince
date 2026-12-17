import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Basic
import CurrentProofs.WhittleSpectralKL

/-!
# Deep Fourier, Parseval, and Whittle Spectral Energy Bridges

First-principles Mathlib proofs bridging time-domain AR($\infty$) geometric kernels
and frequency-domain `L²(AddCircle T)` Fourier/Parseval theory:
1. `ar_kernel_l2_tsum`: exact $L^2$ energy `∑' m, (r ^ m) ^ 2 = 1 / (1 - r ^ 2)` for `|r| < 1`.
2. `ar_kernel_cauchy_schwarz_l1`: exact $\ell^1$ norm `∑' m, |r ^ m| = 1 / (1 - |r|)` for `|r| < 1`.
3. `parseval_addCircle_l2_norm`: Mathlib `AddCircle` Parseval isometry relating
   `∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2` to `∫ t : AddCircle T, ‖f t‖ ^ 2 ∂haarAddCircle`.
4. `whittle_spectral_gap_tsum_bound`: combines the `tsum` kernel energy identity with
   `WhittleSpectralKL.whittleIntegrand` and `WhittleSpectralKL.whittle_fisher_quadratic_lower`.
-/

namespace DeepFourierParsevalWhittle

open MeasureTheory

/-- Helper: if `|r| < 1`, then `|r ^ 2| < 1`. -/
private lemma abs_sq_lt_one_of_abs_lt_one {r : ℝ} (hr : |r| < 1) : |r ^ 2| < 1 := by
  rw [abs_pow]
  have h0 : 0 ≤ |r| := abs_nonneg r
  nlinarith

/-- Infinite-horizon AR(1) kernel $L^2$ energy identity:
for `|r| < 1`, `(fun m : ℕ => (r ^ m) ^ 2)` is summable and sums to `1 / (1 - r ^ 2)`. -/
theorem ar_kernel_l2_tsum {r : ℝ} (hr : |r| < 1) :
    Summable (fun m : ℕ => (r ^ m) ^ 2) ∧
      ∑' m : ℕ, (r ^ m) ^ 2 = 1 / (1 - r ^ 2) := by
  have hr2 : |r ^ 2| < 1 := abs_sq_lt_one_of_abs_lt_one hr
  have hpow : (fun m : ℕ => (r ^ m) ^ 2) = (fun m : ℕ => (r ^ 2) ^ m) := by
    ext m
    rw [← pow_mul, mul_comm, pow_mul]
  rw [hpow]
  refine ⟨summable_geometric_of_abs_lt_one hr2, ?_⟩
  rw [tsum_geometric_of_abs_lt_one hr2, one_div]

/-- Infinite-horizon AR(1) kernel $\ell^1$ summability and norm:
for `|r| < 1`, `(fun m : ℕ => |r ^ m|)` is summable and sums to `1 / (1 - |r|)`. -/
theorem ar_kernel_cauchy_schwarz_l1 {r : ℝ} (hr : |r| < 1) :
    Summable (fun m : ℕ => |r ^ m|) ∧
      ∑' m : ℕ, |r ^ m| = 1 / (1 - |r|) := by
  have hpow : (fun m : ℕ => |r ^ m|) = (fun m : ℕ => |r| ^ m) := by
    ext m
    exact abs_pow r m
  have habs : |(|r|)| < 1 := by simpa [abs_abs] using hr
  rw [hpow]
  refine ⟨summable_geometric_of_abs_lt_one habs, ?_⟩
  rw [tsum_geometric_of_abs_lt_one habs, one_div]

/-- Mathlib `AddCircle` Parseval isometry for `f : Lp ℂ 2 haarAddCircle`:
the squared $\ell^2$ norm of Fourier coefficients equals the $L^2(\text{AddCircle } T)$ integral. -/
theorem parseval_addCircle_l2_norm {T : ℝ} [hT : Fact (0 < T)]
    (f : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle T))) :
    Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) ∧
      ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 = ∫ t : AddCircle T, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle :=
  ⟨(hasSum_sq_fourierCoeff f).summable, tsum_sq_fourierCoeff f⟩

/-- Positivity of the infinite-horizon AR(1) $L^2$ kernel energy for `|r| < 1`. -/
lemma ar_kernel_l2_energy_pos {r : ℝ} (hr : |r| < 1) :
    0 < 1 / (1 - r ^ 2) := by
  have hr2 : r ^ 2 < 1 := by
    have h0 : 0 ≤ |r| := abs_nonneg r
    rw [← sq_abs r]
    nlinarith
  exact div_pos one_pos (sub_pos.mpr hr2)

/-- Whittle spectral gap and $L^2$ kernel energy difference bound:
for any two stationary AR(1) kernels with `|r1| < 1` and `|r2| < 1`, their $L^2$ kernel
energy difference is bounded by `|1 / (1 - r1 ^ 2) - 1 / (1 - r2 ^ 2)|` and the Whittle
spectral KL integrand between their $L^2$ energies is nonnegative. -/
theorem whittle_spectral_gap_tsum_bound {r1 r2 : ℝ} (hr1 : |r1| < 1) (hr2 : |r2| < 1) :
    |∑' m : ℕ, (r1 ^ m) ^ 2 - ∑' m : ℕ, (r2 ^ m) ^ 2| ≤
        |1 / (1 - r1 ^ 2) - 1 / (1 - r2 ^ 2)| ∧
      0 ≤ WhittleSpectralKL.whittleIntegrand
        (∑' m : ℕ, (r1 ^ m) ^ 2) (∑' m : ℕ, (r2 ^ m) ^ 2) := by
  have h1 := (ar_kernel_l2_tsum hr1).2
  have h2 := (ar_kernel_l2_tsum hr2).2
  rw [h1, h2]
  refine ⟨le_rfl, WhittleSpectralKL.whittleIntegrand_nonneg
    (ar_kernel_l2_energy_pos hr1) (ar_kernel_l2_energy_pos hr2)⟩

/-- Local Fisher quadratic lower bound on the Whittle divergence between two stationary
AR(1) $L^2$ kernel energies. -/
theorem whittle_kernel_energy_fisher_lower {r1 r2 M : ℝ}
    (hr1 : |r1| < 1) (hr2 : |r2| < 1) (hM : 1 ≤ M)
    (hbound : 1 / (1 - r1 ^ 2) ≤ M * (1 / (1 - r2 ^ 2))) :
    (∑' m : ℕ, (r1 ^ m) ^ 2 - ∑' m : ℕ, (r2 ^ m) ^ 2) ^ 2 /
        (2 * M ^ 2 * (1 / (1 - r2 ^ 2)) ^ 2) ≤
      WhittleSpectralKL.whittleIntegrand
        (∑' m : ℕ, (r1 ^ m) ^ 2) (∑' m : ℕ, (r2 ^ m) ^ 2) := by
  rw [(ar_kernel_l2_tsum hr1).2, (ar_kernel_l2_tsum hr2).2]
  exact WhittleSpectralKL.whittle_fisher_quadratic_lower
    (ar_kernel_l2_energy_pos hr1) (ar_kernel_l2_energy_pos hr2) hM hbound

end DeepFourierParsevalWhittle
