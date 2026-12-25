import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Proofs.Formal.V77_OpenProblem2
import Proofs.Formal.V77_OP2Phase3

/-!
# V77_OP2Row11: Row 11 Large-z Far-Tail Cascade & Weighted Diagonal Dominance (Open Problem 2)

Machine-checked in Lean 4.34.1 + Mathlib with standard foundations only
(`propext`, `Classical.choice`, `Quot.sound`).

Formalizes the exact proved theorems from `row11_fartail_equality.tex`:

1. **Geometric Fixed Point `(rhoStar N, gammaStar N)` (Theorem 1.1(2)):**
   - `rhoStar N := (1 + Real.sqrt (1 + 4 / N)) / 2`.
   - `gammaStar N := Real.sqrt ((rhoStar N + 1) / (rhoStar N - 1))`.
   - Hypotheses: `hN : 0 < N`.
   - `one_lt_rhoStar`: `1 < rhoStar N`.
   - `rhoStar_fixed_point`: `rhoStar N * (rhoStar N - 1) = 1 / N`.
   - `gammaStar_sq`: `gammaStar N ^ 2 = (rhoStar N + 1) / (rhoStar N - 1)`.
   - `gammaStar_sq_eq`: `gammaStar N ^ 2 = 2 * N * rhoStar N + 1`.
   - `two_N_add_one_lt_gammaStar_sq` & `lt_gammaStar_sq`: `2 * N + 1 < gammaStar N ^ 2` and `N < gammaStar N ^ 2`.
   - `sqrt_lt_gammaStar`: `Real.sqrt N < gammaStar N` (strictly steeper than Kyle's `sqrt N`).
   - `cascade_fixed_point_identity`:
     `(rhoStar N - 1) * Real.sqrt (rhoStar N ^ 2 - 1) = gammaStar N * (1 - 1 / rhoStar N) / N`.
   - `gammaStar_lt_sqrt_two_N_add_three`: `gammaStar N < Real.sqrt (2 * N + 3)`.
     (Note: for `N > 1/2`, `rhoStar N < 2`, so `gammaStar N ^ 2 = 2 * N * rhoStar N + 1 > 2 * N + 2`,
     meaning `2 * N + 3` is the sharp integer-offset upper bound; e.g. at `N = 2`,
     `gammaStar 2 ^ 2 ≈ 6.4641 ∈ (6, 7)`.)
   - `gammaStar_gt_sqrt_two_N_add_one`: `Real.sqrt (2 * N + 1) < gammaStar N`.
   - `rhoStar_lt_one_add_inv`: `rhoStar N < 1 + 1 / N`.

2. **Exact `k = 1` Recovery (Theorem 1.1(1)):**
   - Hypotheses: `a2 N : ℝ` (no positivity needed for the algebraic identities).
   - `k1_cascade_recurrence_eq_maxwellAsymp`:
     with `a0 = 0`, `b0 = 0`, `a1 = 1`, `b1 = 1`, the recurrence
     `(a2 - a1 - 1) * Real.sqrt (a2 ^ 2 - a1 ^ 2) = b1 * (a1 - a0) / N`
     is equivalent to `V77OP2Phase3.maxwellAsymp (a2 - 1) = 1 / N`.
   - `k1_cascade_b2_eq_betaVal`:
     `1 + Real.sqrt (a2 ^ 2 - 1 ^ 2) = V77OpenProblem2.betaVal (a2 - 1)`.

3. **Quadratic N-Shape Peak Growth (Theorem 1.1(3)):**
   - `nShapePeak γ ρ N z a := γ * (ρ - 1) / (N * Real.sqrt (2 * Real.pi)) * (a * z) ^ 2`.
   - `nShapePeak_pos`: strictly positive for `γ > 0`, `ρ > 1`, `N > 0`, `a ≠ 0`, `z ≠ 0`.
   - `tendsto_nShapePeak_atTop`: diverges to `+∞` as `a → +∞` for `γ > 0`, `ρ > 1`, `N > 0`, `z ≠ 0`.

4. **Gaussian-Weighted Sequence Contraction / Diagonal Dominance (Proposition 2.1(4)):**
   - `weighted_diag_dom_uniqueness`: for any index type `ι`, diagonal lower bound `d > 0`,
     contraction factor `0 ≤ θ < 1`, weight `w : ι → ℝ`,
     kernel operator `J : ι → ι → ℝ`, and weighted-bounded vector `δ : ι → ℝ`
     (`∃ M : ℝ, 0 ≤ M ∧ ∀ k, |δ k| ≤ M * w k`) satisfying:
     * `hdiag : ∀ k, d ≤ |J k k|`
     * `hoff_sum : ∀ k, Summable (fun m : {m : ι // m ≠ k} => |J k m| * w m)`
     * `hoff : ∀ k, (∑' m : {m : ι // m ≠ k}, |J k m| * w m) ≤ θ * d * w k`
     * `hker : ∀ k, J k k * δ k + (∑' m : {m : ι // m ≠ k}, J k m * δ m) = 0`
     we have `∀ k, δ k = 0`.
-/

namespace V77OP2Row11

open Real Filter Topology

/-! ## Section 1: Geometric Fixed Point `(rhoStar N, gammaStar N)` -/

/-- Exact asymptotic geometric growth ratio `ρ*(N) = (1 + √(1 + 4/N)) / 2`. -/
noncomputable def rhoStar (N : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 / N)) / 2

/-- Exact asymptotic slope ratio `γ*(N) = √((ρ*(N) + 1) / (ρ*(N) - 1))`. -/
noncomputable def gammaStar (N : ℝ) : ℝ :=
  Real.sqrt ((rhoStar N + 1) / (rhoStar N - 1))

/-- For every `N > 0`, `1 < ρ*(N)`. -/
theorem one_lt_rhoStar {N : ℝ} (hN : 0 < N) : 1 < rhoStar N := by
  unfold rhoStar
  have h1 : (1 : ℝ) < 1 + 4 / N := by
    have : 0 < 4 / N := by positivity
    linarith
  have hsqrt : (1 : ℝ) < Real.sqrt (1 + 4 / N) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  linarith

/-- Exact quadratic fixed-point equation: `ρ*(N) * (ρ*(N) - 1) = 1 / N` for all `N > 0`. -/
theorem rhoStar_fixed_point {N : ℝ} (hN : 0 < N) :
    rhoStar N * (rhoStar N - 1) = 1 / N := by
  unfold rhoStar
  have hrad_nn : 0 ≤ 1 + 4 / N := by positivity
  have hsq : Real.sqrt (1 + 4 / N) ^ 2 = 1 + 4 / N := Real.sq_sqrt hrad_nn
  calc (1 + Real.sqrt (1 + 4 / N)) / 2 * ((1 + Real.sqrt (1 + 4 / N)) / 2 - 1)
      = (Real.sqrt (1 + 4 / N) ^ 2 - 1) / 4 := by ring
    _ = ((1 + 4 / N) - 1) / 4 := by rw [hsq]
    _ = 1 / N := by field_simp [hN.ne']; ring

/-- Sharp upper bound `ρ*(N) < 1 + 1 / N` for all `N > 0`. -/
theorem rhoStar_lt_one_add_inv {N : ℝ} (hN : 0 < N) :
    rhoStar N < 1 + 1 / N := by
  have h1 : 1 < rhoStar N := one_lt_rhoStar hN
  have hfp : rhoStar N * (rhoStar N - 1) = 1 / N := rhoStar_fixed_point hN
  nlinarith

/-- Exact identity `γ*(N)^2 = (ρ*(N) + 1) / (ρ*(N) - 1)` for all `N > 0`. -/
theorem gammaStar_sq {N : ℝ} (hN : 0 < N) :
    gammaStar N ^ 2 = (rhoStar N + 1) / (rhoStar N - 1) := by
  unfold gammaStar
  have h1 : 1 < rhoStar N := one_lt_rhoStar hN
  have hnn : 0 ≤ (rhoStar N + 1) / (rhoStar N - 1) := by
    exact div_nonneg (by linarith) (by linarith)
  exact Real.sq_sqrt hnn

/-- Exact linear-in-`ρ*` formula: `γ*(N)^2 = 2 * N * ρ*(N) + 1` for all `N > 0`. -/
theorem gammaStar_sq_eq {N : ℝ} (hN : 0 < N) :
    gammaStar N ^ 2 = 2 * N * rhoStar N + 1 := by
  rw [gammaStar_sq hN]
  have h1 : 1 < rhoStar N := one_lt_rhoStar hN
  have hsub_ne : rhoStar N - 1 ≠ 0 := by linarith
  have hfp : rhoStar N * (rhoStar N - 1) = 1 / N := rhoStar_fixed_point hN
  have hNfp : N * rhoStar N * (rhoStar N - 1) = 1 := by
    calc N * rhoStar N * (rhoStar N - 1) = N * (rhoStar N * (rhoStar N - 1)) := by ring
      _ = N * (1 / N) := by rw [hfp]
      _ = 1 := by field_simp [hN.ne']
  rw [div_eq_iff hsub_ne]
  have hsq : N * rhoStar N ^ 2 = N * rhoStar N + 1 := by linarith
  nlinarith

/-- Lower bound `2 * N + 1 < γ*(N)^2` for all `N > 0`. -/
theorem two_N_add_one_lt_gammaStar_sq {N : ℝ} (hN : 0 < N) :
    2 * N + 1 < gammaStar N ^ 2 := by
  rw [gammaStar_sq_eq hN]
  nlinarith [one_lt_rhoStar hN]

/-- Lower bound `N < γ*(N)^2` for all `N > 0`. -/
theorem lt_gammaStar_sq {N : ℝ} (hN : 0 < N) :
    N < gammaStar N ^ 2 := by
  linarith [two_N_add_one_lt_gammaStar_sq hN]

/-- Strictly steeper than Kyle's `√N`: `√N < γ*(N)` for all `N > 0`. -/
theorem sqrt_lt_gammaStar {N : ℝ} (hN : 0 < N) :
    Real.sqrt N < gammaStar N := by
  have hγ_nn : 0 ≤ gammaStar N := Real.sqrt_nonneg _
  calc Real.sqrt N < Real.sqrt (gammaStar N ^ 2) :=
        Real.sqrt_lt_sqrt hN.le (lt_gammaStar_sq hN)
    _ = gammaStar N := Real.sqrt_sq hγ_nn

/-- Sharp lower bound `√(2N + 1) < γ*(N)` for all `N > 0`. -/
theorem gammaStar_gt_sqrt_two_N_add_one {N : ℝ} (hN : 0 < N) :
    Real.sqrt (2 * N + 1) < gammaStar N := by
  have hγ_nn : 0 ≤ gammaStar N := Real.sqrt_nonneg _
  calc Real.sqrt (2 * N + 1) < Real.sqrt (gammaStar N ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) (two_N_add_one_lt_gammaStar_sq hN)
    _ = gammaStar N := Real.sqrt_sq hγ_nn

/-- Sharp upper bound `γ*(N) < √(2N + 3)` for all `N > 0`.
    Note: since `γ*(N)^2 = 2Nρ*(N) + 1`, for every `N > 1/2` we have `ρ*(N) < 2`,
    so `γ*(N)^2` lies strictly in `(2N + 1, 2N + 3)` (and exceeds `2N + 2` for all `N > 1/2`). -/
theorem gammaStar_lt_sqrt_two_N_add_three {N : ℝ} (hN : 0 < N) :
    gammaStar N < Real.sqrt (2 * N + 3) := by
  have hsq_lt : gammaStar N ^ 2 < 2 * N + 3 := by
    rw [gammaStar_sq_eq hN]
    have hρ := rhoStar_lt_one_add_inv hN
    calc 2 * N * rhoStar N + 1
        < 2 * N * (1 + 1 / N) + 1 := by nlinarith
      _ = 2 * N + 3 := by field_simp [hN.ne']; ring
  have hγ_nn : 0 ≤ gammaStar N := Real.sqrt_nonneg _
  calc gammaStar N = Real.sqrt (gammaStar N ^ 2) := (Real.sqrt_sq hγ_nn).symm
    _ < Real.sqrt (2 * N + 3) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

/-- Exact cascade-step fixed-point identity:
    `(ρ*(N) - 1) * √(ρ*(N)^2 - 1) = γ*(N) * (1 - 1 / ρ*(N)) / N` for all `N > 0`. -/
theorem cascade_fixed_point_identity {N : ℝ} (hN : 0 < N) :
    (rhoStar N - 1) * Real.sqrt (rhoStar N ^ 2 - 1) =
      gammaStar N * (1 - 1 / rhoStar N) / N := by
  set ρ := rhoStar N
  have hρ1 : 1 < ρ := one_lt_rhoStar hN
  have hρ0 : 0 < ρ := by linarith
  have hsub_pos : 0 < ρ - 1 := by linarith
  have hadd_pos : 0 < ρ + 1 := by linarith
  have hfp : ρ * (ρ - 1) = 1 / N := rhoStar_fixed_point hN
  have h1 : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp [hρ0.ne']
  have h2 : (ρ - 1) / (N * ρ) = (ρ - 1) ^ 2 := by
    have hNinv : 1 / N = ρ * (ρ - 1) := hfp.symm
    calc (ρ - 1) / (N * ρ) = ((ρ - 1) / ρ) * (1 / N) := by ring
      _ = ((ρ - 1) / ρ) * (ρ * (ρ - 1)) := by rw [hNinv]
      _ = (ρ - 1) ^ 2 := by field_simp [hρ0.ne']
  have hsqrt_eq : Real.sqrt (ρ ^ 2 - 1) = gammaStar N * (ρ - 1) := by
    unfold gammaStar
    have hfac : ρ ^ 2 - 1 = (ρ + 1) / (ρ - 1) * (ρ - 1) ^ 2 := by
      field_simp [hsub_pos.ne']
      ring
    rw [hfac, Real.sqrt_mul (div_nonneg hadd_pos.le hsub_pos.le), Real.sqrt_sq hsub_pos.le]
  rw [hsqrt_eq, h1]
  calc (ρ - 1) * (gammaStar N * (ρ - 1))
      = gammaStar N * (ρ - 1) ^ 2 := by ring
    _ = gammaStar N * ((ρ - 1) / (N * ρ)) := by rw [← h2]
    _ = gammaStar N * ((ρ - 1) / ρ) / N := by field_simp [hN.ne', hρ0.ne']

/-! ## Section 2: Exact `k = 1` Recovery -/

/-- With `a0 = 0, b0 = 0, a1 = 1, b1 = 1`, the cascade recurrence
    `(a2 - a1 - 1) * √(a2^2 - a1^2) = b1 * (a1 - a0) / N` reduces identically to
    `V77OP2Phase3.maxwellAsymp (a2 - 1) = 1 / N`. -/
theorem k1_cascade_recurrence_eq_maxwellAsymp (a2 N : ℝ) :
    ((a2 - 1 - 1) * Real.sqrt (a2 ^ 2 - 1 ^ 2) = 1 * (1 - 0) / N) ↔
      V77OP2Phase3.maxwellAsymp (a2 - 1) = 1 / N := by
  unfold V77OP2Phase3.maxwellAsymp
  have h2 : a2 ^ 2 - 1 ^ 2 = (a2 - 1) ^ 2 + 2 * (a2 - 1) := by ring
  have h3 : (1 : ℝ) * (1 - 0) / N = 1 / N := by ring
  rw [h2, h3]

/-- With `a1 = 1, b1 = 1`, the cascade height update `b2 = b1 + √(a2^2 - a1^2)`
    equals `V77OpenProblem2.betaVal (a2 - 1)`. -/
theorem k1_cascade_b2_eq_betaVal (a2 : ℝ) :
    1 + Real.sqrt (a2 ^ 2 - 1 ^ 2) = V77OpenProblem2.betaVal (a2 - 1) := by
  unfold V77OpenProblem2.betaVal
  congr 2
  ring

/-! ## Section 3: Quadratic N-Shape Peak Growth -/

/-- Leading N-shape peak factor `γ * (ρ - 1) / (N * √(2π)) * (a * z)^2`. -/
noncomputable def nShapePeak (γ ρ N z a : ℝ) : ℝ :=
  γ * (ρ - 1) / (N * Real.sqrt (2 * Real.pi)) * (a * z) ^ 2

/-- For `γ > 0`, `ρ > 1`, `N > 0`, `z ≠ 0`, and `a ≠ 0`, the leading N-shape peak factor
    is strictly positive. -/
theorem nShapePeak_pos {γ ρ N z a : ℝ}
    (hγ : 0 < γ) (hρ : 1 < ρ) (hN : 0 < N) (hz : z ≠ 0) (ha : a ≠ 0) :
    0 < nShapePeak γ ρ N z a := by
  unfold nShapePeak
  have hsub : 0 < ρ - 1 := by linarith
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have haz : 0 < (a * z) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha hz)
  positivity

/-- For `γ > 0`, `ρ > 1`, `N > 0`, and `z ≠ 0`, the leading N-shape peak factor diverges
    to `+∞` as `a → +∞`. -/
theorem tendsto_nShapePeak_atTop {γ ρ N z : ℝ}
    (hγ : 0 < γ) (hρ : 1 < ρ) (hN : 0 < N) (hz : z ≠ 0) :
    Tendsto (fun a : ℝ => nShapePeak γ ρ N z a) atTop atTop := by
  set c : ℝ := γ * (ρ - 1) / (N * Real.sqrt (2 * Real.pi)) * z ^ 2
  have hc_pos : 0 < c := by
    have hsub : 0 < ρ - 1 := by linarith
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
    positivity
  have hfun : (fun a : ℝ => nShapePeak γ ρ N z a) = fun a : ℝ => c * a ^ 2 := by
    ext a; unfold nShapePeak; simp only [c]; ring
  rw [hfun]
  exact Filter.Tendsto.const_mul_atTop hc_pos (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))

/-! ## Section 4: Gaussian-Weighted Sequence Contraction (Diagonal Dominance) -/

/-- Abstract weighted diagonal-dominance uniqueness theorem on bounded weighted sequences.

    If `J : ι → ι → ℝ` has diagonal entries bounded below by `d > 0` and strictly dominant
    weighted off-diagonal sums `∑'_{m ≠ k} |J k m| * w m ≤ θ * d * w k` with `0 ≤ θ < 1`,
    then any weighted-bounded vector `δ : ι → ℝ` (`∃ M ≥ 0, ∀ k, |δ k| ≤ M * w k`) in the
    kernel of `J` (`∀ k, J k k * δ k + ∑'_{m ≠ k} J k m * δ m = 0`) is identically zero. -/
theorem weighted_diag_dom_uniqueness {ι : Type*} {J : ι → ι → ℝ} {w δ : ι → ℝ}
    {d θ : ℝ}
    (hd : 0 < d) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hdiag : ∀ k, d ≤ |J k k|)
    (hoff_sum : ∀ k, Summable (fun m : {m : ι // m ≠ k} => |J k m.val| * w m.val))
    (hoff : ∀ k, (∑' m : {m : ι // m ≠ k}, |J k m.val| * w m.val) ≤ θ * d * w k)
    (hker : ∀ k, J k k * δ k + (∑' m : {m : ι // m ≠ k}, J k m.val * δ m.val) = 0)
    (hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ k, |δ k| ≤ M * w k) :
    ∀ k, δ k = 0 := by
  -- Step 1: One-step contraction: if `∀ m, |δ m| ≤ B * w m` (with `0 ≤ B`),
  -- then `∀ k, |δ k| ≤ (θ * B) * w k`.
  have hstep : ∀ B : ℝ, 0 ≤ B → (∀ m, |δ m| ≤ B * w m) →
      ∀ k, |δ k| ≤ (θ * B) * w k := by
    intro B hB hδB k
    have heq : J k k * δ k = -(∑' m : {m : ι // m ≠ k}, J k m.val * δ m.val) := by
      linarith [hker k]
    have hsum_dom : Summable (fun m : {m : ι // m ≠ k} => B * (|J k m.val| * w m.val)) :=
      (hoff_sum k).mul_left B
    have hsum_norm : Summable (fun m : {m : ι // m ≠ k} => |J k m.val * δ m.val|) := by
      refine Summable.of_nonneg_of_le (fun m => abs_nonneg _) (fun m => ?_) hsum_dom
      rw [abs_mul]
      calc |J k m.val| * |δ m.val|
          ≤ |J k m.val| * (B * w m.val) := mul_le_mul_of_nonneg_left (hδB m.val) (abs_nonneg _)
        _ = B * (|J k m.val| * w m.val) := by ring
    have hbound : |J k k * δ k| ≤ θ * B * d * w k := by
      rw [heq, abs_neg]
      calc |∑' m : {m : ι // m ≠ k}, J k m.val * δ m.val|
          ≤ ∑' m : {m : ι // m ≠ k}, |J k m.val * δ m.val| := by
              simpa [Real.norm_eq_abs] using
                (norm_tsum_le_tsum_norm (f := fun m : {m : ι // m ≠ k} => J k m.val * δ m.val)
                  (by simpa [Real.norm_eq_abs] using hsum_norm))
        _ ≤ ∑' m : {m : ι // m ≠ k}, B * (|J k m.val| * w m.val) := by
              refine hsum_norm.tsum_le_tsum (fun m => ?_) hsum_dom
              rw [abs_mul]
              calc |J k m.val| * |δ m.val|
                  ≤ |J k m.val| * (B * w m.val) :=
                    mul_le_mul_of_nonneg_left (hδB m.val) (abs_nonneg _)
                _ = B * (|J k m.val| * w m.val) := by ring
        _ = B * (∑' m : {m : ι // m ≠ k}, |J k m.val| * w m.val) := by
              rw [tsum_mul_left]
        _ ≤ B * (θ * d * w k) := mul_le_mul_of_nonneg_left (hoff k) hB
        _ = θ * B * d * w k := by ring
    have hdiag_le : d * |δ k| ≤ |J k k * δ k| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hdiag k) (abs_nonneg _)
    have hfinal : d * |δ k| ≤ d * ((θ * B) * w k) := by
      calc d * |δ k| ≤ θ * B * d * w k := hdiag_le.trans hbound
        _ = d * ((θ * B) * w k) := by ring
    exact le_of_mul_le_mul_left hfinal hd
  -- Step 2: Iterate `n` times to get `|δ k| ≤ (θ ^ n * M) * w k` for all `n : ℕ`.
  obtain ⟨M, hM0, hδM⟩ := hbd
  have hiter : ∀ n : ℕ, ∀ k, |δ k| ≤ (θ ^ n * M) * w k := by
    intro n
    induction n with
    | zero =>
      intro k
      simpa using hδM k
    | succ n ih =>
      intro k
      have hB0 : 0 ≤ θ ^ n * M := mul_nonneg (pow_nonneg hθ0 n) hM0
      have h := hstep (θ ^ n * M) hB0 ih k
      calc |δ k| ≤ (θ * (θ ^ n * M)) * w k := h
        _ = (θ ^ (n + 1) * M) * w k := by rw [pow_succ]; ring
  -- Step 3: Send `n → ∞` using `θ ^ n → 0`.
  intro k
  have htend : Tendsto (fun n : ℕ => (θ ^ n * M) * w k) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => θ ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1
    simpa using (h1.mul_const M).mul_const (w k)
  have hle0 : |δ k| ≤ 0 := ge_of_tendsto' htend (fun n => hiter n k)
  exact abs_eq_zero.1 (le_antisymm hle0 (abs_nonneg _))

end V77OP2Row11
