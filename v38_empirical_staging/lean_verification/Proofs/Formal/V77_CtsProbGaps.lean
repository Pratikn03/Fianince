import Proofs.Formal.V77_ContinuousLock
import Proofs.Formal.V77_ContinuousNetting
import Proofs.Formal.V77_IdleCount
import Proofs.Formal.V77_CtsCorner
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Continuous-time probabilistic gap closures (`V77_CtsProbGaps`)

This file closes every continuous-time gap achievable unconditionally in Mathlib for
`T-prop:cts_lock`, `T-thm:cts_joint`, `T-thm:cts_ratio`, `T-thm:cts_window`, `T-thm:cts_reveal`,
and `T-lem:cts_corner`, and connects the remaining Brownian-motion / local-time hypotheses absent
from Mathlib through clean zero-axiom `structure` interfaces (`ReflectedBrownianBand`,
`PlanarBrownianCone`).

**Important honesty note:** Mathlib does not construct Wiener measure, Brownian motion, Skorokhod
reflection, Brownian local time, or the Law of the Iterated Logarithm. No `axiom` is introduced
anywhere in this file; those analytic/probabilistic objects enter strictly as explicit fields of
`structure` interfaces.

## Contents

### 1. `T-prop:cts_lock` (unconditional Mathlib upgrade)
* `rightEndpointSum_integral_eq`: for any finite partition `t : Fin (n + 1) → ι`, any martingale
  `M` with respect to `F`, and any strongly adapted process `X`,
  `E[∑ k, M (t (k+1)) * (X (t (k+1)) - X (t k))] = E[M (t last) * (X (t last) - X (t 0))]`.
* `rightEndpointSum_roundTrip_eq_zero`: vanishes for round trips `X (t 0) = 0`, `X (t last) = 0`.
* `stieltjes_martingale_ibp_eq`: Lebesgue–Stieltjes martingale integration by parts via dominated
  convergence, `E[∫_{(0,T]} M_t dX_t] = E[M_T * (X_T - X_0)]` under `|M_t - S_t| ≤ τ` and
  `E[|X|_T * (τ + sup_t |S_t|)] < ∞`.
* `stieltjes_lock_bound`: for round trips (`X_0 = X_T = 0`), `E[∫ S_t dX_t] ≤ τ * E[|X|_T]`.
* `unattained_supremum_example`: explicit probability space `(ℕ, P({n}) = (1/2)^{n+1})`, filtration
  on `Fin 3`, and bounded adapted price process `S` where `IsLUB` of unit round-trip profit is
  `1/2` and NO round trip with positive volume attains `1/2`.

### 2. `T-thm:cts_joint` (unconditional Mathlib upgrade)
* `jointCost_zero_exists_minimizer`: on ANY complete real inner product space `H`, for `b > 0`,
  `τ ≥ 0`, and any nonnegative, convex, lower-semicontinuous `V : H → ℝ`, the functional
  `U ↦ (b/2) ‖f - U‖² + τ V(U)` attains a global minimum (via `b`-strong convexity and the
  parallelogram law on a minimizing sequence — no Banach–Alaoglu needed).
* `cts_joint_exists_unique_hasDerivAt`: combines existence, uniqueness (`V77CtsCorner.minimizer_unique`),
  and differentiability (`V77CtsCorner.valFun_hasDerivAt_zero`) into a single theorem: there exists a
  unique minimizer `U*` of `jointCost b τ V f X (0, ·)`, and
  `HasDerivAt (valFun b τ V f X) (b * ⟪f - U*, X⟫) 0`.

### 3. Exact heat-equation Fourier integral & zero-axiom Brownian interfaces
* `survivalMode_boundary`: every Dirichlet eigenmode vanishes at `x = ±h`.
* `survivalMode_pde`: each Dirichlet eigenmode `u_n(t, x)` satisfies
  `∂_t u_n = (σ² / 2) ∂_{xx} u_n`.
* `survivalKernel_avg_eq_Theta`: integrating the Dirichlet eigenfunction survival series
  `survivalKernel σ h t x` against `Unif(-h, h)` equals `V77IdleCount.Theta (σ² * t / h²)`
  unconditionally in Mathlib.
* `ReflectedBrownianBand` (structure, zero axioms): interface for stationary reflected Brownian
  motion on `[-h, h]` with volatility `σ`, connecting to:
  - `cts_window_i`: `b.idleProb Δ = V77IdleCount.Theta (b.σ² * Δ / b.h²)` and asymptotic expansion.
  - `cts_reveal_idle_determines`: finite independent family determines `n` and `{σ_i / h_i}`.
  - `cts_reveal_lil_recover`: `b.lilUpper = b.σ` and `b.volumeRate = b.σ² / (2 * b.h)` recover
    `(b.σ, b.h)`.
  - `cts_reveal_classes_determine`: classes of equal `σ` at one known rate recover `{(σ_i, b_i)}`.
* `PlanarBrownianCone` (structure, zero axioms): interface for correlated planar Brownian motion
  exit probabilities (`|ρ| < 1`), connecting to:
  - `cts_corner_singular`: harmonic barrier + cone decay + corner integral `o(ε)` ⇒ mutual
    singularity of the two books' trading measures (`V77CtsCorner.corner_union_null`).
  - `cts_ratio_i`: corner-nullity and mutual singularity corollary for `T-thm:cts_ratio (i)`.
  - `cts_ratio_ii_cts`: continuous-time volume ratio `(1 - k₁ / k₂)_+` from the Brownian variance
    budget `vol_i(S) = (S - e_i) / (2 k_i)`.

## Differences from print
1. In `T-prop:cts_lock`, the Lebesgue–Stieltjes integration-by-parts theorem uses right-endpoint
   Riemann–Stieltjes sums and therefore proves `E[∫ M_t dX_t] = E[M_T (X_T - X_0)]` for the
   right-continuous integrand `M_t`, rather than the predictable left-limit integrand `M_{t-}`.
   Passing from `M_t` to `M_{t-}` additionally requires `E[∑ ΔM_t ΔX_t] = 0` (e.g., predictable or
   continuous `X`, or continuous `M`).
2. `stieltjes_martingale_ibp_eq` takes the pointwise convergence of the right-endpoint step
   approximations and the dominating integrable bound `D` (representing `|X|_T * (τ + sup_t |S_t|)`)
   as explicit hypotheses.
3. In `T-thm:cts_joint`, `V` is assumed `LowerSemicontinuous` in the norm topology of `H` (for a
   convex functional this is equivalent to weak lower semicontinuity by Mazur's theorem).
4. `ReflectedBrownianBand` and `PlanarBrownianCone` are zero-axiom `structure` interfaces, NOT a
   construction of Wiener measure, Brownian motion, local time, or the LIL in Mathlib.
5. `cts_ratio_ii_cts` assumes the Brownian variance-budget identity
   `vol_i(S) = (S - e_i) / (2 k_i)` (with `S = σ² T`, the continuous analogue of
   `V77ContinuousNetting.idleVol_eq`).
-/

open MeasureTheory Filter Topology Set Real
open scoped ENNReal InnerProductSpace

namespace V77CtsProbGaps

/-! ### 1. `T-prop:cts_lock`: Martingale integration by parts & unattained supremum -/

section CtsLock

variable {Ω ι : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [Preorder ι]

/-- Telescoping sum on `Fin (n + 1)`. -/
private lemma fin_sum_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (f k.succ - f k.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev : ∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc) =
        f (Fin.last m).castSucc - f 0 := by
      have h := ih (fun i => f i.castSucc)
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h
      rw [← Fin.succ_castSucc]
    rw [hprev]
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
    rw [hlast]
    ring

/-- Right-endpoint Riemann–Stieltjes sum along a finite sequence of dates `t : Fin (n + 1) → ι`. -/
def rightEndpointSum {n : ℕ} (t : Fin (n + 1) → ι) (M X : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ k : Fin n, M (t k.succ) ω * (X (t k.succ) ω - X (t k.castSucc) ω)

/-- Exact discrete martingale integration by parts for right-endpoint sums:
for any martingale `M` with respect to `F`, any strongly adapted `X`, and any monotone sequence of
dates `t : Fin (n + 1) → ι`,
`E[∑_k M_{t_{k+1}} (X_{t_{k+1}} - X_{t_k})] = E[M_{t_n} (X_{t_n} - X_{t_0})]`. -/
theorem rightEndpointSum_integral_eq [IsFiniteMeasure P] {n : ℕ} {F : Filtration ι m0}
    {M X : ι → Ω → ℝ} {t : Fin (n + 1) → ι}
    (ht : Monotone t)
    (hM : Martingale M F P)
    (hX : StronglyAdapted F X)
    (hMX_int : ∀ k : Fin n,
      Integrable (fun ω => M (t k.succ) ω * (X (t k.succ) ω - X (t k.castSucc) ω)) P)
    (hMTX_int : ∀ k : Fin n,
      Integrable (fun ω => M (t (Fin.last n)) ω * (X (t k.succ) ω - X (t k.castSucc) ω)) P) :
    ∫ ω, rightEndpointSum t M X ω ∂P =
      ∫ ω, M (t (Fin.last n)) ω * (X (t (Fin.last n)) ω - X (t 0) ω) ∂P := by
  have hΔ_sm : ∀ k : Fin n,
      StronglyMeasurable[F (t k.succ)] (fun ω => X (t k.succ) ω - X (t k.castSucc) ω) := by
    intro k
    exact (hX (t k.succ)).sub ((hX (t k.castSucc)).mono (F.mono (ht (Fin.castSucc_le_succ k))))
  have hstep : ∀ k : Fin n,
      ∫ ω, M (t k.succ) ω * (X (t k.succ) ω - X (t k.castSucc) ω) ∂P =
        ∫ ω, M (t (Fin.last n)) ω * (X (t k.succ) ω - X (t k.castSucc) ω) ∂P := by
    intro k
    have hle : t k.succ ≤ t (Fin.last n) := ht (Fin.le_last _)
    have hcond : P[M (t (Fin.last n)) | F (t k.succ)] =ᵐ[P] M (t k.succ) :=
      hM.condExp_ae_eq hle
    have hpull :
        P[fun ω => M (t (Fin.last n)) ω * (X (t k.succ) ω - X (t k.castSucc) ω) | F (t k.succ)]
          =ᵐ[P] fun ω =>
            (P[M (t (Fin.last n)) | F (t k.succ)]) ω * (X (t k.succ) ω - X (t k.castSucc) ω) :=
      condExp_mul_of_stronglyMeasurable_right (hΔ_sm k) (hMTX_int k)
        (hM.integrable (t (Fin.last n)))
    calc ∫ ω, M (t k.succ) ω * (X (t k.succ) ω - X (t k.castSucc) ω) ∂P
        = ∫ ω, (P[M (t (Fin.last n)) | F (t k.succ)]) ω *
            (X (t k.succ) ω - X (t k.castSucc) ω) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hcond] with ω hω
          rw [hω]
      _ = ∫ ω, (P[fun ω' => M (t (Fin.last n)) ω' *
            (X (t k.succ) ω' - X (t k.castSucc) ω') | F (t k.succ)]) ω ∂P :=
          (integral_congr_ae hpull).symm
      _ = ∫ ω, M (t (Fin.last n)) ω * (X (t k.succ) ω - X (t k.castSucc) ω) ∂P :=
          integral_condExp (F.le (t k.succ))
  have htel : ∀ ω,
      ∑ k : Fin n, M (t (Fin.last n)) ω * (X (t k.succ) ω - X (t k.castSucc) ω) =
        M (t (Fin.last n)) ω * (X (t (Fin.last n)) ω - X (t 0) ω) := by
    intro ω
    rw [← Finset.mul_sum]
    congr 1
    exact fin_sum_sub (fun i : Fin (n + 1) => X (t i) ω)
  unfold rightEndpointSum
  rw [integral_finsetSum _ (fun k _ => hMX_int k)]
  rw [Finset.sum_congr rfl fun k _ => hstep k]
  rw [← integral_finsetSum _ (fun k _ => hMTX_int k)]
  exact integral_congr_ae (ae_of_all P htel)

/-- For any round trip (`X (t 0) = 0` and `X (t last) = 0`), the expected right-endpoint
martingale integral is zero. -/
theorem rightEndpointSum_roundTrip_eq_zero [IsFiniteMeasure P] {n : ℕ} {F : Filtration ι m0}
    {M X : ι → Ω → ℝ} {t : Fin (n + 1) → ι}
    (ht : Monotone t) (hM : Martingale M F P) (hX : StronglyAdapted F X)
    (hX0 : ∀ᵐ ω ∂P, X (t 0) ω = 0) (hXT : ∀ᵐ ω ∂P, X (t (Fin.last n)) ω = 0)
    (hMX_int : ∀ k : Fin n,
      Integrable (fun ω => M (t k.succ) ω * (X (t k.succ) ω - X (t k.castSucc) ω)) P)
    (hMTX_int : ∀ k : Fin n,
      Integrable (fun ω => M (t (Fin.last n)) ω * (X (t k.succ) ω - X (t k.castSucc) ω)) P) :
    ∫ ω, rightEndpointSum t M X ω ∂P = 0 := by
  rw [rightEndpointSum_integral_eq ht hM hX hMX_int hMTX_int]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hX0, hXT] with ω h0 hT
  simp [h0, hT]

/-- Lebesgue–Stieltjes martingale integration by parts via dominated convergence:
if a sequence of right-endpoint sums along monotone partitions ending at `T` converges a.s. to
`I_M ω` (representing `∫_{(0,T]} M_t dX_t`), and is dominated by an integrable random variable `D`
(in practice `|X|_T * (τ + sup_t |S_t|)` under `|M_t - S_t| ≤ τ`), then
`E[I_M] = E[M_T * (X_T - X_0)]`. -/
theorem stieltjes_martingale_ibp_eq [IsFiniteMeasure P] {F : Filtration ℝ m0}
    {M X : ℝ → Ω → ℝ} {T : ℝ} {I_M D : Ω → ℝ}
    {n : ℕ → ℕ} {t : ∀ m, Fin (n m + 1) → ℝ}
    (ht_mono : ∀ m, Monotone (t m))
    (ht_zero : ∀ m, t m 0 = 0)
    (ht_last : ∀ m, t m (Fin.last (n m)) = T)
    (hM : Martingale M F P) (hX : StronglyAdapted F X)
    (hMX_int : ∀ m (k : Fin (n m)),
      Integrable (fun ω => M (t m k.succ) ω * (X (t m k.succ) ω - X (t m k.castSucc) ω)) P)
    (hMTX_int : ∀ m (k : Fin (n m)),
      Integrable (fun ω => M (t m (Fin.last (n m))) ω *
        (X (t m k.succ) ω - X (t m k.castSucc) ω)) P)
    (hD_int : Integrable D P)
    (hbound : ∀ m, ∀ᵐ ω ∂P, ‖rightEndpointSum (t m) M X ω‖ ≤ D ω)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun m => rightEndpointSum (t m) M X ω) atTop (𝓝 (I_M ω))) :
    ∫ ω, I_M ω ∂P = ∫ ω, M T ω * (X T ω - X 0 ω) ∂P := by
  have hm_meas : ∀ m, AEStronglyMeasurable (rightEndpointSum (t m) M X) P := by
    intro m
    exact (integrable_finsetSum _ fun k _ => hMX_int m k).aestronglyMeasurable
  have htend : Tendsto (fun m => ∫ ω, rightEndpointSum (t m) M X ω ∂P) atTop (𝓝 (∫ ω, I_M ω ∂P)) :=
    tendsto_integral_of_dominated_convergence D hm_meas hD_int hbound hlim
  have hconst : ∀ m, ∫ ω, rightEndpointSum (t m) M X ω ∂P = ∫ ω, M T ω * (X T ω - X 0 ω) ∂P := by
    intro m
    rw [rightEndpointSum_integral_eq (ht_mono m) hM hX (hMX_int m) (hMTX_int m),
      ht_last m, ht_zero m]
  exact tendsto_nhds_unique htend (by simp_rw [hconst]; exact tendsto_const_nhds)

/-- Proportional-fee lock bound from Lebesgue–Stieltjes martingale integration by parts:
if `E[I_M] = 0` (round trip) and pathwise `I_S - I_M ≤ τ * TV_X`, then `E[I_S] ≤ τ * E[TV_X]`. -/
theorem stieltjes_lock_bound {I_S I_M TV_X : Ω → ℝ} {τ : ℝ}
    (hIS_int : Integrable I_S P) (hIM_int : Integrable I_M P) (hTV_int : Integrable TV_X P)
    (hIM_zero : ∫ ω, I_M ω ∂P = 0)
    (hdiff : ∀ᵐ ω ∂P, I_S ω - I_M ω ≤ τ * TV_X ω) :
    ∫ ω, I_S ω ∂P ≤ τ * ∫ ω, TV_X ω ∂P := by
  have h1 : ∫ ω, (I_S ω - I_M ω) ∂P ≤ ∫ ω, τ * TV_X ω ∂P :=
    integral_mono_ae (hIS_int.sub hIM_int) (hTV_int.const_mul τ) hdiff
  rw [integral_sub hIS_int hIM_int, hIM_zero, sub_zero, integral_const_mul] at h1
  exact h1

/-- Band-based integrability bound helper: if `sup_t |M_t - S_t| ≤ τ` and `TV_X * (τ + supS) ∈ L¹`,
then `TV_X * supM ≤ TV_X * (τ + supS)` pathwise. -/
lemma tv_mul_sup_martingale_le {tv supS supM τ : ℝ}
    (htv : 0 ≤ tv) (hband : supM ≤ supS + τ) :
    tv * supM ≤ tv * (τ + supS) := by
  nlinarith

/-! #### Explicit counterexample where the supremum of unit round-trip profit is not attained -/

/-- Geometric probability measure on `ℕ`: `P({n}) = (1/2)^(n+1)`. -/
noncomputable def Pgeom : Measure ℕ :=
  Measure.sum fun n : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • Measure.dirac n

lemma tsum_geom_half : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  have h : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) = fun n => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; ring
  rw [h, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

instance : IsProbabilityMeasure Pgeom := by
  constructor
  rw [Pgeom, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  have hs : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) := by
    have : (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) = fun n => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      ext n; ring
    rw [this]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs, tsum_geom_half, ENNReal.ofReal_one]

lemma Pgeom_singleton (n : ℕ) : Pgeom {n} = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
  rw [Pgeom, Measure.sum_apply _ (measurableSet_singleton n)]
  rw [tsum_eq_single n]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton n)]
  · intro m hm
    simp [Measure.dirac_apply' _ (measurableSet_singleton n), hm]

lemma Pgeom_real_singleton (n : ℕ) : Pgeom.real {n} = (1 / 2 : ℝ) ^ (n + 1) := by
  rw [Measure.real, Pgeom_singleton, ENNReal.toReal_ofReal (by positivity)]

private lemma setIntegral_singleton_Pgeom (f : ℕ → ℝ) (n : ℕ) :
    ∫ k in ({n} : Set ℕ), f k ∂Pgeom = (1 / 2 : ℝ) ^ (n + 1) * f n := by
  rw [MeasureTheory.integral_singleton, Pgeom_real_singleton, smul_eq_mul]

/-- Filtration on `ℕ` indexed by `Fin 3`: nothing known at `0`, `n` revealed at `1` and `2`. -/
def Fcex : Filtration (Fin 3) (⊤ : MeasurableSpace ℕ) where
  seq i := if i = 0 then ⊥ else ⊤
  mono' i j hij := by
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by intro hj0; subst hj0; exact hi (le_antisymm hij (Fin.zero_le i))
      simp [hi, hj]
  le' i := by split_ifs <;> simp

/-- Price process on `Fin 3 × ℕ`: `S₀ = S₁ = 0`, `S₂(n) = 1 - 1 / (n + 2) ∈ (0, 1)`. -/
noncomputable def Scex : Fin 3 → ℕ → ℝ :=
  fun i n => if i = 2 then 1 - 1 / ((n : ℝ) + 2) else 0

lemma Scex_adapted : StronglyAdapted Fcex Scex := by
  intro i
  fin_cases i
  · show StronglyMeasurable[⊥] (fun _ => (0 : ℝ)); exact stronglyMeasurable_const
  · show StronglyMeasurable[⊤] (fun _ => (0 : ℝ)); exact stronglyMeasurable_const
  · show StronglyMeasurable[⊤] (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2))
    exact measurable_of_countable _ |>.stronglyMeasurable

lemma Scex_integrable (i : Fin 3) : Integrable (Scex i) Pgeom := by
  refine Integrable.of_bound ?_ 1 ?_
  · fin_cases i
    · exact stronglyMeasurable_const.aestronglyMeasurable
    · exact stronglyMeasurable_const.aestronglyMeasurable
    · exact (measurable_of_countable _).aestronglyMeasurable
  · refine ae_of_all Pgeom fun n => ?_
    fin_cases i
    · simp [Scex]
    · simp [Scex]
    · simp only [Scex, Real.norm_eq_abs]
      change |1 - 1 / ((n : ℝ) + 2)| ≤ 1
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have h2 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
      rw [abs_of_nonneg (by linarith)]
      linarith

/-- Explicit counterexample: on `(ℕ, Pgeom, Fcex, Scex)`, the supremum of unit round-trip profit
over all bounded adapted round trips with positive volume is `1/2`, and NO round trip attains it. -/
theorem unattained_supremum_example :
    let ratios : Set ℝ :=
      {r | ∃ X : V77ContinuousLock.RoundTrip Fcex,
        0 < V77ContinuousLock.volume Pgeom X ∧
        r = V77ContinuousLock.gain Pgeom Scex X / V77ContinuousLock.volume Pgeom X}
    IsLUB ratios (1 / 2) ∧ (1 / 2 : ℝ) ∉ ratios := by
  dsimp only
  -- Extended trade function zero outside `X.times`.
  let tr (X : V77ContinuousLock.RoundTrip Fcex) (t : Fin 3) (n : ℕ) : ℝ :=
    if t ∈ X.times then X.trade t n else 0
  have htr_int : ∀ (X : V77ContinuousLock.RoundTrip Fcex) (t : Fin 3), Integrable (tr X t) Pgeom := by
    intro X t
    by_cases ht : t ∈ X.times
    · simpa [tr, ht] using V77ContinuousLock.trade_int (P := Pgeom) X ht
    · simp [tr, ht]
  have htr_sum : ∀ (X : V77ContinuousLock.RoundTrip Fcex) (n : ℕ),
      tr X 0 n + tr X 1 n + tr X 2 n = 0 := by
    intro X n
    have h1 : ∑ t : Fin 3, tr X t n = ∑ t ∈ X.times, X.trade t n := by
      simp only [tr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Fin.sum_univ_three] at h1
    rw [h1, X.closed n]
  have hgain_eq : ∀ X : V77ContinuousLock.RoundTrip Fcex,
      V77ContinuousLock.gain Pgeom Scex X =
        ∫ n, (-tr X 2 n) * (1 - 1 / ((n : ℝ) + 2)) ∂Pgeom := by
    intro X
    unfold V77ContinuousLock.gain
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all Pgeom fun n => ?_)
    dsimp only
    have h1 : ∑ t ∈ X.times, Scex t n * X.trade t n = ∑ t : Fin 3, Scex t n * tr X t n := by
      symm
      simp only [tr, mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [h1, Fin.sum_univ_three]
    simp only [Scex, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte, zero_mul, zero_add]
    ring
  have hvol_eq : ∀ X : V77ContinuousLock.RoundTrip Fcex,
      V77ContinuousLock.volume Pgeom X =
        ∫ n, (|tr X 0 n| + |tr X 1 n| + |tr X 2 n|) ∂Pgeom := by
    intro X
    unfold V77ContinuousLock.volume
    refine integral_congr_ae (ae_of_all Pgeom fun n => ?_)
    dsimp only
    have h1 : ∑ t ∈ X.times, |X.trade t n| = ∑ t : Fin 3, |tr X t n| := by
      symm
      simp only [tr, apply_ite abs, abs_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [h1, Fin.sum_univ_three]
  have hvol_ge : ∀ X : V77ContinuousLock.RoundTrip Fcex,
      2 * ∫ n, |tr X 2 n| ∂Pgeom ≤ V77ContinuousLock.volume Pgeom X := by
    intro X
    rw [hvol_eq X, ← integral_const_mul]
    refine integral_mono ((htr_int X 2).abs.const_mul 2)
      (((htr_int X 0).abs.add (htr_int X 1).abs).add (htr_int X 2).abs) fun n => ?_
    have hz := htr_sum X n
    have htri : |tr X 2 n| ≤ |tr X 0 n| + |tr X 1 n| := by
      have : tr X 2 n = -(tr X 0 n + tr X 1 n) := by linarith
      rw [this, abs_neg]
      exact abs_add_le _ _
    linarith
  have hstrict : ∀ X : V77ContinuousLock.RoundTrip Fcex,
      0 < V77ContinuousLock.volume Pgeom X →
      V77ContinuousLock.gain Pgeom Scex X / V77ContinuousLock.volume Pgeom X < 1 / 2 := by
    intro X hvp
    rw [div_lt_iff₀ hvp, hgain_eq X]
    have h2int : Integrable (fun n => |tr X 2 n|) Pgeom := (htr_int X 2).abs
    have h1sub_nn : ∀ n : ℕ, 0 ≤ 1 - 1 / ((n : ℝ) + 2) := fun n => by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
      linarith
    have h1sub_le : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ 1 := fun n => by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hprod_int : Integrable (fun n => (-tr X 2 n) * (1 - 1 / ((n : ℝ) + 2))) Pgeom := by
      refine h2int.mono' ?_ ?_
      · exact ((htr_int X 2).neg.aestronglyMeasurable).mul
          ((measurable_of_countable _).aestronglyMeasurable)
      · refine ae_of_all Pgeom fun n => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (h1sub_nn n)]
        nlinarith [abs_nonneg (tr X 2 n), h1sub_le n]
    have habs_int : Integrable (fun n => |tr X 2 n| * (1 - 1 / ((n : ℝ) + 2))) Pgeom :=
      hprod_int.abs.congr (ae_of_all Pgeom fun n => by
        dsimp only; rw [abs_mul, abs_neg, abs_of_nonneg (h1sub_nn n)])
    have hle_abs : ∫ n, (-tr X 2 n) * (1 - 1 / ((n : ℝ) + 2)) ∂Pgeom ≤
        ∫ n, |tr X 2 n| * (1 - 1 / ((n : ℝ) + 2)) ∂Pgeom :=
      integral_mono hprod_int habs_int fun n =>
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans_eq (abs_neg _)) (h1sub_nn n)
    by_cases hall0 : ∀ n, tr X 2 n = 0
    · have : ∫ n, (-tr X 2 n) * (1 - 1 / ((n : ℝ) + 2)) ∂Pgeom = 0 := by simp [hall0]
      linarith
    · push Not at hall0
      obtain ⟨n0, hn0⟩ := hall0
      have hgap_int : Integrable (fun n => |tr X 2 n| / ((n : ℝ) + 2)) Pgeom :=
        (h2int.sub habs_int).congr (ae_of_all Pgeom fun n => by
          change |tr X 2 n| - |tr X 2 n| * (1 - 1 / ((n : ℝ) + 2)) = |tr X 2 n| / ((n : ℝ) + 2)
          ring)
      have hgap_pos : 0 < ∫ n, |tr X 2 n| / ((n : ℝ) + 2) ∂Pgeom := by
        have hpos_val : 0 < |tr X 2 n0| / ((n0 : ℝ) + 2) :=
          div_pos (abs_pos.2 hn0) (by positivity)
        have hle_set : ∫ n in ({n0} : Set ℕ), |tr X 2 n| / ((n : ℝ) + 2) ∂Pgeom ≤
            ∫ n, |tr X 2 n| / ((n : ℝ) + 2) ∂Pgeom :=
          setIntegral_le_integral hgap_int (ae_of_all Pgeom fun n => by positivity)
        rw [setIntegral_singleton_Pgeom] at hle_set
        exact lt_of_lt_of_le (mul_pos (by positivity) hpos_val) hle_set
      have hsub_eq : ∫ n, |tr X 2 n| ∂Pgeom -
          ∫ n, |tr X 2 n| * (1 - 1 / ((n : ℝ) + 2)) ∂Pgeom =
          ∫ n, |tr X 2 n| / ((n : ℝ) + 2) ∂Pgeom := by
        rw [← integral_sub h2int habs_int]
        exact integral_congr_ae (ae_of_all Pgeom fun n => by ring)
      linarith [hvol_ge X]
  -- Witness sequence: buy 1 at t=1 on {k}, sell 1 at t=2 on {k}.
  let Xseq (k : ℕ) : V77ContinuousLock.RoundTrip Fcex := {
    times := {1, 2}
    trade := fun t n =>
      if t = 1 then (if n = k then (1 : ℝ) else 0)
      else if t = 2 then (if n = k then (-1 : ℝ) else 0)
      else 0
    adapted := fun t ht => by
      have ht12 : t = 1 ∨ t = 2 := by simpa using ht
      rcases ht12 with rfl | rfl
      · change StronglyMeasurable[⊤] _; exact (measurable_of_countable _).stronglyMeasurable
      · change StronglyMeasurable[⊤] _; exact (measurable_of_countable _).stronglyMeasurable
    bounded := ⟨1, fun t _ n => by split_ifs <;> norm_num⟩
    closed := fun n => by
      rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      by_cases hnk : n = k <;> simp [hnk]
  }
  have hXseq_gain : ∀ k : ℕ,
      V77ContinuousLock.gain Pgeom Scex (Xseq k) =
        (1 / 2 : ℝ) ^ (k + 1) * (1 - 1 / ((k : ℝ) + 2)) := by
    intro k
    rw [hgain_eq (Xseq k)]
    have : (fun n : ℕ => -tr (Xseq k) 2 n * (1 - 1 / ((n : ℝ) + 2))) =
        Set.indicator {k} (fun n => 1 - 1 / ((n : ℝ) + 2)) := by
      ext n
      by_cases hnk : n = k
      · subst hnk; simp [tr, Xseq]
      · simp [tr, Xseq, hnk]
    rw [this, integral_indicator (measurableSet_singleton k), setIntegral_singleton_Pgeom]
  have hXseq_vol : ∀ k : ℕ,
      V77ContinuousLock.volume Pgeom (Xseq k) = 2 * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    rw [hvol_eq (Xseq k)]
    have : (fun n : ℕ => |tr (Xseq k) 0 n| + |tr (Xseq k) 1 n| + |tr (Xseq k) 2 n|) =
        Set.indicator {k} (fun _ => (2 : ℝ)) := by
      ext n
      by_cases hnk : n = k
      · subst hnk; simp [tr, Xseq]; norm_num
      · simp [tr, Xseq, hnk]
    rw [this, integral_indicator (measurableSet_singleton k), setIntegral_singleton_Pgeom]
    ring
  constructor
  · refine ⟨?_, ?_⟩
    · rintro r ⟨X, hvp, rfl⟩
      exact (hstrict X hvp).le
    · intro u hu
      by_contra hlt
      push Not at hlt
      set ε := 1 / 2 - u with hε_def
      have hε : 0 < ε := by rw [hε_def]; linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * ε))
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hsmall : 1 / ((k : ℝ) + 2) < 2 * ε := by
        have h1 : 1 / (2 * ε) < (k : ℝ) + 2 := by linarith
        rw [div_lt_iff₀ hk_pos]
        have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).1 h1
        linarith
      have hvol_pos : 0 < V77ContinuousLock.volume Pgeom (Xseq k) := by
        rw [hXseq_vol]; positivity
      have hratio : V77ContinuousLock.gain Pgeom Scex (Xseq k) /
          V77ContinuousLock.volume Pgeom (Xseq k) = (1 - 1 / ((k : ℝ) + 2)) / 2 := by
        rw [hXseq_gain, hXseq_vol]
        have hne : (1 / 2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        field_simp
      have hmem : (1 - 1 / ((k : ℝ) + 2)) / 2 ∈
          {r | ∃ X : V77ContinuousLock.RoundTrip Fcex,
            0 < V77ContinuousLock.volume Pgeom X ∧
            r = V77ContinuousLock.gain Pgeom Scex X / V77ContinuousLock.volume Pgeom X} :=
        ⟨Xseq k, hvol_pos, hratio.symm⟩
      have hle := hu hmem
      have hε_eq : u = 1 / 2 - ε := by rw [hε_def]; ring
      linarith
  · rintro ⟨X, hvp, hreq⟩
    exact (ne_of_lt (hstrict X hvp)) hreq.symm

end CtsLock

/-! ### 2. `T-thm:cts_joint`: Existence & uniqueness on any complete real inner product space -/

section CtsJoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Strong convexity inequality for `U ↦ (b/2) ‖f - U‖² + τ V(U)` from the parallelogram law and
convexity of `V`. -/
lemma jointCost_zero_midpoint_le {b τ : ℝ} {V : H → ℝ} {f X U₁ U₂ : H}
    (hτ : 0 ≤ τ) (hV_cvx : ConvexOn ℝ univ V) :
    V77CtsCorner.jointCost b τ V f X (0, (1 / 2 : ℝ) • (U₁ + U₂)) +
        (b / 8) * ‖U₁ - U₂‖ ^ 2 ≤
      (1 / 2 : ℝ) * V77CtsCorner.jointCost b τ V f X (0, U₁) +
        (1 / 2 : ℝ) * V77CtsCorner.jointCost b τ V f X (0, U₂) := by
  have hmid_eq : f - (1 / 2 : ℝ) • (U₁ + U₂) =
      (1 / 2 : ℝ) • (f - U₁) + (1 / 2 : ℝ) • (f - U₂) := by
    simp only [smul_add, smul_sub]; module
  have hdiff_eq : (1 / 2 : ℝ) • (f - U₁) - (1 / 2 : ℝ) • (f - U₂) = (1 / 2 : ℝ) • (U₂ - U₁) := by
    module
  have hpar := parallelogram_law_with_norm ℝ ((1 / 2 : ℝ) • (f - U₁)) ((1 / 2 : ℝ) • (f - U₂))
  rw [← hmid_eq, hdiff_eq] at hpar
  simp only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hpar
  have hnorm_sym : ‖U₂ - U₁‖ = ‖U₁ - U₂‖ := norm_sub_rev U₂ U₁
  rw [hnorm_sym] at hpar
  have hpar' : ‖f - (1 / 2 : ℝ) • (U₁ + U₂)‖ ^ 2 + (1 / 4 : ℝ) * ‖U₁ - U₂‖ ^ 2 =
      (1 / 2 : ℝ) * ‖f - U₁‖ ^ 2 + (1 / 2 : ℝ) * ‖f - U₂‖ ^ 2 := by
    have h1 : (1 / 2 * ‖f - U₁‖) ^ 2 = (1 / 4 : ℝ) * ‖f - U₁‖ ^ 2 := by ring
    have h2 : (1 / 2 * ‖f - U₂‖) ^ 2 = (1 / 4 : ℝ) * ‖f - U₂‖ ^ 2 := by ring
    have h3 : (1 / 2 * ‖U₁ - U₂‖) ^ 2 = (1 / 4 : ℝ) * ‖U₁ - U₂‖ ^ 2 := by ring
    have h4 : ‖f - (1 / 2 : ℝ) • (U₁ + U₂)‖ * ‖f - (1 / 2 : ℝ) • (U₁ + U₂)‖ =
        ‖f - (1 / 2 : ℝ) • (U₁ + U₂)‖ ^ 2 := by ring
    have h5 : (1 / 2 * ‖U₁ - U₂‖) * (1 / 2 * ‖U₁ - U₂‖) = (1 / 4 : ℝ) * ‖U₁ - U₂‖ ^ 2 := by ring
    have h6 : (1 / 2 * ‖f - U₁‖) * (1 / 2 * ‖f - U₁‖) = (1 / 4 : ℝ) * ‖f - U₁‖ ^ 2 := by ring
    have h7 : (1 / 2 * ‖f - U₂‖) * (1 / 2 * ‖f - U₂‖) = (1 / 4 : ℝ) * ‖f - U₂‖ ^ 2 := by ring
    linarith
  have hV_mid : V ((1 / 2 : ℝ) • (U₁ + U₂)) ≤ (1 / 2 : ℝ) * V U₁ + (1 / 2 : ℝ) * V U₂ := by
    have h := hV_cvx.2 (mem_univ U₁) (mem_univ U₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_add, smul_eq_mul] using h
  unfold V77CtsCorner.jointCost
  simp only [zero_smul, add_zero]
  have h1 : (b / 2) * (‖f - (1 / 2 : ℝ) • (U₁ + U₂)‖ ^ 2 + (1 / 4 : ℝ) * ‖U₁ - U₂‖ ^ 2) =
      (b / 2) * ((1 / 2 : ℝ) * ‖f - U₁‖ ^ 2 + (1 / 2 : ℝ) * ‖f - U₂‖ ^ 2) :=
    congrArg ((b / 2) * ·) hpar'
  have h2 : τ * V ((1 / 2 : ℝ) • (U₁ + U₂)) ≤ τ * ((1 / 2 : ℝ) * V U₁ + (1 / 2 : ℝ) * V U₂) :=
    mul_le_mul_of_nonneg_left hV_mid hτ
  linarith

/-- Existence of a minimizer of `U ↦ (b/2) ‖f - U‖² + τ V(U)` on any complete real inner product
space `H`, for `b > 0`, `τ ≥ 0`, and any nonnegative, convex, lower-semicontinuous `V : H → ℝ`.
Uses `b`-strong convexity and the parallelogram law on a minimizing sequence — no Banach–Alaoglu. -/
theorem jointCost_zero_exists_minimizer {b τ : ℝ} {V : H → ℝ} {f X : H}
    (hb : 0 < b) (hτ : 0 ≤ τ)
    (hV_nn : ∀ U, 0 ≤ V U)
    (hV_cvx : ConvexOn ℝ univ V)
    (hV_lsc : LowerSemicontinuous V) :
    ∃ U : H, ∀ Z : H,
      V77CtsCorner.jointCost b τ V f X (0, U) ≤ V77CtsCorner.jointCost b τ V f X (0, Z) := by
  let J : H → ℝ := fun U => V77CtsCorner.jointCost b τ V f X (0, U)
  have hbdd : BddBelow (range J) := V77CtsCorner.bddBelow_jointCost hb.le hτ hV_nn 0
  set m : ℝ := ⨅ U : H, J U with hm_def
  have hle_m : ∀ U : H, m ≤ J U := fun U => ciInf_le hbdd U
  have hex : ∀ n : ℕ, ∃ U : H, J U < m + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : m < m + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    exact exists_lt_of_ciInf_lt hlt
  choose u hu using hex
  have hnorm_sq : ∀ n k : ℕ,
      (b / 8) * ‖u n - u k‖ ^ 2 ≤ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1) + 1 / ((k : ℝ) + 1)) := by
    intro n k
    have hmid := jointCost_zero_midpoint_le (b := b) (τ := τ) (f := f) (X := X) (U₁ := u n)
      (U₂ := u k) hτ hV_cvx
    have hm_le : m ≤ J ((1 / 2 : ℝ) • (u n + u k)) := hle_m _
    have hn := hu n
    have hk := hu k
    change J ((1 / 2 : ℝ) • (u n + u k)) + (b / 8) * ‖u n - u k‖ ^ 2 ≤
      (1 / 2 : ℝ) * J (u n) + (1 / 2 : ℝ) * J (u k) at hmid
    linarith
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (b * ε ^ 2))
    refine ⟨N, fun n hn k hk => ?_⟩
    rw [dist_eq_norm]
    have hn' : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
    have hk' : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
    have hinv_n : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hn'
    have hinv_k : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hk'
    have hNlt : 1 / ((N : ℝ) + 1) < b * ε ^ 2 / 8 := by
      have hpos : (0 : ℝ) < b * ε ^ 2 := by positivity
      have h1 : 8 / (b * ε ^ 2) < (N : ℝ) + 1 := by linarith
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h2 := (div_lt_iff₀ hpos).1 h1
      linarith
    have hsq := hnorm_sq n k
    have hlt_sq : ‖u n - u k‖ ^ 2 < ε ^ 2 := by nlinarith
    nlinarith [norm_nonneg (u n - u k)]
  obtain ⟨Ustar, hUstar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hcont_quad : Continuous (fun U : H => (b / 2) * ‖f - U‖ ^ 2) :=
    continuous_const.mul (((continuous_const.sub continuous_id).norm).pow 2)
  have htauV_lsc : LowerSemicontinuous (fun U : H => τ * V U) := by
    rcases eq_or_lt_of_le hτ with rfl | hτp
    · simpa using (continuous_const (y := (0 : ℝ))).lowerSemicontinuous
    · intro U y hy
      have hlt : y / τ < V U := (div_lt_iff₀' hτp).2 hy
      filter_upwards [hV_lsc U (y / τ) hlt] with Z hZ
      exact (div_lt_iff₀' hτp).1 hZ
  have hJ_lsc : LowerSemicontinuous J := by
    have heq : J = fun U => (b / 2) * ‖f - U‖ ^ 2 + τ * V U := by
      ext U; simp [J, V77CtsCorner.jointCost]
    rw [heq]
    exact hcont_quad.lowerSemicontinuous.add htauV_lsc
  have hJU_le_m : J Ustar ≤ m := by
    by_contra hgt
    push Not at hgt
    let c := (m + J Ustar) / 2
    have hc_lt : c < J Ustar := by dsimp [c]; linarith
    have hm_lt_c : m < c := by dsimp [c]; linarith
    have hev1 : ∀ᶠ n in atTop, c < J (u n) := hUstar.eventually (hJ_lsc Ustar c hc_lt)
    have htend_rhs : Tendsto (fun n : ℕ => m + 1 / ((n : ℝ) + 1)) atTop (𝓝 m) := by
      simpa using (tendsto_const_nhds (x := m)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have hev2 : ∀ᶠ n : ℕ in atTop, m + 1 / ((n : ℝ) + 1) < c :=
      htend_rhs.eventually (gt_mem_nhds hm_lt_c)
    obtain ⟨n, h1, h2⟩ := (hev1.and hev2).exists
    linarith [hu n]
  exact ⟨Ustar, fun Z => hJU_le_m.trans (hle_m Z)⟩

/-- Complete unconditional Hilbert-space version of `T-thm:cts_joint`:
existence, uniqueness of the optimal book `U*`, and differentiability `W'(0) = b ⟪f - U*, X⟫`
of the re-optimized value function. -/
theorem cts_joint_exists_unique_hasDerivAt {b τ : ℝ} {V : H → ℝ} {f X : H}
    (hb : 0 < b) (hτ : 0 ≤ τ)
    (hV_nn : ∀ U, 0 ≤ V U)
    (hV_smul : ∀ (c : ℝ) U, V (c • U) = |c| * V U)
    (hV_add : ∀ U W, V (U + W) ≤ V U + V W)
    (hV_lsc : LowerSemicontinuous V) :
    ∃! U : H,
      (∀ Z : H,
        V77CtsCorner.jointCost b τ V f X (0, U) ≤ V77CtsCorner.jointCost b τ V f X (0, Z)) ∧
      HasDerivAt (V77CtsCorner.valFun b τ V f X) (b * inner ℝ (f - U) X) 0 := by
  have hV_cvx : ConvexOn ℝ univ V := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht _ => ?_⟩
    calc V (s • x + t • y)
        ≤ V (s • x) + V (t • y) := hV_add _ _
      _ = |s| * V x + |t| * V y := by rw [hV_smul, hV_smul]
      _ = s * V x + t * V y := by rw [abs_of_nonneg hs, abs_of_nonneg ht]
  obtain ⟨Ustar, hmin⟩ := jointCost_zero_exists_minimizer (X := X) hb hτ hV_nn hV_cvx hV_lsc
  refine ⟨Ustar, ⟨hmin, V77CtsCorner.valFun_hasDerivAt_zero hb.le hτ hV_nn hV_smul hV_add hmin⟩, ?_⟩
  intro U ⟨hUmin, _⟩
  exact V77CtsCorner.minimizer_unique hb hτ hV_smul hV_add hUmin hmin

end CtsJoint

/-! ### 3. Heat-equation Fourier integral & zero-axiom Brownian interfaces -/

section HeatEquationAndBrownian

/-- `n`-th Dirichlet eigenmode of the heat equation `u_t = (σ² / 2) u_xx` on `(-h, h)`. -/
noncomputable def survivalMode (σ h t x : ℝ) (n : ℕ) : ℝ :=
  (4 / π) * ((-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) *
    Real.cos ((2 * n + 1 : ℝ) * π * x / (2 * h)) *
    Real.exp (-((2 * n + 1 : ℝ) ^ 2 * π ^ 2 * σ ^ 2 * t / (8 * h ^ 2)))

/-- Dirichlet heat-kernel survival probability starting at `x ∈ (-h, h)` for volatility `σ`. -/
noncomputable def survivalKernel (σ h t x : ℝ) : ℝ :=
  ∑' n : ℕ, survivalMode σ h t x n

/-- Boundary condition: every eigenmode vanishes at `x = ±h`. -/
lemma survivalMode_boundary {σ h t : ℝ} (hh : h ≠ 0) (n : ℕ) :
    survivalMode σ h t h n = 0 ∧ survivalMode σ h t (-h) n = 0 := by
  have harg : (2 * n + 1 : ℝ) * π * h / (2 * h) = (n : ℝ) * π + π / 2 := by
    field_simp
  have hcos : Real.cos ((2 * n + 1 : ℝ) * π * h / (2 * h)) = 0 := by
    rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have hcos_neg : Real.cos ((2 * n + 1 : ℝ) * π * (-h) / (2 * h)) = 0 := by
    have : (2 * n + 1 : ℝ) * π * (-h) / (2 * h) = -((2 * n + 1 : ℝ) * π * h / (2 * h)) := by ring
    rw [this, Real.cos_neg, hcos]
  constructor
  · simp [survivalMode, hcos]
  · unfold survivalMode; rw [hcos_neg]; ring

/-- PDE check: every eigenmode satisfies `∂_t u_n = (σ² / 2) ∂_{xx} u_n`. -/
theorem survivalMode_pde (σ h t x : ℝ) (hh : h ≠ 0) (n : ℕ) :
    deriv (fun s => survivalMode σ h s x n) t =
      (σ ^ 2 / 2) * deriv (fun y => deriv (fun z => survivalMode σ h t z n) y) x := by
  set k : ℝ := (2 * n + 1 : ℝ) * π / (2 * h) with hk_def
  set c : ℝ := (4 / π) * ((-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) with hc_def
  have hmode : ∀ s y, survivalMode σ h s y n =
      c * Real.cos (k * y) * Real.exp (-(σ ^ 2 * k ^ 2 / 2) * s) := by
    intro s y
    unfold survivalMode
    have h1 : (2 * n + 1 : ℝ) * π * y / (2 * h) = k * y := by rw [hk_def]; ring
    have h2 : -((2 * n + 1 : ℝ) ^ 2 * π ^ 2 * σ ^ 2 * s / (8 * h ^ 2)) =
        -(σ ^ 2 * k ^ 2 / 2) * s := by rw [hk_def]; field_simp; ring
    rw [h1, h2]
  have hdt : HasDerivAt (fun s => survivalMode σ h s x n)
      (-(σ ^ 2 * k ^ 2 / 2) * (c * Real.cos (k * x) * Real.exp (-(σ ^ 2 * k ^ 2 / 2) * t))) t := by
    have heq : (fun s => survivalMode σ h s x n) =
        fun s => c * Real.cos (k * x) * Real.exp (-(σ ^ 2 * k ^ 2 / 2) * s) := by
      ext s; exact hmode s x
    rw [heq]
    have hlin : HasDerivAt (fun s => -(σ ^ 2 * k ^ 2 / 2) * s) (-(σ ^ 2 * k ^ 2 / 2)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(σ ^ 2 * k ^ 2 / 2))
    convert (hlin.exp).const_mul (c * Real.cos (k * x)) using 1
    ring
  have hdx1 : ∀ y, deriv (fun z => survivalMode σ h t z n) y =
      -c * k * Real.exp (-(σ ^ 2 * k ^ 2 / 2) * t) * Real.sin (k * y) := by
    intro y
    have heq : (fun z => survivalMode σ h t z n) =
        fun z => (c * Real.exp (-(σ ^ 2 * k ^ 2 / 2) * t)) * Real.cos (k * z) := by
      ext z; rw [hmode t z]; ring
    rw [heq]
    have hlin : HasDerivAt (fun z => k * z) k y := by simpa using (hasDerivAt_id y).const_mul k
    have hd : HasDerivAt (fun z => (c * Real.exp (-(σ ^ 2 * k ^ 2 / 2) * t)) * Real.cos (k * z))
        ((c * Real.exp (-(σ ^ 2 * k ^ 2 / 2) * t)) * (-Real.sin (k * y) * k)) y :=
      (hlin.cos).const_mul _
    rw [hd.deriv]; ring
  have hdx2 : HasDerivAt (fun y => deriv (fun z => survivalMode σ h t z n) y)
      (-c * k ^ 2 * Real.exp (-(σ ^ 2 * k ^ 2 / 2) * t) * Real.cos (k * x)) x := by
    simp_rw [hdx1]
    have hlin : HasDerivAt (fun y => k * y) k x := by simpa using (hasDerivAt_id x).const_mul k
    convert (hlin.sin).const_mul (-c * k * Real.exp (-(σ ^ 2 * k ^ 2 / 2) * t)) using 1
    ring
  rw [hdt.deriv, hdx2.deriv]
  ring

/-- Uniform spatial integral of a single Dirichlet cosine mode over `[-h, h]`. -/
lemma survivalMode_intervalIntegral {σ h t : ℝ} (hh : 0 < h) (n : ℕ) :
    (1 / (2 * h)) * ∫ x in (-h)..h, survivalMode σ h t x n =
      (8 / π ^ 2) *
        (Real.exp (-((2 * n + 1 : ℝ) ^ 2 * (π ^ 2 / 8) * (σ ^ 2 * t / h ^ 2))) /
          (2 * n + 1 : ℝ) ^ 2) := by
  set k : ℝ := (2 * n + 1 : ℝ) * π / (2 * h) with hk_def
  have hk_ne : k ≠ 0 := by positivity
  have hcos_int : ∫ x in (-h)..h, Real.cos (k * x) = 2 * ((-1 : ℝ) ^ n) / k := by
    have hderiv : ∀ x ∈ Set.uIcc (-h) h,
        HasDerivAt (fun y => Real.sin (k * y) / k) (Real.cos (k * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun y => k * y) k x := by simpa using (hasDerivAt_id x).const_mul k
      convert (hlin.sin).div_const k using 1
      field_simp
    have hcont : ContinuousOn (fun x => Real.cos (k * x)) (Set.uIcc (-h) h) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have harg : k * h = (n : ℝ) * π + π / 2 := by rw [hk_def]; field_simp
    have hsin_h : Real.sin (k * h) = (-1 : ℝ) ^ n := by
      rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    have hsin_neg : Real.sin (k * (-h)) = -((-1 : ℝ) ^ n) := by
      rw [show k * (-h) = -(k * h) by ring, Real.sin_neg, hsin_h]
    rw [hsin_h, hsin_neg]
    ring
  have hfactor : ∫ x in (-h)..h, survivalMode σ h t x n =
      (4 / π) * ((-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) *
        Real.exp (-((2 * n + 1 : ℝ) ^ 2 * π ^ 2 * σ ^ 2 * t / (8 * h ^ 2))) *
        ∫ x in (-h)..h, Real.cos (k * x) := by
    have : (fun x => survivalMode σ h t x n) = fun x =>
        ((4 / π) * ((-1 : ℝ) ^ n / (2 * n + 1 : ℝ)) *
          Real.exp (-((2 * n + 1 : ℝ) ^ 2 * π ^ 2 * σ ^ 2 * t / (8 * h ^ 2)))) *
        Real.cos (k * x) := by
      ext x; unfold survivalMode
      have : (2 * n + 1 : ℝ) * π * x / (2 * h) = k * x := by rw [hk_def]; ring
      rw [this]; ring
    rw [this, intervalIntegral.integral_const_mul]
  rw [hfactor, hcos_int]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  have hexp_eq : -((2 * n + 1 : ℝ) ^ 2 * π ^ 2 * σ ^ 2 * t / (8 * h ^ 2)) =
      -((2 * n + 1 : ℝ) ^ 2 * (π ^ 2 / 8) * (σ ^ 2 * t / h ^ 2)) := by
    field_simp
  rw [hexp_eq, hk_def]
  have hn_ne : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  have hpi_ne : π ≠ 0 := Real.pi_ne_zero
  have hh_ne : h ≠ 0 := ne_of_gt hh
  field_simp
  nlinarith [hsq]

/-- Exact unconditional heat-equation Fourier integral:
averaging the Dirichlet heat-kernel survival probability `survivalKernel σ h t x` against
`Unif(-h, h)` produces `V77IdleCount.Theta (σ² * t / h²)`. -/
theorem survivalKernel_avg_eq_Theta {σ h t : ℝ} (hσ : 0 < σ) (hh : 0 < h) (ht : 0 < t) :
    (1 / (2 * h)) * ∫ x in (-h)..h, survivalKernel σ h t x =
      V77IdleCount.Theta (σ ^ 2 * t / h ^ 2) := by
  set y : ℝ := σ ^ 2 * t / h ^ 2 with hy_def
  have hy_pos : 0 < y := by positivity
  set c : ℝ := π ^ 2 / 8 * y with hc_def
  have hc_pos : 0 < c := by positivity
  have hbound_sum : Summable fun n : ℕ => (4 / π) * Real.exp (-((2 * n + 1 : ℝ) * c)) := by
    have hgeom : Summable fun n : ℕ => (Real.exp (-(2 * c))) ^ n :=
      summable_geometric_of_lt_one (Real.exp_nonneg _)
        ((Real.exp_lt_exp.2 (by linarith : -(2 * c) < 0)).trans_eq Real.exp_zero)
    refine (hgeom.mul_left ((4 / π) * Real.exp (-c))).congr fun n => ?_
    rw [← Real.exp_nat_mul]
    calc (4 / π) * Real.exp (-c) * Real.exp ((n : ℝ) * -(2 * c))
        = (4 / π) * (Real.exp (-c) * Real.exp ((n : ℝ) * -(2 * c))) := by ring
      _ = (4 / π) * Real.exp (-c + (n : ℝ) * -(2 * c)) := by rw [← Real.exp_add]
      _ = (4 / π) * Real.exp (-((2 * n + 1 : ℝ) * c)) := by congr 2; ring
  have hmode_bound : ∀ (n : ℕ) (x : ℝ),
      ‖survivalMode σ h t x n‖ ≤ (4 / π) * Real.exp (-((2 * n + 1 : ℝ) * c)) := by
    intro n x
    unfold survivalMode
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 4 / π),
      abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * n + 1),
      abs_of_pos (Real.exp_pos _)]
    have hcos_le : |Real.cos ((2 * n + 1 : ℝ) * π * x / (2 * h))| ≤ 1 := Real.abs_cos_le_one _
    have hdiv_le : 1 / (2 * n + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    have hexp_le : Real.exp (-((2 * n + 1 : ℝ) ^ 2 * π ^ 2 * σ ^ 2 * t / (8 * h ^ 2))) ≤
        Real.exp (-((2 * n + 1 : ℝ) * c)) := by
      refine Real.exp_le_exp.2 ?_
      have heq : (2 * n + 1 : ℝ) ^ 2 * π ^ 2 * σ ^ 2 * t / (8 * h ^ 2) =
          (2 * n + 1 : ℝ) ^ 2 * c := by rw [hc_def, hy_def]; field_simp
      rw [heq]
      have h1 : (1 : ℝ) ≤ 2 * n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
      nlinarith [mul_nonneg hc_pos.le (by positivity : (0 : ℝ) ≤ 2 * n + 1)]
    calc (4 / π) * (1 / (2 * n + 1 : ℝ)) * |Real.cos ((2 * n + 1 : ℝ) * π * x / (2 * h))| *
          Real.exp (-((2 * n + 1 : ℝ) ^ 2 * π ^ 2 * σ ^ 2 * t / (8 * h ^ 2)))
        ≤ (4 / π) * 1 * 1 * Real.exp (-((2 * n + 1 : ℝ) * c)) := by gcongr
      _ = (4 / π) * Real.exp (-((2 * n + 1 : ℝ) * c)) := by ring
  have hpart_lim : ∀ x : ℝ,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, survivalMode σ h t x n) atTop
        (𝓝 (survivalKernel σ h t x)) := by
    intro x
    have hsum : Summable fun n : ℕ => survivalMode σ h t x n :=
      Summable.of_norm_bounded hbound_sum (fun n => hmode_bound n x)
    exact hsum.hasSum.tendsto_sum_nat
  have hpart_int : ∀ N : ℕ,
      (1 / (2 * h)) * ∫ x in (-h)..h, ∑ n ∈ Finset.range N, survivalMode σ h t x n =
        ∑ n ∈ Finset.range N,
          (8 / π ^ 2) * (Real.exp (-((2 * n + 1 : ℝ) ^ 2 * (π ^ 2 / 8) * y)) /
            (2 * n + 1 : ℝ) ^ 2) := by
    intro N
    have hci : ∀ n ∈ Finset.range N,
        IntervalIntegrable (fun x => survivalMode σ h t x n) volume (-h) h := fun n _ => by
      refine Continuous.intervalIntegrable ?_ (-h) h
      unfold survivalMode
      exact (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).div_const _))).mul continuous_const
    rw [intervalIntegral.integral_finsetSum hci, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => survivalMode_intervalIntegral hh n
  have hpart_bound : ∀ N : ℕ, ∀ x : ℝ,
      ‖∑ n ∈ Finset.range N, survivalMode σ h t x n‖ ≤
        ∑' n : ℕ, (4 / π) * Real.exp (-((2 * n + 1 : ℝ) * c)) := by
    intro N x
    calc ‖∑ n ∈ Finset.range N, survivalMode σ h t x n‖
        ≤ ∑ n ∈ Finset.range N, ‖survivalMode σ h t x n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, (4 / π) * Real.exp (-((2 * n + 1 : ℝ) * c)) :=
          Finset.sum_le_sum fun n _ => hmode_bound n x
      _ ≤ ∑' n : ℕ, (4 / π) * Real.exp (-((2 * n + 1 : ℝ) * c)) :=
          hbound_sum.sum_le_tsum _ (fun _ _ => by positivity)
  have htend_lhs :
      Tendsto (fun N : ℕ => ∫ x in (-h)..h, ∑ n ∈ Finset.range N, survivalMode σ h t x n) atTop
        (𝓝 (∫ x in (-h)..h, survivalKernel σ h t x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => ∑' n : ℕ, (4 / π) * Real.exp (-((2 * n + 1 : ℝ) * c)))
      ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun N =>
        (continuous_finsetSum _ fun n _ => by
          unfold survivalMode
          exact (continuous_const.mul (Real.continuous_cos.comp
            ((continuous_const.mul continuous_id).div_const _))).mul continuous_const
        ).aestronglyMeasurable
    · exact Eventually.of_forall fun N => ae_of_all _ fun x _ => hpart_bound N x
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun x _ => hpart_lim x
  have htend_scaled :
      Tendsto (fun N : ℕ => (1 / (2 * h)) *
          ∫ x in (-h)..h, ∑ n ∈ Finset.range N, survivalMode σ h t x n) atTop
        (𝓝 ((1 / (2 * h)) * ∫ x in (-h)..h, survivalKernel σ h t x)) :=
    htend_lhs.const_mul (1 / (2 * h))
  have htend_rhs :
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
          (8 / π ^ 2) * (Real.exp (-((2 * n + 1 : ℝ) ^ 2 * (π ^ 2 / 8) * y)) /
            (2 * n + 1 : ℝ) ^ 2)) atTop
        (𝓝 (V77IdleCount.Theta y)) := by
    unfold V77IdleCount.Theta
    have hs := (V77IdleCount.summable_Theta hy_pos.le).mul_left (8 / π ^ 2)
    simpa [tsum_mul_left] using hs.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique htend_scaled (by simp_rw [hpart_int]; exact htend_rhs)

/-! #### Zero-axiom `structure` interfaces for Wiener/Brownian objects absent from Mathlib -/

/-- Zero-axiom interface for a stationary reflected Brownian motion (Skorokhod book) on `[-h, h]`
with volatility `σ > 0`. Bundles the exact probabilistic identities absent from Mathlib:
stationary idle probability given by the Dirichlet survival integral, Skorokhod local-time volume
rate `σ² / (2h)`, ergodic idle fraction, and Law of the Iterated Logarithm upper constant `σ`. -/
structure ReflectedBrownianBand where
  σ : ℝ
  h : ℝ
  hσ : 0 < σ
  hh : 0 < h
  idleProb : ℝ → ℝ
  idleProb_zero : idleProb 0 = 1
  idleProb_eq_survival : ∀ Δ : ℝ, 0 < Δ →
    idleProb Δ = (1 / (2 * h)) * ∫ x in (-h)..h, survivalKernel σ h Δ x
  volumeRate : ℝ
  volumeRate_eq : volumeRate = σ ^ 2 / (2 * h)
  longRunIdleFraction : ℝ → ℝ
  longRunIdleFraction_eq : ∀ Δ : ℝ, 0 ≤ Δ → longRunIdleFraction Δ = idleProb Δ
  lilUpper : ℝ
  lilUpper_eq : lilUpper = σ

/-- `T-thm:cts_window (i)`: the stationary idle probability of a reflected Brownian band over
period `Δ ≥ 0` equals `V77IdleCount.Theta (σ² * Δ / h²)`. -/
theorem cts_window_i (B : ReflectedBrownianBand) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    B.idleProb Δ = V77IdleCount.Theta (B.σ ^ 2 * Δ / B.h ^ 2) := by
  rcases eq_or_lt_of_le hΔ with rfl | hpos
  · simp [B.idleProb_zero, V77IdleCount.Theta_zero]
  · rw [B.idleProb_eq_survival Δ hpos, survivalKernel_avg_eq_Theta B.hσ B.hh hpos]

/-- `T-thm:cts_window (i)` asymptotic expansion:
`idleProb Δ = 1 - √(2 σ² Δ / (π h²)) + e`, with `0 ≤ e ≤ 2 √(2 σ² Δ / (π h²)) e^{-2 h² / (σ² Δ)}`. -/
theorem cts_window_i_expansion (B : ReflectedBrownianBand) {Δ : ℝ} (hΔ : 0 < Δ) :
    let y := B.σ ^ 2 * Δ / B.h ^ 2
    B.idleProb Δ = 1 - √(2 * y / π) + (B.idleProb Δ - (1 - √(2 * y / π))) ∧
      0 ≤ B.idleProb Δ - (1 - √(2 * y / π)) ∧
      B.idleProb Δ - (1 - √(2 * y / π)) ≤ 2 * √(2 * y / π) * Real.exp (-(2 / y)) := by
  dsimp only
  rw [cts_window_i B hΔ.le]
  have hy : 0 ≤ B.σ ^ 2 * Δ / B.h ^ 2 := by
    have := B.hσ; have := B.hh; positivity
  have h := V77IdleCount.Theta_expansion hy
  exact ⟨by ring, h.1, by simpa [neg_div] using h.2⟩

/-- `T-thm:cts_reveal (i)`: the joint long-run idle fraction of independent reflected Brownian bands
on any neighborhood `(0, δ)` of `Δ = 0` uniquely determines the multiset of speeds `{σ_i / h_i}`. -/
theorem cts_reveal_idle_determines {s t : Multiset ReflectedBrownianBand} {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ Δ ∈ Ioo 0 δ,
      (s.map fun B => B.longRunIdleFraction Δ).prod =
        (t.map fun B => B.longRunIdleFraction Δ).prod) :
    s.map (fun B => B.σ / B.h) = t.map (fun B => B.σ / B.h) := by
  have hmap_idle : ∀ (u : Multiset ReflectedBrownianBand) (Δ : ℝ), 0 < Δ →
      (u.map fun B => B.longRunIdleFraction Δ).prod =
        V77IdleCount.idle (u.map fun B => B.σ / B.h) Δ := by
    intro u Δ hΔ
    unfold V77IdleCount.idle
    rw [Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun B _ => ?_
    rw [B.longRunIdleFraction_eq Δ hΔ.le, cts_window_i B hΔ.le]
    congr 1
    ring
  have hs_pos : ∀ y ∈ s.map (fun B => B.σ / B.h), 0 < y := by
    intro y hy
    rcases Multiset.mem_map.1 hy with ⟨B, _, rfl⟩
    exact div_pos B.hσ B.hh
  have ht_pos : ∀ y ∈ t.map (fun B => B.σ / B.h), 0 < y := by
    intro y hy
    rcases Multiset.mem_map.1 hy with ⟨B, _, rfl⟩
    exact div_pos B.hσ B.hh
  exact (V77IdleCount.idle_determines hs_pos ht_pos hδ fun Δ hΔ => by
    rw [← hmap_idle s Δ hΔ.1, ← hmap_idle t Δ hΔ.1, heq Δ hΔ]).2

/-- `T-thm:cts_reveal (ii)`: the LIL separation (`lilUpper = σ`) and Skorokhod volume rate
(`volumeRate = σ² / (2h)`) uniquely recover both `σ` and `h` from a single reflected Brownian band. -/
theorem cts_reveal_lil_recover (B₁ B₂ : ReflectedBrownianBand)
    (hlil : B₁.lilUpper = B₂.lilUpper)
    (hvol : B₁.volumeRate = B₂.volumeRate) :
    B₁.σ = B₂.σ ∧ B₁.h = B₂.h := by
  have hσ_eq : B₁.σ = B₂.σ := by rw [← B₁.lilUpper_eq, ← B₂.lilUpper_eq, hlil]
  refine ⟨hσ_eq, ?_⟩
  rw [B₁.volumeRate_eq, B₂.volumeRate_eq, hσ_eq] at hvol
  have hσ2 : (0 : ℝ) < B₂.σ ^ 2 := sq_pos_of_pos B₂.hσ
  have hh1 : B₁.h ≠ 0 := ne_of_gt B₁.hh
  have hh2 : B₂.h ≠ 0 := ne_of_gt B₂.hh
  field_simp at hvol
  nlinarith

/-- `T-thm:cts_reveal (iii)`: idle curves of classes of equal `σ` at one known rate `τ > 0`
determine the multiset of `(σ_i, b_i)` pairs. -/
theorem cts_reveal_classes_determine {s t : Multiset (ℝ × ℝ)}
    (hs : ∀ p ∈ s, 0 < p.1 ∧ 0 < p.2) (ht : ∀ p ∈ t, 0 < p.1 ∧ 0 < p.2)
    {τ : ℝ} (hτ : 0 < τ)
    (heq : ∀ σ r, 0 < r →
      V77IdleCount.idle ((s.filter fun p => p.1 = σ).map (V77IdleCount.speed τ)) r =
        V77IdleCount.idle ((t.filter fun p => p.1 = σ).map (V77IdleCount.speed τ)) r) :
    s = t :=
  V77IdleCount.classes_determine hs ht hτ heq

/-- Zero-axiom interface for two correlated planar Brownian motions (`|ρ| < 1`) entering a corner
cone, connecting directly to `V77CtsCorner.cone_angle_exists_beta`, `cone_decay_bound`,
`exists_eta_for_corner`, and `corner_integral_tendsto_zero`. -/
structure PlanarBrownianCone {α : Type*} [MeasurableSpace α] where
  ρ : ℝ
  hρ : |ρ| < 1
  T : ℝ
  hT : 0 < T
  g₁ : α → ℝ
  g₂ : α → ℝ
  h₁ : ℝ
  h₂ : ℝ
  hh₁ : 0 ≤ h₁
  hh₂ : 0 ≤ h₂
  μ₁ : Measure α
  μ₂ : Measure α
  hμ₁_fin : IsFiniteMeasure μ₁
  E₁ : Set α
  E₂ : Set α
  hE₁_sub : E₁ ⊆ {x | |g₁ x| = h₁}
  hE₂_sub : E₂ ⊆ {x | |g₂ x| = h₂}
  hμ₁_conc : μ₁ E₁ᶜ = 0
  hμ₂_conc : μ₂ E₂ᶜ = 0
  hE₂_meas : MeasurableSet {x | |g₂ x| = h₂}
  P_corner : ℝ → ℝ → ℝ
  K : ℝ
  C : ℝ
  c : ℝ
  hK : 0 ≤ K
  hC : 0 ≤ C
  hc : 0 < c
  β : ℝ
  hβ_gt : 1 < β
  hβ_lt : β < 2
  hP_nn : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ P_corner t ε
  hP_int : ∀ ε ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun t => P_corner t ε) (Icc (0 : ℝ) T) volume
  hP_le_one : ∀ t r, P_corner t r ≤ 1
  hP_step : ∀ t r, 0 < t → 0 ≤ r →
    P_corner t r ≤ (1 / 4 : ℝ) * P_corner (t / 2) r + K * (r / √t) ^ β
  hP_bound : ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) T,
    let η := Classical.choose (V77CtsCorner.exists_eta_for_corner hβ_gt)
    let δ := min t (ε ^ η)
    P_corner t ε ≤ C * min 1 (ε / √δ) ^ β + C * Real.exp (-c / δ)
  hcorner_le : ∀ ε ∈ Ioo (0 : ℝ) 1,
    (μ₁ {x | |g₁ x| = h₁ ∧ |g₂ x| = h₂}).toReal ≤
      ε⁻¹ * ∫ t in Icc (0 : ℝ) T, P_corner t ε

/-- `T-lem:cts_corner`: under `PlanarBrownianCone`, the corner set has `μ₁`-measure zero and the
two books' trading measures are mutually singular (`μ₁ ⟂ₘ μ₂`). -/
theorem cts_corner_singular {α : Type*} [MeasurableSpace α] (C : PlanarBrownianCone (α := α)) :
    C.μ₁ {x | |C.g₁ x| = C.h₁ ∧ |C.g₂ x| = C.h₂} = 0 ∧ C.μ₁ ⟂ₘ C.μ₂ := by
  have := C.hμ₁_fin
  have hη_spec := Classical.choose_spec (V77CtsCorner.exists_eta_for_corner C.hβ_gt)
  have htend := V77CtsCorner.corner_integral_tendsto_zero
    (P := C.P_corner) C.hT.le C.hC C.hc C.hβ_gt C.hβ_lt
    hη_spec.1 hη_spec.2.1 hη_spec.2.2 C.hP_nn C.hP_int C.hP_bound
  have hle_zero : (C.μ₁ {x | |C.g₁ x| = C.h₁ ∧ |C.g₂ x| = C.h₂}).toReal ≤ 0 := by
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        (C.μ₁ {x | |C.g₁ x| = C.h₁ ∧ |C.g₂ x| = C.h₂}).toReal ≤
          ε⁻¹ * ∫ t in Icc (0 : ℝ) C.T, C.P_corner t ε := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
      exact C.hcorner_le ε hε
    exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hev
  have hnull : C.μ₁ {x | |C.g₁ x| = C.h₁ ∧ |C.g₂ x| = C.h₂} = 0 := by
    have htoReal : (C.μ₁ {x | |C.g₁ x| = C.h₁ ∧ |C.g₂ x| = C.h₂}).toReal = 0 :=
      le_antisymm hle_zero ENNReal.toReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).1 htoReal |>.resolve_right (measure_ne_top C.μ₁ _)
  have hsing := V77CtsCorner.corner_union_null C.g₁ C.g₂ C.hh₁ C.hh₂
    C.hE₂_meas
    (measure_mono_null (Set.compl_subset_compl.2 C.hE₁_sub) C.hμ₁_conc)
    (measure_mono_null (Set.compl_subset_compl.2 C.hE₂_sub) C.hμ₂_conc)
    (measure_mono_null (fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact ⟨by rw [show C.g₁ x = C.h₁ by linarith [hx.1], abs_of_nonneg C.hh₁],
             by rw [show C.g₂ x = C.h₂ by linarith [hx.2], abs_of_nonneg C.hh₂]⟩) hnull)
    (measure_mono_null (fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact ⟨by rw [show C.g₁ x = C.h₁ by linarith [hx.1], abs_of_nonneg C.hh₁],
             by rw [show C.g₂ x = -C.h₂ by linarith [hx.2], abs_neg, abs_of_nonneg C.hh₂]⟩) hnull)
    (measure_mono_null (fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact ⟨by rw [show C.g₁ x = -C.h₁ by linarith [hx.1], abs_neg, abs_of_nonneg C.hh₁],
             by rw [show C.g₂ x = C.h₂ by linarith [hx.2], abs_of_nonneg C.hh₂]⟩) hnull)
    (measure_mono_null (fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact ⟨by rw [show C.g₁ x = -C.h₁ by linarith [hx.1], abs_neg, abs_of_nonneg C.hh₁],
             by rw [show C.g₂ x = -C.h₂ by linarith [hx.2], abs_neg, abs_of_nonneg C.hh₂]⟩) hnull)
  exact ⟨hnull, hsing.2⟩

/-- `T-thm:cts_ratio (i)`: corner-nullity and mutual singularity of two correlated banded books. -/
theorem cts_ratio_i {α : Type*} [MeasurableSpace α] (C : PlanarBrownianCone (α := α)) :
    C.μ₁ ⟂ₘ C.μ₂ :=
  (cts_corner_singular C).2

/-- `T-thm:cts_ratio (ii)` (continuous-time Brownian variance-budget form):
for two nested banded books with half-widths proportional to `k₁, k₂ > 0` satisfying the Brownian
volume formula `vol_i(S) = (S - e_i) / (2 k_i)` (with `S = σ² T`), the residual volume share
`(1 - vol₂(S) / vol₁(S))_+` converges to `(1 - k₁ / k₂)_+` as `S → ∞`. -/
theorem cts_ratio_ii_cts {k₁ k₂ e₁ e₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    Tendsto (fun S : ℝ => max 0 (1 - ((S - e₂) / (2 * k₂)) / ((S - e₁) / (2 * k₁))))
      atTop (𝓝 (max 0 (1 - k₁ / k₂))) := by
  have h1 : Tendsto (fun S : ℝ => (S - e₂) / (S - e₁)) atTop (𝓝 1) := by
    have heq : ∀ᶠ S : ℝ in atTop,
        (S - e₂) / (S - e₁) = (1 - e₂ / S) / (1 - e₁ / S) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
      have hSne : S ≠ 0 := ne_of_gt hS
      field_simp
    refine Tendsto.congr' (heq.mono fun _ h => h.symm) ?_
    have hnum : Tendsto (fun S : ℝ => 1 - e₂ / S) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    have hden : Tendsto (fun S : ℝ => 1 - e₁ / S) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    have hdiv : Tendsto (fun S : ℝ => (1 - e₂ / S) / (1 - e₁ / S)) atTop (𝓝 ((1 - 0) / (1 - 0))) :=
      hnum.div hden (by norm_num)
    simpa using hdiv
  have h2 : Tendsto (fun S : ℝ => ((S - e₂) / (2 * k₂)) / ((S - e₁) / (2 * k₁)))
      atTop (𝓝 (k₁ / k₂)) := by
    have heq : ∀ S : ℝ,
        ((S - e₂) / (2 * k₂)) / ((S - e₁) / (2 * k₁)) = (k₁ / k₂) * ((S - e₂) / (S - e₁)) := by
      intro S; field_simp
    simp_rw [heq]
    simpa using h1.const_mul (k₁ / k₂)
  exact (continuous_const.max continuous_id).continuousAt.tendsto.comp
    (tendsto_const_nhds.sub h2)

end HeatEquationAndBrownian

end V77CtsProbGaps
