import Mathlib
import Proofs.Formal.V77_BridgeEmpty
import Proofs.Formal.V77_BridgeGaps
import Proofs.Formal.V77_ThreeTheorems

/-!
# Full completions for `S-bridge_prop_empty` and `S-bridge_prop_trade` (iii)

This module closes the remaining formalization gaps noted in `Proofs.Formal.V77_BridgeEmpty` and
`Proofs.Formal.V77_BridgeGaps`:

1. **`S-bridge_prop_empty` (`prop_empty_i_L2`, `prop_empty_ii_from_rest_martingale`,
   `prop_empty_ii_stationary_martingale`)**:
   - `martingale_fund_orthog`, `martingale_price_change_eq`: conditional expectation reduction
     for a martingale fundamental increment `ΔpStar` (`P[ΔpStar | m] =ᵐ[P] 0`), showing that
     `∫ ω, s ω * (ΔpStar ω + Δx ω) ∂P = ∫ ω, s ω * Δx ω ∂P` whenever `s` is `m`-strongly
     measurable and the products are integrable.
   - `L²` stationary-process construction (`wLp`, `xLp`, `yLp`, `yMomLp`) from a bi-infinite
     sequence `w : ℤ → Ω → ℝ` of uncorrelated mean-zero `L²` shocks with variance `v ∈ (0, ∞)`:
     * `xLp_recur`, `yLp_recur`, `yMomLp_recur`: `xLp` and `yLp` solve the linear no-fee
       state-space equations in `Lp ℝ 2 P`, and `yMomLp` satisfies the momentum recursion.
     * `xLp_mean_zero`, `xLp_autocov`: `xLp t` has mean zero and autocovariance
       `⟪xLp t, xLp (t + k)⟫_ℝ = autocov κ φ q r v k`.
     * `prop_empty_i_L2`: combines the `L²` construction, the martingale fundamental-increment
       reduction, and `V77BridgeEmpty.prop_empty_i` to prove that the gross marginal profit of
       any momentum rule `yMomLp r₀ t` (`r₀ ∈ [0, 1)`) is `≤ 0`, and equals `0` iff `xLp` is
       uncorrelated over time (equivalently `impulse κ φ q r t' = 0` for all `t' ≥ 1`).
   - `prop_empty_ii_from_rest_martingale`, `prop_empty_ii_stationary_martingale`: extend
     `V77BridgeEmpty.prop_empty_ii_from_rest` and `V77BridgeEmpty.prop_empty_ii_stationary` to
     include a martingale fundamental increment `ΔpStar`.

2. **`S-bridge_prop_trade` (iii) (`prop_trade_iii_cert_locked`, `prop_trade_iii_optimal_sup_ge`,
   `prop_trade_iii`)**:
   - Cross-references `V77Three.B_iii` for the dormant-strategy locking equivalence
     `(∀ k ∈ K, Locked k (netFee P u0 τ k.s)) ↔ gbar / pAtom P u0 ≤ τ`.
   - Combines `V77Three.B_iii` with `V77BridgeGaps.trade_iii_cert` for the certified bounds under
     separate vs. netted billing and their strict gap.
   - Combines `V77Three.B_iii` with `V77BridgeGaps.symmCharge_incr`,
     `V77BridgeGaps.opt_trade_le_soft`, and `V77BridgeGaps.trade_iii_sup_ge` to show that when
     each arbitrage unit faces symmetric independent other flow with atom `p ∈ (0, 1)` and chooses
     its netted-optimal trade at any locking rate `τ ≥ gbar / p`, the resulting worst-case bound
     is at least `Dbar φ (fun j => gbar / β j) q (fun _ => 0) wbar`.

Differences from print:
* In `prop_empty_i_L2`, the martingale condition `E[p*_{t+2} - p*_{t+1} | F_{t+1}] = 0` is
  modeled by a sub-σ-algebra `m ≤ m₀` with `P[ΔpStar | m] =ᵐ[P] 0` and `StronglyMeasurable[m]`
  of the momentum signal `yMomLp r₀ t` (which is automatic when `m` contains all shocks up to `t`).
* In `prop_trade_iii`, the dormant-strategy probability space `(Ω, P)` with background flow `u0`
  and the real-line shock law `μ` for each arbitrage unit's netting are linked by sharing the
  atom probability `p = pAtom P u0 = (μ {0}).toReal ∈ (0, 1)`.
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators ENNReal NNReal
open V77KinkBound V77BridgeEmpty V77BridgeGaps V77Three MFNettingAtom V77BangBang V77BillingUnits

namespace V77BridgeEmptyFull

/-! ## 1. Martingale fundamental-increment reduction -/

section Martingale

/-- If `ΔpStar` has zero conditional expectation given a sub-σ-algebra `m ≤ m₀`, and `s` is
`m`-strongly measurable with `s * ΔpStar` integrable, then `∫ s * ΔpStar ∂P = 0`. -/
theorem martingale_fund_orthog {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {s ΔpStar : Ω → ℝ} (hs_meas : StronglyMeasurable[m] s)
    (hΔ_int : Integrable ΔpStar P)
    (hprod_int : Integrable (fun ω => s ω * ΔpStar ω) P)
    (hmart : P[ΔpStar | m] =ᵐ[P] 0) :
    ∫ ω, s ω * ΔpStar ω ∂P = 0 := by
  have hce : P[fun ω => s ω * ΔpStar ω | m] =ᵐ[P] fun ω => s ω * (P[ΔpStar | m]) ω :=
    condExp_mul_of_stronglyMeasurable_left hs_meas hprod_int hΔ_int
  have hce0 : P[fun ω => s ω * ΔpStar ω | m] =ᵐ[P] 0 := by
    filter_upwards [hce, hmart] with ω h1 h2
    simp [h1, h2]
  rw [← integral_condExp hm]
  rw [integral_congr_ae hce0]
  simp

/-- Martingale fundamental-increment reduction for expected gross marginal profit:
`∫ s * (ΔpStar + Δx) ∂P = ∫ s * Δx ∂P`. -/
theorem martingale_price_change_eq {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {s ΔpStar Δx : Ω → ℝ} (hs_meas : StronglyMeasurable[m] s)
    (hΔ_int : Integrable ΔpStar P)
    (hprod_int : Integrable (fun ω => s ω * ΔpStar ω) P)
    (hΔx_int : Integrable (fun ω => s ω * Δx ω) P)
    (hmart : P[ΔpStar | m] =ᵐ[P] 0) :
    ∫ ω, s ω * (ΔpStar ω + Δx ω) ∂P = ∫ ω, s ω * Δx ω ∂P := by
  have hrewrite : (fun ω => s ω * (ΔpStar ω + Δx ω)) =
      (fun ω => s ω * ΔpStar ω + s ω * Δx ω) := by
    ext ω; ring
  rw [hrewrite, integral_add hprod_int hΔx_int,
    martingale_fund_orthog hm hs_meas hΔ_int hprod_int hmart, zero_add]

end Martingale

/-! ## 2. `L²` stationary-process construction for `S-bridge_prop_empty` (i) -/

section L2Stationary

variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq I]

/-- The impulse response `impulse κ φ q r` is non-negative and `Summable` under `Stab` and
`r i ∈ [0, 1)`. -/
lemma impulse_nonneg_and_summable {κ : ℝ} {φ : J → ℝ} {q r : I → ℝ}
    (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    (∀ t : ℕ, 0 ≤ impulse κ φ q r t) ∧ Summable (impulse κ φ q r) ∧
      Summable (fun t : ℕ => |impulse κ φ q r t|) := by
  obtain ⟨lam, p, hlam, hp, -, hh⟩ := impulse_spectral h hr
  have hnn : ∀ t : ℕ, 0 ≤ impulse κ φ q r t := fun t => by
    rw [hh t]
    exact mul_nonneg h.hκ.le (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hp k) (pow_nonneg (hlam k).1 t))
  have hsum : Summable (impulse κ φ q r) := by
    have h1 : Summable (fun t : ℕ => κ * ∑ k : Option I, p k * (lam k) ^ t) := by
      refine Summable.mul_left κ ?_
      refine summable_sum fun k _ => ?_
      exact (summable_geometric_of_lt_one (hlam k).1 (hlam k).2).mul_left (p k)
    exact h1.congr fun t => (hh t).symm
  have habs : Summable (fun t : ℕ => |impulse κ φ q r t|) :=
    hsum.congr fun t => (abs_of_nonneg (hnn t)).symm
  exact ⟨hnn, hsum, habs⟩

/-- The feedback kernel `kernel q r` is non-negative and `Summable` under `Stab` and
`r i ∈ [0, 1)`. -/
lemma kernel_nonneg_and_summable {κ : ℝ} {φ : J → ℝ} {q r : I → ℝ}
    (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    (∀ m : ℕ, 0 ≤ kernel q r m) ∧ Summable (kernel q r) := by
  have hnn : ∀ m : ℕ, 0 ≤ kernel q r m := fun m => by
    unfold kernel
    refine Finset.sum_nonneg fun i _ => ?_
    have h1 : 0 ≤ 1 - r i := by linarith [(hr i).2]
    exact mul_nonneg (mul_nonneg (h.hq i).le h1) (pow_nonneg (hr i).1 m)
  have hsum : Summable (kernel q r) := by
    unfold kernel
    refine summable_sum fun i _ => ?_
    exact (summable_geometric_of_lt_one (hr i).1 (hr i).2).mul_left (q i * (1 - r i))
  exact ⟨hnn, hsum⟩

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {κ : ℝ} {φ : J → ℝ} {q r : I → ℝ} {v : ℝ}

/-- `L²` shock at date `t : ℤ`. -/
noncomputable def wLp (w : ℤ → Ω → ℝ) (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (t : ℤ) : Lp ℝ 2 P :=
  (hw_mem t).toLp (w t)

lemma inner_wLp {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    (t₁ t₂ : ℤ) :
    inner ℝ (wLp w hw_mem t₁) (wLp w hw_mem t₂) = if t₁ = t₂ then v else 0 := by
  rw [L2.inner_def]
  have hae : ∀ᵐ ω ∂P, inner ℝ ((wLp w hw_mem t₁) ω) ((wLp w hw_mem t₂) ω) = w t₁ ω * w t₂ ω := by
    filter_upwards [(hw_mem t₁).coeFn_toLp, (hw_mem t₂).coeFn_toLp] with ω h1 h2
    simp only [wLp, h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [integral_congr_ae hae, hw_cov t₁ t₂]

lemma norm_wLp {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (hv : 0 < v)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    (t : ℤ) :
    ‖wLp w hw_mem t‖ = Real.sqrt v := by
  have hsq : ‖wLp w hw_mem t‖ ^ 2 = v := by
    rw [← real_inner_self_eq_norm_sq, inner_wLp hw_mem hw_cov t t, if_pos rfl]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

lemma summable_norm_impulse_smul_wLp (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (hv : 0 < v)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    (t : ℤ) :
    Summable (fun j : ℕ => ‖impulse κ φ q r j • wLp w hw_mem (t - j)‖) := by
  have hnorm : ∀ j : ℕ, ‖impulse κ φ q r j • wLp w hw_mem (t - j)‖ =
      |impulse κ φ q r j| * Real.sqrt v := fun j => by
    rw [norm_smul, Real.norm_eq_abs, norm_wLp hw_mem hv hw_cov]
  simp_rw [hnorm]
  exact (impulse_nonneg_and_summable h hr).2.2.mul_right (Real.sqrt v)

lemma summable_impulse_smul_wLp (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (hv : 0 < v)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    (t : ℤ) :
    Summable (fun j : ℕ => impulse κ φ q r j • wLp w hw_mem (t - j)) :=
  (summable_norm_impulse_smul_wLp h hr hw_mem hv hw_cov t).of_norm

/-- Stationary `L²` pricing error process `x_t = ∑'_{j ≥ 0} h_j w_{t-j}`. -/
noncomputable def xLp (κ : ℝ) (φ : J → ℝ) (q r : I → ℝ) (w : ℤ → Ω → ℝ)
    (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (t : ℤ) : Lp ℝ 2 P :=
  ∑' j : ℕ, impulse κ φ q r j • wLp w hw_mem (t - j)

lemma norm_xLp_le (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (hv : 0 < v)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    (t : ℤ) :
    ‖xLp κ φ q r w hw_mem t‖ ≤ (∑' j : ℕ, |impulse κ φ q r j|) * Real.sqrt v := by
  unfold xLp
  have h1 := norm_tsum_le_tsum_norm (summable_norm_impulse_smul_wLp h hr hw_mem hv hw_cov t)
  have hnorm : ∀ j : ℕ, ‖impulse κ φ q r j • wLp w hw_mem (t - j)‖ =
      |impulse κ φ q r j| * Real.sqrt v := fun j => by
    rw [norm_smul, Real.norm_eq_abs, norm_wLp hw_mem hv hw_cov]
  simp_rw [hnorm, tsum_mul_right] at h1
  exact h1

lemma summable_geom_smul_xLp (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (hv : 0 < v)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀ ∧ r₀ < 1) (t : ℤ) :
    Summable (fun m : ℕ => ((1 - r₀) * r₀ ^ m) • xLp κ φ q r w hw_mem (t - m)) := by
  set C := (∑' j : ℕ, |impulse κ φ q r j|) * Real.sqrt v
  have hC : Summable (fun m : ℕ => ((1 - r₀) * r₀ ^ m) * C) :=
    ((summable_geometric_of_lt_one hr₀.1 hr₀.2).mul_left (1 - r₀)).mul_right C
  refine Summable.of_norm_bounded hC fun m => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith [hr₀.2]) (pow_nonneg hr₀.1 m))]
  exact mul_le_mul_of_nonneg_left (norm_xLp_le h hr hw_mem hv hw_cov (t - m))
    (mul_nonneg (by linarith [hr₀.2]) (pow_nonneg hr₀.1 m))

/-- Stationary `L²` feedback average `y_{i,t} = ∑'_{m ≥ 0} (1 - r_i) r_i^m x_{t-m}`. -/
noncomputable def yLp (κ : ℝ) (φ : J → ℝ) (q r : I → ℝ) (w : ℤ → Ω → ℝ)
    (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (i : I) (t : ℤ) : Lp ℝ 2 P :=
  ∑' m : ℕ, ((1 - r i) * r i ^ m) • xLp κ φ q r w hw_mem (t - m)

/-- Stationary `L²` momentum rule `y^\circ_t = ∑'_{m ≥ 0} (1 - r₀) r₀^m x_{t-m}`. -/
noncomputable def yMomLp (κ : ℝ) (φ : J → ℝ) (q r : I → ℝ) (w : ℤ → Ω → ℝ)
    (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (r₀ : ℝ) (t : ℤ) : Lp ℝ 2 P :=
  ∑' m : ℕ, ((1 - r₀) * r₀ ^ m) • xLp κ φ q r w hw_mem (t - m)

/-- Momentum recursion `y^\circ_{t+1} = r₀ y^\circ_t + (1 - r₀) x_{t+1}` in `L²`. -/
theorem yMomLp_recur (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (hv : 0 < v)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀ ∧ r₀ < 1) (t : ℤ) :
    yMomLp κ φ q r w hw_mem r₀ (t + 1) =
      r₀ • yMomLp κ φ q r w hw_mem r₀ t + (1 - r₀) • xLp κ φ q r w hw_mem (t + 1) := by
  unfold yMomLp
  have hs := summable_geom_smul_xLp h hr hw_mem hv hw_cov hr₀ (t + 1)
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one, Nat.cast_add, Nat.cast_one]
  have hshift : (∑' m : ℕ, ((1 - r₀) * r₀ ^ (m + 1)) • xLp κ φ q r w hw_mem (t + 1 - (m + 1))) =
      r₀ • ∑' m : ℕ, ((1 - r₀) * r₀ ^ m) • xLp κ φ q r w hw_mem (t - m) := by
    have hs_t := summable_geom_smul_xLp h hr hw_mem hv hw_cov hr₀ t
    rw [← (hs_t.hasSum.const_smul r₀).tsum_eq]
    refine tsum_congr fun m => ?_
    rw [show t + 1 - (↑m + 1 : ℤ) = t - ↑m by ring, smul_smul]
    congr 1; ring
  rw [hshift, add_comm]

/-- Feedback average recursion `y_{i,t+1} = r_i y_{i,t} + (1 - r_i) x_{t+1}` in `L²`. -/
theorem yLp_recur (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (hv : 0 < v)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    (i : I) (t : ℤ) :
    yLp κ φ q r w hw_mem i (t + 1) =
      r i • yLp κ φ q r w hw_mem i t + (1 - r i) • xLp κ φ q r w hw_mem (t + 1) :=
  yMomLp_recur h hr hw_mem hv hw_cov (hr i) t

/-- Helper: weighted sum of `yLp` equals kernel convolution of `xLp`. -/
lemma yLp_sum_eq (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (hv : 0 < v)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    (t : ℤ) :
    ∑ i : I, q i • yLp κ φ q r w hw_mem i t =
      ∑' m : ℕ, kernel q r m • xLp κ φ q r w hw_mem (t - m) := by
  have hsi : ∀ i : I, Summable (fun m : ℕ =>
      (q i * (1 - r i) * r i ^ m) • xLp κ φ q r w hw_mem (t - m)) := fun i => by
    have hs := (summable_geom_smul_xLp h hr hw_mem hv hw_cov (hr i) t).hasSum.const_smul (q i) |>.summable
    refine hs.congr fun m => ?_
    rw [smul_smul]; congr 1; ring
  have h1 : ∑ i : I, q i • yLp κ φ q r w hw_mem i t =
      ∑ i : I, ∑' m : ℕ, (q i * (1 - r i) * r i ^ m) • xLp κ φ q r w hw_mem (t - m) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold yLp
    rw [← (summable_geom_smul_xLp h hr hw_mem hv hw_cov (hr i) t).hasSum.const_smul (q i) |>.tsum_eq]
    refine tsum_congr fun m => ?_
    rw [smul_smul]; congr 1; ring
  rw [h1, (Summable.tsum_finsetSum (s := Finset.univ) fun i _ => hsi i).symm]
  refine tsum_congr fun m => ?_
  set X := xLp κ φ q r w hw_mem (t - m)
  unfold kernel
  rw [Finset.sum_smul]

/-- Helper: kernel convolution of `xLp` equals impulse-kernel discrete convolution of `wLp`. -/
lemma kernel_conv_xLp (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (hv : 0 < v)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    (t : ℤ) :
    ∑' m : ℕ, kernel q r m • xLp κ φ q r w hw_mem (t - m) =
      ∑' j : ℕ, (∑ m ∈ Finset.range (j + 1), kernel q r m * impulse κ φ q r (j - m)) •
        wLp w hw_mem (t - j) := by
  have hker := kernel_nonneg_and_summable h hr
  have himp := impulse_nonneg_and_summable h hr
  have hprod_sum : Summable (fun p : ℕ × ℕ =>
      (kernel q r p.1 * impulse κ φ q r p.2) • wLp w hw_mem (t - p.1 - p.2)) := by
    refine Summable.of_norm_bounded
      ((hker.2.mul_of_nonneg himp.2.1 hker.1 himp.1).mul_right (Real.sqrt v)) fun p => ?_
    rw [norm_smul, Real.norm_eq_abs, norm_wLp hw_mem hv hw_cov,
      abs_of_nonneg (mul_nonneg (hker.1 p.1) (himp.1 p.2))]
  have hleft : ∑' m : ℕ, kernel q r m • xLp κ φ q r w hw_mem (t - m) =
      ∑' m : ℕ, ∑' u : ℕ,
        (kernel q r m * impulse κ φ q r u) • wLp w hw_mem (t - m - u) := by
    refine tsum_congr fun m => ?_
    unfold xLp
    rw [← (summable_impulse_smul_wLp h hr hw_mem hv hw_cov (t - m)).hasSum.const_smul (kernel q r m) |>.tsum_eq]
    refine tsum_congr fun u => ?_
    rw [smul_smul]
  rw [hleft, ← hprod_sum.tsum_prod' (fun m =>
    ((summable_impulse_smul_wLp h hr hw_mem hv hw_cov (t - m)).hasSum.const_smul
      (kernel q r m)).summable.congr fun u => by rw [smul_smul])]
  let e : (j : ℕ) × Fin (j + 1) ≃ ℕ × ℕ :=
    { toFun := fun s => (s.2.1, s.1 - s.2.1)
      invFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
      left_inv := fun ⟨j, ⟨m, hm⟩⟩ => by
        have hj : m + (j - m) = j := Nat.add_sub_cancel' (Nat.lt_succ_iff.1 hm)
        exact Sigma.ext hj ((Fin.heq_ext_iff (congrArg (· + 1) hj)).2 rfl)
      right_inv := fun ⟨m, u⟩ => Prod.ext rfl (Nat.add_sub_cancel_left m u) }
  let f : ℕ × ℕ → Lp ℝ 2 P := fun p =>
    (kernel q r p.1 * impulse κ φ q r p.2) • wLp w hw_mem (t - p.1 - p.2)
  have heq_anti : ∑' p : ℕ × ℕ, f p =
      ∑' j : ℕ, ∑ m : Fin (j + 1),
        (kernel q r m.1 * impulse κ φ q r (j - m.1)) • wLp w hw_mem (t - m.1 - (j - m.1 : ℕ)) := by
    rw [(Equiv.tsum_eq e f).symm]
    have hs_sigma : Summable (fun s : (j : ℕ) × Fin (j + 1) => f (e s)) :=
      hprod_sum.comp_injective e.injective
    rw [hs_sigma.tsum_sigma' (fun _ => Summable.of_finite)]
    refine tsum_congr fun j => ?_
    rw [tsum_fintype]
    rfl
  rw [heq_anti]
  refine tsum_congr fun j => ?_
  rw [Fin.sum_univ_eq_sum_range (fun m =>
    (kernel q r m * impulse κ φ q r (j - m)) • wLp w hw_mem (t - m - (j - m : ℕ))) (j + 1)]
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_le : m ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hsub : t - (m : ℤ) - ((j - m : ℕ) : ℤ) = t - (j : ℤ) := by omega
  rw [hsub]

/-- State-space equation for `xLp`:
`x_{t+1} = (1 - κ ∑ φ) x_t + κ ∑ q_i y_{i,t} + κ w_{t+1}` in `L²`. -/
theorem xLp_recur (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (hv : 0 < v)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    (t : ℤ) :
    xLp κ φ q r w hw_mem (t + 1) =
      (1 - κ * ∑ j, φ j) • xLp κ φ q r w hw_mem t +
        κ • (∑ i : I, q i • yLp κ φ q r w hw_mem i t) +
        κ • wLp w hw_mem (t + 1) := by
  have hx_sum := summable_impulse_smul_wLp h hr hw_mem hv hw_cov (t + 1)
  have hx_t := summable_impulse_smul_wLp h hr hw_mem hv hw_cov t
  have hker := kernel_nonneg_and_summable h hr
  have himp := impulse_nonneg_and_summable h hr
  have hy_eq := yLp_sum_eq h hr hw_mem hv hw_cov t
  have hconv := kernel_conv_xLp h hr hw_mem hv hw_cov t
  -- Now assemble `xLp (t + 1)`
  conv_lhs => unfold xLp
  rw [hx_sum.tsum_eq_zero_add]
  rw [show (t + 1 - ((0 : ℕ) : ℤ)) = t + 1 by simp, show impulse κ φ q r 0 = κ by simp [impulse]]
  have hs2 : Summable (fun j : ℕ =>
      κ • ((∑ m ∈ Finset.range (j + 1), kernel q r m * impulse κ φ q r (j - m)) •
        wLp w hw_mem (t - j))) := by
    have hle : ∀ j : ℕ,
        ‖κ • ((∑ m ∈ Finset.range (j + 1), kernel q r m * impulse κ φ q r (j - m)) •
          wLp w hw_mem (t - j))‖ ≤
        impulse κ φ q r (j + 1) * Real.sqrt v := fun j => by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h.hκ,
        abs_of_nonneg (Finset.sum_nonneg fun m _ => mul_nonneg (hker.1 m) (himp.1 (j - m))),
        norm_wLp hw_mem hv hw_cov]
      have hrec : impulse κ φ q r (j + 1) =
          (1 - κ * ∑ j', φ j') * impulse κ φ q r j +
            κ * ∑ m ∈ Finset.range (j + 1), kernel q r m * impulse κ φ q r (j - m) := by
        simp only [impulse]
      have h1 : 0 ≤ (1 - κ * ∑ j', φ j') * impulse κ φ q r j :=
        mul_nonneg h.ha (himp.1 j)
      nlinarith [Real.sqrt_nonneg v]
    exact Summable.of_norm_bounded
      ((himp.2.1.comp_injective Nat.succ_injective).mul_right (Real.sqrt v)) hle
  have hs1 := (hx_t.hasSum.const_smul (1 - κ * ∑ j, φ j)).summable
  have hs2' : Summable (fun j : ℕ =>
      (∑ m ∈ Finset.range (j + 1), kernel q r m * impulse κ φ q r (j - m)) •
        wLp w hw_mem (t - j)) := by
    have := (hs2.hasSum.const_smul (κ⁻¹)).summable
    refine this.congr fun j => ?_
    rw [smul_smul, inv_mul_cancel₀ h.hκ.ne', one_smul]
  have htail : ∑' j : ℕ, impulse κ φ q r (j + 1) • wLp w hw_mem (t + 1 - ((j + 1 : ℕ) : ℤ)) =
      (1 - κ * ∑ j, φ j) • xLp κ φ q r w hw_mem t +
        κ • ∑' j : ℕ, (∑ m ∈ Finset.range (j + 1), kernel q r m * impulse κ φ q r (j - m)) •
          wLp w hw_mem (t - j) := by
    rw [show xLp κ φ q r w hw_mem t = ∑' j : ℕ, impulse κ φ q r j • wLp w hw_mem (t - j) from rfl]
    rw [← (hx_t.hasSum.const_smul (1 - κ * ∑ j, φ j)).tsum_eq,
      ← (hs2'.hasSum.const_smul κ).tsum_eq, ← hs1.tsum_add hs2]
    refine tsum_congr fun j => ?_
    rw [show t + 1 - ((j + 1 : ℕ) : ℤ) = t - ↑j by push_cast; ring,
      impulse, add_smul, smul_smul, smul_smul]
  rw [htail, ← hconv, ← hy_eq, add_comm]

/-- `xLp t` has mean zero in `L²(P)`. -/
theorem xLp_mean_zero (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (hv : 0 < v)
    (hw_mean : ∀ t : ℤ, ∫ ω, w t ω ∂P = 0)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    (t : ℤ) :
    ∫ ω, (xLp κ φ q r w hw_mem t) ω ∂P = 0 := by
  have h1c : MemLp (fun _ : Ω => (1 : ℝ)) 2 P := memLp_const (1 : ℝ)
  let oneLp : Lp ℝ 2 P := h1c.toLp (fun _ => (1 : ℝ))
  have hone : ∀ f : Lp ℝ 2 P, inner ℝ oneLp f = ∫ ω, f ω ∂P := fun f => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1c.coeFn_toLp] with ω hω
    simp [oneLp, hω]
  rw [← hone]
  have hs := summable_impulse_smul_wLp h hr hw_mem hv hw_cov t
  have hcont : Continuous (fun f : Lp ℝ 2 P => inner ℝ oneLp f) :=
    continuous_const.inner continuous_id
  have htsum := hcont.continuousAt.tendsto.comp hs.hasSum.tendsto_sum_nat
  have hsum_zero : (fun n : ℕ => inner ℝ oneLp (∑ j ∈ Finset.range n,
      impulse κ φ q r j • wLp w hw_mem (t - j))) = fun _ => 0 := by
    ext n
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [inner_smul_right, hone]
    have hae : ∀ᵐ ω ∂P, (wLp w hw_mem (t - j)) ω = w (t - j) ω := (hw_mem (t - j)).coeFn_toLp
    rw [integral_congr_ae hae, hw_mean, mul_zero]
  simp only [Function.comp_def] at htsum
  rw [hsum_zero] at htsum
  exact tendsto_nhds_unique htsum tendsto_const_nhds

/-- Autocovariance of the `L²` stationary process `xLp`:
`∫ ω, (xLp t) ω * (xLp (t + k)) ω ∂P = autocov κ φ q r v k`. -/
theorem xLp_autocov (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (hv : 0 < v)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    (t : ℤ) (k : ℕ) :
    ∫ ω, (xLp κ φ q r w hw_mem t) ω * (xLp κ φ q r w hw_mem (t + k)) ω ∂P =
      autocov κ φ q r v k := by
  have hinner : ∫ ω, (xLp κ φ q r w hw_mem t) ω * (xLp κ φ q r w hw_mem (t + k)) ω ∂P =
      inner ℝ (xLp κ φ q r w hw_mem t) (xLp κ φ q r w hw_mem (t + k)) := by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp [RCLike.inner_apply, mul_comm]
  rw [hinner]
  have hs1 := summable_impulse_smul_wLp h hr hw_mem hv hw_cov t
  have hs2 := summable_impulse_smul_wLp h hr hw_mem hv hw_cov (t + k)
  have h1 : inner ℝ (xLp κ φ q r w hw_mem t) (xLp κ φ q r w hw_mem (t + k)) =
      ∑' j : ℕ, impulse κ φ q r j * inner ℝ (wLp w hw_mem (t - j)) (xLp κ φ q r w hw_mem (t + k)) := by
    have hcont : Continuous (fun f : Lp ℝ 2 P => inner ℝ f (xLp κ φ q r w hw_mem (t + k))) :=
      continuous_id.inner continuous_const
    have hlim1 := hcont.continuousAt.tendsto.comp hs1.hasSum.tendsto_sum_nat
    simp only [Function.comp_def, sum_inner, inner_smul_left, conj_trivial] at hlim1
    have hsum_in1 : Summable (fun j : ℕ =>
        impulse κ φ q r j * inner ℝ (wLp w hw_mem (t - j)) (xLp κ φ q r w hw_mem (t + k))) := by
      refine Summable.of_norm_bounded
        ((impulse_nonneg_and_summable h hr).2.2.mul_right
          (Real.sqrt v * ‖xLp κ φ q r w hw_mem (t + k)‖)) fun j => ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |inner ℝ (wLp w hw_mem (t - j)) (xLp κ φ q r w hw_mem (t + k))|
          ≤ ‖wLp w hw_mem (t - j)‖ * ‖xLp κ φ q r w hw_mem (t + k)‖ := abs_real_inner_le_norm _ _
        _ = Real.sqrt v * ‖xLp κ φ q r w hw_mem (t + k)‖ := by rw [norm_wLp hw_mem hv hw_cov]
    exact tendsto_nhds_unique hlim1 hsum_in1.hasSum.tendsto_sum_nat
  have h2 : ∀ j : ℕ, inner ℝ (wLp w hw_mem (t - j)) (xLp κ φ q r w hw_mem (t + k)) =
      impulse κ φ q r (j + k) * v := fun j => by
    have hcont : Continuous (fun f : Lp ℝ 2 P => inner ℝ (wLp w hw_mem (t - j)) f) :=
      continuous_const.inner continuous_id
    have hlim2 := hcont.continuousAt.tendsto.comp hs2.hasSum.tendsto_sum_nat
    simp only [Function.comp_def, inner_sum] at hlim2
    have hterm : ∀ j' : ℕ,
        inner ℝ (wLp w hw_mem (t - j)) (impulse κ φ q r j' • wLp w hw_mem (t + k - j')) =
          if j' = j + k then impulse κ φ q r (j + k) * v else 0 := fun j' => by
      rw [inner_smul_right, inner_wLp hw_mem hw_cov]
      have hiff : t - (j : ℤ) = t + (k : ℤ) - (j' : ℤ) ↔ j' = j + k := by omega
      by_cases hjk : j' = j + k
      · subst hjk
        rw [if_pos (by omega), if_pos rfl, mul_comm]
      · rw [if_neg (mt hiff.1 hjk), if_neg hjk, mul_zero]
    have hlim2a : Tendsto (fun n : ℕ => ∑ j' ∈ Finset.range n,
        if j' = j + k then impulse κ φ q r (j + k) * v else 0) atTop
        (𝓝 (inner ℝ (wLp w hw_mem (t - j)) (xLp κ φ q r w hw_mem (t + k)))) :=
      hlim2.congr fun n => Finset.sum_congr rfl fun j' _ => hterm j'
    have hsum_in2 : Summable (fun j' : ℕ =>
        if j' = j + k then impulse κ φ q r (j + k) * v else 0) :=
      summable_of_ne_finset_zero (s := {j + k}) fun b hb =>
        ite_eq_right_iff.2 fun h => absurd h (Finset.mem_singleton.not.1 hb)
    have hlim2' := tendsto_nhds_unique hlim2a hsum_in2.hasSum.tendsto_sum_nat
    rw [hlim2', tsum_eq_single (j + k) (fun b hb => ite_eq_right_iff.2 fun h => absurd h hb),
      if_pos rfl]
  rw [h1]
  simp_rw [h2]
  unfold autocov
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  ring

/-- Inner product of `yMomLp r₀ t` and `xLp (t + 2) - xLp (t + 1)` equals `grossMarginalProfit`. -/
theorem yMomLp_grossMarginalProfit (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P) (hv : 0 < v)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀ ∧ r₀ < 1) (t : ℤ) :
    ∫ ω, (yMomLp κ φ q r w hw_mem r₀ t) ω *
        ((xLp κ φ q r w hw_mem (t + 2)) ω - (xLp κ φ q r w hw_mem (t + 1)) ω) ∂P =
      grossMarginalProfit κ φ q r v r₀ := by
  have hinner : ∫ ω, (yMomLp κ φ q r w hw_mem r₀ t) ω *
      ((xLp κ φ q r w hw_mem (t + 2)) ω - (xLp κ φ q r w hw_mem (t + 1)) ω) ∂P =
      inner ℝ (yMomLp κ φ q r w hw_mem r₀ t)
        (xLp κ φ q r w hw_mem (t + 2) - xLp κ φ q r w hw_mem (t + 1)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (xLp κ φ q r w hw_mem (t + 2))
      (xLp κ φ q r w hw_mem (t + 1))] with ω hω
    rw [hω, Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hinner]
  have hs := summable_geom_smul_xLp h hr hw_mem hv hw_cov hr₀ t
  have hcont : Continuous (fun f : Lp ℝ 2 P =>
      inner ℝ f (xLp κ φ q r w hw_mem (t + 2) - xLp κ φ q r w hw_mem (t + 1))) :=
    continuous_id.inner continuous_const
  have hlim := hcont.continuousAt.tendsto.comp hs.hasSum.tendsto_sum_nat
  simp only [Function.comp_def, sum_inner, yMomLp] at hlim
  have hterm : ∀ m : ℕ,
      inner ℝ (((1 - r₀) * r₀ ^ m) • xLp κ φ q r w hw_mem (t - m))
        (xLp κ φ q r w hw_mem (t + 2) - xLp κ φ q r w hw_mem (t + 1)) =
      (1 - r₀) * (r₀ ^ m * (autocov κ φ q r v (m + 2) - autocov κ φ q r v (m + 1))) := fun m => by
    rw [inner_smul_left, conj_trivial, inner_sub_right]
    have hcov1 : inner ℝ (xLp κ φ q r w hw_mem (t - m)) (xLp κ φ q r w hw_mem (t + 2)) =
        autocov κ φ q r v (m + 2) := by
      have h2 := xLp_autocov h hr hw_mem hv hw_cov (t - m) (m + 2)
      have heq : t - (m : ℤ) + ((m + 2 : ℕ) : ℤ) = t + 2 := by push_cast; ring
      rw [heq] at h2
      rw [← h2, L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp [RCLike.inner_apply, conj_trivial, mul_comm]
    have hcov2 : inner ℝ (xLp κ φ q r w hw_mem (t - m)) (xLp κ φ q r w hw_mem (t + 1)) =
        autocov κ φ q r v (m + 1) := by
      have h1 := xLp_autocov h hr hw_mem hv hw_cov (t - m) (m + 1)
      have heq : t - (m : ℤ) + ((m + 1 : ℕ) : ℤ) = t + 1 := by push_cast; ring
      rw [heq] at h1
      rw [← h1, L2.inner_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hcov1, hcov2]
    ring
  have hsum_gm : Summable (fun m : ℕ =>
      (1 - r₀) * (r₀ ^ m * (autocov κ φ q r v (m + 2) - autocov κ φ q r v (m + 1)))) := by
    have hbd : ∀ m : ℕ, ‖(1 - r₀) * (r₀ ^ m * (autocov κ φ q r v (m + 2) - autocov κ φ q r v (m + 1)))‖ ≤
        (1 - r₀) * r₀ ^ m * ((∑' j : ℕ, |impulse κ φ q r j|) * Real.sqrt v *
          ‖xLp κ φ q r w hw_mem (t + 2) - xLp κ φ q r w hw_mem (t + 1)‖) := fun m => by
      rw [← hterm m, inner_smul_left, conj_trivial, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (by linarith [hr₀.2]) (pow_nonneg hr₀.1 m))]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith [hr₀.2]) (pow_nonneg hr₀.1 m))
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_xLp_le h hr hw_mem hv hw_cov (t - m)) (norm_nonneg _))
    exact Summable.of_norm_bounded
      (((summable_geometric_of_lt_one hr₀.1 hr₀.2).mul_left (1 - r₀)).mul_right _) hbd
  have hlim' := tendsto_nhds_unique (hlim.congr fun n => Finset.sum_congr rfl fun m _ => hterm m)
    hsum_gm.hasSum.tendsto_sum_nat
  unfold yMomLp grossMarginalProfit
  rw [hlim', tsum_mul_left]

/-- **Proposition `bridge_prop_empty` (i), full `L²` stationary-process + martingale statement**:
Under `Stab`, uncorrelated mean-zero `L²` shocks `w : ℤ → Ω → ℝ` with variance `v ∈ (0, ∞)`, and
a martingale fundamental increment `ΔpStar` (`P[ΔpStar | m] =ᵐ[P] 0` with `y^\circ_t` `m`-strongly
measurable), the `L²` stationary solution `xLp` satisfies:
1. Its gross marginal profit for any momentum rule `yMomLp r₀ t` (`r₀ ∈ [0, 1)`) is `≤ 0`.
2. It equals `0` iff `xLp` is uncorrelated over time (`∫ (xLp t) * (xLp (t + k)) ∂P = 0` for all
   `k ≥ 1`), equivalently `impulse κ φ q r t' = 0` for all `t' ≥ 1`. -/
theorem prop_empty_i_L2 {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ} {φ : J → ℝ} {q r : I → ℝ} {v r₀ : ℝ}
    (h : Stab κ φ q) (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    (hv : 0 < v) (hr₀ : 0 ≤ r₀ ∧ r₀ < 1)
    {w : ℤ → Ω → ℝ} (hw_mem : ∀ t : ℤ, MemLp (w t) 2 P)
    (hw_cov : ∀ t₁ t₂ : ℤ, ∫ ω, w t₁ ω * w t₂ ω ∂P = if t₁ = t₂ then v else 0)
    (t : ℤ) {ΔpStar : Ω → ℝ}
    (hs_meas : StronglyMeasurable[m] (fun ω => (yMomLp κ φ q r w hw_mem r₀ t) ω))
    (hΔ_int : Integrable ΔpStar P)
    (hprod_int : Integrable (fun ω => (yMomLp κ φ q r w hw_mem r₀ t) ω * ΔpStar ω) P)
    (hmart : P[ΔpStar | m] =ᵐ[P] 0) :
    let gmp := ∫ ω, (yMomLp κ φ q r w hw_mem r₀ t) ω *
      (ΔpStar ω + ((xLp κ φ q r w hw_mem (t + 2)) ω - (xLp κ φ q r w hw_mem (t + 1)) ω)) ∂P
    gmp ≤ 0 ∧
      (gmp = 0 ↔ ∀ k : ℕ, 1 ≤ k →
        ∫ ω, (xLp κ φ q r w hw_mem t) ω * (xLp κ φ q r w hw_mem (t + k)) ω ∂P = 0) ∧
      ((∀ k : ℕ, 1 ≤ k →
        ∫ ω, (xLp κ φ q r w hw_mem t) ω * (xLp κ φ q r w hw_mem (t + k)) ω ∂P = 0) ↔
        ∀ t' : ℕ, 1 ≤ t' → impulse κ φ q r t' = 0) := by
  have hΔx_int : Integrable (fun ω => (yMomLp κ φ q r w hw_mem r₀ t) ω *
      ((xLp κ φ q r w hw_mem (t + 2)) ω - (xLp κ φ q r w hw_mem (t + 1)) ω)) P := by
    have hint := (Lp.memLp (yMomLp κ φ q r w hw_mem r₀ t)).integrable_mul
      (Lp.memLp (xLp κ φ q r w hw_mem (t + 2) - xLp κ φ q r w hw_mem (t + 1)))
    refine hint.congr ?_
    filter_upwards [Lp.coeFn_sub (xLp κ φ q r w hw_mem (t + 2))
      (xLp κ φ q r w hw_mem (t + 1))] with ω hω
    rw [Pi.mul_apply, hω, Pi.sub_apply]
  have hgmp_eq :
      ∫ ω, (yMomLp κ φ q r w hw_mem r₀ t) ω *
        (ΔpStar ω + ((xLp κ φ q r w hw_mem (t + 2)) ω - (xLp κ φ q r w hw_mem (t + 1)) ω)) ∂P =
      grossMarginalProfit κ φ q r v r₀ := by
    rw [martingale_price_change_eq hm hs_meas hΔ_int hprod_int hΔx_int hmart]
    exact yMomLp_grossMarginalProfit h hr hw_mem hv hw_cov hr₀ t
  have hpe := V77BridgeEmpty.prop_empty_i h hr hv hr₀
  have hcov_eq : ∀ k : ℕ,
      ∫ ω, (xLp κ φ q r w hw_mem t) ω * (xLp κ φ q r w hw_mem (t + k)) ω ∂P =
        autocov κ φ q r v k := fun k =>
    xLp_autocov h hr hw_mem hv hw_cov t k
  rw [hgmp_eq]
  simp_rw [hcov_eq]
  exact hpe

end Process

end L2Stationary

/-! ## 3. `S-bridge_prop_empty` (ii) with martingale fundamental increment -/

section PartIIMartingale

variable {J : Type*} [Fintype J]

/-- **Proposition `bridge_prop_empty` (ii), from rest with martingale fundamental increment**:
Extends `V77BridgeEmpty.prop_empty_ii_from_rest` by restoring the martingale fundamental increment
`ΔpStar` (`P[ΔpStar | m] =ᵐ[P] 0` for a sub-σ-algebra `m ≤ m₀` making `y^\circ_t` measurable). -/
theorem prop_empty_ii_from_rest_martingale {κ wbar r₀ : ℝ} {φ d : J → ℝ}
    (h : Stab κ φ (Empty.elim : Empty → ℝ)) (hd : ∀ j, 0 ≤ d j)
    (hr₀ : 0 ≤ r₀ ∧ r₀ < 1) (hwbar : 0 ≤ wbar)
    (t : ℕ) (μ : Fin (t + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hsym : ∀ i, IsSymmetric (μ i))
    (hbd : ∀ i, ∀ᵐ w ∂(μ i), |w| ≤ wbar)
    (μ_next : Measure ℝ) [IsProbabilityMeasure μ_next]
    (hnext_int : Integrable id μ_next) (hnext_zero : ∫ w, w ∂μ_next = 0)
    {m : MeasurableSpace ((Fin (t + 1) → ℝ) × ℝ)}
    (hm : m ≤ Prod.instMeasurableSpace)
    {ΔpStar : (Fin (t + 1) → ℝ) × ℝ → ℝ}
    (hs_meas : StronglyMeasurable[m]
      (fun p : (Fin (t + 1) → ℝ) × ℝ => pathY κ φ d r₀ t (fun i => p.1 i.castSucc)))
    (hΔ_int : Integrable ΔpStar ((Measure.pi μ).prod μ_next))
    (hprod_int : Integrable (fun p : (Fin (t + 1) → ℝ) × ℝ =>
      pathY κ φ d r₀ t (fun i => p.1 i.castSucc) * ΔpStar p) ((Measure.pi μ).prod μ_next))
    (hΔx_int : Integrable (fun p : (Fin (t + 1) → ℝ) × ℝ =>
      pathY κ φ d r₀ t (fun i => p.1 i.castSucc) *
        (driftMap κ φ d (pathX κ φ d (t + 1) p.1) + κ * p.2)) ((Measure.pi μ).prod μ_next))
    (hmart : ((Measure.pi μ).prod μ_next)[ΔpStar | m] =ᵐ[(Measure.pi μ).prod μ_next] 0) :
    ∫ p : (Fin (t + 1) → ℝ) × ℝ,
      pathY κ φ d r₀ t (fun i => p.1 i.castSucc) *
        (ΔpStar p + (driftMap κ φ d (pathX κ φ d (t + 1) p.1) + κ * p.2))
      ∂((Measure.pi μ).prod μ_next) ≤ 0 := by
  exact (martingale_price_change_eq (m := m) (P := (Measure.pi μ).prod μ_next) hm
    (s := fun p : (Fin (t + 1) → ℝ) × ℝ => pathY κ φ d r₀ t (fun i => p.1 i.castSucc))
    (Δx := fun p : (Fin (t + 1) → ℝ) × ℝ => driftMap κ φ d (pathX κ φ d (t + 1) p.1) + κ * p.2)
    hs_meas hΔ_int hprod_int hΔx_int hmart).trans_le
    (prop_empty_ii_from_rest h hd hr₀ hwbar t μ hsym hbd μ_next hnext_int hnext_zero)

/-- **Proposition `bridge_prop_empty` (ii), stationary law with martingale fundamental increment**:
Extends `V77BridgeEmpty.prop_empty_ii_stationary` by restoring the martingale fundamental increment
`ΔpStar`. -/
theorem prop_empty_ii_stationary_martingale {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {κ : ℝ} {φ d : J → ℝ}
    (h : Stab κ φ (Empty.elim : Empty → ℝ)) (hd : ∀ j, 0 ≤ d j)
    (hμ₁ : IsSymmetric μ₁) (hμ₁_int : Integrable id μ₁)
    (hμ₂_int : Integrable id μ₂) (hμ₂_zero : ∫ w, w ∂μ₂ = 0)
    {s x : Ω → ℝ} (hsx : ∀ ω, 0 ≤ s ω * x ω)
    (hint : Integrable (fun q : Ω × (ℝ × ℝ) =>
      s q.1 * (driftMap κ φ d (restMap κ φ d (x q.1) + κ * q.2.1) + κ * q.2.2))
      (ν.prod (μ₁.prod μ₂)))
    {m : MeasurableSpace (Ω × (ℝ × ℝ))}
    (hm : m ≤ Prod.instMeasurableSpace)
    {ΔpStar : Ω × (ℝ × ℝ) → ℝ}
    (hs_meas : StronglyMeasurable[m] (fun q : Ω × (ℝ × ℝ) => s q.1))
    (hΔ_int : Integrable ΔpStar (ν.prod (μ₁.prod μ₂)))
    (hprod_int : Integrable (fun q : Ω × (ℝ × ℝ) => s q.1 * ΔpStar q) (ν.prod (μ₁.prod μ₂)))
    (hmart : (ν.prod (μ₁.prod μ₂))[ΔpStar | m] =ᵐ[ν.prod (μ₁.prod μ₂)] 0) :
    ∫ q : Ω × (ℝ × ℝ),
      s q.1 * (ΔpStar q + (driftMap κ φ d (restMap κ φ d (x q.1) + κ * q.2.1) + κ * q.2.2))
      ∂(ν.prod (μ₁.prod μ₂)) ≤ 0 := by
  exact (martingale_price_change_eq (m := m) (P := ν.prod (μ₁.prod μ₂)) hm
    (s := fun q : Ω × (ℝ × ℝ) => s q.1)
    (Δx := fun q : Ω × (ℝ × ℝ) => driftMap κ φ d (restMap κ φ d (x q.1) + κ * q.2.1) + κ * q.2.2)
    hs_meas hΔ_int hprod_int hint hmart).trans_le
    (prop_empty_ii_stationary h hd hμ₁ hμ₁_int hμ₂_int hμ₂_zero hsx hint)

end PartIIMartingale

/-! ## 4. `S-bridge_prop_trade` (iii): Cross-referenced locking equivalence & optimal netted bound -/

section TradeIII

open V77BangBang V77BillingUnits

/-- **`S-bridge_prop_trade` (iii), certified bounds with Theorem B(iii) locking equivalence**:
Cross-references `V77Three.B_iii` for `(∀ k ∈ K, Locked k (netFee P u0 τ k.s)) ↔ gbar / p ≤ τ`
where `p = pAtom P u0 ∈ (0, 1)`, and combines it with `V77BridgeGaps.trade_iii_cert`. -/
theorem prop_trade_iii_cert_locked {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {u0 : Ω → ℝ} (hm : Measurable u0) (hu : Integrable u0 P)
    (hp0 : 0 < pAtom P u0) (hp1 : pAtom P u0 < 1)
    {J : Type*} [Fintype J] {φ : J → ℝ} (hφ : ∀ j, 0 < φ j)
    {Φp wbar β gbar : ℝ} (hΦ : Φp < ∑ j, φ j) (hpos : 0 < ∑ j, φ j)
    (hβ : 0 < β) (hg : 0 < gbar)
    {K : Set (Twin P)} (hK : SpreadClass P u0 gbar K) :
    (∀ τ : ℝ, 0 ≤ τ →
      ((∀ k ∈ K, Locked k (netFee P u0 τ k.s)) ↔ gbar / pAtom P u0 ≤ τ)) ∧
    (gbar < gbar / pAtom P u0) ∧
    (∀ τ : ℝ, gbar ≤ τ →
      certBound φ wbar Φp β gbar ≤ certBound φ wbar Φp β τ) ∧
    (∀ τ : ℝ, 0 ≤ τ → (∀ k ∈ K, Locked k (netFee P u0 τ k.s)) →
      certBound φ wbar Φp β (gbar / pAtom P u0) ≤ certBound φ wbar Φp β τ) ∧
    certBound φ wbar Φp β (gbar / pAtom P u0) =
      (wbar + (∑ j, φ j) * gbar / (pAtom P u0 * β)) / (∑ j, φ j - Φp) ∧
    certBound φ wbar Φp β gbar < certBound φ wbar Φp β (gbar / pAtom P u0) := by
  have hB := (V77Three.B_iii (μ := P) hg).1 u0 hm hu hp0 K hK
  have hcert := V77BridgeGaps.trade_iii_cert (wbar := wbar) hφ hΦ hpos hβ hg hp0 hp1
  refine ⟨hB, hcert.2.1, hcert.2.2.1, fun τ hτ hlock => ?_, hcert.2.2.2.2.1, hcert.2.2.2.2.2⟩
  exact hcert.2.2.2.1 τ ((hB τ hτ).1 hlock)

/-- **`S-bridge_prop_trade` (iii), optimal netted arbitrage response vs. separate billing**:
If each arbitrage unit `j` is netted with independent symmetric flow `μ` having atom `p = (μ {0}).toReal > 0`
and chooses its trade `-α j x` (for `x ≥ 0`) to maximize
`β j * x * v - (β j / (2 * φ j)) * v² - symmCharge μ τ v` at any rate `τ ≥ gbar / p`,
and feedback units do not pay, then every upper bound `u` on the worst-case `|x_t|` satisfies
`Dbar φ (fun j => gbar / β j) q (fun _ => 0) wbar ≤ u`. -/
theorem prop_trade_iii_optimal_sup_ge {J I : Type*} [Fintype J] [Fintype I]
    {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} {β : J → ℝ} {gbar wbar u τ p : ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : μ.map Neg.neg = μ) (hint : Integrable (fun x : ℝ => |x|) μ)
    (hp0 : 0 < p) (hp : (μ {0}).toReal = p)
    (h : Stab κ φ q) (hβ : ∀ j, 0 < β j) (hg : 0 ≤ gbar) (hw : 0 < wbar)
    (hτ_lock : gbar / p ≤ τ)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {α : J → ℝ → ℝ}
    (hopt : ∀ j x, 0 ≤ x → ∀ v : ℝ,
      β j * x * v - (β j / (2 * φ j)) * v ^ 2 - symmCharge μ τ v ≤
        β j * x * (-α j x) - (β j / (2 * φ j)) * (-α j x) ^ 2 - symmCharge μ τ (-α j x))
    (hu : ∀ (T t : ℕ),
      |(pathAlt κ α q r (fun _ => wbar)
        (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) (fun _ => wbar) rest T) t).1| ≤ u) :
    Dbar φ (fun j => gbar / β j) q (fun _ => 0) wbar ≤ u := by
  have hτ0 : 0 ≤ τ := (div_nonneg hg hp0.le).trans hτ_lock
  have hpg : gbar ≤ p * τ := (div_le_iff₀ hp0).1 hτ_lock |>.trans_eq (mul_comm τ p)
  have hincr : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ →
      gbar * (u₂ - u₁) ≤ symmCharge μ τ u₂ - symmCharge μ τ u₁ := fun u₁ u₂ hu₁ hu₂ => by
    have h1 := symmCharge_incr hsym hint hτ0 hp hu₁ hu₂
    have h2 : gbar * (u₂ - u₁) ≤ p * τ * (u₂ - u₁) :=
      mul_le_mul_of_nonneg_right hpg (sub_nonneg.2 hu₂)
    exact h2.trans h1
  have hα : ∀ j x, 0 ≤ x → -φ j * max (x - gbar / β j) 0 ≤ α j x := fun j x hx => by
    have hb : 0 < β j / φ j := div_pos (hβ j) (h.hφ j)
    have hmax : ∀ v : ℝ,
        β j * x * v - (β j / φ j) / 2 * v ^ 2 - symmCharge μ τ v ≤
          β j * x * (-α j x) - (β j / φ j) / 2 * (-α j x) ^ 2 - symmCharge μ τ (-α j x) := by
      intro v
      have hdiv : (β j / φ j) / 2 = β j / (2 * φ j) := by ring
      simpa only [hdiv] using hopt j x hx v
    have hle := (opt_trade_le_soft (hβ j) hb hg hx (symmCharge_zero μ τ)
      (symmCharge_even hsym τ) hincr hmax).2
    have hdiv2 : β j / (β j / φ j) = φ j := by field_simp [(hβ j).ne', (h.hφ j).ne']
    rw [hdiv2] at hle
    linarith
  exact trade_iii_sup_ge h hβ hg hw hr hα hu

/-- **`S-bridge_prop_trade` (iii), unified statement**:
Combines `prop_trade_iii_cert_locked` (Theorem B(iii) locking equivalence + certified bounds) and
`prop_trade_iii_optimal_sup_ge` (worst-case `Dbar` lower bound under netted optimal arbitrage). -/
theorem prop_trade_iii {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {u0 : Ω → ℝ} (hm : Measurable u0) (hu : Integrable u0 P)
    (hp0 : 0 < pAtom P u0) (hp1 : pAtom P u0 < 1)
    {J I : Type*} [Fintype J] [Fintype I]
    {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} {β : J → ℝ} {Φp wbar βmin gbar : ℝ}
    (h : Stab κ φ q) (hβ : ∀ j, 0 < β j)
    (hΦ : Φp < ∑ j, φ j) (hpos : 0 < ∑ j, φ j) (hβmin : 0 < βmin)
    (hg : 0 < gbar) (hw : 0 < wbar)
    {K : Set (Twin P)} (hK : SpreadClass P u0 gbar K)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : μ.map Neg.neg = μ) (hint : Integrable (fun x : ℝ => |x|) μ)
    (hp_eq : (μ {0}).toReal = pAtom P u0) :
    ((∀ τ : ℝ, 0 ≤ τ →
      ((∀ k ∈ K, Locked k (netFee P u0 τ k.s)) ↔ gbar / pAtom P u0 ≤ τ)) ∧
    (gbar < gbar / pAtom P u0) ∧
    (∀ τ : ℝ, gbar ≤ τ →
      certBound φ wbar Φp βmin gbar ≤ certBound φ wbar Φp βmin τ) ∧
    (∀ τ : ℝ, 0 ≤ τ → (∀ k ∈ K, Locked k (netFee P u0 τ k.s)) →
      certBound φ wbar Φp βmin (gbar / pAtom P u0) ≤ certBound φ wbar Φp βmin τ) ∧
    certBound φ wbar Φp βmin (gbar / pAtom P u0) =
      (wbar + (∑ j, φ j) * gbar / (pAtom P u0 * βmin)) / (∑ j, φ j - Φp) ∧
    certBound φ wbar Φp βmin gbar < certBound φ wbar Φp βmin (gbar / pAtom P u0)) ∧
    (∀ {τ u : ℝ} {r : I → ℝ} {α : J → ℝ → ℝ},
      0 ≤ τ → (∀ k ∈ K, Locked k (netFee P u0 τ k.s)) →
      (∀ i, 0 ≤ r i ∧ r i < 1) →
      (∀ j x, 0 ≤ x → ∀ v : ℝ,
        β j * x * v - (β j / (2 * φ j)) * v ^ 2 - symmCharge μ τ v ≤
          β j * x * (-α j x) - (β j / (2 * φ j)) * (-α j x) ^ 2 - symmCharge μ τ (-α j x)) →
      (∀ (T t : ℕ),
        |(pathAlt κ α q r (fun _ => wbar)
          (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) (fun _ => wbar) rest T) t).1| ≤ u) →
      Dbar φ (fun j => gbar / β j) q (fun _ => 0) wbar ≤ u) := by
  refine ⟨prop_trade_iii_cert_locked hm hu hp0 hp1 h.hφ hΦ hpos hβmin hg hK, ?_⟩
  intro τ u r α hτ0 hlock hr hopt hu_bd
  have hτ_lock : gbar / pAtom P u0 ≤ τ :=
    ((V77Three.B_iii (μ := P) hg).1 u0 hm hu hp0 K hK τ hτ0).1 hlock
  exact prop_trade_iii_optimal_sup_ge hsym hint hp0 hp_eq h hβ hg.le hw hτ_lock hr hopt hu_bd

end TradeIII

end V77BridgeEmptyFull

#print axioms V77BridgeEmptyFull.martingale_fund_orthog
#print axioms V77BridgeEmptyFull.martingale_price_change_eq
#print axioms V77BridgeEmptyFull.yMomLp_recur
#print axioms V77BridgeEmptyFull.yLp_recur
#print axioms V77BridgeEmptyFull.xLp_recur
#print axioms V77BridgeEmptyFull.xLp_mean_zero
#print axioms V77BridgeEmptyFull.xLp_autocov
#print axioms V77BridgeEmptyFull.yMomLp_grossMarginalProfit
#print axioms V77BridgeEmptyFull.prop_empty_i_L2
#print axioms V77BridgeEmptyFull.prop_empty_ii_from_rest_martingale
#print axioms V77BridgeEmptyFull.prop_empty_ii_stationary_martingale
#print axioms V77BridgeEmptyFull.prop_trade_iii_cert_locked
#print axioms V77BridgeEmptyFull.prop_trade_iii_optimal_sup_ge
#print axioms V77BridgeEmptyFull.prop_trade_iii

