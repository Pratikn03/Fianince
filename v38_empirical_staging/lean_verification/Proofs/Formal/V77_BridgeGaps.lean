import Mathlib
import Proofs.Formal.V77_KinkBound

/-!
# Remaining deterministic gaps in `bridge_sec`

This file reuses the definitions and lemmas of `Proofs.Formal.V77_KinkBound` (`V77KinkBound`) to
formalize the three remaining deterministic gaps in `S-bridge_sec`:

* `S-bridge_eq_D0` (impulse-response identity):
  - `D0_eq_kappa`: `D0 φ q wbar = wbar * (κ / (1 - a - κ * Φ))` with `a = 1 - κ * φ`.
  - `impulsePath`, `impulseH`, `impulseY`: no-fee response from rest to a unit shock at `t = 0`
    (`w 0 = 1`, `w n = 0` for `n ≥ 1`), with `h_t = x_{t+1}` and `y_{i,t} = (path ... t).2 i`.
  - `impulseH_zero`, `impulseY_eq_sum`, `impulseH_succ`: `h_0 = κ`,
    `y_{i,t+1} = ∑ m ∈ range (t+1), (1 - r i) * r i ^ m * h_{t-m}`, and
    `h_{t+1} = a * h_t + κ * ∑ m ∈ range (t+1), k_m * h_{t-m}`.
  - `impulse_nonneg`, `impulse_conservation`, `impulseH_summable`, `impulseH_tsum`:
    exact finite-horizon conservation identity, nonnegativity, summability, and
    `∑' t, h_t = κ / (1 - a - κ * Φ) = 1 / (φ - Φ)`.
  - `bridge_eq_D0_impulse`: `wbar * ∑' t, h_t = D0 φ q wbar` and
    `D0 φ q wbar = wbar * (κ / (1 - a - κ * Φ))`.
  - `noFee_eq_conv`, `noFee_abs_le_D0`: exact linear superposition
    `x_{n+1} = ∑ t ∈ range (n+1), h_t * w_{n-t}` and the resulting bound `|x_{n+1}| ≤ D0`.
* `S-bridge_thm_exact` (pooled signals):
  - `poolSig`, `stepPooled`, `pathPooled`, `restPooled`, `resetSetPooled`, `worstSetPooled`.
  - `box_forever_pooled`, `exact_i_upper_pooled`, `exact_ii_upper_pooled`: upper bounds with
    time-varying memory rates `r : ℕ → K → ℝ` in `[0, 1)`.
  - `stepPooled_mono`, `pathPooled_mono`, `limit_from_const_pooled`: monotonicity and convergence
    from constant states under constant rates `r : K → ℝ`.
  - `exact_ii_limit_pooled`, `exact_ii_pooled`: `IsLUB (resetSetPooled ...) (Dreset ...)`.
  - `exact_i_pooled`: `IsLUB (worstSetPooled ...) (Dbar ...)`.
  - `exact_iii_sup_pooled`: survival iff `∑ j, φ j * min (d j) (D0 ...) ≤ ∑ i, q i * min (e i) (D0 ...)`
    for the supremum `sSup (worstSetPooled ...)`.
* `S-bridge_prop_trade` (iii):
  - `certBound`, `trade_iii_cert`: netted rate bound `τ ≥ gbar / p`, least certified bounds
    `(wbar + φ * gbar / β) * S⁺` (separate) and `(wbar + φ * gbar / (p * β)) * S⁺` (netted), and
    their strict gap for `p ∈ (0, 1)`.
  - `symm_charge_incr`, `symm_charge_even`, `symm_charge_zero`: for any symmetric probability
    measure `μ` on `ℝ` with `μ {0} = p` and integrable `id`, the expected netted charge
    `c(v) = τ * ∫ x, |v + x| ∂μ - τ * ∫ x, |x| ∂μ` is even, vanishes at `0`, and satisfies
    `p * τ * (v₂ - v₁) ≤ c(v₂) - c(v₁)` for `0 ≤ v₁ ≤ v₂`.
  - `opt_trade_le_soft`: any maximizer `v*` of `β * z * v - (b / 2) * v² - c(v)` for a charge `c`
    that is even, `c(0) = 0`, and has incremental slope `≥ gbar` on `[0, ∞)` satisfies
    `0 ≤ v* ≤ (β / b) * max (z - gbar / β) 0` for `z ≥ 0` (and symmetric bound for `z ≤ 0`).
  - `stepAlt`, `pathAlt`, `trade_iii_path_ge`, `trade_iii_sup_ge`: path comparison under `w ≡ wbar`
    and the resulting `Dbar` lower bound whenever arbitrage units' flows do not exceed their
    separate-billing flows at rate `gbar` and feedback units do not pay.

Differences from print.
* For `S-bridge_eq_D0`: the printed remark says "This is known; it is also the case `τ = 0` of
  Theorem `bridge_thm_exact`." We prove both the algebraic identity with `a = 1 - κ * φ` and the
  full infinite-series impulse-response sum `∑' t, h_t = κ / (1 - a - κ * Φ)` together with the
  exact discrete convolution representation from rest.
* For `S-bridge_thm_exact` (pooled signals): each unit `i : I` pools a fixed convex combination
  `∑ k, c i k * y k` of finitely many exponential averages `y k` with rates `r k ∈ [0, 1)`.
  As in `V77_KinkBound`, suprema are stated as `IsLUB` for constant rates; upper bounds also allow
  time-varying rates `r : ℕ → K → ℝ`. That a supremum need not be attained is not proved.
* For `S-bridge_prop_trade` (iii):
  - The dormant-strategy locking equivalence `τ ≥ gbar / p` is cited in the text from
    `M-thm:B` (iii), which is outside `bridge_sec` and not re-proved here.
  - We prove the expected-charge slope bound for any symmetric probability measure `μ` on `ℝ` with
    `μ {0} = p` and integrable `id` directly via the exact difference identity
    `|v + h + x| + |v + h - x| = 2 * max (v + h) |x|`, avoiding differentiation of the integral;
    for the path comparison we compare against separate billing at `gbar` under the deterministic
    worst-case shock `w ≡ wbar` for any arbitrage response bounded in magnitude by
    `φ j * max (x - gbar / β j) 0` (which covers the optimal netted trade via `opt_trade_le_soft`
    and `symm_charge_incr`).
-/

open Finset Filter Topology MeasureTheory
open V77KinkBound

namespace V77BridgeGaps

/-! ## 1. `bridge_eq_D0`: Impulse-response identity -/

section impulse

variable {J I : Type*} [Fintype J] [Fintype I]

/-- Algebraic form of `bridge_eq_D0`: `D_0 = w̄ * κ / (1 - a - κ Φ)` where `a = 1 - κ φ`. -/
theorem D0_eq_kappa {κ : ℝ} (hκ : 0 < κ) (φ : J → ℝ) (q : I → ℝ) (wbar : ℝ) :
    D0 φ q wbar = wbar * (κ / (1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i)) := by
  unfold D0
  have hd : 1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i = κ * (∑ j, φ j - ∑ i, q i) := by ring
  rw [hd]
  field_simp [hκ.ne']

/-- The no-fee path from rest driven by a unit impulse at date `0` (`w 0 = 1`, `w n = 0` for
`n ≥ 1`). -/
noncomputable def impulsePath (κ : ℝ) (φ : J → ℝ) (q : I → ℝ) (r : I → ℝ) :
    ℕ → ℝ × (I → ℝ) :=
  path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) (fun n => if n = 0 then 1 else 0) rest

/-- The impulse response `h_t = x_{t+1}` (so `h_0 = κ`). -/
noncomputable def impulseH (κ : ℝ) (φ : J → ℝ) (q : I → ℝ) (r : I → ℝ) (t : ℕ) : ℝ :=
  (impulsePath κ φ q r (t + 1)).1

/-- The feedback average along the impulse response path. -/
noncomputable def impulseY (κ : ℝ) (φ : J → ℝ) (q : I → ℝ) (r : I → ℝ) (t : ℕ) (i : I) : ℝ :=
  (impulsePath κ φ q r t).2 i

theorem impulseY_zero (κ : ℝ) (φ : J → ℝ) (q : I → ℝ) (r : I → ℝ) (i : I) :
    impulseY κ φ q r 0 i = 0 := rfl

theorem impulseY_succ (κ : ℝ) (φ : J → ℝ) (q : I → ℝ) (r : I → ℝ) (t : ℕ) (i : I) :
    impulseY κ φ q r (t + 1) i = r i * impulseY κ φ q r t i + (1 - r i) * impulseH κ φ q r t := by
  simp [impulseY, impulseH, impulsePath, path, step]

/-- `h_0 = κ`. -/
theorem impulseH_zero (κ : ℝ) (φ : J → ℝ) (q : I → ℝ) (r : I → ℝ) :
    impulseH κ φ q r 0 = κ := by
  simp [impulseH, impulsePath, path, step, stepX_noFee, rest]

/-- One-step state recurrence for `h_t`: `h_{t+1} = a h_t + κ ∑_i q_i y_{i,t+1}`. -/
theorem impulseH_step (κ : ℝ) (φ : J → ℝ) (q : I → ℝ) (r : I → ℝ) (t : ℕ) :
    impulseH κ φ q r (t + 1) =
      (1 - κ * ∑ j, φ j) * impulseH κ φ q r t +
        κ * ∑ i, q i * impulseY κ φ q r (t + 1) i := by
  simp [impulseH, impulseY, impulsePath, path, step, stepX_noFee]
  ring

/-- `y_{i,t+1} = ∑_{m=0}^{t} (1 - r_i) r_i^m h_{t-m}`. -/
theorem impulseY_eq_sum (κ : ℝ) (φ : J → ℝ) (q : I → ℝ) (r : I → ℝ) (t : ℕ) (i : I) :
    impulseY κ φ q r (t + 1) i =
      ∑ m ∈ range (t + 1), (1 - r i) * r i ^ m * impulseH κ φ q r (t - m) := by
  induction t with
  | zero => simp [impulseY_succ, impulseY_zero]
  | succ t ih =>
    rw [impulseY_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    have hshift :
        r i * ∑ m ∈ range (t + 1), (1 - r i) * r i ^ m * impulseH κ φ q r (t - m) =
          ∑ m ∈ range (t + 1), (1 - r i) * r i ^ (m + 1) * impulseH κ φ q r (t + 1 - (m + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ, Nat.succ_sub_succ]
      ring
    rw [hshift]
    simp only [pow_zero, mul_one, Nat.sub_zero]

/-- The impulse-response recurrence from the proof of `bridge_prop_empty` (i):
`h_{t+1} = a h_t + κ ∑_{m=0}^t k_m h_{t-m}` where `k_m = ∑_i q_i (1 - r_i) r_i^m`. -/
theorem impulseH_succ (κ : ℝ) (φ : J → ℝ) (q : I → ℝ) (r : I → ℝ) (t : ℕ) :
    impulseH κ φ q r (t + 1) =
      (1 - κ * ∑ j, φ j) * impulseH κ φ q r t +
        κ * ∑ m ∈ range (t + 1),
          (∑ i, q i * (1 - r i) * r i ^ m) * impulseH κ φ q r (t - m) := by
  rw [impulseH_step]
  congr 2
  simp_rw [impulseY_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Nonnegativity of `h_t` and `y_{i,t}`. -/
theorem impulse_nonneg {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} (h : Stab κ φ q)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    ∀ t, 0 ≤ impulseH κ φ q r t ∧ ∀ i, 0 ≤ impulseY κ φ q r t i := by
  intro t
  induction t with
  | zero =>
    refine ⟨by rw [impulseH_zero]; exact h.hκ.le, fun i => by simp [impulseY_zero]⟩
  | succ t ih =>
    have hy : ∀ i, 0 ≤ impulseY κ φ q r (t + 1) i := fun i => by
      rw [impulseY_succ]
      have h1 : 0 ≤ 1 - r i := by linarith [(hr i).2]
      exact add_nonneg (mul_nonneg (hr i).1 (ih.2 i)) (mul_nonneg h1 ih.1)
    have hh : 0 ≤ impulseH κ φ q r (t + 1) := by
      rw [impulseH_step]
      have hs : 0 ≤ ∑ i, q i * impulseY κ φ q r (t + 1) i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (h.hq i).le (hy i)
      exact add_nonneg (mul_nonneg h.ha ih.1) (mul_nonneg h.hκ.le hs)
    exact ⟨hh, hy⟩

/-- Exact finite-horizon conservation identity:
`(1 - a - κ Φ) ∑_{t=0}^{N-1} h_t + h_N + κ ∑_i (q_i r_i / (1 - r_i)) y_{i,N} = κ`. -/
theorem impulse_conservation (κ : ℝ) (φ : J → ℝ) (q : I → ℝ)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (N : ℕ) :
    (1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i) * ∑ t ∈ range N, impulseH κ φ q r t +
      impulseH κ φ q r N +
      κ * ∑ i, q i * (r i / (1 - r i)) * impulseY κ φ q r N i = κ := by
  induction N with
  | zero => simp [impulseH_zero, impulseY_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep := impulseH_step κ φ q r N
    have hydiff : ∀ i, q i * (r i / (1 - r i)) * (impulseY κ φ q r (N + 1) i - impulseY κ φ q r N i) =
        q i * (impulseH κ φ q r N - impulseY κ φ q r (N + 1) i) := fun i => by
      have hne : 1 - r i ≠ 0 := by linarith [(hr i).2]
      have hrec := impulseY_succ κ φ q r N i
      rw [hrec]
      field_simp [hne]
      ring
    have hsumdiff :
        κ * ∑ i, q i * (r i / (1 - r i)) * impulseY κ φ q r (N + 1) i -
          κ * ∑ i, q i * (r i / (1 - r i)) * impulseY κ φ q r N i =
        κ * (∑ i, q i) * impulseH κ φ q r N -
          κ * ∑ i, q i * impulseY κ φ q r (N + 1) i := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have : ∑ i, (q i * (r i / (1 - r i)) * impulseY κ φ q r (N + 1) i -
          q i * (r i / (1 - r i)) * impulseY κ φ q r N i) =
          (∑ i, q i) * impulseH κ φ q r N - ∑ i, q i * impulseY κ φ q r (N + 1) i := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hydiff i
        linarith
      rw [this]; ring
    nlinarith [hstep]

/-- Finite-horizon sum identity for each feedback average:
`∑_{t=0}^{N-1} y_{i,t+1} + (r_i / (1 - r_i)) y_{i,N} = ∑_{t=0}^{N-1} h_t`. -/
theorem impulseY_sum_le (κ : ℝ) (φ : J → ℝ) (q : I → ℝ)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (N : ℕ) (i : I) :
    ∑ t ∈ range N, impulseY κ φ q r (t + 1) i +
      (r i / (1 - r i)) * impulseY κ φ q r N i = ∑ t ∈ range N, impulseH κ φ q r t := by
  induction N with
  | zero => simp [impulseY_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hne : 1 - r i ≠ 0 := by linarith [(hr i).2]
    have hrec := impulseY_succ κ φ q r N i
    have hdiff :
        impulseY κ φ q r (N + 1) i +
          (r i / (1 - r i)) * (impulseY κ φ q r (N + 1) i - impulseY κ φ q r N i) =
        impulseH κ φ q r N := by
      field_simp [hne]
      nlinarith
    linarith

/-- The impulse response is summable under `Stab`. -/
theorem impulseH_summable {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} (h : Stab κ φ q)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    Summable (impulseH κ φ q r) := by
  have hd : 0 < 1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i := by
    have : 1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i = κ * (∑ j, φ j - ∑ i, q i) := by ring
    rw [this]; exact mul_pos h.hκ (by linarith [h.hlt])
  refine summable_of_sum_range_le (c := κ / (1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i))
    (fun t => (impulse_nonneg h hr t).1) fun N => ?_
  have hcons := impulse_conservation κ φ q hr N
  have h1 : 0 ≤ impulseH κ φ q r N := (impulse_nonneg h hr N).1
  have h2 : 0 ≤ κ * ∑ i, q i * (r i / (1 - r i)) * impulseY κ φ q r N i := by
    refine mul_nonneg h.hκ.le (Finset.sum_nonneg fun i _ => ?_)
    have hri : 0 ≤ r i / (1 - r i) := div_nonneg (hr i).1 (by linarith [(hr i).2])
    exact mul_nonneg (mul_nonneg (h.hq i).le hri) ((impulse_nonneg h hr N).2 i)
  rw [le_div_iff₀ hd]
  linarith

/-- The summed impulse response equals `κ / (1 - a - κ Φ) = 1 / (φ - Φ)`. -/
theorem impulseH_tsum {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} (h : Stab κ φ q)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    (∑' t, impulseH κ φ q r t) = κ / (1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i) := by
  have hsum := impulseH_summable h hr
  have hd : 0 < 1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i := by
    have : 1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i = κ * (∑ j, φ j - ∑ i, q i) := by ring
    rw [this]; exact mul_pos h.hκ (by linarith [h.hlt])
  have hH_zero : Tendsto (impulseH κ φ q r) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hY_zero : ∀ i, Tendsto (fun N => impulseY κ φ q r N i) atTop (𝓝 0) := fun i => by
    have hYsum : Summable (fun t => impulseY κ φ q r (t + 1) i) := by
      refine summable_of_sum_range_le
        (c := κ / (1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i))
        (fun t => (impulse_nonneg h hr (t + 1)).2 i) fun N => ?_
      have h1 := impulseY_sum_le κ φ q hr N i
      have hri : 0 ≤ (r i / (1 - r i)) * impulseY κ φ q r N i :=
        mul_nonneg (div_nonneg (hr i).1 (by linarith [(hr i).2])) ((impulse_nonneg h hr N).2 i)
      have h2 := hsum.sum_le_tsum (range N) fun t _ => (impulse_nonneg h hr t).1
      have hcons := impulse_conservation κ φ q hr N
      have h3 : 0 ≤ impulseH κ φ q r N := (impulse_nonneg h hr N).1
      have h4 : 0 ≤ κ * ∑ j, q j * (r j / (1 - r j)) * impulseY κ φ q r N j := by
        refine mul_nonneg h.hκ.le (Finset.sum_nonneg fun j _ => ?_)
        have hrj : 0 ≤ r j / (1 - r j) := div_nonneg (hr j).1 (by linarith [(hr j).2])
        exact mul_nonneg (mul_nonneg (h.hq j).le hrj) ((impulse_nonneg h hr N).2 j)
      rw [le_div_iff₀ hd]
      have h5 : ∑ t ∈ range N, impulseY κ φ q r (t + 1) i ≤ ∑ t ∈ range N, impulseH κ φ q r t := by
        linarith
      nlinarith
    exact (tendsto_add_atTop_iff_nat 1).1 hYsum.tendsto_atTop_zero
  have hLHS : Tendsto (fun N =>
      (1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i) * ∑ t ∈ range N, impulseH κ φ q r t +
        impulseH κ φ q r N +
        κ * ∑ i, q i * (r i / (1 - r i)) * impulseY κ φ q r N i)
      atTop (𝓝 ((1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i) * ∑' t, impulseH κ φ q r t)) := by
    have h1 := (hsum.hasSum.tendsto_sum_nat).const_mul (1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i)
    have h3 : Tendsto (fun N => κ * ∑ i, q i * (r i / (1 - r i)) * impulseY κ φ q r N i)
        atTop (𝓝 0) := by
      have := (tendsto_finsetSum Finset.univ fun i _ =>
        (hY_zero i).const_mul (q i * (r i / (1 - r i)))).const_mul κ
      simpa using this
    simpa using (h1.add hH_zero).add h3
  have heq : (1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i) * ∑' t, impulseH κ φ q r t = κ :=
    tendsto_nhds_unique hLHS (by simp_rw [impulse_conservation κ φ q hr]; exact tendsto_const_nhds)
  exact (eq_div_iff hd.ne').2 (by linarith)

/-- **Display `bridge_eq_D0` (impulse-response identity)**:
`D_0 = w̄ / (φ - Φ) = w̄ * κ / (1 - a - κ Φ) = w̄ * ∑' t, h_t`. -/
theorem bridge_eq_D0_impulse {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} (h : Stab κ φ q)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (wbar : ℝ) :
    D0 φ q wbar = wbar * (κ / (1 - (1 - κ * ∑ j, φ j) - κ * ∑ i, q i)) ∧
    wbar * (∑' t, impulseH κ φ q r t) = D0 φ q wbar := by
  refine ⟨D0_eq_kappa h.hκ φ q wbar, ?_⟩
  rw [impulseH_tsum h hr, ← D0_eq_kappa h.hκ φ q wbar]

/-- Exact linear superposition: for any shock sequence `w`, the no-fee state from rest is the
discrete convolution with the impulse response. -/
theorem noFee_eq_conv (κ : ℝ) (φ : J → ℝ) (q : I → ℝ) (r : I → ℝ) (w : ℕ → ℝ) (n : ℕ) :
    (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest (n + 1)).1 =
      ∑ t ∈ range (n + 1), impulseH κ φ q r t * w (n - t) ∧
    ∀ i, (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest (n + 1)).2 i =
      ∑ t ∈ range (n + 1), impulseY κ φ q r (t + 1) i * w (n - t) := by
  induction n with
  | zero =>
    constructor
    · simp [path, step, stepX_noFee, rest, impulseH_zero]
    · intro i
      simp [path, step, stepX_noFee, rest, impulseY_succ, impulseY_zero, impulseH_zero]
      ring
  | succ n ih =>
    have hx : (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest (n + 2)).1 =
        ∑ t ∈ range (n + 2), impulseH κ φ q r t * w (n + 1 - t) := by
      have hstep : (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest (n + 2)).1 =
          (1 - κ * ∑ j, φ j) * (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest (n + 1)).1 +
            κ * ∑ i, q i * (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest (n + 1)).2 i +
            κ * w (n + 1) := by
        simp [path, step, stepX_noFee]; ring
      have hsum_swap :
          ∑ i, q i * ∑ t ∈ range (n + 1), impulseY κ φ q r (t + 1) i * w (n - t) =
            ∑ t ∈ range (n + 1), (∑ i, q i * impulseY κ φ q r (t + 1) i) * w (n - t) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      calc (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest (n + 2)).1
          = (1 - κ * ∑ j, φ j) * ∑ t ∈ range (n + 1), impulseH κ φ q r t * w (n - t) +
              κ * ∑ i, q i * ∑ t ∈ range (n + 1), impulseY κ φ q r (t + 1) i * w (n - t) +
              κ * w (n + 1) := by rw [hstep, ih.1]; simp_rw [ih.2]
        _ = (∑ t ∈ range (n + 1),
              ((1 - κ * ∑ j, φ j) * (impulseH κ φ q r t * w (n - t)) +
                κ * ((∑ i, q i * impulseY κ φ q r (t + 1) i) * w (n - t)))) +
              κ * w (n + 1) := by
            rw [hsum_swap, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (∑ t ∈ range (n + 1), impulseH κ φ q r (t + 1) * w (n - t)) +
              impulseH κ φ q r 0 * w (n + 1) := by
            congr 1
            · refine Finset.sum_congr rfl fun t _ => ?_
              rw [impulseH_step]; ring
            · rw [impulseH_zero]
        _ = ∑ t ∈ range (n + 2), impulseH κ φ q r t * w (n + 1 - t) := by
            symm
            rw [Finset.sum_range_succ']
            simp only [Nat.succ_sub_succ, Nat.sub_zero]
    refine ⟨hx, fun i => ?_⟩
    have hy : (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest (n + 2)).2 i =
        r i * (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest (n + 1)).2 i +
          (1 - r i) * (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest (n + 2)).1 := by
      simp [path, step]
    have hx' : (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest (n + 2)).1 =
        (∑ t ∈ range (n + 1), impulseH κ φ q r (t + 1) * w (n - t)) + κ * w (n + 1) := by
      rw [hx, Finset.sum_range_succ']
      simp only [Nat.succ_sub_succ, Nat.sub_zero, impulseH_zero]
    calc (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest (n + 2)).2 i
        = r i * (∑ t ∈ range (n + 1), impulseY κ φ q r (t + 1) i * w (n - t)) +
            (1 - r i) * ((∑ t ∈ range (n + 1), impulseH κ φ q r (t + 1) * w (n - t)) +
              κ * w (n + 1)) := by rw [hy, ih.2 i, hx']
      _ = (∑ t ∈ range (n + 1),
            (r i * (impulseY κ φ q r (t + 1) i * w (n - t)) +
              (1 - r i) * (impulseH κ φ q r (t + 1) * w (n - t)))) +
            (1 - r i) * κ * w (n + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
      _ = (∑ t ∈ range (n + 1), impulseY κ φ q r (t + 2) i * w (n - t)) +
            impulseY κ φ q r 1 i * w (n + 1) := by
          congr 1
          · refine Finset.sum_congr rfl fun t _ => ?_
            rw [impulseY_succ κ φ q r (t + 1) i]; ring
          · rw [impulseY_succ, impulseY_zero, impulseH_zero]; ring
      _ = ∑ t ∈ range (n + 2), impulseY κ φ q r (t + 1) i * w (n + 1 - t) := by
          symm
          rw [Finset.sum_range_succ']
          simp only [Nat.succ_sub_succ, Nat.sub_zero]

/-- Consequence of `noFee_eq_conv` and `bridge_eq_D0_impulse`: every admissible shock sequence
gives `|x_{n+1}| ≤ w̄ ∑' t, h_t = D_0`. -/
theorem noFee_abs_le_D0 {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} (h : Stab κ φ q)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) {wbar : ℝ} (hwbar : 0 ≤ wbar)
    {w : ℕ → ℝ} (hw : ∀ n, |w n| ≤ wbar) (n : ℕ) :
    |(path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest (n + 1)).1| ≤ D0 φ q wbar := by
  rw [(noFee_eq_conv κ φ q r w n).1]
  calc |∑ t ∈ range (n + 1), impulseH κ φ q r t * w (n - t)|
      ≤ ∑ t ∈ range (n + 1), |impulseH κ φ q r t * w (n - t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ range (n + 1), impulseH κ φ q r t * wbar := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [abs_mul, abs_of_nonneg (impulse_nonneg h hr t).1]
        exact mul_le_mul_of_nonneg_left (hw _) (impulse_nonneg h hr t).1
    _ = wbar * ∑ t ∈ range (n + 1), impulseH κ φ q r t := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ wbar * ∑' t, impulseH κ φ q r t := by
        refine mul_le_mul_of_nonneg_left ?_ hwbar
        exact (impulseH_summable h hr).sum_le_tsum (range (n + 1)) fun t _ =>
          (impulse_nonneg h hr t).1
    _ = D0 φ q wbar := (bridge_eq_D0_impulse h hr wbar).2

end impulse

/-! ## 2. `bridge_thm_exact` for pooled signals -/

section pooled

variable {J I K : Type*} [Fintype J] [Fintype I] [Fintype K]

/-- Pooled signal of unit `i`: fixed convex combination `∑_k c i k * y k`. -/
def poolSig (c : I → K → ℝ) (y : K → ℝ) : I → ℝ :=
  fun i => ∑ k, c i k * y k

/-- One step with pooled signals: `x` updates using `poolSig c S.2`, and each average `k` updates
with its own rate `r k`. -/
noncomputable def stepPooled (κ : ℝ) (φ d : J → ℝ) (q e : I → ℝ) (r : K → ℝ) (c : I → K → ℝ)
    (w : ℝ) (S : ℝ × (K → ℝ)) : ℝ × (K → ℝ) :=
  let x' := stepX κ φ d q e S.1 (poolSig c S.2) w
  (x', fun k => r k * S.2 k + (1 - r k) * x')

/-- Path with pooled signals. Rates `r n k` may vary by date `n`. -/
noncomputable def pathPooled (κ : ℝ) (φ d : J → ℝ) (q e : I → ℝ) (r : ℕ → K → ℝ)
    (c : I → K → ℝ) (w : ℕ → ℝ) (S : ℝ × (K → ℝ)) : ℕ → ℝ × (K → ℝ)
  | 0 => S
  | n + 1 => stepPooled κ φ d q e (r n) c (w n) (pathPooled κ φ d q e r c w S n)

/-- The state of rest for pooled signals. -/
def restPooled : ℝ × (K → ℝ) := (0, fun _ => 0)

omit [Fintype I] in
theorem poolSig_mono {c : I → K → ℝ} (hc : ∀ i k, 0 ≤ c i k) {y y' : K → ℝ} (hy : y ≤ y') :
    poolSig c y ≤ poolSig c y' := fun i =>
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hy k) (hc i k)

omit [Fintype I] in
theorem poolSig_const {c : I → K → ℝ} (hc1 : ∀ i, ∑ k, c i k = 1) (x : ℝ) :
    poolSig c (fun _ => x) = fun _ => x := funext fun i => by
  simp only [poolSig, ← Finset.sum_mul, hc1, one_mul]

/-- Invariant box forever for pooled signals (even with time-varying rates `r : ℕ → K → ℝ`). -/
theorem box_forever_pooled {κ : ℝ} {φ d : J → ℝ} {q e : I → ℝ} {wbar : ℝ}
    (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) {B : ℝ}
    (hB : 0 ≤ B) (hR : wbar ≤ R φ d q e B) {r : ℕ → K → ℝ} (hr : ∀ n k, 0 ≤ r n k ∧ r n k < 1)
    {c : I → K → ℝ} (hc : ∀ i k, 0 ≤ c i k) (hc1 : ∀ i, ∑ k, c i k = 1)
    {w : ℕ → ℝ} (hw : ∀ n, |w n| ≤ wbar) {S : ℝ × (K → ℝ)} (hx : |S.1| ≤ B)
    (hy : ∀ k, |S.2 k| ≤ B) (n : ℕ) :
    |(pathPooled κ φ d q e r c w S n).1| ≤ B ∧
      ∀ k, |(pathPooled κ φ d q e r c w S n).2 k| ≤ B := by
  induction n with
  | zero => exact ⟨hx, hy⟩
  | succ n ih => exact bridge_lem_box_pooled h hd he hB hR (hr n) hc hc1 ih.1 ih.2 (hw n)

/-- **`bridge_thm_exact` (i), upper bound, pooled signals** (time-varying rates allowed). -/
theorem exact_i_upper_pooled {κ : ℝ} {φ d : J → ℝ} {q e : I → ℝ} {wbar : ℝ}
    (h : Stab κ φ q) (hw0 : 0 < wbar) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i)
    {r r' : ℕ → K → ℝ} (hr : ∀ n k, 0 ≤ r n k ∧ r n k < 1) (hr' : ∀ n k, 0 ≤ r' n k ∧ r' n k < 1)
    {c : I → K → ℝ} (hc : ∀ i k, 0 ≤ c i k) (hc1 : ∀ i, ∑ k, c i k = 1)
    {w w' : ℕ → ℝ} (hw : ∀ n, |w n| ≤ wbar) (hw' : ∀ n, |w' n| ≤ wbar) (T t : ℕ) :
    |(pathPooled κ φ d q e r' c w'
        (pathPooled κ φ (fun _ => 0) q (fun _ => 0) r c w restPooled T) t).1|
      ≤ Dbar φ d q e wbar := by
  have hD := (D0_pos hw0 h.hlt).le
  have h1 := box_forever_pooled h (fun _ => le_rfl) (fun _ => le_rfl) hD
    (R_noFee_D0 hw0 h.hlt).ge hr hc hc1 hw
    (S := restPooled) (by simpa [restPooled] using hD) (fun _ => by simpa [restPooled] using hD) T
  have h2 := Dbar_mem (d := d) (wbar := wbar) h.hφ h.hq h.hlt he
  exact (box_forever_pooled h hd he (hD.trans h2.1) h2.2 hr' hc hc1 hw'
    (h1.1.trans h2.1) (fun k => (h1.2 k).trans h2.1) t).1

/-- **`bridge_thm_exact` (ii), upper bound, pooled signals** (time-varying rates allowed). -/
theorem exact_ii_upper_pooled {κ : ℝ} {φ d : J → ℝ} {q e : I → ℝ} {wbar : ℝ}
    (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i)
    {r : ℕ → K → ℝ} (hr : ∀ n k, 0 ≤ r n k ∧ r n k < 1)
    {c : I → K → ℝ} (hc : ∀ i k, 0 ≤ c i k) (hc1 : ∀ i, ∑ k, c i k = 1)
    {w : ℕ → ℝ} (hw : ∀ n, |w n| ≤ wbar) (t : ℕ) :
    |(pathPooled κ φ d q e r c w restPooled t).1| ≤ Dreset φ d q e wbar := by
  have h2 := Dreset_mem (d := d) (wbar := wbar) h.hφ h.hq h.hlt he
  exact (box_forever_pooled h hd he h2.1 h2.2 hr hc hc1 hw
    (by simpa [restPooled] using h2.1) (fun _ => by simpa [restPooled] using h2.1) t).1

theorem stepPooled_mono {κ : ℝ} {φ d : J → ℝ} {q e : I → ℝ}
    (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i)
    {r : K → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k < 1)
    {c : I → K → ℝ} (hc : ∀ i k, 0 ≤ c i k) (w : ℝ) :
    Monotone (stepPooled κ φ d q e r c w) := by
  intro S S' hS
  have h1 := stepX_mono h hd he hS.1 (poolSig_mono hc hS.2) (le_refl w)
  refine ⟨h1, fun k => ?_⟩
  have h2 := mul_le_mul_of_nonneg_left (hS.2 k) (hr k).1
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith [(hr k).2] : 0 ≤ 1 - r k)
  show r k * S.2 k + _ ≤ r k * S'.2 k + _
  linarith

theorem pathPooled_mono {κ : ℝ} {φ d : J → ℝ} {q e : I → ℝ}
    (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i)
    {r : ℕ → K → ℝ} (hr : ∀ n k, 0 ≤ r n k ∧ r n k < 1)
    {c : I → K → ℝ} (hc : ∀ i k, 0 ≤ c i k) (w : ℕ → ℝ)
    {S S' : ℝ × (K → ℝ)} (hS : S ≤ S') (n : ℕ) :
    pathPooled κ φ d q e r c w S n ≤ pathPooled κ φ d q e r c w S' n := by
  induction n with
  | zero => exact hS
  | succ n ih => exact stepPooled_mono h hd he (hr n) hc (w n) ih

/-- Under `w ≡ w̄` and constant rates, from a constant state `c₀ ≥ 0` with `R_τ(c₀) ≤ w̄`, the
pooled-signal path is nondecreasing and every coordinate converges to one fixed point `X ≥ c₀`
with `R_τ(X) = w̄`. -/
theorem limit_from_const_pooled {κ : ℝ} {φ d : J → ℝ} {q e : I → ℝ} {wbar : ℝ}
    (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) (hw : 0 < wbar)
    {r : K → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k < 1)
    {c : I → K → ℝ} (hc : ∀ i k, 0 ≤ c i k) (hc1 : ∀ i, ∑ k, c i k = 1)
    {c0 : ℝ} (hc0 : 0 ≤ c0) (hRc : R φ d q e c0 ≤ wbar) :
    Monotone (pathPooled κ φ d q e (fun _ => r) c (fun _ => wbar) (c0, fun _ => c0)) ∧
    ∃ X, c0 ≤ X ∧ R φ d q e X = wbar ∧
      Tendsto (fun n =>
        (pathPooled κ φ d q e (fun _ => r) c (fun _ => wbar) (c0, fun _ => c0) n).1)
        atTop (𝓝 X) ∧
      ∀ k, Tendsto (fun n =>
        (pathPooled κ φ d q e (fun _ => r) c (fun _ => wbar) (c0, fun _ => c0) n).2 k)
        atTop (𝓝 X) := by
  set P := pathPooled κ φ d q e (fun _ => r) c (fun _ => wbar) (c0, fun _ => c0) with hP
  have hsucc : ∀ n, P (n + 1) = stepPooled κ φ d q e r c wbar (P n) := fun _ => rfl
  have h0 : P 0 ≤ P 1 := by
    have h1 : c0 ≤ stepX κ φ d q e c0 (poolSig c (fun _ => c0)) wbar := by
      rw [poolSig_const hc1 c0, stepX_const hd he hc0]
      linarith [mul_le_mul_of_nonneg_left hRc h.hκ.le]
    refine ⟨h1, fun k => ?_⟩
    show c0 ≤ r k * c0 + (1 - r k) * stepX κ φ d q e c0 (poolSig c (fun _ => c0)) wbar
    nlinarith [(hr k).2]
  have hmono : Monotone P := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => rw [hsucc n, hsucc (n + 1)]; exact stepPooled_mono h hd he hr hc wbar ih
  refine ⟨hmono, ?_⟩
  obtain ⟨B, hB0, hcB, hRB⟩ := exists_big (d := d) h.hφ h.hq h.hlt he wbar c0
  have hbox := box_forever_pooled h hd he hB0 hRB (r := fun _ => r) (fun _ => hr) hc hc1
    (w := fun _ => wbar) (fun _ => (abs_of_pos hw).le) (S := (c0, fun _ => c0))
    (by rwa [abs_of_nonneg hc0]) (fun _ => by rwa [abs_of_nonneg hc0])
  have hx : ∃ X, Tendsto (fun n => (P n).1) atTop (𝓝 X) :=
    ⟨_, tendsto_atTop_ciSup (fun a b hab => (hmono hab).1)
      ⟨B, by rintro _ ⟨n, rfl⟩; exact (abs_le.1 (hbox n).1).2⟩⟩
  have hy : ∀ k, ∃ Y, Tendsto (fun n => (P n).2 k) atTop (𝓝 Y) := fun k =>
    ⟨_, tendsto_atTop_ciSup (fun a b hab => (hmono hab).2 k)
      ⟨B, by rintro _ ⟨n, rfl⟩; exact (abs_le.1 ((hbox n).2 k)).2⟩⟩
  obtain ⟨X, hX⟩ := hx
  choose Y hY using hy
  have hXs := (tendsto_add_atTop_iff_nat 1).2 hX
  have hYX : ∀ k, Y k = X := fun k => by
    have h1 : Tendsto (fun n => (P (n + 1)).2 k) atTop (𝓝 (r k * Y k + (1 - r k) * X)) :=
      ((hY k).const_mul _).add (hXs.const_mul _)
    have h2 := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hY k)) h1
    have h3 : (1 - r k) * (Y k - X) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith [(hr k).2]
    · linarith
  have hcX : c0 ≤ X := ge_of_tendsto' hX fun n => (hmono (Nat.zero_le n)).1
  refine ⟨X, hcX, ?_, hX, fun k => by have := hY k; rwa [hYX k] at this⟩
  have hpool : ∀ i, Tendsto (fun n => poolSig c (P n).2 i) atTop (𝓝 (poolSig c Y i)) := fun i =>
    tendsto_finsetSum _ fun k _ => (hY k).const_mul _
  have h1 : Tendsto (fun n => (P (n + 1)).1) atTop
      (𝓝 (stepX κ φ d q e X (poolSig c Y) wbar)) := by
    show Tendsto (fun n => stepX κ φ d q e (P n).1 (poolSig c (P n).2) wbar) atTop _
    unfold stepX
    refine ((hX.sub ((tendsto_finsetSum _ fun j _ => ?_).const_mul κ)).add
      ((tendsto_finsetSum _ fun i _ => ?_).const_mul κ)).add tendsto_const_nhds
    · exact (((soft_continuous (hd j)).tendsto X).comp hX).const_mul _
    · exact (((soft_continuous (he i)).tendsto (poolSig c Y i)).comp (hpool i)).const_mul _
  have h2 := tendsto_nhds_unique hXs h1
  rw [show Y = fun _ => X from funext hYX, poolSig_const hc1 X,
    stepX_const hd he (hc0.trans hcX)] at h2
  have h3 : κ * (wbar - R φ d q e X) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 h.hκ.ne'
  · linarith

/-- Values `|x_t|`, `t ≥ 0`, from rest at date `0` with pooled signals. -/
def resetSetPooled (κ : ℝ) (φ d : J → ℝ) (q e : I → ℝ) (r : K → ℝ) (c : I → K → ℝ)
    (wbar : ℝ) : Set ℝ :=
  {v | ∃ (w : ℕ → ℝ) (t : ℕ), (∀ n, |w n| ≤ wbar) ∧
    v = |(pathPooled κ φ d q e (fun _ => r) c w restPooled t).1|}

/-- Values `|x_t|`, `t ≥ 0`, after no-fee history of length `T` from rest, with pooled signals. -/
def worstSetPooled (κ : ℝ) (φ d : J → ℝ) (q e : I → ℝ) (r : K → ℝ) (c : I → K → ℝ)
    (wbar : ℝ) : Set ℝ :=
  {v | ∃ (T : ℕ) (w : ℕ → ℝ) (t : ℕ), (∀ n, |w n| ≤ wbar) ∧
    v = |(pathPooled κ φ d q e (fun _ => r) c (fun n => w (T + n))
      (pathPooled κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) c w restPooled T) t).1|}

/-- **`bridge_thm_exact` (ii), lower bound, pooled signals.** -/
theorem exact_ii_limit_pooled {κ : ℝ} {φ d : J → ℝ} {q e : I → ℝ} {wbar : ℝ}
    (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) (hw : 0 < wbar)
    {r : K → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k < 1)
    {c : I → K → ℝ} (hc : ∀ i k, 0 ≤ c i k) (hc1 : ∀ i, ∑ k, c i k = 1) :
    Monotone (pathPooled κ φ d q e (fun _ => r) c (fun _ => wbar) restPooled) ∧
    R φ d q e (Dreset φ d q e wbar) = wbar ∧
    Tendsto (fun n => (pathPooled κ φ d q e (fun _ => r) c (fun _ => wbar) restPooled n).1)
      atTop (𝓝 (Dreset φ d q e wbar)) := by
  obtain ⟨hm, X, h0, hR, hX, -⟩ := limit_from_const_pooled h hd he hw hr hc hc1 le_rfl
    ((R_at_zero hd he).le.trans hw.le)
  have hle := Dreset_le h0 hR.ge
  have hge : X ≤ Dreset φ d q e wbar := le_of_tendsto' hX fun n =>
    (le_abs_self _).trans (exact_ii_upper_pooled h hd he (fun _ => hr) hc hc1
      (fun _ => (abs_of_pos hw).le) n)
  have hXD : X = Dreset φ d q e wbar := le_antisymm hge hle
  exact ⟨hm, hXD ▸ hR, hXD ▸ hX⟩

/-- **`bridge_thm_exact` (ii), pooled signals**: after a reset to rest, the supremum of `|x_t|` is
`D_τ`. -/
theorem exact_ii_pooled {κ : ℝ} {φ d : J → ℝ} {q e : I → ℝ} {wbar : ℝ}
    (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) (hw : 0 < wbar)
    {r : K → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k < 1)
    {c : I → K → ℝ} (hc : ∀ i k, 0 ≤ c i k) (hc1 : ∀ i, ∑ k, c i k = 1) :
    IsLUB (resetSetPooled κ φ d q e r c wbar) (Dreset φ d q e wbar) := by
  constructor
  · rintro v ⟨w, t, hwb, rfl⟩
    exact exact_ii_upper_pooled h hd he (fun _ => hr) hc hc1 hwb t
  · intro u hu
    exact le_of_tendsto' (exact_ii_limit_pooled h hd he hw hr hc hc1).2.2 fun n =>
      (le_abs_self _).trans (hu ⟨fun _ => wbar, n, fun _ => (abs_of_pos hw).le, rfl⟩)

/-- **`bridge_thm_exact` (i), pooled signals**: the supremum of `|x_t|` over `t ≥ 0`, `T`, and
admissible shocks is `D̄_τ`. -/
theorem exact_i_pooled {κ : ℝ} {φ d : J → ℝ} {q e : I → ℝ} {wbar : ℝ}
    (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) (hw : 0 < wbar)
    {r : K → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k < 1)
    {c : I → K → ℝ} (hc : ∀ i k, 0 ≤ c i k) (hc1 : ∀ i, ∑ k, c i k = 1) :
    IsLUB (worstSetPooled κ φ d q e r c wbar) (Dbar φ d q e wbar) := by
  have hwa : |wbar| ≤ wbar := (abs_of_pos hw).le
  constructor
  · rintro v ⟨T, w, t, hwb, rfl⟩
    exact exact_i_upper_pooled h hw hd he (fun _ => hr) (fun _ => hr) hc hc1 hwb (fun _ => hwb _) T t
  intro u hu
  have hD := D0_pos hw h.hlt
  obtain ⟨-, X0, hX0, hRX0, hx0, hy0⟩ := limit_from_const_pooled h (d := fun _ => 0)
    (e := fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl) hw hr hc hc1 le_rfl
    ((R_at_zero (fun _ => le_rfl) (fun _ => le_rfl)).le.trans hw.le)
  have hXD : X0 = D0 φ q wbar := by
    rw [R_noFee φ q hX0] at hRX0
    unfold D0
    rw [eq_div_iff (by linarith [h.hlt])]; linarith
  rw [hXD] at hx0 hy0
  by_cases hs : wbar ≤ R φ d q e (D0 φ q wbar)
  · rw [le_antisymm (Dbar_le le_rfl hs) (Dbar_mem h.hφ h.hq h.hlt he).1]
    exact le_of_tendsto' hx0 fun T =>
      (le_abs_self _).trans (hu ⟨T, fun _ => wbar, 0, fun _ => hwa, rfl⟩)
  · push Not at hs
    have hev : ∀ᶠ x in 𝓝 (D0 φ q wbar), R φ d q e x < wbar ∧ 0 < x :=
      (((R_continuous φ d q e).tendsto _).eventually_lt_const hs).and (lt_mem_nhds hD)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set c0 := D0 φ q wbar - ε / 2 with hc0_def
    have hc0_lt : c0 < D0 φ q wbar := by linarith [hc0_def]
    have hcb : ∀ x, c0 ≤ x → x ≤ D0 φ q wbar → R φ d q e x < wbar ∧ 0 < x := fun x h1 h2 =>
      hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hc0_def])
    have hc0 := hcb c0 le_rfl hc0_lt.le
    obtain ⟨-, X, hcX, hRX, hX, -⟩ := limit_from_const_pooled h hd he hw hr hc hc1 hc0.2.le hc0.1.le
    have hDX : D0 φ q wbar ≤ X := by
      by_contra hlt
      exact absurd hRX (hcb X hcX (not_le.1 hlt).le).1.ne
    refine (Dbar_le hDX hRX.ge).trans ?_
    have e1 := hx0.eventually (lt_mem_nhds hc0_lt)
    have e2 : ∀ᶠ n in atTop, ∀ k, c0 <
        (pathPooled κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) c
          (fun _ => wbar) restPooled n).2 k :=
      eventually_all.2 fun k => (hy0 k).eventually (lt_mem_nhds hc0_lt)
    obtain ⟨T, hT1, hT2⟩ := (e1.and e2).exists
    refine le_of_tendsto' hX fun n => ?_
    have hcmp := pathPooled_mono h hd he (r := fun _ => r) (fun _ => hr) hc (fun _ => wbar)
      (S := (c0, fun _ => c0))
      (S' := pathPooled κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) c
        (fun _ => wbar) restPooled T) ⟨hT1.le, fun k => (hT2 k).le⟩ n
    exact hcmp.1.trans ((le_abs_self _).trans (hu ⟨T, fun _ => wbar, n, fun _ => hwa, rfl⟩))

/-- **`bridge_thm_exact` (iii), pooled signals**, stated for the supremum `sSup`. -/
theorem exact_iii_sup_pooled {κ : ℝ} {φ d : J → ℝ} {q e : I → ℝ} {wbar : ℝ}
    (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) (hw : 0 < wbar)
    {r : K → ℝ} (hr : ∀ k, 0 ≤ r k ∧ r k < 1)
    {c : I → K → ℝ} (hc : ∀ i k, 0 ≤ c i k) (hc1 : ∀ i, ∑ k, c i k = 1) :
    (sSup (worstSetPooled κ φ d q e r c wbar) = D0 φ q wbar ↔
      ∑ j, φ j * min (d j) (D0 φ q wbar) ≤ ∑ i, q i * min (e i) (D0 φ q wbar)) ∧
    (¬ (∑ j, φ j * min (d j) (D0 φ q wbar) ≤ ∑ i, q i * min (e i) (D0 φ q wbar)) →
      D0 φ q wbar < sSup (worstSetPooled κ φ d q e r c wbar)) := by
  have hne : (worstSetPooled κ φ d q e r c wbar).Nonempty :=
    ⟨_, 0, fun _ => 0, 0, fun _ => by simpa using hw.le, rfl⟩
  rw [(exact_i_pooled h hd he hw hr hc hc1).csSup_eq hne]
  exact exact_iii h he

end pooled

/-! ## 3. `bridge_prop_trade` (iii): Netted vs separate billing -/

section trade_iii

variable {J I : Type*} [Fintype J] [Fintype I]

/-- The certified bound `(w̄ + φ τ / β) * S⁺` of `bridge_eq_cert`, where `S⁺ = 1 / (φ - Φ⁺)`. -/
noncomputable def certBound (φ : J → ℝ) (wbar Φp β τ : ℝ) : ℝ :=
  (wbar + (∑ j, φ j) * τ / β) / (∑ j, φ j - Φp)

/-- **`bridge_prop_trade` (iii), certified bounds.**  For `p ∈ (0, 1)` and `gbar > 0`:
1. `gbar / p ≤ τ ↔ gbar ≤ p * τ`, and `gbar < gbar / p`.
2. Over `τ ≥ gbar`, `certBound` is minimized at `gbar`, giving `(w̄ + φ gbar / β) / (φ - Φ⁺)`.
3. Over `τ ≥ gbar / p`, `certBound` is minimized at `gbar / p`, giving
   `(w̄ + φ gbar / (p β)) / (φ - Φ⁺)`.
4. The netted minimum strictly exceeds the separate minimum. -/
theorem trade_iii_cert {φ : J → ℝ} (_hφ : ∀ j, 0 < φ j) {Φp wbar β gbar p : ℝ}
    (hΦ : Φp < ∑ j, φ j) (hpos : 0 < ∑ j, φ j) (hβ : 0 < β) (hg : 0 < gbar)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ τ, gbar / p ≤ τ ↔ gbar ≤ p * τ) ∧
    (gbar < gbar / p) ∧
    (∀ τ, gbar ≤ τ → certBound φ wbar Φp β gbar ≤ certBound φ wbar Φp β τ) ∧
    (∀ τ, gbar / p ≤ τ → certBound φ wbar Φp β (gbar / p) ≤ certBound φ wbar Φp β τ) ∧
    certBound φ wbar Φp β (gbar / p) =
      (wbar + (∑ j, φ j) * gbar / (p * β)) / (∑ j, φ j - Φp) ∧
    certBound φ wbar Φp β gbar < certBound φ wbar Φp β (gbar / p) := by
  have hs : 0 < ∑ j, φ j - Φp := by linarith
  have hmono : ∀ a b, a ≤ b → certBound φ wbar Φp β a ≤ certBound φ wbar Φp β b := fun a b hab => by
    unfold certBound
    refine div_le_div_of_nonneg_right ?_ hs.le
    have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hpos.le) hβ.le
    linarith
  have hlt : gbar < gbar / p := by
    rw [lt_div_iff₀ hp0]; nlinarith
  refine ⟨fun τ => by rw [div_le_iff₀ hp0, mul_comm], hlt, fun τ hτ => hmono _ _ hτ, fun τ hτ => hmono _ _ hτ, ?_, ?_⟩
  · unfold certBound
    congr 1; congr 1
    field_simp [hp0.ne', hβ.ne']
  · unfold certBound
    refine div_lt_div_of_pos_right ?_ hs
    have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hpos) hβ
    linarith

/-- Symmetric expected netted charge `c(v) = τ * (∫ |v + x| ∂μ - ∫ |x| ∂μ)`. -/
noncomputable def symmCharge (μ : Measure ℝ) (τ v : ℝ) : ℝ :=
  τ * (∫ x, |v + x| ∂μ - ∫ x, |x| ∂μ)

theorem symmCharge_zero (μ : Measure ℝ) (τ : ℝ) : symmCharge μ τ 0 = 0 := by
  simp [symmCharge]

/-- If `μ` is invariant under `x ↦ -x`, `symmCharge μ τ` is even. -/
theorem symmCharge_even {μ : Measure ℝ} (hsym : μ.map Neg.neg = μ) (τ v : ℝ) :
    symmCharge μ τ (-v) = symmCharge μ τ v := by
  unfold symmCharge
  congr 2
  have hmap : ∫ x, |(-v) + x| ∂μ = ∫ x, |(-v) + (-x)| ∂μ := by
    have := integral_map (μ := μ) (φ := Neg.neg) (f := fun x => |(-v) + x|)
      measurable_neg.aemeasurable (by fun_prop : Continuous fun x => |(-v) + x|).aestronglyMeasurable
    rw [hsym] at this
    exact this
  rw [hmap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [show -v + -x = -(v + x) by ring, abs_neg]

/-- **Expected netted charge slope lower bound** (`bridge_prop_trade` (iii), proof):
For any symmetric probability measure `μ` on `ℝ` with `μ {0} = p` and integrable `id`,
`p * τ * (v₂ - v₁) ≤ symmCharge μ τ v₂ - symmCharge μ τ v₁` for all `0 ≤ v₁ ≤ v₂` and `τ ≥ 0`. -/
theorem symmCharge_incr {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsym : μ.map Neg.neg = μ) (hint : Integrable (fun x : ℝ => |x|) μ)
    {τ p v₁ v₂ : ℝ} (hτ : 0 ≤ τ) (hp : (μ {0}).toReal = p) (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    p * τ * (v₂ - v₁) ≤ symmCharge μ τ v₂ - symmCharge μ τ v₁ := by
  have hi : ∀ v : ℝ, Integrable (fun x : ℝ => |v + x|) μ := fun v => by
    refine (hint.add (integrable_const |v|)).mono'
      (by fun_prop : Continuous fun x => |v + x|).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    calc |v + x| ≤ |v| + |x| := abs_add_le v x
      _ = |x| + |v| := add_comm _ _
  have hdiff_eq : symmCharge μ τ v₂ - symmCharge μ τ v₁ =
      τ * ∫ x, (|v₂ + x| - |v₁ + x|) ∂μ := by
    unfold symmCharge
    rw [← mul_sub, show (∫ x, |v₂ + x| ∂μ - ∫ x, |x| ∂μ) - (∫ x, |v₁ + x| ∂μ - ∫ x, |x| ∂μ) =
      ∫ x, |v₂ + x| ∂μ - ∫ x, |v₁ + x| ∂μ by ring, ← integral_sub (hi v₂) (hi v₁)]
  rw [hdiff_eq]
  set f : ℝ → ℝ := fun x => |v₂ + x| - |v₁ + x|
  have hf_int : Integrable f μ := (hi v₂).sub (hi v₁)
  have hf_neg : ∫ x, f (-x) ∂μ = ∫ x, f x ∂μ := by
    have := integral_map (μ := μ) (φ := Neg.neg) (f := f)
      measurable_neg.aemeasurable
      ((by fun_prop : Continuous f).aestronglyMeasurable)
    rw [hsym] at this
    exact this.symm
  have havg : ∫ x, f x ∂μ = ∫ x, (f x + f (-x)) / 2 ∂μ := by
    have : ∫ x, (f x + f (-x)) / 2 ∂μ = (∫ x, f x ∂μ + ∫ x, f (-x) ∂μ) / 2 := by
      rw [integral_div, integral_add hf_int (by
        have h' : Integrable f (μ.map Neg.neg) := by rwa [hsym]
        exact h'.comp_measurable measurable_neg)]
    rw [this, hf_neg]; ring
  have hpt : ∀ x : ℝ, (v₂ - v₁) * Set.indicator {0} (fun _ => (1 : ℝ)) x ≤ (f x + f (-x)) / 2 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp only [f, neg_zero, add_zero, Set.indicator_of_mem (Set.mem_singleton _), mul_one]
      rw [abs_of_nonneg hv₁, abs_of_nonneg (hv₁.trans hv)]
      linarith
    · simp only [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hx), mul_zero]
      have hmax : ∀ v : ℝ, 0 ≤ v → |v + x| + |v - x| = 2 * max v |x| := fun v hv0 => by
        rcases le_total 0 x with h | h
        · rw [abs_of_nonneg h, show |v + x| = v + x from abs_of_nonneg (by linarith)]
          rcases le_total v x with h' | h'
          · rw [max_eq_right h', abs_of_nonpos (by linarith)]; ring
          · rw [max_eq_left h', abs_of_nonneg (by linarith)]; ring
        · rw [abs_of_nonpos h, show |v - x| = v - x from abs_of_nonneg (by linarith)]
          rcases le_total v (-x) with h' | h'
          · rw [max_eq_right h', abs_of_nonpos (by linarith)]; ring
          · rw [max_eq_left h', abs_of_nonneg (by linarith)]; ring
      have h1 := hmax v₁ hv₁
      have h2 := hmax v₂ (hv₁.trans hv)
      have h3 : max v₁ |x| ≤ max v₂ |x| := max_le_max hv le_rfl
      show 0 ≤ ((|v₂ + x| - |v₁ + x|) + (|v₂ + -x| - |v₁ + -x|)) / 2
      simp only [← sub_eq_add_neg]
      linarith
  have hind_int : Integrable (fun x : ℝ => (v₂ - v₁) * Set.indicator {0} (fun _ => (1 : ℝ)) x) μ :=
    ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0)).const_mul (v₂ - v₁)
  have hsum_int : Integrable (fun x : ℝ => (f x + f (-x)) / 2) μ :=
    (hf_int.add (by
      have h' : Integrable f (μ.map Neg.neg) := by rwa [hsym]
      exact h'.comp_measurable measurable_neg)).div_const 2
  have hle : p * (v₂ - v₁) ≤ ∫ x, f x ∂μ := by
    rw [havg]
    calc p * (v₂ - v₁)
        = (v₂ - v₁) * (μ {0}).toReal := by rw [hp, mul_comm]
      _ = ∫ x, (v₂ - v₁) * Set.indicator {0} (fun _ => (1 : ℝ)) x ∂μ := by
          rw [integral_const_mul]
          congr 1
          rw [show (fun x : ℝ => Set.indicator {0} (fun _ => (1 : ℝ)) x) = Set.indicator {0} 1 from rfl,
            integral_indicator_one (measurableSet_singleton 0)]
          simp [Measure.real]
      _ ≤ ∫ x, (f x + f (-x)) / 2 ∂μ := integral_mono hind_int hsum_int hpt
  have := mul_le_mul_of_nonneg_left hle hτ
  linarith

/-- Any maximizer `v*` of `β z v - (b / 2) v² - c(v)` under an even charge `c` with `c(0) = 0`
and incremental slope at least `gbar` on `[0, ∞)` lies in `[0, (β / b) * max (z - gbar / β) 0]`
when `z ≥ 0`. -/
theorem opt_trade_le_soft {β b gbar z v : ℝ} {c : ℝ → ℝ}
    (hβ : 0 < β) (hb : 0 < b) (hg : 0 ≤ gbar) (hz : 0 ≤ z)
    (hc0 : c 0 = 0) (heven : ∀ x, c (-x) = c x)
    (hincr : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ → gbar * (u₂ - u₁) ≤ c u₂ - c u₁)
    (hmax : ∀ u, β * z * u - b / 2 * u ^ 2 - c u ≤ β * z * v - b / 2 * v ^ 2 - c v) :
    0 ≤ v ∧ v ≤ (β / b) * max (z - gbar / β) 0 := by
  have hv0 : 0 ≤ v := by
    by_contra hn
    push Not at hn
    have h0 := hmax 0
    have hcneg : 0 ≤ c v := by
      have := hincr 0 (-v) le_rfl (by linarith)
      rw [heven, hc0, sub_zero, sub_zero] at this
      have : 0 ≤ gbar * (-v) := mul_nonneg hg (by linarith)
      linarith
    have hsq : 0 < b / 2 * v ^ 2 := mul_pos (div_pos hb two_pos) (sq_pos_of_ne_zero hn.ne)
    have hlin : β * z * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ.le hz) hn.le
    rw [hc0] at h0
    linarith
  refine ⟨hv0, ?_⟩
  set vbar := (β / b) * max (z - gbar / β) 0
  have hvb0 : 0 ≤ vbar := by positivity
  by_contra hn
  push Not at hn
  have hcmp := hmax vbar
  have hcinc := hincr vbar v hvb0 hn.le
  have hbv : β * z - gbar ≤ b * vbar := by
    have : b * vbar = β * max (z - gbar / β) 0 := by
      unfold vbar; field_simp [hb.ne']
    rw [this]
    have := mul_le_mul_of_nonneg_left (le_max_left (z - gbar / β) 0) hβ.le
    rw [mul_sub, mul_div_cancel₀ _ hβ.ne'] at this
    exact this
  have hstrict : b * vbar < b * (v + vbar) / 2 := by nlinarith
  nlinarith

/-- One step under an arbitrary arbitrage flow rule `α : J → ℝ → ℝ` and no fee on feedback units. -/
noncomputable def stepAlt (κ : ℝ) (α : J → ℝ → ℝ) (q : I → ℝ) (r : I → ℝ) (w : ℝ)
    (S : ℝ × (I → ℝ)) : ℝ × (I → ℝ) :=
  let x' := S.1 + κ * ∑ j, α j S.1 + κ * ∑ i, q i * S.2 i + κ * w
  (x', fun i => r i * S.2 i + (1 - r i) * x')

/-- Path under an arbitrary arbitrage flow rule `α` and no fee on feedback units. -/
noncomputable def pathAlt (κ : ℝ) (α : J → ℝ → ℝ) (q : I → ℝ) (r : I → ℝ) (w : ℕ → ℝ)
    (S : ℝ × (I → ℝ)) : ℕ → ℝ × (I → ℝ)
  | 0 => S
  | n + 1 => stepAlt κ α q r (w n) (pathAlt κ α q r w S n)

/-- **`bridge_prop_trade` (iii), path comparison**: if every arbitrage unit trades at most
`φ j * max (x - gbar / β j) 0` in magnitude for `x ≥ 0` (i.e., `α j x ≥ -φ j * soft (gbar / β j) x`),
and feedback units do not pay, then under `w ≡ w̄` from any nonnegative state the path under `α`
never falls below the path under separate billing at `gbar`. -/
theorem trade_iii_path_ge {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} {β : J → ℝ} {gbar wbar : ℝ}
    {α : J → ℝ → ℝ}
    (h : Stab κ φ q) (hβ : ∀ j, 0 < β j) (hg : 0 ≤ gbar) (hw : 0 ≤ wbar)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    (hα : ∀ j x, 0 ≤ x → -φ j * max (x - gbar / β j) 0 ≤ α j x)
    {S : ℝ × (I → ℝ)} (hSx : 0 ≤ S.1) (hSy : ∀ i, 0 ≤ S.2 i) (n : ℕ) :
    path κ φ (fun j => gbar / β j) q (fun _ => 0) (fun _ => r) (fun _ => wbar) S n ≤
      pathAlt κ α q r (fun _ => wbar) S n := by
  have hd : ∀ j, 0 ≤ gbar / β j := fun j => div_nonneg hg (hβ j).le
  have hpos_ref : ∀ m,
      rest ≤ path κ φ (fun j => gbar / β j) q (fun _ => 0) (fun _ => r) (fun _ => wbar) S m := by
    intro m
    have hr0 : rest ≤ path κ φ (fun j => gbar / β j) q (fun _ => 0) (fun _ => r) (fun _ => wbar)
        rest m := by
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        have hstep : rest ≤ step κ φ (fun j => gbar / β j) q (fun _ => 0) r wbar rest := by
          have hs0 : stepX κ φ (fun j => gbar / β j) q (fun _ => 0) (0 : ℝ) (fun _ => 0) wbar =
              κ * wbar := by
            simp [stepX, soft]
          refine ⟨?_, fun i => ?_⟩
          · show (0 : ℝ) ≤ stepX κ φ (fun j => gbar / β j) q (fun _ => 0) (0 : ℝ) (fun _ => 0) wbar
            rw [hs0]; exact mul_nonneg h.hκ.le hw
          · show (0 : ℝ) ≤ r i * 0 +
                (1 - r i) * stepX κ φ (fun j => gbar / β j) q (fun _ => 0) (0 : ℝ) (fun _ => 0) wbar
            rw [hs0, mul_zero, zero_add]
            exact mul_nonneg (by linarith [(hr i).2]) (mul_nonneg h.hκ.le hw)
        exact hstep.trans (step_mono h hd (fun _ => le_rfl) hr wbar ih)
    have hrest : rest ≤ S := ⟨hSx, hSy⟩
    have hm := path_mono h hd (fun _ => le_rfl) (r := fun _ => r) (fun _ => hr)
      (fun _ => wbar) hrest m
    exact hr0.trans hm
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    set P := path κ φ (fun j => gbar / β j) q (fun _ => 0) (fun _ => r) (fun _ => wbar) S n
    set Q := pathAlt κ α q r (fun _ => wbar) S n
    have hPx : 0 ≤ P.1 := (hpos_ref n).1
    have hQx : 0 ≤ Q.1 := hPx.trans ih.1
    have h1 : step κ φ (fun j => gbar / β j) q (fun _ => 0) r wbar P ≤
        step κ φ (fun j => gbar / β j) q (fun _ => 0) r wbar Q :=
      step_mono h hd (fun _ => le_rfl) hr wbar ih
    have h2x : stepX κ φ (fun j => gbar / β j) q (fun _ => 0) Q.1 Q.2 wbar ≤
        Q.1 + κ * ∑ j, α j Q.1 + κ * ∑ i, q i * Q.2 i + κ * wbar := by
      unfold stepX
      simp only [soft_zero]
      have hs : -∑ j, φ j * soft (gbar / β j) Q.1 ≤ ∑ j, α j Q.1 := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [soft_of_nonneg (hd j) hQx]
        have := hα j Q.1 hQx
        linarith
      linarith [mul_le_mul_of_nonneg_left hs h.hκ.le]
    have h2 : step κ φ (fun j => gbar / β j) q (fun _ => 0) r wbar Q ≤
        stepAlt κ α q r wbar Q := by
      refine ⟨h2x, fun i => ?_⟩
      show r i * Q.2 i + (1 - r i) * _ ≤ r i * Q.2 i + (1 - r i) * _
      nlinarith [(hr i).2]
    exact h1.trans h2

/-- **`bridge_prop_trade` (iii), supremum lower bound**: under any arbitrage response `α` bounded
in magnitude by separate billing at `gbar`, and no fee on feedback units, every upper bound `u` on
the worst-case `|x_t|` (over no-fee history `T`, date `t`, and `w ≡ w̄`) satisfies
`Dbar φ (fun j => gbar / β j) q (fun _ => 0) wbar ≤ u`. -/
theorem trade_iii_sup_ge {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} {β : J → ℝ} {gbar wbar u : ℝ}
    {α : J → ℝ → ℝ}
    (h : Stab κ φ q) (hβ : ∀ j, 0 < β j) (hg : 0 ≤ gbar) (hw : 0 < wbar)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    (hα : ∀ j x, 0 ≤ x → -φ j * max (x - gbar / β j) 0 ≤ α j x)
    (hu : ∀ (T t : ℕ),
      |(pathAlt κ α q r (fun _ => wbar)
        (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) (fun _ => wbar) rest T) t).1| ≤ u) :
    Dbar φ (fun j => gbar / β j) q (fun _ => 0) wbar ≤ u := by
  have hd : ∀ j, 0 ≤ gbar / β j := fun j => div_nonneg hg (hβ j).le
  have hwa : |wbar| ≤ wbar := (abs_of_pos hw).le
  have hSpos : ∀ T,
      rest ≤ path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) (fun _ => wbar) rest T := by
    intro T
    induction T with
    | zero => exact le_rfl
    | succ T ih =>
      have hstep : rest ≤ step κ φ (fun _ => 0) q (fun _ => 0) r wbar rest := by
        have hs0 : stepX κ φ (fun _ => 0) q (fun _ => 0) (0 : ℝ) (fun _ => 0) wbar =
            κ * wbar := by
          simp [stepX, soft]
        refine ⟨?_, fun i => ?_⟩
        · show (0 : ℝ) ≤ stepX κ φ (fun _ => 0) q (fun _ => 0) (0 : ℝ) (fun _ => 0) wbar
          rw [hs0]; exact mul_nonneg h.hκ.le hw.le
        · show (0 : ℝ) ≤ r i * 0 +
              (1 - r i) * stepX κ φ (fun _ => 0) q (fun _ => 0) (0 : ℝ) (fun _ => 0) wbar
          rw [hs0, mul_zero, zero_add]
          exact mul_nonneg (by linarith [(hr i).2]) (mul_nonneg h.hκ.le hw.le)
      exact hstep.trans (step_mono h (fun _ => le_rfl) (fun _ => le_rfl) hr wbar ih)
  have hD := D0_pos hw h.hlt
  obtain ⟨-, X0, hX0, hRX0, hx0, hy0⟩ := limit_from_const h (d := fun _ => 0) (e := fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) hw hr le_rfl
    ((R_at_zero (fun _ => le_rfl) (fun _ => le_rfl)).le.trans hw.le)
  have hXD : X0 = D0 φ q wbar := by
    rw [R_noFee φ q hX0] at hRX0
    unfold D0
    rw [eq_div_iff (by linarith [h.hlt])]; linarith
  rw [hXD] at hx0 hy0
  by_cases hs : wbar ≤ R φ (fun j => gbar / β j) q (fun _ => 0) (D0 φ q wbar)
  · rw [le_antisymm (Dbar_le le_rfl hs) (Dbar_mem h.hφ h.hq h.hlt (fun _ => le_rfl)).1]
    exact le_of_tendsto' hx0 fun T =>
      (le_abs_self _).trans (hu T 0)
  · push Not at hs
    have hev : ∀ᶠ x in 𝓝 (D0 φ q wbar),
        R φ (fun j => gbar / β j) q (fun _ => 0) x < wbar ∧ 0 < x :=
      (((R_continuous φ (fun j => gbar / β j) q (fun _ => 0)).tendsto _).eventually_lt_const hs).and
        (lt_mem_nhds hD)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set c := D0 φ q wbar - ε / 2 with hc_def
    have hc_lt : c < D0 φ q wbar := by linarith [hc_def]
    have hcb : ∀ x, c ≤ x → x ≤ D0 φ q wbar →
        R φ (fun j => gbar / β j) q (fun _ => 0) x < wbar ∧ 0 < x := fun x h1 h2 =>
      hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hc_def])
    have hc := hcb c le_rfl hc_lt.le
    obtain ⟨-, X, hcX, hRX, hX, -⟩ := limit_from_const h hd (fun _ => le_rfl) hw hr hc.2.le hc.1.le
    have hDX : D0 φ q wbar ≤ X := by
      by_contra hlt
      exact absurd hRX (hcb X hcX (not_le.1 hlt).le).1.ne
    refine (Dbar_le hDX hRX.ge).trans ?_
    have e1 := hx0.eventually (lt_mem_nhds hc_lt)
    have e2 : ∀ᶠ n in atTop, ∀ i, c < (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r)
        (fun _ => wbar) rest n).2 i :=
      eventually_all.2 fun i => (hy0 i).eventually (lt_mem_nhds hc_lt)
    obtain ⟨T, hT1, hT2⟩ := (e1.and e2).exists
    refine le_of_tendsto' hX fun n => ?_
    have hcmp1 := path_mono h hd (fun _ => le_rfl) (r := fun _ => r) (fun _ => hr) (fun _ => wbar)
      (S := (c, fun _ => c))
      (S' := path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) (fun _ => wbar) rest T)
      ⟨hT1.le, fun i => (hT2 i).le⟩ n
    have hcmp2 := trade_iii_path_ge h hβ hg hw.le hr hα (hSpos T).1 (hSpos T).2 n
    exact (hcmp1.1.trans hcmp2.1).trans ((le_abs_self _).trans (hu T n))

end trade_iii

end V77BridgeGaps

#print axioms V77BridgeGaps.D0_eq_kappa
#print axioms V77BridgeGaps.impulseH_zero
#print axioms V77BridgeGaps.impulseY_eq_sum
#print axioms V77BridgeGaps.impulseH_succ
#print axioms V77BridgeGaps.impulse_nonneg
#print axioms V77BridgeGaps.impulse_conservation
#print axioms V77BridgeGaps.impulseH_summable
#print axioms V77BridgeGaps.impulseH_tsum
#print axioms V77BridgeGaps.bridge_eq_D0_impulse
#print axioms V77BridgeGaps.noFee_eq_conv
#print axioms V77BridgeGaps.noFee_abs_le_D0
#print axioms V77BridgeGaps.box_forever_pooled
#print axioms V77BridgeGaps.exact_i_upper_pooled
#print axioms V77BridgeGaps.exact_ii_upper_pooled
#print axioms V77BridgeGaps.limit_from_const_pooled
#print axioms V77BridgeGaps.exact_ii_limit_pooled
#print axioms V77BridgeGaps.exact_ii_pooled
#print axioms V77BridgeGaps.exact_i_pooled
#print axioms V77BridgeGaps.exact_iii_sup_pooled
#print axioms V77BridgeGaps.trade_iii_cert
#print axioms V77BridgeGaps.symmCharge_zero
#print axioms V77BridgeGaps.symmCharge_even
#print axioms V77BridgeGaps.symmCharge_incr
#print axioms V77BridgeGaps.opt_trade_le_soft
#print axioms V77BridgeGaps.trade_iii_path_ge
#print axioms V77BridgeGaps.trade_iii_sup_ge
