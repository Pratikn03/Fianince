import CurrentProofs.Paper1HaltKernelBound
import CurrentProofs.Paper1EquilibriumExtras
import Mathlib.Analysis.SpecificLimits.Normed

namespace Paper1Revision55b

open Finset CurrentMM

/-- Gauss kernel on rates `c + d s`: weights `W/2, W/2` at nodes `σ, -σ`. -/
noncomputable def kG (W c d σ : ℝ) (m : ℕ) : ℝ := W / 2 * (c + d * σ) ^ m + W / 2 * (c + d * (-σ)) ^ m

/-- Radau kernel on rates `c + d s`: weights `W/4, 3W/4` at nodes `-1, 1/3`. -/
noncomputable def kR (W c d : ℝ) (m : ℕ) : ℝ := W / 4 * (c + d * (-1)) ^ m + 3 * W / 4 * (c + d * (1 / 3)) ^ m

theorem kernels_agree_low (W c d σ : ℝ) (hσ : σ ^ 2 = 1 / 3) (m : ℕ) (hm : m ≤ 2) :
    kG W c d σ m = kR W c d m := by
  unfold kG kR
  interval_cases m
  · ring
  · ring
  · have : (c + d * σ) ^ 2 + (c + d * (-σ)) ^ 2 = 2 * c ^ 2 + 2 * d ^ 2 * σ ^ 2 := by ring
    linear_combination (W / 2) * this + W * d ^ 2 * hσ

/-- The termwise bound, valid for every lag (both sides vanish for `m ≤ 2`). -/
theorem kernel_gap_le_all (W c d σ : ℝ) (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ) (m : ℕ) :
    |kG W c d σ m - kR W c d m| ≤ 2 * W * (m.choose 3 : ℝ) * |d| ^ 3 * (|c| + |d|) ^ (m - 3) := by
  by_cases hm : 3 ≤ m
  · exact p1_halt_kernel_bound W c d σ hW hσ hσ0 m hm
  · push Not at hm
    rw [kernels_agree_low W c d σ hσ m (by omega), sub_self, abs_zero,
      Nat.choose_eq_zero_of_lt hm]
    simp

/-- `Σ_{m<T} C(m,3) x^{m-3} ≤ (1-x)^{-4}` for `0 ≤ x < 1`. -/
theorem choose3_partial_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (T : ℕ) :
    ∑ m ∈ range T, (m.choose 3 : ℝ) * x ^ (m - 3) ≤ 1 / (1 - x) ^ 4 := by
  have hnn : ∀ m, 0 ≤ (m.choose 3 : ℝ) * x ^ (m - 3) := fun m => by positivity
  have h1 : ∑ m ∈ range T, (m.choose 3 : ℝ) * x ^ (m - 3) ≤
      ∑ m ∈ range (3 + T), (m.choose 3 : ℝ) * x ^ (m - 3) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun m _ _ => hnn m)
  have h2 : ∑ m ∈ range (3 + T), (m.choose 3 : ℝ) * x ^ (m - 3) =
      ∑ n ∈ range T, ((n + 3).choose 3 : ℝ) * x ^ n := by
    rw [sum_range_add]
    have h0 : ∑ m ∈ range 3, (m.choose 3 : ℝ) * x ^ (m - 3) = 0 := by
      simp [sum_range_succ, Nat.choose_eq_zero_of_lt]
    rw [h0, zero_add]
    exact sum_congr rfl fun n _ => by rw [add_comm 3 n, Nat.add_sub_cancel]
  have hs := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 3
    (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
  have h3 : ∑ n ∈ range T, ((n + 3).choose 3 : ℝ) * x ^ n ≤ 1 / (1 - x) ^ (3 + 1) :=
    sum_le_hasSum (range T) (fun n _ => by positivity) hs
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3

/-- **Theorem S8.4(i), summed.** For every horizon `T`,
`Σ_{m<T} |k^G_m - k^R_m| ≤ 2 W |d|³ / (1 - ρ)⁴`, `ρ = |c| + |d| < 1`. -/
theorem kernel_gap_l1_le (W c d σ : ℝ) (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ)
    (hρ : |c| + |d| < 1) (T : ℕ) :
    ∑ m ∈ range T, |kG W c d σ m - kR W c d m| ≤ 2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4 := by
  calc ∑ m ∈ range T, |kG W c d σ m - kR W c d m|
      ≤ ∑ m ∈ range T, 2 * W * |d| ^ 3 * ((m.choose 3 : ℝ) * (|c| + |d|) ^ (m - 3)) :=
        sum_le_sum fun m _ => by
          have := kernel_gap_le_all W c d σ hW hσ hσ0 m
          linarith [this, show 2 * W * (m.choose 3 : ℝ) * |d| ^ 3 * (|c| + |d|) ^ (m - 3) =
            2 * W * |d| ^ 3 * ((m.choose 3 : ℝ) * (|c| + |d|) ^ (m - 3)) by ring]
    _ = 2 * W * |d| ^ 3 * ∑ m ∈ range T, (m.choose 3 : ℝ) * (|c| + |d|) ^ (m - 3) := by
        rw [mul_sum]
    _ ≤ 2 * W * |d| ^ 3 * (1 / (1 - (|c| + |d|)) ^ 4) :=
        mul_le_mul_of_nonneg_left (choose3_partial_le _ (by positivity) hρ T) (by positivity)
    _ = 2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4 := by ring

/-- **Theorem S8.4(i), infinite horizon.** The kernel gap is summable and its `ℓ¹` norm is at most
`2 W |d|³ / (1 - ρ)⁴`. -/
theorem kernel_gap_tsum_le (W c d σ : ℝ) (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ)
    (hρ : |c| + |d| < 1) :
    Summable (fun m => |kG W c d σ m - kR W c d m|) ∧
    ∑' m, |kG W c d σ m - kR W c d m| ≤ 2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4 :=
  ⟨summable_of_sum_range_le (fun _ => abs_nonneg _) (kernel_gap_l1_le W c d σ hW hσ hσ0 hρ),
    Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (kernel_gap_l1_le W c d σ hW hσ hσ0 hρ)⟩

/-- The dealer market of Theorems S8.3–S8.4 on dates `t < T`. -/
def IsDealerPath (lam : ℝ) (k khat x z : ℕ → ℝ) (T : ℕ) (s : ℕ → ℝ) : Prop :=
  ∀ t < T, s t = lam * ((x t + z t + ∑ m ∈ range t, k m * s (t - 1 - m)) -
    ∑ m ∈ range t, khat m * s (t - 1 - m))

/-- Prices `p_t = Σ_{j ≤ t} s_j`, with `p_{-1} = 0`. -/
def pricePath (s : ℕ → ℝ) (t : ℕ) : ℝ := ∑ j ∈ range (t + 1), s j

/-- The dealer path, defined by recursion. -/
noncomputable def dealerS (lam : ℝ) (k khat x z : ℕ → ℝ) : ℕ → ℝ
  | t => lam * ((x t + z t + ∑ m ∈ range t,
      (if _h : t - 1 - m < t then k m * dealerS lam k khat x z (t - 1 - m) else 0)) -
      ∑ m ∈ range t, (if _h : t - 1 - m < t then khat m * dealerS lam k khat x z (t - 1 - m) else 0))
termination_by t => t

theorem dealerS_isDealerPath (lam : ℝ) (k khat x z : ℕ → ℝ) (T : ℕ) :
    IsDealerPath lam k khat x z T (dealerS lam k khat x z) := by
  intro t _
  rw [dealerS]
  have h1 : ∀ m ∈ range t, (if _h : t - 1 - m < t then k m * dealerS lam k khat x z (t - 1 - m) else 0) =
      k m * dealerS lam k khat x z (t - 1 - m) := by
    intro m hm
    have hc : t - 1 - m < t := by simp at hm; omega
    simp [hc]
  have h2 : ∀ m ∈ range t, (if _h : t - 1 - m < t then khat m * dealerS lam k khat x z (t - 1 - m) else 0) =
      khat m * dealerS lam k khat x z (t - 1 - m) := by
    intro m hm
    have hc : t - 1 - m < t := by simp at hm; omega
    simp [hc]
  rw [sum_congr rfl h1, sum_congr rfl h2]

/-- A discrete Volterra (Grönwall) bound on `t < T`. -/
theorem volterra_bound (lam a : ℝ) (c u : ℕ → ℝ) (T : ℕ) (hlam : 0 ≤ lam) (ha : 0 ≤ a)
    (hlt : lam * ∑ m ∈ range (T - 1), |c m| < 1)
    (hu : ∀ t < T, |u t| ≤ lam * (a + ∑ m ∈ range t, |c m| * |u (t - 1 - m)|)) :
    ∀ t < T, |u t| ≤ lam * a / (1 - lam * ∑ m ∈ range (T - 1), |c m|) := by
  have hden : 0 < 1 - lam * ∑ m ∈ range (T - 1), |c m| := by linarith
  have hB : 0 ≤ lam * a / (1 - lam * ∑ m ∈ range (T - 1), |c m|) :=
    div_nonneg (mul_nonneg hlam ha) hden.le
  have hBeq : lam * a + lam * (∑ m ∈ range (T - 1), |c m|) *
      (lam * a / (1 - lam * ∑ m ∈ range (T - 1), |c m|)) =
      lam * a / (1 - lam * ∑ m ∈ range (T - 1), |c m|) := by
    have hBm : lam * a / (1 - lam * ∑ m ∈ range (T - 1), |c m|) * (1 - lam * ∑ m ∈ range (T - 1), |c m|) =
        lam * a := div_mul_cancel₀ _ hden.ne'
    linear_combination (-1 : ℝ) * hBm
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hsum : ∑ m ∈ range t, |c m| * |u (t - 1 - m)| ≤
        (∑ m ∈ range (T - 1), |c m|) * (lam * a / (1 - lam * ∑ m ∈ range (T - 1), |c m|)) := by
      calc ∑ m ∈ range t, |c m| * |u (t - 1 - m)|
          ≤ ∑ m ∈ range t, |c m| * (lam * a / (1 - lam * ∑ m ∈ range (T - 1), |c m|)) :=
            sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
              (ih (t - 1 - m) (by simp at hm; omega) (by simp at hm; omega)) (abs_nonneg _)
        _ = (∑ m ∈ range t, |c m|) * (lam * a / (1 - lam * ∑ m ∈ range (T - 1), |c m|)) := by
            rw [sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
            (fun _ _ _ => abs_nonneg _)) hB
    calc |u t| ≤ lam * (a + ∑ m ∈ range t, |c m| * |u (t - 1 - m)|) := hu t ht
      _ ≤ lam * (a + (∑ m ∈ range (T - 1), |c m|) *
          (lam * a / (1 - lam * ∑ m ∈ range (T - 1), |c m|))) :=
          mul_le_mul_of_nonneg_left (by linarith) hlam
      _ = _ := by linear_combination hBeq

/-- The dealer path in residual form. -/
theorem dealer_residual {lam : ℝ} {k khat x z s : ℕ → ℝ} {T : ℕ} (h : IsDealerPath lam k khat x z T s)
    (t : ℕ) (ht : t < T) :
    s t = lam * (x t + z t + ∑ m ∈ range t, (k m - khat m) * s (t - 1 - m)) := by
  rw [h t ht]
  have : ∑ m ∈ range t, (k m - khat m) * s (t - 1 - m) =
      ∑ m ∈ range t, k m * s (t - 1 - m) - ∑ m ∈ range t, khat m * s (t - 1 - m) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun m _ => by ring
  rw [this]; ring

/-- Sup bound on a dealer path. -/
theorem dealer_path_bound {lam : ℝ} {k khat x z s : ℕ → ℝ} {T : ℕ} {E : ℝ} (hlam : 0 ≤ lam)
    (h : IsDealerPath lam k khat x z T s) (hE0 : 0 ≤ E) (hE : ∀ t < T, |x t + z t| ≤ E)
    (hε : lam * ∑ m ∈ range (T - 1), |k m - khat m| < 1) :
    ∀ t < T, |s t| ≤ lam * E / (1 - lam * ∑ m ∈ range (T - 1), |k m - khat m|) := by
  apply volterra_bound lam E (fun m => k m - khat m) s T hlam hE0 hε
  intro t ht
  rw [dealer_residual h t ht, abs_mul, abs_of_nonneg hlam]
  apply mul_le_mul_of_nonneg_left _ hlam
  calc |x t + z t + ∑ m ∈ range t, (k m - khat m) * s (t - 1 - m)|
      ≤ |x t + z t| + |∑ m ∈ range t, (k m - khat m) * s (t - 1 - m)| := abs_add_le _ _
    _ ≤ E + ∑ m ∈ range t, |k m - khat m| * |s (t - 1 - m)| := by
        gcongr
        · exact hE t ht
        · calc _ ≤ ∑ m ∈ range t, |(k m - khat m) * s (t - 1 - m)| := abs_sum_le_sum_abs _ _
            _ = _ := sum_congr rfl fun m _ => abs_mul _ _

/-- **Theorem S8.4(ii), price changes.** Two dealer markets with the same dealer rule `(λ, k̂)`, the same
insider and noise flows, and kernels `kA`, `kB`. -/
theorem dealer_change_diff {lam : ℝ} {kA kB khat x z sA sB : ℕ → ℝ} {T : ℕ} {E : ℝ} (hlam : 0 ≤ lam)
    (hA : IsDealerPath lam kA khat x z T sA) (hB : IsDealerPath lam kB khat x z T sB)
    (hE : ∀ t < T, |x t + z t| ≤ E)
    (hεA : lam * ∑ m ∈ range (T - 1), |kA m - khat m| < 1)
    (hεB : lam * ∑ m ∈ range (T - 1), |kB m - khat m| < 1) :
    ∀ t < T, |sA t - sB t| ≤ lam ^ 2 * (∑ m ∈ range (T - 1), |kA m - kB m|) * E /
      ((1 - lam * ∑ m ∈ range (T - 1), |kA m - khat m|) *
        (1 - lam * ∑ m ∈ range (T - 1), |kB m - khat m|)) := by
  intro t0 ht0
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) (hE 0 (by omega))
  have hBb := dealer_path_bound hlam hB hE0 hE hεB
  set BB := lam * E / (1 - lam * ∑ m ∈ range (T - 1), |kB m - khat m|) with hBBdef
  have hdenB : 0 < 1 - lam * ∑ m ∈ range (T - 1), |kB m - khat m| := by linarith
  have hBB0 : 0 ≤ BB := div_nonneg (mul_nonneg hlam hE0) hdenB.le
  set η := ∑ m ∈ range (T - 1), |kA m - kB m| with hηdef
  have hη0 : 0 ≤ η := sum_nonneg fun _ _ => abs_nonneg _
  have hδ := volterra_bound lam (η * BB) (fun m => kA m - khat m) (fun t => sA t - sB t) T hlam
    (mul_nonneg hη0 hBB0) hεA (by
      intro t ht
      have key : sA t - sB t = lam * (∑ m ∈ range t, ((kA m - khat m) * (sA (t - 1 - m) - sB (t - 1 - m)) +
          (kA m - kB m) * sB (t - 1 - m))) := by
        rw [dealer_residual hA t ht, dealer_residual hB t ht]
        have : ∑ m ∈ range t, ((kA m - khat m) * (sA (t - 1 - m) - sB (t - 1 - m)) +
            (kA m - kB m) * sB (t - 1 - m)) = ∑ m ∈ range t, (kA m - khat m) * sA (t - 1 - m) -
            ∑ m ∈ range t, (kB m - khat m) * sB (t - 1 - m) := by
          rw [← sum_sub_distrib]; exact sum_congr rfl fun m _ => by ring
        rw [this]; ring
      rw [key, abs_mul, abs_of_nonneg hlam]
      apply mul_le_mul_of_nonneg_left _ hlam
      have h1 : |∑ m ∈ range t, ((kA m - khat m) * (sA (t - 1 - m) - sB (t - 1 - m)) +
          (kA m - kB m) * sB (t - 1 - m))| ≤ ∑ m ∈ range t, (|kA m - khat m| * |sA (t - 1 - m) - sB (t - 1 - m)| +
          |kA m - kB m| * BB) := by
        refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun m hm => ?_)
        have hm' : t - 1 - m < T := by simp at hm; omega
        calc _ ≤ |(kA m - khat m) * (sA (t - 1 - m) - sB (t - 1 - m))| + |(kA m - kB m) * sB (t - 1 - m)| :=
              abs_add_le _ _
          _ = |kA m - khat m| * |sA (t - 1 - m) - sB (t - 1 - m)| + |kA m - kB m| * |sB (t - 1 - m)| := by
              rw [abs_mul, abs_mul]
          _ ≤ _ := by gcongr; exact hBb _ hm'
      have h2 : ∑ m ∈ range t, |kA m - kB m| * BB ≤ η * BB := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
          (fun _ _ _ => abs_nonneg _)) hBB0
      have h3 := sum_add_distrib (s := range t)
        (f := fun m => |kA m - khat m| * |sA (t - 1 - m) - sB (t - 1 - m)|) (g := fun m => |kA m - kB m| * BB)
      linarith) t0 ht0
  calc |sA t0 - sB t0| ≤ lam * (η * BB) / (1 - lam * ∑ m ∈ range (T - 1), |kA m - khat m|) := hδ
    _ = _ := by rw [hBBdef]; field_simp

/-- **Theorem S8.4(ii), prices.** Sup over dates `t < T` of the price gap. -/
theorem dealer_price_diff {lam : ℝ} {kA kB khat x z sA sB : ℕ → ℝ} {T : ℕ} {E : ℝ} (hlam : 0 ≤ lam)
    (hA : IsDealerPath lam kA khat x z T sA) (hB : IsDealerPath lam kB khat x z T sB)
    (hE : ∀ t < T, |x t + z t| ≤ E)
    (hεA : lam * ∑ m ∈ range (T - 1), |kA m - khat m| < 1)
    (hεB : lam * ∑ m ∈ range (T - 1), |kB m - khat m| < 1) :
    ∀ t < T, |pricePath sA t - pricePath sB t| ≤ lam ^ 2 * T * (∑ m ∈ range (T - 1), |kA m - kB m|) * E /
      ((1 - lam * ∑ m ∈ range (T - 1), |kA m - khat m|) *
        (1 - lam * ∑ m ∈ range (T - 1), |kB m - khat m|)) := by
  intro t ht
  have hd := dealer_change_diff hlam hA hB hE hεA hεB
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) (hE 0 (by omega))
  have hdenA : 0 < 1 - lam * ∑ m ∈ range (T - 1), |kA m - khat m| := by linarith
  have hdenB : 0 < 1 - lam * ∑ m ∈ range (T - 1), |kB m - khat m| := by linarith
  have hbnd0 : 0 ≤ lam ^ 2 * (∑ m ∈ range (T - 1), |kA m - kB m|) * E /
      ((1 - lam * ∑ m ∈ range (T - 1), |kA m - khat m|) *
        (1 - lam * ∑ m ∈ range (T - 1), |kB m - khat m|)) := by
    apply div_nonneg _ (mul_pos hdenA hdenB).le
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)) hE0
  unfold pricePath
  rw [← sum_sub_distrib]
  calc |∑ j ∈ range (t + 1), (sA j - sB j)| ≤ ∑ j ∈ range (t + 1), |sA j - sB j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (t + 1), lam ^ 2 * (∑ m ∈ range (T - 1), |kA m - kB m|) * E /
        ((1 - lam * ∑ m ∈ range (T - 1), |kA m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kB m - khat m|)) :=
        sum_le_sum fun j hj => hd j (by simp at hj; omega)
    _ = (t + 1 : ℕ) * (lam ^ 2 * (∑ m ∈ range (T - 1), |kA m - kB m|) * E /
        ((1 - lam * ∑ m ∈ range (T - 1), |kA m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kB m - khat m|))) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (T : ℝ) * (lam ^ 2 * (∑ m ∈ range (T - 1), |kA m - kB m|) * E /
        ((1 - lam * ∑ m ∈ range (T - 1), |kA m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kB m - khat m|))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t + 1 ≤ T)) hbnd0
    _ = _ := by ring

/-- **Theorem S8.4(ii) for the Gauss and Radau economies.** Same dealer rule `(λ, k̂)`, same insider and noise
flows: the price paths differ by at most the displayed bound, which is `O(|d|³)`. -/
theorem eqhalt_ii_prices (W c d σ lam : ℝ) (khat x z sG sR : ℕ → ℝ) (T : ℕ) (E : ℝ)
    (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ) (hρ : |c| + |d| < 1) (hlam : 0 ≤ lam)
    (hG : IsDealerPath lam (kG W c d σ) khat x z T sG) (hR : IsDealerPath lam (kR W c d) khat x z T sR)
    (hE : ∀ t < T, |x t + z t| ≤ E)
    (hεG : lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m| < 1)
    (hεR : lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m| < 1) :
    ∀ t < T, |pricePath sG t - pricePath sR t| ≤
      lam ^ 2 * T * (∑ m ∈ range (T - 1), |kG W c d σ m - kR W c d m|) * E /
        ((1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m|)) ∧
      |pricePath sG t - pricePath sR t| ≤
      lam ^ 2 * T * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) * E /
        ((1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m|)) := by
  intro t ht
  have h1 := dealer_price_diff hlam hG hR hE hεG hεR t ht
  refine ⟨h1, le_trans h1 ?_⟩
  have hE0 : 0 ≤ E := le_trans (abs_nonneg _) (hE 0 (by omega))
  have hdenG : 0 < 1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m| := by linarith
  have hdenR : 0 < 1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m| := by linarith
  apply div_le_div_of_nonneg_right _ (mul_pos hdenG hdenR).le
  apply mul_le_mul_of_nonneg_right _ hE0
  apply mul_le_mul_of_nonneg_left (kernel_gap_l1_le W c d σ hW hσ hσ0 hρ (T - 1))
  positivity

/-- `|Σ_{t<T} b_t (a_t - a'_t)| ≤ (Σ_{t<T} |b_t|) · Bd` when `|a_t - a'_t| ≤ Bd` on `t < T`. -/
theorem weighted_gap_le (b a a' : ℕ → ℝ) (T : ℕ) (Bd : ℝ) (h : ∀ t < T, |a t - a' t| ≤ Bd) :
    |∑ t ∈ range T, b t * (a t - a' t)| ≤ (∑ t ∈ range T, |b t|) * Bd := by
  calc |∑ t ∈ range T, b t * (a t - a' t)| ≤ ∑ t ∈ range T, |b t * (a t - a' t)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ range T, |b t| * Bd := sum_le_sum fun t ht => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h t (by simpa using ht)) (abs_nonneg _)
    _ = _ := by rw [sum_mul]

/-- The insider's realized profit `Σ_{t<T} (v - p_t) X_t`. -/
noncomputable def realizedProfit (v : ℝ) (X s : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, (v - pricePath s t) * X t

/-- The insider's expected profit from the committed schedule `b` (Theorem S8.3(i)),
`J(b) = Σ₀ (1ᵀ b - bᵀ A b)`, where `A b` is the price path generated by the flow `b`. -/
noncomputable def insiderJ (Sig0 lam : ℝ) (k khat b : ℕ → ℝ) (T : ℕ) : ℝ :=
  Sig0 * (∑ t ∈ range T, b t - ∑ t ∈ range T, b t * pricePath (dealerS lam k khat b (fun _ => 0)) t)

/-- **Theorem S8.4(ii), insider: realized profits.** Same schedule, same draws. -/
theorem eqhalt_ii_realized (W c d σ lam v : ℝ) (khat X z sG sR : ℕ → ℝ) (T : ℕ) (E : ℝ)
    (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ) (hρ : |c| + |d| < 1) (hlam : 0 ≤ lam)
    (hG : IsDealerPath lam (kG W c d σ) khat X z T sG) (hR : IsDealerPath lam (kR W c d) khat X z T sR)
    (hE : ∀ t < T, |X t + z t| ≤ E)
    (hεG : lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m| < 1)
    (hεR : lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m| < 1) :
    |realizedProfit v X sG T - realizedProfit v X sR T| ≤
      (∑ t ∈ range T, |X t|) * (lam ^ 2 * T * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) * E /
        ((1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m|))) := by
  have hb := fun t ht => (eqhalt_ii_prices W c d σ lam khat X z sG sR T E hW hσ hσ0 hρ hlam hG hR hE hεG hεR t ht).2
  have e : realizedProfit v X sG T - realizedProfit v X sR T =
      -∑ t ∈ range T, X t * (pricePath sG t - pricePath sR t) := by
    unfold realizedProfit
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    exact sum_congr rfl fun t _ => by ring
  rw [e, abs_neg]
  exact weighted_gap_le X _ _ T _ hb

/-- **Theorem S8.4(ii), insider: expected profit of any committed schedule.** -/
theorem eqhalt_ii_schedule (W c d σ lam Sig0 : ℝ) (khat b : ℕ → ℝ) (T : ℕ) (Eb : ℝ)
    (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ) (hρ : |c| + |d| < 1) (hlam : 0 ≤ lam)
    (hSig0 : 0 ≤ Sig0) (hb : ∀ t < T, |b t| ≤ Eb)
    (hεG : lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m| < 1)
    (hεR : lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m| < 1) :
    |insiderJ Sig0 lam (kG W c d σ) khat b T - insiderJ Sig0 lam (kR W c d) khat b T| ≤
      Sig0 * ((∑ t ∈ range T, |b t|) * (lam ^ 2 * T * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) * Eb /
        ((1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m|)))) := by
  have hE : ∀ t < T, |b t + (fun _ => (0 : ℝ)) t| ≤ Eb := fun t ht => by simpa using hb t ht
  have hp := fun t ht => (eqhalt_ii_prices W c d σ lam khat b (fun _ => 0)
    (dealerS lam (kG W c d σ) khat b (fun _ => 0)) (dealerS lam (kR W c d) khat b (fun _ => 0)) T Eb
    hW hσ hσ0 hρ hlam (dealerS_isDealerPath _ _ _ _ _ T) (dealerS_isDealerPath _ _ _ _ _ T) hE hεG hεR t ht).2
  have e : insiderJ Sig0 lam (kG W c d σ) khat b T - insiderJ Sig0 lam (kR W c d) khat b T =
      -(Sig0 * ∑ t ∈ range T, b t * (pricePath (dealerS lam (kG W c d σ) khat b (fun _ => 0)) t -
        pricePath (dealerS lam (kR W c d) khat b (fun _ => 0)) t)) := by
    unfold insiderJ
    have : ∑ t ∈ range T, b t * (pricePath (dealerS lam (kG W c d σ) khat b (fun _ => 0)) t -
        pricePath (dealerS lam (kR W c d) khat b (fun _ => 0)) t) =
        ∑ t ∈ range T, b t * pricePath (dealerS lam (kG W c d σ) khat b (fun _ => 0)) t -
        ∑ t ∈ range T, b t * pricePath (dealerS lam (kR W c d) khat b (fun _ => 0)) t := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
    rw [this]; ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg hSig0]
  exact mul_le_mul_of_nonneg_left (weighted_gap_le b _ _ T _ hp) hSig0

/-- **Theorem S8.4(ii), insider: optimal values.** If `bG` and `bR` are optimal schedules in the two
economies and are bounded by `B` on the horizon, the optimal values differ by `O(|d|³)`. -/
theorem eqhalt_ii_values (W c d σ lam Sig0 : ℝ) (khat bG bR : ℕ → ℝ) (T : ℕ) (B : ℝ)
    (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ) (hρ : |c| + |d| < 1) (hlam : 0 ≤ lam)
    (hSig0 : 0 ≤ Sig0) (hbG : ∀ t < T, |bG t| ≤ B) (hbR : ∀ t < T, |bR t| ≤ B)
    (hoptG : ∀ b, insiderJ Sig0 lam (kG W c d σ) khat b T ≤ insiderJ Sig0 lam (kG W c d σ) khat bG T)
    (hoptR : ∀ b, insiderJ Sig0 lam (kR W c d) khat b T ≤ insiderJ Sig0 lam (kR W c d) khat bR T)
    (hεG : lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m| < 1)
    (hεR : lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m| < 1) :
    |insiderJ Sig0 lam (kG W c d σ) khat bG T - insiderJ Sig0 lam (kR W c d) khat bR T| ≤
      Sig0 * (T * B * (lam ^ 2 * T * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) * B /
        ((1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m|)))) := by
  have hdenG : 0 < 1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m| := by linarith
  have hdenR : 0 < 1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m| := by linarith
  have hρ' : 0 < 1 - (|c| + |d|) := by linarith
  -- the common factor
  have hfac : ∀ b : ℕ → ℝ, (∀ t < T, |b t| ≤ B) →
      |insiderJ Sig0 lam (kG W c d σ) khat b T - insiderJ Sig0 lam (kR W c d) khat b T| ≤
      Sig0 * (T * B * (lam ^ 2 * T * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) * B /
        ((1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m|)))) := by
    intro b hb
    refine le_trans (eqhalt_ii_schedule W c d σ lam Sig0 khat b T B hW hσ hσ0 hρ hlam hSig0 hb hεG hεR) ?_
    apply mul_le_mul_of_nonneg_left _ hSig0
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT; simp
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hb 0 hT)
    have hsum : ∑ t ∈ range T, |b t| ≤ T * B := by
      calc ∑ t ∈ range T, |b t| ≤ ∑ _t ∈ range T, B := sum_le_sum fun t ht => hb t (by simpa using ht)
        _ = T * B := by rw [sum_const, card_range, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right hsum
    apply div_nonneg _ (mul_pos hdenG hdenR).le
    positivity
  have h1 := hfac bG hbG
  have h2 := hfac bR hbR
  have hG1 := hoptG bR
  have hR1 := hoptR bG
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The post-halt kernels: the Gauss economy without its group at `c + dσ`, the Radau economy without its
group of weight `3W/4` at `c + d/3`. -/
theorem posthalt_kernels (W c d σ : ℝ) (m : ℕ) :
    kG W c d σ m - W / 2 * (c + d * σ) ^ m = W / 2 * (c - d * σ) ^ m ∧
    kR W c d m - 3 * W / 4 * (c + d * (1 / 3)) ^ m = W / 4 * (c - d) ^ m := by
  unfold kG kR; constructor <;> ring

/-- **Theorem S8.4(iii), post-halt feedback budgets.** The post-halt budgets are the geometric sums
`(W/2)/(1 - (c - dσ))` and `(W/4)/(1 - (c - d))`; the kernels differ by `W/4` at lag `0` for every spacing, and for
`|d| ≤ (1 - c)/4` the budgets differ by at least `2W/(25(1 - c))`, a constant independent of `d`. -/
theorem eqhalt_iii_budgets (W c d σ : ℝ) (hW : 0 < W) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hρ : |c| + |d| < 1) :
    HasSum (fun m : ℕ => W / 2 * (c - d * σ) ^ m) (W / 2 / (1 - (c - d * σ))) ∧
    HasSum (fun m : ℕ => W / 4 * (c - d) ^ m) (W / 4 / (1 - (c - d))) ∧
    W / 2 * (c - d * σ) ^ 0 - W / 4 * (c - d) ^ 0 = W / 4 ∧
    (|d| ≤ (1 - c) / 4 → 2 * W / (25 * (1 - c)) ≤ W / 2 / (1 - (c - d * σ)) - W / 4 / (1 - (c - d))) := by
  have hd0 : 0 ≤ |d| := abs_nonneg d
  have hdσ1 : d * σ ≤ |d| := by
    calc d * σ ≤ |d| * σ := mul_le_mul_of_nonneg_right (le_abs_self d) hσ0
      _ ≤ |d| * 1 := mul_le_mul_of_nonneg_left hσ1 hd0
      _ = |d| := mul_one _
  have hdσ2 : -|d| ≤ d * σ := by
    calc -|d| = -|d| * 1 := (mul_one _).symm
      _ ≤ -|d| * σ := mul_le_mul_of_nonpos_left hσ1 (by linarith)
      _ ≤ d * σ := mul_le_mul_of_nonneg_right (neg_abs_le d) hσ0
  have hc := abs_lt.mp (show |c| < 1 by linarith)
  have hdd := abs_le.mp (le_refl |d|)
  have hcd1 : |c - d * σ| < 1 := by
    rw [abs_lt]; constructor
    · have := neg_abs_le c; linarith
    · have := le_abs_self c; linarith
  have hcd2 : |c - d| < 1 := by
    rw [abs_lt]; constructor
    · have := neg_abs_le c; have := le_abs_self d; linarith
    · have := le_abs_self c; have := neg_abs_le d; linarith
  refine ⟨?_, ?_, p1_halt_kernel_gap W c d σ, ?_⟩
  · have := (hasSum_geometric_of_abs_lt_one hcd1).mul_left (W / 2)
    simpa [div_eq_mul_inv] using this
  · have := (hasSum_geometric_of_abs_lt_one hcd2).mul_left (W / 4)
    simpa [div_eq_mul_inv] using this
  · intro hd
    have hu : 0 < 1 - c := by linarith [hc.2]
    have hdl := abs_le.mp hd
    have hx1 : 3 * (1 - c) / 4 ≤ 1 - (c - d * σ) := by linarith
    have hx2 : 1 - (c - d * σ) ≤ 5 * (1 - c) / 4 := by linarith
    have hy1 : 3 * (1 - c) / 4 ≤ 1 - (c - d) := by linarith
    have hy2 : 1 - (c - d) ≤ 5 * (1 - c) / 4 := by linarith
    have hxpos : 0 < 1 - (c - d * σ) := by linarith
    have hypos : 0 < 1 - (c - d) := by linarith
    have e : W / 2 / (1 - (c - d * σ)) - W / 4 / (1 - (c - d)) =
        W * (2 * (1 - (c - d)) - (1 - (c - d * σ))) / (4 * ((1 - (c - d * σ)) * (1 - (c - d)))) := by
      field_simp; ring
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have hxy : (1 - (c - d * σ)) * (1 - (c - d)) ≤ (5 * (1 - c) / 4) * (5 * (1 - c) / 4) :=
      mul_le_mul hx2 hy2 hypos.le (by linarith)
    have hdσ3 : d * σ ≤ d + |d| := by
      rcases le_or_gt 0 d with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_neg h]; nlinarith
    have h2yx : (1 - c) / 2 ≤ 2 * (1 - (c - d)) - (1 - (c - d * σ)) := by linarith
    have hA : 2 * W * (4 * ((1 - (c - d * σ)) * (1 - (c - d)))) ≤
        2 * W * (4 * ((5 * (1 - c) / 4) * (5 * (1 - c) / 4))) := by
      have := mul_le_mul_of_nonneg_left hxy (by linarith : (0 : ℝ) ≤ 8 * W)
      linarith
    have hB : W * ((1 - c) / 2) * (25 * (1 - c)) ≤
        W * (2 * (1 - (c - d)) - (1 - (c - d * σ))) * (25 * (1 - c)) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_left h2yx hW.le
    nlinarith [hA, hB]

/-- **Theorem S8.4(iii), responses.** After the halt, with the same dealer rule, a unit insider impulse at date
`0` moves the date-`1` price differently in the two economies, by `λ² W/4` for every spacing. -/
theorem eqhalt_iii_response (W c d σ lam : ℝ) (khat sG sR : ℕ → ℝ)
    (hG : IsDealerPath lam (fun m => W / 2 * (c - d * σ) ^ m) khat (fun t => if t = 0 then 1 else 0)
      (fun _ => 0) 2 sG)
    (hR : IsDealerPath lam (fun m => W / 4 * (c - d) ^ m) khat (fun t => if t = 0 then 1 else 0)
      (fun _ => 0) 2 sR) :
    pricePath sG 1 - pricePath sR 1 = lam ^ 2 * (W / 4) := by
  have hG0 := hG 0 (by norm_num)
  have hG1 := hG 1 (by norm_num)
  have hR0 := hR 0 (by norm_num)
  have hR1 := hR 1 (by norm_num)
  simp at hG0 hG1 hR0 hR1
  unfold pricePath
  simp [sum_range_succ]
  rw [hG1, hR1, hG0, hR0]
  ring


/-! ## Insider values without assuming that an optimal schedule exists -/

/-- Two functions that are `ε`-close on a nonempty set have `ε`-close suprema. -/
theorem sSup_image_close {α : Type*} (S : Set α) (hS : S.Nonempty) (f g : α → ℝ) (ε : ℝ)
    (h : ∀ a ∈ S, |f a - g a| ≤ ε) (hf : BddAbove (f '' S)) :
    BddAbove (g '' S) ∧ |sSup (f '' S) - sSup (g '' S)| ≤ ε := by
  obtain ⟨M, hM⟩ := hf
  have hg : BddAbove (g '' S) := ⟨M + ε, by
    rintro _ ⟨a, ha, rfl⟩
    have h1 := hM ⟨a, ha, rfl⟩
    have h2 := abs_le.mp (h a ha)
    linarith⟩
  have hf' : BddAbove (f '' S) := ⟨M, hM⟩
  refine ⟨hg, abs_le.mpr ⟨?_, ?_⟩⟩
  · have : sSup (g '' S) ≤ sSup (f '' S) + ε := csSup_le (hS.image g) (by
      rintro _ ⟨a, ha, rfl⟩
      have h1 := le_csSup hf' ⟨a, ha, rfl⟩
      have h2 := abs_le.mp (h a ha)
      linarith)
    linarith
  · have : sSup (f '' S) ≤ sSup (g '' S) + ε := csSup_le (hS.image f) (by
      rintro _ ⟨a, ha, rfl⟩
      have h1 := le_csSup hg ⟨a, ha, rfl⟩
      have h2 := abs_le.mp (h a ha)
      linarith)
    linarith

/-- The insider's expected profit is bounded above on schedules with `|b_t| ≤ B`. -/
theorem insiderJ_bddAbove (Sig0 lam : ℝ) (k khat : ℕ → ℝ) (T : ℕ) (B : ℝ) (hlam : 0 ≤ lam)
    (hSig0 : 0 ≤ Sig0) (hB : 0 ≤ B) (hε : lam * ∑ m ∈ range (T - 1), |k m - khat m| < 1) :
    BddAbove ((fun b => insiderJ Sig0 lam k khat b T) '' {b : ℕ → ℝ | ∀ t < T, |b t| ≤ B}) := by
  obtain ⟨Sb, hSbdef⟩ : ∃ Sb : ℝ, Sb = lam * B / (1 - lam * ∑ m ∈ range (T - 1), |k m - khat m|) :=
    ⟨_, rfl⟩
  have hSb : 0 ≤ Sb := by rw [hSbdef]; exact div_nonneg (mul_nonneg hlam hB) (by linarith)
  refine ⟨Sig0 * (T * B + T * (B * (T * Sb))), ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  have hb' : ∀ t < T, |b t| ≤ B := hb
  have hs := dealer_path_bound hlam (dealerS_isDealerPath lam k khat b (fun _ => 0) T) hB
    (fun t ht => by simpa using hb' t ht) hε
  rw [← hSbdef] at hs
  have hp : ∀ t < T, |pricePath (dealerS lam k khat b (fun _ => 0)) t| ≤ T * Sb := by
    intro t ht
    unfold pricePath
    calc |∑ j ∈ range (t + 1), dealerS lam k khat b (fun _ => 0) j|
        ≤ ∑ j ∈ range (t + 1), |dealerS lam k khat b (fun _ => 0) j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range (t + 1), Sb := sum_le_sum fun j hj => hs j (by simp at hj; omega)
      _ = (t + 1 : ℕ) * Sb := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ T * Sb := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : t + 1 ≤ T)) hSb
  show insiderJ Sig0 lam k khat b T ≤ _
  unfold insiderJ
  apply mul_le_mul_of_nonneg_left _ hSig0
  have h1 : ∑ t ∈ range T, b t ≤ T * B := by
    calc ∑ t ∈ range T, b t ≤ ∑ _t ∈ range T, B :=
          sum_le_sum fun t ht => le_trans (le_abs_self _) (hb' t (by simpa using ht))
      _ = T * B := by rw [sum_const, card_range, nsmul_eq_mul]
  have h2 : -(∑ t ∈ range T, b t * pricePath (dealerS lam k khat b (fun _ => 0)) t) ≤
      T * (B * (T * Sb)) := by
    calc -(∑ t ∈ range T, b t * pricePath (dealerS lam k khat b (fun _ => 0)) t)
        ≤ |∑ t ∈ range T, b t * pricePath (dealerS lam k khat b (fun _ => 0)) t| := neg_le_abs _
      _ ≤ ∑ t ∈ range T, |b t * pricePath (dealerS lam k khat b (fun _ => 0)) t| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ range T, B * (T * Sb) := sum_le_sum fun t ht => by
          rw [abs_mul]
          exact mul_le_mul (hb' t (by simpa using ht)) (hp t (by simpa using ht)) (abs_nonneg _) hB
      _ = T * (B * (T * Sb)) := by rw [sum_const, card_range, nsmul_eq_mul]
  linarith

/-- The insider's value over schedules bounded by `B` on the horizon: `sup { J(b) : |b_t| ≤ B, t < T }`. -/
noncomputable def insiderValue (Sig0 lam : ℝ) (k khat : ℕ → ℝ) (T : ℕ) (B : ℝ) : ℝ :=
  sSup ((fun b => insiderJ Sig0 lam k khat b T) '' {b : ℕ → ℝ | ∀ t < T, |b t| ≤ B})

/-- **Theorem S8.4(ii), insider's values, with no assumption that optimal schedules exist.** For every bound `B`
on the schedules, the insider's values in the Gauss and Radau economies differ by at most the explicit
`O(|d|³)` bound. -/
theorem eqhalt_ii_value_sup (W c d σ lam Sig0 : ℝ) (khat : ℕ → ℝ) (T : ℕ) (B : ℝ)
    (hW : 0 ≤ W) (hσ : σ ^ 2 = 1 / 3) (hσ0 : 0 ≤ σ) (hρ : |c| + |d| < 1) (hlam : 0 ≤ lam)
    (hSig0 : 0 ≤ Sig0) (hB : 0 ≤ B)
    (hεG : lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m| < 1)
    (hεR : lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m| < 1) :
    |insiderValue Sig0 lam (kG W c d σ) khat T B - insiderValue Sig0 lam (kR W c d) khat T B| ≤
      Sig0 * (T * B * (lam ^ 2 * T * (2 * W * |d| ^ 3 / (1 - (|c| + |d|)) ^ 4) * B /
        ((1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m|) *
          (1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m|)))) := by
  have hdenG : 0 < 1 - lam * ∑ m ∈ range (T - 1), |kG W c d σ m - khat m| := by linarith
  have hdenR : 0 < 1 - lam * ∑ m ∈ range (T - 1), |kR W c d m - khat m| := by linarith
  have hρ' : 0 < 1 - (|c| + |d|) := by linarith
  have hne : ({b : ℕ → ℝ | ∀ t < T, |b t| ≤ B}).Nonempty := ⟨fun _ => 0, fun t _ => by simpa using hB⟩
  refine (sSup_image_close _ hne _ _ _ ?_
    (insiderJ_bddAbove Sig0 lam (kG W c d σ) khat T B hlam hSig0 hB hεG)).2
  intro b hb
  have hb' : ∀ t < T, |b t| ≤ B := hb
  refine le_trans (eqhalt_ii_schedule W c d σ lam Sig0 khat b T B hW hσ hσ0 hρ hlam hSig0 hb' hεG hεR) ?_
  apply mul_le_mul_of_nonneg_left _ hSig0
  have hsum : ∑ t ∈ range T, |b t| ≤ T * B := by
    calc ∑ t ∈ range T, |b t| ≤ ∑ _t ∈ range T, B := sum_le_sum fun t ht => hb' t (by simpa using ht)
      _ = T * B := by rw [sum_const, card_range, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right hsum
  apply div_nonneg _ (mul_pos hdenG hdenR).le
  positivity

end Paper1Revision55b
