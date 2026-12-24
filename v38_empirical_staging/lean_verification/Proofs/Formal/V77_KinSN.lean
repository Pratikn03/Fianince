import Mathlib

/-!
# The numbers `s(N)` (Technical Appendix theorem `thm:kin_sN`)

Formalises the recursion, coefficient bounds, positivity, exact values, remainder bound, and
limit of `s(N)` from `T-thm:kin_sN`:
* `rho N n = (n - 2) * (N - n) * r^n / (N * (N + 1) - (N^2 - n^2) * r^n)` with `r = N / (N + 1)`.
* `denom_pos`: the denominator is strictly positive for `N ≥ 1`, `n ≥ 1`.
* `abs_rho_le_bound`: `|rho N n| ≤ (n - 2) / (n + 1)` for `N ≥ 1`, `n ≥ 3`.
* `abs_rho_le_tail`: `|rho N n| ≤ (n - 2) / (n + N)` for `N ≥ 1`, `n > N`, `n ≥ 3`.
* `Tseq N 0 = 1`, `Tseq N (k + 1) = -rho N (2 * k + 3) * Tseq N k`.
* `Cseq k = ∏ j ∈ Finset.range k, (2 * j + 1) / (2 * j + 4)` (matching `∏_{j=1}^k (2j-1)/(2j+2)`).
* `abs_Tseq_le_Cseq`: `|Tseq N k| ≤ Cseq k`.
* `hasSum_Cseq_tail`: `HasSum (fun i => Cseq (k + i)) (2 * (k + 1) * Cseq k)`.
* `hasSum_Cseq_pos`: `HasSum (fun k => Cseq (k + 1)) 1`.
* `sN_one`: `sN 1 = 0`.
* `sN_pos`: `0 < sN N` for `N ≥ 2`.
* `sN_three`: `sN 3 = 1 / 4`.
* `remainder_bound`: `∑' i, |Tseq N (k + 1 + i)| ≤ 2 * (k + 2) * |Tseq N (k + 1)|`.
* `tendsto_rho`: `Tendsto (fun N => rho N n) atTop (𝓝 ((n - 2) / (n + 1)))` for `n ≥ 3`.
* `tendsto_Tseq`: `Tendsto (fun N => Tseq N k) atTop (𝓝 ((-1)^k * Cseq k))`.
* `hasSum_alt_Cseq`: `HasSum (fun k => (-1)^k * Cseq k) (2 * (Real.sqrt 2 - 1))`.
* `tendsto_sN`: `Tendsto sN atTop (𝓝 (Real.sqrt 2 - 1))`.

Differences from the printed statement:
* The analytic part starts directly from the explicit series definition
  `s(N) = ((N - 1) / (2 * (N + 1))) * ∑' k, T_k` rather than from the Hermite-series dual
  derivation `c_1(N) = -E[g(V) sgn(V)]` in the first paragraph of the proof.
* The interval-arithmetic verification that `s(N)` is strictly increasing for `1 ≤ N ≤ 1151`
  and below `√2 - 1` there, and the five-digit decimal values of `s(2), s(5), s(10), s(100)`,
  are NOT formalised here (so the coverage-map status is `PARTIAL`).
-/

open Filter Topology Finset BigOperators

namespace V77KinSN

/-- `r(N) = N / (N + 1)`. -/
noncomputable def rN (N : ℕ) : ℝ := (N : ℝ) / ((N : ℝ) + 1)

/-- Denominator `N (N + 1) - (N^2 - n^2) r^n`. -/
noncomputable def denom (N n : ℕ) : ℝ :=
  (N : ℝ) * ((N : ℝ) + 1) - ((N : ℝ) ^ 2 - (n : ℝ) ^ 2) * (rN N) ^ n

/-- Coefficient `ρ_n(N) = (n - 2)(N - n) r^n / (N(N+1) - (N^2 - n^2) r^n)`. -/
noncomputable def rho (N n : ℕ) : ℝ :=
  ((n : ℝ) - 2) * ((N : ℝ) - (n : ℝ)) * (rN N) ^ n / denom N n

lemma rN_pos {N : ℕ} (hN : 1 ≤ N) : 0 < rN N := by
  unfold rN
  have h1 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  positivity

lemma rN_lt_one (N : ℕ) : rN N < 1 := by
  unfold rN
  have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [div_lt_one h1]
  linarith

lemma rN_pow_pos {N : ℕ} (hN : 1 ≤ N) (n : ℕ) : 0 < (rN N) ^ n :=
  pow_pos (rN_pos hN) n

lemma rN_pow_le_one (N n : ℕ) : (rN N) ^ n ≤ 1 :=
  pow_le_one₀ (by unfold rN; positivity) (rN_lt_one N).le

/-- Bernoulli-type bound: `r(N)^{-n} ≥ 1 + n / N`, i.e., `(1 + n/N) r(N)^n ≤ 1`. -/
lemma bernoulli_rN_pow {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    (1 + (n : ℝ) / (N : ℝ)) * (rN N) ^ n ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hinv : (rN N)⁻¹ = 1 + 1 / (N : ℝ) := by
    unfold rN
    field_simp
  have hbern : 1 + (n : ℝ) * (1 / (N : ℝ)) ≤ (1 + 1 / (N : ℝ)) ^ n :=
    one_add_mul_le_pow (by linarith [show 0 ≤ 1 / (N : ℝ) by positivity]) n
  have hpow : (1 + 1 / (N : ℝ)) ^ n = ((rN N) ^ n)⁻¹ := by
    rw [← hinv, inv_pow]
  rw [hpow] at hbern
  have hrpos : 0 < (rN N) ^ n := rN_pow_pos hN n
  have hmul : (1 + (n : ℝ) / (N : ℝ)) * (rN N) ^ n ≤ ((rN N) ^ n)⁻¹ * (rN N) ^ n := by
    apply mul_le_mul_of_nonneg_right _ hrpos.le
    convert hbern using 1; ring
  rw [inv_mul_cancel₀ hrpos.ne'] at hmul
  exact hmul

/-- The denominator `N(N+1) - (N^2 - n^2) r^n` is strictly positive for `N ≥ 1`, `n ≥ 1`. -/
theorem denom_pos {N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) : 0 < denom N n := by
  unfold denom
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrle : (rN N) ^ n ≤ 1 := rN_pow_le_one N n
  have hrpos : 0 < (rN N) ^ n := rN_pow_pos hN n
  by_cases hle : n ≤ N
  · have hnn : 0 ≤ (N : ℝ) ^ 2 - (n : ℝ) ^ 2 := by
      have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
      nlinarith
    have h1 : ((N : ℝ) ^ 2 - (n : ℝ) ^ 2) * (rN N) ^ n ≤ (N : ℝ) ^ 2 - (n : ℝ) ^ 2 :=
      mul_le_of_le_one_right hnn hrle
    nlinarith
  · have hlt : (N : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hle
    have hneg : ((N : ℝ) ^ 2 - (n : ℝ) ^ 2) * (rN N) ^ n < 0 := by
      apply mul_neg_of_neg_of_pos _ hrpos
      nlinarith
    nlinarith

/-- For `n > N` and `n ≥ 3`, `|ρ_n(N)| ≤ (n - 2) / (n + N)`. -/
theorem abs_rho_le_tail {N n : ℕ} (hN : 1 ≤ N) (hn3 : 3 ≤ n) (hgt : N < n) :
    |rho N n| ≤ ((n : ℝ) - 2) / ((n : ℝ) + (N : ℝ)) := by
  unfold rho
  have hdpos : 0 < denom N n := denom_pos hN (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hgtn : (N : ℝ) < (n : ℝ) := by exact_mod_cast hgt
  have hrpos : 0 < (rN N) ^ n := rN_pow_pos hN n
  have hnum_abs : |((n : ℝ) - 2) * ((N : ℝ) - (n : ℝ)) * (rN N) ^ n| =
      ((n : ℝ) - 2) * ((n : ℝ) - (N : ℝ)) * (rN N) ^ n := by
    rw [abs_of_neg]
    · ring
    · have h1 : 0 < (n : ℝ) - 2 := by linarith
      have h2 : (N : ℝ) - (n : ℝ) < 0 := by linarith
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 h2) hrpos
  rw [abs_div, abs_of_pos hdpos, hnum_abs]
  have hd_ge : ((n : ℝ) ^ 2 - (N : ℝ) ^ 2) * (rN N) ^ n ≤ denom N n := by
    unfold denom; nlinarith
  have hfac_pos : 0 < ((n : ℝ) ^ 2 - (N : ℝ) ^ 2) * (rN N) ^ n := by
    apply mul_pos _ hrpos; nlinarith
  calc ((n : ℝ) - 2) * ((n : ℝ) - (N : ℝ)) * (rN N) ^ n / denom N n
      ≤ ((n : ℝ) - 2) * ((n : ℝ) - (N : ℝ)) * (rN N) ^ n /
          (((n : ℝ) ^ 2 - (N : ℝ) ^ 2) * (rN N) ^ n) := by
        apply div_le_div_of_nonneg_left _ hfac_pos hd_ge
        have h1 : 0 ≤ (n : ℝ) - 2 := by linarith
        have h2 : 0 ≤ (n : ℝ) - (N : ℝ) := by linarith
        exact mul_nonneg (mul_nonneg h1 h2) hrpos.le
    _ = ((n : ℝ) - 2) / ((n : ℝ) + (N : ℝ)) := by
        have hdiff : (n : ℝ) - (N : ℝ) ≠ 0 := by linarith
        have hsum : (n : ℝ) + (N : ℝ) ≠ 0 := by linarith
        have hfac : (n : ℝ) ^ 2 - (N : ℝ) ^ 2 = ((n : ℝ) - (N : ℝ)) * ((n : ℝ) + (N : ℝ)) := by ring
        rw [hfac]
        field_simp [hdiff, hsum, hrpos.ne']

/-- The printed bound: `|ρ_n(N)| ≤ (n - 2) / (n + 1)` for all `N ≥ 1` and `n ≥ 3`. -/
theorem abs_rho_le_bound {N n : ℕ} (hN : 1 ≤ N) (hn3 : 3 ≤ n) :
    |rho N n| ≤ ((n : ℝ) - 2) / ((n : ℝ) + 1) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  by_cases hle : n ≤ N
  · unfold rho
    have hdpos : 0 < denom N n := denom_pos hN (by omega)
    have hrpos : 0 < (rN N) ^ n := rN_pow_pos hN n
    have hler : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
    have hnum_nn : 0 ≤ ((n : ℝ) - 2) * ((N : ℝ) - (n : ℝ)) * (rN N) ^ n := by
      have h1 : 0 ≤ (n : ℝ) - 2 := by linarith
      have h2 : 0 ≤ (N : ℝ) - (n : ℝ) := by linarith
      positivity
    rw [abs_div, abs_of_pos hdpos, abs_of_nonneg hnum_nn]
    rw [div_le_div_iff₀ hdpos (by linarith)]
    have hb := bernoulli_rN_pow hN n
    -- Equivalent to r^n (N - n)(N + 2n + 1) ≤ N(N + 1)
    have hdiff : ((N : ℝ) + 1) * ((N : ℝ) + (n : ℝ)) -
        ((N : ℝ) - (n : ℝ)) * ((N : ℝ) + 2 * (n : ℝ) + 1) = 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) := by ring
    have hineq1 : ((N : ℝ) - (n : ℝ)) * ((N : ℝ) + 2 * (n : ℝ) + 1) ≤
        ((N : ℝ) + 1) * ((N : ℝ) + (n : ℝ)) := by nlinarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hineq2 : ((N : ℝ) + (n : ℝ)) * (rN N) ^ n ≤ (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hb hNpos.le
      have : (N : ℝ) * ((1 + (n : ℝ) / (N : ℝ)) * (rN N) ^ n) =
          ((N : ℝ) + (n : ℝ)) * (rN N) ^ n := by field_simp [hNpos.ne']
      linarith
    have hmain : (rN N) ^ n * ((N : ℝ) - (n : ℝ)) * ((N : ℝ) + 2 * (n : ℝ) + 1) ≤
        (N : ℝ) * ((N : ℝ) + 1) := by
      calc (rN N) ^ n * ((N : ℝ) - (n : ℝ)) * ((N : ℝ) + 2 * (n : ℝ) + 1)
          = (rN N) ^ n * (((N : ℝ) - (n : ℝ)) * ((N : ℝ) + 2 * (n : ℝ) + 1)) := by ring
        _ ≤ (rN N) ^ n * (((N : ℝ) + 1) * ((N : ℝ) + (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hineq1 hrpos.le
        _ = ((N : ℝ) + 1) * (((N : ℝ) + (n : ℝ)) * (rN N) ^ n) := by ring
        _ ≤ ((N : ℝ) + 1) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hineq2 (by linarith)
        _ = (N : ℝ) * ((N : ℝ) + 1) := by ring
    unfold denom
    have hgoal : ((n : ℝ) - 2) *
        ((rN N) ^ n * ((N : ℝ) - (n : ℝ)) * ((N : ℝ) + 2 * (n : ℝ) + 1) -
          (N : ℝ) * ((N : ℝ) + 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  · have hgt : N < n := Nat.lt_of_not_ge hle
    calc |rho N n| ≤ ((n : ℝ) - 2) / ((n : ℝ) + (N : ℝ)) := abs_rho_le_tail hN hn3 hgt
      _ ≤ ((n : ℝ) - 2) / ((n : ℝ) + 1) := by
          apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

/-- Strict inequality `|ρ_3(N)| < 1/4` for all `N ≥ 1`. -/
lemma abs_rho_three_lt {N : ℕ} (hN : 1 ≤ N) : |rho N 3| < 1 / 4 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h3 : (3 : ℝ) ≤ 3 := le_rfl
  by_cases hle : 3 ≤ N
  · unfold rho
    have hdpos : 0 < denom N 3 := denom_pos hN (by omega)
    have hrpos : 0 < (rN N) ^ 3 := rN_pow_pos hN 3
    have hler : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
    have hnum_nn : 0 ≤ ((3 : ℝ) - 2) * ((N : ℝ) - 3) * (rN N) ^ 3 := by
      nlinarith
    push_cast
    rw [abs_div, abs_of_pos hdpos, abs_of_nonneg hnum_nn]
    rw [div_lt_div_iff₀ hdpos (by norm_num)]
    have hb := bernoulli_rN_pow hN 3
    have hineq2 : ((N : ℝ) + 3) * (rN N) ^ 3 ≤ (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hb hNpos.le
      have : (N : ℝ) * ((1 + (3 : ℝ) / (N : ℝ)) * (rN N) ^ 3) =
          ((N : ℝ) + 3) * (rN N) ^ 3 := by field_simp [hNpos.ne']
      linarith
    have hineq1 : ((N : ℝ) - 3) * ((N : ℝ) + 7) < ((N : ℝ) + 1) * ((N : ℝ) + 3) := by nlinarith
    have hmain : (rN N) ^ 3 * ((N : ℝ) - 3) * ((N : ℝ) + 7) < (N : ℝ) * ((N : ℝ) + 1) := by
      calc (rN N) ^ 3 * ((N : ℝ) - 3) * ((N : ℝ) + 7)
          = (rN N) ^ 3 * (((N : ℝ) - 3) * ((N : ℝ) + 7)) := by ring
        _ < (rN N) ^ 3 * (((N : ℝ) + 1) * ((N : ℝ) + 3)) :=
            mul_lt_mul_of_pos_left hineq1 hrpos
        _ = ((N : ℝ) + 1) * (((N : ℝ) + 3) * (rN N) ^ 3) := by ring
        _ ≤ ((N : ℝ) + 1) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hineq2 (by linarith)
        _ = (N : ℝ) * ((N : ℝ) + 1) := by ring
    unfold denom
    norm_num at hmain ⊢
    linarith
  · have hlt : N < 3 := Nat.lt_of_not_ge hle
    interval_cases N
    · -- N = 1
      unfold rho denom rN; norm_num
    · -- N = 2
      unfold rho denom rN; norm_num

/-- The dominating sequence `C_k = ∏_{j=1}^k (2j-1)/(2j+2)`. -/
noncomputable def Cseq : ℕ → ℝ
  | 0 => 1
  | k + 1 => ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 4)) * Cseq k

/-- The terms `T_k(N)` of `T-thm:kin_sN`. -/
noncomputable def Tseq (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => -rho N (2 * k + 3) * Tseq N k

/-- The sequence `s(N) = ((N - 1) / (2(N + 1))) ∑_{k ≥ 0} T_k(N)`. -/
noncomputable def sN (N : ℕ) : ℝ :=
  (((N : ℝ) - 1) / (2 * ((N : ℝ) + 1))) * ∑' k, Tseq N k

lemma Cseq_pos : ∀ k, 0 < Cseq k
  | 0 => by simp [Cseq]
  | k + 1 => by
    simp only [Cseq]
    exact mul_pos (by positivity) (Cseq_pos k)

/-- Telescoping identity: `S_k - S_{k+1} = C_k` where `S_k = 2(k+1) C_k`. -/
lemma Cseq_telescope (k : ℕ) :
    2 * ((k : ℝ) + 1) * Cseq k - 2 * ((k : ℝ) + 2) * Cseq (k + 1) = Cseq k := by
  simp only [Cseq]
  have hd : (2 * (k : ℝ) + 4) ≠ 0 := by positivity
  field_simp [hd]
  ring

/-- Ratio bound: `C_{k+1} / C_k = (2k+1)/(2k+4)`. -/
lemma Cseq_succ (k : ℕ) :
    Cseq (k + 1) = ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 4)) * Cseq k := rfl

/-- Closed-form domination of `C_k`: `(k + 1) * C_k ≤ 1 / √(k + 1)`? Actually prove `S_k → 0`
using `C_{k+1}/C_k = 1 - 3/(2k+4)` so `S_{k+1}/S_k = (2k+1)/(2k+2) = 1 - 1/(2k+2)`. -/
lemma Sseq_succ (k : ℕ) :
    2 * ((k : ℝ) + 2) * Cseq (k + 1) =
      ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) * (2 * ((k : ℝ) + 1) * Cseq k) := by
  simp only [Cseq]
  have hd1 : (2 * (k : ℝ) + 4) ≠ 0 := by positivity
  have hd2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hd1, hd2]
  ring

/-- Elementary square bound: `(S_k)^2 ≤ 4 / (k + 1)`. -/
lemma Sseq_sq_le (k : ℕ) :
    (2 * ((k : ℝ) + 1) * Cseq k) ^ 2 ≤ 4 / ((k : ℝ) + 1) := by
  induction k with
  | zero => simp [Cseq]; norm_num
  | succ k ih =>
    have hstep := Sseq_succ k
    push_cast
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring, hstep, mul_pow]
    have hrat : ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 ≤
        ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      have hd1 : 0 < (2 * (k : ℝ) + 2) ^ 2 := by positivity
      have hd2 : 0 < (k : ℝ) + 2 := by positivity
      rw [div_pow, div_le_div_iff₀ hd1 hd2]
      nlinarith
    calc ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)) ^ 2 * (2 * ((k : ℝ) + 1) * Cseq k) ^ 2
        ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * (4 / ((k : ℝ) + 1)) := by
          apply mul_le_mul hrat ih (sq_nonneg _) (by positivity)
      _ = 4 / ((k : ℝ) + 2) := by
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk1]

lemma tendsto_Sseq_zero :
    Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 1) * Cseq k) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k : ℕ => (2 * ((k : ℝ) + 1) * Cseq k) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => sq_nonneg _) Sseq_sq_le ?_
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [div_eq_mul_inv, mul_comm] using h.const_mul 4
  have habs := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_zero, Function.comp_def] at habs
  refine habs.congr fun k => ?_
  rw [Real.sqrt_sq]
  have hc := Cseq_pos k
  positivity

/-- Exact tail sum: `∑_{i ≥ 0} C_{k+i} = 2(k+1) C_k`. -/
theorem hasSum_Cseq_tail (k : ℕ) :
    HasSum (fun i => Cseq (k + i)) (2 * ((k : ℝ) + 1) * Cseq k) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => (Cseq_pos (k + i)).le)]
  have hpart : ∀ n, ∑ i ∈ range n, Cseq (k + i) =
      2 * ((k : ℝ) + 1) * Cseq k - 2 * (((k + n : ℕ) : ℝ) + 1) * Cseq (k + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      have ht := Cseq_telescope (k + n)
      have hCeq : Cseq (k + (n + 1)) = Cseq (k + n + 1) := by congr 1
      rw [hCeq]
      push_cast at ht ⊢
      linarith [ht]
  simp_rw [hpart]
  have hshift : Tendsto (fun n => 2 * (((k + n : ℕ) : ℝ) + 1) * Cseq (k + n)) atTop (𝓝 0) := by
    have := tendsto_Sseq_zero.comp (tendsto_add_atTop_nat k)
    simpa [Function.comp_def, Nat.add_comm] using this
  simpa using tendsto_const_nhds.sub hshift

/-- Exact sum `∑_{k ≥ 1} C_k = 1`. -/
theorem hasSum_Cseq_pos : HasSum (fun k => Cseq (k + 1)) 1 := by
  have h := hasSum_Cseq_tail 1
  have hC1 : 2 * (((1 : ℕ) : ℝ) + 1) * Cseq 1 = 1 := by
    simp [Cseq]
    norm_num
  rw [hC1] at h
  simpa [Nat.add_comm] using h

theorem summable_Cseq : Summable Cseq := by
  have h := (hasSum_Cseq_tail 0).summable
  simpa using h

theorem abs_Tseq_le_Cseq {N : ℕ} (hN : 1 ≤ N) : ∀ k, |Tseq N k| ≤ Cseq k
  | 0 => by simp [Tseq, Cseq]
  | k + 1 => by
    simp only [Tseq, Cseq, abs_mul, abs_neg]
    have hr := abs_rho_le_bound hN (show 3 ≤ 2 * k + 3 by omega)
    have hr' : |rho N (2 * k + 3)| ≤ (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 4) := by
      push_cast at hr
      convert hr using 2 <;> ring
    exact mul_le_mul hr' (abs_Tseq_le_Cseq hN k) (abs_nonneg _) (by positivity)

theorem summable_abs_Tseq {N : ℕ} (hN : 1 ≤ N) : Summable (fun k => |Tseq N k|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (abs_Tseq_le_Cseq hN) summable_Cseq

theorem summable_Tseq {N : ℕ} (hN : 1 ≤ N) : Summable (Tseq N) :=
  (summable_abs_Tseq hN).of_abs

/-- Remainder bound: `∑_{i ≥ 0} |T_{k+1+i}(N)| ≤ 2(k+2) |T_{k+1}(N)|`. -/
theorem remainder_bound {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∑' i, |Tseq N (k + 1 + i)| ≤ 2 * ((k : ℝ) + 2) * |Tseq N (k + 1)| := by
  have hterm : ∀ i, |Tseq N (k + 1 + i)| ≤ |Tseq N (k + 1)| * (Cseq (k + 1 + i) / Cseq (k + 1)) := by
    intro i
    induction i with
    | zero =>
      simp only [Nat.add_zero]
      rw [div_self (Cseq_pos (k + 1)).ne', mul_one]
    | succ i ih =>
      have hidx : k + 1 + (i + 1) = (k + 1 + i) + 1 := by omega
      have hstep : |Tseq N ((k + 1 + i) + 1)| =
          |rho N (2 * (k + 1 + i) + 3)| * |Tseq N (k + 1 + i)| := by
        simp only [Tseq, abs_mul, abs_neg]
      rw [hidx, hstep]
      have hr := abs_rho_le_bound hN (show 3 ≤ 2 * (k + 1 + i) + 3 by omega)
      have hr' : |rho N (2 * (k + 1 + i) + 3)| ≤
          (2 * ((k + 1 + i : ℕ) : ℝ) + 1) / (2 * ((k + 1 + i : ℕ) : ℝ) + 4) := by
        have h1 : (((2 * (k + 1 + i) + 3 : ℕ) : ℝ) - 2) = 2 * ((k + 1 + i : ℕ) : ℝ) + 1 := by
          push_cast; ring
        have h2 : (((2 * (k + 1 + i) + 3 : ℕ) : ℝ) + 1) = 2 * ((k + 1 + i : ℕ) : ℝ) + 4 := by
          push_cast; ring
        rw [h1, h2] at hr
        exact hr
      calc |rho N (2 * (k + 1 + i) + 3)| * |Tseq N (k + 1 + i)|
          ≤ ((2 * ((k + 1 + i : ℕ) : ℝ) + 1) / (2 * ((k + 1 + i : ℕ) : ℝ) + 4)) *
              (|Tseq N (k + 1)| * (Cseq (k + 1 + i) / Cseq (k + 1))) :=
            mul_le_mul hr' ih (abs_nonneg _) (by positivity)
        _ = |Tseq N (k + 1)| * (Cseq ((k + 1 + i) + 1) / Cseq (k + 1)) := by
            rw [Cseq_succ (k + 1 + i)]; ring
  have hsum_rhs : HasSum (fun i => |Tseq N (k + 1)| * (Cseq (k + 1 + i) / Cseq (k + 1)))
      (2 * ((k : ℝ) + 2) * |Tseq N (k + 1)|) := by
    have htail := hasSum_Cseq_tail (k + 1)
    have hscaled := (htail.div_const (Cseq (k + 1))).mul_left |Tseq N (k + 1)|
    convert hscaled using 1
    have hne : Cseq (k + 1) ≠ 0 := (Cseq_pos (k + 1)).ne'
    push_cast
    field_simp [hne]
    ring
  have hsum_lhs : Summable (fun i => |Tseq N (k + 1 + i)|) :=
    (summable_abs_Tseq hN).comp_injective (fun _ _ h => by omega)
  exact hsum_lhs.tsum_le_tsum hterm hsum_rhs.summable |>.trans_eq hsum_rhs.tsum_eq

/-- `s(1) = 0`. -/
theorem sN_one : sN 1 = 0 := by
  unfold sN; norm_num

/-- `s(3) = 1/4`. -/
theorem sN_three : sN 3 = 1 / 4 := by
  have hrho3 : rho 3 3 = 0 := by unfold rho; norm_num
  have hTzero : ∀ k, Tseq 3 (k + 1) = 0 := by
    intro k
    induction k with
    | zero => simp [Tseq, hrho3]
    | succ k ih => rw [Tseq, ih, mul_zero]
  have htsum : ∑' k, Tseq 3 k = 1 := by
    rw [tsum_eq_single 0]
    · simp [Tseq]
    · intro k hk
      cases k with
      | zero => exact absurd rfl hk
      | succ k => exact hTzero k
  unfold sN
  rw [htsum]
  norm_num

/-- `s(N) > 0` for all `N ≥ 2`. -/
theorem sN_pos {N : ℕ} (hN : 2 ≤ N) : 0 < sN N := by
  have hN1 : 1 ≤ N := by omega
  unfold sN
  apply mul_pos
  · have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    apply div_pos <;> linarith
  · have hs := summable_Tseq hN1
    have hsplit : ∑' k, Tseq N k = 1 + ∑' k, Tseq N (k + 1) := by
      have := hs.tsum_eq_zero_add
      simpa [Tseq] using this
    rw [hsplit]
    have htail_abs : ∑' k, |Tseq N (k + 1)| < 1 := by
      have h1 : |Tseq N 1| < Cseq 1 := by
        simp only [Tseq, Cseq, abs_neg, mul_one]
        norm_num
        exact abs_rho_three_lt hN1
      have hle : ∀ k, |Tseq N (k + 1)| ≤ Cseq (k + 1) := fun k => abs_Tseq_le_Cseq hN1 (k + 1)
      have hsum_l : Summable (fun k => |Tseq N (k + 1)|) :=
        (summable_abs_Tseq hN1).comp_injective (fun _ _ h => by omega)
      have hsum_r : Summable (fun k => Cseq (k + 1)) := hasSum_Cseq_pos.summable
      calc ∑' k, |Tseq N (k + 1)|
          < ∑' k, Cseq (k + 1) := hsum_l.tsum_lt_tsum (i := 0) hle h1 hsum_r
        _ = 1 := hasSum_Cseq_pos.tsum_eq
    have hneg_lt : -(∑' k, Tseq N (k + 1)) ≤ ∑' k, |Tseq N (k + 1)| := by
      have hs_tail : Summable (fun k => ‖Tseq N (k + 1)‖) := by
        have h := (summable_abs_Tseq hN1).comp_injective (fun a b (hab : a + 1 = b + 1) => by omega)
        simpa [Function.comp_def, Real.norm_eq_abs] using h
      have h1 : |∑' k, Tseq N (k + 1)| ≤ ∑' k, |Tseq N (k + 1)| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs_tail
      linarith [(abs_le.mp h1).1]
    linarith

/-- For fixed `n`, `r(N)^n → 1` as `N → ∞`. -/
lemma tendsto_rN_pow (n : ℕ) : Tendsto (fun N => (rN N) ^ n) atTop (𝓝 1) := by
  have hr : Tendsto rN atTop (𝓝 1) := by
    have heq : ∀ᶠ N : ℕ in atTop, rN N = 1 - 1 / ((N : ℝ) + 1) := by
      filter_upwards with N
      unfold rN
      have hd : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hd]; ring
    rw [tendsto_congr' heq]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa using hr.pow n

/-- For fixed `n`, `ρ_n(N) → (n - 2) / (n + 1)` as `N → ∞`. -/
theorem tendsto_rho (n : ℕ) :
    Tendsto (fun N => rho N n) atTop (𝓝 (((n : ℝ) - 2) / ((n : ℝ) + 1))) := by
  have hnum : Tendsto (fun N : ℕ => ((n : ℝ) - 2) * (1 - (n : ℝ) / (N : ℝ)) * (rN N) ^ n)
      atTop (𝓝 ((n : ℝ) - 2)) := by
    have hdiv : Tendsto (fun N : ℕ => (n : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hmid : Tendsto (fun N : ℕ => 1 - (n : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    simpa using ((tendsto_const_nhds.mul hmid).mul (tendsto_rN_pow n))
  have hgeom : Tendsto (fun N : ℕ => (N : ℝ) * (1 - (rN N) ^ n)) atTop (𝓝 (n : ℝ)) := by
    have hr1 : Tendsto rN atTop (𝓝 1) := by
      simpa using tendsto_rN_pow 1
    have hsum : Tendsto (fun N : ℕ => ∑ j ∈ range n, (rN N) ^ j) atTop (𝓝 (n : ℝ)) := by
      have h := tendsto_finsetSum (range n) (fun j _ => tendsto_rN_pow j)
      simpa using h
    have hfac : ∀ᶠ N : ℕ in atTop,
        (N : ℝ) * (1 - (rN N) ^ n) = rN N * ∑ j ∈ range n, (rN N) ^ j := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hgs := geom_sum_mul (rN N) n
      have h1r : 1 - rN N = 1 / ((N : ℝ) + 1) := by
        unfold rN
        have hd : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hd]; ring
      have hN1r : (N : ℝ) * (1 - rN N) = rN N := by
        rw [h1r]; unfold rN; ring
      calc (N : ℝ) * (1 - (rN N) ^ n)
          = (N : ℝ) * ((1 - rN N) * ∑ j ∈ range n, (rN N) ^ j) := by
              congr 1; linarith
        _ = ((N : ℝ) * (1 - rN N)) * ∑ j ∈ range n, (rN N) ^ j := by ring
        _ = rN N * ∑ j ∈ range n, (rN N) ^ j := by rw [hN1r]
    rw [tendsto_congr' hfac]
    simpa using hr1.mul hsum
  have hden : Tendsto (fun N : ℕ => 1 + (N : ℝ) * (1 - (rN N) ^ n) +
      ((n : ℝ) ^ 2 / (N : ℝ)) * (rN N) ^ n) atTop (𝓝 ((n : ℝ) + 1)) := by
    have hlast : Tendsto (fun N : ℕ => ((n : ℝ) ^ 2 / (N : ℝ)) * (rN N) ^ n) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ => (n : ℝ) ^ 2 / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using hdiv.mul (tendsto_rN_pow n)
    have hsum := (tendsto_const_nhds (x := (1 : ℝ))).add hgeom |>.add hlast
    convert hsum using 1
    ring
  have heq : ∀ᶠ N : ℕ in atTop,
      rho N n = (((n : ℝ) - 2) * (1 - (n : ℝ) / (N : ℝ)) * (rN N) ^ n) /
        (1 + (N : ℝ) * (1 - (rN N) ^ n) + ((n : ℝ) ^ 2 / (N : ℝ)) * (rN N) ^ n) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    unfold rho denom
    field_simp [hNne]
    ring
  rw [tendsto_congr' heq]
  exact hnum.div hden (by positivity)

/-- For fixed `k`, `T_k(N) → (-1)^k C_k` as `N → ∞`. -/
theorem tendsto_Tseq (k : ℕ) :
    Tendsto (fun N => Tseq N k) atTop (𝓝 ((-1 : ℝ) ^ k * Cseq k)) := by
  induction k with
  | zero => simp [Tseq, Cseq]
  | succ k ih =>
    simp only [Tseq, Cseq]
    have hr := tendsto_rho (2 * k + 3)
    have hlim := hr.neg.mul ih
    convert hlim using 1
    push_cast
    ring

/-- Identification of `C_k` with the scaled Catalan number `catalan k / 4^k`. -/
lemma Cseq_eq_catalan : ∀ k, Cseq k = (catalan k : ℝ) / (4 : ℝ) ^ k
  | 0 => by simp [Cseq, catalan_zero]
  | k + 1 => by
    rw [Cseq_succ, Cseq_eq_catalan k]
    have hrec_nat : (k + 2) * catalan (k + 1) = (4 * k + 2) * catalan k := by
      have h1 := catalan_eq_centralBinom_div k
      have h2 := catalan_eq_centralBinom_div (k + 1)
      have hcb := Nat.succ_mul_centralBinom_succ k
      have hd1 : k + 1 ∣ Nat.centralBinom k := by
        have := Nat.centralBinom_eq_two_mul_choose k
        exact Nat.succ_dvd_centralBinom k
      have hd2 : k + 2 ∣ Nat.centralBinom (k + 1) := Nat.succ_dvd_centralBinom (k + 1)
      have hm1 : (k + 1) * catalan k = Nat.centralBinom k := by
        rw [h1]; exact Nat.mul_div_cancel' hd1
      have hm2 : (k + 2) * catalan (k + 1) = Nat.centralBinom (k + 1) := by
        rw [h2]; exact Nat.mul_div_cancel' hd2
      have : (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * ((4 * k + 2) * catalan k) := by
        rw [hm2, hcb, ← hm1]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) this
    have hrec_r : ((k : ℝ) + 2) * (catalan (k + 1) : ℝ) = (4 * (k : ℝ) + 2) * (catalan k : ℝ) := by
      exact_mod_cast hrec_nat
    have hd1 : (2 * (k : ℝ) + 4) ≠ 0 := by positivity
    have hd2 : (4 : ℝ) ^ k ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hd1, hd2]
    linarith

/-- Exact alternating Catalan sum: `∑_{k ≥ 0} (-1)^k C_k = 2 (√2 - 1)`. -/
theorem hasSum_alt_Cseq :
    HasSum (fun k => (-1 : ℝ) ^ k * Cseq k) (2 * (Real.sqrt 2 - 1)) := by
  set a : ℕ → ℝ := fun k => (-1 : ℝ) ^ k * Cseq k
  have ha_abs : Summable (fun k => ‖a k‖) := by
    convert summable_Cseq using 1
    ext k
    simp [a, Real.norm_eq_abs, abs_of_pos (Cseq_pos k)]
  have ha_sum : Summable a := ha_abs.of_norm
  set S : ℝ := ∑' k, a k
  have hcauchy : S * S = ∑' k, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, a ij.1 * a ij.2 :=
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_abs ha_abs
  have hanti : ∀ k, ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, a ij.1 * a ij.2 = -4 * a (k + 1) := by
    intro k
    have h1 : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
        a ij.1 * a ij.2 = (-1 : ℝ) ^ k * (Cseq ij.1 * Cseq ij.2) := by
      intro ij hij
      have hsum : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      simp only [a]
      rw [← hsum, pow_add]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    have hcat : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, Cseq ij.1 * Cseq ij.2 = 4 * Cseq (k + 1) := by
      have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
          Cseq ij.1 * Cseq ij.2 = ((catalan ij.1 * catalan ij.2 : ℕ) : ℝ) / (4 : ℝ) ^ k := by
        intro ij hij
        have hsum : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [Cseq_eq_catalan, Cseq_eq_catalan, div_mul_div_comm, ← pow_add, hsum]
        push_cast; rfl
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      rw [Cseq_eq_catalan (k + 1), pow_succ]
      have hcs : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, catalan ij.1 * catalan ij.2 = catalan (k + 1) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j)]
        rw [catalan_succ k, Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (k - i))]
      have hcs_r : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, ((catalan ij.1 * catalan ij.2 : ℕ) : ℝ) =
          (catalan (k + 1) : ℝ) := by exact_mod_cast hcs
      rw [hcs_r]
      have hp : (4 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hp]
    rw [hcat]
    simp only [a, pow_succ]
    ring
  simp_rw [hanti] at hcauchy
  have hshift : ∑' k, a (k + 1) = S - 1 := by
    have h := ha_sum.tsum_eq_zero_add
    have ha0 : a 0 = 1 := by simp [a, Cseq]
    rw [ha0] at h
    exact eq_sub_of_add_eq' h.symm
  rw [tsum_mul_left, hshift] at hcauchy
  have hS_pos : 0 ≤ S := by
    have hpair : ∀ m, 0 ≤ a (2 * m) + a (2 * m + 1) := by
      intro m
      simp only [a, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, mul_neg, neg_mul]
      rw [Cseq_succ]
      have hle : (2 * ((2 * m : ℕ) : ℝ) + 1) / (2 * ((2 * m : ℕ) : ℝ) + 4) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hc := Cseq_pos (2 * m)
      nlinarith
    have hsum_even : ∀ n, 0 ≤ ∑ k ∈ range (2 * n), a k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, sum_range_succ, sum_range_succ]
        linarith [hpair n]
    have ht : Tendsto (fun n => ∑ k ∈ range (2 * n), a k) atTop (𝓝 S) :=
      ha_sum.hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono (fun n => by omega : ∀ n, n ≤ 2 * n) tendsto_id)
    exact ge_of_tendsto' ht hsum_even
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hSeq : S = 2 * (Real.sqrt 2 - 1) := by nlinarith
  rw [← hSeq]
  exact ha_sum.hasSum

/-- **Theorem `T-thm:kin_sN` limit**: `lim_{N → ∞} s(N) = √2 - 1`. -/
theorem tendsto_sN : Tendsto sN atTop (𝓝 (Real.sqrt 2 - 1)) := by
  have htsum : Tendsto (fun N => ∑' k, Tseq N k) atTop (𝓝 (2 * (Real.sqrt 2 - 1))) := by
    rw [← hasSum_alt_Cseq.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence summable_Cseq tendsto_Tseq ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN k
    simpa [Real.norm_eq_abs] using abs_Tseq_le_Cseq hN k
  have hpref : Tendsto (fun N : ℕ => ((N : ℝ) - 1) / (2 * ((N : ℝ) + 1))) atTop (𝓝 (1 / 2)) := by
    have heq : ∀ᶠ N : ℕ in atTop,
        ((N : ℝ) - 1) / (2 * ((N : ℝ) + 1)) = (1 / 2) * (1 - 2 / ((N : ℝ) + 1)) := by
      filter_upwards with N
      have hd : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hd]; ring
    rw [tendsto_congr' heq]
    have hdiv : Tendsto (fun N : ℕ => 2 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_inv, mul_comm] using h.const_mul 2
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    rw [sub_zero] at hsub
    have hmul := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hsub
    rwa [mul_one] at hmul
  have h := hpref.mul htsum
  rw [show (1 / 2 : ℝ) * (2 * (Real.sqrt 2 - 1)) = Real.sqrt 2 - 1 by ring] at h
  exact h

end V77KinSN
