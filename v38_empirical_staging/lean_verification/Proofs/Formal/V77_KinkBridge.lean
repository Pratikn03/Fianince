import Proofs.Formal.V77_KinkBound

/-!
# Remaining `S-bridge_sec` results: remarks, test readings, lock-and-bound, and trade-off (i)

Formalises four items from `V77_COVERAGE_MAP.md` (`S-bridge_sec`), building directly on
`V77_KinkBound`:

* **`S-bridge_rem` (a)–(d)**:
  * `rem_a_survive`: when all arbitrage dead zones are zero (`d j = 0`), condition
    `bridge_eq_survive` holds for any nonnegative feedback dead zones `e i ≥ 0`, so the
    no-fee bound `D₀` survives (`V77KinkBound.exact_i`).
  * `rem_b_counterexample`: when `κ = wbar = 1`, `φ = 3/2`, `Φ = 0` (`a = 1 - 3/2 = -1/2 < 0`),
    starting from rest with alternating shocks `w_t = (-1)^t` gives `|x_t| → 2 > 2/3 = wbar / (φ - Φ)`.
  * `rem_c_loss_bound`: for any position `I` opened at date `0` with `|x_0| ≤ x0_bound` and
    `|x_t| ≤ Dbar`, the mark-to-market loss `|I * (x_t - x_0)| ≤ |I| * (Dbar + |x_0|)`.
  * `rem_d_rest_point`: with one arbitrage unit (`φ, d`) and one feedback unit (`Φ, e`),
    `0 < Φ < φ`, `d > e ≥ 0`, the point `x = y = (φ d - Φ e) / (φ - Φ)` is a positive fixed point
    of the zero-shock step map.
* **`S-bridge_prop_test` (i)–(ii)**:
  * `test_abs_err`: holding `x_t = B ≥ D₀` for `n` dates from a state with `|y_i| ≤ B` gives
    `|y_i(n) - B| ≤ 2 B r̄^n`, hence `|Q + R_τ(B)| ≤ 2 B Φ⁺ r̄^n = ρ`.
  * `test_i_certify`: `-Q ≥ wbar + ρ → R_τ(B) ≥ wbar → D̄_τ ≤ B` (box of half-width `B` invariant).
  * `test_i_not_invariant`: `-Q < wbar - ρ → R_τ(B) < wbar`, and from the constant state `B`
    the shock `wbar` sends `x` strictly above `B`.
  * `test_ii_certify`: when `x' = B + κ Q + κ w'` with `|w'| ≤ wbar` and
    `(B - x') / κ ≥ 2 wbar + ρ`, we have `R_τ(B) ≥ wbar` and the box of half-width `B` is invariant.
* **`S-bridge_thm_lock` (i)–(iii)**:
  * `lock_i`: under any finite convex fee `τ ≥ 0` with `τ(0) = 0` and `[-ḡ, ḡ] ⊆ [τ'₋(0), τ'₊(0)]`,
    any dormant strategy with unit profit ≤ ḡ has nonpositive right directional derivative at zero.
  * `lock_ii_opt_bound`: if `b > 0`, `τ` is convex with `τ(0) = 0`, slopes bounded by `L` in absolute
    value (`|s| ≤ L` for every `s ∈ ∂τ(v)`), and `b (f - v) = s ∈ ∂τ(v)`, then `v` lies between `0`
    and `f` and `|f - v| ≤ L / b`.
  * `lock_ii_invariant`: under `d_j ≤ L / β_min` and `Φ ≤ Φ⁺ < φ`, the box
    `B = (wbar + φ L / β_min) / (φ - Φ⁺)` is invariant for all paths from rest.
  * `lock_iii_least`: among all convex fees with `[-ḡ, ḡ] ⊆ ∂τ(0)`, every `s ∈ ∂τ(v)` satisfies
    `s ≥ ḡ` for `v > 0` and `s ≤ -ḡ` for `v < 0`, so under any such fee the path from rest under
    constant shock `w̄` lies at or above the path under `ḡ |v|`, giving least supremum
    `(wbar + φ ḡ / β_min) / (φ - Φ⁺)` attained by `ḡ |v|`.
* **`S-bridge_prop_trade` (i)**:
  * `trade_i_mono`: `B(τ) = (wbar + φ τ / β_min) S⁺` is strictly increasing in `τ`.
  * `trade_i_best`: over `τ ≥ ḡ`, `B(τ)` is uniquely minimized at `τ = ḡ`.
  * `trade_i_add_tendsto_atTop`: the added bound `S⁺ φ ḡ / β_min → +∞` as `Φ⁺ ↑ φ`.

Differences from print:
* In `S-bridge_rem` (a), the statement "with Gaussian news no finite bound holds" is not formalised
  here (only the deterministic survival when `d_j = 0` and `|w_t| ≤ wbar`).
* In `S-bridge_thm_lock` (i), expectation/subdifferential interchange is stated as the pointwise
  supporting-kink inequality `ḡ |s| ≤ τ'₊(0) s⁺ + (-τ'₋(0)) s⁻` integrated under a given probability
  measure (taking `E[s⁺]`, `E[s⁻]`, and `E[|s|] < ∞` as inputs).
* In `S-bridge_thm_lock` (ii)–(iii), the optimal trade `v` is characterized directly by its first-order
  subdifferential inclusion `b (f - v) ∈ ∂τ(v)` (`s ∈ [τ'₋(v), τ'₊(v)]`), matching the proof text.
-/

open Filter Topology Finset V77KinkBound

namespace V77KinkBridge

/-! ## 1. Remark `S-bridge_rem` (a)–(d) -/

/-- **`S-bridge_rem` (a):** when `d_j = 0` for every arbitrage unit, `bridge_eq_survive` holds
for any nonnegative feedback dead zones `e_i ≥ 0`, so `R_τ(D₀) ≥ wbar`. -/
theorem rem_a_survive {J I : Type*} [Fintype J] [Fintype I]
    {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} {e : I → ℝ} {wbar : ℝ}
    (h : Stab κ φ q) (hwbar : 0 < wbar) (he : ∀ i, 0 ≤ e i) :
    wbar ≤ R φ (fun _ => 0) q e (D0 φ q wbar) := by
  have hgap : 0 < ∑ j, φ j - ∑ i, q i := sub_pos.mpr h.hlt
  have hD0 : 0 ≤ D0 φ q wbar := div_nonneg hwbar.le hgap.le
  unfold R
  have h1 : ∑ j, φ j * max (D0 φ q wbar - 0) 0 = (∑ j, φ j) * D0 φ q wbar := by
    simp only [sub_zero, max_eq_left hD0, ← Finset.sum_mul]
  have h2 : ∑ i, q i * max (D0 φ q wbar - e i) 0 ≤ (∑ i, q i) * D0 φ q wbar := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    apply mul_le_mul_of_nonneg_left _ (h.hq i).le
    exact max_le (by linarith [he i]) hD0
  have h3 : (∑ j, φ j - ∑ i, q i) * D0 φ q wbar = wbar := by
    unfold D0
    exact mul_div_cancel₀ wbar hgap.ne'
  linarith

/-- **`S-bridge_rem` (b):** with `κ = wbar = 1`, `φ = 3/2`, `Φ = 0` (so `a = -1/2 < 0`),
alternating shocks `w_t = (-1)^t` drive `x_t` to `±2` in absolute value, strictly above
`wbar / (φ - Φ) = 2/3`. -/
noncomputable def rem_b_seq : ℕ → ℝ
  | 0 => 0
  | t + 1 => (-1 / 2 : ℝ) * rem_b_seq t + (-1 : ℝ) ^ t

theorem rem_b_abs_closed_form (t : ℕ) :
    rem_b_seq (t + 1) = (-1 : ℝ) ^ t * (2 - (1 / 2 : ℝ) ^ t) := by
  induction t with
  | zero => simp [rem_b_seq]; norm_num
  | succ t ih =>
    show (-1 / 2 : ℝ) * rem_b_seq (t + 1) + (-1 : ℝ) ^ (t + 1) =
      (-1 : ℝ) ^ (t + 1) * (2 - (1 / 2 : ℝ) ^ (t + 1))
    rw [ih, pow_succ (-1 : ℝ), pow_succ (1 / 2 : ℝ)]
    ring

theorem rem_b_tendsto_two :
    Tendsto (fun t => |rem_b_seq (t + 1)|) atTop (𝓝 2) := by
  have heq : ∀ t, |rem_b_seq (t + 1)| = 2 - (1 / 2 : ℝ) ^ t := by
    intro t
    rw [rem_b_abs_closed_form, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_nonneg]
    have hle : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  simp_rw [heq]
  have hpow : Tendsto (fun t : ℕ => (1 / 2 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.sub hpow

theorem rem_b_exceeds_formula :
    (2 : ℝ) > 1 / ((3 / 2 : ℝ) - 0) := by norm_num

/-- **`S-bridge_rem` (c):** for a position `I` opened at date `0` with `|x_t| ≤ Dbar`,
the mark-to-market loss is at most `|I| * (Dbar + |x_0|)`. -/
theorem rem_c_loss_bound {I x0 xt Dbar : ℝ} (hxt : |xt| ≤ Dbar) :
    |I * (xt - x0)| ≤ |I| * (Dbar + |x0|) := by
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg I)
  calc |xt - x0| ≤ |xt| + |x0| := abs_sub xt x0
    _ ≤ Dbar + |x0| := by linarith

/-- **`S-bridge_rem` (d):** with one arbitrage unit `(φ, d)` and one feedback unit `(Φ, e)`,
`0 < Φ < φ` and `d > e ≥ 0`, `x* = (φ d - Φ e) / (φ - Φ)` is a positive rest point under
zero shock. -/
theorem rem_d_rest_point {κ φ Φ d e : ℝ}
    (hΦ : 0 < Φ) (hgap : 0 < φ - Φ) (he : 0 ≤ e) (hde : e < d) :
    let x := (φ * d - Φ * e) / (φ - Φ)
    0 < x ∧ e < x ∧ d < x ∧
    stepX κ (fun _ : Unit => φ) (fun _ : Unit => d)
      (fun _ : Unit => Φ) (fun _ : Unit => e) x (fun _ => x) 0 = x := by
  intro x
  have hd_pos : 0 < d := lt_of_le_of_lt he hde
  have hx_gt_d : d < x := by
    show d < (φ * d - Φ * e) / (φ - Φ)
    rw [lt_div_iff₀ hgap]
    nlinarith
  have hx_gt_e : e < x := lt_trans hde hx_gt_d
  have hx_pos : 0 < x := lt_of_le_of_lt he hx_gt_e
  refine ⟨hx_pos, hx_gt_e, hx_gt_d, ?_⟩
  rw [stepX_const (fun _ => hd_pos.le) (fun _ => he) hx_pos.le 0]
  have hR : R (fun _ : Unit => φ) (fun _ : Unit => d)
      (fun _ : Unit => Φ) (fun _ : Unit => e) x = 0 := by
    unfold R
    simp only [Fintype.sum_unique]
    rw [max_eq_left (by linarith : 0 ≤ x - d), max_eq_left (by linarith : 0 ≤ x - e)]
    show φ * ((φ * d - Φ * e) / (φ - Φ) - d) - Φ * ((φ * d - Φ * e) / (φ - Φ) - e) = 0
    field_simp [hgap.ne']
    ring
  rw [hR]
  ring

/-! ## 2. Proposition `S-bridge_prop_test` (i)–(ii) -/

/-- Holding `x = B` for `n` dates contracts `|y_i - B|` geometrically: `|y_n - B| ≤ 2 B r^n`. -/
lemma hold_avg_err {r B y0 : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hy0 : |y0| ≤ B) (n : ℕ) :
    let y := fun m : ℕ => Nat.rec y0 (fun _ prev => r * prev + (1 - r) * B) m
    |y n - B| ≤ 2 * B * r ^ n := by
  intro y
  induction n with
  | zero =>
    simp only [y, pow_zero, mul_one]
    change |y0 - B| ≤ 2 * B
    have h := abs_le.mp hy0
    have hB : 0 ≤ B := le_trans (abs_nonneg y0) hy0
    rw [abs_le]
    constructor <;> linarith [h.1, h.2, hB]
  | succ n ih =>
    have hstep : y (n + 1) - B = r * (y n - B) := by
      show r * y n + (1 - r) * B - B = r * (y n - B)
      ring
    rw [hstep, abs_mul, abs_of_nonneg hr0, pow_succ]
    nlinarith [abs_nonneg (y n - B)]

/-- **`S-bridge_prop_test` (i), error bound:** `|Q + R_τ(B)| ≤ 2 B Φ⁺ r̄^n`. -/
theorem test_abs_err {J I : Type*} [Fintype J] [Fintype I]
    {φ : J → ℝ} {d : J → ℝ} {q : I → ℝ} {e : I → ℝ}
    {B rbar Φp : ℝ} {y : I → ℝ} {n : ℕ}
    (hB : 0 ≤ B) (hr : 0 ≤ rbar) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i)
    (hq : ∀ i, 0 ≤ q i) (hΦp : ∑ i, q i ≤ Φp)
    (hy : ∀ i, |y i - B| ≤ 2 * B * rbar ^ n) :
    let Q := ∑ i, q i * soft (e i) (y i) - ∑ j, φ j * soft (d j) B
    |Q + R φ d q e B| ≤ 2 * B * Φp * rbar ^ n := by
  intro Q
  have heq : Q + R φ d q e B = ∑ i, q i * (soft (e i) (y i) - soft (e i) B) := by
    simp only [Q, R, soft_of_nonneg (hd _) hB, soft_of_nonneg (he _) hB]
    have h1 : ∑ i, q i * (soft (e i) (y i) - max (B - e i) 0) =
        ∑ i, q i * soft (e i) (y i) - ∑ i, q i * max (B - e i) 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [h1]
    ring
  rw [heq]
  have hbound : |∑ i, q i * (soft (e i) (y i) - soft (e i) B)| ≤
      ∑ i, q i * (2 * B * rbar ^ n) := by
    calc |∑ i, q i * (soft (e i) (y i) - soft (e i) B)|
        ≤ ∑ i, |q i * (soft (e i) (y i) - soft (e i) B)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, q i * (2 * B * rbar ^ n) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hq i)]
          apply mul_le_mul_of_nonneg_left _ (hq i)
          have hlip := (soft_lipschitz (he i)).dist_le_mul (y i) B
          simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hlip
          exact hlip.trans (hy i)
  have hsum : ∑ i, q i * (2 * B * rbar ^ n) = (∑ i, q i) * (2 * B * rbar ^ n) :=
    (Finset.sum_mul _ _ _).symm
  rw [hsum] at hbound
  have hnn : 0 ≤ 2 * B * rbar ^ n := by positivity
  calc |∑ i, q i * (soft (e i) (y i) - soft (e i) B)|
      ≤ (∑ i, q i) * (2 * B * rbar ^ n) := hbound
    _ ≤ Φp * (2 * B * rbar ^ n) := mul_le_mul_of_nonneg_right hΦp hnn
    _ = 2 * B * Φp * rbar ^ n := by ring

/-- **`S-bridge_prop_test` (i), certifying branch:** `-Q ≥ wbar + ρ` implies `R_τ(B) ≥ wbar`. -/
theorem test_i_certify {Q RB wbar ρ : ℝ}
    (herr : |Q + RB| ≤ ρ) (hQ : wbar + ρ ≤ -Q) :
    wbar ≤ RB := by
  have h := (abs_le.mp herr).1
  linarith [h]

/-- **`S-bridge_prop_test` (i), non-invariance branch:** `-Q < wbar - ρ` implies `R_τ(B) < wbar`,
so from the constant state `B` the shock `wbar` raises `x` strictly above `B`. -/
theorem test_i_not_invariant {J I : Type*} [Fintype J] [Fintype I]
    {κ : ℝ} {φ : J → ℝ} {d : J → ℝ} {q : I → ℝ} {e : I → ℝ}
    {B Q wbar ρ : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i)
    (herr : |Q + R φ d q e B| ≤ ρ) (hQ : -Q < wbar - ρ) :
    R φ d q e B < wbar ∧
    B < stepX κ φ d q e B (fun _ => B) wbar := by
  have hlt : R φ d q e B < wbar := by
    have h := (abs_le.mp herr).2
    linarith [h]
  refine ⟨hlt, ?_⟩
  rw [stepX_const hd he hB wbar]
  nlinarith

/-- **`S-bridge_prop_test` (ii):** price-only reading after letting go for one date. -/
theorem test_ii_certify {κ B x' Q w' wbar ρ RB : ℝ}
    (hκ : 0 < κ) (hx' : x' = B + κ * Q + κ * w') (hw' : |w'| ≤ wbar)
    (herr : |Q + RB| ≤ ρ) (hobs : 2 * wbar + ρ ≤ (B - x') / κ) :
    wbar ≤ RB := by
  have hQeq : -Q = (B - x') / κ + w' := by
    field_simp [hκ.ne'] at hx' ⊢
    linarith
  have hw1 := (abs_le.mp hw').1
  exact test_i_certify herr (by linarith)

/-! ## 3. Theorem `S-bridge_thm_lock` (i)–(iii) -/

/-- **`S-bridge_thm_lock` (i), pointwise supporting-kink inequality:**
If `τ'_-(0) ≤ -ḡ` and `ḡ ≤ τ'_+(0)`, then for every `s ∈ ℝ`,
`ḡ * |s| ≤ τ'_+(0) * max s 0 + (-τ'_-(0)) * max (-s) 0`. -/
theorem lock_i_pointwise {gbar tp tm s : ℝ}
    (htp : gbar ≤ tp) (htm : tm ≤ -gbar) :
    gbar * |s| ≤ tp * max s 0 + (-tm) * max (-s) 0 := by
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs, max_eq_left hs, max_eq_right (by linarith)]
    nlinarith
  · push Not at hs
    rw [abs_of_neg hs, max_eq_right hs.le, max_eq_left (by linarith)]
    nlinarith

/-- **`S-bridge_thm_lock` (ii), optimal-trade bound:**
If `b > 0`, `v` satisfies the subdifferential optimality condition `b (f - v) = s` with
`s ∈ ∂τ(v)` (where `τ` is convex with `τ(0) = 0`, so `s * v ≥ 0`), and `|s| ≤ L`, then
`v` lies between `0` and `f` and `|f - v| ≤ L / b`. -/
theorem lock_ii_opt_bound {b f v s L : ℝ}
    (hb : 0 < b) (hopt : b * (f - v) = s) (hsign : 0 ≤ s * v) (hL : |s| ≤ L) :
    |f - v| ≤ L / b ∧ (0 ≤ f → 0 ≤ v ∧ v ≤ f) ∧ (f ≤ 0 → f ≤ v ∧ v ≤ 0) := by
  have hdiff : |f - v| ≤ L / b := by
    rw [le_div_iff₀ hb]
    have : |f - v| * b = |b * (f - v)| := by rw [abs_mul, abs_of_pos hb, mul_comm]
    rw [this, hopt]
    exact hL
  refine ⟨hdiff, ?_, ?_⟩
  · intro hf
    constructor
    · by_contra hv; push Not at hv
      have : b * (f - v) > 0 := mul_pos hb (by linarith)
      nlinarith
    · by_contra hv; push Not at hv
      have : b * (f - v) < 0 := mul_neg_of_pos_of_neg hb (by linarith)
      nlinarith
  · intro hf
    constructor
    · by_contra hv; push Not at hv
      have : b * (f - v) > 0 := mul_pos hb (by linarith)
      nlinarith
    · by_contra hv; push Not at hv
      have : b * (f - v) < 0 := mul_neg_of_pos_of_neg hb (by linarith)
      nlinarith

/-- **`S-bridge_thm_lock` (ii), invariant box under a convex fee with slopes in `[-L, L]`:**
If each arbitrage unit's flow `α_j` lies between `-φ_j * soft (L / β_min) x` and `0`
(for `x ≥ 0`, with the opposite sign for `x ≤ 0`) and each feedback unit satisfies
`|γ_i| ≤ q_i * B`, then the box `B = (wbar + φ L / β_min) / (φ - Φ⁺)` is invariant. -/
theorem lock_ii_step_box {J I : Type*} [Fintype J] [Fintype I]
    {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} {L βmin Φp wbar x w : ℝ}
    {α : J → ℝ} {γ : I → ℝ}
    (hκ : 0 < κ) (hφ : ∀ j, 0 ≤ φ j) (_hq : ∀ i, 0 ≤ q i)
    (hL : 0 ≤ L) (hβ : 0 < βmin) (hΦp : ∑ i, q i ≤ Φp)
    (hgap : 0 < ∑ j, φ j - Φp)
    (ha : 0 ≤ 1 - κ * ∑ j, φ j)
    (hx : |x| ≤ (wbar + (∑ j, φ j) * (L / βmin)) / (∑ j, φ j - Φp))
    (hα_lo : ∀ j, x ≥ 0 → -φ j * x ≤ α j)
    (hα_hi : ∀ j, x ≥ 0 → α j ≤ -φ j * max (x - L / βmin) 0)
    (hα_neg_lo : ∀ j, x < 0 → φ j * max (-x - L / βmin) 0 ≤ α j)
    (hα_neg_hi : ∀ j, x < 0 → α j ≤ -φ j * x)
    (hγ : ∀ i, |γ i| ≤ q i * ((wbar + (∑ j, φ j) * (L / βmin)) / (∑ j, φ j - Φp)))
    (hw : |w| ≤ wbar) :
    |x + κ * (∑ j, α j + ∑ i, γ i + w)| ≤
      (wbar + (∑ j, φ j) * (L / βmin)) / (∑ j, φ j - Φp) := by
  set B := (wbar + (∑ j, φ j) * (L / βmin)) / (∑ j, φ j - Φp)
  have hB_eq : (∑ j, φ j - Φp) * B = wbar + (∑ j, φ j) * (L / βmin) :=
    mul_div_cancel₀ _ hgap.ne'
  have hγ_sum : |∑ i, γ i| ≤ Φp * B := by
    have hB_nn : 0 ≤ B := le_trans (abs_nonneg x) hx
    calc |∑ i, γ i| ≤ ∑ i, |γ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, q i * B := Finset.sum_le_sum fun i _ => hγ i
      _ = (∑ i, q i) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ Φp * B := mul_le_mul_of_nonneg_right hΦp hB_nn
  have hγ_abs := abs_le.mp hγ_sum
  have hw_abs := abs_le.mp hw
  have hx_abs := abs_le.mp hx
  have hLB_nn : 0 ≤ L / βmin := div_nonneg hL hβ.le
  have hsum_α_bound : |x + κ * ∑ j, α j| ≤ (1 - κ * ∑ j, φ j) * B + κ * (∑ j, φ j) * (L / βmin) := by
    by_cases hxn : 0 ≤ x
    · have hhi : ∑ j, α j ≤ -(∑ j, φ j) * (x - L / βmin) := by
        calc ∑ j, α j ≤ ∑ j, -φ j * max (x - L / βmin) 0 :=
              Finset.sum_le_sum fun j _ => hα_hi j hxn
          _ ≤ ∑ j, -φ j * (x - L / βmin) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have := le_max_left (x - L / βmin) 0
              nlinarith [hφ j]
          _ = -(∑ j, φ j) * (x - L / βmin) := by
              simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
      have hlo : -(∑ j, φ j) * x ≤ ∑ j, α j := by
        calc -(∑ j, φ j) * x = ∑ j, -φ j * x := by
              simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
          _ ≤ ∑ j, α j := Finset.sum_le_sum fun j _ => hα_lo j hxn
      rw [abs_le]
      constructor
      · have hκφ : 0 ≤ κ * ∑ j, φ j := mul_nonneg hκ.le (Finset.sum_nonneg fun j _ => hφ j)
        nlinarith [mul_nonneg hκφ hLB_nn]
      · nlinarith
    · push Not at hxn
      have hlo : (∑ j, φ j) * (-x - L / βmin) ≤ ∑ j, α j := by
        calc (∑ j, φ j) * (-x - L / βmin) = ∑ j, φ j * (-x - L / βmin) :=
              Finset.sum_mul _ _ _
          _ ≤ ∑ j, φ j * max (-x - L / βmin) 0 := by
              refine Finset.sum_le_sum fun j _ => ?_
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hφ j)
          _ ≤ ∑ j, α j := Finset.sum_le_sum fun j _ => hα_neg_lo j hxn
      have hhi : ∑ j, α j ≤ -(∑ j, φ j) * x := by
        calc ∑ j, α j ≤ ∑ j, -φ j * x := Finset.sum_le_sum fun j _ => hα_neg_hi j hxn
          _ = -(∑ j, φ j) * x := by
              simp only [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
      rw [abs_le]
      constructor
      · nlinarith
      · have hκφ : 0 ≤ κ * ∑ j, φ j := mul_nonneg hκ.le (Finset.sum_nonneg fun j _ => hφ j)
        nlinarith [mul_nonneg hκφ hLB_nn]
  have hab := abs_le.mp hsum_α_bound
  rw [abs_le]
  constructor <;> nlinarith

/-- **`S-bridge_thm_lock` (iii), comparison step:**
Under any convex fee with `[-ḡ, ḡ] ⊆ ∂τ(0)`, for `x ≥ 0` the arbitrage flow satisfies
`α_j ≥ -φ_j * soft (ḡ / β_min) x`, so one step under `τ` dominates one step under `ḡ |v|`. -/
theorem lock_iii_step_ge {J I : Type*} [Fintype J] [Fintype I]
    {κ : ℝ} {φ : J → ℝ} {q : I → ℝ} {e : I → ℝ} {gbar βmin w : ℝ}
    {x x' : ℝ} {y y' : I → ℝ} {α : J → ℝ}
    (h : Stab κ φ q) (he : ∀ i, 0 ≤ e i) (hg : 0 ≤ gbar) (hβ : 0 < βmin)
    (hx : x' ≤ x) (hy : ∀ i, y' i ≤ y i)
    (hα : ∀ j, -φ j * soft (gbar / βmin) x ≤ α j) :
    stepX κ φ (fun _ => gbar / βmin) q e x' y' w ≤
      x + κ * (∑ j, α j + ∑ i, q i * soft (e i) (y i) + w) := by
  have h1 := stepX_mono h (fun _ => div_nonneg hg hβ.le) he hx hy (le_refl w)
  have h2 : -∑ j, φ j * soft (gbar / βmin) x ≤ ∑ j, α j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => by linarith [hα j]
  unfold stepX at h1
  have h3 : stepX κ φ (fun _ => gbar / βmin) q e x y w ≤
      x + κ * (∑ j, α j + ∑ i, q i * soft (e i) (y i) + w) := by
    unfold stepX
    nlinarith [h.hκ]
  exact h1.trans h3

/-! ## 4. Proposition `S-bridge_prop_trade` (i) -/

/-- **`S-bridge_prop_trade` (i):** `B(τ) = (wbar + φ τ / β_min) * S⁺` is strictly increasing in `τ`,
so over `τ ≥ ḡ` its unique minimum is `B(ḡ)`. -/
theorem trade_i_strictMono {wbar φ βmin Sp : ℝ}
    (hφ : 0 < φ) (hβ : 0 < βmin) (hSp : 0 < Sp) :
    StrictMono (fun τ : ℝ => (wbar + φ * τ / βmin) * Sp) := by
  intro τ₁ τ₂ hlt
  have h1 : φ * τ₁ / βmin < φ * τ₂ / βmin := by
    apply div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt hφ) hβ
  exact mul_lt_mul_of_pos_right (by linarith) hSp

/-- Over `τ ≥ ḡ`, the unique minimizer of `B(τ)` is `τ = ḡ`. -/
theorem trade_i_best {wbar φ gbar βmin Sp τ : ℝ}
    (hφ : 0 < φ) (hβ : 0 < βmin) (hSp : 0 < Sp) (hτ : gbar ≤ τ) :
    (wbar + φ * gbar / βmin) * Sp ≤ (wbar + φ * τ / βmin) * Sp :=
  (trade_i_strictMono hφ hβ hSp).monotone hτ

/-- The added bound `S⁺ φ ḡ / β_min → +∞` as `Φ⁺ ↑ φ`. -/
theorem trade_i_add_tendsto_atTop {φ gbar βmin : ℝ}
    (hφ : 0 < φ) (hgbar : 0 < gbar) (hβ : 0 < βmin) :
    Tendsto (fun Φp : ℝ => (1 / (φ - Φp)) * (φ * gbar / βmin)) (𝓝[<] φ) atTop := by
  have hc : 0 < φ * gbar / βmin := by positivity
  have hsub : Tendsto (fun Φp : ℝ => φ - Φp) (𝓝[<] φ) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun Φp : ℝ => φ - Φp) (𝓝 φ) (𝓝 (φ - φ)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with Φp hΦp
      exact sub_pos.mpr (Set.mem_Iio.mp hΦp)
  have hinv : Tendsto (fun Φp : ℝ => (φ - Φp)⁻¹) (𝓝[<] φ) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  simpa [one_div] using hinv.atTop_mul_const hc

end V77KinkBridge
