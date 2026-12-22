import Mathlib

/-!
# What a kink does to a bound on pricing errors (section `bridge_sec`)

`φ j`, `d j`: weights and dead zones of arbitrage units; `q i`, `e i`: the same for feedback units;
`∑ j, φ j` is the printed `φ`, `∑ i, q i` the printed `Φ`, `wbar` the printed `w̄`, `Φp` the printed
`Φ⁺`.  Index types are finite.

* `bridge_lem_box`: `bridge_lem_box`, `bridge_lem_box_pooled`.
* `bridge_thm_exact`: `exact_i`, `exact_ii`, `exact_iii_sup`; upper bounds for rates that vary by date
  in `box_forever`, `exact_i_upper`, `exact_ii_upper`.
* `bridge_ex_one`: `ex_one`.
* `bridge_thm_repair` (i), (ii): `repair_i`, `repair_i_noPay`, `repair_ii`.
* `bridge_cor_count`: `count_i`, `count_i_equal`, `count_i_no_bound`, `count_ii`, `count_iii`.
* `bridge_thm_wake`, deterministic part only: `wake_dynamics`, `wake_band`, `wake_band_abs`,
  `wake_noFee`, `wake_reach`.
* `bridge_prop_trade` (ii): `trade_D`, `trade_forms`, `trade_case_one`, `trade_case_two`.

Differences from print.
* In the path theorems each feedback unit has one exponential average.  Pooled signals are covered only
  for one step (`bridge_lem_box_pooled`).
* The suprema are least upper bounds (`IsLUB`) for memory rates that are fixed over time; the upper
  bounds also hold for rates that vary by date.  That a supremum need not be attained is not proved.
* Not here: `bridge_thm_repair` (iii), `bridge_prop_test`, `bridge_thm_lock`, `bridge_prop_empty`,
  `bridge_prop_trade` (i) and (iii), and every statement of `bridge_thm_wake` about stationary laws,
  probabilities or entry.
-/

open Finset Filter Topology

namespace V77KinkBound

/-! ## 1. The soft threshold -/

/-- `σ_d(z) = sgn(z) (|z| - d)_+`, display `bridge_eq_soft`. -/
noncomputable def soft (d z : ℝ) : ℝ := (SignType.sign z : ℝ) * max (|z| - d) 0

/-- For `d ≥ 0`, `σ_d` is a difference of two hinges. -/
theorem soft_eq {d : ℝ} (hd : 0 ≤ d) (z : ℝ) :
    soft d z = max (z - d) 0 - max (-z - d) 0 := by
  unfold soft
  rcases lt_trichotomy z 0 with h | h | h
  · rw [sign_neg h, abs_of_neg h, max_eq_right (by linarith : z - d ≤ 0)]; simp
  · subst h; simp
  · rw [sign_pos h, abs_of_pos h, max_eq_right (by linarith : -z - d ≤ 0)]; simp

/-- `σ_d` is odd (any `d`). -/
theorem soft_odd (d z : ℝ) : soft d (-z) = -soft d z := by
  simp [soft, Left.sign_neg]

/-- `σ_d(z) = (z - d)_+` for `z ≥ 0`. -/
theorem soft_of_nonneg {d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z) : soft d z = max (z - d) 0 := by
  rw [soft_eq hd, max_eq_right (by linarith : -z - d ≤ 0), sub_zero]

/-- No dead zone: `σ_0` is the identity. -/
theorem soft_zero (z : ℝ) : soft 0 z = z := by
  rw [soft_eq le_rfl]
  rcases le_total 0 z with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

/-- `0 ≤ σ_d(y) - σ_d(x) ≤ y - x` for `x ≤ y`. -/
theorem soft_incr {d x y : ℝ} (hd : 0 ≤ d) (h : x ≤ y) :
    0 ≤ soft d y - soft d x ∧ soft d y - soft d x ≤ y - x := by
  rw [soft_eq hd, soft_eq hd]
  constructor <;>
  rcases max_cases (x - d) 0 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases max_cases (-x - d) 0 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases max_cases (y - d) 0 with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rcases max_cases (-y - d) 0 with ⟨h4, h4'⟩ | ⟨h4, h4'⟩ <;>
  rw [h1, h2, h3, h4] <;> linarith

/-- `σ_d` is nondecreasing. -/
theorem soft_mono {d : ℝ} (hd : 0 ≤ d) : Monotone (soft d) := fun _ _ h => by
  linarith [(soft_incr hd h).1]

/-- `σ_d` is 1-Lipschitz. -/
theorem soft_lipschitz {d : ℝ} (hd : 0 ≤ d) : LipschitzWith 1 (soft d) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with h | h
  · have := soft_incr hd h
    rw [abs_sub_comm, abs_of_nonneg this.1, abs_sub_comm x, abs_of_nonneg (by linarith)]
    exact this.2
  · have := soft_incr hd h
    rw [abs_of_nonneg this.1, abs_of_nonneg (by linarith)]
    exact this.2

theorem soft_continuous {d : ℝ} (hd : 0 ≤ d) : Continuous (soft d) :=
  (soft_lipschitz hd).continuous

/-- `|σ_d(z)| ≤ |z|`. -/
theorem abs_soft_le {d : ℝ} (hd : 0 ≤ d) (z : ℝ) : |soft d z| ≤ |z| := by
  have h := (soft_lipschitz hd).dist_le_mul z 0
  have h0 : soft d 0 = 0 := by simp [soft]
  simpa [Real.dist_eq, h0] using h

/-! ## The market -/

variable {J I : Type*} [Fintype J] [Fintype I]

/-- The restoring flow `R_τ(x)`, display `bridge_eq_R` (used for `x ≥ 0`). -/
noncomputable def R (φ d : J → ℝ) (q e : I → ℝ) (x : ℝ) : ℝ :=
  ∑ j, φ j * max (x - d j) 0 - ∑ i, q i * max (x - e i) 0

/-- `D_0 = w̄ / (φ - Φ)`, display `bridge_eq_D0`. -/
noncomputable def D0 (φ : J → ℝ) (q : I → ℝ) (wbar : ℝ) : ℝ := wbar / (∑ j, φ j - ∑ i, q i)

/-- `D_τ = inf {x ≥ 0 : R_τ(x) ≥ w̄}`. -/
noncomputable def Dreset (φ d : J → ℝ) (q e : I → ℝ) (wbar : ℝ) : ℝ :=
  sInf {x | 0 ≤ x ∧ wbar ≤ R φ d q e x}

/-- `D̄_τ = inf {x ≥ D_0 : R_τ(x) ≥ w̄}`. -/
noncomputable def Dbar (φ d : J → ℝ) (q e : I → ℝ) (wbar : ℝ) : ℝ :=
  sInf {x | D0 φ q wbar ≤ x ∧ wbar ≤ R φ d q e x}

/-- The standing assumptions: `κ > 0`, positive weights, `a = 1 - κφ ≥ 0`, `Φ < φ`
(display `bridge_eq_stab`). -/
structure Stab (κ : ℝ) (φ : J → ℝ) (q : I → ℝ) : Prop where
  hκ : 0 < κ
  hφ : ∀ j, 0 < φ j
  hq : ∀ i, 0 < q i
  ha : 0 ≤ 1 - κ * ∑ j, φ j
  hlt : ∑ i, q i < ∑ j, φ j

/-- Next pricing error, display `bridge_eq_plant` with the fee.  `y i` is the signal of unit `i`. -/
noncomputable def stepX (κ : ℝ) (φ d : J → ℝ) (q e : I → ℝ) (x : ℝ) (y : I → ℝ) (w : ℝ) : ℝ :=
  x - κ * ∑ j, φ j * soft (d j) x + κ * ∑ i, q i * soft (e i) (y i) + κ * w

/-- Next state: the pricing error and all averages; rates `r`, shock `w`. -/
noncomputable def step (κ : ℝ) (φ d : J → ℝ) (q e : I → ℝ) (r : I → ℝ) (w : ℝ)
    (S : ℝ × (I → ℝ)) : ℝ × (I → ℝ) :=
  (stepX κ φ d q e S.1 S.2 w,
    fun i => r i * S.2 i + (1 - r i) * stepX κ φ d q e S.1 S.2 w)

/-- The path from state `S`.  `w n` is the printed `w_{n+1}`; the rates `r n` may vary by date. -/
noncomputable def path (κ : ℝ) (φ d : J → ℝ) (q e : I → ℝ) (r : ℕ → I → ℝ) (w : ℕ → ℝ)
    (S : ℝ × (I → ℝ)) : ℕ → ℝ × (I → ℝ)
  | 0 => S
  | n + 1 => step κ φ d q e (r n) (w n) (path κ φ d q e r w S n)

/-- The state of rest. -/
def rest : ℝ × (I → ℝ) := (0, fun _ => 0)

section basic

variable {κ : ℝ} {φ d : J → ℝ} {q e : I → ℝ} {wbar : ℝ}

theorem R_continuous (φ d : J → ℝ) (q e : I → ℝ) : Continuous (R φ d q e) := by
  unfold R; fun_prop

/-- `R_0(x) = (φ - Φ) x` for `x ≥ 0`. -/
theorem R_noFee (φ : J → ℝ) (q : I → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    R φ (fun _ => 0) q (fun _ => 0) x = (∑ j, φ j - ∑ i, q i) * x := by
  simp [R, max_eq_left hx, sub_mul, Finset.sum_mul]

/-- `R_τ(x) ≥ φ x - Σ φ_j d_j - Φ x` for `x ≥ 0`. -/
theorem R_ge (hφ : ∀ j, 0 < φ j) (hq : ∀ i, 0 < q i) (he : ∀ i, 0 ≤ e i) {x : ℝ} (hx : 0 ≤ x) :
    (∑ j, φ j) * x - ∑ j, φ j * d j - (∑ i, q i) * x ≤ R φ d q e x := by
  unfold R
  have h1 : (∑ j, φ j) * x - ∑ j, φ j * d j ≤ ∑ j, φ j * max (x - d j) 0 := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hφ j).le
  have h2 : ∑ i, q i * max (x - e i) 0 ≤ (∑ i, q i) * x := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (max_le (by linarith [he i]) hx) (hq i).le
  linarith

/-- `R_τ → ∞`: beyond every `M` there is a point with `R_τ ≥ w̄`. -/
theorem exists_big (hφ : ∀ j, 0 < φ j) (hq : ∀ i, 0 < q i) (hlt : ∑ i, q i < ∑ j, φ j)
    (he : ∀ i, 0 ≤ e i) (wbar M : ℝ) : ∃ B, 0 ≤ B ∧ M ≤ B ∧ wbar ≤ R φ d q e B := by
  have hs : 0 < ∑ j, φ j - ∑ i, q i := by linarith
  refine ⟨max (max M 0) ((wbar + ∑ j, φ j * d j) / (∑ j, φ j - ∑ i, q i)),
    le_max_of_le_left (le_max_right _ _), le_max_of_le_left (le_max_left _ _), ?_⟩
  set B := max (max M 0) ((wbar + ∑ j, φ j * d j) / (∑ j, φ j - ∑ i, q i))
  have hB0 : 0 ≤ B := le_max_of_le_left (le_max_right _ _)
  have h := R_ge (d := d) hφ hq he hB0
  have h2 : (wbar + ∑ j, φ j * d j) / (∑ j, φ j - ∑ i, q i) ≤ B := le_max_right _ _
  rw [div_le_iff₀ hs] at h2
  nlinarith

theorem D0_pos (hw : 0 < wbar) (hlt : ∑ i, q i < ∑ j, φ j) : 0 < D0 φ q wbar :=
  div_pos hw (by linarith)

theorem D0_mul (hlt : ∑ i, q i < ∑ j, φ j) :
    (∑ j, φ j - ∑ i, q i) * D0 φ q wbar = wbar := by
  unfold D0; exact mul_div_cancel₀ _ (by linarith)

theorem Dreset_le {B : ℝ} (hB : 0 ≤ B) (h : wbar ≤ R φ d q e B) : Dreset φ d q e wbar ≤ B :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hB, h⟩

theorem Dbar_le {B : ℝ} (hB : D0 φ q wbar ≤ B) (h : wbar ≤ R φ d q e B) :
    Dbar φ d q e wbar ≤ B :=
  csInf_le ⟨D0 φ q wbar, fun _ hx => hx.1⟩ ⟨hB, h⟩

/-- `D_τ` itself satisfies `D_τ ≥ 0` and `R_τ(D_τ) ≥ w̄` ("by continuity"). -/
theorem Dreset_mem (hφ : ∀ j, 0 < φ j) (hq : ∀ i, 0 < q i) (hlt : ∑ i, q i < ∑ j, φ j)
    (he : ∀ i, 0 ≤ e i) :
    0 ≤ Dreset φ d q e wbar ∧ wbar ≤ R φ d q e (Dreset φ d q e wbar) := by
  have hc : IsClosed {x | 0 ≤ x ∧ wbar ≤ R φ d q e x} :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_const (R_continuous φ d q e))
  obtain ⟨B, h0, -, hB⟩ := exists_big (d := d) hφ hq hlt he wbar 0
  exact hc.csInf_mem ⟨B, h0, hB⟩ ⟨0, fun _ hx => hx.1⟩

/-- `D̄_τ ≥ D_0` and `R_τ(D̄_τ) ≥ w̄`. -/
theorem Dbar_mem (hφ : ∀ j, 0 < φ j) (hq : ∀ i, 0 < q i) (hlt : ∑ i, q i < ∑ j, φ j)
    (he : ∀ i, 0 ≤ e i) :
    D0 φ q wbar ≤ Dbar φ d q e wbar ∧ wbar ≤ R φ d q e (Dbar φ d q e wbar) := by
  have hc : IsClosed {x | D0 φ q wbar ≤ x ∧ wbar ≤ R φ d q e x} :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_const (R_continuous φ d q e))
  obtain ⟨B, -, h0, hB⟩ := exists_big (d := d) hφ hq hlt he wbar (D0 φ q wbar)
  exact hc.csInf_mem ⟨B, h0, hB⟩ ⟨D0 φ q wbar, fun _ hx => hx.1⟩

/-- A first crossing is the infimum. -/
theorem Dreset_eq {B : ℝ} (hB : 0 ≤ B) (h : wbar ≤ R φ d q e B)
    (hlow : ∀ x, 0 ≤ x → x < B → R φ d q e x < wbar) : Dreset φ d q e wbar = B := by
  refine le_antisymm (Dreset_le hB h) (le_csInf ⟨B, hB, h⟩ fun x hx => ?_)
  by_contra hlt
  exact absurd hx.2 (not_le.2 (hlow x hx.1 (not_le.1 hlt)))

theorem Dbar_eq {B : ℝ} (hB : D0 φ q wbar ≤ B) (h : wbar ≤ R φ d q e B)
    (hlow : ∀ x, D0 φ q wbar ≤ x → x < B → R φ d q e x < wbar) : Dbar φ d q e wbar = B := by
  refine le_antisymm (Dbar_le hB h) (le_csInf ⟨B, hB, h⟩ fun x hx => ?_)
  by_contra hlt
  exact absurd hx.2 (not_le.2 (hlow x hx.1 (not_le.1 hlt)))

/-! ## 2. The invariant box -/

/-- The map `A(x) = x - κ Σ φ_j σ_{d_j}(x)` is nondecreasing when `a ≥ 0`. -/
theorem A_mono (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) :
    Monotone fun x => x - κ * ∑ j, φ j * soft (d j) x := by
  intro x y hxy
  have h1 : ∑ j, φ j * soft (d j) y - ∑ j, φ j * soft (d j) x ≤ (∑ j, φ j) * (y - x) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (soft_incr (hd j) hxy).2 (h.hφ j).le
  have h2 := mul_le_mul_of_nonneg_left h1 h.hκ.le
  have h3 := mul_nonneg h.ha (sub_nonneg.2 hxy)
  show x - _ ≤ y - _
  nlinarith

theorem stepX_mono (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i)
    {x x' w w' : ℝ} {y y' : I → ℝ} (hx : x ≤ x') (hy : y ≤ y') (hw : w ≤ w') :
    stepX κ φ d q e x y w ≤ stepX κ φ d q e x' y' w' := by
  have h1 := A_mono h hd hx
  have h2 : ∑ i, q i * soft (e i) (y i) ≤ ∑ i, q i * soft (e i) (y' i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (soft_mono (he i) (hy i)) (h.hq i).le
  have h3 := mul_le_mul_of_nonneg_left h2 h.hκ.le
  have h4 := mul_le_mul_of_nonneg_left hw h.hκ.le
  simp only at h1
  unfold stepX
  linarith

/-- The step map is odd. -/
theorem stepX_odd (x : ℝ) (y : I → ℝ) (w : ℝ) :
    stepX κ φ d q e (-x) (fun i => -y i) (-w) = -stepX κ φ d q e x y w := by
  simp only [stepX, soft_odd, mul_neg, Finset.sum_neg_distrib]; ring

/-- At a constant state `c ≥ 0` the next pricing error is `c - κ R_τ(c) + κ w`. -/
theorem stepX_const (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) {c : ℝ} (hc : 0 ≤ c) (w : ℝ) :
    stepX κ φ d q e c (fun _ => c) w = c - κ * R φ d q e c + κ * w := by
  have h1 : ∀ j, soft (d j) c = max (c - d j) 0 := fun j => soft_of_nonneg (hd j) hc
  have h2 : ∀ i, soft (e i) c = max (c - e i) 0 := fun i => soft_of_nonneg (he i) hc
  simp only [stepX, R, h1, h2]; ring

/-- Pricing-error half of `bridge_lem_box`; `y i` may be any signal bounded by `B`, so this also
covers units that pool several averages. -/
theorem box_x (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) {B : ℝ} (hB : 0 ≤ B)
    (hR : wbar ≤ R φ d q e B) {x w : ℝ} {y : I → ℝ} (hx : |x| ≤ B) (hy : ∀ i, |y i| ≤ B)
    (hw : |w| ≤ wbar) : |stepX κ φ d q e x y w| ≤ B := by
  have key : ∀ (x w : ℝ) (y : I → ℝ), x ≤ B → (∀ i, y i ≤ B) → w ≤ wbar →
      stepX κ φ d q e x y w ≤ B := by
    intro x w y hx hy hw
    have h1 := stepX_mono h hd he hx (show y ≤ fun _ => B from hy) hw
    rw [stepX_const hd he hB] at h1
    have := mul_le_mul_of_nonneg_left hR h.hκ.le
    linarith
  refine abs_le.2 ⟨?_, key x w y (abs_le.1 hx).2 (fun i => (abs_le.1 (hy i)).2) (abs_le.1 hw).2⟩
  have := key (-x) (-w) (fun i => -y i) (by linarith [(abs_le.1 hx).1])
    (fun i => by linarith [(abs_le.1 (hy i)).1]) (by linarith [(abs_le.1 hw).1])
  rw [stepX_odd] at this
  linarith

theorem convex_abs {r a b B : ℝ} (hr : 0 ≤ r ∧ r < 1) (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |r * a + (1 - r) * b| ≤ B := by
  rw [abs_le] at *
  constructor <;> nlinarith [hr.1, hr.2]

/-- **`bridge_lem_box`** (invariant box).  The rates `r i` are those of the current date, so they
may differ by unit and by date. -/
theorem bridge_lem_box (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) {B : ℝ}
    (hB : 0 ≤ B) (hR : wbar ≤ R φ d q e B) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1)
    {S : ℝ × (I → ℝ)} {w : ℝ} (hx : |S.1| ≤ B) (hy : ∀ i, |S.2 i| ≤ B) (hw : |w| ≤ wbar) :
    |(step κ φ d q e r w S).1| ≤ B ∧ ∀ i, |(step κ φ d q e r w S).2 i| ≤ B := by
  have h1 := box_x h hd he hB hR hx hy hw
  exact ⟨h1, fun i => convex_abs (hr i) (hy i) h1⟩

/-- **`bridge_lem_box`, pooled signals.**  Averages are indexed by `K`; unit `i` trades on the convex
combination `Σ_k c i k * y k`. -/
theorem bridge_lem_box_pooled {K : Type*} [Fintype K] (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j)
    (he : ∀ i, 0 ≤ e i) {B : ℝ} (hB : 0 ≤ B) (hR : wbar ≤ R φ d q e B) {r : K → ℝ}
    (hr : ∀ k, 0 ≤ r k ∧ r k < 1) {c : I → K → ℝ} (hc : ∀ i k, 0 ≤ c i k)
    (hc1 : ∀ i, ∑ k, c i k = 1) {x w : ℝ} {y : K → ℝ} (hx : |x| ≤ B) (hy : ∀ k, |y k| ≤ B)
    (hw : |w| ≤ wbar) :
    |stepX κ φ d q e x (fun i => ∑ k, c i k * y k) w| ≤ B ∧
    ∀ k, |r k * y k + (1 - r k) * stepX κ φ d q e x (fun i => ∑ k, c i k * y k) w| ≤ B := by
  have h0 : ∀ i, |∑ k, c i k * y k| ≤ B := fun i => by
    calc |∑ k, c i k * y k| ≤ ∑ k, |c i k * y k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, c i k * B := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_of_nonneg (hc i k)]
          exact mul_le_mul_of_nonneg_left (hy k) (hc i k)
      _ = B := by rw [← Finset.sum_mul, hc1, one_mul]
  have h1 := box_x h hd he hB hR hx h0 hw
  exact ⟨h1, fun k => convex_abs (hr k) (hy k) h1⟩

/-! ## 3. Upper bounds at all dates -/

/-- **`bridge_thm_exact`, upper bounds, general form.**  A path that starts in the box of half-width
`B`, `R_τ(B) ≥ w̄`, stays in it at all dates, for all admissible shocks and all rates in `[0,1)`. -/
theorem box_forever (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) {B : ℝ}
    (hB : 0 ≤ B) (hR : wbar ≤ R φ d q e B) {r : ℕ → I → ℝ} (hr : ∀ n i, 0 ≤ r n i ∧ r n i < 1)
    {w : ℕ → ℝ} (hw : ∀ n, |w n| ≤ wbar) {S : ℝ × (I → ℝ)} (hx : |S.1| ≤ B)
    (hy : ∀ i, |S.2 i| ≤ B) (n : ℕ) :
    |(path κ φ d q e r w S n).1| ≤ B ∧ ∀ i, |(path κ φ d q e r w S n).2 i| ≤ B := by
  induction n with
  | zero => exact ⟨hx, hy⟩
  | succ n ih => exact bridge_lem_box h hd he hB hR (hr n) ih.1 ih.2 (hw n)

/-- Without a fee the box of half-width `D_0` qualifies: `R_0(D_0) = w̄`. -/
theorem R_noFee_D0 (hw : 0 < wbar) (hlt : ∑ i, q i < ∑ j, φ j) :
    R φ (fun _ => 0) q (fun _ => 0) (D0 φ q wbar) = wbar := by
  rw [R_noFee φ q (D0_pos hw hlt).le, D0_mul hlt]

/-- **`bridge_thm_exact` (i), upper bound.**  No fee for `T` dates from rest, then the fee.
Rates may vary by unit and date in both periods. -/
theorem exact_i_upper (h : Stab κ φ q) (hw0 : 0 < wbar) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i)
    {r r' : ℕ → I → ℝ} (hr : ∀ n i, 0 ≤ r n i ∧ r n i < 1) (hr' : ∀ n i, 0 ≤ r' n i ∧ r' n i < 1)
    {w w' : ℕ → ℝ} (hw : ∀ n, |w n| ≤ wbar) (hw' : ∀ n, |w' n| ≤ wbar) (T t : ℕ) :
    |(path κ φ d q e r' w' (path κ φ (fun _ => 0) q (fun _ => 0) r w rest T) t).1|
      ≤ Dbar φ d q e wbar := by
  have hD := (D0_pos hw0 h.hlt).le
  have h1 := box_forever h (fun _ => le_rfl) (fun _ => le_rfl) hD (R_noFee_D0 hw0 h.hlt).ge hr hw
    (S := rest) (by simpa [rest] using hD) (fun i => by simpa [rest] using hD) T
  have h2 := Dbar_mem (d := d) (wbar := wbar) h.hφ h.hq h.hlt he
  exact (box_forever h hd he (hD.trans h2.1) h2.2 hr' hw' (h1.1.trans h2.1)
    (fun i => (h1.2 i).trans h2.1) t).1

/-- **`bridge_thm_exact` (ii), upper bound.**  From rest at date `0`. -/
theorem exact_ii_upper (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i)
    {r : ℕ → I → ℝ} (hr : ∀ n i, 0 ≤ r n i ∧ r n i < 1)
    {w : ℕ → ℝ} (hw : ∀ n, |w n| ≤ wbar) (t : ℕ) :
    |(path κ φ d q e r w rest t).1| ≤ Dreset φ d q e wbar := by
  have h2 := Dreset_mem (d := d) (wbar := wbar) h.hφ h.hq h.hlt he
  exact (box_forever h hd he h2.1 h2.2 hr hw (by simpa [rest] using h2.1)
    (fun i => by simpa [rest] using h2.1) t).1

/-! ## 4. When the old bound survives -/

/-- `R_τ(D_0) ≥ w̄` if and only if display `bridge_eq_survive` holds. -/
theorem survive_iff (hlt : ∑ i, q i < ∑ j, φ j) :
    wbar ≤ R φ d q e (D0 φ q wbar) ↔
      ∑ j, φ j * min (d j) (D0 φ q wbar) ≤ ∑ i, q i * min (e i) (D0 φ q wbar) := by
  have hm : ∀ a x : ℝ, max (x - a) 0 = x - min a x := fun a x => by
    rcases le_total a x with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have h0 := D0_mul (φ := φ) (q := q) (wbar := wbar) hlt
  simp only [R, hm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  constructor <;> intro h <;> nlinarith

/-- **`bridge_thm_exact` (iii)**: `D̄_τ = D_0` if and only if `bridge_eq_survive` holds; otherwise
`D̄_τ > D_0`.  With `exact_i` this is the statement about the supremum. -/
theorem exact_iii (h : Stab κ φ q) (he : ∀ i, 0 ≤ e i) :
    (Dbar φ d q e wbar = D0 φ q wbar ↔
      ∑ j, φ j * min (d j) (D0 φ q wbar) ≤ ∑ i, q i * min (e i) (D0 φ q wbar)) ∧
    (¬ (∑ j, φ j * min (d j) (D0 φ q wbar) ≤ ∑ i, q i * min (e i) (D0 φ q wbar)) →
      D0 φ q wbar < Dbar φ d q e wbar) := by
  have hm := Dbar_mem (d := d) (wbar := wbar) h.hφ h.hq h.hlt he
  have hiff : Dbar φ d q e wbar = D0 φ q wbar ↔
      ∑ j, φ j * min (d j) (D0 φ q wbar) ≤ ∑ i, q i * min (e i) (D0 φ q wbar) := by
    rw [← survive_iff h.hlt]
    exact ⟨fun h1 => h1 ▸ hm.2, fun h1 => le_antisymm (Dbar_le le_rfl h1) hm.1⟩
  exact ⟨hiff, fun hn => lt_of_le_of_ne hm.1 fun h1 => hn (hiff.1 h1.symm)⟩

/-! ## 4b. The worst case is approached (lower bounds) -/

theorem step_mono (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) {r : I → ℝ}
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (w : ℝ) : Monotone (step κ φ d q e r w) := by
  intro S S' hS
  have h1 := stepX_mono h hd he hS.1 hS.2 (le_refl w)
  refine ⟨h1, fun i => ?_⟩
  have h2 := mul_le_mul_of_nonneg_left (hS.2 i) (hr i).1
  have h3 := mul_le_mul_of_nonneg_left h1 (by linarith [(hr i).2] : 0 ≤ 1 - r i)
  show r i * S.2 i + _ ≤ r i * S'.2 i + _
  linarith

theorem path_mono (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) {r : ℕ → I → ℝ}
    (hr : ∀ n i, 0 ≤ r n i ∧ r n i < 1) (w : ℕ → ℝ) {S S' : ℝ × (I → ℝ)} (hS : S ≤ S') (n : ℕ) :
    path κ φ d q e r w S n ≤ path κ φ d q e r w S' n := by
  induction n with
  | zero => exact hS
  | succ n ih => exact step_mono h hd he (hr n) (w n) ih

/-- Under `w ≡ w̄`, from a constant state `c ≥ 0` with `R_τ(c) ≤ w̄`, the path is nondecreasing and
all its coordinates converge to one point `X ≥ c` with `R_τ(X) = w̄`. -/
theorem limit_from_const (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) (hw : 0 < wbar)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) {c : ℝ} (hc : 0 ≤ c) (hRc : R φ d q e c ≤ wbar) :
    Monotone (path κ φ d q e (fun _ => r) (fun _ => wbar) (c, fun _ => c)) ∧
    ∃ X, c ≤ X ∧ R φ d q e X = wbar ∧
      Tendsto (fun n => (path κ φ d q e (fun _ => r) (fun _ => wbar) (c, fun _ => c) n).1)
        atTop (𝓝 X) ∧
      ∀ i, Tendsto (fun n => (path κ φ d q e (fun _ => r) (fun _ => wbar) (c, fun _ => c) n).2 i)
        atTop (𝓝 X) := by
  set P := path κ φ d q e (fun _ => r) (fun _ => wbar) (c, fun _ => c) with hP
  have hsucc : ∀ n, P (n + 1) = step κ φ d q e r wbar (P n) := fun n => rfl
  have h0 : P 0 ≤ P 1 := by
    have h1 : c ≤ stepX κ φ d q e c (fun _ => c) wbar := by
      rw [stepX_const hd he hc]
      linarith [mul_le_mul_of_nonneg_left hRc h.hκ.le]
    refine ⟨h1, fun i => ?_⟩
    show c ≤ r i * c + (1 - r i) * stepX κ φ d q e c (fun _ => c) wbar
    nlinarith [(hr i).2]
  have hmono : Monotone P := monotone_nat_of_le_succ fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => rw [hsucc n, hsucc (n + 1)]; exact step_mono h hd he hr wbar ih
  refine ⟨hmono, ?_⟩
  obtain ⟨B, hB0, hcB, hRB⟩ := exists_big (d := d) h.hφ h.hq h.hlt he wbar c
  have hbox := box_forever h hd he hB0 hRB (r := fun _ => r) (fun _ => hr) (w := fun _ => wbar)
    (fun _ => (abs_of_pos hw).le) (S := (c, fun _ => c)) (by rwa [abs_of_nonneg hc])
    (fun _ => by rwa [abs_of_nonneg hc])
  have hx : ∃ X, Tendsto (fun n => (P n).1) atTop (𝓝 X) :=
    ⟨_, tendsto_atTop_ciSup (fun a b hab => (hmono hab).1)
      ⟨B, by rintro _ ⟨n, rfl⟩; exact (abs_le.1 (hbox n).1).2⟩⟩
  have hy : ∀ i, ∃ Y, Tendsto (fun n => (P n).2 i) atTop (𝓝 Y) := fun i =>
    ⟨_, tendsto_atTop_ciSup (fun a b hab => (hmono hab).2 i)
      ⟨B, by rintro _ ⟨n, rfl⟩; exact (abs_le.1 ((hbox n).2 i)).2⟩⟩
  obtain ⟨X, hX⟩ := hx
  choose Y hY using hy
  have hXs := (tendsto_add_atTop_iff_nat 1).2 hX
  have hYX : ∀ i, Y i = X := fun i => by
    have h1 : Tendsto (fun n => (P (n + 1)).2 i) atTop (𝓝 (r i * Y i + (1 - r i) * X)) :=
      ((hY i).const_mul _).add (hXs.const_mul _)
    have h2 := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hY i)) h1
    have h3 : (1 - r i) * (Y i - X) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith [(hr i).2]
    · linarith
  have hcX : c ≤ X := ge_of_tendsto' hX fun n => (hmono (Nat.zero_le n)).1
  refine ⟨X, hcX, ?_, hX, fun i => by have := hY i; rwa [hYX i] at this⟩
  have h1 : Tendsto (fun n => (P (n + 1)).1) atTop (𝓝 (stepX κ φ d q e X Y wbar)) := by
    show Tendsto (fun n => stepX κ φ d q e (P n).1 (P n).2 wbar) atTop _
    unfold stepX
    refine ((hX.sub ((tendsto_finsetSum _ fun j _ => ?_).const_mul κ)).add
      ((tendsto_finsetSum _ fun i _ => ?_).const_mul κ)).add tendsto_const_nhds
    · exact (((soft_continuous (hd j)).tendsto X).comp hX).const_mul _
    · exact (((soft_continuous (he i)).tendsto (Y i)).comp (hY i)).const_mul _
  have h2 := tendsto_nhds_unique hXs h1
  rw [show Y = fun _ => X from funext hYX, stepX_const hd he (hc.trans hcX)] at h2
  have h3 : κ * (wbar - R φ d q e X) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 h.hκ.ne'
  · linarith

/-- The values `|x_t|`, `t ≥ 0`, that shocks bounded by `w̄` can produce from rest at date `0`. -/
def resetSet (κ : ℝ) (φ d : J → ℝ) (q e : I → ℝ) (r : I → ℝ) (wbar : ℝ) : Set ℝ :=
  {v | ∃ (w : ℕ → ℝ) (t : ℕ), (∀ n, |w n| ≤ wbar) ∧
    v = |(path κ φ d q e (fun _ => r) w rest t).1|}

/-- The values `|x_t|`, `t ≥ 0`, when the market is at rest at date `-T`, has no fee before date `0`
and the fee from date `0` on; `T` and the shocks are free. -/
def worstSet (κ : ℝ) (φ d : J → ℝ) (q e : I → ℝ) (r : I → ℝ) (wbar : ℝ) : Set ℝ :=
  {v | ∃ (T : ℕ) (w : ℕ → ℝ) (t : ℕ), (∀ n, |w n| ≤ wbar) ∧
    v = |(path κ φ d q e (fun _ => r) (fun n => w (T + n))
      (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r) w rest T) t).1|}

theorem R_at_zero (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) : R φ d q e 0 = 0 := by
  have h1 : ∀ j, max (0 - d j) 0 = 0 := fun j => max_eq_right (by linarith [hd j])
  have h2 : ∀ i, max (0 - e i) 0 = 0 := fun i => max_eq_right (by linarith [he i])
  simp only [R, h1, h2]; simp

/-- **`bridge_thm_exact` (ii), lower bound.**  From rest with `w ≡ w̄` the path is nondecreasing and
converges to `D_τ`, where `R_τ(D_τ) = w̄`. -/
theorem exact_ii_limit (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) (hw : 0 < wbar)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    Monotone (path κ φ d q e (fun _ => r) (fun _ => wbar) rest) ∧
    R φ d q e (Dreset φ d q e wbar) = wbar ∧
    Tendsto (fun n => (path κ φ d q e (fun _ => r) (fun _ => wbar) rest n).1) atTop
      (𝓝 (Dreset φ d q e wbar)) := by
  obtain ⟨hm, X, h0, hR, hX, -⟩ := limit_from_const h hd he hw hr le_rfl
    ((R_at_zero hd he).le.trans hw.le)
  have hle := Dreset_le h0 hR.ge
  have hge : X ≤ Dreset φ d q e wbar := le_of_tendsto' hX fun n =>
    (le_abs_self _).trans (exact_ii_upper h hd he (fun _ => hr)
      (fun _ => (abs_of_pos hw).le) n)
  have hXD : X = Dreset φ d q e wbar := le_antisymm hge hle
  exact ⟨hm, hXD ▸ hR, hXD ▸ hX⟩

/-- **`bridge_thm_exact` (ii)**: after a reset to rest the supremum of `|x_t|` is `D_τ`. -/
theorem exact_ii (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) (hw : 0 < wbar)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    IsLUB (resetSet κ φ d q e r wbar) (Dreset φ d q e wbar) := by
  constructor
  · rintro v ⟨w, t, hwb, rfl⟩
    exact exact_ii_upper h hd he (fun _ => hr) hwb t
  · intro u hu
    exact le_of_tendsto' (exact_ii_limit h hd he hw hr).2.2 fun n =>
      (le_abs_self _).trans (hu ⟨fun _ => wbar, n, fun _ => (abs_of_pos hw).le, rfl⟩)

/-- **`bridge_thm_exact` (i)**: the supremum of `|x_t|` over `t ≥ 0`, over `T` and over admissible
shocks is `D̄_τ`.  It depends on neither `κ` nor the rates `r`, since `Dbar` does not. -/
theorem exact_i (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) (hw : 0 < wbar)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    IsLUB (worstSet κ φ d q e r wbar) (Dbar φ d q e wbar) := by
  have hwa : |wbar| ≤ wbar := (abs_of_pos hw).le
  constructor
  · rintro v ⟨T, w, t, hwb, rfl⟩
    exact exact_i_upper h hw hd he (fun _ => hr) (fun _ => hr) hwb (fun n => hwb _) T t
  intro u hu
  have hD := D0_pos hw h.hlt
  -- the no-fee path from rest tends to `D_0` in every coordinate
  obtain ⟨-, X0, hX0, hRX0, hx0, hy0⟩ := limit_from_const h (d := fun _ => 0) (e := fun _ => 0)
    (fun _ => le_rfl) (fun _ => le_rfl) hw hr le_rfl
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
  · -- `R_τ < w̄` on `[c, D_0]` for some `0 < c < D_0`
    push Not at hs
    have hev : ∀ᶠ x in 𝓝 (D0 φ q wbar), R φ d q e x < wbar ∧ 0 < x :=
      (((R_continuous φ d q e).tendsto _).eventually_lt_const hs).and (lt_mem_nhds hD)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set c := D0 φ q wbar - ε / 2 with hcdef
    have hcb : ∀ x, c ≤ x → x ≤ D0 φ q wbar → R φ d q e x < wbar ∧ 0 < x := fun x h1 h2 =>
      hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have hc := hcb c le_rfl (by linarith)
    obtain ⟨-, X, hcX, hRX, hX, -⟩ := limit_from_const h hd he hw hr hc.2.le hc.1.le
    have hDX : D0 φ q wbar ≤ X := by
      by_contra hlt
      exact absurd hRX (hcb X hcX (not_le.1 hlt).le).1.ne
    refine (Dbar_le hDX hRX.ge).trans ?_
    have e1 := hx0.eventually (lt_mem_nhds (show c < D0 φ q wbar by linarith))
    have e2 : ∀ᶠ n in atTop, ∀ i, c < (path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r)
        (fun _ => wbar) (0, fun _ => 0) n).2 i :=
      eventually_all.2 fun i => (hy0 i).eventually (lt_mem_nhds (by linarith))
    obtain ⟨T, hT1, hT2⟩ := (e1.and e2).exists
    refine le_of_tendsto' hX fun n => ?_
    have hcmp := path_mono h hd he (r := fun _ => r) (fun _ => hr) (fun _ => wbar)
      (S := (c, fun _ => c)) (S' := path κ φ (fun _ => 0) q (fun _ => 0) (fun _ => r)
        (fun _ => wbar) (0, fun _ => 0) T) ⟨hT1.le, fun i => (hT2 i).le⟩ n
    exact hcmp.1.trans ((le_abs_self _).trans (hu ⟨T, fun _ => wbar, n, fun _ => hwa, rfl⟩))

/-- **Display `bridge_eq_D0`** (the case `τ = 0`): without a fee the supremum of `|x_t|` from rest is
`D_0`. -/
theorem noFee_sup (h : Stab κ φ q) (hw : 0 < wbar) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    IsLUB (resetSet κ φ (fun _ => 0) q (fun _ => 0) r wbar) (D0 φ q wbar) := by
  have hD : Dreset φ (fun _ => 0) q (fun _ => 0) wbar = D0 φ q wbar := by
    refine Dreset_eq (D0_pos hw h.hlt).le (R_noFee_D0 hw h.hlt).ge fun x hx hlt => ?_
    rw [R_noFee φ q hx, ← D0_mul (φ := φ) (q := q) (wbar := wbar) h.hlt]
    exact mul_lt_mul_of_pos_left hlt (by linarith [h.hlt])
  rw [← hD]
  exact exact_ii h (fun _ => le_rfl) (fun _ => le_rfl) hw hr

/-- **`bridge_thm_exact` (iii)**, stated for the supremum itself. -/
theorem exact_iii_sup (h : Stab κ φ q) (hd : ∀ j, 0 ≤ d j) (he : ∀ i, 0 ≤ e i) (hw : 0 < wbar)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i ∧ r i < 1) :
    (sSup (worstSet κ φ d q e r wbar) = D0 φ q wbar ↔
      ∑ j, φ j * min (d j) (D0 φ q wbar) ≤ ∑ i, q i * min (e i) (D0 φ q wbar)) ∧
    (¬ (∑ j, φ j * min (d j) (D0 φ q wbar) ≤ ∑ i, q i * min (e i) (D0 φ q wbar)) →
      D0 φ q wbar < sSup (worstSet κ φ d q e r wbar)) := by
  have hne : (worstSet κ φ d q e r wbar).Nonempty :=
    ⟨_, 0, fun _ => 0, 0, fun _ => by simpa using hw.le, rfl⟩
  rw [(exact_i h hd he hw hr).csSup_eq hne]
  exact exact_iii h he

/-! ## 5. The corrected bound -/

/-- Common core of `bridge_thm_repair` (i) and `bridge_cor_count` (i): if `Σ φ_j d_j ≤ m`, then
`B = (w̄ + m)/(φ - Φ⁺)` satisfies `R_τ(B) ≥ w̄` and `D̄_τ ≤ B`. -/
theorem repair_core (hφ : ∀ j, 0 < φ j) (hq : ∀ i, 0 < q i) (he : ∀ i, 0 ≤ e i) (hw : 0 < wbar)
    {m Φp : ℝ} (hm0 : 0 ≤ m) (hm : ∑ j, φ j * d j ≤ m) (h1 : ∑ i, q i ≤ Φp)
    (h2 : Φp < ∑ j, φ j) :
    wbar ≤ R φ d q e ((wbar + m) / (∑ j, φ j - Φp)) ∧
    Dbar φ d q e wbar ≤ (wbar + m) / (∑ j, φ j - Φp) := by
  have hs : 0 < ∑ j, φ j - Φp := by linarith
  have hB0 : 0 ≤ (wbar + m) / (∑ j, φ j - Φp) := by positivity
  have hBm : (∑ j, φ j - Φp) * ((wbar + m) / (∑ j, φ j - Φp)) = wbar + m :=
    mul_div_cancel₀ _ hs.ne'
  have hR : wbar ≤ R φ d q e ((wbar + m) / (∑ j, φ j - Φp)) := by
    refine le_trans ?_ (R_ge (d := d) hφ hq he hB0)
    nlinarith
  refine ⟨hR, Dbar_le ?_ hR⟩
  unfold D0
  exact div_le_div₀ (by linarith) (by linarith) hs (by linarith)

/-- **`bridge_thm_repair` (i)**, display `bridge_eq_cert`.  `d_j ≤ τ/β` is "conviction at least `β`"
(units that do not pay have `d_j = 0`). -/
theorem repair_i (hφ : ∀ j, 0 < φ j) (hq : ∀ i, 0 < q i) (he : ∀ i, 0 ≤ e i) (hw : 0 < wbar)
    {τ β Φp : ℝ} (hτ : 0 ≤ τ) (hβ : 0 < β) (hdj : ∀ j, d j ≤ τ / β) (h1 : ∑ i, q i ≤ Φp)
    (h2 : Φp < ∑ j, φ j) :
    wbar ≤ R φ d q e ((wbar + (∑ j, φ j) * τ / β) / (∑ j, φ j - Φp)) ∧
    Dbar φ d q e wbar ≤ (wbar + (∑ j, φ j) * τ / β) / (∑ j, φ j - Φp) := by
  have hS : 0 ≤ ∑ j, φ j := Finset.sum_nonneg fun j _ => (hφ j).le
  refine repair_core hφ hq he hw (by positivity) ?_ h1 h2
  rw [mul_div_assoc, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdj j) (hφ j).le

/-- **`bridge_thm_repair` (i), last sentence**: arbitrage units do not pay. -/
theorem repair_i_noPay (hφ : ∀ j, 0 < φ j) (hq : ∀ i, 0 < q i) (he : ∀ i, 0 ≤ e i)
    (hw : 0 < wbar) {Φp : ℝ} (h1 : ∑ i, q i ≤ Φp) (h2 : Φp < ∑ j, φ j) :
    wbar ≤ R φ (fun _ => 0) q e (wbar / (∑ j, φ j - Φp)) ∧
    Dbar φ (fun _ => 0) q e wbar ≤ wbar / (∑ j, φ j - Φp) := by
  simpa using repair_core (d := fun _ : J => 0) hφ hq he hw le_rfl (by simp) h1 h2

/-- `R` when all arbitrage units share a dead zone `d` and all feedback units a dead zone `e`. -/
theorem R_common (φ : J → ℝ) (q : I → ℝ) (d e x : ℝ) :
    R φ (fun _ => d) q (fun _ => e) x =
      (∑ j, φ j) * max (x - d) 0 - (∑ i, q i) * max (x - e) 0 := by
  simp only [R, Finset.sum_mul]

/-- **`bridge_thm_repair` (ii)**: equality in `bridge_eq_cert`.  `R_τ < w̄` below `B`, so `B` is the
first crossing and `D̄_τ = D_τ = B`. -/
theorem repair_ii (hq : ∀ i, 0 < q i) (hw : 0 < wbar) {τ β Φp : ℝ} (hτ : 0 ≤ τ) (hβ : 0 < β)
    (h1 : ∑ i, q i = Φp) (h2 : Φp < ∑ j, φ j) :
    (∀ x, 0 ≤ x → x < (wbar + (∑ j, φ j) * τ / β) / (∑ j, φ j - Φp) →
      R φ (fun _ => τ / β) q (fun _ => 0) x < wbar) ∧
    Dbar φ (fun _ => τ / β) q (fun _ => 0) wbar
      = (wbar + (∑ j, φ j) * τ / β) / (∑ j, φ j - Φp) ∧
    Dreset φ (fun _ => τ / β) q (fun _ => 0) wbar
      = (wbar + (∑ j, φ j) * τ / β) / (∑ j, φ j - Φp) := by
  subst h1
  have hQ : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => (hq i).le
  have hs : 0 < ∑ j, φ j - ∑ i, q i := by linarith
  have ht : 0 ≤ τ / β := by positivity
  set B := (wbar + (∑ j, φ j) * τ / β) / (∑ j, φ j - ∑ i, q i) with hBdef
  have hBm : (∑ j, φ j - ∑ i, q i) * B = wbar + (∑ j, φ j) * (τ / β) := by
    rw [hBdef, mul_div_cancel₀ _ hs.ne', mul_div_assoc]
  have hdB : τ / β ≤ B := by
    by_contra hlt
    nlinarith [mul_nonneg hQ ht, mul_lt_mul_of_pos_left (not_le.1 hlt) hs]
  have hlow : ∀ x, 0 ≤ x → x < B → R φ (fun _ => τ / β) q (fun _ => 0) x < wbar := by
    intro x hx hxB
    rw [R_common, sub_zero, max_eq_left hx]
    rcases le_total x (τ / β) with h | h
    · rw [max_eq_right (by linarith)]
      nlinarith [mul_nonneg hQ hx]
    · rw [max_eq_left (by linarith)]
      nlinarith [mul_lt_mul_of_pos_left hxB hs]
  have hRB : wbar ≤ R φ (fun _ => τ / β) q (fun _ => 0) B := by
    rw [R_common, sub_zero, max_eq_left (ht.trans hdB), max_eq_left (by linarith)]
    nlinarith
  have hDB : D0 φ q wbar ≤ B := by
    unfold D0
    refine div_le_div_of_nonneg_right ?_ hs.le
    have : 0 ≤ (∑ j, φ j) * τ / β := by
      have : 0 ≤ ∑ j, φ j := by linarith
      positivity
    linarith
  exact ⟨hlow, Dbar_eq hDB hRB fun x hx => hlow x ((D0_pos hw h2).le.trans hx),
    Dreset_eq (ht.trans hdB) hRB hlow⟩

/-! ## 6. Common friction: `d_j = τ/φ_j`, `e_i = τ/q_i` -/

/-- **`bridge_cor_count` (i), first claim.** -/
theorem count_i (hφ : ∀ j, 0 < φ j) (hq : ∀ i, 0 < q i) (hw : 0 < wbar) {τ Φp : ℝ} (hτ : 0 ≤ τ)
    (h1 : ∑ i, q i ≤ Φp) (h2 : Φp < ∑ j, φ j) :
    Dbar φ (fun j => τ / φ j) q (fun i => τ / q i) wbar
      ≤ (wbar + Fintype.card J * τ) / (∑ j, φ j - Φp) := by
  refine (repair_core hφ hq (fun i => div_nonneg hτ (hq i).le) hw (by positivity) ?_ h1 h2).2
  have : ∀ j, φ j * (τ / φ j) = τ := fun j => mul_div_cancel₀ _ (hφ j).ne'
  simp [this]

/-- **`bridge_cor_count` (i), second claim**: `Φ = 0` and equal arbitrage units of weight `p`. -/
theorem count_i_equal (hq : ∀ i, 0 < q i) (hw : 0 < wbar) {τ p : ℝ} (hτ : 0 ≤ τ) (hp : 0 < p)
    (heq : ∀ j, φ j = p) (hΦ : ∑ i, q i = 0) (hpos : 0 < ∑ j, φ j) :
    Dbar φ (fun j => τ / φ j) q (fun i => τ / q i) wbar
      = (wbar + Fintype.card J * τ) / ∑ j, φ j := by
  have hI : IsEmpty I := ⟨fun i => by
    have := Finset.single_le_sum (fun i _ => (hq i).le) (Finset.mem_univ i)
    linarith [hq i]⟩
  have h := (repair_ii (φ := φ) hq hw hτ hp hΦ hpos).2.1
  rw [sub_zero] at h
  have e1 : (fun j => τ / φ j) = fun _ => τ / p := funext fun j => by rw [heq j]
  have e2 : (fun i => τ / q i) = fun _ => 0 := funext fun i => hI.elim i
  have e3 : (∑ j, φ j) * τ / p = Fintype.card J * τ := by
    simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  rw [e1, e2, h, e3]

/-- Without a fee the next pricing error depends on the arbitrage weights only through their sum. -/
theorem stepX_noFee (x : ℝ) (y : I → ℝ) (w : ℝ) :
    stepX κ φ (fun _ => 0) q (fun _ => 0) x y w
      = x - κ * ((∑ j, φ j) * x) + κ * ∑ i, q i * y i + κ * w := by
  simp only [stepX, soft_zero, Finset.sum_mul]

/-- No-fee paths depend on the arbitrage weights only through their sum. -/
theorem path_noFee_congr {J' : Type*} [Fintype J'] {φ' : J' → ℝ} (hs : ∑ j, φ j = ∑ j, φ' j)
    (r : ℕ → I → ℝ) (w : ℕ → ℝ) (S : ℝ × (I → ℝ)) (n : ℕ) :
    path κ φ (fun _ => 0) q (fun _ => 0) r w S n
      = path κ φ' (fun _ => 0) q (fun _ => 0) r w S n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [path, step, ih, stepX_noFee, hs]

end basic

/-- **`bridge_cor_count` (i), last sentence.**  Fix the total weight `P`.  For every `M` some number
`n + 1` of equal units (no feedback) has the same total weight, the same no-fee price path as one
unit of weight `P` for all shocks, the same total flow `-P x`, and `D̄_τ > M`. -/
theorem count_i_no_bound {P wbar τ : ℝ} (hP : 0 < P) (hw : 0 < wbar) (hτ : 0 < τ) (M : ℝ) :
    ∃ n : ℕ,
      (∑ _j : Fin (n + 1), P / ((n : ℝ) + 1) = P) ∧
      (∀ x : ℝ, ∑ _j : Fin (n + 1), -(P / ((n : ℝ) + 1)) * x = -P * x) ∧
      (∀ (κ : ℝ) (r : ℕ → Empty → ℝ) (w : ℕ → ℝ) (S : ℝ × (Empty → ℝ)) (t : ℕ),
        path κ (fun _ : Fin (n + 1) => P / ((n : ℝ) + 1)) (fun _ => 0) Empty.elim (fun _ => 0) r w S t
          = path κ (fun _ : Unit => P) (fun _ => 0) Empty.elim (fun _ => 0) r w S t) ∧
      M < Dbar (fun _ : Fin (n + 1) => P / ((n : ℝ) + 1)) (fun _ => τ / (P / ((n : ℝ) + 1)))
        (Empty.elim : Empty → ℝ) (fun i => τ / Empty.elim i) wbar := by
  obtain ⟨n, hn⟩ := exists_nat_gt (M * P / τ)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum : ∑ _j : Fin (n + 1), P / ((n : ℝ) + 1) = P := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp
  refine ⟨n, hsum, fun x => by rw [← Finset.sum_mul, Finset.sum_neg_distrib, hsum], fun κ r w S t => path_noFee_congr (by rw [hsum]; simp) r w S t, ?_⟩
  have h := count_i_equal (φ := fun _ : Fin (n + 1) => P / ((n : ℝ) + 1))
    (q := (Empty.elim : Empty → ℝ)) (fun i => i.elim) hw hτ.le (div_pos hP hn1) (fun _ => rfl)
    (by simp) (by rw [hsum]; exact hP)
  rw [h, hsum, Fintype.card_fin, lt_div_iff₀ hP]
  rw [div_lt_iff₀ hτ] at hn
  push_cast
  nlinarith

section count

variable {φ : J → ℝ} {q : I → ℝ} {wbar : ℝ}

/-- `Σ_i (q_i x - τ)_+ ≤ (Φ x - τ)_+` in the form used by `R`. -/
theorem split_le [Nonempty I] (hq : ∀ i, 0 < q i) {τ x : ℝ} (hτ : 0 ≤ τ) :
    ∑ i, q i * max (x - τ / q i) 0 ≤ (∑ i, q i) * max (x - τ / ∑ i, q i) 0 := by
  classical
  have hQ : 0 < ∑ i, q i := Finset.sum_pos (fun i _ => hq i) Finset.univ_nonempty
  have hle : ∀ i, q i ≤ ∑ i, q i := fun i =>
    Finset.single_le_sum (fun i _ => (hq i).le) (Finset.mem_univ i)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hq i).le
  exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_left hτ (hq i) (hle i)) x) le_rfl

/-- **`bridge_cor_count` (ii)**: for given arbitrage units (any dead zones) and given `Φ > 0`, `D̄_τ`
is largest with one feedback unit. -/
theorem count_ii [Nonempty I] {d : J → ℝ} (hφ : ∀ j, 0 < φ j) (hq : ∀ i, 0 < q i)
    (hlt : ∑ i, q i < ∑ j, φ j) {τ : ℝ} (hτ : 0 ≤ τ) :
    Dbar φ d q (fun i => τ / q i) wbar
      ≤ Dbar φ d (fun _ : Unit => ∑ i, q i) (fun _ => τ / ∑ i, q i) wbar := by
  have hQ : 0 < ∑ i, q i := Finset.sum_pos (fun i _ => hq i) Finset.univ_nonempty
  have hD : D0 φ (fun _ : Unit => ∑ i, q i) wbar = D0 φ q wbar := by simp [D0]
  have hm := Dbar_mem (φ := φ) (d := d) (q := fun _ : Unit => ∑ i, q i)
    (e := fun _ => τ / ∑ i, q i) (wbar := wbar) hφ (fun _ => hQ) (by simpa using hlt)
    (fun _ => div_nonneg hτ hQ.le)
  rw [hD] at hm
  refine Dbar_le hm.1 (hm.2.trans ?_)
  have h := split_le (x := Dbar φ d (fun _ : Unit => ∑ i, q i) (fun _ => τ / ∑ i, q i) wbar) hq hτ
  simp only [R, Finset.univ_unique, Finset.sum_singleton]
  linarith

end count

/-- **`bridge_cor_count` (iii)**: one arbitrage unit of weight `p`, one feedback unit of weight `Q`. -/
theorem count_iii {p Q wbar τ : ℝ} (hQ : 0 < Q) (hlt : Q < p) (hw : 0 < wbar) (hτ : 0 ≤ τ) :
    (τ ≤ Q * (wbar / (p - Q)) →
      Dbar (fun _ : Unit => p) (fun _ => τ / p) (fun _ : Unit => Q) (fun _ => τ / Q) wbar
        = wbar / (p - Q)) ∧
    (Q * (wbar / (p - Q)) < τ →
      Dbar (fun _ : Unit => p) (fun _ => τ / p) (fun _ : Unit => Q) (fun _ => τ / Q) wbar
        = (wbar + τ) / p ∧ wbar / (p - Q) < (wbar + τ) / p) := by
  have hp : 0 < p := hQ.trans hlt
  have hs : 0 < p - Q := by linarith
  have hD : D0 (fun _ : Unit => p) (fun _ : Unit => Q) wbar = wbar / (p - Q) := by simp [D0]
  have hR : ∀ x, R (fun _ : Unit => p) (fun _ => τ / p) (fun _ : Unit => Q) (fun _ => τ / Q) x
      = p * max (x - τ / p) 0 - Q * max (x - τ / Q) 0 := fun x => by simp [R]
  have hpt : p * (τ / p) = τ := mul_div_cancel₀ _ hp.ne'
  have hQt : Q * (τ / Q) = τ := mul_div_cancel₀ _ hQ.ne'
  have hDm : (p - Q) * (wbar / (p - Q)) = wbar := mul_div_cancel₀ _ hs.ne'
  set D := wbar / (p - Q) with hDdef
  constructor
  · intro h
    have h1 : τ / Q ≤ D := by rw [div_le_iff₀ hQ]; linarith
    have h2 : τ / p ≤ τ / Q := div_le_div_of_nonneg_left hτ hQ hlt.le
    refine Dbar_eq (by rw [hD]) ?_ fun x hx hx' => absurd hx' (not_lt.2 (by rwa [hD] at hx))
    rw [hR, max_eq_left (by linarith), max_eq_left (by linarith)]
    nlinarith
  · intro h
    have hBm : p * ((wbar + τ) / p) = wbar + τ := mul_div_cancel₀ _ hp.ne'
    have hDB : D < (wbar + τ) / p := by rw [lt_div_iff₀ hp]; nlinarith
    refine ⟨Dbar_eq (by rw [hD]; exact hDB.le) ?_ fun x hx hx' => ?_, hDB⟩
    · have hBt : (wbar + τ) / p ≤ τ / Q := by
        rw [div_le_div_iff₀ hp hQ]
        nlinarith [mul_lt_mul_of_pos_left h hs]
      rw [hR, max_eq_right (by linarith : (wbar + τ) / p - τ / Q ≤ 0)]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left ((wbar + τ) / p - τ / p) 0) hp.le]
    · rw [hR]
      have h0 : 0 ≤ Q * max (x - τ / Q) 0 := mul_nonneg hQ.le (le_max_right _ _)
      have h1 : p * max (x - τ / p) 0 < wbar := by
        rcases max_cases (x - τ / p) 0 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2]
        · nlinarith [mul_lt_mul_of_pos_left hx' hp]
        · simpa using hw
      linarith

/-! ## 7. The example -/

/-- The path of `bridge_ex_one`: `κ = w̄ = 1`, one arbitrage unit of weight `1/2` and dead zone `2`,
no feedback, `w ≡ 1`, from rest. -/
noncomputable def exPath (n : ℕ) : ℝ :=
  (path 1 (fun _ : Unit => 1 / 2) (fun _ => 2) (Empty.elim : Empty → ℝ) Empty.elim
    (fun _ => Empty.elim) (fun _ => 1) rest n).1

theorem exPath_succ (n : ℕ) : exPath (n + 1) = exPath n - 1 / 2 * soft 2 (exPath n) + 1 := by
  simp [exPath, path, step, stepX]

theorem exPath_closed (n : ℕ) : exPath (n + 2) = 4 - 2 * (1 / 2) ^ n := by
  have s1 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → soft 2 x = 0 := fun x h h' => by
    rw [soft_of_nonneg (by norm_num) h, max_eq_right (by linarith)]
  have x0 : exPath 0 = 0 := rfl
  have x1 : exPath 1 = 1 := by rw [exPath_succ, x0, s1 0 le_rfl (by norm_num)]; norm_num
  induction n with
  | zero => rw [exPath_succ, x1, s1 1 (by norm_num) (by norm_num)]; norm_num
  | succ n ih =>
    have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [exPath_succ, ih, soft_of_nonneg (by norm_num) (by linarith), max_eq_left (by linarith),
      pow_succ]
    ring

/-- **`bridge_ex_one`**, including `D_0 = 2` and `D̄_τ = 4`. -/
theorem ex_one :
    exPath 0 = 0 ∧ exPath 1 = 1 ∧ exPath 2 = 2 ∧ exPath 3 = 3 ∧ exPath 4 = 7 / 2 ∧
    (∀ n, 2 ≤ n → exPath n = 4 - 2 * (1 / 2) ^ (n - 2)) ∧ (∀ n, exPath n < 4) ∧
    Tendsto exPath atTop (𝓝 4) ∧
    D0 (fun _ : Unit => (1 / 2 : ℝ)) (Empty.elim : Empty → ℝ) 1 = 2 ∧
    Dbar (fun _ : Unit => (1 / 2 : ℝ)) (fun _ => 2) (Empty.elim : Empty → ℝ) Empty.elim 1 = 4 := by
  have x0 : exPath 0 = 0 := rfl
  have x1 : exPath 1 = 1 := by
    rw [exPath_succ, x0, soft_of_nonneg (by norm_num) le_rfl]; norm_num
  have hc : ∀ n, 2 ≤ n → exPath n = 4 - 2 * (1 / 2) ^ (n - 2) := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using exPath_closed k
  have hD : D0 (fun _ : Unit => (1 / 2 : ℝ)) (Empty.elim : Empty → ℝ) 1 = 2 := by norm_num [D0]
  have hR : ∀ x, R (fun _ : Unit => (1 / 2 : ℝ)) (fun _ => 2) (Empty.elim : Empty → ℝ) Empty.elim x
      = 1 / 2 * max (x - 2) 0 := fun x => by simp [R]
  refine ⟨x0, x1, ?_, ?_, ?_, hc, fun n => ?_, ?_, hD, ?_⟩
  · rw [hc 2 le_rfl]; norm_num
  · rw [hc 3 (by norm_num)]; norm_num
  · rw [hc 4 (by norm_num)]; norm_num
  · rcases n with _ | _ | n
    · rw [x0]; norm_num
    · rw [x1]; norm_num
    · rw [exPath_closed]
      have : (0 : ℝ) < (1 / 2) ^ n := by positivity
      linarith
  · refine (tendsto_add_atTop_iff_nat 2).1 ?_
    simp only [exPath_closed]
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2
    simpa using h.const_sub 4
  · refine Dbar_eq (by rw [hD]; norm_num) (by rw [hR]; norm_num) fun x _ hx => ?_
    rw [hR]
    rcases max_cases (x - 2) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-! ## 8. The algebra of the entry example -/

/-- Expected next change under the fee, `G(x) = σ_e(x)/4 - σ_2(x)/2`. -/
noncomputable def G (e x : ℝ) : ℝ := 1 / 4 * soft e x - 1 / 2 * soft 2 x

/-- `F(x) = x + G(x)`: under the fee `x_{t+1} = F(x_t) + w_{t+1}`. -/
noncomputable def F (e x : ℝ) : ℝ := x + G e x

/-- `H(x) = E[x_{t+2} - x_{t+1} | x_t = x]` for shocks `±1` with probability `1/2` each. -/
noncomputable def H (e x : ℝ) : ℝ := (G e (F e x + 1) + G e (F e x - 1)) / 2

/-- `F` is the market step of the economy of `bridge_thm_wake`: `κ = 1`, weights `1/2` and `1/4`,
dead zones `2` and `e`, signal `x_t` (rate `r = 0`). -/
theorem F_is_step (e x w : ℝ) :
    stepX 1 (fun _ : Unit => 1 / 2) (fun _ => 2) (fun _ : Unit => 1 / 4) (fun _ => e) x
      (fun _ => x) w = F e x + w := by
  simp [stepX, F, G]; ring

theorem G_odd (e x : ℝ) : G e (-x) = -G e x := by simp only [G, soft_odd]; ring

theorem F_odd (e x : ℝ) : F e (-x) = -F e x := by simp only [F, G_odd]; ring

theorem H_odd (e x : ℝ) : H e (-x) = -H e x := by
  unfold H
  rw [F_odd, show -F e x + 1 = -(F e x - 1) by ring, show -F e x - 1 = -(F e x + 1) by ring,
    G_odd, G_odd]; ring

section wake

variable {e : ℝ}

/-- `G` on `[0,2]`. -/
theorem G_low (he : 0 ≤ e) {x : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 2) : G e x = 1 / 4 * max (x - e) 0 := by
  rw [G, soft_of_nonneg he hx, soft_of_nonneg (by norm_num) hx,
    max_eq_right (by linarith : x - 2 ≤ 0)]; ring

/-- `G` beyond `2`. -/
theorem G_high (he : 0 ≤ e) (he' : e ≤ 1 / 8) {x : ℝ} (hx2 : 2 ≤ x) :
    G e x = 1 - e / 4 - x / 4 := by
  rw [G, soft_of_nonneg he (by linarith), soft_of_nonneg (by norm_num) (by linarith),
    max_eq_left (by linarith : (0 : ℝ) ≤ x - 2), max_eq_left (by linarith : 0 ≤ x - e)]; ring

/-- `F` is strictly increasing. -/
theorem F_strictMono (he : 0 ≤ e) : StrictMono (F e) := by
  intro x y h
  have h1 := soft_incr he h.le
  have h2 := soft_incr (by norm_num : (0 : ℝ) ≤ 2) h.le
  unfold F G
  linarith

/-- **`bridge_thm_wake`, "Dynamics".**  With `B = 8 - e`: `G(B) = -1`, `F(B) + 1 = B`, `|G| ≤ 1` on
`[-B,B]`, `F` increasing, `[-B,B]` invariant under the shocks, and
`|F(x)| + 1 - B = (3/4)(|x| - B)` outside. -/
theorem wake_dynamics (he : 0 ≤ e) (he' : e ≤ 1 / 8) :
    G e (8 - e) = -1 ∧ F e (8 - e) + 1 = 8 - e ∧ (∀ x, |x| ≤ 8 - e → |G e x| ≤ 1) ∧
    Monotone (F e) ∧
    (∀ x w, |x| ≤ 8 - e → |w| ≤ 1 → |F e x + w| ≤ 8 - e) ∧
    (∀ x, 8 - e < |x| → |F e x| + 1 - (8 - e) = 3 / 4 * (|x| - (8 - e))) := by
  have hB : G e (8 - e) = -1 := by rw [G_high he he' (by linarith)]; ring
  have hFB : F e (8 - e) + 1 = 8 - e := by unfold F; rw [hB]; ring
  have hpos : ∀ x, 0 ≤ x → x ≤ 8 - e → |G e x| ≤ 1 := fun x h0 h1 => by
    rcases le_total x 2 with h | h
    · rw [G_low he h0 h, abs_of_nonneg (by positivity)]
      have : max (x - e) 0 ≤ 2 := max_le (by linarith) (by norm_num)
      linarith
    · rw [G_high he he' h, abs_le]; constructor <;> linarith
  refine ⟨hB, hFB, fun x hx => ?_, (F_strictMono he).monotone, fun x w hx hw => ?_, fun x hx => ?_⟩
  · rcases le_total 0 x with h | h
    · exact hpos x h (by rwa [abs_of_nonneg h] at hx)
    · rw [abs_of_nonpos h] at hx
      have := hpos (-x) (by linarith) hx
      rwa [G_odd, abs_neg] at this
  · rw [abs_le] at *
    have h1 := (F_strictMono he).monotone hx.2
    have h2 := (F_strictMono he).monotone hx.1
    rw [F_odd] at h2
    constructor <;> linarith
  · have key : ∀ x, 8 - e < x → |F e x| + 1 - (8 - e) = 3 / 4 * (x - (8 - e)) := fun x hx => by
      have : F e x = 3 / 4 * x + 1 - e / 4 := by
        unfold F; rw [G_high he he' (by linarith)]; ring
      rw [this, abs_of_nonneg (by linarith)]; ring
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hx ⊢; exact key x hx
    · rw [abs_of_nonpos h] at hx ⊢
      have := key (-x) hx
      rwa [F_odd, abs_neg] at this

/-- **`bridge_thm_wake`, "Return in the band".**  For `0 < x ≤ 4/5` and `m = F(x)`:
`x ≤ m ≤ 1` and `x/4 ≤ H(x) ≤ 1/4`. -/
theorem wake_band (he : 0 ≤ e) (he' : e ≤ 1 / 8) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 4 / 5) :
    (x ≤ F e x ∧ F e x ≤ 1) ∧ x / 4 ≤ H e x ∧ H e x ≤ 1 / 4 := by
  have hF : F e x = x + 1 / 4 * max (x - e) 0 := by unfold F; rw [G_low he hx.le (by linarith)]
  have hm : x ≤ F e x ∧ F e x ≤ 1 := by
    rw [hF]
    have h1 : 0 ≤ max (x - e) 0 := le_max_right _ _
    have h2 : max (x - e) 0 ≤ x := max_le (by linarith) hx.le
    constructor <;> linarith
  refine ⟨hm, ?_⟩
  have hH : H e x = 1 / 8 * ((1 + F e x - e) - max (1 - F e x - e) 0) := by
    unfold H
    rw [show F e x - 1 = -(1 - F e x) by ring, G_odd, G_low he (by linarith) (by linarith),
      G_low he (by linarith) (by linarith), max_eq_left (by linarith : 0 ≤ F e x + 1 - e)]
    ring
  rw [hH]
  rcases max_cases (1 - F e x - e) 0 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> constructor <;> linarith

/-- On the whole band `1/8 ≤ |x| ≤ 4/5`: `H(x)` has the sign of `x` and `1/32 ≤ |H(x)| ≤ 1/4`. -/
theorem wake_band_abs (he : 0 ≤ e) (he' : e ≤ 1 / 8) {x : ℝ} (hx : 1 / 8 ≤ |x|)
    (hx' : |x| ≤ 4 / 5) : 1 / 32 ≤ |H e x| ∧ |H e x| ≤ 1 / 4 ∧ 0 < x * H e x := by
  have key : ∀ x, 1 / 8 ≤ x → x ≤ 4 / 5 → 1 / 32 ≤ |H e x| ∧ |H e x| ≤ 1 / 4 ∧ 0 < x * H e x :=
    fun x h1 h2 => by
      have h := (wake_band he he' (by linarith : 0 < x) h2).2
      rw [abs_of_nonneg (by linarith)]
      exact ⟨by linarith, h.2, mul_pos (by linarith) (by linarith)⟩
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx hx'; exact key x hx hx'
  · rw [abs_of_nonpos h] at hx hx'
    have := key (-x) hx hx'
    rwa [H_odd, abs_neg, neg_mul_neg] at this

/-- **`bridge_thm_wake` (i), algebra.**  Without a fee the map is `x ↦ (3/4)x + w` and the two-step
drift `E[x_{t+2} - x_{t+1} | x_t = x]` is `-(3/16) x`. -/
theorem wake_noFee (x w : ℝ) :
    stepX 1 (fun _ : Unit => 1 / 2) (fun _ => 0) (fun _ : Unit => 1 / 4) (fun _ => 0) x
      (fun _ => x) w = 3 / 4 * x + w ∧
    (((3 / 4 * (3 / 4 * x + 1) - (3 / 4 * x + 1)) + (3 / 4 * (3 / 4 * x - 1) - (3 / 4 * x - 1))) / 2
      = -(3 / 16) * x) := by
  refine ⟨?_, by ring⟩
  simp [stepX, soft_zero]; ring

/-! ### Ten-step reachability -/

/-- `x` can be brought into the band by at most `n` shocks, each `1` or `-1`. -/
def Reach (e : ℝ) : ℕ → ℝ → Prop
  | 0, x => 1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5
  | n + 1, x => (1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5) ∨ Reach e n (F e x + 1) ∨ Reach e n (F e x - 1)

theorem reach_succ {n : ℕ} {x : ℝ} (h : Reach e n x) : Reach e (n + 1) x := by
  induction n generalizing x with
  | zero => exact Or.inl h
  | succ n ih =>
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (ih h))
    · exact Or.inr (Or.inr (ih h))

theorem reach_mono {n m : ℕ} (hnm : n ≤ m) {x : ℝ} (h : Reach e n x) : Reach e m x := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact reach_succ ih

theorem reach_neg {n : ℕ} {x : ℝ} (h : Reach e n x) : Reach e n (-x) := by
  induction n generalizing x with
  | zero => simpa [Reach] using h
  | succ n ih =>
    rcases h with h | h | h
    · exact Or.inl (by simpa using h)
    · refine Or.inr (Or.inr ?_)
      have := ih h
      rwa [show -(F e x + 1) = F e (-x) - 1 by rw [F_odd]; ring] at this
    · refine Or.inr (Or.inl ?_)
      have := ih h
      rwa [show -(F e x - 1) = F e (-x) + 1 by rw [F_odd]; ring] at this

/-- `Reach` says what its name says: some shock sequence with values `±1` puts the path
`x_{k+1} = F(x_k) + w_k` in the band at some date `k ≤ n`. -/
theorem reach_path {n : ℕ} {x : ℝ} (h : Reach e n x) :
    ∃ (w : ℕ → ℝ) (z : ℕ → ℝ) (k : ℕ), (∀ i, w i = 1 ∨ w i = -1) ∧ z 0 = x ∧
      (∀ i, z (i + 1) = F e (z i) + w i) ∧ k ≤ n ∧ 1 / 8 ≤ |z k| ∧ |z k| ≤ 4 / 5 := by
  have stay : ∀ (x : ℝ) (n : ℕ), (1 / 8 ≤ |x| ∧ |x| ≤ 4 / 5) →
      ∃ (w : ℕ → ℝ) (z : ℕ → ℝ) (k : ℕ), (∀ i, w i = 1 ∨ w i = -1) ∧ z 0 = x ∧
      (∀ i, z (i + 1) = F e (z i) + w i) ∧ k ≤ n ∧ 1 / 8 ≤ |z k| ∧ |z k| ≤ 4 / 5 :=
    fun x n h => ⟨fun _ => 1, fun i => (fun y => F e y + 1)^[i] x, 0, fun _ => Or.inl rfl, rfl,
      fun i => Function.iterate_succ_apply' _ _ _, Nat.zero_le _, h⟩
  have cons : ∀ (x s : ℝ) (n : ℕ), (s = 1 ∨ s = -1) →
      (∃ (w : ℕ → ℝ) (z : ℕ → ℝ) (k : ℕ), (∀ i, w i = 1 ∨ w i = -1) ∧ z 0 = F e x + s ∧
        (∀ i, z (i + 1) = F e (z i) + w i) ∧ k ≤ n ∧ 1 / 8 ≤ |z k| ∧ |z k| ≤ 4 / 5) →
      ∃ (w : ℕ → ℝ) (z : ℕ → ℝ) (k : ℕ), (∀ i, w i = 1 ∨ w i = -1) ∧ z 0 = x ∧
        (∀ i, z (i + 1) = F e (z i) + w i) ∧ k ≤ n + 1 ∧ 1 / 8 ≤ |z k| ∧ |z k| ≤ 4 / 5 := by
    rintro x s n hs ⟨w, z, k, hw, hz0, hz, hk, hb⟩
    refine ⟨fun i => Nat.casesOn i s w, fun i => Nat.casesOn i x z, k + 1, ?_, rfl, ?_,
      Nat.succ_le_succ hk, hb⟩
    · rintro (_ | i)
      · exact hs
      · exact hw i
    · rintro (_ | i)
      · exact hz0
      · exact hz i
  induction n generalizing x with
  | zero => exact stay x 0 h
  | succ n ih =>
    rcases h with h | h | h
    · exact stay x _ h
    · exact cons x 1 n (Or.inl rfl) (ih h)
    · exact cons x (-1) n (Or.inr rfl) (ih (by rwa [← sub_eq_add_neg]))

/-- Stage 3: from `|x| ≤ 4/5` at most two steps. -/
theorem reach_two (he : 0 ≤ e) (he' : e ≤ 1 / 8) {x : ℝ} (hx : |x| ≤ 4 / 5) : Reach e 2 x := by
  have key : ∀ x, 0 ≤ x → x ≤ 4 / 5 → Reach e 2 x := fun x h0 h1 => by
    rcases le_or_gt (1 / 8) x with h | h
    · exact Or.inl (by rw [abs_of_nonneg h0]; exact ⟨h, h1⟩)
    · refine Or.inr (Or.inl (Or.inr (Or.inr ?_)))
      have hF : F e x = x + 1 / 4 * max (x - e) 0 := by
        unfold F; rw [G_low he h0 (by linarith)]
      have a1 : 0 ≤ max (x - e) 0 := le_max_right _ _
      have a2 : max (x - e) 0 ≤ x := max_le (by linarith) h0
      have hF2 : F e (F e x + 1) = (F e x + 1) + 1 / 4 * (F e x + 1 - e) := by
        rw [F, G_low he (by linarith) (by linarith), max_eq_left (by linarith)]
      show 1 / 8 ≤ |F e (F e x + 1) - 1| ∧ |F e (F e x + 1) - 1| ≤ 4 / 5
      rw [hF2, abs_of_nonneg (by linarith)]
      constructor <;> linarith
  rcases le_total 0 x with h | h
  · exact key x h (by rwa [abs_of_nonneg h] at hx)
  · rw [abs_of_nonpos h] at hx
    simpa using reach_neg (key (-x) (by linarith) hx)

/-- Stage 2: from `4/5 < x ≤ 2` the shock `-1` leads into `(-1/5, x - 1/2]`. -/
theorem stage_two (he : 0 ≤ e) (he' : e ≤ 1 / 8) {x : ℝ} (hx : 4 / 5 < x) (hx2 : x ≤ 2) :
    -(1 / 5) < F e x - 1 ∧ F e x - 1 ≤ x - 1 / 2 := by
  rw [F, G_low he (by linarith) hx2, max_eq_left (by linarith)]
  constructor <;> linarith

theorem reach_mid (he : 0 ≤ e) (he' : e ≤ 1 / 8) (k : ℕ) {x : ℝ} (h0 : -(4 / 5) ≤ x) (h2 : x ≤ 2)
    (hx : x ≤ 4 / 5 + k / 2) : Reach e (k + 2) x := by
  induction k generalizing x with
  | zero => exact reach_two he he' (abs_le.2 ⟨by linarith, by simpa using hx⟩)
  | succ k ih =>
    rcases le_or_gt x (4 / 5) with h | h
    · exact reach_mono (by omega) (reach_two he he' (abs_le.2 ⟨by linarith, h⟩))
    · have hs := stage_two he he' h h2
      push_cast at hx
      exact Or.inr (Or.inr (ih (by linarith) (by linarith) (by linarith)))

theorem reach_high (he : 0 ≤ e) (he' : e ≤ 1 / 8) (k : ℕ) {x : ℝ} (h0 : 0 ≤ x)
    (hx : x * (3 / 4) ^ k ≤ 2) : Reach e (k + 5) x := by
  induction k generalizing x with
  | zero => exact reach_mid he he' 3 (by linarith) (by simpa using hx) (by
      have : x ≤ 2 := by simpa using hx
      norm_num; linarith)
  | succ k ih =>
    rcases le_or_gt x 2 with h | h
    · exact reach_mono (by omega) (reach_mid he he' 3 (by linarith) h (by norm_num; linarith))
    · have hF : F e x - 1 = 3 / 4 * x - e / 4 := by
        unfold F; rw [G_high he he' h.le]; ring
      refine Or.inr (Or.inr (ih (by linarith) ?_))
      have hp : (0 : ℝ) ≤ (3 / 4) ^ k := by positivity
      rw [pow_succ] at hx
      rw [hF]
      nlinarith

/-- **`bridge_thm_wake`, "The band has positive probability", deterministic part.**  From every
`|x| ≤ 8` some sequence of at most ten shocks `±1` leads into the band `1/8 ≤ |x| ≤ 4/5`. -/
theorem wake_reach (he : 0 ≤ e) (he' : e ≤ 1 / 8) {x : ℝ} (hx : |x| ≤ 8) :
    ∃ (w : ℕ → ℝ) (z : ℕ → ℝ) (k : ℕ), (∀ i, w i = 1 ∨ w i = -1) ∧ z 0 = x ∧
      (∀ i, z (i + 1) = F e (z i) + w i) ∧ k ≤ 10 ∧ 1 / 8 ≤ |z k| ∧ |z k| ≤ 4 / 5 := by
  have key : ∀ x, 0 ≤ x → x ≤ 8 → Reach e 10 x := fun x h0 h1 =>
    reach_high he he' 5 h0 (by norm_num; linarith)
  refine reach_path ?_
  rcases le_total 0 x with h | h
  · exact key x h (by rwa [abs_of_nonneg h] at hx)
  · rw [abs_of_nonpos h] at hx
    simpa using reach_neg (key (-x) (by linarith) hx)

end wake

/-! ## 9. Which rate gives the lowest bound after a reset -/

section trade

variable {φ : J → ℝ} {q : I → ℝ} {wbar : ℝ}

/-- With common dead zones `d` (arbitrage) and `e` (feedback), `D_τ` is the larger of the two printed
expressions `(w̄ + φd - Φe)/(φ - Φ)` and `w̄/φ + d`: the first when `w̄/φ + d ≥ e`, the second when
`w̄/φ + d ≤ e`. -/
theorem trade_D (hq : ∀ i, 0 < q i) (hw : 0 < wbar) (hlt : ∑ i, q i < ∑ j, φ j) {d e : ℝ}
    (hd : 0 ≤ d) :
    (e ≤ wbar / (∑ j, φ j) + d → Dreset φ (fun _ => d) q (fun _ => e) wbar
      = (wbar + (∑ j, φ j) * d - (∑ i, q i) * e) / (∑ j, φ j - ∑ i, q i)) ∧
    (wbar / (∑ j, φ j) + d ≤ e → Dreset φ (fun _ => d) q (fun _ => e) wbar
      = wbar / (∑ j, φ j) + d) ∧
    Dreset φ (fun _ => d) q (fun _ => e) wbar
      = max ((wbar + (∑ j, φ j) * d - (∑ i, q i) * e) / (∑ j, φ j - ∑ i, q i))
        (wbar / (∑ j, φ j) + d) := by
  have hQ : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => (hq i).le
  have hR := R_common φ q d e
  set P := ∑ j, φ j
  set Q := ∑ i, q i
  have hP : 0 < P := by linarith
  have hs : 0 < P - Q := by linarith
  have hc : P * (wbar / P) = wbar := mul_div_cancel₀ _ hP.ne'
  have hc0 : 0 < wbar / P := div_pos hw hP
  set c := wbar / P
  set B := (wbar + P * d - Q * e) / (P - Q) with hBdef
  have hBm : (P - Q) * B = wbar + P * d - Q * e := by rw [hBdef, mul_div_cancel₀ _ hs.ne']
  have low : ∀ x, x < c + d → P * max (x - d) 0 < wbar := fun x hx => by
    rcases max_cases (x - d) 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · nlinarith
    · simpa using hw
  have A1 : e ≤ c + d → c + d ≤ B := fun h => by
    by_contra hn
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 hn) hs, mul_le_mul_of_nonneg_left h hQ]
  have A2 : c + d ≤ e → B ≤ c + d := fun h => by
    by_contra hn
    nlinarith [mul_lt_mul_of_pos_left (not_le.1 hn) hs, mul_le_mul_of_nonneg_left h hQ]
  have C1 : e ≤ c + d → Dreset φ (fun _ => d) q (fun _ => e) wbar = B := fun h => by
    have hB := A1 h
    refine Dreset_eq (by linarith) ?_ fun x _ hx => ?_
    · rw [hR, max_eq_left (by linarith), max_eq_left (by linarith)]; nlinarith
    · rw [hR]
      rcases lt_or_ge x (c + d) with h1 | h1
      · have := low x h1
        have := mul_nonneg hQ (le_max_right (x - e) 0)
        linarith
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        nlinarith [mul_lt_mul_of_pos_left hx hs]
  have C2 : c + d ≤ e → Dreset φ (fun _ => d) q (fun _ => e) wbar = c + d := fun h => by
    refine Dreset_eq (by linarith) ?_ fun x _ hx => ?_
    · rw [hR, max_eq_left (by linarith), max_eq_right (by linarith)]; nlinarith
    · rw [hR]
      have := low x hx
      have := mul_nonneg hQ (le_max_right (x - e) 0)
      linarith
  refine ⟨C1, C2, ?_⟩
  rcases le_total e (c + d) with h | h
  · rw [C1 h, max_eq_left (A1 h)]
  · rw [C2 h, max_eq_right (A2 h)]

/-- `D_τ` as a function of the rate: all arbitrage units have conviction `βA`, all feedback units
`βF`, all pay. -/
noncomputable def Drate (φ : J → ℝ) (q : I → ℝ) (wbar βA βF τ : ℝ) : ℝ :=
  Dreset φ (fun _ => τ / βA) q (fun _ => τ / βF) wbar

/-- The rate `τ*` of `bridge_prop_trade` (ii). -/
noncomputable def tauStar (φ : J → ℝ) (wbar βA βF : ℝ) : ℝ :=
  wbar / (∑ j, φ j) * (βA * βF / (βA - βF))

/-- **`bridge_prop_trade` (ii), closed forms** (display `bridge_eq_Dform`).
Case `d ≥ e` (`τ/βA ≥ τ/βF`): the first form.  Case `d < e`: `w̄/φ + d` if and only if `τ ≥ τ*`,
and the first form for `τ ≤ τ*`. -/
theorem trade_forms (hq : ∀ i, 0 < q i) (hw : 0 < wbar) (hlt : ∑ i, q i < ∑ j, φ j)
    {βA βF τ : ℝ} (hA : 0 < βA) (hF : 0 < βF) (hτ : 0 ≤ τ) :
    (τ / βF ≤ τ / βA → Drate φ q wbar βA βF τ
      = (wbar + (∑ j, φ j) * (τ / βA) - (∑ i, q i) * (τ / βF)) / (∑ j, φ j - ∑ i, q i)) ∧
    (βF < βA → τ ≤ tauStar φ wbar βA βF → Drate φ q wbar βA βF τ
      = (wbar + (∑ j, φ j) * (τ / βA) - (∑ i, q i) * (τ / βF)) / (∑ j, φ j - ∑ i, q i)) ∧
    (βF < βA → tauStar φ wbar βA βF ≤ τ → Drate φ q wbar βA βF τ
      = wbar / (∑ j, φ j) + τ / βA) := by
  have hQ : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => (hq i).le
  have hP : 0 < ∑ j, φ j := by linarith
  have hD := trade_D (e := τ / βF) hq hw hlt (div_nonneg hτ hA.le)
  have hc0 : 0 < wbar / (∑ j, φ j) := div_pos hw hP
  -- `τ/βF - τ/βA = τ (βA - βF)/(βA βF)`
  have hdiff : τ / βF - τ / βA = τ * ((βA - βF) / (βA * βF)) := by field_simp
  have hstar : βF < βA →
      tauStar φ wbar βA βF * ((βA - βF) / (βA * βF)) = wbar / (∑ j, φ j) := fun h => by
    have : βA - βF ≠ 0 := by linarith
    unfold tauStar; field_simp
  have hk : βF < βA → 0 < (βA - βF) / (βA * βF) := fun h => div_pos (by linarith) (by positivity)
  refine ⟨fun h => hD.1 (by linarith), fun h h1 => hD.1 ?_, fun h h1 => hD.2.1 ?_⟩
  · have := mul_le_mul_of_nonneg_right h1 (hk h).le
    linarith [hstar h]
  · have := mul_le_mul_of_nonneg_right h1 (hk h).le
    linarith [hstar h]

/-- `D_τ` at rate `0` is `D_0`. -/
theorem Drate_zero (hq : ∀ i, 0 < q i) (hw : 0 < wbar) (hlt : ∑ i, q i < ∑ j, φ j)
    {βA βF : ℝ} (hA : 0 < βA) (hF : 0 < βF) : Drate φ q wbar βA βF 0 = D0 φ q wbar := by
  rw [(trade_forms hq hw hlt hA hF le_rfl).1 (by simp)]
  simp [D0]

/-- **`bridge_prop_trade` (ii), first case**: if `φ/βA ≥ Φ/βF` then `D_τ` is nondecreasing on
`τ ≥ 0`, so `ḡ` is a best rate among `τ ≥ ḡ`. -/
theorem trade_case_one (hq : ∀ i, 0 < q i) (hw : 0 < wbar) (hlt : ∑ i, q i < ∑ j, φ j)
    {βA βF : ℝ} (hA : 0 < βA)
    (h : (∑ i, q i) / βF ≤ (∑ j, φ j) / βA) :
    MonotoneOn (Drate φ q wbar βA βF) (Set.Ici 0) ∧
    ∀ g, 0 < g → ∀ τ, g ≤ τ → Drate φ q wbar βA βF g ≤ Drate φ q wbar βA βF τ := by
  have hm : MonotoneOn (Drate φ q wbar βA βF) (Set.Ici 0) := by
    intro s hs t ht hst
    have hs' : (0 : ℝ) ≤ s := hs
    have ht' : (0 : ℝ) ≤ t := ht
    unfold Drate
    rw [(trade_D hq hw hlt (div_nonneg hs' hA.le)).2.2,
      (trade_D hq hw hlt (div_nonneg ht' hA.le)).2.2]
    refine max_le_max (div_le_div_of_nonneg_right ?_ (by linarith)) ?_
    · have e1 : ∀ u : ℝ, (∑ j, φ j) * (u / βA) - (∑ i, q i) * (u / βF)
          = u * ((∑ j, φ j) / βA - (∑ i, q i) / βF) := fun u => by ring
      have := mul_le_mul_of_nonneg_right hst (sub_nonneg.2 h)
      linarith [e1 s, e1 t]
    · have := div_le_div_of_nonneg_right hst hA.le
      linarith
  exact ⟨hm, fun g hg τ hgt => hm hg.le (hg.le.trans hgt) hgt⟩

/-- **`bridge_prop_trade` (ii), second case**: if `φ/βA < Φ/βF` then `βF < βA`, `τ* > 0`, `D_τ`
decreases strictly on `[0,τ*]` and increases strictly on `[τ*,∞)`, the best rate among `τ ≥ ḡ` is
`max ḡ τ*`, and `D_{τ*} = (w̄/φ) βA/(βA - βF) < D_0`. -/
theorem trade_case_two (hq : ∀ i, 0 < q i) (hw : 0 < wbar) (hlt : ∑ i, q i < ∑ j, φ j)
    {βA βF : ℝ} (hA : 0 < βA) (hF : 0 < βF)
    (h : (∑ j, φ j) / βA < (∑ i, q i) / βF) :
    βF < βA ∧ 0 < tauStar φ wbar βA βF ∧
    StrictAntiOn (Drate φ q wbar βA βF) (Set.Icc 0 (tauStar φ wbar βA βF)) ∧
    StrictMonoOn (Drate φ q wbar βA βF) (Set.Ici (tauStar φ wbar βA βF)) ∧
    (∀ g, 0 < g → ∀ τ, g ≤ τ →
      Drate φ q wbar βA βF (max g (tauStar φ wbar βA βF)) ≤ Drate φ q wbar βA βF τ) ∧
    Drate φ q wbar βA βF (tauStar φ wbar βA βF) = wbar / (∑ j, φ j) * (βA / (βA - βF)) ∧
    Drate φ q wbar βA βF (tauStar φ wbar βA βF) < D0 φ q wbar := by
  have hQ : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => (hq i).le
  have hP : 0 < ∑ j, φ j := by linarith
  have hs : 0 < ∑ j, φ j - ∑ i, q i := by linarith
  have hAF : βF < βA := by
    rw [div_lt_div_iff₀ hA hF] at h
    by_contra hn
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hn) hQ]
  have hsub : 0 < βA - βF := by linarith
  have hT : 0 < tauStar φ wbar βA βF := by unfold tauStar; positivity
  have hanti : StrictAntiOn (Drate φ q wbar βA βF) (Set.Icc 0 (tauStar φ wbar βA βF)) := by
    intro s hs' t ht hst
    rw [(trade_forms hq hw hlt hA hF hs'.1).2.1 hAF hs'.2,
      (trade_forms hq hw hlt hA hF ht.1).2.1 hAF ht.2]
    refine div_lt_div_of_pos_right ?_ hs
    have e1 : ∀ u : ℝ, (∑ j, φ j) * (u / βA) - (∑ i, q i) * (u / βF)
        = -(u * ((∑ i, q i) / βF - (∑ j, φ j) / βA)) := fun u => by ring
    have := mul_lt_mul_of_pos_right hst (sub_pos.2 h)
    linarith [e1 s, e1 t]
  have hmono : StrictMonoOn (Drate φ q wbar βA βF) (Set.Ici (tauStar φ wbar βA βF)) := by
    intro s hs' t ht hst
    have hs1 : tauStar φ wbar βA βF ≤ s := hs'
    have ht1 : tauStar φ wbar βA βF ≤ t := ht
    rw [(trade_forms hq hw hlt hA hF (hT.le.trans hs1)).2.2 hAF hs1,
      (trade_forms hq hw hlt hA hF (hT.le.trans ht1)).2.2 hAF ht1]
    have := div_lt_div_of_pos_right hst hA
    linarith
  refine ⟨hAF, hT, hanti, hmono, fun g hg τ hgt => ?_, ?_, ?_⟩
  · rcases le_total (tauStar φ wbar βA βF) τ with h1 | h1
    · exact hmono.monotoneOn (Set.mem_Ici.2 (le_max_right _ _)) h1 (max_le hgt h1)
    · rw [max_eq_right (hgt.trans h1)]
      exact hanti.antitoneOn ⟨hg.le.trans hgt, h1⟩ ⟨hT.le, le_rfl⟩ h1
  · rw [(trade_forms hq hw hlt hA hF hT.le).2.2 hAF le_rfl]
    unfold tauStar
    field_simp
    ring
  · rw [← Drate_zero hq hw hlt hA hF]
    exact hanti ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT

end trade

end V77KinkBound

#print axioms V77KinkBound.bridge_lem_box
#print axioms V77KinkBound.bridge_lem_box_pooled
#print axioms V77KinkBound.box_forever
#print axioms V77KinkBound.exact_i_upper
#print axioms V77KinkBound.exact_ii_upper
#print axioms V77KinkBound.survive_iff
#print axioms V77KinkBound.exact_iii
#print axioms V77KinkBound.limit_from_const
#print axioms V77KinkBound.exact_ii_limit
#print axioms V77KinkBound.exact_ii
#print axioms V77KinkBound.exact_i
#print axioms V77KinkBound.noFee_sup
#print axioms V77KinkBound.exact_iii_sup
#print axioms V77KinkBound.repair_i
#print axioms V77KinkBound.repair_i_noPay
#print axioms V77KinkBound.repair_ii
#print axioms V77KinkBound.count_i
#print axioms V77KinkBound.count_i_equal
#print axioms V77KinkBound.count_i_no_bound
#print axioms V77KinkBound.count_ii
#print axioms V77KinkBound.count_iii
#print axioms V77KinkBound.ex_one
#print axioms V77KinkBound.F_is_step
#print axioms V77KinkBound.wake_dynamics
#print axioms V77KinkBound.wake_band
#print axioms V77KinkBound.wake_band_abs
#print axioms V77KinkBound.wake_noFee
#print axioms V77KinkBound.wake_reach
#print axioms V77KinkBound.trade_D
#print axioms V77KinkBound.trade_forms
#print axioms V77KinkBound.trade_case_one
#print axioms V77KinkBound.trade_case_two
#print axioms V77KinkBound.soft_eq
#print axioms V77KinkBound.soft_odd
#print axioms V77KinkBound.soft_of_nonneg
#print axioms V77KinkBound.soft_mono
#print axioms V77KinkBound.soft_lipschitz
#print axioms V77KinkBound.abs_soft_le
