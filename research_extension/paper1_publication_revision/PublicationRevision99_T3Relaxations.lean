import Mathlib

/-!
# Paper 1, Revision 99 (Workstream T3): Relaxing the Strongest Economic Restrictions

Formal Lean 4 proofs extending Technical Appendix Sections T15 (`prop:lucas`),
T16 (`prop:hetimpact`), and T21 (`prop:primitives`) along five priority-ordered
relaxations while preserving Paper 1's central aggregate-vs-composition boundary:

* **Part 1 (Priority 1 — Heterogeneous Impact `κ_i ≠ κ`):**
  Weighted-survival sufficiency (`proportional_repricing_sufficient`), exact
  necessary-and-sufficient constant-multiplier characterization
  (`weighted_survival_iff_constant_multiplier`), exact bias identity and
  `O(Δκ / κ̄)` dispersion bound under additive dealer repricing
  (`additive_repricing_error_identity`, `additive_repricing_bias_bound`),
  explicit aggregation-failure counterexamples with identical observable price
  kernels at every lag `m : ℕ` under swapped repricing
  (`counterexample_1A_swapped_repricing`), uniform flow caps
  (`counterexample_1B_uniform_cap`), and endogenous dealer repricing
  (`counterexample_1C_proportional_eq_invariance`,
  `counterexample_1C_nonprop_eq_divergence`).

* **Part 2 (Priority 2 — Misspecified / Estimated Dealer Knowledge of `S_M`):**
  Existence and sharp root perturbation bound `|D̂_θ - D_θ| ≤ (θ κ_max / ν) ε_S`
  under fold slope margin `ν > 0` (`slope_lower_bound_of_deriv`,
  `misspecified_root_perturbation`, `misspecified_root_exists`), exact
  pathwise closed-loop recursion and exact realized effective budget identity
  when dealers price at `(κ̂, D̂_θ)` while true traders follow `M`
  (`misspecified_realized_recursion_step`, `misspecified_realized_budget_eq`),
  realized-budget perturbation bound (`realized_budget_perturbation_bound`),
  consistency-vs-bias boundary (`consistency_vs_bias_bound`), and irreducible
  structural-bias lower bound floor (`persistent_misspecification_bias_floor`).

* **Part 3 (Priority 3 — Bounded Endogenous Retained-Rule Responses):**
  Unified Stieltjes perturbation bound for simultaneous weight and memory
  shifts (`endogenous_stieltjes_bound`), additive bias bounds for fixed-impact
  uniform cuts, pilot differences, and dealer-equilibrium cuts
  (`fixed_cut_endogenous_bias`, `pilot_diff_endogenous_bias`,
  `eq_cut_endogenous_root_bound`, `eq_cut_endogenous_budget_bound`), two-point
  zero-KL minimax lower bound and risk sandwich `≍ ψ(T) + ε_end`
  (`endogenous_two_point_lower_bound`, `endogenous_minimax_risk_sandwich`), and
  sharp survival-radius vs breakdown dichotomy across a ceiling margin
  (`endogenous_survival_radius`, `endogenous_breakdown_beyond_margin`).

* **Part 4 (Priority 4 — Multiple-Root Regions & Branch Switching):**
  Global strict-convexity root trichotomy (`strict_convex_root_trichotomy`)
  with zero roots (`m > 0`), unique fold root (`m = 0`), or exactly two roots
  `x_- < x_v < x_+` with opposite slopes `d_- < 0 < d_+` and exact convexity
  jump-size lower bound (`m < 0`), curvature lower and upper jump-size bounds
  (`jump_size_curvature_bounds`), low-load single-root elimination
  (`single_root_of_nonpos_left_endpoint`), opposite comparative statics under
  cuts (`opposite_comparative_statics`), and an explicit exact-rational
  Pythagorean-triple witness sharing identical known dealer primitives and the
  exact same observed pre-cut root `D₀ = 4/5` on opposite branches
  (`pythagorean_same_root_opposite_branch_witness`).

* **Part 5 (Priority 5 — Zero / Vanishing Weights):**
  Uniform-cut root and budget stability `O(w_j / (D_θ - r_j))` away from folds
  and poles (`vanishing_weight_uniform_cut_root_bound`,
  `vanishing_weight_uniform_cut_budget_bound`), automatic pole separation for
  tightening cuts on the principal branch
  (`tightening_cut_automatic_pole_separation`), near-pole Stieltjes spike
  (`near_pole_stieltjes_spike`), catastrophic equilibrium breakdown from an
  arbitrarily faint vanishing group (`near_pole_equilibrium_breakdown`), and
  fixed-`K` composition collapse `K → K - 1` with `O(w_j²)` squared tap
  distance (`vanishing_weight_K_collapse_continuity`,
  `vanishing_weight_tap_l2_bound`).
-/

namespace Paper1Revision99

open Finset Set Filter Topology

/-! ## Shared definitions -/

/-- Tap `m` of the impact-weighted feedback kernel `∑ i, κ_i w_i r_i^m`. -/
noncomputable def hetKernel {K : ℕ} (κ w r : Fin K → ℝ) (m : ℕ) : ℝ :=
  ∑ i, κ i * w i * r i ^ m

/-- Feedback budget `a + ∑ i, κ_i q_i` with class-specific impacts. -/
noncomputable def hetBudget {K : ℕ} (a : ℝ) (κ q : Fin K → ℝ) : ℝ :=
  a + ∑ i, κ i * q i

/-- Stieltjes transform `S_M(D) = ∑ i, w_i / (D - r_i)` for a finite population. -/
noncomputable def stieltjesSum {K : ℕ} (w r : Fin K → ℝ) (D : ℝ) : ℝ :=
  ∑ i, w i / (D - r i)

/-- Low-impact dealer root `κ_-(D) = D ((D - ā) - √((D - ā)² - (2 A σ_F σ_ξ)²)) / (2 A σ_ξ²)`. -/
noncomputable def kappaMinus (a_bar A σF σξ D : ℝ) : ℝ :=
  D * ((D - a_bar) - Real.sqrt ((D - a_bar) ^ 2 - (2 * A * σF * σξ) ^ 2)) / (2 * A * σξ ^ 2)

/-- Equilibrium root function `F(D; θ) = D - 1 + θ κ_-(D) S_M(D)`. -/
noncomputable def F_eq {K : ℕ} (a_bar A σF σξ θ : ℝ) (w r : Fin K → ℝ) (D : ℝ) : ℝ :=
  D - 1 + θ * kappaMinus a_bar A σF σξ D * stieltjesSum w r D

/-- Effective post-cut budget `1 - (1 - ā / D) S_M(1) / S_M(D)` of Main Theorem `n:eqcut`(i). -/
noncomputable def eqEffectiveBudget (a_bar D SM1 SMD : ℝ) : ℝ :=
  1 - (1 - a_bar / D) * (SM1 / SMD)

/-! ## Part 1: Priority 1 — Heterogeneous Impact (`κ_i ≠ κ`) -/

section Priority1

/-- **Proportional repricing sufficiency.** Under a uniform flow cut `θ` and common
proportional impact repricing `κ'_i = λ κ_i`, the impact-weighted kernel scales by `θ λ`
and the post-cut budget depends on the population solely through the pre-cut budget. -/
theorem proportional_repricing_sufficient {K : ℕ} (a a' θ lam : ℝ) (κ w q r : Fin K → ℝ) :
    (∀ m : ℕ, hetKernel (fun i => lam * κ i) (fun i => θ * w i) r m =
      (θ * lam) * hetKernel κ w r m) ∧
    hetBudget a' (fun i => lam * κ i) (fun i => θ * q i) =
      a' + (θ * lam) * (hetBudget a κ q - a) := by
  constructor
  · intro m
    unfold hetKernel
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · unfold hetBudget
    have h : ∑ i, lam * κ i * (θ * q i) = θ * lam * ∑ i, κ i * q i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h]
    ring

/-- **Exact necessary-and-sufficient weighted-survival condition.**
A linear policy functional `∑ i, μ_i q̌_i` reduces to a scalar multiple `μ̄ ∑ i, q̌_i`
for all strictly positive impact-weighted activity vectors `q̌` if and only if the
effective class multiplier `μ_i` is identical across all classes. -/
theorem weighted_survival_iff_constant_multiplier {K : ℕ} (μ : Fin K → ℝ) (μbar : ℝ) :
    (∀ qw : Fin K → ℝ, (∀ i, 0 < qw i) → ∑ i, μ i * qw i = μbar * ∑ i, qw i) ↔
      ∀ i, μ i = μbar := by
  constructor
  · intro h i
    classical
    by_contra hne
    let q₁ : Fin K → ℝ := fun _ => 1
    let q₂ : Fin K → ℝ := fun j => if j = i then 2 else 1
    have hq₁ : ∀ j, 0 < q₁ j := fun _ => by norm_num
    have hq₂ : ∀ j, 0 < q₂ j := fun j => by
      dsimp [q₂]
      split_ifs <;> norm_num
    have e₁ := h q₁ hq₁
    have e₂ := h q₂ hq₂
    have hdiff_lhs : ∑ j, μ j * q₂ j - ∑ j, μ j * q₁ j = μ i := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j, μ j * q₂ j - μ j * q₁ j = if j = i then μ i else 0 := by
        intro j
        dsimp [q₁, q₂]
        split_ifs with hj
        · subst hj; ring
        · ring
      simp [hterm]
    have hdiff_rhs : μbar * ∑ j, q₂ j - μbar * ∑ j, q₁ j = μbar := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ j, q₂ j - q₁ j = if j = i then (1 : ℝ) else 0 := by
        intro j
        dsimp [q₁, q₂]
        split_ifs <;> norm_num
      simp [hterm]
    have heq : μ i = μbar := by linarith
    exact hne heq
  · intro h qw _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h i]

/-- **Exact error identity under additive dealer repricing.**
When a uniform cut `θ` triggers impact repricing `κ'_i = λ κ_i + δ`, the gap between the
true post-cut budget and the aggregate homogeneous-impact prediction at reference impact `κ̄`
equals `θ δ ∑_i (κ_i q_i) (κ̄ - κ_i) / (κ̄ κ_i)`. -/
theorem additive_repricing_error_identity {K : ℕ} (a a' θ lam δ κbar : ℝ) (κ q : Fin K → ℝ)
    (hκ : ∀ i, κ i ≠ 0) (hκbar : κbar ≠ 0) :
    hetBudget a' (fun i => lam * κ i + δ) (fun i => θ * q i) -
      (a' + θ * (lam + δ / κbar) * (hetBudget a κ q - a)) =
      θ * δ * ∑ i, (κ i * q i) * ((κbar - κ i) / (κbar * κ i)) := by
  unfold hetBudget
  have h1 : a' + ∑ i, (lam * κ i + δ) * (θ * q i) -
      (a' + θ * (lam + δ / κbar) * (a + ∑ i, κ i * q i - a)) =
      ∑ i, ((lam * κ i + δ) * (θ * q i) - θ * (lam + δ / κbar) * (κ i * q i)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hκ i
  field_simp
  ring

/-- **Sharp `O(Δκ / κ̄)` dispersion bias bound under additive dealer repricing.**
With positive impacts `0 < κ_min ≤ κ_i ≤ κ_max`, reference `κ̄ ∈ [κ_min, κ_max]`, and
nonnegative impact-weighted activities `κ_i q_i ≥ 0`, the homogeneous-proxy error is bounded
by `|θ| |δ| (∑_i κ_i q_i) (κ_max - κ_min) / (κ̄ κ_min)`. -/
theorem additive_repricing_bias_bound {K : ℕ} (a a' θ lam δ κmin κmax κbar : ℝ) (κ q : Fin K → ℝ)
    (hκmin : 0 < κmin) (hκlo : ∀ i, κmin ≤ κ i) (hκhi : ∀ i, κ i ≤ κmax)
    (hκbar_lo : κmin ≤ κbar) (hκbar_hi : κbar ≤ κmax) (hq : ∀ i, 0 ≤ κ i * q i) :
    |hetBudget a' (fun i => lam * κ i + δ) (fun i => θ * q i) -
      (a' + θ * (lam + δ / κbar) * (hetBudget a κ q - a))| ≤
      |θ| * |δ| * (∑ i, κ i * q i) * ((κmax - κmin) / (κbar * κmin)) := by
  have hκpos : ∀ i, 0 < κ i := fun i => lt_of_lt_of_le hκmin (hκlo i)
  have hκbar_pos : 0 < κbar := lt_of_lt_of_le hκmin hκbar_lo
  rw [additive_repricing_error_identity a a' θ lam δ κbar κ q (fun i => (hκpos i).ne') hκbar_pos.ne']
  rw [abs_mul, abs_mul]
  have hsum : |∑ i, (κ i * q i) * ((κbar - κ i) / (κbar * κ i))| ≤
      (∑ i, κ i * q i) * ((κmax - κmin) / (κbar * κmin)) := by
    calc |∑ i, (κ i * q i) * ((κbar - κ i) / (κbar * κ i))|
        ≤ ∑ i, |(κ i * q i) * ((κbar - κ i) / (κbar * κ i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (κ i * q i) * ((κmax - κmin) / (κbar * κmin)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hq i), abs_div, abs_of_pos (mul_pos hκbar_pos (hκpos i))]
          refine mul_le_mul_of_nonneg_left ?_ (hq i)
          have habs : |κbar - κ i| ≤ κmax - κmin := by
            rw [abs_le]
            constructor <;> linarith [hκlo i, hκhi i]
          exact div_le_div₀ (by linarith [hκlo i, hκhi i]) habs (mul_pos hκbar_pos hκmin)
            (mul_le_mul_of_nonneg_left (hκlo i) hκbar_pos.le)
      _ = (∑ i, κ i * q i) * ((κmax - κmin) / (κbar * κmin)) := by
          rw [← Finset.sum_mul]
  have hnonneg : 0 ≤ |θ| * |δ| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  calc |θ| * |δ| * |∑ i, (κ i * q i) * ((κbar - κ i) / (κbar * κ i))|
      ≤ |θ| * |δ| * ((∑ i, κ i * q i) * ((κmax - κmin) / (κbar * κmin))) :=
        mul_le_mul_of_nonneg_left hsum hnonneg
    _ = |θ| * |δ| * (∑ i, κ i * q i) * ((κmax - κmin) / (κbar * κmin)) := by ring

/-- **Counterexample 1A (Aggregation failure under additive dealer repricing).**
Two two-class economies with distinct memory rates `(r₁, r₂)` and swapped impacts
`(κ_min, κ_max)` vs `(κ_max, κ_min)` share identical impact-weighted kernels at EVERY
lag `m : ℕ` (identical pre-cut price law), yet their post-cut budgets under a uniform
cut `θ` with additive dealer repricing `δ` diverge by exactly
`θ δ (q̌₁ - q̌₂) (κ_max - κ_min) / (κ_min κ_max) = Ω(Δκ)`. -/
theorem counterexample_1A_swapped_repricing (a' θ δ κmin κmax q1c q2c r1 r2 : ℝ)
    (hκmin : κmin ≠ 0) (hκmax : κmax ≠ 0) :
    let κ₁ : Fin 2 → ℝ := ![κmin, κmax]
    let κ₂ : Fin 2 → ℝ := ![κmax, κmin]
    let r : Fin 2 → ℝ := ![r1, r2]
    let q₁ : Fin 2 → ℝ := ![q1c / κmin, q2c / κmax]
    let q₂ : Fin 2 → ℝ := ![q1c / κmax, q2c / κmin]
    let w₁ : Fin 2 → ℝ := fun i => q₁ i * (1 - r i)
    let w₂ : Fin 2 → ℝ := fun i => q₂ i * (1 - r i)
    (∀ m : ℕ, hetKernel κ₁ w₁ r m = hetKernel κ₂ w₂ r m) ∧
    hetBudget a' (fun i => κ₁ i + δ) (fun i => θ * q₁ i) -
      hetBudget a' (fun i => κ₂ i + δ) (fun i => θ * q₂ i) =
      θ * δ * (q1c - q2c) * (κmax - κmin) / (κmin * κmax) := by
  dsimp only
  constructor
  · intro m
    unfold hetKernel
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  · unfold hetBudget
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring

/-- **Counterexample 1B (Aggregation failure under a uniform flow cap).**
Two two-class economies with distinct memory rates `(r₁, r₂)` and identical
impact-weighted activities `(q̌, q̌)` — one homogeneous `(κ_max, κ_max)` and one
heterogeneous `(κ_min, κ_max)` — share identical kernels at EVERY lag `m : ℕ`, yet
imposing the uniform flow cap `q̄ = q̌ / κ_max` produces budgets differing by exactly
`q̌ (κ_max - κ_min) / κ_max = Ω(Δκ)`. -/
theorem counterexample_1B_uniform_cap (a κmin κmax qc r1 r2 : ℝ)
    (hκmin : 0 < κmin) (hlt : κmin < κmax) (hqc : 0 < qc) :
    let κ₁ : Fin 2 → ℝ := ![κmax, κmax]
    let κ₂ : Fin 2 → ℝ := ![κmin, κmax]
    let r : Fin 2 → ℝ := ![r1, r2]
    let q₁ : Fin 2 → ℝ := ![qc / κmax, qc / κmax]
    let q₂ : Fin 2 → ℝ := ![qc / κmin, qc / κmax]
    let w₁ : Fin 2 → ℝ := fun i => q₁ i * (1 - r i)
    let w₂ : Fin 2 → ℝ := fun i => q₂ i * (1 - r i)
    let qbar : ℝ := qc / κmax
    (∀ m : ℕ, hetKernel κ₁ w₁ r m = hetKernel κ₂ w₂ r m) ∧
    hetBudget a κ₁ (fun i => min (q₁ i) qbar) - hetBudget a κ₂ (fun i => min (q₂ i) qbar) =
      qc * (κmax - κmin) / κmax := by
  have hκmax : 0 < κmax := lt_trans hκmin hlt
  have hle : qc / κmax ≤ qc / κmin := div_le_div_of_nonneg_left hqc.le hκmin hlt.le
  dsimp only
  constructor
  · intro m
    unfold hetKernel
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
  · unfold hetBudget
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, min_self,
      min_eq_right hle]
    field_simp
    ring

/-- **Proportional dealer-routing invariance.** When class `i` faces endogenous impact
`κ_i(D) = e_i κ_-(D)`, the post-cut equilibrium Stieltjes term depends on `(e_i, w_i)`
solely through the pre-cut impact-weighted weights `w̌_i = e_i κ_-(D₀) w_i`. -/
theorem counterexample_1C_proportional_eq_invariance {K : ℕ} (κD κD0 : ℝ) (hκD0 : κD0 ≠ 0)
    (e w r : Fin K → ℝ) (D : ℝ) :
    ∑ i, (e i * κD) * w i / (D - r i) =
      (κD / κD0) * stieltjesSum (fun i => e i * κD0 * w i) r D := by
  unfold stieltjesSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

/-- **Non-proportional dealer repricing breaks `M̌`-sufficiency.**
Under class-specific additive impact `κ_i(D) = κ_-(D) + c_i`, the post-cut equilibrium
term splits into the observable `S_{M̌}(D)` plus `(κ_-(D) - κ_-(D₀)) S_M(D)`. Two
economies with identical pre-cut `w̌_i = (κ_-(D₀) + c_i) w_i` and swapped `(0, Δκ)` vs
`(Δκ, 0)` share identical pre-cut kernels and equilibrium at `D₀`, yet at any `D ≠ D₀`
their post-cut equilibrium functions differ by
`θ (κ_-(D) - κ_-(D₀)) (w̌₁/(D - r₁) - w̌₂/(D - r₂)) Δκ / (κ_-(D₀) (κ_-(D₀) + Δκ))`. -/
theorem counterexample_1C_nonprop_eq_divergence (θ κD κD0 Δκ w1c w2c r1 r2 D : ℝ)
    (hκD0 : κD0 ≠ 0) (hκsum : κD0 + Δκ ≠ 0) :
    let c₁ : Fin 2 → ℝ := ![0, Δκ]
    let c₂ : Fin 2 → ℝ := ![Δκ, 0]
    let r : Fin 2 → ℝ := ![r1, r2]
    let w₁ : Fin 2 → ℝ := ![w1c / κD0, w2c / (κD0 + Δκ)]
    let w₂ : Fin 2 → ℝ := ![w1c / (κD0 + Δκ), w2c / κD0]
    (∀ m : ℕ, hetKernel (fun i => κD0 + c₁ i) w₁ r m = hetKernel (fun i => κD0 + c₂ i) w₂ r m) ∧
    (D - 1 + θ * ∑ i, (κD + c₁ i) * w₁ i / (D - r i)) -
      (D - 1 + θ * ∑ i, (κD + c₂ i) * w₂ i / (D - r i)) =
      θ * (κD - κD0) * (w1c / (D - r1) - w2c / (D - r2)) * Δκ / (κD0 * (κD0 + Δκ)) := by
  dsimp only
  constructor
  · intro m
    unfold hetKernel
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    field_simp
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
    have hsub : (κD * (w1c / κD0) / (D - r1) + (κD + Δκ) * (w2c / (κD0 + Δκ)) / (D - r2)) -
        ((κD + Δκ) * (w1c / (κD0 + Δκ)) / (D - r1) + κD * (w2c / κD0) / (D - r2)) =
        (κD - κD0) * (w1c / (D - r1) - w2c / (D - r2)) * Δκ / (κD0 * (κD0 + Δκ)) := by
      have h1 : κD * (w1c / κD0) - (κD + Δκ) * (w1c / (κD0 + Δκ)) =
          w1c * ((κD - κD0) * Δκ / (κD0 * (κD0 + Δκ))) := by
        field_simp; ring
      have h2 : (κD + Δκ) * (w2c / (κD0 + Δκ)) - κD * (w2c / κD0) =
          -(w2c * ((κD - κD0) * Δκ / (κD0 * (κD0 + Δκ)))) := by
        field_simp; ring
      calc (κD * (w1c / κD0) / (D - r1) + (κD + Δκ) * (w2c / (κD0 + Δκ)) / (D - r2)) -
            ((κD + Δκ) * (w1c / (κD0 + Δκ)) / (D - r1) + κD * (w2c / κD0) / (D - r2))
          = (κD * (w1c / κD0) - (κD + Δκ) * (w1c / (κD0 + Δκ))) / (D - r1) +
            ((κD + Δκ) * (w2c / (κD0 + Δκ)) - κD * (w2c / κD0)) / (D - r2) := by ring
        _ = w1c * ((κD - κD0) * Δκ / (κD0 * (κD0 + Δκ))) / (D - r1) +
            (-(w2c * ((κD - κD0) * Δκ / (κD0 * (κD0 + Δκ))))) / (D - r2) := by rw [h1, h2]
        _ = (κD - κD0) * (w1c / (D - r1) - w2c / (D - r2)) * Δκ / (κD0 * (κD0 + Δκ)) := by ring
    calc (D - 1 + θ * (κD * (w1c / κD0) / (D - r1) + (κD + Δκ) * (w2c / (κD0 + Δκ)) / (D - r2))) -
          (D - 1 + θ * ((κD + Δκ) * (w1c / (κD0 + Δκ)) / (D - r1) + κD * (w2c / κD0) / (D - r2)))
        = θ * ((κD * (w1c / κD0) / (D - r1) + (κD + Δκ) * (w2c / (κD0 + Δκ)) / (D - r2)) -
            ((κD + Δκ) * (w1c / (κD0 + Δκ)) / (D - r1) + κD * (w2c / κD0) / (D - r2))) := by ring
      _ = θ * ((κD - κD0) * (w1c / (D - r1) - w2c / (D - r2)) * Δκ / (κD0 * (κD0 + Δκ))) := by
            rw [hsub]
      _ = θ * (κD - κD0) * (w1c / (D - r1) - w2c / (D - r2)) * Δκ / (κD0 * (κD0 + Δκ)) := by ring

end Priority1

/-! ## Part 2: Priority 2 — Misspecified / Estimated Dealer Knowledge of `S_M` -/

section Priority2

/-- **Mean-value slope lower bound.** If `F` is continuous on `[a, b]` and has derivative
at least `ν` on `(a, b)`, then `ν (y - x) ≤ F y - F x` for all `a ≤ x ≤ y ≤ b`. -/
theorem slope_lower_bound_of_deriv {F F' : ℝ → ℝ} {a b ν : ℝ}
    (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (F' x) x)
    (hν : ∀ x ∈ Ioo a b, ν ≤ F' x) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ν * (y - x) ≤ F y - F x := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hsubo : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F F' hlt (hc.mono hsub)
      (fun z hz => hd z (hsubo hz))
    have hle : ν ≤ (F y - F x) / (y - x) := by
      rw [← hc_eq]
      exact hν c (hsubo hc_mem)
    exact (le_div_iff₀ (sub_pos.2 hlt)).1 hle

/-- **Sharp misspecified dealer root perturbation bound.**
Under fold margin `ν > 0` on `[a, b]` and belief error `|Ŝ(D̂_θ) - S_M(D̂_θ)| ≤ ε_S`,
the perceived equilibrium root `D̂_θ` satisfies `|D̂_θ - D_θ| ≤ (θ κ_max / ν) ε_S`. -/
theorem misspecified_root_perturbation {κ S_M S_hat : ℝ → ℝ} {a b θ ν κmax εS Dθ Dhat : ℝ}
    (hν : 0 < ν) (hθ : 0 ≤ θ) (hDθ_mem : Dθ ∈ Icc a b) (hDhat_mem : Dhat ∈ Icc a b)
    (hslope : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      ν * (y - x) ≤ (y - 1 + θ * κ y * S_M y) - (x - 1 + θ * κ x * S_M x))
    (hroot : Dθ - 1 + θ * κ Dθ * S_M Dθ = 0)
    (hroot_hat : Dhat - 1 + θ * κ Dhat * S_hat Dhat = 0)
    (hκ0 : 0 ≤ κ Dhat) (hκmax : κ Dhat ≤ κmax)
    (herr : |S_hat Dhat - S_M Dhat| ≤ εS) :
    |Dhat - Dθ| ≤ θ * κmax / ν * εS := by
  have hF_abs : ν * |Dhat - Dθ| ≤ |(Dhat - 1 + θ * κ Dhat * S_M Dhat) -
      (Dθ - 1 + θ * κ Dθ * S_M Dθ)| := by
    rcases le_total Dθ Dhat with hle | hle
    · have hs := hslope Dθ hDθ_mem Dhat hDhat_mem hle
      rw [abs_of_nonneg (sub_nonneg.2 hle)]
      have hpos : 0 ≤ (Dhat - 1 + θ * κ Dhat * S_M Dhat) - (Dθ - 1 + θ * κ Dθ * S_M Dθ) :=
        le_trans (mul_nonneg hν.le (sub_nonneg.2 hle)) hs
      rw [abs_of_nonneg hpos]
      exact hs
    · have hs := hslope Dhat hDhat_mem Dθ hDθ_mem hle
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      have hpos : 0 ≤ (Dθ - 1 + θ * κ Dθ * S_M Dθ) - (Dhat - 1 + θ * κ Dhat * S_M Dhat) :=
        le_trans (mul_nonneg hν.le (sub_nonneg.2 hle)) hs
      rw [abs_sub_comm, abs_of_nonneg hpos]
      exact hs
  have hres : (Dhat - 1 + θ * κ Dhat * S_M Dhat) - (Dθ - 1 + θ * κ Dθ * S_M Dθ) =
      -(θ * κ Dhat * (S_hat Dhat - S_M Dhat)) := by linarith
  rw [hres, abs_neg, abs_mul, abs_mul, abs_of_nonneg hθ, abs_of_nonneg hκ0] at hF_abs
  have hbound : θ * κ Dhat * |S_hat Dhat - S_M Dhat| ≤ θ * κmax * εS := by
    have h1 : θ * κ Dhat ≤ θ * κmax := mul_le_mul_of_nonneg_left hκmax hθ
    exact mul_le_mul h1 herr (abs_nonneg _) (mul_nonneg hθ (le_trans hκ0 hκmax))
  have hle : ν * |Dhat - Dθ| ≤ θ * κmax * εS := hF_abs.trans hbound
  have hdiv : |Dhat - Dθ| ≤ (θ * κmax * εS) / ν := by
    rw [le_div_iff₀ hν]
    linarith
  calc |Dhat - Dθ| ≤ (θ * κmax * εS) / ν := hdiv
    _ = θ * κmax / ν * εS := by ring

/-- **Existence of the misspecified dealer root on `[D_θ - δ₁, 1]`.**
When `θ κ_max ε_S < ν δ₁` and `θ κ_max ε_S < ν (1 - D_θ)` and `F̂` is continuous,
a perceived root `D̂_θ ∈ [D_θ - δ₁, 1]` exists and satisfies the perturbation bound. -/
theorem misspecified_root_exists {κ S_M S_hat : ℝ → ℝ} {Dθ δ1 θ ν κmax εS : ℝ}
    (hν : 0 < ν) (hθ : 0 ≤ θ) (hδ1 : 0 < δ1) (hDθ1 : Dθ < 1)
    (hc_hat : ContinuousOn (fun D => D - 1 + θ * κ D * S_hat D) (Icc (Dθ - δ1) 1))
    (hslope : ∀ x ∈ Icc (Dθ - δ1) 1, ∀ y ∈ Icc (Dθ - δ1) 1, x ≤ y →
      ν * (y - x) ≤ (y - 1 + θ * κ y * S_M y) - (x - 1 + θ * κ x * S_M x))
    (hroot : Dθ - 1 + θ * κ Dθ * S_M Dθ = 0)
    (hκ : ∀ D ∈ Icc (Dθ - δ1) 1, 0 ≤ κ D ∧ κ D ≤ κmax)
    (herr : ∀ D ∈ Icc (Dθ - δ1) 1, |S_hat D - S_M D| ≤ εS)
    (hsmall_lo : θ * κmax * εS < ν * δ1)
    (hsmall_hi : θ * κmax * εS < ν * (1 - Dθ)) :
    ∃ Dhat ∈ Icc (Dθ - δ1) 1,
      Dhat - 1 + θ * κ Dhat * S_hat Dhat = 0 ∧ |Dhat - Dθ| ≤ θ * κmax / ν * εS := by
  have hab : Dθ - δ1 ≤ 1 := by linarith
  have hDθ_mem : Dθ ∈ Icc (Dθ - δ1) 1 := ⟨by linarith, hDθ1.le⟩
  have hlo_mem : Dθ - δ1 ∈ Icc (Dθ - δ1) 1 := ⟨le_rfl, hab⟩
  have hhi_mem : (1 : ℝ) ∈ Icc (Dθ - δ1) 1 := ⟨hab, le_rfl⟩
  have hF_lo : (Dθ - δ1) - 1 + θ * κ (Dθ - δ1) * S_M (Dθ - δ1) ≤ -(ν * δ1) := by
    have hs := hslope (Dθ - δ1) hlo_mem Dθ hDθ_mem (by linarith)
    linarith
  have hF_hi : ν * (1 - Dθ) ≤ 1 - 1 + θ * κ 1 * S_M 1 := by
    have hs := hslope Dθ hDθ_mem 1 hhi_mem hDθ1.le
    linarith
  have hpert : ∀ D ∈ Icc (Dθ - δ1) 1,
      |θ * κ D * (S_hat D - S_M D)| ≤ θ * κmax * εS := by
    intro D hD
    rw [abs_mul, abs_mul, abs_of_nonneg hθ, abs_of_nonneg (hκ D hD).1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hκ D hD).2 hθ) (herr D hD) (abs_nonneg _)
      (mul_nonneg hθ ((hκ D hD).1.trans (hκ D hD).2))
  have hhat_lo : (Dθ - δ1) - 1 + θ * κ (Dθ - δ1) * S_hat (Dθ - δ1) ≤ 0 := by
    have hp := (abs_le.1 (hpert (Dθ - δ1) hlo_mem)).2
    linarith
  have hhat_hi : 0 ≤ 1 - 1 + θ * κ 1 * S_hat 1 := by
    have hp := (abs_le.1 (hpert 1 hhi_mem)).1
    linarith
  obtain ⟨Dhat, hDhat_mem, hDhat_root⟩ :=
    intermediate_value_Icc hab hc_hat ⟨hhat_lo, hhat_hi⟩
  refine ⟨Dhat, hDhat_mem, hDhat_root, ?_⟩
  exact misspecified_root_perturbation hν hθ hDθ_mem hDhat_mem hslope hroot hDhat_root
    (hκ Dhat hDhat_mem).1 (hκ Dhat hDhat_mem).2 (herr Dhat hDhat_mem)

/-- **Exact pathwise closed-loop recursion under misspecified dealers.**
When dealers price using misspecified `(κ̂, D̂)` (`x_t = -κ̂ H_t + κ̂ ∑ u_{i,t+1}/(D̂ - r_i)`)
while true traders follow `u_{i,t+1} = r_i u_{i,t} + θ w_i x_t` and dealer inventory obeys
`H_t = ā H_{t-1} - ∑ u_{i,t} - ξ_t`, the realized pricing error obeys the exact linear
recursion with realized denominator `D_real = 1 - θ κ̂ S_M(D̂)`. -/
theorem misspecified_realized_recursion_step {K : ℕ} (a_bar θ khat Dhat ξ Ht Hprev xt xprev : ℝ)
    (w r u_t u_next : Fin K → ℝ)
    (hDr : ∀ i, Dhat - r i ≠ 0)
    (hH : Ht = a_bar * Hprev - ∑ i, u_t i - ξ)
    (hu : ∀ i, u_next i = r i * u_t i + θ * w i * xt)
    (hxt : xt = -khat * Ht + khat * ∑ i, u_next i / (Dhat - r i))
    (hxprev : xprev = -khat * Hprev + khat * ∑ i, u_t i / (Dhat - r i)) :
    (1 - θ * khat * stieltjesSum w r Dhat) * xt - a_bar * xprev =
      khat * ξ + khat * ∑ i, ((Dhat - a_bar) / (Dhat - r i)) * u_t i := by
  have hsum_next : ∑ i, u_next i / (Dhat - r i) =
      (∑ i, r i * u_t i / (Dhat - r i)) + θ * xt * stieltjesSum w r Dhat := by
    unfold stieltjesSum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu i]
    ring
  have hlin : (1 - θ * khat * stieltjesSum w r Dhat) * xt =
      -khat * Ht + khat * ∑ i, r i * u_t i / (Dhat - r i) := by
    rw [hsum_next] at hxt
    linarith
  rw [hlin, hxprev, hH]
  have hcomb : ∑ i, u_t i + ∑ i, r i * u_t i / (Dhat - r i) -
      a_bar * ∑ i, u_t i / (Dhat - r i) =
      ∑ i, ((Dhat - a_bar) / (Dhat - r i)) * u_t i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := hDr i
    field_simp
    ring
  calc -khat * (a_bar * Hprev - ∑ i, u_t i - ξ) + khat * ∑ i, r i * u_t i / (Dhat - r i) -
        a_bar * (-khat * Hprev + khat * ∑ i, u_t i / (Dhat - r i))
      = khat * ξ + khat * (∑ i, u_t i + ∑ i, r i * u_t i / (Dhat - r i) -
          a_bar * ∑ i, u_t i / (Dhat - r i)) := by ring
    _ = khat * ξ + khat * ∑ i, ((Dhat - a_bar) / (Dhat - r i)) * u_t i := by rw [hcomb]

/-- **Exact realized effective budget identity under misspecified dealers.**
If dealers pick `(κ̂, D̂)` solving `1 - D̂ = θ κ̂ (S_M(D̂) + δ)`, then the realized
denominator is `D_real = D̂ + θ κ̂ δ` and the exact realized effective budget equals
`1 - ((D̂ - ā)(S_M(1) + δ)/(S_M(D̂) + δ) + θ κ̂ δ) / D_real`. At `δ = 0` it collapses
to Main Theorem `n:eqcut`(i). -/
theorem misspecified_realized_budget_eq {K : ℕ} (a_bar θ khat Dhat δ : ℝ) (w r : Fin K → ℝ)
    (hDr : ∀ i, Dhat - r i ≠ 0) (hr1 : ∀ i, 1 - r i ≠ 0)
    (hD1 : 1 - Dhat ≠ 0) (hShat : stieltjesSum w r Dhat + δ ≠ 0)
    (hdealer : 1 - Dhat = θ * khat * (stieltjesSum w r Dhat + δ))
    (hDreal : 1 - θ * khat * stieltjesSum w r Dhat ≠ 0) :
    let Dreal := 1 - θ * khat * stieltjesSum w r Dhat
    Dreal = Dhat + θ * khat * δ ∧
    a_bar / Dreal + (θ * khat * (Dhat - a_bar) / Dreal) *
        ∑ i, w i / ((Dhat - r i) * (1 - r i)) =
      1 - ((Dhat - a_bar) * (stieltjesSum w r 1 + δ) / (stieltjesSum w r Dhat + δ) +
        θ * khat * δ) / Dreal := by
  have hDreal_eq : 1 - θ * khat * stieltjesSum w r Dhat = Dhat + θ * khat * δ := by linarith
  refine ⟨hDreal_eq, ?_⟩
  have hpart : ∑ i, w i / ((Dhat - r i) * (1 - r i)) =
      (stieltjesSum w r Dhat - stieltjesSum w r 1) / (1 - Dhat) := by
    unfold stieltjesSum
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi1 := hDr i
    have hi2 := hr1 i
    field_simp
    ring
  rw [hDreal_eq] at hDreal ⊢
  rw [hpart]
  have htk : θ * khat = (1 - Dhat) / (stieltjesSum w r Dhat + δ) := by
    rw [eq_div_iff hShat]
    linarith
  have hstep : θ * khat * (Dhat - a_bar) / (Dhat + θ * khat * δ) *
      ((stieltjesSum w r Dhat - stieltjesSum w r 1) / (1 - Dhat)) =
      (Dhat - a_bar) * (stieltjesSum w r Dhat - stieltjesSum w r 1) /
        ((Dhat + θ * khat * δ) * (stieltjesSum w r Dhat + δ)) := by
    rw [htk]
    field_simp
  rw [hstep]
  field_simp
  ring

/-- **Realized-budget perturbation bound (`|S*_{θ,real} - S*_θ| ≤ L_S ε_S`).**
Given bounded root perturbation `|D̂ - D| ≤ c_D ε_S`, Lipschitz Stieltjes constant `M_S`
on the interval, `|δ| ≤ ε_S`, and lower bounds on `D_real`, `D`, `S_M(D)`, and `Ŝ(D̂)`,
the realized effective budget is within an explicit multiple `L_S ε_S` of the rational-dealer
effective budget. -/
theorem realized_budget_perturbation_bound
    {a_bar θ khat D Dhat δ SM1 SMD SMDhat εS cD MS Dmin Smin kmax : ℝ}
    (hDmin : 0 < Dmin) (hSmin : 0 < Smin) (hD_ge : Dmin ≤ D) (hD_le : D ≤ 1)
    (hDhat_le : Dhat ≤ 1)
    (hDreal_ge : Dmin ≤ Dhat + θ * khat * δ)
    (hSM1_pos : 0 ≤ SM1) (hSM1_le : SM1 ≤ SMD) (hSMD_ge : Smin ≤ SMD)
    (hShat_ge : Smin ≤ SMDhat + δ) (ha_lo : 0 ≤ a_bar) (ha_le : a_bar ≤ Dhat) (ha_leD : a_bar ≤ D)
    (hθ : 0 ≤ θ) (hk0 : 0 ≤ khat) (hkmax : khat ≤ kmax)
    (hδ : |δ| ≤ εS) (hDerr : |Dhat - D| ≤ cD * εS) (hSerr : |SMDhat - SMD| ≤ MS * |Dhat - D|)
    (hMS : 0 ≤ MS) (hε : 0 ≤ εS) :
    let Sreal := 1 - ((Dhat - a_bar) * (SM1 + δ) / (SMDhat + δ) + θ * khat * δ) /
      (Dhat + θ * khat * δ)
    let Strue := eqEffectiveBudget a_bar D SM1 SMD
    |Sreal - Strue| ≤
      (((cD + θ * kmax) / Dmin + cD + (MS * cD + 1) / Smin + θ * kmax) / Dmin) * εS := by
  have hDpos : 0 < D := lt_of_lt_of_le hDmin hD_ge
  have hDr_pos : 0 < Dhat + θ * khat * δ := lt_of_lt_of_le hDmin hDreal_ge
  have hSMD_pos : 0 < SMD := lt_of_lt_of_le hSmin hSMD_ge
  have hShat_pos : 0 < SMDhat + δ := lt_of_lt_of_le hSmin hShat_ge
  have hSM1_div_nonneg : 0 ≤ SM1 / SMD := div_nonneg hSM1_pos hSMD_pos.le
  have hSM1_div_le : SM1 / SMD ≤ 1 := (div_le_one hSMD_pos).2 hSM1_le
  have hDhat_sub : 0 ≤ Dhat - a_bar := sub_nonneg.2 ha_le
  have hDhat_sub_le1 : Dhat - a_bar ≤ 1 := by linarith
  have hD_sub : 0 ≤ D - a_bar := sub_nonneg.2 ha_leD
  have hD_sub_le1 : D - a_bar ≤ 1 := by linarith
  let Ntrue := (D - a_bar) * (SM1 / SMD)
  let Nreal := (Dhat - a_bar) * ((SM1 + δ) / (SMDhat + δ)) + θ * khat * δ
  have htrue_eq : eqEffectiveBudget a_bar D SM1 SMD = 1 - Ntrue / D := by
    unfold eqEffectiveBudget
    dsimp [Ntrue]
    field_simp
  have hreal_eq : 1 - ((Dhat - a_bar) * (SM1 + δ) / (SMDhat + δ) + θ * khat * δ) /
      (Dhat + θ * khat * δ) = 1 - Nreal / (Dhat + θ * khat * δ) := by
    dsimp [Nreal]
    ring
  dsimp only
  rw [htrue_eq, hreal_eq]
  have hsplit : (1 - Nreal / (Dhat + θ * khat * δ)) - (1 - Ntrue / D) =
      (Ntrue * ((Dhat + θ * khat * δ) - D) / D + (Ntrue - Nreal)) / (Dhat + θ * khat * δ) := by
    field_simp
    ring
  rw [hsplit, abs_div, abs_of_pos hDr_pos]
  have hNtrue_nonneg : 0 ≤ Ntrue := mul_nonneg hD_sub hSM1_div_nonneg
  have hNtrue_le : Ntrue ≤ 1 := by
    calc Ntrue = (D - a_bar) * (SM1 / SMD) := rfl
      _ ≤ 1 * 1 := mul_le_mul hD_sub_le1 hSM1_div_le hSM1_div_nonneg zero_le_one
      _ = 1 := one_mul 1
  have htk_err : |θ * khat * δ| ≤ θ * kmax * εS := by
    rw [abs_mul, abs_mul, abs_of_nonneg hθ, abs_of_nonneg hk0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hkmax hθ) hδ (abs_nonneg _)
      (mul_nonneg hθ (hk0.trans hkmax))
  have hDr_err : |(Dhat + θ * khat * δ) - D| ≤ (cD + θ * kmax) * εS := by
    calc |(Dhat + θ * khat * δ) - D| = |(Dhat - D) + θ * khat * δ| := by ring_nf
      _ ≤ |Dhat - D| + |θ * khat * δ| := abs_add_le _ _
      _ ≤ cD * εS + θ * kmax * εS := add_le_add hDerr htk_err
      _ = (cD + θ * kmax) * εS := by ring
  have hcDε : 0 ≤ cD * εS := (abs_nonneg _).trans hDerr
  have hDr_err_nn : 0 ≤ (cD + θ * kmax) * εS :=
    (abs_nonneg _).trans hDr_err
  have hterm1 : |Ntrue * ((Dhat + θ * khat * δ) - D) / D| ≤ ((cD + θ * kmax) / Dmin) * εS := by
    rw [abs_div, abs_mul, abs_of_pos hDpos, abs_of_nonneg hNtrue_nonneg]
    calc Ntrue * |(Dhat + θ * khat * δ) - D| / D
        ≤ 1 * ((cD + θ * kmax) * εS) / Dmin := by
          refine div_le_div₀ (by linarith [hDr_err_nn]) ?_ hDmin hD_ge
          exact mul_le_mul hNtrue_le hDr_err (abs_nonneg _) zero_le_one
      _ = ((cD + θ * kmax) / Dmin) * εS := by ring
  have hN_split : Ntrue - Nreal =
      ((D - Dhat) * (SM1 / SMD) + (Dhat - a_bar) * (SM1 / SMD - (SM1 + δ) / (SMDhat + δ))) -
        θ * khat * δ := by
    dsimp [Ntrue, Nreal]; ring
  have hfrac_split : SM1 / SMD - (SM1 + δ) / (SMDhat + δ) =
      ((SM1 / SMD) * (SMDhat - SMD) + (SM1 / SMD - 1) * δ) / (SMDhat + δ) := by
    field_simp
    ring
  have hSerr_nn : 0 ≤ (MS * cD + 1) * εS := by
    have h1 : 0 ≤ MS * (cD * εS) := mul_nonneg hMS hcDε
    linarith
  have hfrac_bound : |SM1 / SMD - (SM1 + δ) / (SMDhat + δ)| ≤ ((MS * cD + 1) / Smin) * εS := by
    rw [hfrac_split, abs_div, abs_of_pos hShat_pos]
    have hq1 : |SM1 / SMD| ≤ 1 := by
      rw [abs_of_nonneg hSM1_div_nonneg]
      exact hSM1_div_le
    have hq2 : |SM1 / SMD - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hnum : |(SM1 / SMD) * (SMDhat - SMD) + (SM1 / SMD - 1) * δ| ≤ (MS * cD + 1) * εS := by
      calc |(SM1 / SMD) * (SMDhat - SMD) + (SM1 / SMD - 1) * δ|
          ≤ |(SM1 / SMD) * (SMDhat - SMD)| + |(SM1 / SMD - 1) * δ| := abs_add_le _ _
        _ = |SM1 / SMD| * |SMDhat - SMD| + |SM1 / SMD - 1| * |δ| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * (MS * (cD * εS)) + 1 * εS := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hq1 (hSerr.trans (mul_le_mul_of_nonneg_left hDerr hMS))
                (abs_nonneg _) zero_le_one
            · exact mul_le_mul hq2 hδ (abs_nonneg _) zero_le_one
        _ = (MS * cD + 1) * εS := by ring
    calc |(SM1 / SMD) * (SMDhat - SMD) + (SM1 / SMD - 1) * δ| / (SMDhat + δ)
        ≤ ((MS * cD + 1) * εS) / Smin := div_le_div₀ hSerr_nn hnum hSmin hShat_ge
      _ = ((MS * cD + 1) / Smin) * εS := by ring
  have hterm2 : |Ntrue - Nreal| ≤ (cD + (MS * cD + 1) / Smin + θ * kmax) * εS := by
    rw [hN_split]
    have ha1 : |(D - Dhat) * (SM1 / SMD)| ≤ cD * εS := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg hSM1_div_nonneg]
      calc |Dhat - D| * (SM1 / SMD) ≤ (cD * εS) * 1 :=
            mul_le_mul hDerr hSM1_div_le hSM1_div_nonneg (by linarith [abs_nonneg (Dhat - D)])
        _ = cD * εS := mul_one _
    have ha2 : |(Dhat - a_bar) * (SM1 / SMD - (SM1 + δ) / (SMDhat + δ))| ≤
        ((MS * cD + 1) / Smin) * εS := by
      rw [abs_mul, abs_of_nonneg hDhat_sub]
      calc (Dhat - a_bar) * |SM1 / SMD - (SM1 + δ) / (SMDhat + δ)|
          ≤ 1 * (((MS * cD + 1) / Smin) * εS) :=
            mul_le_mul hDhat_sub_le1 hfrac_bound (abs_nonneg _) zero_le_one
        _ = ((MS * cD + 1) / Smin) * εS := one_mul _
    calc |((D - Dhat) * (SM1 / SMD) + (Dhat - a_bar) * (SM1 / SMD - (SM1 + δ) / (SMDhat + δ))) -
            θ * khat * δ|
        ≤ |(D - Dhat) * (SM1 / SMD) + (Dhat - a_bar) * (SM1 / SMD - (SM1 + δ) / (SMDhat + δ))| +
            |θ * khat * δ| := abs_sub _ _
      _ ≤ (|(D - Dhat) * (SM1 / SMD)| + |(Dhat - a_bar) * (SM1 / SMD - (SM1 + δ) / (SMDhat + δ))|) +
            |θ * khat * δ| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (cD * εS + ((MS * cD + 1) / Smin) * εS) + θ * kmax * εS :=
            add_le_add (add_le_add ha1 ha2) htk_err
      _ = (cD + (MS * cD + 1) / Smin + θ * kmax) * εS := by ring
  have htot_nn : 0 ≤ ((cD + θ * kmax) / Dmin + cD + (MS * cD + 1) / Smin + θ * kmax) * εS := by
    have h1 : 0 ≤ ((cD + θ * kmax) / Dmin) * εS := (abs_nonneg _).trans hterm1
    have h2 : 0 ≤ (cD + (MS * cD + 1) / Smin + θ * kmax) * εS := (abs_nonneg _).trans hterm2
    linarith
  have hnum_total : |Ntrue * ((Dhat + θ * khat * δ) - D) / D + (Ntrue - Nreal)| ≤
      ((cD + θ * kmax) / Dmin + cD + (MS * cD + 1) / Smin + θ * kmax) * εS := by
    calc |Ntrue * ((Dhat + θ * khat * δ) - D) / D + (Ntrue - Nreal)|
        ≤ |Ntrue * ((Dhat + θ * khat * δ) - D) / D| + |Ntrue - Nreal| := abs_add_le _ _
      _ ≤ ((cD + θ * kmax) / Dmin) * εS + (cD + (MS * cD + 1) / Smin + θ * kmax) * εS :=
          add_le_add hterm1 hterm2
      _ = ((cD + θ * kmax) / Dmin + cD + (MS * cD + 1) / Smin + θ * kmax) * εS := by ring
  calc |Ntrue * ((Dhat + θ * khat * δ) - D) / D + (Ntrue - Nreal)| / (Dhat + θ * khat * δ)
      ≤ (((cD + θ * kmax) / Dmin + cD + (MS * cD + 1) / Smin + θ * kmax) * εS) / Dmin :=
        div_le_div₀ htot_nn hnum_total hDmin hDreal_ge
    _ = (((cD + θ * kmax) / Dmin + cD + (MS * cD + 1) / Smin + θ * kmax) / Dmin) * εS := by ring

/-- **Consistency-vs-bias boundary under estimated vs misspecified `S_M`.**
If dealer beliefs `Ŝ_T` satisfy `|Ŝ_T(D) - S_M(D)| ≤ ε_est(T) + ε_mis` on `[D_θ - δ₁, 1]`
with estimation error `ε_est(T) → 0` and structural misspecification `ε_mis ≥ 0`, then:
(i) for every `T` within the fold margin, a perceived root `D̂_T` exists satisfying
`|D̂_T - D_θ| ≤ (θ κ_max / ν)(ε_est(T) + ε_mis)`; and
(ii) when `ε_mis = 0` (consistent estimation), the root-error upper bound vanishes as `T → ∞`. -/
theorem consistency_vs_bias_bound
    {κ S_M : ℝ → ℝ} {S_hat : ℕ → ℝ → ℝ} {ε_est : ℕ → ℝ}
    {Dθ δ1 θ ν κmax ε_mis : ℝ}
    (hν : 0 < ν) (hθ : 0 ≤ θ) (hδ1 : 0 < δ1) (hDθ1 : Dθ < 1)
    (hc_hat : ∀ T, ContinuousOn (fun D => D - 1 + θ * κ D * S_hat T D) (Icc (Dθ - δ1) 1))
    (hslope : ∀ x ∈ Icc (Dθ - δ1) 1, ∀ y ∈ Icc (Dθ - δ1) 1, x ≤ y →
      ν * (y - x) ≤ (y - 1 + θ * κ y * S_M y) - (x - 1 + θ * κ x * S_M x))
    (hroot : Dθ - 1 + θ * κ Dθ * S_M Dθ = 0)
    (hκ : ∀ D ∈ Icc (Dθ - δ1) 1, 0 ≤ κ D ∧ κ D ≤ κmax)
    (herr : ∀ T, ∀ D ∈ Icc (Dθ - δ1) 1, |S_hat T D - S_M D| ≤ ε_est T + ε_mis) :
    (∀ T, θ * κmax * (ε_est T + ε_mis) < ν * δ1 →
      θ * κmax * (ε_est T + ε_mis) < ν * (1 - Dθ) →
      ∃ Dhat ∈ Icc (Dθ - δ1) 1,
        Dhat - 1 + θ * κ Dhat * S_hat T Dhat = 0 ∧
        |Dhat - Dθ| ≤ θ * κmax / ν * (ε_est T + ε_mis)) ∧
    (ε_mis = 0 → Tendsto ε_est atTop (𝓝 0) →
      Tendsto (fun T => θ * κmax / ν * (ε_est T + ε_mis)) atTop (𝓝 0)) := by
  constructor
  · intro T hlo hhi
    exact misspecified_root_exists hν hθ hδ1 hDθ1 (hc_hat T) hslope hroot hκ (herr T) hlo hhi
  · intro hmis hlim
    subst hmis
    simpa [add_zero, mul_zero] using (tendsto_const_nhds.mul hlim :
      Tendsto (fun T => θ * κmax / ν * ε_est T) atTop (𝓝 (θ * κmax / ν * 0)))

/-- **Irreducible structural-bias lower bound floor.**
(i) General root-bias floor: if `F(D) = D - 1 + θ κ(D) S_M(D)` is `L_F`-Lipschitz on `[a, b]`
with `0 < L_F` and `0 < κ_min ≤ κ(D̂)`, any perceived root `D̂` under persistent misspecification
`δ` (`Ŝ(D̂) = S_M(D̂) + δ`) satisfies `|D̂ - D_θ| ≥ (θ κ_min / L_F) |δ|`.
(ii) General budget-bias floor: if the realized budget function `g(δ)` has derivative `g'(x) ≥ c_S > 0`
on `[-δ_max, δ_max]`, then `|g(δ) - g(0)| ≥ c_S |δ|`.
(iii) Explicit rational witness (`ā = 0, θ = 1, κ = 1/2, r = 0, w = 3/8`): at `δ = -11/160`,
`D_θ = 3/4`, `D̂ = 4/5`, `S*_θ = 1/4`, `S*_{θ,real} = 12/49`, so `|S*_{θ,real} - S*_θ| = 1/196 > 0`. -/
theorem persistent_misspecification_bias_floor :
    (∀ {κ S_M : ℝ → ℝ} {a b θ κmin LF δ Dθ Dhat : ℝ},
      0 < LF → 0 ≤ θ → 0 ≤ κmin → Dθ ∈ Icc a b → Dhat ∈ Icc a b →
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        |(y - 1 + θ * κ y * S_M y) - (x - 1 + θ * κ x * S_M x)| ≤ LF * |y - x|) →
      Dθ - 1 + θ * κ Dθ * S_M Dθ = 0 →
      Dhat - 1 + θ * κ Dhat * (S_M Dhat + δ) = 0 →
      κmin ≤ κ Dhat →
      θ * κmin / LF * |δ| ≤ |Dhat - Dθ|) ∧
    (∀ {g g' : ℝ → ℝ} {δmax cS δ : ℝ},
      0 ≤ cS → 0 < δmax → δ ∈ Icc (-δmax) δmax →
      ContinuousOn g (Icc (-δmax) δmax) →
      (∀ x ∈ Ioo (-δmax) δmax, HasDerivAt g (g' x) x) →
      (∀ x ∈ Ioo (-δmax) δmax, cS ≤ g' x) →
      cS * |δ| ≤ |g δ - g 0|) ∧
    (let Dθ : ℝ := 3 / 4
     let Dhat : ℝ := 4 / 5
     let δ : ℝ := -11 / 160
     let κ0 : ℝ := 1 / 2
     let w : ℝ := 3 / 8
     let SM : ℝ → ℝ := fun D => w / D
     Dθ - 1 + κ0 * SM Dθ = 0 ∧
     Dhat - 1 + κ0 * (SM Dhat + δ) = 0 ∧
     |Dhat - Dθ| = (1 / 20 : ℝ) ∧
     |(1 - ((Dhat - 0) * (SM 1 + δ) / (SM Dhat + δ) + κ0 * δ) / (Dhat + κ0 * δ)) -
       eqEffectiveBudget 0 Dθ (SM 1) (SM Dθ)| = (1 / 196 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro κ S_M a b θ κmin LF δ Dθ Dhat hLF hθ hκmin hDθ_mem hDhat_mem hLip hroot hroot_hat hκlo
    have hF_eq : (Dhat - 1 + θ * κ Dhat * S_M Dhat) - (Dθ - 1 + θ * κ Dθ * S_M Dθ) =
        -(θ * κ Dhat * δ) := by linarith
    have h1 : θ * κmin * |δ| ≤ LF * |Dhat - Dθ| := by
      have hκ_nonneg : 0 ≤ κ Dhat := hκmin.trans hκlo
      calc θ * κmin * |δ| ≤ θ * κ Dhat * |δ| := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκlo hθ) (abs_nonneg _)
        _ = |-(θ * κ Dhat * δ)| := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hθ, abs_of_nonneg hκ_nonneg]
        _ = |(Dhat - 1 + θ * κ Dhat * S_M Dhat) - (Dθ - 1 + θ * κ Dθ * S_M Dθ)| := by rw [hF_eq]
        _ ≤ LF * |Dhat - Dθ| := hLip Dθ hDθ_mem Dhat hDhat_mem
    rw [div_mul_eq_mul_div, div_le_iff₀ hLF]
    linarith
  · intro g g' δmax cS δ hcS hδmax hδmem hc hd hcS_lo
    have h0mem : (0 : ℝ) ∈ Icc (-δmax) δmax := ⟨by linarith, hδmax.le⟩
    have hsl := slope_lower_bound_of_deriv hc hd hcS_lo
    rcases le_total 0 δ with hle | hle
    · have h1 := hsl 0 h0mem δ hδmem hle
      rw [abs_of_nonneg hle]
      have hpos : 0 ≤ g δ - g 0 := le_trans (mul_nonneg hcS hle) (by linarith)
      rw [abs_of_nonneg hpos]
      linarith
    · have h1 := hsl δ hδmem 0 h0mem hle
      rw [abs_of_nonpos hle, abs_sub_comm]
      have hpos : 0 ≤ g 0 - g δ := le_trans (mul_nonneg hcS (neg_nonneg.2 hle)) (by linarith)
      rw [abs_of_nonneg hpos]
      linarith
  · dsimp only
    unfold eqEffectiveBudget
    norm_num

end Priority2

/-! ## Part 3: Priority 3 — Bounded Endogenous Retained-Rule Responses -/

section Priority3

/-- **Unified endogenous Stieltjes perturbation bound.**
Under simultaneous weight shifts `w → w'`, memory shifts `r → r'`, and added signed
masses `(Δw, r₀)`, provided all denominators satisfy `D - r_i ≥ μ`, `D - r'_i ≥ μ`,
and `D - r₀_j ≥ μ` with `μ > 0`, the Stieltjes transform shift is bounded by
`(∑ |w'_i - w_i| + ∑ |Δw_j|) / μ + (∑ |w_i| |r'_i - r_i|) / μ²`. -/
theorem endogenous_stieltjes_bound {K L : ℕ} (w w' r r' : Fin K → ℝ) (dw r0 : Fin L → ℝ)
    {D μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ i, μ ≤ D - r i) (hr' : ∀ i, μ ≤ D - r' i) (hr0 : ∀ j, μ ≤ D - r0 j) :
    |stieltjesSum w' r' D + stieltjesSum dw r0 D - stieltjesSum w r D| ≤
      (∑ i, |w' i - w i| + ∑ j, |dw j|) / μ + (∑ i, |w i| * |r' i - r i|) / μ ^ 2 := by
  unfold stieltjesSum
  have hsplit : (∑ i, w' i / (D - r' i) + ∑ j, dw j / (D - r0 j) - ∑ i, w i / (D - r i)) =
      ∑ i, ((w' i - w i) / (D - r' i) + w i * (r' i - r i) / ((D - r' i) * (D - r i))) +
        ∑ j, dw j / (D - r0 j) := by
    have hdiff : ∑ i, w' i / (D - r' i) - ∑ i, w i / (D - r i) =
        ∑ i, ((w' i - w i) / (D - r' i) + w i * (r' i - r i) / ((D - r' i) * (D - r i))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : D - r i ≠ 0 := (lt_of_lt_of_le hμ (hr i)).ne'
      have h2 : D - r' i ≠ 0 := (lt_of_lt_of_le hμ (hr' i)).ne'
      field_simp
      ring
    linarith
  rw [hsplit]
  have h1 : |∑ i, ((w' i - w i) / (D - r' i) + w i * (r' i - r i) / ((D - r' i) * (D - r i)))| ≤
      (∑ i, |w' i - w i|) / μ + (∑ i, |w i| * |r' i - r i|) / μ ^ 2 := by
    calc |∑ i, ((w' i - w i) / (D - r' i) + w i * (r' i - r i) / ((D - r' i) * (D - r i)))|
        ≤ ∑ i, |(w' i - w i) / (D - r' i) + w i * (r' i - r i) / ((D - r' i) * (D - r i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (|w' i - w i| / μ + |w i| * |r' i - r i| / μ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hri_pos : 0 < D - r i := lt_of_lt_of_le hμ (hr i)
          have hri'_pos : 0 < D - r' i := lt_of_lt_of_le hμ (hr' i)
          have ha : |(w' i - w i) / (D - r' i)| ≤ |w' i - w i| / μ := by
            rw [abs_div, abs_of_pos hri'_pos]
            exact div_le_div_of_nonneg_left (abs_nonneg _) hμ (hr' i)
          have hb : |w i * (r' i - r i) / ((D - r' i) * (D - r i))| ≤
              |w i| * |r' i - r i| / μ ^ 2 := by
            rw [abs_div, abs_mul, abs_of_pos (mul_pos hri'_pos hri_pos)]
            have hsq : μ ^ 2 ≤ (D - r' i) * (D - r i) := by
              rw [sq]
              exact mul_le_mul (hr' i) (hr i) hμ.le hri'_pos.le
            exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_pos_of_pos hμ) hsq
          exact (abs_add_le _ _).trans (add_le_add ha hb)
      _ = (∑ i, |w' i - w i|) / μ + (∑ i, |w i| * |r' i - r i|) / μ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have h2 : |∑ j, dw j / (D - r0 j)| ≤ (∑ j, |dw j|) / μ := by
    calc |∑ j, dw j / (D - r0 j)|
        ≤ ∑ j, |dw j / (D - r0 j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |dw j| / μ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_div, abs_of_pos (lt_of_lt_of_le hμ (hr0 j))]
          exact div_le_div_of_nonneg_left (abs_nonneg _) hμ (hr0 j)
      _ = (∑ j, |dw j|) / μ := by rw [← Finset.sum_div]
  calc |∑ i, ((w' i - w i) / (D - r' i) + w i * (r' i - r i) / ((D - r' i) * (D - r i))) +
          ∑ j, dw j / (D - r0 j)|
      ≤ |∑ i, ((w' i - w i) / (D - r' i) + w i * (r' i - r i) / ((D - r' i) * (D - r i)))| +
          |∑ j, dw j / (D - r0 j)| := abs_add_le _ _
    _ ≤ ((∑ i, |w' i - w i|) / μ + (∑ i, |w i| * |r' i - r i|) / μ ^ 2) + (∑ j, |dw j|) / μ :=
        add_le_add h1 h2
    _ = (∑ i, |w' i - w i| + ∑ j, |dw j|) / μ + (∑ i, |w i| * |r' i - r i|) / μ ^ 2 := by ring

/-- **Fixed-impact endogenous uniform-cut bias bound.**
Under a fixed-impact cut `θ`, the gap between the realized endogenous budget
`a + κ (S_{M'}(1) + S_{ΔM}(1))` and the nominal exogenous prediction `a + θ κ S_M(1)`
is bounded by `|κ| * ((∑ |w'_i - θ w_i| + ∑ |Δw_j|) / (1 - r̄) + (∑ |θ w_i| |r'_i - r_i|) / (1 - r̄)²)`. -/
theorem fixed_cut_endogenous_bias {K L : ℕ} (a κ θ rbar : ℝ)
    (w w' r r' : Fin K → ℝ) (dw r0 : Fin L → ℝ)
    (hrbar : rbar < 1) (hr : ∀ i, r i ≤ rbar) (hr' : ∀ i, r' i ≤ rbar) (hr0 : ∀ j, r0 j ≤ rbar) :
    let S_end := a + κ * (stieltjesSum w' r' 1 + stieltjesSum dw r0 1)
    let S_nom := a + θ * κ * stieltjesSum w r 1
    |S_end - S_nom| ≤
      |κ| * ((∑ i, |w' i - θ * w i| + ∑ j, |dw j|) / (1 - rbar) +
        (∑ i, |θ * w i| * |r' i - r i|) / (1 - rbar) ^ 2) := by
  have hμ : 0 < 1 - rbar := sub_pos.2 hrbar
  have hst : stieltjesSum (fun i => θ * w i) r 1 = θ * stieltjesSum w r 1 := by
    unfold stieltjesSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hdiff : (a + κ * (stieltjesSum w' r' 1 + stieltjesSum dw r0 1)) -
      (a + θ * κ * stieltjesSum w r 1) =
      κ * (stieltjesSum w' r' 1 + stieltjesSum dw r0 1 - stieltjesSum (fun i => θ * w i) r 1) := by
    rw [hst]
    ring
  dsimp only
  rw [hdiff, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact endogenous_stieltjes_bound (fun i => θ * w i) w' r r' dw r0 hμ
    (fun i => by linarith [hr i]) (fun i => by linarith [hr' i]) (fun j => by linarith [hr0 j])

/-- **Pilot-difference endogenous extrapolation bias.**
Comparing two pilot cuts `θ₁ ≠ θ₀` with endogenous shifts bounded by `ε₁, ε₀`,
both the realized difference `S_end(θ₁) - S_end(θ₀)` and its implied slope deviate from
the exogenous difference `(θ₁ - θ₀) κ S_M(1)` by at most `|κ| (ε₁ + ε₀)` (and `/ |θ₁ - θ₀|`
for the slope). -/
theorem pilot_diff_endogenous_bias {a κ θ0 θ1 SM1 Send0 Send1 ε0 ε1 : ℝ}
    (h0 : |Send0 - (a + θ0 * κ * SM1)| ≤ |κ| * ε0)
    (h1 : |Send1 - (a + θ1 * κ * SM1)| ≤ |κ| * ε1) :
    |(Send1 - Send0) - (θ1 - θ0) * κ * SM1| ≤ |κ| * (ε1 + ε0) ∧
    (θ1 ≠ θ0 → |(Send1 - Send0) / (θ1 - θ0) - κ * SM1| ≤ |κ| * (ε1 + ε0) / |θ1 - θ0|) := by
  have hdiff : (Send1 - Send0) - (θ1 - θ0) * κ * SM1 =
      (Send1 - (a + θ1 * κ * SM1)) - (Send0 - (a + θ0 * κ * SM1)) := by ring
  have hmain : |(Send1 - Send0) - (θ1 - θ0) * κ * SM1| ≤ |κ| * (ε1 + ε0) := by
    rw [hdiff]
    calc |(Send1 - (a + θ1 * κ * SM1)) - (Send0 - (a + θ0 * κ * SM1))|
        ≤ |Send1 - (a + θ1 * κ * SM1)| + |Send0 - (a + θ0 * κ * SM1)| := abs_sub _ _
      _ ≤ |κ| * ε1 + |κ| * ε0 := add_le_add h1 h0
      _ = |κ| * (ε1 + ε0) := by ring
  refine ⟨hmain, fun hne => ?_⟩
  have hne' : θ1 - θ0 ≠ 0 := sub_ne_zero.2 hne
  have hslope : (Send1 - Send0) / (θ1 - θ0) - κ * SM1 =
      ((Send1 - Send0) - (θ1 - θ0) * κ * SM1) / (θ1 - θ0) := by
    field_simp
  rw [hslope, abs_div]
  exact div_le_div_of_nonneg_right hmain (abs_nonneg _)

/-- **Dealer-equilibrium endogenous root bound.**
When endogenous rule shifts alter the post-cut Stieltjes transform by at most `ε_end` on
`[a, b]`, the endogenous equilibrium root `D_end` and the exogenous-rule root `D_θ` satisfy
`|D_end - D_θ| ≤ (κ_max / ν) ε_end`. -/
theorem eq_cut_endogenous_root_bound {κ S_nom S_end : ℝ → ℝ}
    {a b θ ν κmax ε_end Dθ Dend : ℝ}
    (hν : 0 < ν) (hDθ_mem : Dθ ∈ Icc a b) (hDend_mem : Dend ∈ Icc a b)
    (hslope : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      ν * (y - x) ≤ (y - 1 + θ * κ y * S_nom y) - (x - 1 + θ * κ x * S_nom x))
    (hroot : Dθ - 1 + θ * κ Dθ * S_nom Dθ = 0)
    (hroot_end : Dend - 1 + κ Dend * S_end Dend = 0)
    (hκ0 : 0 ≤ κ Dend) (hκmax : κ Dend ≤ κmax)
    (herr : |S_end Dend - θ * S_nom Dend| ≤ ε_end) :
    |Dend - Dθ| ≤ κmax / ν * ε_end := by
  have hroot_alt : Dend - 1 + 1 * κ Dend * S_end Dend = 0 := by simpa using hroot_end
  have hroot_nom : Dθ - 1 + 1 * κ Dθ * (θ * S_nom Dθ) = 0 := by
    linarith [hroot]
  have hslope' : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      ν * (y - x) ≤ (y - 1 + 1 * κ y * (θ * S_nom y)) - (x - 1 + 1 * κ x * (θ * S_nom x)) := by
    intro x hx y hy hxy
    have hs := hslope x hx y hy hxy
    linarith
  have hres := misspecified_root_perturbation (θ := 1) hν zero_le_one hDθ_mem hDend_mem
    hslope' hroot_nom hroot_alt hκ0 hκmax herr
  simpa using hres

/-- **Dealer-equilibrium endogenous effective-budget bound.**
Given the endogenous root perturbation `|D_end - D_θ| ≤ c_D ε_end`, Lipschitz constant `M_S`
for `S_M`, `|S_{M_end}(D_end) - θ S_M(D_end)| ≤ ε_end`, and `|S_{M_end}(1) - θ S_M(1)| ≤ ε_end`,
the post-cut equilibrium budget satisfies `|S*_{end} - S*_θ| ≤ L_end ε_end`. -/
theorem eq_cut_endogenous_budget_bound
    {a_bar θ Dθ Dend SM1 SMDθ SM1_end SMD_end ε_end cD MS Dmin Smin : ℝ}
    (hDmin : 0 < Dmin) (hSmin : 0 < Smin) (hθ : 0 < θ)
    (hDθ_ge : Dmin ≤ Dθ) (hDθ_le : Dθ ≤ 1) (hDend_ge : Dmin ≤ Dend) (hDend_le : Dend ≤ 1)
    (ha_lo : 0 ≤ a_bar) (ha_Dθ : a_bar ≤ Dθ) (ha_Dend : a_bar ≤ Dend)
    (hSM1_pos : 0 ≤ SM1) (hSM1_le : SM1 ≤ SMDθ) (hSMDθ_ge : Smin ≤ SMDθ)
    (hSend_ge : θ * Smin ≤ SMD_end)
    (hDerr : |Dend - Dθ| ≤ cD * ε_end)
    (hS1_err : |SM1_end - θ * SM1| ≤ ε_end)
    (hSD_err : |SMD_end - θ * SMDθ| ≤ (θ * MS * cD + 1) * ε_end)
    (hε : 0 ≤ ε_end) :
    |eqEffectiveBudget a_bar Dend SM1_end SMD_end - eqEffectiveBudget a_bar Dθ SM1 SMDθ| ≤
      ((cD / Dmin + cD + ((θ * MS * cD + 1) + 1) / (θ * Smin)) / Dmin) * ε_end := by
  have hrat_eq : SM1 / SMDθ = (θ * SM1) / (θ * SMDθ) := by
    have hθ0 : θ ≠ 0 := hθ.ne'
    field_simp
  let δ1 := SM1_end - θ * SM1
  let δD := SMD_end - θ * SMDθ
  have hSM1_t : 0 ≤ θ * SM1 := mul_nonneg hθ.le hSM1_pos
  have hSM1_t_le : θ * SM1 ≤ θ * SMDθ := mul_le_mul_of_nonneg_left hSM1_le hθ.le
  have hSMD_t_ge : θ * Smin ≤ θ * SMDθ := mul_le_mul_of_nonneg_left hSMDθ_ge hθ.le
  have hSmin_t : 0 < θ * Smin := mul_pos hθ hSmin
  have hDθ_pos : 0 < Dθ := lt_of_lt_of_le hDmin hDθ_ge
  have hDend_pos : 0 < Dend := lt_of_lt_of_le hDmin hDend_ge
  have hSMDθ_pos : 0 < SMDθ := lt_of_lt_of_le hSmin hSMDθ_ge
  have hSMD_t_pos : 0 < θ * SMDθ := lt_of_lt_of_le hSmin_t hSMD_t_ge
  have hSend_pos : 0 < SMD_end := lt_of_lt_of_le hSmin_t hSend_ge
  have hdiv_nonneg : 0 ≤ (θ * SM1) / (θ * SMDθ) := div_nonneg hSM1_t hSMD_t_pos.le
  have hdiv_le : (θ * SM1) / (θ * SMDθ) ≤ 1 := (div_le_one hSMD_t_pos).2 hSM1_t_le
  let Ntrue := (Dθ - a_bar) * ((θ * SM1) / (θ * SMDθ))
  let Nend := (Dend - a_bar) * (SM1_end / SMD_end)
  have htrue_eq : eqEffectiveBudget a_bar Dθ SM1 SMDθ = 1 - Ntrue / Dθ := by
    unfold eqEffectiveBudget
    dsimp [Ntrue]
    rw [← hrat_eq]
    field_simp
  have hend_eq : eqEffectiveBudget a_bar Dend SM1_end SMD_end = 1 - Nend / Dend := by
    unfold eqEffectiveBudget
    dsimp [Nend]
    field_simp
  rw [hend_eq, htrue_eq]
  have hsplit : (1 - Nend / Dend) - (1 - Ntrue / Dθ) =
      (Ntrue * (Dend - Dθ) / Dθ + (Ntrue - Nend)) / Dend := by
    field_simp
    ring
  rw [hsplit, abs_div, abs_of_pos hDend_pos]
  have hNtrue_nonneg : 0 ≤ Ntrue := mul_nonneg (sub_nonneg.2 ha_Dθ) hdiv_nonneg
  have hNtrue_le : Ntrue ≤ 1 :=
    (mul_le_mul (by linarith : Dθ - a_bar ≤ 1) hdiv_le hdiv_nonneg zero_le_one).trans_eq (one_mul 1)
  have hcD_nn : 0 ≤ cD * ε_end := (abs_nonneg _).trans hDerr
  have hSD_nn : 0 ≤ (θ * MS * cD + 1) * ε_end := (abs_nonneg _).trans hSD_err
  have hterm1 : |Ntrue * (Dend - Dθ) / Dθ| ≤ (cD / Dmin) * ε_end := by
    rw [abs_div, abs_mul, abs_of_pos hDθ_pos, abs_of_nonneg hNtrue_nonneg]
    calc Ntrue * |Dend - Dθ| / Dθ ≤ 1 * (cD * ε_end) / Dmin :=
          div_le_div₀ (by linarith [hcD_nn]) (mul_le_mul hNtrue_le hDerr (abs_nonneg _) zero_le_one)
            hDmin hDθ_ge
      _ = (cD / Dmin) * ε_end := by ring
  have hfrac : (θ * SM1) / (θ * SMDθ) - SM1_end / SMD_end =
      ((θ * SM1) / (θ * SMDθ) * (SMD_end - θ * SMDθ) - (SM1_end - θ * SM1)) / SMD_end := by
    have h1 := hθ.ne'
    have h2 := hSMDθ_pos.ne'
    have h3 := hSend_pos.ne'
    field_simp
    ring
  have hfrac_bound : |(θ * SM1) / (θ * SMDθ) - SM1_end / SMD_end| ≤
      (((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end := by
    rw [hfrac, abs_div, abs_of_pos hSend_pos]
    have hq : |(θ * SM1) / (θ * SMDθ)| ≤ 1 := by
      rw [abs_of_nonneg hdiv_nonneg]; exact hdiv_le
    have hnum : |(θ * SM1) / (θ * SMDθ) * (SMD_end - θ * SMDθ) - (SM1_end - θ * SM1)| ≤
        ((θ * MS * cD + 1) + 1) * ε_end := by
      calc |(θ * SM1) / (θ * SMDθ) * (SMD_end - θ * SMDθ) - (SM1_end - θ * SM1)|
          ≤ |(θ * SM1) / (θ * SMDθ) * (SMD_end - θ * SMDθ)| + |SM1_end - θ * SM1| :=
            abs_sub _ _
        _ = |(θ * SM1) / (θ * SMDθ)| * |SMD_end - θ * SMDθ| + |SM1_end - θ * SM1| := by
            rw [abs_mul]
        _ ≤ 1 * ((θ * MS * cD + 1) * ε_end) + ε_end :=
            add_le_add (mul_le_mul hq hSD_err (abs_nonneg _) zero_le_one) hS1_err
        _ = ((θ * MS * cD + 1) + 1) * ε_end := by ring
    calc |(θ * SM1) / (θ * SMDθ) * (SMD_end - θ * SMDθ) - (SM1_end - θ * SM1)| / SMD_end
        ≤ (((θ * MS * cD + 1) + 1) * ε_end) / (θ * Smin) :=
          div_le_div₀ (by linarith) hnum hSmin_t hSend_ge
      _ = (((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end := by ring
  have hNsplit : Ntrue - Nend =
      (Dθ - Dend) * ((θ * SM1) / (θ * SMDθ)) +
        (Dend - a_bar) * ((θ * SM1) / (θ * SMDθ) - SM1_end / SMD_end) := by
    dsimp [Ntrue, Nend]; ring
  have hterm2 : |Ntrue - Nend| ≤ (cD + ((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end := by
    rw [hNsplit]
    have ha1 : |(Dθ - Dend) * ((θ * SM1) / (θ * SMDθ))| ≤ cD * ε_end := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg hdiv_nonneg]
      calc |Dend - Dθ| * ((θ * SM1) / (θ * SMDθ)) ≤ (cD * ε_end) * 1 :=
            mul_le_mul hDerr hdiv_le hdiv_nonneg (by linarith [abs_nonneg (Dend - Dθ)])
        _ = cD * ε_end := mul_one _
    have ha2 : |(Dend - a_bar) * ((θ * SM1) / (θ * SMDθ) - SM1_end / SMD_end)| ≤
        (((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 ha_Dend)]
      calc (Dend - a_bar) * |(θ * SM1) / (θ * SMDθ) - SM1_end / SMD_end|
          ≤ 1 * ((((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end) :=
            mul_le_mul (by linarith) hfrac_bound (abs_nonneg _) zero_le_one
        _ = (((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end := one_mul _
    calc |(Dθ - Dend) * ((θ * SM1) / (θ * SMDθ)) +
            (Dend - a_bar) * ((θ * SM1) / (θ * SMDθ) - SM1_end / SMD_end)|
        ≤ |(Dθ - Dend) * ((θ * SM1) / (θ * SMDθ))| +
            |(Dend - a_bar) * ((θ * SM1) / (θ * SMDθ) - SM1_end / SMD_end)| := abs_add_le _ _
      _ ≤ cD * ε_end + (((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end := add_le_add ha1 ha2
      _ = (cD + ((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end := by ring
  have htot_nn : 0 ≤ (cD / Dmin + cD + ((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end := by
    have h1 : 0 ≤ (cD / Dmin) * ε_end := (abs_nonneg _).trans hterm1
    have h2 : 0 ≤ (cD + ((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end := (abs_nonneg _).trans hterm2
    linarith
  have htot : |Ntrue * (Dend - Dθ) / Dθ + (Ntrue - Nend)| ≤
      (cD / Dmin + cD + ((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end := by
    calc |Ntrue * (Dend - Dθ) / Dθ + (Ntrue - Nend)|
        ≤ |Ntrue * (Dend - Dθ) / Dθ| + |Ntrue - Nend| := abs_add_le _ _
      _ ≤ (cD / Dmin) * ε_end + (cD + ((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end :=
          add_le_add hterm1 hterm2
      _ = (cD / Dmin + cD + ((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end := by ring
  calc |Ntrue * (Dend - Dθ) / Dθ + (Ntrue - Nend)| / Dend
      ≤ ((cD / Dmin + cD + ((θ * MS * cD + 1) + 1) / (θ * Smin)) * ε_end) / Dmin :=
        div_le_div₀ htot_nn htot hDmin hDend_ge
    _ = ((cD / Dmin + cD + ((θ * MS * cD + 1) + 1) / (θ * Smin)) / Dmin) * ε_end := by ring

/-- **Zero-KL two-point minimax lower bound for endogenous responses.**
When two post-cut economies `(E_+, E_-)` share identical pre-cut laws (hence `KL = 0` at every
horizon `T`), while their endogenous post-cut budgets satisfy `|S_+ - S_-| = 2 Δ`, any
estimator `Ŝ` of pre-cut observations incurs worst-case error at least `Δ` on every sample
path and error probability at least `1/2` of missing by at least `Δ`. In particular, in
the fixed-impact setting with `ΔM = ± ε_end δ_{r_0}`, `Δ = |κ| ε_end / (1 - r_0)`. -/
theorem endogenous_two_point_lower_bound {Ω : Type*} (Splus Sminus Δ : ℝ)
    (hgap : 2 * Δ ≤ |Splus - Sminus|) (Shat : Ω → ℝ) :
    (∀ ω : Ω, Δ ≤ max |Shat ω - Splus| |Shat ω - Sminus|) ∧
    (∀ [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P],
      (1 / 2 : ℝ) ≤ max (P.real {ω | Δ ≤ |Shat ω - Splus|})
        (P.real {ω | Δ ≤ |Shat ω - Sminus|})) ∧
    (∀ a κ θ r0 SM1 ε_end : ℝ, 0 ≤ ε_end →
      let Sp := a + (θ * κ * SM1 + κ * (ε_end / (1 - r0)))
      let Sm := a + (θ * κ * SM1 - κ * (ε_end / (1 - r0)))
      1 - r0 ≠ 0 →
      2 * (|κ| * ε_end / |1 - r0|) ≤ |Sp - Sm|) := by
  have hpt : ∀ ω : Ω, Δ ≤ max |Shat ω - Splus| |Shat ω - Sminus| := by
    intro ω
    have htri : |Splus - Sminus| ≤ |Shat ω - Splus| + |Shat ω - Sminus| := by
      have heq : Splus - Sminus = (Shat ω - Sminus) - (Shat ω - Splus) := by ring
      rw [heq]
      exact (abs_sub _ _).trans_eq (add_comm _ _)
    have h2 : 2 * Δ ≤ 2 * max |Shat ω - Splus| |Shat ω - Sminus| := by
      calc 2 * Δ ≤ |Splus - Sminus| := hgap
        _ ≤ |Shat ω - Splus| + |Shat ω - Sminus| := htri
        _ ≤ max |Shat ω - Splus| |Shat ω - Sminus| + max |Shat ω - Splus| |Shat ω - Sminus| :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max |Shat ω - Splus| |Shat ω - Sminus| := by ring
    linarith
  refine ⟨hpt, ?_, ?_⟩
  · intro _ P _
    let A : Set Ω := {ω | Δ ≤ |Shat ω - Splus|}
    let B : Set Ω := {ω | Δ ≤ |Shat ω - Sminus|}
    have huniv : A ∪ B = Set.univ := by
      ext ω
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, A, B]
      exact le_max_iff.1 (hpt ω)
    have hsum : (1 : ℝ) ≤ P.real A + P.real B := by
      have hu : P.real (A ∪ B) ≤ P.real A + P.real B := MeasureTheory.measureReal_union_le A B
      rw [huniv] at hu
      simpa [MeasureTheory.measureReal_def] using hu
    have h2 : (1 : ℝ) ≤ 2 * max (P.real A) (P.real B) := by
      calc (1 : ℝ) ≤ P.real A + P.real B := hsum
        _ ≤ max (P.real A) (P.real B) + max (P.real A) (P.real B) :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max (P.real A) (P.real B) := by ring
    linarith
  · intro a κ θ r0 SM1 ε_end hε
    dsimp only
    intro _hr0
    have hdiff : (a + (θ * κ * SM1 + κ * (ε_end / (1 - r0)))) -
        (a + (θ * κ * SM1 - κ * (ε_end / (1 - r0)))) = 2 * (κ * (ε_end / (1 - r0))) := by ring
    rw [hdiff, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_mul, abs_div, abs_of_nonneg hε]
    have heq : 2 * (|κ| * (ε_end / |1 - r0|)) = 2 * (|κ| * ε_end / |1 - r0|) := by ring
    rw [heq]

/-- **Minimax risk sandwich `≍ ψ(T) + ε_end`.**
Combining the statistical estimation rate `ψ(T)` on the exogenous target with the
endogenous bias ceiling `C_end ε_end` (upper bound) and the zero-KL endogenous floor
`c_end ε_end` plus statistical minimax floor `c_stat ψ(T)` (lower bound), any minimax
risk `R(T, ε_end)` sandwiched between `max (c_stat ψ(T)) (c_end ε_end)` and
`C_stat ψ(T) + C_end ε_end` satisfies
`(1/2) * min c_stat c_end * (ψ(T) + ε_end) ≤ R(T, ε_end) ≤ max C_stat C_end * (ψ(T) + ε_end)`. -/
theorem endogenous_minimax_risk_sandwich {ψ ε_end R c_stat c_end C_stat C_end : ℝ}
    (hψ : 0 ≤ ψ) (hε : 0 ≤ ε_end)
    (hlb : max (c_stat * ψ) (c_end * ε_end) ≤ R)
    (hub : R ≤ C_stat * ψ + C_end * ε_end) :
    (1 / 2 : ℝ) * min c_stat c_end * (ψ + ε_end) ≤ R ∧
      R ≤ max C_stat C_end * (ψ + ε_end) := by
  constructor
  · have h1 : min c_stat c_end * ψ ≤ c_stat * ψ := mul_le_mul_of_nonneg_right (min_le_left _ _) hψ
    have h2 : min c_stat c_end * ε_end ≤ c_end * ε_end := mul_le_mul_of_nonneg_right (min_le_right _ _) hε
    have hsum : min c_stat c_end * (ψ + ε_end) ≤ 2 * max (c_stat * ψ) (c_end * ε_end) := by
      calc min c_stat c_end * (ψ + ε_end)
          = min c_stat c_end * ψ + min c_stat c_end * ε_end := by ring
        _ ≤ c_stat * ψ + c_end * ε_end := add_le_add h1 h2
        _ ≤ max (c_stat * ψ) (c_end * ε_end) + max (c_stat * ψ) (c_end * ε_end) :=
            add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max (c_stat * ψ) (c_end * ε_end) := by ring
    linarith
  · calc R ≤ C_stat * ψ + C_end * ε_end := hub
      _ ≤ max C_stat C_end * ψ + max C_stat C_end * ε_end :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hψ)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
      _ = max C_stat C_end * (ψ + ε_end) := by ring

/-- **Endogenous survival radius across a ceiling margin.**
If nominal budget `S_nom` has ceiling slack `m_ceil = s̄ - S_nom > 0` and every admissible
endogenous response satisfies `|S_end - S_nom| ≤ C_end ε_end`, then whenever
`ε_end < m_ceil / C_end`, every admissible endogenous economy remains safe (`S_end < s̄`). -/
theorem endogenous_survival_radius {S_nom S_end sbar C_end ε_end : ℝ}
    (hC : 0 < C_end) (hbound : |S_end - S_nom| ≤ C_end * ε_end)
    (hrad : ε_end < (sbar - S_nom) / C_end) :
    S_end < sbar := by
  have h1 : S_end - S_nom ≤ C_end * ε_end := (abs_le.1 hbound).2
  have h2 : C_end * ε_end < sbar - S_nom := (lt_div_iff₀' hC).1 hrad
  linarith

/-- **Endogenous breakdown beyond the ceiling margin (even at `T = ∞`).**
In the fixed-impact model with `κ > 0` and top rate `r̄ < 1`, for ANY `ε_end > (s̄ - S_nom) / (κ / (1 - r̄))`
(so `ε_end > m_ceil / C_end`), the zero-KL endogenous perturbation `ΔM = +ε_end δ_{r̄}` strictly
breaches the ceiling `s̄` (`S_end > s̄`), even with infinite pre-cut data. -/
theorem endogenous_breakdown_beyond_margin {a κ θ rbar SM1 sbar ε_end : ℝ}
    (hκ : 0 < κ) (hrbar : rbar < 1)
    (hrad : (sbar - (a + θ * κ * SM1)) / (κ / (1 - rbar)) < ε_end) :
    let S_end := a + (θ * κ * SM1 + κ * (ε_end / (1 - rbar)))
    sbar < S_end := by
  have hC : 0 < κ / (1 - rbar) := div_pos hκ (sub_pos.2 hrbar)
  have h1 : sbar - (a + θ * κ * SM1) < (κ / (1 - rbar)) * ε_end := (div_lt_iff₀' hC).1 hrad
  dsimp only
  have heq : κ * (ε_end / (1 - rbar)) = (κ / (1 - rbar)) * ε_end := by ring
  rw [heq]
  linarith

end Priority3

/-! ## Part 4: Priority 4 — Multiple-Root Regions & Branch Switching -/

section Priority4

/-- Helper: tangent line lies below a strictly convex function on `[a, b]`. -/
private theorem tangent_le_of_strictConvexOn {F : ℝ → ℝ} {a b x y F'x : ℝ}
    (hconv : StrictConvexOn ℝ (Icc a b) F) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hd : HasDerivAt F F'x x) :
    F x + F'x * (y - x) ≤ F y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have htend : Tendsto (fun t : ℝ => (F (x + t * (y - x)) - F x) / t) (𝓝[>] 0)
        (𝓝 (F'x * (y - x))) := by
      have hd_t : HasDerivAt (fun t : ℝ => F (x + t * (y - x))) (F'x * (y - x)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - x)).const_add x
        have hdx : HasDerivAt F F'x (x + 0 * (y - x)) := by simpa using hd
        exact hdx.comp (0 : ℝ) hlin
      have hsl := hd_t.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using hsl
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (F (x + t * (y - x)) - F x) / t ≤ F y - F x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hconv_t : F ((1 - t) • x + t • y) < (1 - t) • F x + t • F y :=
        hconv.2 hx hy hlt.ne (sub_pos.2 ht.2) ht.1 (by ring)
      have heq_x : (1 - t) • x + t • y = x + t * (y - x) := by
        simp only [smul_eq_mul]; ring
      rw [heq_x] at hconv_t
      simp only [smul_eq_mul] at hconv_t
      have hlt_t : F (x + t * (y - x)) - F x < t * (F y - F x) := by linarith
      exact ((div_lt_iff₀' ht.1).2 hlt_t).le
    have hle := le_of_tendsto htend hev
    linarith
  · simp
  · have htend : Tendsto (fun t : ℝ => (F (x + t * (y - x)) - F x) / t) (𝓝[>] 0)
        (𝓝 (F'x * (y - x))) := by
      have hd_t : HasDerivAt (fun t : ℝ => F (x + t * (y - x))) (F'x * (y - x)) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - x)).const_add x
        have hdx : HasDerivAt F F'x (x + 0 * (y - x)) := by simpa using hd
        exact hdx.comp (0 : ℝ) hlin
      have hsl := hd_t.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using hsl
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (F (x + t * (y - x)) - F x) / t ≤ F y - F x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hconv_t : F ((1 - t) • x + t • y) < (1 - t) • F x + t • F y :=
        hconv.2 hx hy hgt.ne' (sub_pos.2 ht.2) ht.1 (by ring)
      have heq_x : (1 - t) • x + t • y = x + t * (y - x) := by
        simp only [smul_eq_mul]; ring
      rw [heq_x] at hconv_t
      simp only [smul_eq_mul] at hconv_t
      have hlt_t : F (x + t * (y - x)) - F x < t * (F y - F x) := by linarith
      exact ((div_lt_iff₀' ht.1).2 hlt_t).le
    have hle := le_of_tendsto htend hev
    linarith

/-- **Global strict-convexity root trichotomy and convexity jump-size bound.**
For any continuous strictly convex function `F` on `[a, b]` with positive endpoints
`F(a) > 0`, `F(b) > 0` and an interior global minimizer `x_v ∈ (a, b)` with `m = F(x_v)`:
1. If `m > 0`, `F` has zero roots in `[a, b]`.
2. If `m = 0`, `x_v` is the unique root in `[a, b]`.
3. If `m < 0`, `F` has exactly two roots `x_- ∈ (a, x_v)` and `x_+ ∈ (x_v, b)`; if `F` is
   differentiable at `x_-` and `x_+`, they have opposite slopes `F'(x_-) < 0 < F'(x_+)` and
   satisfy the convexity jump-size lower bound `|m| (1 / |F'(x_-)| + 1 / F'(x_+)) ≤ x_+ - x_-`. -/
theorem strict_convex_root_trichotomy {F : ℝ → ℝ} {a b xv : ℝ}
    (hconv : StrictConvexOn ℝ (Icc a b) F) (hc : ContinuousOn F (Icc a b))
    (hxv : xv ∈ Ioo a b) (hmin : ∀ x ∈ Icc a b, F xv ≤ F x)
    (ha : 0 < F a) (hb : 0 < F b) :
    let m := F xv
    (0 < m → ∀ x ∈ Icc a b, 0 < F x) ∧
    (m = 0 → ∀ x ∈ Icc a b, F x = 0 ↔ x = xv) ∧
    (m < 0 → ∃ xm ∈ Ioo a xv, ∃ xp ∈ Ioo xv b,
      F xm = 0 ∧ F xp = 0 ∧
      (∀ x ∈ Icc a b, F x = 0 ↔ x = xm ∨ x = xp) ∧
      (∀ F'm F'p : ℝ, HasDerivAt F F'm xm → HasDerivAt F F'p xp →
        F'm < 0 ∧ 0 < F'p ∧ |m| * (1 / |F'm| + 1 / F'p) ≤ xp - xm)) := by
  have hstrict_min : ∀ x ∈ Icc a b, x ≠ xv → F xv < F x := by
    intro x hx hne
    have hxv_mem : xv ∈ Icc a b := ⟨hxv.1.le, hxv.2.le⟩
    have hmid_mem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xv ∈ Icc a b :=
      hconv.1 hx hxv_mem (by norm_num) (by norm_num) (by norm_num)
    have hlt : F ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xv) < (1 / 2 : ℝ) • F x + (1 / 2 : ℝ) • F xv :=
      hconv.2 hx hxv_mem hne (by norm_num) (by norm_num) (by norm_num)
    have hle : F xv ≤ F ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • xv) := hmin _ hmid_mem
    simp only [smul_eq_mul] at hlt hle
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hm x hx
    exact lt_of_lt_of_le hm (hmin x hx)
  · intro hm x hx
    constructor
    · intro hFx
      by_contra hne
      have := hstrict_min x hx hne
      linarith
    · rintro rfl
      exact hm
  · intro hm
    have haxv : a ≤ xv := hxv.1.le
    have hxvb : xv ≤ b := hxv.2.le
    have hxv_mem : xv ∈ Icc a b := ⟨haxv, hxvb⟩
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, haxv.trans hxvb⟩
    have hb_mem : b ∈ Icc a b := ⟨haxv.trans hxvb, le_rfl⟩
    have hc_l : ContinuousOn F (Icc a xv) := hc.mono (Icc_subset_Icc le_rfl hxvb)
    have hc_r : ContinuousOn F (Icc xv b) := hc.mono (Icc_subset_Icc haxv le_rfl)
    obtain ⟨xm, hxm_mem, hxm_eq⟩ :=
      intermediate_value_Icc' haxv hc_l ⟨hm.le, ha.le⟩
    obtain ⟨xp, hxp_mem, hxp_eq⟩ :=
      intermediate_value_Icc hxvb hc_r ⟨hm.le, hb.le⟩
    have hxm_oo : xm ∈ Ioo a xv := by
      refine ⟨lt_of_le_of_ne hxm_mem.1 ?_, lt_of_le_of_ne hxm_mem.2 ?_⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    have hxp_oo : xp ∈ Ioo xv b := by
      refine ⟨lt_of_le_of_ne hxp_mem.1 ?_, lt_of_le_of_ne hxp_mem.2 ?_⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    have hxm_Icc : xm ∈ Icc a b := ⟨hxm_oo.1.le, hxm_oo.2.le.trans hxvb⟩
    have hxp_Icc : xp ∈ Icc a b := ⟨haxv.trans hxp_oo.1.le, hxp_oo.2.le⟩
    refine ⟨xm, hxm_oo, xp, hxp_oo, hxm_eq, hxp_eq, ?_, ?_⟩
    · intro x hx
      constructor
      · intro hFx
        by_contra hneither
        push Not at hneither
        rcases hneither with ⟨hn1, hn2⟩
        rcases lt_trichotomy x xm with hx_lt | rfl | hx_gt
        · -- a ≤ x < xm < xv: xm is strict convex combo of x and xv -> 0 < u F x + v m -> F x > 0
          have hx_lt_xv : x < xv := hx_lt.trans hxm_oo.2
          have hne0 : xv - x ≠ 0 := (sub_pos.2 hx_lt_xv).ne'
          let u : ℝ := (xv - xm) / (xv - x)
          let v : ℝ := (xm - x) / (xv - x)
          have hu : 0 < u := div_pos (sub_pos.2 hxm_oo.2) (sub_pos.2 hx_lt_xv)
          have hv : 0 < v := div_pos (sub_pos.2 hx_lt) (sub_pos.2 hx_lt_xv)
          have huv : u + v = 1 := by dsimp [u, v]; field_simp; ring
          have hxm_comb : u • x + v • xv = xm := by
            simp only [smul_eq_mul]; dsimp [u, v]; field_simp; ring
          have hlt := hconv.2 hx hxv_mem (by linarith) hu hv huv
          rw [hxm_comb, hxm_eq, hFx] at hlt
          simp only [smul_eq_mul, mul_zero, zero_add] at hlt
          have hvm : v * F xv < 0 := mul_neg_of_pos_of_neg hv hm
          linarith
        · exact hn1 rfl
        · rcases lt_or_ge x xv with hx_lt_xv | hxv_le_x
          · -- xm < x < xv: x is strict convex combo of xm and xv -> F x < 0
            have hne0 : xv - xm ≠ 0 := (sub_pos.2 hxm_oo.2).ne'
            let u : ℝ := (xv - x) / (xv - xm)
            let v : ℝ := (x - xm) / (xv - xm)
            have hu : 0 < u := div_pos (sub_pos.2 hx_lt_xv) (sub_pos.2 hxm_oo.2)
            have hv : 0 < v := div_pos (sub_pos.2 hx_gt) (sub_pos.2 hxm_oo.2)
            have huv : u + v = 1 := by dsimp [u, v]; field_simp; ring
            have hx_comb : u • xm + v • xv = x := by
              simp only [smul_eq_mul]; dsimp [u, v]; field_simp; ring
            have hlt := hconv.2 hxm_Icc hxv_mem hxm_oo.2.ne hu hv huv
            rw [hx_comb, hxm_eq, hFx] at hlt
            simp only [smul_eq_mul, mul_zero, zero_add] at hlt
            have hvm : v * F xv < 0 := mul_neg_of_pos_of_neg hv hm
            linarith
          · rcases eq_or_lt_of_le hxv_le_x with rfl | hxv_lt_x
            · linarith
            · rcases lt_trichotomy x xp with hx_lt_xp | rfl | hxp_lt_x
              · -- xv < x < xp: x is strict convex combo of xv and xp -> F x < 0
                have hne0 : xp - xv ≠ 0 := (sub_pos.2 hxp_oo.1).ne'
                let u : ℝ := (xp - x) / (xp - xv)
                let v : ℝ := (x - xv) / (xp - xv)
                have hu : 0 < u := div_pos (sub_pos.2 hx_lt_xp) (sub_pos.2 hxp_oo.1)
                have hv : 0 < v := div_pos (sub_pos.2 hxv_lt_x) (sub_pos.2 hxp_oo.1)
                have huv : u + v = 1 := by dsimp [u, v]; field_simp; ring
                have hx_comb : u • xv + v • xp = x := by
                  simp only [smul_eq_mul]; dsimp [u, v]; field_simp; ring
                have hlt := hconv.2 hxv_mem hxp_Icc hxp_oo.1.ne hu hv huv
                rw [hx_comb, hxp_eq, hFx] at hlt
                simp only [smul_eq_mul, mul_zero, add_zero] at hlt
                have hum : u * F xv < 0 := mul_neg_of_pos_of_neg hu hm
                linarith
              · exact hn2 rfl
              · -- xv < xp < x ≤ b: xp is strict convex combo of xv and x -> F x > 0
                have hne0 : x - xv ≠ 0 := (sub_pos.2 hxv_lt_x).ne'
                let u : ℝ := (x - xp) / (x - xv)
                let v : ℝ := (xp - xv) / (x - xv)
                have hu : 0 < u := div_pos (sub_pos.2 hxp_lt_x) (sub_pos.2 hxv_lt_x)
                have hv : 0 < v := div_pos (sub_pos.2 hxp_oo.1) (sub_pos.2 hxv_lt_x)
                have huv : u + v = 1 := by dsimp [u, v]; field_simp; ring
                have hxp_comb : u • xv + v • x = xp := by
                  simp only [smul_eq_mul]; dsimp [u, v]; field_simp; ring
                have hlt := hconv.2 hxv_mem hx hxv_lt_x.ne hu hv huv
                rw [hxp_comb, hxp_eq, hFx] at hlt
                simp only [smul_eq_mul, mul_zero, add_zero] at hlt
                have hum : u * F xv < 0 := mul_neg_of_pos_of_neg hu hm
                linarith
      · rintro (rfl | rfl)
        · exact hxm_eq
        · exact hxp_eq
    · intro F'm F'p hdm hdp
      have htan_m : F xm + F'm * (xv - xm) ≤ F xv :=
        tangent_le_of_strictConvexOn hconv hxm_Icc hxv_mem hdm
      have htan_p : F xp + F'p * (xv - xp) ≤ F xv :=
        tangent_le_of_strictConvexOn hconv hxp_Icc hxv_mem hdp
      rw [hxm_eq, zero_add] at htan_m
      rw [hxp_eq, zero_add] at htan_p
      have hFm_neg : F'm < 0 := by
        by_contra hge
        push Not at hge
        have : 0 ≤ F'm * (xv - xm) := mul_nonneg hge (sub_pos.2 hxm_oo.2).le
        linarith
      have hFp_pos : 0 < F'p := by
        by_contra hle
        push Not at hle
        have : 0 ≤ F'p * (xv - xp) := mul_nonneg_of_nonpos_of_nonpos hle (by linarith [hxp_oo.1])
        linarith
      have hleft : |F xv| / |F'm| ≤ xv - xm := by
        rw [abs_of_neg hm, abs_of_neg hFm_neg]
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hright : |F xv| / F'p ≤ xp - xv := by
        rw [abs_of_neg hm]
        rw [div_le_iff₀ hFp_pos]
        nlinarith
      refine ⟨hFm_neg, hFp_pos, ?_⟩
      calc |F xv| * (1 / |F'm| + 1 / F'p) = |F xv| / |F'm| + |F xv| / F'p := by ring
        _ ≤ (xv - xm) + (xp - xv) := add_le_add hleft hright
        _ = xp - xm := by ring

/-- **Curvature lower and upper jump-size bounds (`2√(2|m|/c_max) ≤ x_+ - x_- ≤ 2√(2|m|/c_min)`).**
If `F` has roots `x_- < x_v < x_+`, interior minimum `m = F(x_v) < 0` with `F'(x_v) = 0`,
and second derivative `0 < c_min ≤ F''(x) ≤ c_max` on `(x_-, x_+)`, then the inter-branch
jump size satisfies `2 √(2 |m| / c_max) ≤ x_+ - x_- ≤ 2 √(2 |m| / c_min)`. -/
theorem jump_size_curvature_bounds {F F' F'' : ℝ → ℝ} {xm xv xp cmin cmax : ℝ}
    (hxm : xm < xv) (hxp : xv < xp) (hcmin : 0 < cmin) (hcmax : cmin ≤ cmax)
    (hFm : F xm = 0) (hFp : F xp = 0) (hm : F xv < 0)
    (hcF : ContinuousOn F (Icc xm xp)) (hdF : ∀ x ∈ Icc xm xp, HasDerivAt F (F' x) x)
    (hcF' : ContinuousOn F' (Icc xm xp)) (hdF' : ∀ x ∈ Ioo xm xp, HasDerivAt F' (F'' x) x)
    (hF'v : F' xv = 0) (hF'' : ∀ x ∈ Ioo xm xp, cmin ≤ F'' x ∧ F'' x ≤ cmax) :
    2 * Real.sqrt (2 * |F xv| / cmax) ≤ xp - xm ∧
      xp - xm ≤ 2 * Real.sqrt (2 * |F xv| / cmin) := by
  have hcmax_pos : 0 < cmax := lt_of_lt_of_le hcmin hcmax
  -- Quadratic lower bound: (cmin/2)(x - xv)^2 ≤ F x - F xv on [xm, xp]
  let glo : ℝ → ℝ := fun x => F x - F xv - (cmin / 2) * (x - xv) ^ 2
  let glo' : ℝ → ℝ := fun x => F' x - cmin * (x - xv)
  have hcglo' : ContinuousOn glo' (Icc xm xp) :=
    hcF'.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hdglo' : ∀ x ∈ Ioo xm xp, HasDerivAt glo' (F'' x - cmin) x := fun x hx => by
    have hlin : HasDerivAt (fun t : ℝ => cmin * (t - xv)) cmin x := by
      simpa using ((hasDerivAt_id x).sub_const xv).const_mul cmin
    exact (hdF' x hx).sub hlin
  have hsl_lo' := slope_lower_bound_of_deriv (ν := 0) hcglo' hdglo'
    (fun x hx => by linarith [(hF'' x hx).1])
  have hdglo : ∀ x ∈ Icc xm xp, HasDerivAt glo (glo' x) x := fun x hx => by
    have h1 : HasDerivAt (fun t : ℝ => (t - xv) ^ 2) (2 * (x - xv)) x := by
      convert (((hasDerivAt_id x).sub_const xv).mul ((hasDerivAt_id x).sub_const xv))
      · simp [sq]
      · simp; ring
    have hsq : HasDerivAt (fun t : ℝ => (cmin / 2) * (t - xv) ^ 2) (cmin * (x - xv)) x := by
      exact (h1.const_mul (cmin / 2)).congr_deriv (by ring)
    exact ((hdF x hx).sub_const (F xv)).sub hsq
  have hcglo : ContinuousOn glo (Icc xm xp) :=
    (hcF.sub continuousOn_const).sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
  have hxm_mem : xm ∈ Icc xm xp := ⟨le_rfl, (hxm.trans hxp).le⟩
  have hxv_mem : xv ∈ Icc xm xp := ⟨hxm.le, hxp.le⟩
  have hxp_mem : xp ∈ Icc xm xp := ⟨(hxm.trans hxp).le, le_rfl⟩
  have hglo_r : 0 ≤ glo xp := by
    have hs := slope_lower_bound_of_deriv (ν := 0) (hcglo.mono (Icc_subset_Icc hxm.le le_rfl))
      (fun x hx => hdglo x ⟨hxm.le.trans hx.1.le, hx.2.le⟩)
      (fun x hx => by
        have h1 := hsl_lo' xv hxv_mem x ⟨hxm.le.trans hx.1.le, hx.2.le⟩ hx.1.le
        have h0 : glo' xv = 0 := by simp [glo', hF'v]
        rw [h0] at h1
        linarith) xv ⟨le_rfl, hxp.le⟩ xp ⟨hxp.le, le_rfl⟩ hxp.le
    simpa [glo] using hs
  have hglo_l : 0 ≤ glo xm := by
    let nglo : ℝ → ℝ := fun x => -glo x
    have hnglo : ContinuousOn nglo (Icc xm xv) := (hcglo.mono (Icc_subset_Icc le_rfl hxp.le)).neg
    have hdnglo : ∀ x ∈ Ioo xm xv, HasDerivAt nglo (-glo' x) x := fun x hx =>
      (hdglo x ⟨hx.1.le, hx.2.le.trans hxp.le⟩).neg
    have hs := slope_lower_bound_of_deriv (ν := 0) hnglo hdnglo (fun x hx => by
      have h1 := hsl_lo' x ⟨hx.1.le, hx.2.le.trans hxp.le⟩ xv hxv_mem hx.2.le
      have h0 : glo' xv = 0 := by simp [glo', hF'v]
      rw [h0] at h1
      linarith) xm ⟨le_rfl, hxm.le⟩ xv ⟨hxm.le, le_rfl⟩ hxm.le
    simpa [nglo, glo] using hs
  -- Quadratic upper bound: F x - F xv ≤ (cmax/2)(x - xv)^2 on [xm, xp]
  let ghi : ℝ → ℝ := fun x => (cmax / 2) * (x - xv) ^ 2 - (F x - F xv)
  let ghi' : ℝ → ℝ := fun x => cmax * (x - xv) - F' x
  have hcghi' : ContinuousOn ghi' (Icc xm xp) :=
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub hcF'
  have hdghi' : ∀ x ∈ Ioo xm xp, HasDerivAt ghi' (cmax - F'' x) x := fun x hx => by
    have hlin : HasDerivAt (fun t : ℝ => cmax * (t - xv)) cmax x := by
      simpa using ((hasDerivAt_id x).sub_const xv).const_mul cmax
    exact hlin.sub (hdF' x hx)
  have hsl_hi' := slope_lower_bound_of_deriv (ν := 0) hcghi' hdghi'
    (fun x hx => by linarith [(hF'' x hx).2])
  have hdghi : ∀ x ∈ Icc xm xp, HasDerivAt ghi (ghi' x) x := fun x hx => by
    have h1 : HasDerivAt (fun t : ℝ => (t - xv) ^ 2) (2 * (x - xv)) x := by
      convert (((hasDerivAt_id x).sub_const xv).mul ((hasDerivAt_id x).sub_const xv))
      · simp [sq]
      · simp; ring
    have hsq : HasDerivAt (fun t : ℝ => (cmax / 2) * (t - xv) ^ 2) (cmax * (x - xv)) x := by
      exact (h1.const_mul (cmax / 2)).congr_deriv (by ring)
    exact hsq.sub ((hdF x hx).sub_const (F xv))
  have hcghi : ContinuousOn ghi (Icc xm xp) :=
    (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)).sub
      (hcF.sub continuousOn_const)
  have hghi_r : 0 ≤ ghi xp := by
    have hs := slope_lower_bound_of_deriv (ν := 0) (hcghi.mono (Icc_subset_Icc hxm.le le_rfl))
      (fun x hx => hdghi x ⟨hxm.le.trans hx.1.le, hx.2.le⟩)
      (fun x hx => by
        have h1 := hsl_hi' xv hxv_mem x ⟨hxm.le.trans hx.1.le, hx.2.le⟩ hx.1.le
        have h0 : ghi' xv = 0 := by simp [ghi', hF'v]
        rw [h0] at h1
        linarith) xv ⟨le_rfl, hxp.le⟩ xp ⟨hxp.le, le_rfl⟩ hxp.le
    simpa [ghi] using hs
  have hghi_l : 0 ≤ ghi xm := by
    let nghi : ℝ → ℝ := fun x => -ghi x
    have hnghi : ContinuousOn nghi (Icc xm xv) := (hcghi.mono (Icc_subset_Icc le_rfl hxp.le)).neg
    have hdnghi : ∀ x ∈ Ioo xm xv, HasDerivAt nghi (-ghi' x) x := fun x hx =>
      (hdghi x ⟨hx.1.le, hx.2.le.trans hxp.le⟩).neg
    have hs := slope_lower_bound_of_deriv (ν := 0) hnghi hdnghi (fun x hx => by
      have h1 := hsl_hi' x ⟨hx.1.le, hx.2.le.trans hxp.le⟩ xv hxv_mem hx.2.le
      have h0 : ghi' xv = 0 := by simp [ghi', hF'v]
      rw [h0] at h1
      linarith) xm ⟨le_rfl, hxm.le⟩ xv ⟨hxm.le, le_rfl⟩ hxm.le
    simpa [nghi, ghi] using hs
  -- Extract bounds on (xv - xm) and (xp - xv)
  have habs_m : |F xv| = -F xv := abs_of_neg hm
  have hsq_l_lo : (xv - xm) ^ 2 ≤ 2 * |F xv| / cmin := by
    have h1 : (cmin / 2) * (xv - xm) ^ 2 ≤ |F xv| := by
      dsimp [glo] at hglo_l; rw [hFm] at hglo_l; rw [habs_m]; linarith
    rw [le_div_iff₀ hcmin]; linarith
  have hsq_r_lo : (xp - xv) ^ 2 ≤ 2 * |F xv| / cmin := by
    have h1 : (cmin / 2) * (xp - xv) ^ 2 ≤ |F xv| := by
      dsimp [glo] at hglo_r; rw [hFp] at hglo_r; rw [habs_m]; linarith
    rw [le_div_iff₀ hcmin]; linarith
  have hsq_l_hi : 2 * |F xv| / cmax ≤ (xv - xm) ^ 2 := by
    have h1 : |F xv| ≤ (cmax / 2) * (xv - xm) ^ 2 := by
      dsimp [ghi] at hghi_l; rw [hFm] at hghi_l; rw [habs_m]; linarith
    rw [div_le_iff₀ hcmax_pos]; linarith
  have hsq_r_hi : 2 * |F xv| / cmax ≤ (xp - xv) ^ 2 := by
    have h1 : |F xv| ≤ (cmax / 2) * (xp - xv) ^ 2 := by
      dsimp [ghi] at hghi_r; rw [hFp] at hghi_r; rw [habs_m]; linarith
    rw [div_le_iff₀ hcmax_pos]; linarith
  have hl_ub : xv - xm ≤ Real.sqrt (2 * |F xv| / cmin) :=
    (Real.le_sqrt_of_sq_le hsq_l_lo)
  have hr_ub : xp - xv ≤ Real.sqrt (2 * |F xv| / cmin) :=
    (Real.le_sqrt_of_sq_le hsq_r_lo)
  have hl_lb : Real.sqrt (2 * |F xv| / cmax) ≤ xv - xm := by
    rw [Real.sqrt_le_left (sub_pos.2 hxm).le]
    exact hsq_l_hi
  have hr_lb : Real.sqrt (2 * |F xv| / cmax) ≤ xp - xv := by
    rw [Real.sqrt_le_left (sub_pos.2 hxp).le]
    exact hsq_r_hi
  constructor <;> linarith

/-- **Low-load single-root elimination.**
If a continuous strictly convex function `F` on `[a, b]` satisfies `F(a) < 0 < F(b)`,
then `F` has a unique root `x_+ ∈ (a, b)`, and `F'(x_+) > 0` whenever differentiable there. -/
theorem single_root_of_nonpos_left_endpoint {F : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hconv : StrictConvexOn ℝ (Icc a b) F) (hc : ContinuousOn F (Icc a b))
    (ha : F a < 0) (hb : 0 < F b) :
    ∃ xp ∈ Ioo a b, F xp = 0 ∧ (∀ x ∈ Icc a b, F x = 0 ↔ x = xp) ∧
      (∀ F'p : ℝ, HasDerivAt F F'p xp → 0 < F'p) := by
  obtain ⟨xp, hxp_mem, hxp_eq⟩ := intermediate_value_Icc hab hc ⟨ha.le, hb.le⟩
  have hxp_oo : xp ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hxp_mem.1 ?_, lt_of_le_of_ne hxp_mem.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hxp_Icc : xp ∈ Icc a b := ⟨hxp_oo.1.le, hxp_oo.2.le⟩
  refine ⟨xp, hxp_oo, hxp_eq, fun x hx => ⟨fun hFx => ?_, ?_⟩, ?_⟩
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases eq_or_lt_of_le hx.1 with rfl | hax
      · linarith
      · have hne0 : xp - a ≠ 0 := (sub_pos.2 hxp_oo.1).ne'
        let u : ℝ := (xp - x) / (xp - a)
        let v : ℝ := (x - a) / (xp - a)
        have hu : 0 < u := div_pos (sub_pos.2 hlt) (sub_pos.2 hxp_oo.1)
        have hv : 0 < v := div_pos (sub_pos.2 hax) (sub_pos.2 hxp_oo.1)
        have huv : u + v = 1 := by dsimp [u, v]; field_simp; ring
        have hcomb : u • a + v • xp = x := by
          simp only [smul_eq_mul]; dsimp [u, v]; field_simp; ring
        have hltc := hconv.2 ha_mem hxp_Icc hxp_oo.1.ne hu hv huv
        rw [hcomb, hxp_eq, hFx] at hltc
        simp only [smul_eq_mul, mul_zero, add_zero] at hltc
        have hua : u * F a < 0 := mul_neg_of_pos_of_neg hu ha
        linarith
    · have hax : a < x := hxp_oo.1.trans hgt
      have hne0 : x - a ≠ 0 := (sub_pos.2 hax).ne'
      let u : ℝ := (x - xp) / (x - a)
      let v : ℝ := (xp - a) / (x - a)
      have hu : 0 < u := div_pos (sub_pos.2 hgt) (sub_pos.2 hax)
      have hv : 0 < v := div_pos (sub_pos.2 hxp_oo.1) (sub_pos.2 hax)
      have huv : u + v = 1 := by dsimp [u, v]; field_simp; ring
      have hcomb : u • a + v • x = xp := by
        simp only [smul_eq_mul]; dsimp [u, v]; field_simp; ring
      have hltc := hconv.2 ha_mem hx hax.ne hu hv huv
      rw [hcomb, hxp_eq, hFx] at hltc
      simp only [smul_eq_mul, mul_zero, add_zero] at hltc
      have hua : u * F a < 0 := mul_neg_of_pos_of_neg hu ha
      linarith
  · rintro rfl; exact hxp_eq
  · intro F'p hd
    have htan : F xp + F'p * (a - xp) ≤ F a := tangent_le_of_strictConvexOn hconv hxp_Icc ha_mem hd
    rw [hxp_eq, zero_add] at htan
    by_contra hle
    push Not at hle
    have : 0 ≤ F'p * (a - xp) := mul_nonneg_of_nonpos_of_nonpos hle (by linarith [hxp_oo.1])
    linarith

/-- **Opposite comparative statics on the principal vs lower branch.**
Under a tightening cut `θ' < θ` (with `κ(D) S_M(D) > 0`):
(i) On the principal (upper) branch where `F(·; θ')` increases on `[D_0, 1]` from `F(D_0; θ') < 0`
to `F(1; θ') > 0`, the post-cut root rises (`D_{θ'} > D_0`) and the effective budget `S*` falls.
(ii) On the lower branch where `F(·; θ')` falls from `F(a; θ') > 0` to `F(D_0; θ') < 0`,
the post-cut lower root falls (`D'_{_-} < D_0`) and the effective budget `S*` rises! -/
theorem opposite_comparative_statics
    {κ S_M : ℝ → ℝ} {a_bar a D0 θ θ' : ℝ}
    (ha_le : a < D0) (hD0_lt1 : D0 < 1) (ha_bar0 : 0 ≤ a_bar) (ha_bar_a : a_bar < a)
    (hθ_lt : θ' < θ)
    (hκSM0 : 0 < κ D0 * S_M D0)
    (hS_pos : ∀ D ∈ Icc a 1, 0 < S_M D)
    (hS_strictAnti : StrictAntiOn S_M (Icc a 1))
    (hF0 : D0 - 1 + θ * κ D0 * S_M D0 = 0)
    (hc_post : ContinuousOn (fun D => D - 1 + θ' * κ D * S_M D) (Icc a 1))
    (hF'_1 : 0 < 1 - 1 + θ' * κ 1 * S_M 1)
    (hF'_a : 0 < a - 1 + θ' * κ a * S_M a) :
    let Fpost : ℝ → ℝ := fun D => D - 1 + θ' * κ D * S_M D
    let Sstar : ℝ → ℝ := fun D => eqEffectiveBudget a_bar D (S_M 1) (S_M D)
    Fpost D0 < 0 ∧
    (∃ Dp ∈ Ioo D0 1, Fpost Dp = 0 ∧ Sstar Dp < Sstar D0) ∧
    (∃ Dm ∈ Ioo a D0, Fpost Dm = 0 ∧ Sstar D0 < Sstar Dm) := by
  have hFpost_D0 : D0 - 1 + θ' * κ D0 * S_M D0 < 0 := by
    have hdiff : (D0 - 1 + θ' * κ D0 * S_M D0) - (D0 - 1 + θ * κ D0 * S_M D0) =
        -(θ - θ') * (κ D0 * S_M D0) := by ring
    have hneg : -(θ - θ') * (κ D0 * S_M D0) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hκSM0
    linarith
  have hc_r : ContinuousOn (fun D => D - 1 + θ' * κ D * S_M D) (Icc D0 1) :=
    hc_post.mono (Icc_subset_Icc ha_le.le le_rfl)
  have hc_l : ContinuousOn (fun D => D - 1 + θ' * κ D * S_M D) (Icc a D0) :=
    hc_post.mono (Icc_subset_Icc le_rfl hD0_lt1.le)
  obtain ⟨Dp, hDp_mem, hDp_eq⟩ :=
    intermediate_value_Icc hD0_lt1.le hc_r ⟨hFpost_D0.le, hF'_1.le⟩
  obtain ⟨Dm, hDm_mem, hDm_eq⟩ :=
    intermediate_value_Icc' ha_le.le hc_l ⟨hFpost_D0.le, hF'_a.le⟩
  have hDp_oo : Dp ∈ Ioo D0 1 := by
    refine ⟨lt_of_le_of_ne hDp_mem.1 ?_, lt_of_le_of_ne hDp_mem.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hDm_oo : Dm ∈ Ioo a D0 := by
    refine ⟨lt_of_le_of_ne hDm_mem.1 ?_, lt_of_le_of_ne hDm_mem.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hS_antitone_budget : ∀ x ∈ Icc a 1, ∀ y ∈ Icc a 1, x < y →
      eqEffectiveBudget a_bar y (S_M 1) (S_M y) < eqEffectiveBudget a_bar x (S_M 1) (S_M x) := by
    intro x hx y hy hxy
    unfold eqEffectiveBudget
    have hSM1 : 0 < S_M 1 := hS_pos 1 ⟨ha_le.le.trans hD0_lt1.le, le_rfl⟩
    have hSx : 0 < S_M x := hS_pos x hx
    have hSy : 0 < S_M y := hS_pos y hy
    have hx_pos : 0 < x := by linarith [ha_bar0, ha_bar_a, hx.1]
    have hy_pos : 0 < y := hx_pos.trans hxy
    have h1 : 1 - a_bar / x < 1 - a_bar / y ∨ a_bar = 0 := by
      rcases eq_or_lt_of_le ha_bar0 with rfl | hpos
      · right; rfl
      · left
        have := div_lt_div_of_pos_left hpos hx_pos hxy
        linarith
    have h2 : S_M 1 / S_M x < S_M 1 / S_M y :=
      div_lt_div_of_pos_left hSM1 hSy (hS_strictAnti hx hy hxy)
    have h1_nonneg : 0 < 1 - a_bar / x := by
      have : a_bar / x < 1 := (div_lt_one hx_pos).2 (lt_of_lt_of_le ha_bar_a hx.1)
      linarith
    have h1_le : 1 - a_bar / x ≤ 1 - a_bar / y := by
      rcases h1 with hlt | rfl
      · exact hlt.le
      · simp
    have h1_nonneg_y : 0 < 1 - a_bar / y := lt_of_lt_of_le h1_nonneg h1_le
    have hprod : (1 - a_bar / x) * (S_M 1 / S_M x) < (1 - a_bar / y) * (S_M 1 / S_M y) :=
      mul_lt_mul' h1_le h2 (div_pos hSM1 hSx).le h1_nonneg_y
    linarith
  have hD0_Icc : D0 ∈ Icc a 1 := ⟨ha_le.le, hD0_lt1.le⟩
  have hDp_Icc : Dp ∈ Icc a 1 := ⟨ha_le.le.trans hDp_oo.1.le, hDp_oo.2.le⟩
  have hDm_Icc : Dm ∈ Icc a 1 := ⟨hDm_oo.1.le, hDm_oo.2.le.trans hD0_lt1.le⟩
  exact ⟨hFpost_D0,
    ⟨Dp, hDp_oo, hDp_eq, hS_antitone_budget D0 hD0_Icc Dp hDp_Icc hDp_oo.1⟩,
    ⟨Dm, hDm_oo, hDm_eq, hS_antitone_budget Dm hDm_Icc D0 hD0_Icc hDm_oo.2⟩⟩

/-- **Exact rational Pythagorean-triple witness at the same root on opposite branches.**
With dealer primitives `(ā, A, σ_F, σ_ξ) = (3/10, 3/10, 1, 1/2)` (`D_min = 3/5`), both
Economy 1 `(r₁ = 1/5, w₁ = 9/40)` and Economy 2 `(r₂ = 7/10, w₂ = 3/80)` share the
exact same pre-cut equilibrium root `D₀ = 4/5`, `κ_-(D₀) = 8/15`, and `S_M(D₀) = 3/8`,
yet `F₁'(D₀) = +5/12 > 0` (principal branch, `S*₁ = 17/32`) while `F₂'(D₀) = -5/4 < 0`
(lower branch, `S*₂ = 19/24`). -/
theorem pythagorean_same_root_opposite_branch_witness :
    let a_bar : ℝ := 3 / 10
    let A : ℝ := 3 / 10
    let σF : ℝ := 1
    let σξ : ℝ := 1 / 2
    let D0 : ℝ := 4 / 5
    let w1 : Fin 1 → ℝ := ![9 / 40]
    let r1 : Fin 1 → ℝ := ![1 / 5]
    let w2 : Fin 1 → ℝ := ![3 / 80]
    let r2 : Fin 1 → ℝ := ![7 / 10]
    kappaMinus a_bar A σF σξ D0 = 8 / 15 ∧
    F_eq a_bar A σF σξ 1 w1 r1 D0 = 0 ∧
    F_eq a_bar A σF σξ 1 w2 r2 D0 = 0 ∧
    HasDerivAt (F_eq a_bar A σF σξ 1 w1 r1) (5 / 12) D0 ∧
    HasDerivAt (F_eq a_bar A σF σξ 1 w2 r2) (-5 / 4) D0 ∧
    eqEffectiveBudget a_bar D0 (stieltjesSum w1 r1 1) (stieltjesSum w1 r1 D0) = 17 / 32 ∧
    eqEffectiveBudget a_bar D0 (stieltjesSum w2 r2 1) (stieltjesSum w2 r2 D0) = 19 / 24 := by
  dsimp only
  let a_bar : ℝ := 3 / 10
  let A : ℝ := 3 / 10
  let σF : ℝ := 1
  let σξ : ℝ := 1 / 2
  let D0 : ℝ := 4 / 5
  let w1 : Fin 1 → ℝ := ![9 / 40]
  let r1 : Fin 1 → ℝ := ![1 / 5]
  let w2 : Fin 1 → ℝ := ![3 / 80]
  let r2 : Fin 1 → ℝ := ![7 / 10]
  have hsqrt_eq : Real.sqrt ((D0 - a_bar) ^ 2 - (2 * A * σF * σξ) ^ 2) = 2 / 5 := by
    have hnum : (D0 - a_bar) ^ 2 - (2 * A * σF * σξ) ^ 2 = (2 / 5 : ℝ) ^ 2 := by
      dsimp [D0, a_bar, A, σF, σξ]; norm_num
    rw [hnum, Real.sqrt_sq (by norm_num)]
  have hkm : kappaMinus a_bar A σF σξ D0 = 8 / 15 := by
    unfold kappaMinus
    rw [hsqrt_eq]
    dsimp [D0, a_bar, A, σF, σξ]
    norm_num
  have hrad_deriv : HasDerivAt (fun D : ℝ => (D - a_bar) ^ 2 - (2 * A * σF * σξ) ^ 2)
      (2 * (D0 - a_bar)) D0 := by
    have h1 : HasDerivAt (fun D : ℝ => (D - a_bar) ^ 2) (2 * (D0 - a_bar)) D0 := by
      convert (((hasDerivAt_id D0).sub_const a_bar).mul ((hasDerivAt_id D0).sub_const a_bar))
      · simp [sq]
      · simp; ring
    exact h1.sub_const ((2 * A * σF * σξ) ^ 2)
  have hsqrt_deriv : HasDerivAt
      (fun D : ℝ => Real.sqrt ((D - a_bar) ^ 2 - (2 * A * σF * σξ) ^ 2))
      ((2 * (D0 - a_bar)) / (2 * (2 / 5 : ℝ))) D0 := by
    have hne : (D0 - a_bar) ^ 2 - (2 * A * σF * σξ) ^ 2 ≠ 0 := by
      dsimp [D0, a_bar, A, σF, σξ]; norm_num
    have hd := hrad_deriv.sqrt hne
    rw [hsqrt_eq] at hd
    exact hd
  have hkm_deriv : HasDerivAt (kappaMinus a_bar A σF σξ) (-2 / 3) D0 := by
    unfold kappaMinus
    have hnum : HasDerivAt
        (fun D : ℝ => D * ((D - a_bar) - Real.sqrt ((D - a_bar) ^ 2 - (2 * A * σF * σξ) ^ 2)))
        (1 * ((D0 - a_bar) - (2 / 5 : ℝ)) +
          D0 * (1 - (2 * (D0 - a_bar)) / (2 * (2 / 5 : ℝ)))) D0 := by
      have hd_sub : HasDerivAt
          (fun D : ℝ => (D - a_bar) - Real.sqrt ((D - a_bar) ^ 2 - (2 * A * σF * σξ) ^ 2))
          (1 - (2 * (D0 - a_bar)) / (2 * (2 / 5 : ℝ))) D0 :=
        ((hasDerivAt_id D0).sub_const a_bar).sub hsqrt_deriv
      have hd_mul := (hasDerivAt_id D0).mul hd_sub
      rw [hsqrt_eq] at hd_mul
      exact hd_mul
    have hd_div := hnum.div_const (2 * A * σξ ^ 2)
    have hval : (1 * ((D0 - a_bar) - (2 / 5 : ℝ)) +
        D0 * (1 - (2 * (D0 - a_bar)) / (2 * (2 / 5 : ℝ)))) / (2 * A * σξ ^ 2) = -2 / 3 := by
      dsimp [D0, a_bar, A, σF, σξ]; norm_num
    rw [hval] at hd_div
    exact hd_div
  have hSM1_val : stieltjesSum w1 r1 D0 = 3 / 8 := by
    unfold stieltjesSum; simp [w1, r1, D0]; norm_num
  have hSM2_val : stieltjesSum w2 r2 D0 = 3 / 8 := by
    unfold stieltjesSum; simp [w2, r2, D0]; norm_num
  have hSM1_deriv : HasDerivAt (stieltjesSum w1 r1) (-5 / 8) D0 := by
    have heq : stieltjesSum w1 r1 = fun D : ℝ => (9 / 40 : ℝ) * (D - 1 / 5)⁻¹ := by
      funext D; unfold stieltjesSum; simp [w1, r1, div_eq_mul_inv]
    rw [heq]
    have hd := (((hasDerivAt_id D0).sub_const (1 / 5 : ℝ)).inv (by dsimp [D0]; norm_num)).const_mul (9 / 40 : ℝ)
    exact hd.congr_deriv (by norm_num [D0])
  have hSM2_deriv : HasDerivAt (stieltjesSum w2 r2) (-15 / 4) D0 := by
    have heq : stieltjesSum w2 r2 = fun D : ℝ => (3 / 80 : ℝ) * (D - 7 / 10)⁻¹ := by
      funext D; unfold stieltjesSum; simp [w2, r2, div_eq_mul_inv]
    rw [heq]
    have hd := (((hasDerivAt_id D0).sub_const (7 / 10 : ℝ)).inv (by dsimp [D0]; norm_num)).const_mul (3 / 80 : ℝ)
    exact hd.congr_deriv (by norm_num [D0])
  refine ⟨hkm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold F_eq; rw [hkm, hSM1_val]; norm_num [D0]
  · unfold F_eq; rw [hkm, hSM2_val]; norm_num [D0]
  · have hprod := hkm_deriv.mul hSM1_deriv
    rw [hkm, hSM1_val] at hprod
    have hF1 : HasDerivAt (fun D : ℝ => D - 1 + 1 * kappaMinus a_bar A σF σξ D * stieltjesSum w1 r1 D)
        (5 / 12) D0 := by
      have hmul : HasDerivAt (fun D : ℝ => 1 * (kappaMinus a_bar A σF σξ D * stieltjesSum w1 r1 D))
          ((-2 / 3) * (3 / 8) + (8 / 15) * (-5 / 8)) D0 := by
        simpa using hprod.const_mul 1
      have hsum := ((hasDerivAt_id D0).sub_const 1).add hmul
      convert hsum
      · simp
      · norm_num
    unfold F_eq
    exact hF1
  · have hprod := hkm_deriv.mul hSM2_deriv
    rw [hkm, hSM2_val] at hprod
    have hF2 : HasDerivAt (fun D : ℝ => D - 1 + 1 * kappaMinus a_bar A σF σξ D * stieltjesSum w2 r2 D)
        (-5 / 4) D0 := by
      have hmul : HasDerivAt (fun D : ℝ => 1 * (kappaMinus a_bar A σF σξ D * stieltjesSum w2 r2 D))
          ((-2 / 3) * (3 / 8) + (8 / 15) * (-15 / 4)) D0 := by
        simpa using hprod.const_mul 1
      have hsum := ((hasDerivAt_id D0).sub_const 1).add hmul
      convert hsum
      · simp
      · norm_num
    unfold F_eq
    exact hF2
  · unfold eqEffectiveBudget stieltjesSum
    norm_num [w1, r1, D0, a_bar]
  · unfold eqEffectiveBudget stieltjesSum
    norm_num [w2, r2, D0, a_bar]

end Priority4

/-! ## Part 5: Priority 5 — Zero / Vanishing Weights -/

section Priority5

/-- **Uniform-cut root stability under a vanishing weight `w_j → 0` away from folds and poles.**
Adding a group `(w_j, r_j)` with `r_j < D_θ - δ₁` perturbs the uniform-cut equilibrium root
by at most `(θ κ_max / ν) (w_j / (D_θ - δ₁ - r_j))`. -/
theorem vanishing_weight_uniform_cut_root_bound {K : ℕ}
    {κ : ℝ → ℝ} {w r : Fin K → ℝ} {Dθ δ1 θ ν κmax wj rj : ℝ}
    (hν : 0 < ν) (hθ : 0 ≤ θ) (hδ1 : 0 < δ1) (hDθ1 : Dθ < 1)
    (hwj : 0 ≤ wj) (hrj : rj < Dθ - δ1)
    (hc_base : ContinuousOn (fun D => D - 1 + θ * κ D * stieltjesSum w r D) (Icc (Dθ - δ1) 1))
    (hc_κ : ContinuousOn κ (Icc (Dθ - δ1) 1))
    (hslope : ∀ x ∈ Icc (Dθ - δ1) 1, ∀ y ∈ Icc (Dθ - δ1) 1, x ≤ y →
      ν * (y - x) ≤ (y - 1 + θ * κ y * stieltjesSum w r y) - (x - 1 + θ * κ x * stieltjesSum w r x))
    (hroot : Dθ - 1 + θ * κ Dθ * stieltjesSum w r Dθ = 0)
    (hκ : ∀ D ∈ Icc (Dθ - δ1) 1, 0 ≤ κ D ∧ κ D ≤ κmax)
    (hsmall_lo : θ * κmax * (wj / (Dθ - δ1 - rj)) < ν * δ1)
    (hsmall_hi : θ * κmax * (wj / (Dθ - δ1 - rj)) < ν * (1 - Dθ)) :
    let w' := Fin.snoc w wj
    let r' := Fin.snoc r rj
    ∃ Dthj ∈ Icc (Dθ - δ1) 1,
      Dthj - 1 + θ * κ Dthj * stieltjesSum w' r' Dthj = 0 ∧
      |Dthj - Dθ| ≤ θ * κmax / ν * (wj / (Dθ - δ1 - rj)) := by
  have hsnoc : ∀ D : ℝ, stieltjesSum (Fin.snoc w wj) (Fin.snoc r rj) D =
      stieltjesSum w r D + wj / (D - rj) := by
    intro D
    unfold stieltjesSum
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  have hc_pole : ContinuousOn (fun D => wj / (D - rj)) (Icc (Dθ - δ1) 1) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_
    intro D hD
    linarith [hD.1]
  have hc_hat : ContinuousOn
      (fun D => D - 1 + θ * κ D * stieltjesSum (Fin.snoc w wj) (Fin.snoc r rj) D)
      (Icc (Dθ - δ1) 1) := by
    have heq : (fun D => D - 1 + θ * κ D * stieltjesSum (Fin.snoc w wj) (Fin.snoc r rj) D) =
        (fun D => (D - 1 + θ * κ D * stieltjesSum w r D) + θ * κ D * (wj / (D - rj))) := by
      funext D; rw [hsnoc D]; ring
    rw [heq]
    exact hc_base.add ((continuousOn_const.mul hc_κ).mul hc_pole)
  have herr : ∀ D ∈ Icc (Dθ - δ1) 1,
      |stieltjesSum (Fin.snoc w wj) (Fin.snoc r rj) D - stieltjesSum w r D| ≤
        wj / (Dθ - δ1 - rj) := by
    intro D hD
    rw [hsnoc D, add_sub_cancel_left]
    have hD_pos : 0 < D - rj := by linarith [hD.1]
    have hlo_pos : 0 < Dθ - δ1 - rj := sub_pos.2 hrj
    rw [abs_div, abs_of_nonneg hwj, abs_of_pos hD_pos]
    exact div_le_div_of_nonneg_left hwj hlo_pos (by linarith [hD.1])
  exact misspecified_root_exists hν hθ hδ1 hDθ1 hc_hat hslope hroot hκ herr hsmall_lo hsmall_hi

/-- **Uniform-cut effective-budget stability under a vanishing weight `w_j → 0`.**
Away from folds and poles (`r_j < D_lo`), adding a group `(w_j, r_j)` perturbs the
equilibrium effective budget by `O(w_j / (D_lo - r_j))`. -/
theorem vanishing_weight_uniform_cut_budget_bound
    {a_bar Dθ Dthj SM1 SMDθ SM1j SMDj wj rj Dlo cD MS Dmin Smin : ℝ}
    (hDmin : 0 < Dmin) (hSmin : 0 < Smin)
    (hDθ_ge : Dmin ≤ Dθ) (hDθ_le : Dθ ≤ 1)
    (hDthj_ge : Dmin ≤ Dthj) (hDthj_le : Dthj ≤ 1) (hDlo_le : Dlo ≤ Dthj)
    (hrj : rj < Dlo) (hwj : 0 ≤ wj)
    (ha_lo : 0 ≤ a_bar) (ha_Dθ : a_bar ≤ Dθ) (ha_Dthj : a_bar ≤ Dthj)
    (hSM1_pos : 0 ≤ SM1) (hSM1_le : SM1 ≤ SMDθ) (hSMDθ_ge : Smin ≤ SMDθ)
    (hSMDj_ge : Smin ≤ SMDj + wj / (Dthj - rj))
    (hDerr : |Dthj - Dθ| ≤ cD * (wj / (Dlo - rj)))
    (hSM1j_eq : SM1j = SM1 + wj / (1 - rj))
    (hSDerr : |SMDj - SMDθ| ≤ MS * |Dthj - Dθ|) (hMS : 0 ≤ MS) :
    |eqEffectiveBudget a_bar Dthj SM1j (SMDj + wj / (Dthj - rj)) -
        eqEffectiveBudget a_bar Dθ SM1 SMDθ| ≤
      ((cD / Dmin + cD + ((MS * cD + 1) + 1) / Smin) / Dmin) * (wj / (Dlo - rj)) := by
  have hlo_pos : 0 < Dlo - rj := sub_pos.2 hrj
  have hε : 0 ≤ wj / (Dlo - rj) := div_nonneg hwj hlo_pos.le
  have h1_le : wj / (1 - rj) ≤ wj / (Dlo - rj) :=
    div_le_div_of_nonneg_left hwj hlo_pos (by linarith)
  have hD_le : wj / (Dthj - rj) ≤ wj / (Dlo - rj) :=
    div_le_div_of_nonneg_left hwj hlo_pos (by linarith)
  have hS1_err : |SM1j - 1 * SM1| ≤ wj / (Dlo - rj) := by
    rw [hSM1j_eq, one_mul, add_sub_cancel_left, abs_of_nonneg (div_nonneg hwj (by linarith))]
    exact h1_le
  have hSD_err : |(SMDj + wj / (Dthj - rj)) - 1 * SMDθ| ≤ (1 * MS * cD + 1) * (wj / (Dlo - rj)) := by
    rw [one_mul, one_mul]
    have hsplit : (SMDj + wj / (Dthj - rj)) - SMDθ = (SMDj - SMDθ) + wj / (Dthj - rj) := by ring
    rw [hsplit]
    calc |(SMDj - SMDθ) + wj / (Dthj - rj)|
        ≤ |SMDj - SMDθ| + |wj / (Dthj - rj)| := abs_add_le _ _
      _ ≤ MS * (cD * (wj / (Dlo - rj))) + wj / (Dlo - rj) := by
          refine add_le_add (hSDerr.trans (mul_le_mul_of_nonneg_left hDerr hMS)) ?_
          rw [abs_of_nonneg (div_nonneg hwj (by linarith))]
          exact hD_le
      _ = (MS * cD + 1) * (wj / (Dlo - rj)) := by ring
  have hres := eq_cut_endogenous_budget_bound (θ := 1) hDmin hSmin zero_lt_one hDθ_ge hDθ_le
    hDthj_ge hDthj_le ha_lo ha_Dθ ha_Dthj hSM1_pos hSM1_le hSMDθ_ge
    (by simpa using hSMDj_ge) hDerr hS1_err hSD_err hε
  simpa using hres

/-- **Automatic pole separation under tightening cuts on the principal branch.**
Because `F(D; θ) = (1 - θ)(D - 1) + θ F(D; 1)`:
(i) For any tightening cut `0 < θ < 1` and pre-cut root `D₁ < 1` (`F(D₁; 1) = 0`), we have
`F(D₁; θ) < 0`; hence any root `D_θ ∈ [D₁, 1]` satisfies `D₁ < D_θ` and automatically stays
strictly separated from every pole `r_j < D₁` (`D_θ - r_j > D₁ - r_j > 0`).
(ii) Conversely, for an expanding rule (`θ > 1`), `F(D₁; θ) > 0`, reversing the sign at `D₁`. -/
theorem tightening_cut_automatic_pole_separation {K : ℕ} {a_bar A σF σξ D1 θ rj : ℝ}
    {w r : Fin K → ℝ}
    (hD1_lt : D1 < 1) (hrj : rj < D1)
    (hpre : F_eq a_bar A σF σξ 1 w r D1 = 0) :
    (0 < θ → θ < 1 →
      F_eq a_bar A σF σξ θ w r D1 < 0 ∧
      ∀ Dθ ∈ Icc D1 1, F_eq a_bar A σF σξ θ w r Dθ = 0 → D1 - rj < Dθ - rj) ∧
    (1 < θ → 0 < F_eq a_bar A σF σξ θ w r D1) := by
  have hrel : ∀ θ' : ℝ, F_eq a_bar A σF σξ θ' w r D1 =
      (1 - θ') * (D1 - 1) + θ' * F_eq a_bar A σF σξ 1 w r D1 := by
    intro θ'
    unfold F_eq
    ring
  refine ⟨fun _hθ0 hθ1 => ?_, fun hθ1 => ?_⟩
  · have hneg : F_eq a_bar A σF σξ θ w r D1 < 0 := by
      rw [hrel θ, hpre, mul_zero, add_zero]
      exact mul_neg_of_pos_of_neg (sub_pos.2 hθ1) (sub_neg.2 hD1_lt)
    refine ⟨hneg, fun Dθ hDθ hroot => ?_⟩
    have hne : Dθ ≠ D1 := by
      rintro rfl
      linarith
    have hlt : D1 < Dθ := lt_of_le_of_ne hDθ.1 hne.symm
    linarith
  · rw [hrel θ, hpre, mul_zero, add_zero]
    exact mul_pos_of_neg_of_neg (sub_neg.2 hθ1) (sub_neg.2 hD1_lt)

/-- **Near-pole Stieltjes spike (`w_j = c ε → 0`, `r_j = D₀ - ε → D₀`).**
Even as `w_j = c ε → 0` (and the fixed-impact `ℓ²` tap energy `∑_{m≥0} (w_j r_j^m)² = c² ε / (2 - ε)`
vanishes at rate `O(ε)`), the Stieltjes contribution at `D₀` stays pinned at `c > 0`. -/
theorem near_pole_stieltjes_spike (D0 c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (hε1 : ε < 1) :
    let wj := c * ε
    let rj_eq := D0 - ε
    let rj_fix := 1 - ε
    wj / (D0 - rj_eq) = c ∧
    wj / (1 - rj_fix) = c ∧
    ∀ N : ℕ, ∑ m ∈ Finset.range N, (wj * rj_fix ^ m) ^ 2 ≤ c ^ 2 * ε := by
  dsimp only
  have h1 : c * ε / (D0 - (D0 - ε)) = c := by
    have heq : D0 - (D0 - ε) = ε := by ring
    rw [heq, mul_div_cancel_right₀ _ hε.ne']
  have h2 : c * ε / (1 - (1 - ε)) = c := by
    have heq : 1 - (1 - ε) = ε := by ring
    rw [heq, mul_div_cancel_right₀ _ hε.ne']
  refine ⟨h1, h2, fun N => ?_⟩
  have hq0 : 0 ≤ (1 - ε) ^ 2 := sq_nonneg _
  have hq1 : (1 - ε) ^ 2 < 1 := by nlinarith
  have hden : 0 < 1 - (1 - ε) ^ 2 := sub_pos.2 hq1
  have hgeom : (1 - (1 - ε) ^ 2) * ∑ m ∈ Finset.range N, ((1 - ε) ^ 2) ^ m =
      1 - ((1 - ε) ^ 2) ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hsum_le : ∑ m ∈ Finset.range N, ((1 - ε) ^ 2) ^ m ≤ 1 / (1 - (1 - ε) ^ 2) := by
    rw [le_div_iff₀ hden, mul_comm, hgeom]
    have hp : 0 ≤ ((1 - ε) ^ 2) ^ N := pow_nonneg hq0 N
    linarith
  have hrew : ∑ m ∈ Finset.range N, (c * ε * (1 - ε) ^ m) ^ 2 =
      (c * ε) ^ 2 * ∑ m ∈ Finset.range N, ((1 - ε) ^ 2) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    calc (c * ε * (1 - ε) ^ m) ^ 2
        = (c * ε) ^ 2 * ((1 - ε) ^ m) ^ 2 := by ring
      _ = (c * ε) ^ 2 * ((1 - ε) ^ 2) ^ m := by
          rw [← pow_mul, mul_comm m 2, pow_mul]
  rw [hrew]
  have hden_eq : 1 - (1 - ε) ^ 2 = ε * (2 - ε) := by ring
  calc (c * ε) ^ 2 * ∑ m ∈ Finset.range N, ((1 - ε) ^ 2) ^ m
      ≤ (c * ε) ^ 2 * (1 / (1 - (1 - ε) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = c ^ 2 * ε / (2 - ε) := by
        rw [hden_eq]
        have h2e : 2 - ε ≠ 0 := by linarith
        field_simp
    _ ≤ c ^ 2 * ε / 1 :=
        div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hε.le) zero_lt_one (by linarith)
    _ = c ^ 2 * ε := div_one _

/-- **Catastrophic equilibrium breakdown from an arbitrarily faint near-pole group.**
Suppose a regular base equilibrium `F₀(D)` satisfies `F₀(D) ≥ 0` on `[D₀, 1]` and
`F₀(D) ≥ -L₀ (D₀ - D)` on `(r_j, D₀]`, with `θ κ_min c > 0`. Whenever the vanishing group
`(w_j = c ε, r_j = D₀ - ε)` satisfies `L₀ ε < θ κ_min c` (which holds for arbitrarily small
`w_j = c ε > 0`), the perturbed equilibrium function `F_M(D) = F₀(D) + θ κ(D) w_j / (D - r_j)`
is **strictly positive on the entire domain `(r_j, 1]`**, eliminating ALL equilibrium roots! -/
theorem near_pole_equilibrium_breakdown {F0 κ : ℝ → ℝ} {D0 c ε θ κmin L0 : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (hθ : 0 < θ) (hκmin : 0 < κmin) (hL0 : 0 ≤ L0)
    (hF0_right : ∀ D ∈ Icc D0 1, 0 ≤ F0 D)
    (hF0_left : ∀ D ∈ Ioc (D0 - ε) D0, -L0 * (D0 - D) ≤ F0 D)
    (hκ : ∀ D ∈ Ioc (D0 - ε) 1, κmin ≤ κ D)
    (hbreak : L0 * ε < θ * κmin * c) :
    let wj := c * ε
    let rj := D0 - ε
    ∀ D ∈ Ioc rj 1, 0 < F0 D + θ * κ D * (wj / (D - rj)) := by
  intro wj rj D hD
  have hD_gt : rj < D := hD.1
  have hD_le1 : D ≤ 1 := hD.2
  have hκD : κmin ≤ κ D := hκ D ⟨hD_gt, hD_le1⟩
  have hκD_pos : 0 < κ D := hκmin.trans_le hκD
  rcases le_or_gt D D0 with hle | hgt
  · have hsep : D - rj ≤ ε := by dsimp [rj]; linarith
    have hsep_pos : 0 < D - rj := sub_pos.2 hD_gt
    have hspike : c ≤ wj / (D - rj) := by
      dsimp [wj]
      rw [le_div_iff₀ hsep_pos]
      exact mul_le_mul_of_nonneg_left hsep hc.le
    have hterm : θ * κmin * c ≤ θ * κ D * (wj / (D - rj)) := by
      calc θ * κmin * c ≤ θ * κ D * c :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκD hθ.le) hc.le
        _ ≤ θ * κ D * (wj / (D - rj)) :=
            mul_le_mul_of_nonneg_left hspike (mul_nonneg hθ.le hκD_pos.le)
    have hF0_bd : -(L0 * ε) ≤ F0 D := by
      have h1 := hF0_left D ⟨hD_gt, hle⟩
      have h2 : D0 - D ≤ ε := by dsimp [rj] at hD_gt; linarith
      have h3 : L0 * (D0 - D) ≤ L0 * ε := mul_le_mul_of_nonneg_left h2 hL0
      linarith
    linarith
  · have hF0_nn : 0 ≤ F0 D := hF0_right D ⟨hgt.le, hD_le1⟩
    have hadd_pos : 0 < θ * κ D * (wj / (D - rj)) :=
      mul_pos (mul_pos hθ hκD_pos) (div_pos (mul_pos hc hε) (sub_pos.2 hD_gt))
    linarith

/-- **Fixed-`K` composition collapse (`K + 1 → K`) continuity as `w_j → 0`.**
Adding a group `(w_j, r_j)` with `r_j ∈ [0, r̄]` (`r̄ < 1`) changes every tap `m` by
`κ_j w_j r_j^m` (vanishing uniformly as `w_j → 0`) and changes the Stieltjes transform at
any `D > r_j` by `w_j / (D - r_j)`. -/
theorem vanishing_weight_K_collapse_continuity {K : ℕ}
    (κ w r : Fin K → ℝ) (κj wj rj : ℝ) :
    (∀ m : ℕ, hetKernel (Fin.snoc κ κj) (Fin.snoc w wj) (Fin.snoc r rj) m -
        hetKernel κ w r m = κj * wj * rj ^ m) ∧
    (∀ D : ℝ, stieltjesSum (Fin.snoc w wj) (Fin.snoc r rj) D - stieltjesSum w r D =
        wj / (D - rj)) := by
  constructor
  · intro m
    unfold hetKernel
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]
  · intro D
    unfold stieltjesSum
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- **`O(w_j²)` squared `ℓ²` tap distance under fixed-`K` vanishing-weight degeneracy.**
When two `K`-class populations differ only in group `j`'s memory rate (`r_j` vs `r'_j` in
`[0, r̄]` with `r̄ < 1`) at vanishing weight `w_j` and impact `κ_j`:
(i) The finite-horizon squared `ℓ²` tap distance is bounded by `(κ_j w_j)² / (1 - r̄²) = O(w_j²)`.
(ii) Meanwhile, the Stieltjes difference at `D > max(r_j, r'_j)` is
`w_j (r_j - r'_j) / ((D - r_j)(D - r'_j)) = Θ(w_j)` — parametrically larger than `√KL ~ O(w_j)`
Wait: `KL ~ O(w_j²)` requires `T ~ Ω(1 / w_j²)` samples just to resolve `O(w_j)` Stieltjes shifts! -/
theorem vanishing_weight_tap_l2_bound {K : ℕ}
    (κ w r r' : Fin K → ℝ) (j : Fin K) (rbar : ℝ)
    (hdiff_r : ∀ i, i ≠ j → r' i = r i)
    (hrj : 0 ≤ r j) (hrj_le : r j ≤ rbar)
    (hrj' : 0 ≤ r' j) (hrj'_le : r' j ≤ rbar)
    (hrbar1 : rbar < 1) :
    (∀ m : ℕ, |hetKernel κ w r m - hetKernel κ w r' m| ≤ |κ j * w j| * rbar ^ m) ∧
    (∀ N : ℕ, ∑ m ∈ Finset.range N, (hetKernel κ w r m - hetKernel κ w r' m) ^ 2 ≤
      (κ j * w j) ^ 2 / (1 - rbar ^ 2)) ∧
    (∀ D : ℝ, D - r j ≠ 0 → D - r' j ≠ 0 →
      stieltjesSum w r D - stieltjesSum w r' D =
        w j * (r j - r' j) / ((D - r j) * (D - r' j))) := by
  have hrbar0 : 0 ≤ rbar := hrj.trans hrj_le
  have htap_diff : ∀ m : ℕ,
      hetKernel κ w r m - hetKernel κ w r' m = κ j * w j * (r j ^ m - r' j ^ m) := by
    intro m
    unfold hetKernel
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i, κ i * w i * r i ^ m - κ i * w i * r' i ^ m =
        if i = j then κ j * w j * (r j ^ m - r' j ^ m) else 0 := by
      intro i
      split_ifs with hij
      · subst hij; ring
      · rw [hdiff_r i hij]; ring
    simp [hterm]
  have hpow_bound : ∀ m : ℕ, |r j ^ m - r' j ^ m| ≤ rbar ^ m := by
    intro m
    have h1 : 0 ≤ r j ^ m := pow_nonneg hrj m
    have h2 : r j ^ m ≤ rbar ^ m := pow_le_pow_left₀ hrj hrj_le m
    have h3 : 0 ≤ r' j ^ m := pow_nonneg hrj' m
    have h4 : r' j ^ m ≤ rbar ^ m := pow_le_pow_left₀ hrj' hrj'_le m
    rw [abs_le]
    constructor <;> linarith
  refine ⟨fun m => ?_, fun N => ?_, fun D h1 h2 => ?_⟩
  · rw [htap_diff m, abs_mul]
    exact mul_le_mul_of_nonneg_left (hpow_bound m) (abs_nonneg _)
  · have hq0 : 0 ≤ rbar ^ 2 := sq_nonneg _
    have hq1 : rbar ^ 2 < 1 := by nlinarith
    have hden : 0 < 1 - rbar ^ 2 := sub_pos.2 hq1
    have hgeom : (1 - rbar ^ 2) * ∑ m ∈ Finset.range N, (rbar ^ 2) ^ m = 1 - (rbar ^ 2) ^ N := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    have hsum_le : ∑ m ∈ Finset.range N, (rbar ^ 2) ^ m ≤ 1 / (1 - rbar ^ 2) := by
      rw [le_div_iff₀ hden, mul_comm, hgeom]
      have hp : 0 ≤ (rbar ^ 2) ^ N := pow_nonneg hq0 N
      linarith
    have hterm_sq : ∀ m : ℕ, (hetKernel κ w r m - hetKernel κ w r' m) ^ 2 ≤
        (κ j * w j) ^ 2 * (rbar ^ 2) ^ m := by
      intro m
      have h1 : |hetKernel κ w r m - hetKernel κ w r' m| ≤ |κ j * w j| * rbar ^ m := by
        rw [htap_diff m, abs_mul]
        exact mul_le_mul_of_nonneg_left (hpow_bound m) (abs_nonneg _)
      have hsq : (hetKernel κ w r m - hetKernel κ w r' m) ^ 2 ≤
          (|κ j * w j| * rbar ^ m) ^ 2 := by
        rw [← sq_abs (hetKernel κ w r m - hetKernel κ w r' m)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      calc (hetKernel κ w r m - hetKernel κ w r' m) ^ 2
          ≤ (|κ j * w j| * rbar ^ m) ^ 2 := hsq
        _ = (κ j * w j) ^ 2 * (rbar ^ 2) ^ m := by rw [mul_pow, sq_abs, ← pow_mul, mul_comm m 2, pow_mul]
    calc ∑ m ∈ Finset.range N, (hetKernel κ w r m - hetKernel κ w r' m) ^ 2
        ≤ ∑ m ∈ Finset.range N, (κ j * w j) ^ 2 * (rbar ^ 2) ^ m :=
          Finset.sum_le_sum fun m _ => hterm_sq m
      _ = (κ j * w j) ^ 2 * ∑ m ∈ Finset.range N, (rbar ^ 2) ^ m := by
          rw [← Finset.mul_sum]
      _ ≤ (κ j * w j) ^ 2 * (1 / (1 - rbar ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = (κ j * w j) ^ 2 / (1 - rbar ^ 2) := by ring
  · unfold stieltjesSum
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i, w i / (D - r i) - w i / (D - r' i) =
        if i = j then w j * (r j - r' j) / ((D - r j) * (D - r' j)) else 0 := by
      intro i
      split_ifs with hij
      · subst hij; field_simp; ring
      · rw [hdiff_r i hij]; ring
    simp [hterm]

end Priority5

end Paper1Revision99
