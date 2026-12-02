import CurrentProofs.Paper1EquilibriumAndMinimalityClosure
import CurrentProofs.Paper1EquilibriumExtras
import CurrentProofs.Paper1TaggedRates
import CurrentProofs.Paper1TaggedIV
import CurrentProofs.CeilingSuitePaper1
import PublicationRevision13

namespace Paper1Revision55c

open Finset CurrentMM MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- A positive-impact equilibrium of Theorem S-thm:inventory with positive weights and `D > max r_i`:
`D = 1 - κ S_M(D)`, `κ (D - ā) = A V D`, `V = σ_F² + κ² σ_ξ²/D²`. -/
structure PosEq (K : ℕ) where
  A : ℝ
  sF2 : ℝ
  sX2 : ℝ
  ab : ℝ
  κ : ℝ
  D : ℝ
  V : ℝ
  w : Fin K → ℝ
  r : Fin K → ℝ
  hA : 0 < A
  hsF2 : 0 < sF2
  hsX2 : 0 < sX2
  hab0 : 0 ≤ ab
  hab1 : ab < 1
  hκ : 0 < κ
  hw : ∀ i, 0 < w i
  hr0 : ∀ i, 0 ≤ r i
  hr1 : ∀ i, r i < 1
  hDr : ∀ i, r i < D
  hcoh : D = 1 - κ * ∑ i, w i / (D - r i)
  hdeal : κ * (D - ab) = A * V * D
  hV : V = sF2 + κ ^ 2 * sX2 / D ^ 2

namespace PosEq

variable {K : ℕ} (P : PosEq K)

theorem D_pos : 0 < P.D := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    have h := P.hcoh
    simp at h
    rw [h]; norm_num
  · exact lt_of_le_of_lt (P.hr0 ⟨0, hK⟩) (P.hDr ⟨0, hK⟩)

theorem V_pos : 0 < P.V := by
  rw [P.hV]; have := P.hsF2; have := P.hsX2; positivity

theorem D_gt_ab : P.ab < P.D := by
  have h1 : 0 < P.A * P.V * P.D := mul_pos (mul_pos P.hA P.V_pos) P.D_pos
  rw [← P.hdeal] at h1
  have := pos_of_mul_pos_right h1 P.hκ.le
  linarith

theorem D_le_one : P.D ≤ 1 := by
  have h := P.hcoh
  have hs : 0 ≤ ∑ i, P.w i / (P.D - P.r i) :=
    sum_nonneg fun i _ => div_nonneg (P.hw i).le (sub_pos.mpr (P.hDr i)).le
  have := mul_nonneg P.hκ.le hs
  linarith

/-- `β_i = κ/(D - r_i)`. -/
noncomputable def β (i : Fin K) : ℝ := P.κ / (P.D - P.r i)

/-- Effective persistence `a* = ā/D`. -/
noncomputable def astar : ℝ := P.ab / P.D
/-- Effective impact `κ* = κ/D`. -/
noncomputable def kstar : ℝ := P.κ / P.D
/-- Effective weights `w̃_i = (D - ā) w_i/(D - r_i)`. -/
noncomputable def wt (i : Fin K) : ℝ := (P.D - P.ab) * P.w i / (P.D - P.r i)

theorem β_mul (i : Fin K) : P.β i * (P.D - P.r i) = P.κ := by
  unfold β; field_simp [(sub_pos.mpr (P.hDr i)).ne']

theorem D_eq_beta : P.D = 1 - ∑ i, P.β i * P.w i := by
  have h := P.hcoh
  have : ∑ i, P.β i * P.w i = P.κ * ∑ i, P.w i / (P.D - P.r i) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by unfold β; ring
  rw [this]; exact h

theorem astar_nonneg : 0 ≤ P.astar := div_nonneg P.hab0 P.D_pos.le
theorem astar_lt_one : P.astar < 1 := by
  unfold astar; rw [div_lt_one P.D_pos]; exact P.D_gt_ab
theorem kstar_pos : 0 < P.kstar := div_pos P.hκ P.D_pos
theorem wt_pos (i : Fin K) : 0 < P.wt i :=
  div_pos (mul_pos (sub_pos.mpr P.D_gt_ab) (P.hw i)) (sub_pos.mpr (P.hDr i))

/-- The closed-loop stability inequality at the effective parameters. -/
theorem effective_stable : P.astar + P.kstar * ∑ i, P.wt i / (1 - P.r i) < 1 := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp; exact P.astar_lt_one
  have hD1 : P.D < 1 := by
    have h := P.hcoh
    have hs : 0 < ∑ i, P.w i / (P.D - P.r i) :=
      sum_pos (fun i _ => div_pos (P.hw i) (sub_pos.mpr (P.hDr i))) ⟨⟨0, hK⟩, mem_univ _⟩
    have := mul_pos P.hκ hs
    linarith
  have hst := p1_eq_stability_K P.κ P.D P.r (fun i => P.w i / (P.D - P.r i)) P.hκ hD1 P.hDr
    (fun i => div_pos (P.hw i) (sub_pos.mpr (P.hDr i))) (by linarith [P.hcoh])
  have hiff := (p1_eq_effective_stability_iff P.κ P.D P.ab P.r (fun i => P.w i / (P.D - P.r i)) P.D_pos
    P.D_gt_ab (fun i => (sub_pos.mpr (P.hr1 i)).ne')).mpr hst
  have e : ∑ i, (P.D - P.ab) * (P.w i / (P.D - P.r i)) / (1 - P.r i) = ∑ i, P.wt i / (1 - P.r i) :=
    sum_congr rfl fun i _ => by unfold wt; ring
  unfold astar kstar
  rw [← e]; exact hiff

end PosEq

/-- An equilibrium path from an initial inventory `Hs 0 = H_{-1}` and initial flows `u · 0`:
`Hs (t+1) = H_t = ā H_{t-1} - Σ_i u_{i,t} - ξ_t`, `D x_t = -κ H_t + Σ_i β_i r_i u_{i,t}`,
`u_{i,t+1} = r_i u_{i,t} + w_i x_t`. -/
def IsEqPath {K : ℕ} (P : PosEq K) (ξ Hs x : ℕ → ℝ) (u : Fin K → ℕ → ℝ) : Prop :=
  ∀ t, Hs (t + 1) = P.ab * Hs t - ∑ i, u i t - ξ t ∧
    P.D * x t = -P.κ * Hs (t + 1) + ∑ i, P.β i * P.r i * u i t ∧
    ∀ i, u i (t + 1) = P.r i * u i t + P.w i * x t

/-- The equilibrium state `(H_{t-1}, u_{·,t})`, by recursion from an initial state and the shocks. -/
noncomputable def eqState {K : ℕ} (P : PosEq K) (ξ : ℕ → ℝ) (H0 : ℝ) (u0 : Fin K → ℝ) :
    ℕ → ℝ × (Fin K → ℝ)
  | 0 => (H0, u0)
  | t + 1 =>
    ((P.ab * (eqState P ξ H0 u0 t).1 - ∑ i, (eqState P ξ H0 u0 t).2 i - ξ t),
      fun i => P.r i * (eqState P ξ H0 u0 t).2 i + P.w i *
        ((-P.κ * (P.ab * (eqState P ξ H0 u0 t).1 - ∑ j, (eqState P ξ H0 u0 t).2 j - ξ t) +
          ∑ j, P.β j * P.r j * (eqState P ξ H0 u0 t).2 j) / P.D))

/-- Equilibrium paths exist from every initial state and every shock sequence. -/
theorem eqPath_exists {K : ℕ} (P : PosEq K) (ξ : ℕ → ℝ) (H0 : ℝ) (u0 : Fin K → ℝ) :
    IsEqPath P ξ (fun t => (eqState P ξ H0 u0 t).1)
      (fun t => (-P.κ * (eqState P ξ H0 u0 (t + 1)).1 + ∑ i, P.β i * P.r i * (eqState P ξ H0 u0 t).2 i) / P.D)
      (fun i t => (eqState P ξ H0 u0 t).2 i) := by
  intro t
  refine ⟨rfl, ?_, fun i => rfl⟩
  have hD := P.D_pos.ne'
  field_simp

/-- One step of the reduced form along an equilibrium path (Theorem S-thm:eqreduced(i)). -/
theorem eqPath_reduced {K : ℕ} (P : PosEq K) {ξ Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P ξ Hs x u) (t : ℕ) :
    x (t + 1) = P.astar * x t +
      P.kstar * (ξ (t + 1) + ∑ i, (P.D - P.ab) / (P.D - P.r i) * u i (t + 1)) := by
  obtain ⟨hH, hx, hu⟩ := hp t
  obtain ⟨hH', hx', _⟩ := hp (t + 1)
  have hlaw := p1_inventory_price_law P.κ P.D P.w P.r P.β (fun i => u i t) (Hs (t + 1)) (x t)
    P.D_eq_beta hx
  have hxprev : x t = -P.κ * Hs (t + 1) + ∑ i, P.β i * u i (t + 1) := by
    rw [hlaw]; congr 1; exact sum_congr rfl fun i _ => by rw [hu i]
  have hxn : P.D * x (t + 1) = -P.κ * (P.ab * Hs (t + 1) - ∑ i, u i (t + 1) - ξ (t + 1)) +
      ∑ i, P.β i * P.r i * u i (t + 1) := by rw [hx', hH']
  exact p1_eq_reduced_form P.ab P.κ P.D (Hs (t + 1)) (ξ (t + 1)) (x t) (x (t + 1)) P.r P.β
    (fun i => u i (t + 1)) P.D_pos.ne' (fun i => (sub_pos.mpr (P.hDr i)).ne') P.β_mul hxprev hxn

/-- The scaled flows `ũ_i = (D - ā)/(D - r_i) u_i` follow the cohort recursion with weights `w̃_i`. -/
theorem eqPath_scaled {K : ℕ} (P : PosEq K) {ξ Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P ξ Hs x u) (i : Fin K) (t : ℕ) :
    (P.D - P.ab) / (P.D - P.r i) * u i (t + 1) =
      P.r i * ((P.D - P.ab) / (P.D - P.r i) * u i t) + P.wt i * x t := by
  rw [(hp t).2.2 i]
  have := p1_eq_scaled_cohort P.ab P.D (P.r i) (P.w i) (u i t) (x t)
  rw [this]; unfold PosEq.wt; ring

/-- The effective economy of the cohort model: rates `η_i = 1 - r_i`, activities `q̃_i = w̃_i/η_i`. -/
noncomputable def effRate {K : ℕ} (P : PosEq K) (i : Fin K) : ℝ := 1 - P.r i
noncomputable def effQ {K : ℕ} (P : PosEq K) (i : Fin K) : ℝ := P.wt i / (1 - P.r i)

/-- **The reset experiment in equilibrium.** From the reset state with a unit flow shock at date `0`, the
equilibrium price response is the effective closed loop's impulse response, and each group's TRUE flow is
`(w_i/η_i)` times the effective memory state. -/
theorem eqPath_reset {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0) :
    ∀ t, x t = actualCohortImpulse P.astar P.kstar (effQ P) (effRate P) t ∧
      ∀ i, u i (t + 1) = P.w i / (1 - P.r i) *
        cohortImpulseMemory P.astar P.kstar (effQ P) (effRate P) i t := by
  have hη : ∀ i, 1 - P.r i ≠ 0 := fun i => (sub_pos.mpr (P.hr1 i)).ne'
  intro t
  induction t with
  | zero =>
    obtain ⟨hH, hx, hu⟩ := hp 0
    have hH1 : Hs (0 + 1) = -1 := by rw [hH, hH0]; simp [hu0]
    rw [hH1] at hx
    simp only [hu0, mul_zero, sum_const_zero, add_zero] at hx
    have hx0 : x 0 = P.kstar := by
      unfold PosEq.kstar; rw [eq_div_iff P.D_pos.ne']; linarith
    refine ⟨by rw [hx0, p1_impulse_zero], fun i => ?_⟩
    rw [hu i, hu0 i, hx0, p1_impulse_memory_zero]
    unfold effRate; field_simp [hη i]; ring
  | succ t ih =>
    obtain ⟨ihx, ihu⟩ := ih
    have hred := eqPath_reduced P hp t
    have h0 : (if t + 1 = 0 then (1 : ℝ) else 0) = 0 := by simp
    rw [h0, zero_add] at hred
    have hx1 : x (t + 1) = actualCohortImpulse P.astar P.kstar (effQ P) (effRate P) (t + 1) := by
      rw [hred, p1_impulse_price_step, ← ihx]
      congr 2
      exact sum_congr rfl fun i _ => by
        rw [ihu i]; unfold effQ PosEq.wt; field_simp [hη i, (sub_pos.mpr (P.hDr i)).ne']
    refine ⟨hx1, fun i => ?_⟩
    rw [(hp (t + 1)).2.2 i, ihu i, hx1, p1_impulse_memory_step]
    unfold effRate; field_simp [hη i]; ring

/-- First two tagged flows and the first price of the equilibrium reset experiment. -/
theorem eqPath_reset_taps {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0) :
    x 0 = P.kstar ∧ (∀ i, u i 1 = P.w i * P.kstar) ∧
    (∀ i, u i 2 = P.w i * (P.r i * P.kstar + x 1)) ∧
    x 1 = P.astar * P.kstar + P.kstar ^ 2 * ∑ i, P.wt i := by
  have hη : ∀ i, 1 - P.r i ≠ 0 := fun i => (sub_pos.mpr (P.hr1 i)).ne'
  obtain ⟨hx0, hu1⟩ := eqPath_reset P hp hH0 hu0 0
  rw [p1_impulse_zero] at hx0
  have hu1' : ∀ i, u i 1 = P.w i * P.kstar := fun i => by
    rw [hu1 i, p1_impulse_memory_zero]; unfold effRate; field_simp [hη i]
  refine ⟨hx0, hu1', fun i => ?_, ?_⟩
  · rw [(hp 1).2.2 i, hu1' i]; ring
  · have hred := eqPath_reduced P hp 0
    have h0 : (if 0 + 1 = 0 then (1 : ℝ) else 0) = 0 := by simp
    simp only [h0, zero_add] at hred
    rw [hred, hx0]
    congr 1
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hu1' i]; unfold PosEq.wt; ring

/-- **Tagged weight recovery in equilibrium (true weights).** `N` reset experiments record each group's first
flow with `N(0, v)` noise; the estimator `mean/κ*` misses some TRUE weight `w_i` by `ε` or more with probability
at most `K v/(N κ*² ε²)`, whatever the memory rates and their spacing. -/
theorem eq_tagged_weight_recovery {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0)
    (N : ℕ) (hN : 0 < N) (v : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    (Measure.pi fun i : Fin K => Measure.pi fun _ : Fin N => gaussianReal (u i 1) v)
      (⋃ i : Fin K, {X : Fin K → Fin N → ℝ | ε ≤ |(∑ e, X i e) / N / P.kstar - P.w i|}) ≤
      K * ENNReal.ofReal (v / (N * P.kstar ^ 2 * ε ^ 2)) := by
  obtain ⟨_, hu1, _, _⟩ := eqPath_reset_taps P hp hH0 hu0
  set μ := Measure.pi fun i : Fin K => Measure.pi fun _ : Fin N => gaussianReal (u i 1) v
  refine le_trans (measure_iUnion_fintype_le μ _) ?_
  have hi : ∀ i : Fin K, μ {X : Fin K → Fin N → ℝ | ε ≤ |(∑ e, X i e) / N / P.kstar - P.w i|} ≤
      ENNReal.ofReal (v / (N * P.kstar ^ 2 * ε ^ 2)) := by
    intro i
    have hmeas : MeasurableSet {y : Fin N → ℝ | ε ≤ |(∑ e, y e) / N / P.kstar - P.w i|} :=
      measurableSet_le measurable_const (by fun_prop)
    have hpre : {X : Fin K → Fin N → ℝ | ε ≤ |(∑ e, X i e) / N / P.kstar - P.w i|} =
        (fun X : Fin K → Fin N → ℝ => X i) ⁻¹' {y | ε ≤ |(∑ e, y e) / N / P.kstar - P.w i|} := rfl
    rw [hpre, (measurePreserving_eval _ i).measure_preimage hmeas.nullMeasurableSet, hu1 i]
    exact p1_tagged_weight_recovery N hN (P.w i) P.kstar P.kstar_pos.ne' v ε hε
  calc ∑ i : Fin K, μ {X : Fin K → Fin N → ℝ | ε ≤ |(∑ e, X i e) / N / P.kstar - P.w i|}
      ≤ ∑ _i : Fin K, ENNReal.ofReal (v / (N * P.kstar ^ 2 * ε ^ 2)) := sum_le_sum (fun i _ => hi i)
    _ = K * ENNReal.ofReal (v / (N * P.kstar ^ 2 * ε ^ 2)) := by simp

/-- **Tagged rate recovery in equilibrium (true rates).** -/
theorem eq_tagged_rate_recovery {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0)
    (N : ℕ) (hN : 0 < N) (i : Fin K) (ωmin ωmax B : ℝ) (hωmin : 0 < ωmin)
    (hw1 : ωmin ≤ P.w i) (hw2 : P.w i ≤ ωmax) (hB : |x 1| ≤ B) (v : ℝ≥0) (e : ℝ) (he0 : 0 < e)
    (he : e ≤ ωmin * |P.kstar| / 2) :
    (Measure.pi fun j : Fin 3 => Measure.pi fun _ : Fin N => gaussianReal (![u i 1, u i 2, x 1] j) v)
      {X | ((2 * (ωmax * |P.kstar| + ωmax * (|P.kstar| + B)) / (ωmin ^ 2 * |P.kstar|) + 1) / |P.kstar|) * e <
        |((∑ n, X 1 n) / N * P.kstar / ((∑ n, X 0 n) / N) - (∑ n, X 2 n) / N) / P.kstar - P.r i|} ≤
      3 * ENNReal.ofReal (v / (N * e ^ 2)) := by
  obtain ⟨_, hu1, hu2, _⟩ := eqPath_reset_taps P hp hH0 hu0
  have hr : |P.r i| ≤ 1 := by rw [abs_of_nonneg (P.hr0 i)]; exact (P.hr1 i).le
  set m : Fin 3 → ℝ := ![u i 1, u i 2, x 1] with hm
  set μ := Measure.pi fun j : Fin 3 => Measure.pi fun _ : Fin N => gaussianReal (m j) v
  have hsub : {X : Fin 3 → Fin N → ℝ |
        ((2 * (ωmax * |P.kstar| + ωmax * (|P.kstar| + B)) / (ωmin ^ 2 * |P.kstar|) + 1) / |P.kstar|) * e <
        |((∑ n, X 1 n) / N * P.kstar / ((∑ n, X 0 n) / N) - (∑ n, X 2 n) / N) / P.kstar - P.r i|} ⊆
      ⋃ j : Fin 3, {X | e ≤ |(∑ n, X j n) / N - m j|} := by
    intro X hX
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have h0 := hnot 0; have h1 := hnot 1; have h2 := hnot 2
    simp only [hm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
    rw [hu1 i] at h0
    rw [hu2 i] at h1
    have := p1_tagged_rate_perturb (P.w i) P.kstar (P.r i) (x 1) ωmin ωmax B e _ _ _ P.kstar_pos.ne' hωmin
      hw1 hw2 hr hB he0.le he h0.le h1.le h2.le
    exact absurd this (not_le.mpr hX)
  refine le_trans (measure_mono hsub) (le_trans (measure_iUnion_fintype_le μ _) ?_)
  have hj : ∀ j : Fin 3, μ {X : Fin 3 → Fin N → ℝ | e ≤ |(∑ n, X j n) / N - m j|} ≤
      ENNReal.ofReal (v / (N * e ^ 2)) := by
    intro j
    have hmeas : MeasurableSet {y : Fin N → ℝ | e ≤ |(∑ n, y n) / N - m j|} :=
      measurableSet_le measurable_const (by fun_prop)
    have hpre : {X : Fin 3 → Fin N → ℝ | e ≤ |(∑ n, X j n) / N - m j|} =
        (fun X : Fin 3 → Fin N → ℝ => X j) ⁻¹' {y | e ≤ |(∑ n, y n) / N - m j|} := rfl
    rw [hpre, (measurePreserving_eval _ j).measure_preimage hmeas.nullMeasurableSet]
    exact p1_tagged_mean_chebyshev N hN (m j) v e he0
  calc ∑ j : Fin 3, μ {X : Fin 3 → Fin N → ℝ | e ≤ |(∑ n, X j n) / N - m j|}
      ≤ ∑ _j : Fin 3, ENNReal.ofReal (v / (N * e ^ 2)) := sum_le_sum (fun j _ => hj j)
    _ = 3 * ENNReal.ofReal (v / (N * e ^ 2)) := by simp


/-! ## Satisfiability of `PosEq` -/

/-- **`PosEq` is satisfiable for every number of groups and every rate vector.** Given rates `r_i ∈ [0, 1)` and
any `D` with `max r_i < D < 1`, there is a positive-impact inventory equilibrium with exactly these rates and this
`D` (take `κ = 1`, `ā = 0`, `w_i = (1 - D)(D - r_i)/K`, `σ_F² = σ_ξ² = 1`, `A = 1/V`). -/
theorem PosEq.exists_of_rates {K : ℕ} (hK : 0 < K) (r : Fin K → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1)
    (D : ℝ) (hDr : ∀ i, r i < D) (hD1 : D < 1) : ∃ P : PosEq K, P.r = r ∧ P.D = D := by
  have hD0 : 0 < D := lt_of_le_of_lt (hr0 ⟨0, hK⟩) (hDr ⟨0, hK⟩)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hVpos : (0 : ℝ) < 1 + 1 ^ 2 * 1 / D ^ 2 := by positivity
  refine ⟨{ A := 1 / (1 + 1 ^ 2 * 1 / D ^ 2), sF2 := 1, sX2 := 1, ab := 0, κ := 1, D := D,
            V := 1 + 1 ^ 2 * 1 / D ^ 2, w := fun i => (1 - D) * (D - r i) / K, r := r,
            hA := by positivity, hsF2 := one_pos, hsX2 := one_pos, hab0 := le_refl _, hab1 := one_pos,
            hκ := one_pos,
            hw := fun i => div_pos (mul_pos (by linarith) (sub_pos.mpr (hDr i))) hKr,
            hr0 := hr0, hr1 := hr1, hDr := hDr, hcoh := ?_, hdeal := ?_, hV := rfl }, rfl, rfl⟩
  · have hterm : ∀ i : Fin K, (1 - D) * (D - r i) / K / (D - r i) = (1 - D) / K := fun i => by
      have := (sub_pos.mpr (hDr i)).ne'
      field_simp
    rw [sum_congr rfl fun i _ => hterm i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  · field_simp
    simp

/-! ## Corollary S8.2(i): the hypotheses of `prop:tagged` hold in equilibrium -/

/-- **Corollary S8.2(i), algebraic reduction.** Along every equilibrium path of a positive-impact inventory
equilibrium: each group's flow obeys `u_{i,t+1} = r_i u_{i,t} + w_i x_t` with its TRUE weight; the price is the
closed loop `x_{t+1} = a* x_t + κ* (ξ_{t+1} + Σ_i ũ_{i,t+1})`, `ũ_{i,t+1} = r_i ũ_{i,t} + w̃_i x_t`, with
`0 ≤ a* < 1`, `κ* > 0`, positive effective weights `w̃_i`, and it is stable, `a* + κ* Σ_i w̃_i/(1 - r_i) < 1`;
and the Lean version of Proposition `prop:tagged` (`CurrentMM.p1_prop_tagged_flow_removes_barrier`) applies to
every group at every date, with regressor variance `κ*² σ_ξ²` (the innovation variance of the price). -/
theorem cor_eqdisclosure_i {K : ℕ} (P : PosEq K) {ξ Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P ξ Hs x u) (sigma_f : ℝ) (hσ : 0 < sigma_f) :
    (∀ i t, u i (t + 1) = P.r i * u i t + P.w i * x t) ∧ (∀ i, 0 < P.w i) ∧
    (∀ t, x (t + 1) = P.astar * x t +
      P.kstar * (ξ (t + 1) + ∑ i, (P.D - P.ab) / (P.D - P.r i) * u i (t + 1))) ∧
    (∀ i t, (P.D - P.ab) / (P.D - P.r i) * u i (t + 1) =
      P.r i * ((P.D - P.ab) / (P.D - P.r i) * u i t) + P.wt i * x t) ∧
    0 ≤ P.astar ∧ P.astar < 1 ∧ 0 < P.kstar ∧ (∀ i, 0 < P.wt i) ∧
    P.astar + P.kstar * ∑ i, P.wt i / (1 - P.r i) < 1 ∧
    (∀ i t, u i (t + 1) - P.r i * u i t = P.w i * x t ∧ 0 < P.kstar ^ 2 * P.sX2 / sigma_f ^ 2) := by
  refine ⟨fun i t => (hp t).2.2 i, P.hw, eqPath_reduced P hp, fun i t => eqPath_scaled P hp i t,
    P.astar_nonneg, P.astar_lt_one, P.kstar_pos, P.wt_pos, P.effective_stable, fun i t => ?_⟩
  have h := p1_prop_tagged_flow_removes_barrier (P.r i) (P.w i) (x t) (u i t) sigma_f
    (P.kstar ^ 2 * P.sX2) hσ (mul_pos (pow_pos P.kstar_pos 2) P.hsX2)
  rw [(hp t).2.2 i]
  exact h

/-- **Exact tagged inversion in equilibrium** (`PublicationRevision13.tagged_inversion`): the first two tagged
flows of the reset experiment and the first two prices determine the TRUE weight and rate of each group. -/
theorem eq_tagged_inversion {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0)
    (i : Fin K) :
    P.w i = u i 1 / x 0 ∧ P.r i = (u i 2 / P.w i - x 1) / x 0 := by
  obtain ⟨hx0, hu1, hu2, _⟩ := eqPath_reset_taps P hp hH0 hu0
  rw [hx0]
  exact PublicationRevision13.tagged_inversion (P.w i) (P.r i) P.kstar (x 1) (u i 1) (u i 2)
    P.kstar_pos.ne' (P.hw i).ne' (hu1 i) (by rw [hu2 i]; ring)

/-! ## Corollary S8.2(ii): true and effective weights, sample sizes, and the factors -/

/-- True and effective weights are comparable: `w̃_i = (D - ā)/(D - r_i) · w_i`, with
`(D - ā) w_i ≤ w̃_i ≤ (D - ā)/g · w_i` whenever `D - r_i ≥ g > 0`. So on a class where `D - ā` and the gaps
`D - r_i` lie in compact positive intervals, true weights lie in a compact positive interval iff effective
weights do. -/
theorem wt_comparable {K : ℕ} (P : PosEq K) (i : Fin K) (g : ℝ) (hg : 0 < g) (hgi : g ≤ P.D - P.r i) :
    P.wt i = (P.D - P.ab) / (P.D - P.r i) * P.w i ∧
    (P.D - P.ab) * P.w i ≤ P.wt i ∧ P.wt i ≤ (P.D - P.ab) / g * P.w i := by
  have hpos : 0 < P.D - P.r i := sub_pos.mpr (P.hDr i)
  have hle1 : P.D - P.r i ≤ 1 := by linarith [P.D_le_one, P.hr0 i]
  have hnum : 0 ≤ (P.D - P.ab) * P.w i := mul_nonneg (sub_pos.mpr P.D_gt_ab).le (P.hw i).le
  refine ⟨by unfold PosEq.wt; ring, ?_, ?_⟩
  · unfold PosEq.wt
    rw [le_div_iff₀ hpos]
    nlinarith
  · unfold PosEq.wt
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left hnum hg hgi

/-- **Tagged sample size for the true weights, free of the spacing.** If `N ≥ K v/(κ*² ε² β)` reset experiments
are run, all `K` true weights are recovered within `ε` except with probability at most `β`. -/
theorem eq_tagged_weight_sample_size {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0)
    (N : ℕ) (hN : 0 < N) (v : ℝ≥0) (ε β : ℝ) (hε : 0 < ε)
    (hsize : K * (v : ℝ) ≤ N * P.kstar ^ 2 * ε ^ 2 * β) :
    (Measure.pi fun i : Fin K => Measure.pi fun _ : Fin N => gaussianReal (u i 1) v)
      (⋃ i : Fin K, {X : Fin K → Fin N → ℝ | ε ≤ |(∑ e, X i e) / N / P.kstar - P.w i|}) ≤
      ENNReal.ofReal β := by
  refine le_trans (eq_tagged_weight_recovery P hp hH0 hu0 N hN v ε hε) ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hden : 0 < N * P.kstar ^ 2 * ε ^ 2 := by have := P.kstar_pos; positivity
  rw [← ENNReal.ofReal_natCast K, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc, div_le_iff₀ hden]
  linarith

/-- **Tagged sample size for a true rate.** If `N ≥ 3 v/(e² β)` reset experiments are run, the rate of group `i`
is recovered within `L·e` except with probability at most `β`, where `L` depends only on `κ*`, the weight
interval and a bound on `|x_1|`. Taking `e` proportional to `Δη` gives `N` of order `(Δη)^{-2}`. -/
theorem eq_tagged_rate_sample_size {K : ℕ} (P : PosEq K) {Hs x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}
    (hp : IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u) (hH0 : Hs 0 = 0) (hu0 : ∀ i, u i 0 = 0)
    (N : ℕ) (hN : 0 < N) (i : Fin K) (ωmin ωmax B : ℝ) (hωmin : 0 < ωmin)
    (hw1 : ωmin ≤ P.w i) (hw2 : P.w i ≤ ωmax) (hB : |x 1| ≤ B) (v : ℝ≥0) (e β : ℝ) (he0 : 0 < e)
    (he : e ≤ ωmin * |P.kstar| / 2) (hsize : 3 * (v : ℝ) ≤ N * e ^ 2 * β) :
    (Measure.pi fun j : Fin 3 => Measure.pi fun _ : Fin N => gaussianReal (![u i 1, u i 2, x 1] j) v)
      {X | ((2 * (ωmax * |P.kstar| + ωmax * (|P.kstar| + B)) / (ωmin ^ 2 * |P.kstar|) + 1) / |P.kstar|) * e <
        |((∑ n, X 1 n) / N * P.kstar / ((∑ n, X 0 n) / N) - (∑ n, X 2 n) / N) / P.kstar - P.r i|} ≤
      ENNReal.ofReal β := by
  refine le_trans (eq_tagged_rate_recovery P hp hH0 hu0 N hN i ωmin ωmax B hωmin hw1 hw2 hB v e he0 he) ?_
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hden : 0 < N * e ^ 2 := by positivity
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
  rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_div_assoc, div_le_iff₀ hden]
  linarith

/-- **The factors of Corollary S8.2(ii).** If the price-only experiment needs `N_p ≥ c (Δη)^{-(4K-2)}` experiments
and tagging needs `N_t ≤ C` for the weights, then `N_p/N_t ≥ (c/C) (Δη)^{-(4K-2)}`; if tagging needs
`N_t ≤ C (Δη)^{-2}` for the rates, then `N_p/N_t ≥ (c/C) (Δη)^{-(4K-4)}`. -/
theorem eq_disclosure_factors (K : ℕ) (hK : 1 ≤ K) (Δ c C Np : ℝ) (hΔ : 0 < Δ) (hc : 0 < c) (hC : 0 < C)
    (hNp : c / Δ ^ (4 * K - 2) ≤ Np) :
    (∀ Nt : ℝ, 0 < Nt → Nt ≤ C → c / C / Δ ^ (4 * K - 2) ≤ Np / Nt) ∧
    (∀ Nt : ℝ, 0 < Nt → Nt ≤ C / Δ ^ 2 → c / C / Δ ^ (4 * K - 4) ≤ Np / Nt) := by
  have hpow : Δ ^ (4 * K - 2) = Δ ^ (4 * K - 4) * Δ ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hp2 : 0 < Δ ^ (4 * K - 2) := pow_pos hΔ _
  have hp4 : 0 < Δ ^ (4 * K - 4) := pow_pos hΔ _
  have hNp0 : 0 < Np := lt_of_lt_of_le (by positivity) hNp
  constructor
  · intro Nt hNt hle
    calc c / C / Δ ^ (4 * K - 2) = c / Δ ^ (4 * K - 2) / C := by ring
      _ ≤ Np / C := div_le_div_of_nonneg_right hNp hC.le
      _ ≤ Np / Nt := div_le_div_of_nonneg_left hNp0.le hNt hle
  · intro Nt hNt hle
    calc c / C / Δ ^ (4 * K - 4) = c / Δ ^ (4 * K - 2) / (C / Δ ^ 2) := by
          rw [hpow]; field_simp
      _ ≤ Np / (C / Δ ^ 2) := div_le_div_of_nonneg_right hNp (by positivity)
      _ ≤ Np / Nt := div_le_div_of_nonneg_left hNp0.le hNt hle

/-- The Lean version of Theorem `thm:discvalue` (`CurrentMM.p1_thm_discvalue_ratio`), instantiated at the
equilibrium orders: its hypotheses are positivity of the two noise scales and of the spacing, and with
`D_pow = (Δη)^{4K-4}` its two ratios are `(σ/σ_f)² (Δη)^{-(4K-2)}` (weights) and `(σ/σ_f)² (Δη)^{-(4K-4)}`
(rates). -/
theorem eq_discvalue_ratio (K : ℕ) (hK : 1 ≤ K) (sigma sigma_f Δ : ℝ) (hσ : 0 < sigma) (hσf : 0 < sigma_f)
    (hΔ : 0 < Δ) :
    sigma ^ 2 * Δ ^ 2 / (sigma_f ^ 2 * (Δ ^ 2 * Δ ^ (4 * K - 4) * Δ ^ 2)) =
      (sigma / sigma_f) ^ 2 / Δ ^ (4 * K - 2) ∧
    sigma ^ 2 * Δ ^ 2 / (sigma_f ^ 2 * (Δ ^ 2 * Δ ^ (4 * K - 4))) = (sigma / sigma_f) ^ 2 / Δ ^ (4 * K - 4) := by
  have hpow : Δ ^ (4 * K - 2) = Δ ^ (4 * K - 4) * Δ ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h := p1_thm_discvalue_ratio sigma sigma_f Δ (Δ ^ (4 * K - 4)) hσ hσf hΔ (pow_pos hΔ _)
  rw [hpow]
  exact h


/-! ## Corollary S8.2(ii) on the machine-checked hard pair: both sides inside one pair of equilibria -/

/-- **Corollary S8.2(ii), price-only side and tagged side on the same pair of equilibria.** For the hard pair of
`CurrentMM.p1_eqreduced_minimax_lower_bound_uniform` (two `K = L + 1`-group economies on the rates
`c + d·(grid nodes)` with matched effective moments), with `d ≤ c` so that all rates are nonnegative: both
economies are positive-impact inventory equilibria (`PosEq`) with the SAME primitives `(A, σ_F², σ_ξ², ā)` and
the same `(κ, D)`; their effective parameters are the reduced-form ones (`a* = as`, `κ* = ks`,
`w̃_i = q̃_i η_i`), so the price-only reset record of each equilibrium is the record of the lower bound; and any
price-only test with error probabilities `α₀ + β₀ < 1` needs
`N ≥ 4 v (1 - α₀ - β₀)² / C² · d^{-(4K-2)}` experiments. The tagged side for the same two equilibria is
`eq_tagged_weight_sample_size` and `eq_tagged_rate_sample_size` applied to `P` and `P'`. -/
theorem cor_eqdisclosure_ii_pair
    (L : ℕ) (as ks c d W s sF2 sX2 : ℝ) (N T : ℕ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (variance : NNReal) (hv : variance ≠ 0)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hd : 0 < d) (hdc : d ≤ c) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L)) :
    ∃ P P' : PosEq (L + 1),
      P.A = P'.A ∧ P.sF2 = P'.sF2 ∧ P.sX2 = P'.sX2 ∧ P.ab = P'.ab ∧ P.κ = P'.κ ∧ P.D = P'.D ∧
      (∀ i, P.r i = 1 - rate i) ∧ (∀ i, P'.r i = 1 - rate' i) ∧
      P.astar = as ∧ P.kstar = ks ∧ P'.astar = as ∧ P'.kstar = ks ∧
      (∀ i, P.wt i = qtilde i * rate i) ∧ (∀ i, P'.wt i = qtilde' i * rate' i) ∧
      (∀ (α₀ β₀ : ℝ), α₀ + β₀ < 1 →
        ∀ (Ev : Set (ObservationRecord (N * T))), MeasurableSet Ev →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse as ks qtilde rate))
            variance).real Ev ≤ α₀ →
          (gaussianRecordLaw (N * T) (p1RepeatedMean N T (actualCohortImpulse as ks qtilde' rate'))
            variance).real Evᶜ ≤ β₀ →
          4 * (variance : ℝ) * (1 - α₀ - β₀) ^ 2 /
              (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 /
              d ^ (4 * (L + 1) - 2) ≤ N) := by
  have hc : 0 ≤ c := le_trans hd.le hdc
  obtain ⟨hD, hDr, hDr', hw, hw', hcoh, hcoh', hdeal, hLB⟩ :=
    p1_eqreduced_minimax_lower_bound_uniform L as ks c d W s sF2 sX2 N T qtilde rate qtilde' rate'
      variance hv has0 has1 hks hsF2 hsX2 hc hd hcd hW hs hs1 hr hr' hq hq'
  have h1as : 0 < 1 - as := sub_pos.mpr has1
  have hD1 : 1 - ks * W / (1 - as) < 1 := by
    have : 0 < ks * W / (1 - as) := by positivity
    linarith
  have hab1 : as * (1 - ks * W / (1 - as)) < 1 := by nlinarith
  have hDab : 0 < (1 - ks * W / (1 - as)) - as * (1 - ks * W / (1 - as)) := by nlinarith
  have hV : 0 < sF2 + ks ^ 2 * sX2 := by positivity
  have hnode : ∀ k : ℕ, k ≤ 2 * L + 1 → 0 ≤ c + d * gridNode L k ∧ c + d * gridNode L k < 1 := by
    intro k hk
    have h := abs_le.mp (p1_gridNode_abs_le L k hk)
    constructor <;> nlinarith [h.1, h.2]
  have hVeq : sF2 + ks ^ 2 * sX2 =
      sF2 + (ks * (1 - ks * W / (1 - as))) ^ 2 * sX2 / (1 - ks * W / (1 - as)) ^ 2 := by
    have e : ∀ D : ℝ, D ≠ 0 → sF2 + ks ^ 2 * sX2 = sF2 + (ks * D) ^ 2 * sX2 / D ^ 2 := fun D hD => by
      field_simp
    exact e _ hD.ne'
  have e1 : ∀ a D : ℝ, D ≠ 0 → a * D / D = a := fun a D hD => by field_simp
  have e3 : ∀ Y X q : ℝ, Y ≠ 0 → X ≠ 0 → Y * (q * X / Y) / X = q :=
    fun Y X q h1 h2 => by field_simp
  refine ⟨{ A := ks * (1 - ks * W / (1 - as)) * (1 - as) / (sF2 + ks ^ 2 * sX2), sF2 := sF2, sX2 := sX2,
            ab := as * (1 - ks * W / (1 - as)), κ := ks * (1 - ks * W / (1 - as)),
            D := 1 - ks * W / (1 - as), V := sF2 + ks ^ 2 * sX2,
            w := fun i => (qtilde i * rate i) * ((1 - ks * W / (1 - as)) - (1 - rate i)) /
              ((1 - ks * W / (1 - as)) - as * (1 - ks * W / (1 - as))),
            r := fun i => 1 - rate i,
            hA := by positivity, hsF2 := hsF2, hsX2 := hsX2, hab0 := mul_nonneg has0 hD.le, hab1 := hab1,
            hκ := mul_pos hks hD, hw := hw,
            hr0 := fun i => by rw [hr i]; exact (hnode _ (by have := i.2; omega)).1,
            hr1 := fun i => by rw [hr i]; exact (hnode _ (by have := i.2; omega)).2,
            hDr := hDr, hcoh := by linarith [hcoh], hdeal := hdeal, hV := hVeq },
          { A := ks * (1 - ks * W / (1 - as)) * (1 - as) / (sF2 + ks ^ 2 * sX2), sF2 := sF2, sX2 := sX2,
            ab := as * (1 - ks * W / (1 - as)), κ := ks * (1 - ks * W / (1 - as)),
            D := 1 - ks * W / (1 - as), V := sF2 + ks ^ 2 * sX2,
            w := fun i => (qtilde' i * rate' i) * ((1 - ks * W / (1 - as)) - (1 - rate' i)) /
              ((1 - ks * W / (1 - as)) - as * (1 - ks * W / (1 - as))),
            r := fun i => 1 - rate' i,
            hA := by positivity, hsF2 := hsF2, hsX2 := hsX2, hab0 := mul_nonneg has0 hD.le, hab1 := hab1,
            hκ := mul_pos hks hD, hw := hw',
            hr0 := fun i => by rw [hr' i]; exact (hnode _ (by have := i.2; omega)).1,
            hr1 := fun i => by rw [hr' i]; exact (hnode _ (by have := i.2; omega)).2,
            hDr := hDr', hcoh := by linarith [hcoh'], hdeal := hdeal, hV := hVeq },
          rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show as * (1 - ks * W / (1 - as)) / (1 - ks * W / (1 - as)) = as
    exact e1 _ _ hD.ne'
  · show ks * (1 - ks * W / (1 - as)) / (1 - ks * W / (1 - as)) = ks
    exact e1 _ _ hD.ne'
  · show as * (1 - ks * W / (1 - as)) / (1 - ks * W / (1 - as)) = as
    exact e1 _ _ hD.ne'
  · show ks * (1 - ks * W / (1 - as)) / (1 - ks * W / (1 - as)) = ks
    exact e1 _ _ hD.ne'
  · intro i
    have h1 := (sub_pos.mpr (hDr i)).ne'
    have h2 := hDab.ne'
    show ((1 - ks * W / (1 - as)) - as * (1 - ks * W / (1 - as))) *
      ((qtilde i * rate i) * ((1 - ks * W / (1 - as)) - (1 - rate i)) /
        ((1 - ks * W / (1 - as)) - as * (1 - ks * W / (1 - as)))) /
      ((1 - ks * W / (1 - as)) - (1 - rate i)) = qtilde i * rate i
    exact e3 _ _ _ h2 h1
  · intro i
    have h1 := (sub_pos.mpr (hDr' i)).ne'
    have h2 := hDab.ne'
    show ((1 - ks * W / (1 - as)) - as * (1 - ks * W / (1 - as))) *
      ((qtilde' i * rate' i) * ((1 - ks * W / (1 - as)) - (1 - rate' i)) /
        ((1 - ks * W / (1 - as)) - as * (1 - ks * W / (1 - as)))) /
      ((1 - ks * W / (1 - as)) - (1 - rate' i)) = qtilde' i * rate' i
    exact e3 _ _ _ h2 h1
  · intro α₀ β₀ hαβ Ev hEv hα hβ
    have h := hLB α₀ β₀ hαβ.le Ev hEv hα hβ
    have h1cd : 0 < 1 - (c + d) := by linarith
    have h1s : 0 < 1 - s := by linarith
    have hC : 0 < 2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2) := by positivity
    have hpow : (d ^ (2 * L + 1)) ^ 2 = d ^ (4 * (L + 1) - 2) := by
      rw [← pow_mul]; congr 1; omega
    rw [mul_pow, hpow] at h
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith

end Paper1Revision55c
