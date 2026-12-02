import PublicationRevision41k

/-!
# Paper 1, Theorem 7.1(ii): from a recovered composition to a correct targeted decision

Theorem 7.1(ii) (`n:separation`): "on the compact classes of Theorem 6.1(iii), a record of that length up to a
logarithm suffices to recover the composition to any fixed accuracy, **and hence to decide**."
File 41k (`thm_7_1_ii_upper_log`) proves the recovery part. This file proves the decision part.

The decision rule is the plug-in rule: run Prony's method on the fitted kernel taps of the passive record
(`pronyEstimate`), compute the post-restriction budget of the recovered composition, and declare that the restriction
meets the ceiling `s̄` iff that number is at most `s̄`.

* `haltLargestBudget`: post-restriction budget when the largest group (largest budget contribution
  `ω_i/(1 − r_i)`) is halted, `S − κ max_i ω_i/(1 − r_i)` (the `R` of Proposition 7.2(ii));
* `horizonBudget`: post-restriction budget when every group with memory below a cutoff `r̂` is halted
  (Proposition 7.2(iii));
* `halt_decision_of_recovery`, `horizon_decision_of_recovery`: **deterministic decision step.** If every recovered
  node and weight is within `e` of the truth, the plug-in decision is correct whenever the true post-restriction
  budget is farther than `κ (K + 1) Λ e` (largest-group halt) or `κ K Λ e` (horizon rule) from the ceiling, and, for
  the horizon rule, every true memory is farther than `Δ e` from the cutoff. `Λ = 2/(1 − r̄) + 2W̄/(1 − r̄)²`
  (`loadLip`) is the Lipschitz constant of `ω/(1 − r)`; `e ≤ (1 − r̄)/2` is needed so that the recovered
  denominators stay positive.
* `thm_7_1_ii_decide` — **Theorem 7.1(ii), "and hence to decide".** For a fixed decision margin `μ_d > 0`
  (distance of the true post-restriction budget from the ceiling) and, for the horizon rule, a fixed node margin
  `ν > 0` (every memory at distance at least `ν Δ` from the cutoff, i.e. rescaled distance `ν`), there are `A, B`
  free of `Δ`, the record and the economy such that for every `Δ ∈ (0, 1]` a depth `L ≤ A(1 + log(1/Δ))` and every
  record length `n ≥ L + B L Δ^{-(4K−2)}` make both plug-in decisions correct except with probability `2β`.
  The confidence factor is `1/β` (inherited from Chebyshev in Revision 40); see the correspondence note.
-/

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace Paper1Revision48

open Paper1Revision41 CurrentMM

open Classical in
/-- **The Prony estimate** computed from estimated kernel taps: an ordered representation (increasing nodes, nonzero
weights) whose moments equal the centred, rescaled moments of the taps, when one exists; `0` otherwise. On the event
`PronyRecovers` such a representation exists and is unique, so this is Prony's solution. -/
noncomputable def pronyEstimate (K : ℕ) (rc Δ : ℝ) (khat : ℕ → ℝ) : PronyParam K :=
  if h : ∃ x : PronyParam K, StrictMono x.1 ∧ (∀ i, x.2 i ≠ 0) ∧
      momentMap K x = kernelMomentEstimate K rc Δ khat then h.choose else 0

/-- On the recovery event, the Prony estimate is within `err` of the truth in every node and weight. -/
theorem pronyEstimate_close {K : ℕ} {rc Δ : ℝ} {khat : ℕ → ℝ} {s ω : Fin K → ℝ} {err : ℝ}
    (h : PronyRecovers K rc Δ khat s ω err) (i : Fin K) :
    |(pronyEstimate K rc Δ khat).1 i - s i| ≤ err ∧ |(pronyEstimate K rc Δ khat).2 i - ω i| ≤ err := by
  have hex := h.1
  have hspec := hex.choose_spec
  have heq : pronyEstimate K rc Δ khat = hex.choose := by
    unfold pronyEstimate; exact dite_eq_left hex
  rw [heq]
  exact h.2 _ hspec.1 hspec.2.1 hspec.2.2 i

/-- The budget contribution `ω_i/(1 − r_i)` of group `i` of a composition `x = (s, ω)`, memories
`r_i = r_c + Δ s_i`. -/
noncomputable def groupLoad {K : ℕ} (rc Δ : ℝ) (x : PronyParam K) (i : Fin K) : ℝ :=
  x.2 i / (1 - (rc + Δ * x.1 i))

/-- **Halting the largest group**: the post-restriction budget `S − κ max_i ω_i/(1 − r_i)` of a composition. -/
noncomputable def haltLargestBudget {K : ℕ} (hne : (univ : Finset (Fin K)).Nonempty) (a κ rc Δ : ℝ)
    (x : PronyParam K) : ℝ :=
  a + κ * ∑ i, groupLoad rc Δ x i - κ * univ.sup' hne (groupLoad rc Δ x)

/-- **Restriction by horizon**: the post-restriction budget when every group whose memory lies below the cutoff
`rcut` is halted, `a + κ Σ_{i : r_i ≥ rcut} ω_i/(1 − r_i)`. -/
noncomputable def horizonBudget {K : ℕ} (a κ rc Δ rcut : ℝ) (x : PronyParam K) : ℝ :=
  a + κ * ∑ i ∈ univ.filter (fun i => rcut ≤ rc + Δ * x.1 i), groupLoad rc Δ x i

/-- The Lipschitz constant `Λ = 2/(1 − r̄) + 2W̄/(1 − r̄)²` of a group's budget contribution. -/
noncomputable def loadLip (rbar Wbar : ℝ) : ℝ := 2 / (1 - rbar) + 2 * Wbar / (1 - rbar) ^ 2

/-- `haltLargestBudget` is the paper's `R = S − κ max_i q_i` with `q_i = ω_i/(1 − r_i)` (`econBudget` of 41b). -/
theorem haltLargestBudget_eq_econ {K : ℕ} (hne : (univ : Finset (Fin K)).Nonempty) (a κ rc Δ : ℝ)
    (x : PronyParam K) :
    haltLargestBudget hne a κ rc Δ x =
      econBudget a κ (groupLoad rc Δ x) - κ * univ.sup' hne (groupLoad rc Δ x) := by
  unfold haltLargestBudget econBudget; ring

/-- `horizonBudget` is the budget minus the restriction's budget effect (`budgetEffect` of 41a, the removed groups
being those with memory below the cutoff). -/
theorem horizonBudget_eq_budgetEffect {K : ℕ} (a κ rc Δ rcut : ℝ) (x : PronyParam K) :
    horizonBudget a κ rc Δ rcut x =
      (a + κ * ∑ i, x.2 i / (1 - (rc + Δ * x.1 i))) -
        budgetEffect univ (fun i => rc + Δ * x.1 i < rcut) x.2 (fun i => rc + Δ * x.1 i) κ := by
  unfold horizonBudget budgetEffect groupLoad
  rw [← sum_filter_add_sum_filter_not univ (fun i => rc + Δ * x.1 i < rcut)]
  have hf : univ.filter (fun i => ¬ (rc + Δ * x.1 i < rcut)) = univ.filter (fun i => rcut ≤ rc + Δ * x.1 i) :=
    filter_congr fun i _ => not_lt
  rw [hf]; ring

theorem loadLip_pos {rbar Wbar : ℝ} (hr1 : rbar < 1) (hW : 0 ≤ Wbar) : 0 < loadLip rbar Wbar := by
  have h1r : 0 < 1 - rbar := by linarith
  unfold loadLip; positivity

/-- **Lipschitz bound for one group's budget contribution.** -/
theorem groupLoad_close {K : ℕ} {rc Δ rbar Wbar e : ℝ} (x y : PronyParam K) (i : Fin K)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hr : rc + Δ * y.1 i ≤ rbar) (hr1 : rbar < 1)
    (hy0 : 0 ≤ y.2 i) (hyW : y.2 i ≤ Wbar) (he : 0 ≤ e) (he1 : e ≤ (1 - rbar) / 2)
    (h1 : |x.1 i - y.1 i| ≤ e) (h2 : |x.2 i - y.2 i| ≤ e) :
    |groupLoad rc Δ x i - groupLoad rc Δ y i| ≤ loadLip rbar Wbar * e := by
  unfold groupLoad loadLip
  set d := 1 - (rc + Δ * y.1 i) with hd_def
  set dh := 1 - (rc + Δ * x.1 i) with hdh_def
  have h1r : 0 < 1 - rbar := by linarith
  have hd : 1 - rbar ≤ d := by rw [hd_def]; linarith
  have hdd : |dh - d| ≤ e := by
    have : dh - d = -(Δ * (x.1 i - y.1 i)) := by rw [hd_def, hdh_def]; ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg hΔ0]
    calc Δ * |x.1 i - y.1 i| ≤ 1 * e := mul_le_mul hΔ1 h1 (abs_nonneg _) zero_le_one
      _ = e := one_mul e
  have hdh : (1 - rbar) / 2 ≤ dh := by have := (abs_le.1 hdd).1; linarith
  have hd0 : 0 < d := by linarith
  have hdh0 : 0 < dh := by linarith
  have hW0 : 0 ≤ Wbar := hy0.trans hyW
  have key : x.2 i / dh - y.2 i / d = (x.2 i - y.2 i) / dh + y.2 i * (d - dh) / (dh * d) := by
    field_simp; ring
  rw [key]
  have t1 : |(x.2 i - y.2 i) / dh| ≤ e / ((1 - rbar) / 2) := by
    rw [abs_div, abs_of_pos hdh0]; exact div_le_div₀ he h2 (by positivity) hdh
  have t2 : |y.2 i * (d - dh) / (dh * d)| ≤ Wbar * e / ((1 - rbar) / 2 * (1 - rbar)) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hdh0 hd0), abs_of_nonneg hy0, abs_sub_comm]
    exact div_le_div₀ (by positivity) (mul_le_mul hyW hdd (abs_nonneg _) hW0) (by positivity)
      (mul_le_mul hdh hd h1r.le hdh0.le)
  calc |(x.2 i - y.2 i) / dh + y.2 i * (d - dh) / (dh * d)|
      ≤ |(x.2 i - y.2 i) / dh| + |y.2 i * (d - dh) / (dh * d)| := abs_add_le _ _
    _ ≤ e / ((1 - rbar) / 2) + Wbar * e / ((1 - rbar) / 2 * (1 - rbar)) := add_le_add t1 t2
    _ = (2 / (1 - rbar) + 2 * Wbar / (1 - rbar) ^ 2) * e := by field_simp

/-- A sum of `K` terms each within `c` differs by at most `K c`. -/
theorem sum_close {K : ℕ} (f g : Fin K → ℝ) (c : ℝ) (h : ∀ i, |f i - g i| ≤ c) :
    |∑ i, f i - ∑ i, g i| ≤ K * c := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The decision is stable under perturbations smaller than the margin.** -/
theorem decide_of_close {u v sbar δ : ℝ} (h : |u - v| ≤ δ) (hm : δ < |v - sbar|) :
    (u ≤ sbar ↔ v ≤ sbar) := by
  rcases le_or_gt v sbar with hv | hv
  · have e : |v - sbar| = sbar - v := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [e] at hm
    have := (abs_le.1 h).2
    exact ⟨fun _ => hv, fun _ => by linarith⟩
  · have e : |v - sbar| = v - sbar := abs_of_pos (by linarith)
    rw [e] at hm
    have := (abs_le.1 h).1
    exact ⟨fun hu => by linarith, fun hv' => absurd hv' (not_le.2 hv)⟩

/-- **Deterministic decision step, largest-group halt.** If every recovered node and weight is within
`e ≤ (1 − r̄)/2` of a true composition with memories `≤ r̄` and weights in `[0, W̄]`, the post-halt budget of the
recovered composition is within `κ (K + 1) Λ e` of the true one, so the plug-in decision is correct whenever the
true post-halt budget is farther than that from the ceiling. -/
theorem halt_budget_close {K : ℕ} (hne : (univ : Finset (Fin K)).Nonempty) {a κ rc Δ rbar Wbar e : ℝ}
    (s ω : Fin K → ℝ) (x : PronyParam K)
    (hκ : 0 ≤ κ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hr : ∀ i, rc + Δ * s i ≤ rbar) (hr1 : rbar < 1)
    (hω0 : ∀ i, 0 ≤ ω i) (hωW : ∀ i, ω i ≤ Wbar) (he : 0 ≤ e) (he1 : e ≤ (1 - rbar) / 2)
    (hx : ∀ i, |x.1 i - s i| ≤ e ∧ |x.2 i - ω i| ≤ e) :
    |haltLargestBudget hne a κ rc Δ x - haltLargestBudget hne a κ rc Δ (s, ω)| ≤
      κ * ((K : ℝ) + 1) * loadLip rbar Wbar * e := by
  have hload : ∀ i, |groupLoad rc Δ x i - groupLoad rc Δ (s, ω) i| ≤ loadLip rbar Wbar * e := fun i =>
    groupLoad_close x (s, ω) i hΔ0 hΔ1 (hr i) hr1 (hω0 i) (hωW i) he he1 (hx i).1 (hx i).2
  have hsum := sum_close _ _ _ hload
  have hsup := p1_sup_close univ hne (groupLoad rc Δ x) (groupLoad rc Δ (s, ω)) (fun i _ => hload i)
  unfold haltLargestBudget
  have e1 : a + κ * ∑ i, groupLoad rc Δ x i - κ * univ.sup' hne (groupLoad rc Δ x) -
      (a + κ * ∑ i, groupLoad rc Δ (s, ω) i - κ * univ.sup' hne (groupLoad rc Δ (s, ω))) =
      κ * (∑ i, groupLoad rc Δ x i - ∑ i, groupLoad rc Δ (s, ω) i) -
        κ * (univ.sup' hne (groupLoad rc Δ x) - univ.sup' hne (groupLoad rc Δ (s, ω))) := by ring
  rw [e1]
  calc |κ * (∑ i, groupLoad rc Δ x i - ∑ i, groupLoad rc Δ (s, ω) i) -
        κ * (univ.sup' hne (groupLoad rc Δ x) - univ.sup' hne (groupLoad rc Δ (s, ω)))|
      ≤ |κ * (∑ i, groupLoad rc Δ x i - ∑ i, groupLoad rc Δ (s, ω) i)| +
        |κ * (univ.sup' hne (groupLoad rc Δ x) - univ.sup' hne (groupLoad rc Δ (s, ω)))| := abs_sub _ _
    _ ≤ κ * (K * (loadLip rbar Wbar * e)) + κ * (loadLip rbar Wbar * e) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hκ]
        exact add_le_add (mul_le_mul_of_nonneg_left hsum hκ) (mul_le_mul_of_nonneg_left hsup hκ)
    _ = κ * ((K : ℝ) + 1) * loadLip rbar Wbar * e := by ring

theorem halt_decision_of_recovery {K : ℕ} (hne : (univ : Finset (Fin K)).Nonempty) {a κ rc Δ rbar Wbar e sbar : ℝ}
    (s ω : Fin K → ℝ) (x : PronyParam K)
    (hκ : 0 ≤ κ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hr : ∀ i, rc + Δ * s i ≤ rbar) (hr1 : rbar < 1)
    (hω0 : ∀ i, 0 ≤ ω i) (hωW : ∀ i, ω i ≤ Wbar) (he : 0 ≤ e) (he1 : e ≤ (1 - rbar) / 2)
    (hx : ∀ i, |x.1 i - s i| ≤ e ∧ |x.2 i - ω i| ≤ e)
    (hm : κ * ((K : ℝ) + 1) * loadLip rbar Wbar * e < |haltLargestBudget hne a κ rc Δ (s, ω) - sbar|) :
    (haltLargestBudget hne a κ rc Δ x ≤ sbar ↔ haltLargestBudget hne a κ rc Δ (s, ω) ≤ sbar) :=
  decide_of_close (halt_budget_close hne s ω x hκ hΔ0 hΔ1 hr hr1 hω0 hωW he he1 hx) hm

/-- **Deterministic decision step, restriction by horizon.** If every recovered node and weight is within `e` and
every true memory is farther than `Δ e` from the cutoff (so the recovered memories fall on the same side of the
cutoff), the post-restriction budget of the recovered composition is within `κ K Λ e` of the true one. -/
theorem horizon_budget_close {K : ℕ} {a κ rc Δ rcut rbar Wbar e : ℝ}
    (s ω : Fin K → ℝ) (x : PronyParam K)
    (hκ : 0 ≤ κ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hr : ∀ i, rc + Δ * s i ≤ rbar) (hr1 : rbar < 1)
    (hω0 : ∀ i, 0 ≤ ω i) (hωW : ∀ i, ω i ≤ Wbar) (he : 0 ≤ e) (he1 : e ≤ (1 - rbar) / 2)
    (hx : ∀ i, |x.1 i - s i| ≤ e ∧ |x.2 i - ω i| ≤ e)
    (hsep : ∀ i, Δ * e < |rc + Δ * s i - rcut|) :
    |horizonBudget a κ rc Δ rcut x - horizonBudget a κ rc Δ rcut (s, ω)| ≤
      κ * (K : ℝ) * loadLip rbar Wbar * e := by
  have hload : ∀ i, |groupLoad rc Δ x i - groupLoad rc Δ (s, ω) i| ≤ loadLip rbar Wbar * e := fun i =>
    groupLoad_close x (s, ω) i hΔ0 hΔ1 (hr i) hr1 (hω0 i) (hωW i) he he1 (hx i).1 (hx i).2
  have hside : ∀ i, (rcut ≤ rc + Δ * x.1 i ↔ rcut ≤ rc + Δ * s i) := by
    intro i
    have hd : |Δ * x.1 i - Δ * s i| ≤ Δ * e := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hΔ0]
      exact mul_le_mul_of_nonneg_left (hx i).1 hΔ0
    have hd' := abs_le.1 hd
    have hs := hsep i
    rcases le_or_gt rcut (rc + Δ * s i) with h | h
    · rw [abs_of_nonneg (by linarith)] at hs
      exact ⟨fun _ => h, fun _ => by linarith⟩
    · rw [abs_of_neg (by linarith)] at hs
      exact ⟨fun h' => by linarith, fun h' => absurd h' (not_le.2 h)⟩
  have hfilt : univ.filter (fun i => rcut ≤ rc + Δ * x.1 i) =
      univ.filter (fun i => rcut ≤ rc + Δ * (s, ω).1 i) := filter_congr fun i _ => hside i
  unfold horizonBudget
  rw [hfilt]
  set F := univ.filter (fun i => rcut ≤ rc + Δ * (s, ω).1 i)
  have hsumF : |∑ i ∈ F, groupLoad rc Δ x i - ∑ i ∈ F, groupLoad rc Δ (s, ω) i| ≤
      K * (loadLip rbar Wbar * e) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ univ) fun i _ _ => abs_nonneg _).trans ?_
    refine (sum_le_sum fun i _ => hload i).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e1 : a + κ * ∑ i ∈ F, groupLoad rc Δ x i - (a + κ * ∑ i ∈ F, groupLoad rc Δ (s, ω) i) =
      κ * (∑ i ∈ F, groupLoad rc Δ x i - ∑ i ∈ F, groupLoad rc Δ (s, ω) i) := by ring
  rw [e1, abs_mul, abs_of_nonneg hκ]
  calc κ * |∑ i ∈ F, groupLoad rc Δ x i - ∑ i ∈ F, groupLoad rc Δ (s, ω) i|
      ≤ κ * (K * (loadLip rbar Wbar * e)) := mul_le_mul_of_nonneg_left hsumF hκ
    _ = κ * (K : ℝ) * loadLip rbar Wbar * e := by ring

theorem horizon_decision_of_recovery {K : ℕ} {a κ rc Δ rcut rbar Wbar e sbar : ℝ}
    (s ω : Fin K → ℝ) (x : PronyParam K)
    (hκ : 0 ≤ κ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hr : ∀ i, rc + Δ * s i ≤ rbar) (hr1 : rbar < 1)
    (hω0 : ∀ i, 0 ≤ ω i) (hωW : ∀ i, ω i ≤ Wbar) (he : 0 ≤ e) (he1 : e ≤ (1 - rbar) / 2)
    (hx : ∀ i, |x.1 i - s i| ≤ e ∧ |x.2 i - ω i| ≤ e)
    (hsep : ∀ i, Δ * e < |rc + Δ * s i - rcut|)
    (hm : κ * (K : ℝ) * loadLip rbar Wbar * e < |horizonBudget a κ rc Δ rcut (s, ω) - sbar|) :
    (horizonBudget a κ rc Δ rcut x ≤ sbar ↔ horizonBudget a κ rc Δ rcut (s, ω) ≤ sbar) :=
  decide_of_close (horizon_budget_close s ω x hκ hΔ0 hΔ1 hr hr1 hω0 hωW he he1 hx hsep) hm

/-- The accuracy at which the two decisions are made: `ε = min((1 − r̄)/2, ν/2, μ_d/(2κ(K + 1)Λ))`. -/
noncomputable def decisionAccuracy (K : ℕ) (κ rbar Wbar μd ν : ℝ) : ℝ :=
  min (min ((1 - rbar) / 2) (ν / 2)) (μd / (2 * (κ * ((K : ℝ) + 1) * loadLip rbar Wbar)))

theorem decisionAccuracy_spec (K : ℕ) {κ rbar Wbar μd ν : ℝ} (hκ : 0 < κ) (hr1 : rbar < 1) (hW : 0 ≤ Wbar)
    (hμd : 0 < μd) (hν : 0 < ν) :
    0 < decisionAccuracy K κ rbar Wbar μd ν ∧ decisionAccuracy K κ rbar Wbar μd ν ≤ (1 - rbar) / 2 ∧
      decisionAccuracy K κ rbar Wbar μd ν < ν ∧
      κ * ((K : ℝ) + 1) * loadLip rbar Wbar * decisionAccuracy K κ rbar Wbar μd ν < μd ∧
      κ * (K : ℝ) * loadLip rbar Wbar * decisionAccuracy K κ rbar Wbar μd ν < μd := by
  have h1r : 0 < 1 - rbar := by linarith
  have hΛ := loadLip_pos hr1 hW
  set c := κ * ((K : ℝ) + 1) * loadLip rbar Wbar with hc
  have hc0 : 0 < c := by positivity
  set ε := decisionAccuracy K κ rbar Wbar μd ν with hεdef
  have hε0 : 0 < ε := by
    rw [hεdef]; unfold decisionAccuracy; exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hεa : ε ≤ (1 - rbar) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεb : ε ≤ ν / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεc : ε ≤ μd / (2 * c) := min_le_right _ _
  have hcε : c * ε ≤ μd / 2 := by
    calc c * ε ≤ c * (μd / (2 * c)) := mul_le_mul_of_nonneg_left hεc hc0.le
      _ = μd / 2 := by field_simp
  have hK : κ * (K : ℝ) * loadLip rbar Wbar * ε ≤ c * ε := by
    rw [hc]
    apply mul_le_mul_of_nonneg_right _ hε0.le
    apply mul_le_mul_of_nonneg_right _ hΛ.le
    exact mul_le_mul_of_nonneg_left (by linarith) hκ.le
  exact ⟨hε0, hεa, by linarith, by linarith, by linarith⟩

/-- **Theorem 7.1(ii), "and hence to decide": the plug-in targeted decisions from one passive record.**
On a compact class of Theorem 6.1(iii), fix a decision margin `μ_d > 0` and a node margin `ν > 0`. There are
`A, B > 0` (depending on the class, `κ, m, r̄, W̄, β, μ_d, ν`, not on `Δ`, the record or the economy) such that for
every spacing `Δ ∈ (0, 1]` some fit depth `L ≤ A(1 + log(1/Δ))` and every stationary record of length
`n ≥ L + B L Δ^{-(4K−2)}` give, except with probability `2β`:

* **largest-group halt:** for every ceiling `s̄` at distance at least `μ_d` from the true post-halt budget, the
  plug-in decision "halting the largest group meets `s̄`" computed from the Prony estimate is correct;
* **horizon rule:** for every cutoff `r̂` such that every true memory is at distance at least `ν Δ` from `r̂`, and
  every ceiling `s̄` at distance at least `μ_d` from the true post-restriction budget, the plug-in decision
  "halting every group with memory below `r̂` meets `s̄`" is correct. -/
theorem thm_7_1_ii_decide {K : ℕ} (hK : 1 ≤ K) (C : PronyClass K) (κ m rbar Wbar β μd ν : ℝ)
    (hκ : 0 < κ) (hm : 0 < m) (hr0 : 0 ≤ rbar) (hr1 : rbar < 1) (hW : 0 ≤ Wbar) (hβ : 0 < β)
    (hμd : 0 < μd) (hν : 0 < ν) :
    ∃ A > 0, ∃ B > 0, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 →
      ∃ L : ℕ, ∃ hL : 0 < L, 2 * K ≤ L ∧ (L : ℝ) ≤ A * (1 + Real.log (1 / Δ)) ∧
      ∀ n : ℕ, (L : ℝ) + B * L / Δ ^ (4 * K - 2) ≤ n →
      ∀ rc : ℝ, |rc| < 1 → Δ ≤ 1 - |rc| →
      ∀ sn ∈ C.S, ∀ ω : Fin K → ℝ, (∀ i, ω i ∈ Set.Icc C.ωmin C.ωmax) →
      ∀ (a σ : ℝ), 0 ≤ a → 0 < σ →
        (∀ i, rc + Δ * sn i ∈ Icc 0 rbar) → ∑ i, ω i ≤ Wbar →
        a + κ * ∑ i, ω i / (1 - (rc + Δ * sn i)) ≤ 1 - m →
      ∀ (ψ : ℕ → ℝ), ψ 0 = 1 →
        (∀ j, ψ (j + 1) = ∑ k ∈ Finset.range (j + 1),
          Paper1Revision40.passiveAR univ ω (fun i => rc + Δ * sn i) a κ k * ψ (j - k)) →
      (∀ (hne : (univ : Finset (Fin K)).Nonempty) (sbar : ℝ),
        μd ≤ |haltLargestBudget hne a κ rc Δ (sn, ω) - sbar| →
        (recordLaw n ψ σ).real {y | ¬ (haltLargestBudget hne a κ rc Δ
            (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤ sbar ↔
          haltLargestBudget hne a κ rc Δ (sn, ω) ≤ sbar)} ≤ 2 * β) ∧
      (∀ rcut sbar : ℝ, (∀ i, ν * Δ ≤ |rc + Δ * sn i - rcut|) →
        μd ≤ |horizonBudget a κ rc Δ rcut (sn, ω) - sbar| →
        (recordLaw n ψ σ).real {y | ¬ (horizonBudget a κ rc Δ rcut
            (pronyEstimate K rc Δ (passiveTapSeq n L hL a κ y)) ≤ sbar ↔
          horizonBudget a κ rc Δ rcut (sn, ω) ≤ sbar)} ≤ 2 * β) := by
  obtain ⟨hε0, hεa, hεν, hεh, hεr⟩ := decisionAccuracy_spec K hκ hr1 hW hμd hν
  set ε := decisionAccuracy K κ rbar Wbar μd ν with hεdef
  obtain ⟨A, hA, B, hB, hmain⟩ := thm_7_1_ii_upper_log hK C κ m rbar Wbar β ε hκ hm hr0 hr1 hW hβ hε0
  refine ⟨A, hA, B, hB, ?_⟩
  intro Δ hΔ hΔ1
  obtain ⟨L, hL, hKL, hLA, hrec⟩ := hmain Δ hΔ hΔ1
  refine ⟨L, hL, hKL, hLA, ?_⟩
  intro n hn rc hrc hΔrc sn hsn ω hω a σ ha hσ hr hWω hS ψ hψ0 hψrec
  have hfail := hrec n hn rc hrc hΔrc sn hsn ω hω a σ ha hσ hr hWω hS ψ hψ0 hψrec
  have hω0 : ∀ i, 0 ≤ ω i := fun i => C.ωmin_pos.le.trans (hω i).1
  have hωW : ∀ i, ω i ≤ Wbar := fun i =>
    (single_le_sum (fun j _ => hω0 j) (mem_univ i)).trans hWω
  have hrb : ∀ i, rc + Δ * sn i ≤ rbar := fun i => (hr i).2
  constructor
  · intro hne sbar hmarg
    refine (measureReal_mono ?_).trans hfail
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    intro hp
    apply hy
    exact halt_decision_of_recovery hne sn ω _ hκ.le hΔ.le hΔ1 hrb hr1 hω0 hωW hε0.le hεa
      (pronyEstimate_close hp) (lt_of_lt_of_le hεh hmarg)
  · intro rcut sbar hsep hmarg
    refine (measureReal_mono ?_).trans hfail
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    intro hp
    apply hy
    refine horizon_decision_of_recovery sn ω _ hκ.le hΔ.le hΔ1 hrb hr1 hω0 hωW hε0.le hεa
      (pronyEstimate_close hp) (fun i => ?_) (lt_of_lt_of_le hεr hmarg)
    calc Δ * ε < Δ * ν := mul_lt_mul_of_pos_left hεν hΔ
      _ = ν * Δ := mul_comm _ _
      _ ≤ _ := hsep i

end Paper1Revision48
