import Proofs.Formal.V77_PassiveUpper

/-!
# Every lag coefficient from one passive record

`V77_PassiveUpper` estimates the budget, the sum of the lag coefficients.  Here the same regression is shown to give each
coefficient.  The coefficients `c` are arbitrary up to `Σ|c_j| ≤ 1 - 𝔪` and a geometric tail (`InClass`), so the
results apply to the paper's market and to the reduced form of the dealer equilibrium.

* `coefHat_error`: finite-sample bound for the Euclidean error (the proof of `V77Passive.budgetHat_error` with its last
  step, the passage to the sum, left out).
* `coef_len`: error at most `ε` in every fitted coefficient and in their sum, with probability at least `1 - 2β`, from
  `T ≥ C ε⁻² β⁻¹ log²(1/ε)` dates.
* `coef_rate`: the same at accuracy `C (log T)/√T`.
-/

namespace V77Lags

open Finset MeasureTheory ProbabilityTheory V77Price V77Cost V77Passive
open scoped NNReal ENNReal

/-- Fitted lag coefficients. -/
noncomputable def coefHat (L T : ℕ) (x : Fin T → ℝ) (i : Fin L) : ℝ := solve (gram L T x) (cross L T x) i

lemma budgetHat_eq (L T : ℕ) (x : Fin T → ℝ) : budgetHat L T x = ∑ i, coefHat L T x i := rfl

lemma coefHat_measurable (L T : ℕ) (i : Fin L) : Measurable fun x => coefHat L T x i := by
  have hG : ∀ i j, Measurable fun x => gram L T x i j := fun i j =>
    Finset.measurable_sum _ fun τ _ => (pr_measurable _).mul (pr_measurable _)
  have hg : ∀ i, Measurable fun x => cross L T x i := fun i =>
    Finset.measurable_sum _ fun τ _ => (pr_measurable _).mul (pr_measurable _)
  have hinv : ∀ i j, Measurable fun x => (gram L T x)⁻¹ i j := fun i j => by
    simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
    refine (det_measurable hG).inv.mul (det_measurable fun k l => ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs
    exacts [measurable_const, hG k l]
  unfold coefHat solve
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => (hinv i j).mul (hg j)

set_option maxHeartbeats 1000000 in
/-- **Finite-sample bound** for the fitted coefficients. -/
theorem coefHat_error {v : ℝ≥0} (hv : v ≠ 0) {c : ℕ → ℝ} {s H ϱ M p : ℝ} (hc : ∀ N, ∑ j ∈ range N, |c j| ≤ s)
    (hs : s ≤ 1) (hh : ∀ N, ∑ j ∈ range N, |resp c j| ≤ H) {L T : ℕ} (hL : 0 < L) (hLT : L < T)
    (hϱ : ∀ N, ∑ j ∈ range N, |if j < L then 0 else c j| ≤ ϱ) (hM : 0 < M) (hp : 0 ≤ p)
    (h1 : 64 * L ^ 2 * H ^ 4 * K0 ≤ p * (T - L : ℕ)) (h2 : 4 * H ^ 4 * K0 ≤ p * M) :
    passiveLaw c v T {x | 128 * L * (M / (T - L : ℕ) + ϱ ^ 2 * H ^ 4) < ∑ i, (coefHat L T x i - c i) ^ 2} ≤
      ENNReal.ofReal (2 * p) := by
  set n := T - L with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hv0 : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have hs0 := l1_nonneg hc
  have hH0 := l1_nonneg hh
  have hϱ0 := l1_nonneg hϱ
  have hK := K0_pos
  have hmeasSet : MeasurableSet {x : Fin T → ℝ | 128 * L * (M / n + ϱ ^ 2 * H ^ 4) < ∑ i, (coefHat L T x i - c i) ^ 2} :=
    measurableSet_lt measurable_const
      (Finset.measurable_sum _ fun i _ => ((coefHat_measurable L T i).sub_const _).pow_const 2)
  rw [passiveLaw_eq, Measure.map_apply (record_measurable c T) hmeasSet]
  -- population quantities
  let u : ℕ → ℕ → ℝ := fun i => delay (i + 1) (resp c)
  let e : ℕ → ℝ := errW c L
  have hu : ∀ i N, ∑ j ∈ range N, |u i j| ≤ H := fun i => delay_l1 hh _
  have he : ∀ N, ∑ j ∈ range N, |e j| ≤ 2 * H := errW_l1 hs hh hc L
  let Γ : Matrix (Fin L) (Fin L) ℝ := fun i j => n * (v * ∑' k, u i k * u j k)
  let μ : Fin L → ℝ := fun i => n * (v * ∑' k, u i k * e k)
  let P : ℕ → ℕ → (ℤ → ℝ) → ℝ := fun i j ω => ∑ τ ∈ range n, lin (u i) ω ((L : ℤ) + τ) * lin (u j) ω ((L : ℤ) + τ)
  let R : ℕ → (ℤ → ℝ) → ℝ := fun i ω => ∑ τ ∈ range n, lin (u i) ω ((L : ℤ) + τ) * lin e ω ((L : ℤ) + τ)
  let F₁ : (ℤ → ℝ) → ℝ := fun ω => ∑ i : Fin L, ∑ j : Fin L, (P i j ω - Γ i j) ^ 2
  let F₂ : (ℤ → ℝ) → ℝ := fun ω => ∑ i : Fin L, (R i ω - μ i) ^ 2
  have mP : ∀ i j, Measurable (P i j) := fun i j =>
    Finset.measurable_sum _ fun τ _ => (lin_measurable _ _).mul (lin_measurable _ _)
  have mR : ∀ i, Measurable (R i) := fun i =>
    Finset.measurable_sum _ fun τ _ => (lin_measurable _ _).mul (lin_measurable _ _)
  have mF₁ : Measurable F₁ := Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((mP i j).sub_const _).pow_const 2
  have mF₂ : Measurable F₂ := Finset.measurable_sum _ fun i _ => ((mR i).sub_const _).pow_const 2
  set lam : ℝ := n * v / 4 with hlam
  have hlam0 : 0 < lam := by positivity
  have b₁ : news v {ω | (lam / 2) ^ 2 < F₁ ω} ≤ ENNReal.ofReal p := by
    refine markov v mF₁ (B := L * (L * ((H * H) ^ 2 * (n * (K0 * v ^ 2))))) (by positivity) hp ?_ ?_
    · exact lint_sum v (f := fun i ω => ∑ j : Fin L, (P i j ω - Γ i j) ^ 2) (fun i => Finset.measurable_sum _ fun j _ => ((mP i j).sub_const _).pow_const 2)
        (fun i ω => sum_nonneg fun j _ => sq_nonneg _) fun i =>
          lint_sum v (f := fun j ω => (P i j ω - Γ i j) ^ 2) (fun j => ((mP i j).sub_const _).pow_const 2) (fun j ω => sq_nonneg _) fun j =>
            quad_avg v (hu i) (hu j) n L
    · have : L * (L * ((H * H) ^ 2 * (n * (K0 * (v : ℝ) ^ 2)))) = (64 * L ^ 2 * H ^ 4 * K0) * (n * v ^ 2 / 64) := by ring
      rw [this, show p * (lam / 2) ^ 2 = p * n * (n * v ^ 2 / 64) by rw [hlam]; ring]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have b₂ : news v {ω | M * L * n * v ^ 2 < F₂ ω} ≤ ENNReal.ofReal p := by
    refine markov v mF₂ (B := L * ((H * (2 * H)) ^ 2 * (n * (K0 * v ^ 2)))) (by positivity) hp ?_ ?_
    · exact lint_sum v (fun i => ((mR i).sub_const _).pow_const 2) (fun i ω => sq_nonneg _) fun i =>
        quad_avg v (hu i) he n L
    · have : L * ((H * (2 * H)) ^ 2 * (n * (K0 * (v : ℝ) ^ 2))) = (4 * H ^ 4 * K0) * (L * n * v ^ 2) := by ring
      rw [this, show p * (M * L * n * v ^ 2) = p * M * (L * n * v ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
  -- almost surely the record is made of the filters
  have hae : ∀ᵐ ω ∂(news v), ∀ t : ℤ, Summable fun k : ℕ => |resp c k * ω (t - k)| :=
    ae_all_iff.2 fun t => lin_summable v (summable_of_l1 hh) t
  have hnull : news v {ω | ¬ ∀ t : ℤ, Summable fun k : ℕ => |resp c k * ω (t - k)|} = 0 := ae_iff.1 hae
  have hsub : (record c T ⁻¹' {x | 128 * L * (M / n + ϱ ^ 2 * H ^ 4) < ∑ i, (coefHat L T x i - c i) ^ 2}) ⊆
      ({ω | (lam / 2) ^ 2 < F₁ ω} ∪ {ω | M * L * n * v ^ 2 < F₂ ω}) ∪
        {ω | ¬ ∀ t : ℤ, Summable fun k : ℕ => |resp c k * ω (t - k)|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, not_not] at hcon
    obtain ⟨⟨g1, g2⟩, g3⟩ := hcon
    have hω' : 128 * L * (M / n + ϱ ^ 2 * H ^ 4) < ∑ i, (coefHat L T (record c T ω) i - c i) ^ 2 := hω
    refine absurd hω' (not_lt.2 ?_)
    set x := record c T ω with hx
    have hpr : ∀ t : ℕ, t < T → pr x t = lin (resp c) ω t := fun t ht => by
      unfold pr; rw [dite_eq_left ht]; rfl
    have hreg : ∀ i < L, ∀ τ < n, pr x (L + τ - (i + 1)) = lin (u i) ω ((L : ℤ) + τ) := fun i hi τ hτ => by
      rw [hpr _ (by omega), ← lin_delay]; congr 1; omega
    have herr : ∀ τ < n, pr x (L + τ) - ∑ j ∈ range L, c j * lin (u j) ω ((L : ℤ) + τ) = lin e ω ((L : ℤ) + τ) :=
      fun τ hτ => by
        rw [hpr _ (by omega)]
        have hsj : ∀ j, HasSum (fun k : ℕ => u j k * ω ((L : ℤ) + τ - k)) (lin (u j) ω ((L : ℤ) + τ)) := fun j => by
          refine Summable.hasSum ?_
          have hinj : Function.Injective fun k : ℕ => k + (j + 1) := add_left_injective _
          rw [← hinj.summable_iff]
          · refine (g3 ((L : ℤ) + τ - (j + 1 : ℕ))).of_abs.congr fun k => ?_
            simp only [Function.comp, u, delay, Nat.add_sub_cancel, show ¬ k + (j + 1) < j + 1 by omega, ite_false]
            congr 2; push_cast; ring
          · intro k hk
            have : k < j + 1 := by
              by_contra hge
              exact hk ⟨k - (j + 1), by simp only; omega⟩
            simp [u, delay, this]
        have h0 := (g3 ((L : ℤ) + τ)).of_abs.hasSum
        have h3 := h0.sub (hasSum_sum fun j (_ : j ∈ range L) => (hsj j).mul_left (c j))
        have h4 : HasSum (fun k : ℕ => e k * ω ((L : ℤ) + τ - k))
            (lin (resp c) ω ((L : ℤ) + τ) - ∑ j ∈ range L, c j * lin (u j) ω ((L : ℤ) + τ)) := by
          refine h3.congr_fun fun k => ?_
          simp only [e, errW]; rw [sub_mul, sum_mul]
          congr 1; exact sum_congr rfl fun j _ => by ring
        rw [show ((L + τ : ℕ) : ℤ) = (L : ℤ) + τ by push_cast; ring]
        exact h4.tsum_eq.symm
    have hG : ∀ i j : Fin L, gram L T x i j = P i j ω := fun i j =>
      sum_congr rfl fun τ hτ => by rw [hreg i i.2 τ (mem_range.1 hτ), hreg j j.2 τ (mem_range.1 hτ)]
    have hr : ∀ i : Fin L, R i ω = cross L T x i - ∑ j, gram L T x i j * c j := fun i => by
      simp only [hG]
      rw [← sum_range (fun j => P i j ω * c j)]
      simp only [P, sum_mul]
      rw [sum_comm]
      unfold cross
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun τ hτ => ?_
      rw [← herr τ (mem_range.1 hτ), hreg i i.2 τ (mem_range.1 hτ), mul_sub, mul_sum]
      congr 1; exact sum_congr rfl fun j _ => by ring
    have hlow : ∀ b : Fin L → ℝ, lam * ∑ i, b i ^ 2 ≤ ∑ i, ∑ j, b i * b j * Γ i j := fun b => by
      let b' : ℕ → ℝ := fun i => if hi : i < L then b ⟨i, hi⟩ else 0
      have hb' : ∀ i : Fin L, b' i = b i := fun i => by simp [b']
      have := gram_lower hc hh L b'
      rw [sum_range, sum_range] at this
      simp only [sum_range, hb'] at this
      set Q := ∑ i : Fin L, ∑ j : Fin L, b i * b j *
        ∑' n, delay ((i : ℕ) + 1) (resp c) n * delay ((j : ℕ) + 1) (resp c) n
      have e1 : ∑ i, ∑ j, b i * b j * Γ i j = n * v * Q := by
        simp only [Q, mul_sum, Γ, u]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun k => by ring
      have hQ0 : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have hQ : ∑ i, b i ^ 2 ≤ 4 * Q := by
        have h5 : 0 ≤ Q := by
          by_contra hneg
          have : (1 + s) ^ 2 * Q < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.1 hneg)
          linarith
        have : (1 + s) ^ 2 ≤ 4 := by nlinarith
        nlinarith
      rw [e1, hlam]
      calc _ = n * v / 4 * ∑ i, b i ^ 2 := rfl
        _ ≤ n * v / 4 * (4 * Q) := mul_le_mul_of_nonneg_left hQ (by positivity)
        _ = _ := by ring
    have hE : ∑ i, ∑ j, (gram L T x i j - Γ i j) ^ 2 ≤ (lam / 2) ^ 2 := by simp only [hG]; exact g1
    have hsol := solve_error (g := cross L T x) (c := fun j : Fin L => c j) (r := fun i => R i ω) hlam0 hlow hE hr
    -- size of the residual
    have hμ : ∀ i, μ i ^ 2 ≤ (n * v * (ϱ * H ^ 2)) ^ 2 := fun i => by
      refine sq_le_sq' ?_ ?_ <;>
      · have h5 := abs_le.1 (errW_inner (L := L) hh hϱ i)
        have h6 : 0 < (n : ℝ) * v := by positivity
        simp only [μ, u, e]
        nlinarith [mul_le_mul_of_nonneg_left h5.1 h6.le, mul_le_mul_of_nonneg_left h5.2 h6.le]
    have hR2 : ∑ i : Fin L, R i ω ^ 2 ≤ 2 * (M * L * n * v ^ 2) + 2 * (L * (n * v * (ϱ * H ^ 2)) ^ 2) := by
      calc _ ≤ ∑ i : Fin L, (2 * (R i ω - μ i) ^ 2 + 2 * (n * v * (ϱ * H ^ 2)) ^ 2) := sum_le_sum fun i _ => by
            nlinarith [hμ i, sq_nonneg (R i ω - 2 * μ i)]
        _ = 2 * F₂ ω + 2 * (L * (n * v * (ϱ * H ^ 2)) ^ 2) := by
            rw [sum_add_distrib, ← mul_sum]; simp only [F₂, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := by linarith
    have hD : ∑ i, (solve (gram L T x) (cross L T x) i - c i) ^ 2 ≤ 128 * L * (M / n + ϱ ^ 2 * H ^ 4) := by
      refine hsol.trans ((mul_le_mul_of_nonneg_left hR2 (by positivity)).trans (le_of_eq ?_))
      rw [hlam]; field_simp; ring
    exact hD
  calc _ ≤ _ := measure_mono hsub
    _ ≤ (news v {ω | (lam / 2) ^ 2 < F₁ ω} + news v {ω | M * L * n * v ^ 2 < F₂ ω}) + 0 := by
        refine (measure_union_le _ _).trans ?_
        rw [hnull]; gcongr; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal p + ENNReal.ofReal p := by rw [add_zero]; exact add_le_add b₁ b₂
    _ = _ := by rw [← ENNReal.ofReal_add hp hp]; congr 1; ring

/-- Lag coefficients with `Σ|c_j| ≤ 1 - 𝔪`, sum `S`, and tails at most `Q r̄^L`. -/
structure InClass (m rbar Q : ℝ) (c : ℕ → ℝ) (S : ℝ) : Prop where
  l1 : ∀ N, ∑ j ∈ range N, |c j| ≤ 1 - m
  sum : HasSum c S
  tail : ∀ L, 0 < L → ∀ N, ∑ j ∈ range N, |if j < L then 0 else c j| ≤ Q * rbar ^ L

/-- The class of `n:passiveupper` is of this form. -/
lemma inClass_coef {a κ rbar Wbar m : ℝ} {M : ℝ →₀ ℝ} (h : Admissible a κ M) (hr0 : 0 < rbar) (hr1 : rbar < 1)
    (hr : ∀ r ∈ M.support, r ≤ rbar) (hW : (M.sum fun _ w => w) ≤ Wbar) (hS : budget a κ M ≤ 1 - m) :
    InClass m rbar (κ * Wbar / (1 - rbar)) (coef a κ M) (budget a κ M) :=
  ⟨fun N => (coef_l1 h N).trans hS, coef_hasSum h, fun _ hL N => coef_tail h hr1 hr0 hr hW hL N⟩

/-- Number of lags for accuracy `ε`. -/
noncomputable def lagsE (rbar ε : ℝ) : ℕ := ⌈4 * Real.log (1 / ε) / (-Real.log rbar)⌉₊ + 1

lemma mul_pow_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : n * x ^ n ≤ 1 / (1 - x) := by
  have h : ∑ _k ∈ range n, x ^ n ≤ ∑ k ∈ range n, x ^ k :=
    sum_le_sum fun k hk => pow_le_pow_of_le_one h0 h1.le (mem_range.1 hk).le
  rw [sum_const, card_range, nsmul_eq_mul] at h
  refine h.trans ?_
  rw [one_div]
  exact sum_le_hasSum _ (fun k _ => pow_nonneg h0 k) (hasSum_geometric_of_lt_one h0 h1)

lemma lagsE_ge {rbar ε : ℝ} (hr0 : 0 < rbar) (hr1 : rbar < 1) (hε : 0 < ε) {J : ℕ} (h : ε ^ 4 ≤ rbar ^ J) :
    J ≤ lagsE rbar ε := by
  have hl : 0 < -Real.log rbar := neg_pos.2 (Real.log_neg hr0 hr1)
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h1
  have h2 : (J : ℝ) ≤ 4 * Real.log (1 / ε) / (-Real.log rbar) := by
    rw [le_div_iff₀ hl, one_div, Real.log_inv]; push_cast at h1; linarith
  have : (J : ℝ) ≤ ⌈4 * Real.log (1 / ε) / (-Real.log rbar)⌉₊ := h2.trans (Nat.le_ceil _)
  exact (by exact_mod_cast this : J ≤ _).trans (Nat.le_succ _)

set_option maxHeartbeats 400000 in
/-- **Record length for accuracy `ε`.**  `C` and `ε₀` depend on `(𝔪, r̄, Q)` only. -/
theorem coef_len {m rbar Q : ℝ} (hm : 0 < m) (hr0 : 0 < rbar) (hr1 : rbar < 1) (hQ : 0 < Q) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ Real.exp (-1) ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ β, 0 < β → β ≤ 1 → ∀ T : ℕ,
      C * (1 / ε ^ 2) * (1 / β) * Real.log (1 / ε) ^ 2 ≤ T → ∀ c S, InClass m rbar Q c S → ∀ v : ℝ≥0, v ≠ 0 →
      passiveLaw c v T {x | ¬ ((∀ i, |coefHat (lagsE rbar ε) T x i - c i| ≤ ε) ∧
        |budgetHat (lagsE rbar ε) T x - S| ≤ ε)} ≤ ENNReal.ofReal (2 * β) := by
  have hK := K0_pos
  set H := 1 / m with hH
  have hH0 : 0 < H := by positivity
  set l := -Real.log rbar with hl
  have hl0 : 0 < l := by rw [hl]; exact neg_pos.2 (Real.log_neg hr0 hr1)
  set C₁ := 4 / l + 2 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set y := √rbar with hy
  have hy0 : 0 < y := Real.sqrt_pos.2 hr0
  have hy1 : y < 1 := by rw [hy, Real.sqrt_lt' one_pos]; simpa using hr1
  have hyy : y ^ 2 = rbar := Real.sq_sqrt hr0.le
  have hy2 : 0 < 1 - y := by linarith
  set Y := Q / (1 - y) with hY
  have hY0 : 0 < Y := by positivity
  -- constants
  set G := 1024 * H ^ 4 * Y ^ 2 + 2 * Y + 1 with hG
  have hG0 : 0 < G := by positivity
  set B := 2 + (128 + 8192) * H ^ 4 * K0 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B * C₁ ^ 2, min (Real.exp (-1)) (1 / G), by positivity, by positivity, min_le_left _ _, ?_⟩
  intro ε hε hε0 β hβ hβ1 T hT c S hc v hv
  have hεe : ε ≤ Real.exp (-1) := hε0.trans (min_le_left _ _)
  have hεG : ε * G ≤ 1 := by
    have := hε0.trans (min_le_right _ _); rwa [le_div_iff₀ hG0] at this
  have hε1 : ε ≤ 1 := hεe.trans (by simp)
  have hlog : 1 ≤ Real.log (1 / ε) := by
    rw [one_div, Real.log_inv, le_neg, ← Real.log_exp (-1)]
    exact Real.log_le_log hε hεe
  set lg := Real.log (1 / ε) with hlg
  set L := lagsE rbar ε with hLdef
  have hL0 : 0 < L := Nat.succ_pos _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hL0' : (0 : ℝ) < L := by linarith
  have eL : (L : ℝ) = ⌈4 * lg / l⌉₊ + 1 := by rw [hLdef]; unfold lagsE; push_cast; rfl
  have hLlo : 4 * lg / l ≤ L := by rw [eL]; have := Nat.le_ceil (4 * lg / l); linarith
  have hLhi : (L : ℝ) ≤ C₁ * lg := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 4 * lg / l by positivity)).le
    rw [eL, hC₁, add_mul, div_mul_eq_mul_div]; linarith
  -- the omitted lags
  have hyL : y ^ L ≤ ε ^ 2 := by
    have h1 : y ^ L = Real.exp (-(l / 2 * L)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hy0, hy, Real.log_sqrt hr0.le, hl]; congr 1; ring
    have h2 : ε ^ 2 = Real.exp (-(2 * lg)) := by
      rw [hlg, one_div, Real.log_inv, show -(2 * -Real.log ε) = Real.log ε + Real.log ε by ring, Real.exp_add,
        Real.exp_log hε, sq]
    rw [h1, h2]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ hl0] at hLlo; linarith
  set ϱ := Q * rbar ^ L with hϱdef
  have hϱ0 : 0 < ϱ := by positivity
  have hLϱ : L * ϱ ≤ Y * ε ^ 2 := by
    have h1 := mul_pow_le hy0.le hy1 L
    have h2 : (L : ℝ) * ϱ = Q * (L * y ^ L) * y ^ L := by rw [hϱdef, ← hyy, ← pow_mul, two_mul, pow_add]; ring
    rw [h2]
    calc _ ≤ Q * (1 / (1 - y)) * ε ^ 2 := by gcongr
      _ = _ := by rw [hY]; ring
  have hϱY : ϱ ≤ Y * ε ^ 2 := (le_mul_of_one_le_left hϱ0.le hL1).trans hLϱ
  -- sample size
  have hbig : B * (L : ℝ) ^ 2 ≤ β * ε ^ 2 * T := by
    have h1 : (L : ℝ) ^ 2 ≤ C₁ ^ 2 * lg ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hLhi 2
    have h2 : B * C₁ ^ 2 * lg ^ 2 ≤ β * ε ^ 2 * T := by
      have h3 := mul_le_mul_of_nonneg_left hT (show 0 ≤ β * ε ^ 2 by positivity)
      refine le_trans (le_of_eq ?_) h3
      field_simp
    calc _ ≤ B * (C₁ ^ 2 * lg ^ 2) := mul_le_mul_of_nonneg_left h1 hB0.le
      _ ≤ _ := by linarith
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hbT : β * ε ^ 2 * T ≤ β * T :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hβ.le hε2) hT0
  have hbT' : β * T ≤ T := mul_le_of_le_one_left hT0 hβ1
  have hrest : 0 ≤ H ^ 4 * K0 := by positivity
  have hBa : 2 ≤ B := by rw [hB]; linarith
  have hBb : 128 * H ^ 4 * K0 ≤ B := by rw [hB]; linarith
  have hBc : 8192 * H ^ 4 * K0 ≤ B := by rw [hB]; linarith
  have hHY : 0 ≤ 1024 * H ^ 4 * Y ^ 2 := by positivity
  have hGa : 1024 * H ^ 4 * Y ^ 2 * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show 1024 * H ^ 4 * Y ^ 2 ≤ G by rw [hG]; linarith) hε.le).trans (by rwa [mul_comm])
  have hGb : 2 * Y * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show 2 * Y ≤ G by rw [hG]; linarith) hε.le).trans (by rwa [mul_comm])
  have h2L : 2 * (L : ℝ) ≤ T := by
    have h1 : 2 * (L : ℝ) ^ 2 ≤ B * L ^ 2 := mul_le_mul_of_nonneg_right hBa (sq_nonneg _)
    have h3 : (L : ℝ) ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hL0'.le hL1
    linarith
  have hLT : L < T := by have : (L : ℝ) < T := by linarith
                         exact_mod_cast this
  have hn : (T : ℝ) / 2 ≤ (T - L : ℕ) := by rw [Nat.cast_sub hLT.le]; linarith
  set n : ℝ := ((T - L : ℕ) : ℝ) with hndef
  have hn0 : 0 < n := by linarith
  have hrow : 64 * (L : ℝ) ^ 2 * H ^ 4 * K0 ≤ β * n := by
    have h1 : 128 * H ^ 4 * K0 * (L : ℝ) ^ 2 ≤ B * L ^ 2 :=
      mul_le_mul_of_nonneg_right hBb (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left hn hβ.le
    linarith
  set A := 4 * H ^ 4 * K0 / β with hA
  have hA0 : 0 < A := by positivity
  have hh : ∀ N, ∑ j ∈ range N, |resp c j| ≤ H := fun N => by
    have := resp_l1 hc.l1 (by linarith) N
    rwa [sub_sub_cancel] at this
  have main := coefHat_error hv hc.l1 (by linarith) hh hL0 hLT (hc.tail L hL0) hA0 hβ.le hrow
    (by rw [hA]; field_simp; exact le_rfl)
  refine (measure_mono fun x hx => ?_).trans main
  by_contra hcon
  have hcon' : ∑ i, (coefHat L T x i - c i) ^ 2 ≤ 128 * L * (A / n + ϱ ^ 2 * H ^ 4) := not_lt.1 hcon
  have key : L * ∑ i, (coefHat L T x i - c i) ^ 2 ≤ (ε / 2) ^ 2 := by
    have h1 : 128 * (L : ℝ) ^ 2 * (A / n) ≤ ε ^ 2 / 8 := by
      have h3 : 8192 * H ^ 4 * K0 * (L : ℝ) ^ 2 ≤ β * ε ^ 2 * T :=
        (mul_le_mul_of_nonneg_right hBc (sq_nonneg _)).trans hbig
      have h4 : β * ε ^ 2 * T ≤ 2 * (β * ε ^ 2 * n) := by
        have := mul_le_mul_of_nonneg_left hn (show 0 ≤ β * ε ^ 2 by positivity); linarith
      rw [hA, show 128 * (L : ℝ) ^ 2 * (4 * H ^ 4 * K0 / β / n) = 512 * H ^ 4 * K0 * L ^ 2 / (β * n) by
        field_simp; ring, div_le_iff₀ (by positivity)]
      linarith
    have h2 : 128 * (L : ℝ) ^ 2 * (ϱ ^ 2 * H ^ 4) ≤ ε ^ 2 / 8 := by
      have h3 : (L * ϱ) ^ 2 ≤ (Y * ε ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hLϱ 2
      calc 128 * (L : ℝ) ^ 2 * (ϱ ^ 2 * H ^ 4) = 128 * H ^ 4 * (L * ϱ) ^ 2 := by ring
        _ ≤ 128 * H ^ 4 * (Y * ε ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 1024 * H ^ 4 * Y ^ 2 * ε * ε * (ε ^ 2 / 8) := by ring
        _ ≤ 1 * 1 * (ε ^ 2 / 8) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hGa hε1 hε.le zero_le_one) (by positivity)
        _ = _ := by ring
    calc _ ≤ L * (128 * L * (A / n + ϱ ^ 2 * H ^ 4)) := mul_le_mul_of_nonneg_left hcon' (by positivity)
      _ = 128 * (L : ℝ) ^ 2 * (A / n) + 128 * (L : ℝ) ^ 2 * (ϱ ^ 2 * H ^ 4) := by ring
      _ ≤ _ := by linarith
  have hS0 : 0 ≤ ∑ i, (coefHat L T x i - c i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine hx ⟨fun i => ?_, ?_⟩
  · have h1 : (coefHat L T x i - c i) ^ 2 ≤ ∑ i, (coefHat L T x i - c i) ^ 2 :=
      single_le_sum (f := fun i => (coefHat L T x i - c i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have h2 : (coefHat L T x i - c i) ^ 2 ≤ (ε / 2) ^ 2 := (h1.trans (le_mul_of_one_le_left hS0 hL1)).trans key
    exact (abs_le_of_sq_le_sq h2 (by positivity)).trans (by linarith)
  · have hsumD : |∑ i, (coefHat L T x i - c i)| ≤ ε / 2 := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin L => (1 : ℝ)) fun i => coefHat L T x i - c i
      simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      exact this.trans key
    have htail : |∑ i : Fin L, c i - S| ≤ ϱ := by
      rw [← sum_range (fun j => c j)]
      have h5 : HasSum (fun j => if j < L then 0 else c j) (S - ∑ j ∈ range L, c j) := by
        have h6 := hc.sum.sub (hasSum_sum_of_ne_finset_zero (s := range L) (f := fun j => if j < L then c j else 0)
          fun j hj => ite_eq_right (by simpa using hj))
        have h7 : ∑ j ∈ range L, (if j < L then c j else 0) = ∑ j ∈ range L, c j :=
          sum_congr rfl fun j hj => ite_eq_left (mem_range.1 hj)
        rw [h7] at h6
        exact h6.congr_fun fun j => by split_ifs <;> ring
      rw [abs_sub_comm, ← h5.tsum_eq]
      have h8 := summable_of_l1 (hc.tail L hL0)
      calc _ ≤ ∑' j, |if j < L then 0 else c j| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun j => if j < L then 0 else c j)
              (by simpa only [Real.norm_eq_abs] using h8)
        _ ≤ _ := Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (hc.tail L hL0)
    have e1 : budgetHat L T x - S = ∑ i, (coefHat L T x i - c i) + (∑ i : Fin L, c i - S) := by
      rw [budgetHat_eq, sum_sub_distrib]; ring
    have h9 : ϱ ≤ ε / 2 := by
      have h10 := mul_le_mul_of_nonneg_right hGb hε.le
      have h11 : Y * ε ^ 2 = 2 * Y * ε * ε / 2 := by ring
      linarith
    rw [e1]
    exact (abs_add_le _ _).trans (by linarith)

/-- Accuracy used with a record of length `T`. -/
noncomputable def acc (C : ℝ) (T : ℕ) : ℝ := C * (Real.log T / √T)

/-- **The rate.**  For every `β` there are `C` and `T₀` such that for `T ≥ T₀` every fitted coefficient and their sum are
within `C (log T)/√T` with probability at least `1 - 2β`.  At least `log T/(2 log(1/r̄)) + J` lags are fitted. -/
theorem coef_rate {m rbar Q : ℝ} (hm : 0 < m) (hr0 : 0 < rbar) (hr1 : rbar < 1) (hQ : 0 < Q) (J : ℕ) {β : ℝ}
    (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ, 3 ≤ T₀ ∧ ∀ T ≥ T₀,
      ⌈Real.log T / (2 * -Real.log rbar)⌉₊ + J ≤ lagsE rbar (acc C T) ∧ 0 < acc C T ∧ acc C T ≤ 1 ∧
      ∀ c S, InClass m rbar Q c S → ∀ v : ℝ≥0, v ≠ 0 →
      passiveLaw c v T {x | ¬ ((∀ i, |coefHat (lagsE rbar (acc C T)) T x i - c i| ≤ acc C T) ∧
        |budgetHat (lagsE rbar (acc C T)) T x - S| ≤ acc C T)} ≤ ENNReal.ofReal (2 * β) := by
  obtain ⟨C, ε₀, hC, hε, hεe, H⟩ := coef_len hm hr0 hr1 hQ
  set C' := max 1 (√(C / β)) with hC'
  have hC1 : 1 ≤ C' := le_max_left _ _
  have hC2 : C ≤ C' ^ 2 * β := by
    have h1 : √(C / β) ^ 2 ≤ C' ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    rwa [Real.sq_sqrt (by positivity), div_le_iff₀ hβ] at h1
  have hl0 : 0 < -Real.log rbar := neg_pos.2 (Real.log_neg hr0 hr1)
  -- `acc ≤ r̄^{J+1} T^{-1/4}` and `acc ≤ ε₀` eventually
  have hev : ∀ᶠ T : ℕ in Filter.atTop, Real.log T ≤ min ε₀ (rbar ^ (J + 1)) / C' * (T : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := (isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).comp_tendsto tendsto_natCast_atTop_atTop
    filter_upwards [h1.def (c := min ε₀ (rbar ^ (J + 1)) / C') (by positivity)] with T hT
    simp only [Function.comp, Real.norm_eq_abs] at hT
    rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _)] at hT
    exact (le_abs_self _).trans hT
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨C', by positivity, max T₁ 3, le_max_right _ _, fun T hT => ?_⟩
  have hT3 : (3 : ℝ) ≤ T := by exact_mod_cast (le_max_right _ _).trans hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hlog : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hT3
  have hsT : 0 < √(T : ℝ) := Real.sqrt_pos.2 hT0
  set ε := acc C' T with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; unfold acc; positivity
  set q := (T : ℝ) ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hT0 _
  have hq1 : 1 ≤ q := Real.one_le_rpow (by linarith) (by norm_num)
  have hqq : √(T : ℝ) = q * q := by rw [hq, ← Real.rpow_add hT0, Real.sqrt_eq_rpow]; norm_num
  have hεq : ε * q ≤ min ε₀ (rbar ^ (J + 1)) := by
    have h1 := hT₁ T ((le_max_left _ _).trans hT)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
    have h2 : ε * q = Real.log T * C' / q := by rw [hεdef]; unfold acc; rw [hqq]; field_simp
    rw [h2, div_le_iff₀ hq0]; exact h1
  have hεle : ε ≤ min ε₀ (rbar ^ (J + 1)) := le_trans (by nlinarith) hεq
  have hε0 : ε ≤ ε₀ := hεle.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (hε0.trans hεe).trans (by simp)
  refine ⟨?_, hεpos, hε1, fun c S hc v hv => H ε hεpos hε0 β hβ hβ1 T ?_ c S hc v hv⟩
  · refine lagsE_ge hr0 hr1 hεpos ?_
    have h1 : (ε * q) ^ 4 ≤ rbar ^ (J + 1) := by
      have h3 : ε * q ≤ 1 := (hεq.trans (min_le_left _ _)).trans (hεe.trans (by simp))
      calc _ ≤ (ε * q) ^ 1 := pow_le_pow_of_le_one (by positivity) h3 (by norm_num)
        _ ≤ _ := by rw [pow_one]; exact hεq.trans (min_le_right _ _)
    have h2 : q ^ 4 = T := by rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le]; norm_num
    have h4 : 1 / (T : ℝ) ≤ rbar ^ (⌈Real.log T / (2 * -Real.log rbar)⌉₊ - 1 : ℕ) := by
      have h5 : ((⌈Real.log T / (2 * -Real.log rbar)⌉₊ - 1 : ℕ) : ℝ) ≤ Real.log T / (2 * -Real.log rbar) := by
        have h6 := Nat.ceil_lt_add_one (show 0 ≤ Real.log T / (2 * -Real.log rbar) by positivity)
        have h7 : 1 ≤ ⌈Real.log T / (2 * -Real.log rbar)⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
        rw [Nat.cast_sub h7]; push_cast; linarith
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr0, one_div, ← Real.exp_log hT0, ← Real.exp_neg, Real.exp_log hT0]
      refine Real.exp_le_exp.2 ?_
      rw [le_div_iff₀ (by positivity)] at h5
      nlinarith
    have h7 : 1 ≤ ⌈Real.log T / (2 * -Real.log rbar)⌉₊ := Nat.one_le_ceil_iff.2 (by positivity)
    rw [mul_pow, h2] at h1
    calc ε ^ 4 = ε ^ 4 * T * (1 / T) := by field_simp
      _ ≤ rbar ^ (J + 1) * rbar ^ (⌈Real.log T / (2 * -Real.log rbar)⌉₊ - 1 : ℕ) := by gcongr
      _ = _ := by rw [← pow_add]; congr 1; omega
  · have h1 : 1 / ε ^ 2 = T / (C' ^ 2 * Real.log T ^ 2) := by
      rw [hεdef]; unfold acc; rw [mul_pow, div_pow, Real.sq_sqrt hT0.le]; field_simp
    have h2 : Real.log (1 / ε) ≤ Real.log T := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hεpos, hεdef]; unfold acc
      have h3 : √(T : ℝ) * √T = T := Real.mul_self_sqrt hT0.le
      have h4 : 1 ≤ √(T : ℝ) := by rw [Real.one_le_sqrt]; linarith
      have h5 : (T : ℝ) * (C' * (Real.log T / √T)) = C' * Real.log T * √T := by
        rw [show (T : ℝ) * (C' * (Real.log T / √T)) = C' * Real.log T * (T / √T) by ring, Real.div_sqrt]
      rw [h5]
      have h6 : 1 ≤ C' * Real.log T := by nlinarith
      nlinarith
    have h3 : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hεpos]; linarith)
    have h4 : Real.log (1 / ε) ^ 2 ≤ Real.log T ^ 2 := pow_le_pow_left₀ h3 h2 2
    rw [h1]
    calc _ ≤ C * (T / (C' ^ 2 * Real.log T ^ 2)) * (1 / β) * Real.log T ^ 2 := by gcongr
      _ = T * (C / (C' ^ 2 * β)) := by field_simp
      _ ≤ T * 1 := by gcongr; rw [div_le_one (by positivity)]; exact hC2
      _ = T := mul_one _

end V77Lags

#print axioms V77Lags.coefHat_error
#print axioms V77Lags.coef_len
#print axioms V77Lags.coef_rate
