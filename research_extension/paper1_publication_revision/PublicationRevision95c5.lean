import Mathlib

/-!
# Paper 1, revision 95c, part 5: Theorem S9.1 (`n:minimax`)

Revision 12 proves part (i) for a cost whose invariance is assumed on all of `ℝ^K`, and part (ii) for a strictly convex
cost. Here the cost is convex, continuous and permutation invariant on `[0,1]^K` only, the permutation average is the
printed `1/K!` sum, the minimax and Bayes policies are derived, and part (ii) is proved for either printed condition,
with contributions of any sign. The two extensions the text states after the theorem (price-contingent policies and
losses equal to `+∞` above a ceiling) are at the end.
-/

namespace Paper1Revision95C

open Finset Set MeasureTheory

/-- The budget `a + ∑ θ_c u_{π(c)}` after the label-based policy `θ` under the labeling `π`. -/
def budget {K : ℕ} (a : ℝ) (u θ : Fin K → ℝ) (π : Equiv.Perm (Fin K)) : ℝ := a+∑ c, θ c*u (π c)

theorem perm_sum_const {K : ℕ} (u : Fin K → ℝ) (c c' : Fin K) :
    ∑ σ : Equiv.Perm (Fin K), u (σ c) = ∑ σ : Equiv.Perm (Fin K), u (σ c') := by
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap c c')) _ _ fun σ => ?_
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right]

/-- The policies `[0, 1]^K`. -/
def Box (K : ℕ) : Set (Fin K → ℝ) := Set.Icc 0 1

/-- The hypotheses of Theorem S9.1: at least one group, a convex loss, and a cost that is continuous, convex and
permutation invariant on `[0, 1]^K`. -/
structure PolicyProblem {K : ℕ} (l : ℝ → ℝ) (C : (Fin K → ℝ) → ℝ) : Prop where
  K0 : 0 < K
  l_convex : ConvexOn ℝ Set.univ l
  C_convex : ConvexOn ℝ (Box K) C
  C_cont : ContinuousOn C (Box K)
  C_perm : ∀ θ ∈ Box K, ∀ σ : Equiv.Perm (Fin K), C (fun c => θ (σ c)) = C θ

/-- The mean `θ̄` of a policy. -/
noncomputable def mean {K : ℕ} (θ : Fin K → ℝ) : ℝ := (∑ c, θ c)/K

/-- The average of the loss over the `K!` labelings, plus the cost. -/
noncomputable def averageLoss {K : ℕ} (a : ℝ) (u : Fin K → ℝ) (l : ℝ → ℝ) (C : (Fin K → ℝ) → ℝ) (θ : Fin K → ℝ) : ℝ :=
  1/(K.factorial:ℝ)*∑ π : Equiv.Perm (Fin K), l (budget a u θ π)+C θ

/-- The largest loss over the labelings, plus the cost. -/
noncomputable def worstLoss {K : ℕ} (a : ℝ) (u : Fin K → ℝ) (l : ℝ → ℝ) (C : (Fin K → ℝ) → ℝ) (θ : Fin K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun π : Equiv.Perm (Fin K) => l (budget a u θ π))+C θ

/-- The loss of the uniform policy `t1`. -/
noncomputable def uniformLoss {K : ℕ} (a : ℝ) (u : Fin K → ℝ) (l : ℝ → ℝ) (C : (Fin K → ℝ) → ℝ) (t : ℝ) : ℝ :=
  l (a+t*∑ d, u d)+C (fun _ => t)

section Minimax

variable {K : ℕ} {a : ℝ} {u : Fin K → ℝ} {l : ℝ → ℝ} {C : (Fin K → ℝ) → ℝ}

theorem box_perm {θ : Fin K → ℝ} (hθ : θ ∈ Box K) (σ : Equiv.Perm (Fin K)) : (fun c => θ (σ c)) ∈ Box K :=
  ⟨fun c => hθ.1 (σ c), fun c => hθ.2 (σ c)⟩

theorem const_mem_box {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : (fun _ => t) ∈ Box K := ⟨fun _ => ht.1, fun _ => ht.2⟩

theorem mean_mem (hK : 0 < K) {θ : Fin K → ℝ} (hθ : θ ∈ Box K) : mean θ ∈ Set.Icc (0:ℝ) 1 := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  refine ⟨div_nonneg (Finset.sum_nonneg fun c _ => hθ.1 c) hk.le, (div_le_one hk).mpr ?_⟩
  calc ∑ c, θ c ≤ ∑ _c : Fin K, (1:ℝ) := Finset.sum_le_sum fun c _ => hθ.2 c
    _ = K := by simp

theorem budget_uniform (t : ℝ) (σ : Equiv.Perm (Fin K)) : budget a u (fun _ => t) σ = a+t*∑ d, u d := by
  unfold budget; rw [← Finset.mul_sum, Equiv.sum_comp σ u]

theorem factorial_weights : ∑ _π : Equiv.Perm (Fin K), 1/(K.factorial:ℝ) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_self]
  exact_mod_cast K.factorial_ne_zero

theorem factorial_pos : 0 < 1/(K.factorial:ℝ) := by have := K.factorial_pos; positivity

theorem mean_budget (hK : 0 < K) (θ : Fin K → ℝ) :
    ∑ π : Equiv.Perm (Fin K), (1/(K.factorial:ℝ)) • budget a u θ π = a+mean θ*∑ d, u d := by
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have h1 (c : Fin K) : ∑ π : Equiv.Perm (Fin K), (1/(K.factorial:ℝ))*u (π c) = (∑ d, u d)/K := by
    rw [eq_div_iff hk.ne']
    have h2 (c' : Fin K) : ∑ π : Equiv.Perm (Fin K), u (π c') = ∑ π : Equiv.Perm (Fin K), u (π c) :=
      perm_sum_const u c' c
    have h3 : ∑ c' : Fin K, ∑ π : Equiv.Perm (Fin K), u (π c') = (K.factorial:ℝ)*∑ d, u d := by
      rw [Finset.sum_comm]
      simp_rw [Equiv.sum_comp]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [h2] at h3
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    rw [← Finset.mul_sum]
    have h4 : (K.factorial:ℝ) ≠ 0 := by exact_mod_cast K.factorial_ne_zero
    field_simp
    linarith
  simp only [smul_eq_mul, budget, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, factorial_weights, one_mul]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ c, ∑ π : Equiv.Perm (Fin K), 1/(K.factorial:ℝ)*(θ c*u (π c)) =
        ∑ c, θ c*((∑ d, u d)/K) := Finset.sum_congr rfl fun c _ => by
          rw [← h1 c, Finset.mul_sum]; exact Finset.sum_congr rfl fun π _ => by ring
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; unfold mean; ring

theorem mean_policy (hK : 0 < K) (θ : Fin K → ℝ) :
    ∑ π : Equiv.Perm (Fin K), (1/(K.factorial:ℝ)) • (fun c => θ (π c)) = fun _ => mean θ := by
  funext c
  rw [Finset.sum_apply]
  have h := mean_budget (a := 0) (u := fun d => if d = c then (1:ℝ) else 0) hK θ
  rw [Finset.sum_ite_eq' Finset.univ c (fun _ => (1:ℝ)), ite_eq_left (Finset.mem_univ c), mul_one, zero_add] at h
  rw [← h, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin K)))]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, budget, zero_add, Equiv.inv_apply]
  congr 1
  rw [Finset.sum_eq_single (π⁻¹ c)]
  · simp
  · intro d _ hd
    have : π d ≠ c := fun h => hd (by rw [← h]; exact (Equiv.symm_apply_apply π d).symm)
    rw [ite_eq_right this, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Two labels with different policies and two groups with different contributions give two labelings with different
budgets. -/
theorem budget_swap {θ : Fin K → ℝ} {c c' : Fin K} (hθ : θ c ≠ θ c') (hu : Function.Injective u) :
    budget a u θ (Equiv.refl _) ≠ budget a u θ (Equiv.swap c c') := by
  have hcc : c ≠ c' := fun h => hθ (by rw [h])
  have h : budget a u θ (Equiv.refl _)-budget a u θ (Equiv.swap c c') = (θ c-θ c')*(u c-u c') := by
    unfold budget
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    have e (d : Fin K) : θ d*u ((Equiv.refl _) d)-θ d*u (Equiv.swap c c' d) =
        (if d = c then θ c*(u c-u c') else 0)+(if d = c' then θ c'*(u c'-u c) else 0) := by
      by_cases h1 : d = c
      · subst h1; simp [hcc]; ring
      · by_cases h2 : d = c'
        · subst h2; simp [h1]; ring
        · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp_rw [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  intro h0
  rw [h0, sub_self] at h
  rcases mul_eq_zero.mp h.symm with h1 | h1
  · exact hθ (sub_eq_zero.mp h1)
  · exact hcc (hu (sub_eq_zero.mp h1))

/-- The interval of budgets printed in part (ii). -/
def budgetRange (a : ℝ) (u : Fin K → ℝ) : Set ℝ := Set.Icc (a+∑ d, min 0 (u d)) (a+∑ d, max 0 (u d))

theorem budget_mem {θ : Fin K → ℝ} (hθ : θ ∈ Box K) (π : Equiv.Perm (Fin K)) : budget a u θ π ∈ budgetRange a u := by
  unfold budget budgetRange
  rw [← Equiv.sum_comp π (fun d => min 0 (u d)), ← Equiv.sum_comp π (fun d => max 0 (u d))]
  constructor <;> refine (add_le_add_iff_left a).mpr (Finset.sum_le_sum fun c _ => ?_)
  · have h1 : (0:ℝ) ≤ θ c := hθ.1 c
    have h2 : θ c ≤ 1 := hθ.2 c
    rcases le_total 0 (u (π c)) with h | h
    · rw [min_eq_left h]; positivity
    · rw [min_eq_right h]; nlinarith
  · have h1 : (0:ℝ) ≤ θ c := hθ.1 c
    have h2 : θ c ≤ 1 := hθ.2 c
    rcases le_total 0 (u (π c)) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

/-- For nonnegative contributions the interval is `[a, a + U]`. -/
theorem budgetRange_nonneg (hu : ∀ d, 0 ≤ u d) : budgetRange a u = Set.Icc a (a+∑ d, u d) := by
  unfold budgetRange
  simp_rw [min_eq_left (hu _), max_eq_right (hu _), Finset.sum_const_zero, add_zero]

theorem average_le_worst (θ : Fin K → ℝ) : averageLoss a u l C θ ≤ worstLoss a u l C θ := by
  unfold averageLoss worstLoss
  refine (add_le_add_iff_right _).mpr ?_
  rw [Finset.mul_sum]
  calc ∑ π : Equiv.Perm (Fin K), 1/(K.factorial:ℝ)*l (budget a u θ π) ≤ ∑ _π : Equiv.Perm (Fin K),
        1/(K.factorial:ℝ)*Finset.univ.sup' Finset.univ_nonempty (fun π => l (budget a u θ π)) :=
        Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun π => l (budget a u θ π)) (Finset.mem_univ π)) factorial_pos.le
    _ = _ := by rw [← Finset.sum_mul, factorial_weights, one_mul]

theorem uniform_losses (t : ℝ) : averageLoss a u l C (fun _ => t) = uniformLoss a u l C t ∧
    worstLoss a u l C (fun _ => t) = uniformLoss a u l C t := by
  constructor
  · unfold averageLoss uniformLoss
    simp_rw [budget_uniform]
    rw [Finset.mul_sum, ← Finset.sum_mul, factorial_weights, one_mul]
  · unfold worstLoss uniformLoss
    simp_rw [budget_uniform, Finset.sup'_const]

variable (h : PolicyProblem l C)
include h

theorem loss_jensen {θ : Fin K → ℝ} :
    l (a+mean θ*∑ d, u d) ≤ 1/(K.factorial:ℝ)*∑ π : Equiv.Perm (Fin K), l (budget a u θ π) := by
  have h1 := h.l_convex.map_sum_le (t := Finset.univ) (w := fun _ : Equiv.Perm (Fin K) => 1/(K.factorial:ℝ))
    (p := fun π => budget a u θ π) (fun _ _ => factorial_pos.le) factorial_weights fun _ _ => Set.mem_univ _
  rw [mean_budget h.K0, ← Finset.smul_sum, smul_eq_mul] at h1
  exact h1

theorem cost_jensen {θ : Fin K → ℝ} (hθ : θ ∈ Box K) : C (fun _ => mean θ) ≤ C θ := by
  have h1 := h.C_convex.map_sum_le (t := Finset.univ) (w := fun _ : Equiv.Perm (Fin K) => 1/(K.factorial:ℝ))
    (p := fun π c => θ (π c)) (fun _ _ => factorial_pos.le) factorial_weights fun π _ => box_perm hθ π
  rw [mean_policy h.K0] at h1
  simp_rw [h.C_perm θ hθ, smul_eq_mul, ← Finset.sum_mul, factorial_weights, one_mul] at h1
  exact h1

theorem uniform_le_average {θ : Fin K → ℝ} (hθ : θ ∈ Box K) : uniformLoss a u l C (mean θ) ≤ averageLoss a u l C θ :=
  add_le_add (loss_jensen h) (cost_jensen h hθ)

theorem uniformLoss_cont : ContinuousOn (uniformLoss a u l C) (Set.Icc 0 1) := by
  have h1 : Continuous l := by
    rw [← continuousOn_univ]; exact h.l_convex.continuousOn isOpen_univ
  refine (h1.comp (by fun_prop : Continuous fun t : ℝ => a+t*∑ d, u d)).continuousOn.add ?_
  exact h.C_cont.comp (by fun_prop) fun t ht => const_mem_box ht

/-- **Theorem S9.1(i).** For every policy `θ ∈ [0,1]^K`, the uniform policy `θ̄1` has the budget `a + θ̄U` under every
labeling, its loss plus cost is at most the average over the `K!` labelings and that is at most the maximum. A uniform
policy has the same loss under every labeling, so symmetrizing lowers both the average and the worst loss; a minimizer
`t*` of the common loss over `[0,1]` exists; and every minimizer gives a policy that is minimax and is Bayes under the
uniform prior on labelings. Relabeling leaves the kernel, and so the prices, unchanged. -/
theorem supp_S9_1_i :
    (∀ θ ∈ Box K, mean θ ∈ Set.Icc (0:ℝ) 1 ∧ (∀ π, budget a u (fun _ => mean θ) π = a+mean θ*∑ d, u d) ∧
      l (a+mean θ*∑ d, u d)+C (fun _ => mean θ) ≤
        1/(K.factorial:ℝ)*∑ π : Equiv.Perm (Fin K), l (budget a u θ π)+C θ ∧
      1/(K.factorial:ℝ)*∑ π : Equiv.Perm (Fin K), l (budget a u θ π)+C θ ≤
        Finset.univ.sup' Finset.univ_nonempty (fun π : Equiv.Perm (Fin K) => l (budget a u θ π))+C θ) ∧
    (∀ θ ∈ Box K, averageLoss a u l C (fun _ => mean θ) ≤ averageLoss a u l C θ ∧
      worstLoss a u l C (fun _ => mean θ) ≤ worstLoss a u l C θ) ∧
    (∀ t, averageLoss a u l C (fun _ => t) = uniformLoss a u l C t ∧
      worstLoss a u l C (fun _ => t) = uniformLoss a u l C t) ∧
    (∃ t ∈ Set.Icc (0:ℝ) 1, IsMinOn (uniformLoss a u l C) (Set.Icc 0 1) t) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, IsMinOn (uniformLoss a u l C) (Set.Icc 0 1) t →
      IsMinOn (worstLoss a u l C) (Box K) (fun _ => t) ∧ IsMinOn (averageLoss a u l C) (Box K) (fun _ => t)) ∧
    (∀ (σ : Equiv.Perm (Fin K)) (w r : Fin K → ℝ) (m : ℕ), ∑ c, w (σ c)*r (σ c)^m = ∑ c, w c*r c^m) := by
  refine ⟨fun θ hθ => ⟨mean_mem h.K0 hθ, fun π => budget_uniform _ π, uniform_le_average h hθ, average_le_worst θ⟩,
    fun θ hθ => ⟨?_, ?_⟩, uniform_losses, isCompact_Icc.exists_isMinOn ⟨0, by simp⟩ (uniformLoss_cont h),
    fun t ht hm => ⟨fun θ hθ => ?_, fun θ hθ => ?_⟩, fun σ w r m => Equiv.sum_comp σ fun c => w c*r c^m⟩
  · rw [(uniform_losses _).1]; exact uniform_le_average h hθ
  · rw [(uniform_losses _).2]; exact (uniform_le_average h hθ).trans (average_le_worst θ)
  · show worstLoss a u l C _ ≤ worstLoss a u l C θ
    rw [(uniform_losses _).2]
    exact (hm (mean_mem h.K0 hθ)).trans ((uniform_le_average h hθ).trans (average_le_worst θ))
  · show averageLoss a u l C _ ≤ averageLoss a u l C θ
    rw [(uniform_losses _).1]
    exact (hm (mean_mem h.K0 hθ)).trans (uniform_le_average h hθ)

/-- **Theorem S9.1(ii).** If the cost is strictly convex on `[0,1]^K`, or if `U ≠ 0`, the contributions are distinct and
the loss is strictly convex on the printed interval of budgets, then the uniform policy `θ̄1` has strictly lower worst
and average loss than every non-uniform policy, and the minimax problem has exactly one solution, which is uniform. -/
theorem supp_S9_1_ii (hs : StrictConvexOn ℝ (Box K) C ∨
      (∑ d, u d ≠ 0 ∧ Function.Injective u ∧ StrictConvexOn ℝ (budgetRange a u) l)) :
    (∀ θ ∈ Box K, θ ≠ (fun _ => mean θ) → worstLoss a u l C (fun _ => mean θ) < worstLoss a u l C θ ∧
      averageLoss a u l C (fun _ => mean θ) < averageLoss a u l C θ) ∧
    ∃ t ∈ Set.Icc (0:ℝ) 1, (∀ θ ∈ Box K, IsMinOn (worstLoss a u l C) (Box K) θ ↔ θ = fun _ => t) := by
  have hstrict (θ : Fin K → ℝ) (hθ : θ ∈ Box K) (hne : θ ≠ fun _ => mean θ) :
      uniformLoss a u l C (mean θ) < averageLoss a u l C θ := by
    obtain ⟨c, c', hcc⟩ : ∃ c c', θ c ≠ θ c' := by
      by_contra hcon
      push Not at hcon
      apply hne
      funext c
      have hk : (K:ℝ) ≠ 0 := by exact_mod_cast h.K0.ne'
      unfold mean
      rw [Finset.sum_congr rfl fun d _ => hcon d c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rcases hs with hC | ⟨-, hu, hl⟩
    · refine add_lt_add_of_le_of_lt (loss_jensen h) ?_
      have h1 := hC.map_sum_lt (t := Finset.univ) (w := fun _ : Equiv.Perm (Fin K) => 1/(K.factorial:ℝ))
        (p := fun π c => θ (π c)) (fun _ _ => factorial_pos) factorial_weights (fun π _ => box_perm hθ π)
        ⟨Equiv.refl _, Finset.mem_univ _, Equiv.swap c c', Finset.mem_univ _, fun he => hcc (by
          have := congrFun he c; simpa using this)⟩
      rw [mean_policy h.K0] at h1
      simp_rw [h.C_perm θ hθ, smul_eq_mul, ← Finset.sum_mul, factorial_weights, one_mul] at h1
      exact h1
    · refine add_lt_add_of_lt_of_le ?_ (cost_jensen h hθ)
      have h1 := hl.map_sum_lt (t := Finset.univ) (w := fun _ : Equiv.Perm (Fin K) => 1/(K.factorial:ℝ))
        (p := fun π => budget a u θ π) (fun _ _ => factorial_pos) factorial_weights (fun π _ => budget_mem hθ π)
        ⟨Equiv.refl _, Finset.mem_univ _, Equiv.swap c c', Finset.mem_univ _, budget_swap hcc hu⟩
      rw [mean_budget h.K0, ← Finset.smul_sum, smul_eq_mul] at h1
      exact h1
  refine ⟨fun θ hθ hne => ⟨?_, ?_⟩, ?_⟩
  · rw [(uniform_losses _).2]; exact (hstrict θ hθ hne).trans_le (average_le_worst θ)
  · rw [(uniform_losses _).1]; exact hstrict θ hθ hne
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMinOn ⟨0, by simp⟩ (uniformLoss_cont (a := a) (u := u) h)
  refine ⟨t, ht, fun θ hθ => ⟨fun hθm => ?_, ?_⟩⟩
  · have hun : θ = fun _ => mean θ := by
      by_contra hne
      have h1 := hstrict θ hθ hne
      have h2 : worstLoss a u l C θ ≤ worstLoss a u l C (fun _ => mean θ) := hθm (const_mem_box (mean_mem h.K0 hθ))
      rw [(uniform_losses _).2] at h2
      linarith [average_le_worst (a := a) (u := u) (l := l) (C := C) θ]
    have hs1 := mean_mem h.K0 hθ
    have h3 : uniformLoss a u l C (mean θ) ≤ uniformLoss a u l C t := by
      have h2 : worstLoss a u l C θ ≤ worstLoss a u l C (fun _ => t) := hθm (const_mem_box ht)
      rw [hun, (uniform_losses _).2, (uniform_losses _).2] at h2
      exact h2
    suffices hst : mean θ = t by rw [hun, hst]
    by_contra hne
    have hmid : (1/2:ℝ)*mean θ+1/2*t ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by linarith [hs1.1, ht.1], by linarith [hs1.2, ht.2]⟩
    have h4 : uniformLoss a u l C t ≤ uniformLoss a u l C ((1/2:ℝ)*mean θ+1/2*t) := hm hmid
    have hl1 := h.l_convex.2 (Set.mem_univ (a+mean θ*∑ d, u d)) (Set.mem_univ (a+t*∑ d, u d)) one_half_pos.le
      one_half_pos.le (by norm_num)
    have hc1 := h.C_convex.2 (const_mem_box (K := K) hs1) (const_mem_box ht) one_half_pos.le one_half_pos.le (by
        norm_num)
    have e1 : (1/2:ℝ) • (a+mean θ*∑ d, u d)+(1/2:ℝ) • (a+t*∑ d, u d) = a+(1/2*mean θ+1/2*t)*∑ d, u d := by
      simp only [smul_eq_mul]; ring
    have e2 : (1/2:ℝ) • (fun _ : Fin K => mean θ)+(1/2:ℝ) • (fun _ : Fin K => t) = fun _ => 1/2*mean θ+1/2*t := rfl
    have hlt : uniformLoss a u l C ((1/2:ℝ)*mean θ+1/2*t) <
        1/2*uniformLoss a u l C (mean θ)+1/2*uniformLoss a u l C t := by
      rcases hs with hC | ⟨hU, -, hl⟩
      · have hc2 := hC.2 (const_mem_box (K := K) hs1) (const_mem_box ht)
          (fun he => hne (congrFun he ⟨0, h.K0⟩)) one_half_pos one_half_pos (by norm_num)
        rw [e1] at hl1; rw [e2] at hc2
        simp only [smul_eq_mul] at hl1 hc2
        unfold uniformLoss; linarith
      · have hmemb {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : a+s*∑ d, u d ∈ budgetRange a u := by
          rw [← budget_uniform s (Equiv.refl _)]; exact budget_mem (const_mem_box hs) _
        have hl2 := hl.2 (hmemb hs1) (hmemb ht) (fun he => hne (mul_right_cancel₀ hU (add_left_cancel he)))
          one_half_pos one_half_pos (by norm_num)
        rw [e1] at hl2; rw [e2] at hc1
        simp only [smul_eq_mul] at hl2 hc1
        unfold uniformLoss; linarith
    linarith
  · rintro rfl
    intro φ hφ
    show worstLoss a u l C _ ≤ worstLoss a u l C φ
    rw [(uniform_losses _).2]
    exact (hm (mean_mem h.K0 hφ)).trans ((uniform_le_average h hφ).trans (average_le_worst φ))

omit h in
/-- Symmetrization does not select `t`: with zero loss and zero cost every uniform policy is minimax. -/
theorem supp_S9_1_i_no_selection (t : ℝ) :
    IsMinOn (worstLoss a u (fun _ => 0) (fun _ : Fin K → ℝ => 0)) (Box K) (fun _ => t) := fun θ _ => by
  simp [worstLoss]

/-! ### Extensions stated after the theorem -/

/-- **Price-contingent policies.** A policy chosen from the price record, whose law is the same under every labeling,
has an average and a worst expected loss no smaller than the loss of the best uniform policy. -/
theorem price_contingent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Ω → Fin K → ℝ) (hθ : Measurable θ) (hbox : ∀ x, θ x ∈ Box K) {t : ℝ}
    (hm : IsMinOn (uniformLoss a u l C) (Set.Icc 0 1) t) :
    uniformLoss a u l C t ≤ 1/(K.factorial:ℝ)*∑ π : Equiv.Perm (Fin K), ∫ x, (l (budget a u (θ x) π)+C (θ x)) ∂P ∧
    1/(K.factorial:ℝ)*∑ π : Equiv.Perm (Fin K), ∫ x, (l (budget a u (θ x) π)+C (θ x)) ∂P ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun π : Equiv.Perm (Fin K) => ∫ x, (l (budget a u (θ x) π)+C (θ x)) ∂P) := by
  have hl : Continuous l := by rw [← continuousOn_univ]; exact h.l_convex.continuousOn isOpen_univ
  let cl : (Fin K → ℝ) → Fin K → ℝ := fun z c => max 0 (min 1 (z c))
  have hcl : Continuous cl := by fun_prop
  have hclb (z : Fin K → ℝ) : cl z ∈ Box K := ⟨fun c => le_max_left _ _, fun c => max_le zero_le_one (min_le_left _ _)⟩
  have hcle {z : Fin K → ℝ} (hz : z ∈ Box K) : cl z = z := funext fun c => by
    show max 0 (min 1 (z c)) = z c
    have h1 : z c ≤ 1 := hz.2 c
    have h0 : 0 ≤ z c := hz.1 c
    rw [min_eq_right h1, max_eq_right h0]
  have hF (π : Equiv.Perm (Fin K)) : Continuous fun z => l (budget a u (cl z) π)+C (cl z) := by
    refine (hl.comp ?_).add (h.C_cont.comp_continuous hcl hclb)
    unfold budget
    fun_prop
  have hint (π : Equiv.Perm (Fin K)) : Integrable (fun x => l (budget a u (θ x) π)+C (θ x)) P := by
    have e : (fun x => l (budget a u (θ x) π)+C (θ x)) = fun x => l (budget a u (cl (θ x)) π)+C (cl (θ x)) :=
      funext fun x => by rw [hcle (hbox x)]
    rw [e]
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin K → ℝ)) (b := 1)).exists_bound_of_continuousOn (hF π).continuousOn
    exact Integrable.of_bound ((hF π).measurable.comp hθ).aestronglyMeasurable M (ae_of_all _ fun x => hM _ (hbox x))
  constructor
  · rw [← integral_finsetSum _ fun π _ => hint π, ← integral_const_mul]
    have h1 : ∫ _x, uniformLoss a u l C t ∂P = uniformLoss a u l C t := by simp
    rw [← h1]
    refine integral_mono (integrable_const _) ((integrable_finsetSum _ fun π _ => hint π).const_mul _) fun x => ?_
    have h2 := (hm (mean_mem h.K0 (hbox x))).trans (uniform_le_average (a := a) (u := u) h (hbox x))
    refine h2.trans (le_of_eq ?_)
    unfold averageLoss
    simp only [Finset.sum_add_distrib, mul_add]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_mul, factorial_weights, one_mul]
  · rw [Finset.mul_sum]
    calc _ ≤ ∑ _π : Equiv.Perm (Fin K), 1/(K.factorial:ℝ)*Finset.univ.sup' Finset.univ_nonempty
            (fun π : Equiv.Perm (Fin K) => ∫ x, (l (budget a u (θ x) π)+C (θ x)) ∂P) :=
          Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun π : Equiv.Perm (Fin K) => ∫ x, (l (budget a u (θ x) π)+C (θ x)) ∂P)
              (Finset.mem_univ π)) factorial_pos.le
      _ = _ := by rw [← Finset.sum_mul, factorial_weights, one_mul]

omit h in
/-- **A loss that is `+∞` outside a convex set of budgets** (a hard ceiling is `S = (-∞, s̄]`, `l = 0`). If every
labeling keeps the policy's budget in `S`, the uniform policy keeps its budget in `S` and its loss is at most the
average one; if some labeling does not, the average and the worst loss of the policy are `+∞`. -/
theorem extended_loss (hK : 0 < K) {S : Set ℝ} (hl : ConvexOn ℝ S l) (θ : Fin K → ℝ)
    (hS : ∀ π : Equiv.Perm (Fin K), budget a u θ π ∈ S) :
    a+mean θ*∑ d, u d ∈ S ∧
    l (a+mean θ*∑ d, u d) ≤ 1/(K.factorial:ℝ)*∑ π : Equiv.Perm (Fin K), l (budget a u θ π) := by
  have h1 := hl.map_sum_le (t := Finset.univ) (w := fun _ : Equiv.Perm (Fin K) => 1/(K.factorial:ℝ))
    (p := fun π => budget a u θ π) (fun _ _ => factorial_pos.le) factorial_weights fun π _ => hS π
  have h2 := hl.1.sum_mem (t := Finset.univ) (w := fun _ : Equiv.Perm (Fin K) => 1/(K.factorial:ℝ))
    (z := fun π => budget a u θ π) (fun _ _ => factorial_pos.le) factorial_weights fun π _ => hS π
  rw [mean_budget hK] at h1 h2
  rw [← Finset.smul_sum, smul_eq_mul] at h1
  exact ⟨h2, h1⟩

end Minimax

/-! ### Groups that can leave the venue -/

/-- What group `d` contributes at retention `t` if it leaves the venue, and contributes nothing, below its own
threshold `τ_d`. -/
noncomputable def exitFlow (τ : ℝ) (t : ℝ) : ℝ := if t < τ then 0 else t

/-- **Theorem S9.1, last clause.** Two groups that contribute one unit each and leave below the thresholds `0.2` and
`0.6`; loss `(S - 0.8)²`, no cost. The schedule `(0, 0.8)` has zero loss under both labelings, and every uniform
schedule has a loss of at least `0.04`: with exit at different thresholds a non-uniform schedule can do better. -/
theorem supp_S9_1_exit_example :
    (∀ π : Equiv.Perm (Fin 2), (∑ c, exitFlow ((![1/5, 3/5] : Fin 2 → ℝ) (π c)) ((![0, 4/5] : Fin 2 →
        ℝ) c)-4/5)^2 = 0) ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ π : Equiv.Perm (Fin 2),
      1/25 ≤ (∑ c, exitFlow ((![1/5, 3/5] : Fin 2 → ℝ) (π c)) t-4/5)^2 := by
  have hperm (π : Equiv.Perm (Fin 2)) : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
    revert π; decide
  constructor
  · intro π
    rcases hperm π with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [Fin.sum_univ_two, h0, h1, exitFlow] <;> norm_num
  · intro t ht π
    have e : ∑ c, exitFlow ((![1/5, 3/5] : Fin 2 → ℝ) (π c)) t = exitFlow (1/5) t+exitFlow (3/5) t := by
      rcases hperm π with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [Fin.sum_univ_two, h0, h1, add_comm]
    rw [e]
    unfold exitFlow
    split_ifs with h1 h2 h2 <;> nlinarith [ht.1, ht.2]

end Paper1Revision95C
