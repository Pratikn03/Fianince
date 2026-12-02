import PublicationRevision42b
import Mathlib

/-!
# Revision 49a: mixed strategies in the simultaneous monitoring game

Paper 1, online supplement, Proposition `prop:endogenous_supervisor`(ii), and main text,
Theorem `n:crowding`(iii).  Revision 42 (`PublicationRevision42b`) proves that the simultaneous
game between the supervisor (size `α ∈ {0} ∪ [α_min, ᾱ]`, payoff `V (P_d(α, J) - α) - C(α)`) and
the untagged group (spacing `d ∈ [0, d₀]`, cost `k (d₀ - d)² + L P_d(α, J)`) has no pure-strategy
equilibrium for large `N`.  This file works in mixed strategies, for every power family of
`PublicationRevision42b.PowerFamily`:

* `Mixture`, `IsMixedNash`: finitely supported mixed strategies and the standard mixed Nash
  condition (no pure deviation is profitable; `IsMixedNash.no_mixed_deviation` shows that no
  mixed deviation is profitable either);
* `exists_crossing`: the intermediate-value step, by connectedness of `[0, 1]`;
* `exists_mixed_equilibrium`: **existence** for all large `N` of an equilibrium in which the
  supervisor monitors at `α_min` with probability `p* ∈ (0, 1)` and the group randomizes between a
  crowded and a separated spacing, when `α_min` is the cheapest positive size;
* `equilibrium_randomizes`: in **every** mixed equilibrium the supervisor randomizes;
* `no_mixed_equilibrium_of_jump`: without a regularity condition on `C` (the paper imposes none),
  existence can fail: for a cost that jumps up at `α_min` there is no mixed equilibrium at all.
-/

open Filter Set
open scoped Topology

namespace Paper1Revision49

open Paper1Revision42

/-- A finitely supported mixed strategy on `S`: nonnegative weights `w i` summing to one on pure
strategies `pt i ∈ S`, indexed by a finite type.  Every finitely supported probability measure on
`S` has this form (repeated points are allowed). -/
structure Mixture (ι : Type) [Fintype ι] (S : Set ℝ) where
  w : ι → ℝ
  pt : ι → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1
  pt_mem : ∀ i, pt i ∈ S

namespace Mixture

variable {ι : Type} [Fintype ι] {S : Set ℝ}

/-- Expected value of `f` under the mixture. -/
noncomputable def exp (m : Mixture ι S) (f : ℝ → ℝ) : ℝ := ∑ i, m.w i * f (m.pt i)

theorem exp_mono (m : Mixture ι S) {f g : ℝ → ℝ} (h : ∀ x ∈ S, f x ≤ g x) : m.exp f ≤ m.exp g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (m.pt_mem i)) (m.w_nonneg i)

theorem exp_affine (m : Mixture ι S) (a b : ℝ) (f : ℝ → ℝ) :
    m.exp (fun x => a * f x + b) = a * m.exp f + b := by
  unfold exp
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, m.w_sum, one_mul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem exp_const (m : Mixture ι S) (b : ℝ) : m.exp (fun _ => b) = b := by
  simpa using m.exp_affine 0 b (fun _ => 0)

theorem exp_le (m : Mixture ι S) {f : ℝ → ℝ} {b : ℝ} (h : ∀ x ∈ S, f x ≤ b) : m.exp f ≤ b := by
  simpa [exp_const] using m.exp_mono (g := fun _ => b) h

theorem le_exp (m : Mixture ι S) {f : ℝ → ℝ} {b : ℝ} (h : ∀ x ∈ S, b ≤ f x) : b ≤ m.exp f := by
  simpa [exp_const] using m.exp_mono (f := fun _ => b) h

theorem exists_pos (m : Mixture ι S) : ∃ i, 0 < m.w i := by
  have h : ∑ i, m.w i ≠ 0 := by rw [m.w_sum]; norm_num
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, lt_of_le_of_ne (m.w_nonneg i) (Ne.symm hi)⟩

/-- If the mean of `f` is at most `b` and `f ≥ b` on `S`, `f = b` at every charged point. -/
theorem eq_of_exp_le (m : Mixture ι S) {f : ℝ → ℝ} {b : ℝ} (hle : m.exp f ≤ b)
    (hge : ∀ x ∈ S, b ≤ f x) : ∀ i, 0 < m.w i → f (m.pt i) = b := by
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ m.w i * (f (m.pt i) - b) := fun i _ =>
    mul_nonneg (m.w_nonneg i) (sub_nonneg.mpr (hge _ (m.pt_mem i)))
  have hsum : ∑ i, m.w i * (f (m.pt i) - b) = m.exp f - b := by
    have := m.exp_affine 1 (-b) f
    simp only [one_mul] at this
    rw [← sub_eq_add_neg] at this
    rw [← this]
    unfold exp
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hzero : ∑ i, m.w i * (f (m.pt i) - b) = 0 :=
    le_antisymm (by rw [hsum]; linarith) (Finset.sum_nonneg hnn)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn] at hzero
  intro i hi
  have := hzero i (Finset.mem_univ i)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hi.ne'
  · linarith

/-- If the mean of `f` is at least `b` and `f ≤ b` on `S`, `f = b` at every charged point. -/
theorem eq_of_le_exp (m : Mixture ι S) {f : ℝ → ℝ} {b : ℝ} (hge : b ≤ m.exp f)
    (hle : ∀ x ∈ S, f x ≤ b) : ∀ i, 0 < m.w i → f (m.pt i) = b := by
  intro i hi
  have h := m.eq_of_exp_le (f := fun x => -f x) (b := -b)
    (by have := m.exp_affine (-1) 0 f; simp only [neg_one_mul, add_zero] at this
        rw [this]; linarith)
    (fun x hx => by linarith [hle x hx]) i hi
  linarith

/-- A mixture whose charged points all equal `a` is the point mass at `a`. -/
theorem exp_of_pure (m : Mixture ι S) {a : ℝ} (h : ∀ i, 0 < m.w i → m.pt i = a) (f : ℝ → ℝ) :
    m.exp f = f a := by
  unfold exp
  calc ∑ i, m.w i * f (m.pt i) = ∑ i, m.w i * f a := by
        apply Finset.sum_congr rfl
        intro i _
        rcases (m.w_nonneg i).lt_or_eq with hi | hi
        · rw [h i hi]
        · rw [← hi]; simp
    _ = f a := by rw [← Finset.sum_mul, m.w_sum, one_mul]

theorem exp_comm {κ : Type} [Fintype κ] {T : Set ℝ} (μ : Mixture ι S) (ν : Mixture κ T)
    (F : ℝ → ℝ → ℝ) :
    μ.exp (fun a => ν.exp (fun d => F a d)) = ν.exp (fun d => μ.exp (fun a => F a d)) := by
  unfold exp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The two-point mixture `(1 - p) δ_a + p δ_b`. -/
noncomputable def two (a b p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : a ∈ S) (hb : b ∈ S) :
    Mixture (Fin 2) S where
  w := ![1 - p, p]
  pt := ![a, b]
  w_nonneg i := by fin_cases i <;> simp [hp0, hp1]
  w_sum := by simp [Fin.sum_univ_two]
  pt_mem i := by fin_cases i <;> simp [ha, hb]

theorem two_exp {a b p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {ha : a ∈ S} {hb : b ∈ S} (f : ℝ → ℝ) :
    (two a b p hp0 hp1 ha hb).exp f = (1 - p) * f a + p * f b := by
  simp [exp, two, Fin.sum_univ_two]

end Mixture

/-! ## The simultaneous monitoring game in mixed strategies -/

section Game

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- **Mixed Nash equilibrium** of the simultaneous monitoring game: the supervisor's mixture `μ`
over sizes in `A` and the group's mixture `ν` over spacings in `[0, d₀]` are mutual best
responses.  No pure size `α' ∈ A` gives the supervisor more than its equilibrium expected payoff
`E_{μ×ν}[V (P_d - α) - C(α)]`, and no pure spacing `d' ∈ [0, d₀]` gives the group a lower
expected cost than `E_{μ×ν}[k (d₀ - d)² + L P_d]`.  Payoffs are the Revision 42 `supPay` and
`traderLoss`. -/
def IsMixedNash (A : Set ℝ) (P : ℝ → ℝ → ℝ) (k L d₀ c n V : ℝ) (C : ℝ → ℝ) (N : ℕ)
    (μ : Mixture ι A) (ν : Mixture κ (Icc 0 d₀)) : Prop :=
  (∀ α' ∈ A, ν.exp (fun d => supPay P V C c n N α' d) ≤
      μ.exp (fun α => ν.exp (fun d => supPay P V C c n N α d))) ∧
  (∀ d' ∈ Icc 0 d₀, μ.exp (fun α => ν.exp (fun d => traderLoss P k L d₀ c n N α d)) ≤
      μ.exp (fun α => traderLoss P k L d₀ c n N α d'))

/-- The definition is the standard one: no mixed deviation is profitable either. -/
theorem IsMixedNash.no_mixed_deviation {A : Set ℝ} {P : ℝ → ℝ → ℝ} {k L d₀ c n V : ℝ}
    {C : ℝ → ℝ} {N : ℕ} {μ : Mixture ι A} {ν : Mixture κ (Icc 0 d₀)}
    (h : IsMixedNash A P k L d₀ c n V C N μ ν) {ι' κ' : Type} [Fintype ι'] [Fintype κ']
    (μ' : Mixture ι' A) (ν' : Mixture κ' (Icc 0 d₀)) :
    μ'.exp (fun α => ν.exp (fun d => supPay P V C c n N α d)) ≤
        μ.exp (fun α => ν.exp (fun d => supPay P V C c n N α d)) ∧
      μ.exp (fun α => ν.exp (fun d => traderLoss P k L d₀ c n N α d)) ≤
        μ.exp (fun α => ν'.exp (fun d => traderLoss P k L d₀ c n N α d)) := by
  refine ⟨μ'.exp_le h.1, ?_⟩
  rw [Mixture.exp_comm μ ν']
  exact ν'.le_exp h.2

theorem supPay_zero {P : ℝ → ℝ → ℝ} {V : ℝ} {C : ℝ → ℝ} {c n : ℝ} {N : ℕ} (hC0 : C 0 = 0)
    (d : ℝ) : supPay P V C c n N 0 d = 0 := by
  simp [supPay, detect, hC0]

theorem supPay_of_ne {P : ℝ → ℝ → ℝ} {V : ℝ} {C : ℝ → ℝ} {c n : ℝ} {N : ℕ} {α : ℝ}
    (hα : α ≠ 0) (d : ℝ) :
    supPay P V C c n N α d = V * (P α (snr c n N d) - α) - C α := by
  simp [supPay, detect, hα, snr]

theorem traderLoss_zero {P : ℝ → ℝ → ℝ} {k L d₀ c n : ℝ} {N : ℕ} (d : ℝ) :
    traderLoss P k L d₀ c n N 0 d = k * (d₀ - d) ^ 2 := by
  simp [traderLoss, detect]

theorem traderLoss_of_ne' {P : ℝ → ℝ → ℝ} {k L d₀ c n : ℝ} {N : ℕ} {α : ℝ} (hα : α ≠ 0)
    (d : ℝ) : traderLoss P k L d₀ c n N α d = k * (d₀ - d) ^ 2 + L * P α (snr c n N d) := by
  rw [traderLoss_of_ne hα]; rfl

end Game

/-! ## A connectedness lemma (the intermediate value step) -/

/-- **Intermediate-value step.** Let `f p d` be jointly continuous and `G` continuous.  If at
`p = 0` some minimizer of `f 0` on `[0, d₀]` has `G ≥ 0`, and at `p = 1` some minimizer of `f 1`
has `G ≤ 0`, then at some `p ∈ [0, 1]` the function `f p` has a minimizer with `G ≥ 0` and a
minimizer with `G ≤ 0`.  (The two sets of such `p` are closed, by compactness, and cover the
connected interval `[0, 1]`.) -/
theorem exists_crossing {f : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {d₀ : ℝ} (hd₀ : 0 ≤ d₀)
    (hf : Continuous fun x : ℝ × ℝ => f x.1 x.2) (hG : Continuous G)
    (h0 : ∃ d ∈ Icc 0 d₀, (∀ d' ∈ Icc 0 d₀, f 0 d ≤ f 0 d') ∧ 0 ≤ G d)
    (h1 : ∃ d ∈ Icc 0 d₀, (∀ d' ∈ Icc 0 d₀, f 1 d ≤ f 1 d') ∧ G d ≤ 0) :
    ∃ p ∈ Icc (0 : ℝ) 1, ∃ d₁ ∈ Icc 0 d₀, ∃ d₂ ∈ Icc 0 d₀,
      (∀ d' ∈ Icc 0 d₀, f p d₁ ≤ f p d') ∧ 0 ≤ G d₁ ∧
      (∀ d' ∈ Icc 0 d₀, f p d₂ ≤ f p d') ∧ G d₂ ≤ 0 := by
  have hBR : IsClosed (⋂ d' ∈ Icc 0 d₀, {x : ℝ × ℝ | f x.1 x.2 ≤ f x.1 d'}) :=
    isClosed_biInter fun d' _ =>
      isClosed_le hf (hf.comp (continuous_fst.prodMk continuous_const))
  have hbox : IsClosed ((Prod.fst ⁻¹' Icc (0 : ℝ) 1) ∩ (Prod.snd ⁻¹' Icc 0 d₀)) :=
    (isClosed_Icc.preimage continuous_fst).inter (isClosed_Icc.preimage continuous_snd)
  set K₁ := (Prod.fst ⁻¹' Icc (0 : ℝ) 1) ∩ (Prod.snd ⁻¹' Icc 0 d₀) ∩
    (⋂ d' ∈ Icc 0 d₀, {x : ℝ × ℝ | f x.1 x.2 ≤ f x.1 d'}) ∩ {x | 0 ≤ G x.2} with hK₁
  set K₂ := (Prod.fst ⁻¹' Icc (0 : ℝ) 1) ∩ (Prod.snd ⁻¹' Icc 0 d₀) ∩
    (⋂ d' ∈ Icc 0 d₀, {x : ℝ × ℝ | f x.1 x.2 ≤ f x.1 d'}) ∩ {x | G x.2 ≤ 0} with hK₂
  have hsub : ∀ x ∈ (Prod.fst ⁻¹' Icc (0 : ℝ) 1) ∩ (Prod.snd ⁻¹' Icc 0 d₀),
      x ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 d₀ := fun x hx => ⟨hx.1, hx.2⟩
  have hK₁c : IsCompact K₁ :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((hbox.inter hBR).inter (isClosed_le continuous_const (hG.comp continuous_snd)))
      fun x hx => hsub x hx.1.1
  have hK₂c : IsCompact K₂ :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((hbox.inter hBR).inter (isClosed_le (hG.comp continuous_snd) continuous_const))
      fun x hx => hsub x hx.1.1
  have hT₁ : IsClosed (Prod.fst '' K₁) := (hK₁c.image continuous_fst).isClosed
  have hT₂ : IsClosed (Prod.fst '' K₂) := (hK₂c.image continuous_fst).isClosed
  have memK : ∀ (p d : ℝ), p ∈ Icc (0 : ℝ) 1 → d ∈ Icc 0 d₀ →
      (∀ d' ∈ Icc 0 d₀, f p d ≤ f p d') →
      (0 ≤ G d → (p, d) ∈ K₁) ∧ (G d ≤ 0 → (p, d) ∈ K₂) := by
    intro p d hp hd hmin
    have hI : (p, d) ∈ ⋂ d' ∈ Icc 0 d₀, {x : ℝ × ℝ | f x.1 x.2 ≤ f x.1 d'} := by
      simp only [mem_iInter₂, mem_ofPred_eq]; exact hmin
    exact ⟨fun hG' => ⟨⟨⟨hp, hd⟩, hI⟩, hG'⟩, fun hG' => ⟨⟨⟨hp, hd⟩, hI⟩, hG'⟩⟩
  have hcover : Icc (0 : ℝ) 1 ⊆ Prod.fst '' K₁ ∪ Prod.fst '' K₂ := by
    intro p hp
    have hcont : ContinuousOn (f p) (Icc 0 d₀) :=
      (hf.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨d, hd, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd₀) hcont
    have hm := memK p d hp hd (fun d' hd' => hmin hd')
    rcases le_total 0 (G d) with h | h
    · exact Or.inl ⟨(p, d), hm.1 h, rfl⟩
    · exact Or.inr ⟨(p, d), hm.2 h, rfl⟩
  have hne₁ : (Icc (0 : ℝ) 1 ∩ Prod.fst '' K₁).Nonempty := by
    obtain ⟨d, hd, hmin, hG'⟩ := h0
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, (0, d),
      (memK 0 d ⟨le_rfl, zero_le_one⟩ hd hmin).1 hG', rfl⟩
  have hne₂ : (Icc (0 : ℝ) 1 ∩ Prod.fst '' K₂).Nonempty := by
    obtain ⟨d, hd, hmin, hG'⟩ := h1
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, (1, d),
      (memK 1 d ⟨zero_le_one, le_rfl⟩ hd hmin).2 hG', rfl⟩
  obtain ⟨p, hp, ⟨x₁, hx₁, hx₁p⟩, ⟨x₂, hx₂, hx₂p⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _ hT₁ hT₂ hcover hne₁ hne₂
  have unpack : ∀ x : ℝ × ℝ, x ∈ ⋂ d' ∈ Icc 0 d₀, {x : ℝ × ℝ | f x.1 x.2 ≤ f x.1 d'} →
      ∀ d' ∈ Icc 0 d₀, f x.1 x.2 ≤ f x.1 d' := by
    intro x hx
    simpa only [mem_iInter₂, mem_ofPred_eq] using hx
  subst hx₁p
  refine ⟨x₁.1, hp, x₁.2, hx₁.1.1.2, x₂.2, hx₂.1.1.2, unpack x₁ hx₁.1.2, hx₁.2, ?_, hx₂.2⟩
  rw [← hx₂p]
  exact unpack x₂ hx₂.1.2

/-! ## Existence of an equilibrium with randomized monitoring -/

/-- Regularity of a power family in the size `α`, measured against the smallest size `α_min`.
Near zero signal (`s ≤ σ`) the detection premium `P α s - α` grows in `α` at rate at most `ε`;
at large signal (`s ≥ S`) the power itself grows in `α` at rate at most `ε`.  Both Gaussian
powers satisfy it (`PublicationRevision49b.oneSided_alphaRegular`, `twoSided_alphaRegular`). -/
structure AlphaRegular (αmin αbar : ℝ) (P : ℝ → ℝ → ℝ) : Prop where
  small : ∀ ε > 0, ∃ σ > 0, ∀ α ∈ Icc αmin αbar, ∀ s, 0 ≤ s → s ≤ σ →
    (P α s - α) - (P αmin s - αmin) ≤ ε * (α - αmin)
  large : ∀ ε > 0, ∃ S, ∀ α ∈ Icc αmin αbar, ∀ s, S ≤ s →
    P α s - P αmin s ≤ ε * (α - αmin)

/-- Arithmetic of the supervisor's deviation to a larger size `α'`. -/
theorem deviation_le_zero {V q ε t a₁ a₂ b₁ b₂ αmin α' Cm Ca : ℝ} (hV : 0 ≤ V) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hεq : ε ≤ q) (ht : t = α' - αmin) (ht0 : 0 ≤ t) (hcheap : Cm ≤ Ca)
    (hD₂ : (a₂ - α') - (b₂ - αmin) ≤ ε * t) (hD₁ : a₁ - b₁ ≤ ε * t)
    (hind : (1 - q) * (V * (b₂ - αmin) - Cm) + q * (V * (b₁ - αmin) - Cm) = 0) :
    (1 - q) * (V * (a₂ - α') - Ca) + q * (V * (a₁ - α') - Ca) ≤ 0 := by
  have hmix : (1 - q) * ((a₂ - α') - (b₂ - αmin)) + q * ((a₁ - α') - (b₁ - αmin)) ≤ 0 := by
    have e1 := mul_le_mul_of_nonneg_left hD₂ (by linarith : (0 : ℝ) ≤ 1 - q)
    have e2 := mul_le_mul_of_nonneg_left
      (show (a₁ - α') - (b₁ - αmin) ≤ ε * t - t by rw [ht] at hD₁ ⊢; linarith) hq0
    have e3 : (1 - q) * (ε * t) + q * (ε * t - t) = t * (ε - q) := by ring
    have e4 : t * (ε - q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith)
    linarith
  have hVmix := mul_nonpos_of_nonneg_of_nonpos hV hmix
  have e : (1 - q) * (V * (a₂ - α') - Ca) + q * (V * (a₁ - α') - Ca) =
      ((1 - q) * (V * (b₂ - αmin) - Cm) + q * (V * (b₁ - αmin) - Cm)) +
      V * ((1 - q) * ((a₂ - α') - (b₂ - αmin)) + q * ((a₁ - α') - (b₁ - αmin))) - (Ca - Cm) := by
    ring
  rw [e, hind]
  linarith

/-- A two-point profile in which both group positions minimize the group's expected cost and the
supervisor is indifferent between `0` and `α_min` and gains nothing from any other size is a
mixed Nash equilibrium. -/
theorem twoPoint_isMixedNash {αmin αbar : ℝ} {P : ℝ → ℝ → ℝ} {k L d₀ c n V : ℝ} {C : ℝ → ℝ}
    {N : ℕ} {p q d₁ d₂ : ℝ} (hα0 : αmin ≠ 0) (hC0 : C 0 = 0) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hd₁ : d₁ ∈ Icc 0 d₀) (hd₂ : d₂ ∈ Icc 0 d₀)
    (h0A : (0 : ℝ) ∈ insert 0 (Icc αmin αbar)) (hαA : αmin ∈ insert (0 : ℝ) (Icc αmin αbar))
    (hmin₁ : ∀ d' ∈ Icc 0 d₀, k * (d₀ - d₁) ^ 2 + L * p * P αmin (snr c n N d₁) ≤
      k * (d₀ - d') ^ 2 + L * p * P αmin (snr c n N d'))
    (hmin₂ : ∀ d' ∈ Icc 0 d₀, k * (d₀ - d₂) ^ 2 + L * p * P αmin (snr c n N d₂) ≤
      k * (d₀ - d') ^ 2 + L * p * P αmin (snr c n N d'))
    (hind : (1 - q) * supPay P V C c n N αmin d₂ + q * supPay P V C c n N αmin d₁ = 0)
    (hdev : ∀ α' ∈ Icc αmin αbar,
      (1 - q) * supPay P V C c n N α' d₂ + q * supPay P V C c n N α' d₁ ≤ 0) :
    IsMixedNash (insert 0 (Icc αmin αbar)) P k L d₀ c n V C N
      (Mixture.two 0 αmin p hp0 hp1 h0A hαA) (Mixture.two d₂ d₁ q hq0 hq1 hd₂ hd₁) := by
  constructor
  · have hval : (Mixture.two 0 αmin p hp0 hp1 h0A hαA).exp (fun α =>
        (Mixture.two d₂ d₁ q hq0 hq1 hd₂ hd₁).exp (fun d => supPay P V C c n N α d)) = 0 := by
      simp only [Mixture.two_exp, supPay_zero hC0]
      rw [hind]; ring
    rw [hval]
    intro α' hα'
    rcases hα' with rfl | hα'
    · simp only [Mixture.two_exp, supPay_zero hC0]; ring_nf; exact le_rfl
    · simp only [Mixture.two_exp]
      exact hdev α' hα'
  · intro d' hd'
    simp only [Mixture.two_exp, traderLoss_zero, traderLoss_of_ne' hα0]
    have e1 := mul_le_mul_of_nonneg_left (hmin₁ d' hd') hq0
    have e2 := mul_le_mul_of_nonneg_left (hmin₂ d' hd') (by linarith : (0 : ℝ) ≤ 1 - q)
    have e : (1 - p) * ((1 - q) * (k * (d₀ - d₂) ^ 2) + q * (k * (d₀ - d₁) ^ 2)) +
        p * ((1 - q) * (k * (d₀ - d₂) ^ 2 + L * P αmin (snr c n N d₂)) +
          q * (k * (d₀ - d₁) ^ 2 + L * P αmin (snr c n N d₁))) =
        (1 - q) * (k * (d₀ - d₂) ^ 2 + L * p * P αmin (snr c n N d₂)) +
          q * (k * (d₀ - d₁) ^ 2 + L * p * P αmin (snr c n N d₁)) := by ring
    have e' : (1 - p) * (k * (d₀ - d') ^ 2) + p * (k * (d₀ - d') ^ 2 + L * P αmin (snr c n N d')) =
        (1 - q) * (k * (d₀ - d') ^ 2 + L * p * P αmin (snr c n N d')) +
          q * (k * (d₀ - d') ^ 2 + L * p * P αmin (snr c n N d')) := by ring
    rw [e, e']
    linarith

/-- A rarely monitoring supervisor faces a separating group: if `L p ≤ k d₀²/4`, every
minimizer of `k (d₀ - d)² + L p Q(d)` with `0 ≤ Q ≤ 1` is at least `d₀ / 2`. -/
theorem half_le_of_small_stake {Q : ℝ → ℝ} {k L d₀ p d : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hd₀ : 0 < d₀) (hQlo : ∀ x, 0 ≤ Q x) (hQhi : ∀ x, Q x ≤ 1) (hp0 : 0 ≤ p)
    (hp : L * p ≤ k * d₀ ^ 2 / 4)
    (hmin : k * (d₀ - d) ^ 2 + L * p * Q d ≤ k * (d₀ - d₀) ^ 2 + L * p * Q d₀) :
    d₀ / 2 ≤ d := by
  rw [sub_self] at hmin
  have hq1 : 0 ≤ L * p * Q d := mul_nonneg (mul_nonneg hL.le hp0) (hQlo d)
  have hq2 : L * p * Q d₀ ≤ L * p := by
    have := mul_le_mul_of_nonneg_left (hQhi d₀) (mul_nonneg hL.le hp0); linarith
  have hsq : k * (d₀ - d) ^ 2 ≤ k * (d₀ / 2) ^ 2 := by nlinarith
  have hsq' : (d₀ - d) ^ 2 ≤ (d₀ / 2) ^ 2 := le_of_mul_le_mul_left hsq hk
  by_contra hcon
  push Not at hcon
  nlinarith

/-- The detection premium at a minimizer is paid for by moving: if
`k (d₀ - d)² + L p Q(d) ≤ k d₀² + L p α`, `Q(d) - α ≥ g > 0` and `L p g ≥ 2 k d₀ δ`, then `d ≥ δ`. -/
theorem lower_of_premium {Q : ℝ → ℝ} {k L d₀ p d α g δ : ℝ} (hk : 0 < k) (hd₀ : 0 < d₀)
    (hmin : k * (d₀ - d) ^ 2 + L * p * Q d ≤ k * (d₀ - 0) ^ 2 + L * p * α)
    (hgap : L * p * g ≤ L * p * (Q d - α)) (hδ : 2 * k * d₀ * δ ≤ L * p * g) : δ ≤ d := by
  have h1 : L * p * (Q d - α) ≤ 2 * k * d₀ * d := by
    nlinarith [mul_nonneg hk.le (sq_nonneg d)]
  exact le_of_mul_le_mul_left (by linarith) (by positivity : 0 < 2 * k * d₀)

section Existence

variable {αmin αbar : ℝ} {P : ℝ → ℝ → ℝ} {k L d₀ c n V cmin : ℝ} {C : ℝ → ℝ}

/-- **Existence of an equilibrium with randomized monitoring.** For every power family that is
regular in the size, under high stakes `k d₀² < L (1 - ᾱ)`, `C ≥ c_min > 0` on `[α_min, ᾱ]`,
`C(0) = 0`, `C(α_min) < V (1 - α_min)` (detection worth more than its cost) and the extra
condition that `α_min` is the cheapest positive size, for all large `N` there is a mixed Nash
equilibrium of the simultaneous game in which

* the supervisor monitors at `α_min` with probability `p* = μ.w 1 ∈ (0, 1)` and otherwise does not
  monitor (`μ.pt 0 = 0`, `μ.pt 1 = α_min`);
* the group randomizes, with positive probability on each, between a crowded spacing `ν.pt 0`
  and a strictly larger separated spacing `ν.pt 1`, and is indifferent between them. -/
theorem exists_mixed_equilibrium (hF : PowerFamily (Icc αmin αbar) P)
    (hR : AlphaRegular αmin αbar P) (hαmin : 0 < αmin) (hαα : αmin ≤ αbar) (hk : 0 < k)
    (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) (hcheap : ∀ α ∈ Icc αmin αbar, C αmin ≤ C α) :
    ∀ᶠ N : ℕ in atTop, ∃ (μ : Mixture (Fin 2) (insert 0 (Icc αmin αbar)))
      (ν : Mixture (Fin 2) (Icc 0 d₀)),
      IsMixedNash (insert 0 (Icc αmin αbar)) P k L d₀ c n V C N μ ν ∧
      μ.pt 0 = 0 ∧ μ.pt 1 = αmin ∧ 0 < μ.w 1 ∧ μ.w 1 < 1 ∧
      0 < ν.w 0 ∧ 0 < ν.w 1 ∧ ν.pt 0 < ν.pt 1 := by
  have hmem : αmin ∈ Icc αmin αbar := ⟨le_rfl, hαα⟩
  have hα0 : αmin ≠ 0 := hαmin.ne'
  have hαbar1 : αbar < 1 := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg hk.le (sq_nonneg d₀)]
  have hα1 : αmin < 1 := lt_of_le_of_lt hαα hαbar1
  have hCpos : 0 < C αmin := hcmin.trans_le (hC αmin hmem)
  have hV : 0 < V := by
    by_contra h; push Not at h
    nlinarith
  obtain ⟨W, hW⟩ : ∃ W, W = V * (1 - αmin) - C αmin := ⟨_, rfl⟩
  have hWpos : 0 < W := by rw [hW]; linarith
  obtain ⟨Sη, hSη⟩ := hF.sat (W / (2 * V)) (by positivity)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = cmin / (2 * V) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hVε : V * ε = cmin / 2 := by rw [hε]; field_simp
  obtain ⟨σR, hσR, hsmall⟩ := hR.small ε hεpos
  obtain ⟨SR, hlarge⟩ := hR.large ε hεpos
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = min σR ε := ⟨_, rfl⟩
  have hσpos : 0 < σ := by rw [hσ]; exact lt_min hσR hεpos
  have hσR' : σ ≤ σR := by rw [hσ]; exact min_le_left _ _
  have hσε : σ ≤ ε := by rw [hσ]; exact min_le_right _ _
  obtain ⟨g, hg, hgap⟩ := hF.gap σ hσpos
  obtain ⟨plo, hplo⟩ : ∃ plo, plo = k * d₀ ^ 2 / (4 * L) := ⟨_, rfl⟩
  have hplo0 : 0 < plo := by rw [hplo]; positivity
  obtain ⟨dlo, hdlo⟩ : ∃ dlo, dlo = d₀ * g / 8 := ⟨_, rfl⟩
  have hdlo0 : 0 < dlo := by rw [hdlo]; positivity
  have hLplo : L * plo = k * d₀ ^ 2 / 4 := by rw [hplo]; field_simp
  have hδ : 2 * k * d₀ * dlo = L * plo * g := by rw [hLplo, hdlo]; ring
  filter_upwards [stackelberg_collapse hF hαmin hk.le hL hd₀.le hc hn hstake hV.le hcmin hC hC0,
    (tendsto_snr (n := n) hc (half_pos hd₀)).eventually_ge_atTop Sη,
    (tendsto_snr (n := n) hc hdlo0).eventually_ge_atTop (max (max Sη SR) σ)]
    with N hcol hhalf hlo
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun d => P αmin (snr c n N d) := ⟨_, rfl⟩
  have hQd : ∀ d, P αmin (snr c n N d) = Q d := fun d => by rw [hQ]
  have hQc : Continuous Q := by
    rw [hQ]
    exact (hF.cont αmin hmem).comp_continuous (continuous_snr N hn.le)
      fun d => snr_nonneg c n N d
  have hQlo : ∀ d, αmin ≤ Q d := fun d => by
    have := premium_nonneg (c := c) (n := n) hF hmem N d; rw [hQd] at this; linarith
  have hQhi : ∀ d, Q d ≤ 1 := fun d => by
    rw [← hQd]; exact hF.le_one αmin hmem _ (snr_nonneg c n N d)
  have hQ0 : Q 0 = αmin := by rw [← hQd, snr_zero N hn, hF.level αmin hmem]
  have hQlip : ∀ d, Q d - αmin ≤ snr c n N d := fun d => by
    rw [← hQd]; exact hF.lip αmin hmem _ (snr_nonneg c n N d)
  have hfc : Continuous fun x : ℝ × ℝ => k * (d₀ - x.2) ^ 2 + L * x.1 * Q x.2 := by
    fun_prop
  have hGc : Continuous fun d => V * (Q d - αmin) - C αmin := by fun_prop
  -- separated positions make monitoring profitable
  have hGhigh : ∀ d, Sη ≤ snr c n N d → W / 2 ≤ V * (Q d - αmin) - C αmin := by
    intro d hd
    have h := hSη αmin hmem _ hd
    rw [hQd] at h
    have h2 : V * (1 - W / (2 * V) - αmin) ≤ V * (Q d - αmin) :=
      mul_le_mul_of_nonneg_left (by linarith) hV.le
    have e : V * (1 - W / (2 * V) - αmin) - C αmin = W / 2 := by
      rw [hW]; field_simp; ring
    linarith
  -- crowded positions make it unprofitable
  have hGlow : ∀ d, snr c n N d < σ → V * (Q d - αmin) - C αmin ≤ -(cmin / 2) := by
    intro d hd
    have h2 : V * (Q d - αmin) ≤ V * ε :=
      mul_le_mul_of_nonneg_left (by linarith [hQlip d]) hV.le
    linarith [hC αmin hmem]
  -- a rarely monitoring supervisor faces a separating group
  have hE2 : ∀ p ∈ Icc 0 plo, ∀ d ∈ Icc 0 d₀,
      (∀ d' ∈ Icc 0 d₀, k * (d₀ - d) ^ 2 + L * p * Q d ≤ k * (d₀ - d') ^ 2 + L * p * Q d') →
      W / 2 ≤ V * (Q d - αmin) - C αmin := by
    intro p hp d hd hmin
    have hdd := half_le_of_small_stake hk hL hd₀ (fun x => hαmin.le.trans (hQlo x)) hQhi hp.1
      ((mul_le_mul_of_nonneg_left hp.2 hL.le).trans_eq hLplo) (hmin d₀ ⟨hd₀.le, le_rfl⟩)
    exact hGhigh d (hhalf.trans (snr_mono N hc.le hn.le (by linarith) hdd))
  -- under sure monitoring the group crowds
  have hE3 : ∀ d ∈ Icc 0 d₀,
      (∀ d' ∈ Icc 0 d₀, k * (d₀ - d) ^ 2 + L * 1 * Q d ≤ k * (d₀ - d') ^ 2 + L * 1 * Q d') →
      V * (Q d - αmin) - C αmin < 0 := by
    intro d hd hmin
    have hbr : IsTraderBR P k L d₀ c n N αmin d := ⟨hd, fun d' hd' => by
      rw [traderLoss_of_ne' hα0, traderLoss_of_ne' hα0, hQd, hQd]
      have := hmin d' hd'; simp only [mul_one] at this; exact this⟩
    have := hcol.1 αmin hmem d hbr
    rwa [supPay_of_ne hα0, hQd] at this
  -- dichotomy: a best response is either crowded or far from crowded
  have hE4 : ∀ p, plo ≤ p → ∀ d ∈ Icc 0 d₀,
      (∀ d' ∈ Icc 0 d₀, k * (d₀ - d) ^ 2 + L * p * Q d ≤ k * (d₀ - d') ^ 2 + L * p * Q d') →
      σ ≤ snr c n N d → max (max Sη SR) σ ≤ snr c n N d := by
    intro p hp d hd hmin hs
    have h := hmin 0 ⟨le_rfl, hd₀.le⟩
    rw [hQ0] at h
    have hgapd : g ≤ Q d - αmin := by
      have h1 := hgap αmin hmem
      have h2 := hF.mono αmin hmem (mem_Ici.mpr hσpos.le) (mem_Ici.mpr (snr_nonneg c n N d)) hs
      rw [hQd] at h2
      linarith
    have hp0 : 0 ≤ L * p := mul_nonneg hL.le (hplo0.le.trans hp)
    have hdl : dlo ≤ d := lower_of_premium hk hd₀ h
      (mul_le_mul_of_nonneg_left hgapd hp0)
      (hδ.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hL.le) hg.le))
    exact hlo.trans (snr_mono N hc.le hn.le hdlo0.le hdl)
  -- the crossing point
  have h0 : ∃ d ∈ Icc 0 d₀, (∀ d' ∈ Icc 0 d₀,
      k * (d₀ - d) ^ 2 + L * 0 * Q d ≤ k * (d₀ - d') ^ 2 + L * 0 * Q d') ∧
      0 ≤ V * (Q d - αmin) - C αmin := by
    have hcont : ContinuousOn (fun d => k * (d₀ - d) ^ 2 + L * 0 * Q d) (Icc 0 d₀) := by
      fun_prop
    obtain ⟨d, hd, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd₀.le) hcont
    exact ⟨d, hd, fun d' hd' => hmin hd',
      (half_pos hWpos).le.trans (hE2 0 ⟨le_rfl, hplo0.le⟩ d hd (fun d' hd' => hmin hd'))⟩
  have h1 : ∃ d ∈ Icc 0 d₀, (∀ d' ∈ Icc 0 d₀,
      k * (d₀ - d) ^ 2 + L * 1 * Q d ≤ k * (d₀ - d') ^ 2 + L * 1 * Q d') ∧
      V * (Q d - αmin) - C αmin ≤ 0 := by
    have hcont : ContinuousOn (fun d => k * (d₀ - d) ^ 2 + L * 1 * Q d) (Icc 0 d₀) := by
      fun_prop
    obtain ⟨d, hd, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd₀.le) hcont
    exact ⟨d, hd, fun d' hd' => hmin hd', (hE3 d hd fun d' hd' => hmin hd').le⟩
  obtain ⟨p, hp, d₁, hd₁, d₂, hd₂, hmin₁, hG₁, hmin₂, hG₂⟩ :=
    exists_crossing (f := fun p d => k * (d₀ - d) ^ 2 + L * p * Q d)
      (G := fun d => V * (Q d - αmin) - C αmin) hd₀.le hfc hGc h0 h1
  have hplo_lt : plo < p := by
    by_contra h; push Not at h
    have := hE2 p ⟨hp.1, h⟩ d₂ hd₂ hmin₂; linarith
  have hp1 : p < 1 := by
    rcases hp.2.lt_or_eq with h | h
    · exact h
    · exfalso; subst h; have := hE3 d₁ hd₁ hmin₁; linarith
  have hs₂ : snr c n N d₂ < σ := by
    by_contra h; push Not at h
    have := hGhigh d₂ ((le_max_left _ _).trans ((le_max_left _ _).trans
      (hE4 p hplo_lt.le d₂ hd₂ hmin₂ h)))
    linarith
  have hs₁ : max (max Sη SR) σ ≤ snr c n N d₁ := by
    apply hE4 p hplo_lt.le d₁ hd₁ hmin₁
    by_contra h; push Not at h
    have := hGlow d₁ h; linarith
  have hS₁η : Sη ≤ snr c n N d₁ := (le_max_left _ _).trans ((le_max_left _ _).trans hs₁)
  have hS₁R : SR ≤ snr c n N d₁ := (le_max_right _ _).trans ((le_max_left _ _).trans hs₁)
  have hS₁σ : σ ≤ snr c n N d₁ := (le_max_right _ _).trans hs₁
  have hd₂₁ : d₂ < d₁ := by
    by_contra h; push Not at h
    have := snr_mono N hc.le hn.le hd₁.1 h
    linarith
  have hG₁pos : W / 2 ≤ V * (Q d₁ - αmin) - C αmin := hGhigh d₁ hS₁η
  have hG₂neg : V * (Q d₂ - αmin) - C αmin ≤ -(cmin / 2) := hGlow d₂ hs₂
  have hG₁le : V * (Q d₁ - αmin) - C αmin ≤ V * (1 - αmin) - C αmin := by
    have := mul_le_mul_of_nonneg_left (show Q d₁ - αmin ≤ 1 - αmin by linarith [hQhi d₁]) hV.le
    linarith
  have hG₂ge : -C αmin ≤ V * (Q d₂ - αmin) - C αmin := by
    have := mul_nonneg hV.le (show 0 ≤ Q d₂ - αmin by linarith [hQlo d₂])
    linarith
  obtain ⟨G₁, hG₁⟩ : ∃ G₁, G₁ = V * (Q d₁ - αmin) - C αmin := ⟨_, rfl⟩
  obtain ⟨G₂, hG₂⟩ : ∃ G₂, G₂ = V * (Q d₂ - αmin) - C αmin := ⟨_, rfl⟩
  rw [← hG₁] at hG₁pos hG₁le
  rw [← hG₂] at hG₂neg hG₂ge
  have hden : 0 < G₁ - G₂ := by linarith only [hG₁pos, hG₂neg, hWpos, hcmin]
  obtain ⟨q, hq⟩ : ∃ q, q = -G₂ / (G₁ - G₂) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact div_pos (by linarith only [hG₂neg, hcmin]) hden
  have hq1 : q < 1 := by
    rw [hq, div_lt_one hden]; linarith only [hG₁pos, hWpos]
  have hqε : ε ≤ q := by
    rw [hq, le_div_iff₀ hden]
    have h1 : G₁ - G₂ ≤ V := by nlinarith only [hG₁le, hG₂ge, hV, hαmin]
    have h2 : ε * (G₁ - G₂) ≤ ε * V := mul_le_mul_of_nonneg_left h1 hεpos.le
    linarith only [h2, hVε, hG₂neg]
  have hind : (1 - q) * G₂ + q * G₁ = 0 := by
    rw [hq]; field_simp; ring
  have h0A : (0 : ℝ) ∈ insert 0 (Icc αmin αbar) := mem_insert 0 _
  have hαA : αmin ∈ insert (0 : ℝ) (Icc αmin αbar) := mem_insert_of_mem 0 hmem
  refine ⟨Mixture.two 0 αmin p hp.1 hp1.le h0A hαA, Mixture.two d₂ d₁ q hq0.le hq1.le hd₂ hd₁,
    twoPoint_isMixedNash hα0 hC0 hp.1 hp1.le hq0.le hq1.le hd₁ hd₂ h0A hαA ?_ ?_ ?_ ?_,
    rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hQd] using hmin₁
  · simpa only [hQd] using hmin₂
  · rw [supPay_of_ne hα0, supPay_of_ne hα0, hQd, hQd, ← hG₁, ← hG₂]; exact hind
  · intro α' hα'
    have hne : α' ≠ 0 := (hαmin.trans_le hα'.1).ne'
    rw [supPay_of_ne hne, supPay_of_ne hne]
    have hD₂ := hsmall α' hα' (snr c n N d₂) (snr_nonneg c n N d₂) (hs₂.le.trans hσR')
    have hD₁ := hlarge α' hα' (snr c n N d₁) hS₁R
    exact deviation_le_zero hV.le hq0.le hq1.le hqε rfl (by linarith [hα'.1]) (hcheap α' hα')
      hD₂ hD₁ (by rw [hQd, hQd, ← hG₁, ← hG₂]; exact hind)
  · simpa [Mixture.two] using hplo0.trans hplo_lt
  · simpa [Mixture.two] using hp1
  · simpa [Mixture.two] using hq1
  · simpa [Mixture.two] using hq0
  · simpa [Mixture.two] using hd₂₁

end Existence

/-! ## Every equilibrium randomizes monitoring -/

theorem Mixture.exp_neg {ι : Type} [Fintype ι] {S : Set ℝ} (m : Mixture ι S) {f : ℝ → ℝ}
    (h : ∀ i, 0 < m.w i → f (m.pt i) < 0) : m.exp f < 0 := by
  obtain ⟨i₀, hi₀⟩ := m.exists_pos
  unfold Mixture.exp
  calc ∑ i, m.w i * f (m.pt i) < ∑ _i : ι, (0 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro i _
          rcases (m.w_nonneg i).lt_or_eq with hi | hi
          · exact (mul_neg_of_pos_of_neg hi (h i hi)).le
          · rw [← hi, zero_mul]
        · exact ⟨i₀, Finset.mem_univ _, mul_neg_of_pos_of_neg hi₀ (h i₀ hi₀)⟩
    _ = 0 := by simp

section Randomizes

variable {αmin αbar : ℝ} {P : ℝ → ℝ → ℝ} {k L d₀ c n V cmin : ℝ} {C : ℝ → ℝ}

theorem exists_traderBR (hF : PowerFamily (Icc αmin αbar) P) (hαmin : 0 < αmin) (hk : 0 < k)
    (hd₀ : 0 ≤ d₀) (hn : 0 ≤ n) (N : ℕ) {α : ℝ} (hα : α ∈ insert 0 (Icc αmin αbar)) :
    ∃ d, IsTraderBR P k L d₀ c n N α d := by
  rcases hα with rfl | hα
  · exact ⟨d₀, (traderBR_zero_iff hk hd₀ d₀).mpr rfl⟩
  · obtain ⟨d, hd⟩ := exists_bestResponse (k := k) (L := L) (c := c) hF hα hd₀ hn N
    exact ⟨d, (isTraderBR_iff (hαmin.trans_le hα.1).ne' d).mpr hd⟩

/-- Against a pure monitoring size, every position the group charges is a best response. -/
theorem IsMixedNash.support_bestResponse {A : Set ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {N : ℕ} {μ : Mixture ι A} {ν : Mixture κ (Icc 0 d₀)}
    (h : IsMixedNash A P k L d₀ c n V C N μ ν) {α : ℝ} (hpure : ∀ i, 0 < μ.w i → μ.pt i = α)
    (hBR : ∃ d, IsTraderBR P k L d₀ c n N α d) :
    ∀ j, 0 < ν.w j → IsTraderBR P k L d₀ c n N α (ν.pt j) := by
  obtain ⟨d, hd, hmin⟩ := hBR
  have h2 := h.2 d hd
  rw [μ.exp_of_pure hpure, μ.exp_of_pure hpure] at h2
  intro j hj
  have heq := ν.eq_of_exp_le h2 hmin j hj
  exact ⟨ν.pt_mem j, fun d' hd' => by rw [heq]; exact hmin d' hd'⟩

/-- **Every equilibrium randomizes monitoring.** Under high stakes and `V (1 - α_min) > C(α_min)`,
for all large `N`, in every mixed equilibrium (the group may randomize too) the supervisor's
mixture is not concentrated on a single monitoring size. -/
theorem equilibrium_randomizes (hF : PowerFamily (Icc αmin αbar) P) (hαmin : 0 < αmin)
    (hαα : αmin ≤ αbar) (hk : 0 < k) (hL : 0 < L) (hd₀ : 0 < d₀) (hc : 0 < c) (hn : 0 < n)
    (hstake : k * d₀ ^ 2 < L * (1 - αbar)) (hV : 0 ≤ V) (hcmin : 0 < cmin)
    (hC : ∀ α ∈ Icc αmin αbar, cmin ≤ C α) (hC0 : C 0 = 0)
    (hworth : C αmin < V * (1 - αmin)) :
    ∀ᶠ N : ℕ in atTop, ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
      IsMixedNash (insert 0 (Icc αmin αbar)) P k L d₀ c n V C N μ ν →
      ¬ ∃ α, ∀ i, 0 < μ.w i → μ.pt i = α := by
  have hmin_mem : αmin ∈ Icc αmin αbar := ⟨le_rfl, hαα⟩
  obtain ⟨G, hG⟩ : ∃ G, G = V * (1 - αmin) - C αmin := ⟨_, rfl⟩
  have hGpos : 0 < G := by rw [hG]; linarith
  obtain ⟨S, hS⟩ := hF.sat (G / (V + 1)) (by positivity)
  filter_upwards [stackelberg_collapse hF hαmin hk.le hL hd₀.le hc hn hstake hV hcmin hC hC0,
    (tendsto_snr (n := n) hc hd₀).eventually_ge_atTop S] with N hN hSN
  rintro ι κ _ _ μ ν hNE ⟨α, hα⟩
  obtain ⟨i₀, hi₀⟩ := μ.exists_pos
  have hαA : α ∈ insert 0 (Icc αmin αbar) := hα i₀ hi₀ ▸ μ.pt_mem i₀
  have hpure := μ.exp_of_pure hα
  have hsupp := hNE.support_bestResponse hα
    (exists_traderBR hF hαmin hk hd₀.le hn.le N hαA)
  have hsup := hNE.1
  simp only [hpure] at hsup
  rcases hαA with rfl | hαI
  · have hd : ∀ j, 0 < ν.w j → ν.pt j = d₀ := fun j hj =>
      (traderBR_zero_iff hk hd₀.le _).mp (hsupp j hj)
    have hνpure := ν.exp_of_pure hd
    have hdev := hsup αmin (mem_insert_of_mem 0 hmin_mem)
    rw [hνpure, hνpure, supPay_zero hC0, supPay_of_ne hαmin.ne'] at hdev
    have hpow := hS αmin hmin_mem _ hSN
    have h1 : V * (1 - G / (V + 1) - αmin) ≤ V * (P αmin (snr c n N d₀) - αmin) :=
      mul_le_mul_of_nonneg_left (by linarith) hV
    have h2 : V * (G / (V + 1)) < G := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    nlinarith
  · have hlt : ν.exp (fun d => supPay P V C c n N α d) < 0 :=
      ν.exp_neg fun j hj => hN.1 α hαI _ (hsupp j hj)
    have hdev := hsup 0 (mem_insert 0 _)
    simp only [supPay_zero hC0, Mixture.exp_const] at hdev
    linarith

end Randomizes

/-! ## Without a regularity condition on `C`, no equilibrium need exist -/

/-- A monitoring cost that jumps up at `α_min`: `C(0) = 0`, `C(α_min) = c₀ + γ`, and
`C(α) = c₀ + K (α - α_min)` at every other size. -/
noncomputable def jumpCost (αmin c₀ γ K α : ℝ) : ℝ :=
  if α = 0 then 0 else if α = αmin then c₀ + γ else c₀ + K * (α - αmin)

theorem jumpCost_zero (αmin c₀ γ K : ℝ) : jumpCost αmin c₀ γ K 0 = 0 := by simp [jumpCost]

theorem jumpCost_min {αmin c₀ γ K : ℝ} (hαmin : αmin ≠ 0) :
    jumpCost αmin c₀ γ K αmin = c₀ + γ := by simp [jumpCost, hαmin]

theorem jumpCost_other {αmin c₀ γ K α : ℝ} (h0 : α ≠ 0) (h1 : α ≠ αmin) :
    jumpCost αmin c₀ γ K α = c₀ + K * (α - αmin) := by simp [jumpCost, h0, h1]

/-- The jump cost satisfies the paper's cost hypotheses with `c_min = c₀`. -/
theorem jumpCost_ge {αmin αbar c₀ γ K : ℝ} (hαmin : 0 < αmin) (hγ : 0 ≤ γ) (hK : 0 ≤ K) :
    ∀ α ∈ Icc αmin αbar, c₀ ≤ jumpCost αmin c₀ γ K α := by
  intro α hα
  have h0 : α ≠ 0 := (hαmin.trans_le hα.1).ne'
  by_cases h1 : α = αmin
  · rw [h1, jumpCost_min hαmin.ne']; linarith
  · rw [jumpCost_other h0 h1]; nlinarith [hα.1]

section Counterexample

variable {αmin αbar : ℝ} {P : ℝ → ℝ → ℝ} {k L d₀ c n V M c₀ γ : ℝ}

/-- **No mixed equilibrium for a cost that jumps up at `α_min`.** Suppose the power is
nondecreasing and `M`-Lipschitz in the size, take `C = jumpCost α_min c₀ γ (V M)` with `γ > 0` and
`c₀ + γ < V (1 - α_min)`.  Then for all large `N` the simultaneous game has no mixed equilibrium at
all (for every finite support of either player): against every group mixture the supervisor's
payoff on `(α_min, ᾱ]` approaches its supremum only as `α ↓ α_min`, where the cost jumps up, so
monitoring has no best response whenever it is attractive. -/
theorem no_mixed_equilibrium_of_jump (hF : PowerFamily (Icc αmin αbar) P)
    (hmonoα : ∀ α ∈ Icc αmin αbar, ∀ s, 0 ≤ s → P αmin s ≤ P α s)
    (hM : ∀ α ∈ Icc αmin αbar, ∀ s, 0 ≤ s → P α s - P αmin s ≤ M * (α - αmin))
    (hM0 : 0 ≤ M) (hαmin : 0 < αmin) (hαα : αmin < αbar) (hk : 0 < k) (hd₀ : 0 < d₀)
    (hc : 0 < c) (hn : 0 < n) (hV : 0 < V) (hγ : 0 < γ) (hworth : c₀ + γ < V * (1 - αmin)) :
    ∀ᶠ N : ℕ in atTop, ∀ (ι κ : Type) [Fintype ι] [Fintype κ]
      (μ : Mixture ι (insert 0 (Icc αmin αbar))) (ν : Mixture κ (Icc 0 d₀)),
      ¬ IsMixedNash (insert 0 (Icc αmin αbar)) P k L d₀ c n V
        (jumpCost αmin c₀ γ (V * M)) N μ ν := by
  have hmin_mem : αmin ∈ Icc αmin αbar := ⟨le_rfl, hαα.le⟩
  have hα0 : αmin ≠ 0 := hαmin.ne'
  obtain ⟨H, hH⟩ : ∃ H, H = V * (1 - αmin) - c₀ := ⟨_, rfl⟩
  have hHpos : 0 < H := by rw [hH]; linarith
  obtain ⟨S, hS⟩ := hF.sat (H / (2 * V)) (by positivity)
  filter_upwards [(tendsto_snr (n := n) hc hd₀).eventually_ge_atTop S] with N hSN
  rintro ι κ _ _ μ ν ⟨hsup, hgrp⟩
  set Cj := jumpCost αmin c₀ γ (V * M) with hCj
  have hC0 : Cj 0 = 0 := jumpCost_zero _ _ _ _
  obtain ⟨E, hE⟩ : ∃ E, E = ν.exp (fun d => P αmin (snr c n N d)) := ⟨_, rfl⟩
  obtain ⟨F, hF'⟩ : ∃ F, F = V * (E - αmin) - c₀ := ⟨_, rfl⟩
  obtain ⟨Veq, hVeq⟩ : ∃ Veq, Veq = μ.exp (fun α => ν.exp (fun d => supPay P V Cj c n N α d)) :=
    ⟨_, rfl⟩
  rw [← hVeq] at hsup
  have hU0 : ν.exp (fun d => supPay P V Cj c n N 0 d) = 0 := by
    simp only [supPay_zero hC0, Mixture.exp_const]
  have hUmin : ν.exp (fun d => supPay P V Cj c n N αmin d) = F - γ := by
    have e : (fun d => supPay P V Cj c n N αmin d) =
        fun d => V * P αmin (snr c n N d) + (-(V * αmin) - (c₀ + γ)) := by
      funext d; rw [supPay_of_ne hα0, hCj, jumpCost_min hα0]; ring
    rw [e, ν.exp_affine, ← hE, hF']; ring
  have hUup : ∀ α ∈ Icc αmin αbar, α ≠ αmin →
      ν.exp (fun d => supPay P V Cj c n N α d) ≤ F - V * (α - αmin) := by
    intro α hα h1
    have h0 : α ≠ 0 := (hαmin.trans_le hα.1).ne'
    have hle : ν.exp (fun d => supPay P V Cj c n N α d) ≤
        ν.exp (fun d => V * P αmin (snr c n N d) + (-(V * αmin) - c₀ - V * (α - αmin))) := by
      apply ν.exp_mono
      intro d _
      rw [supPay_of_ne h0, hCj, jumpCost_other h0 h1]
      have := mul_le_mul_of_nonneg_left (hM α hα _ (snr_nonneg c n N d)) hV.le
      nlinarith
    rw [ν.exp_affine, ← hE] at hle
    rw [hF']; linarith
  have hUlo : ∀ α ∈ Icc αmin αbar, α ≠ αmin →
      F - (V + V * M) * (α - αmin) ≤ ν.exp (fun d => supPay P V Cj c n N α d) := by
    intro α hα h1
    have h0 : α ≠ 0 := (hαmin.trans_le hα.1).ne'
    have hle : ν.exp (fun d => V * P αmin (snr c n N d) +
        (-(V * αmin) - c₀ - (V + V * M) * (α - αmin))) ≤
        ν.exp (fun d => supPay P V Cj c n N α d) := by
      apply ν.exp_mono
      intro d _
      rw [supPay_of_ne h0, hCj, jumpCost_other h0 h1]
      have := mul_le_mul_of_nonneg_left (hmonoα α hα _ (snr_nonneg c n N d)) hV.le
      nlinarith
    rw [ν.exp_affine, ← hE] at hle
    rw [hF']; linarith
  -- the equilibrium payoff is at least the supremum `F` approached as `α ↓ α_min`
  have hFVeq : F ≤ Veq := by
    by_contra h
    push Not at h
    have hB : 0 < V + V * M := by positivity
    obtain ⟨t, ht⟩ : ∃ t, t = min (αbar - αmin) ((F - Veq) / (2 * (V + V * M))) := ⟨_, rfl⟩
    have htpos : 0 < t := by rw [ht]; exact lt_min (by linarith) (by apply div_pos <;> linarith)
    have ht1 : t ≤ αbar - αmin := by rw [ht]; exact min_le_left _ _
    have ht2 : t ≤ (F - Veq) / (2 * (V + V * M)) := by rw [ht]; exact min_le_right _ _
    have hmem : αmin + t ∈ Icc αmin αbar := ⟨by linarith, by linarith⟩
    have hlo := hUlo (αmin + t) hmem (by linarith)
    have hdev := hsup (αmin + t) (mem_insert_of_mem 0 hmem)
    have hBt : (V + V * M) * t ≤ (F - Veq) / 2 := by
      have := mul_le_mul_of_nonneg_left ht2 hB.le
      rw [mul_div_assoc', show (V + V * M) * (F - Veq) / (2 * (V + V * M)) = (F - Veq) / 2 by
        field_simp] at this
      exact this
    rw [show αmin + t - αmin = t by ring] at hlo
    linarith
  -- so the supervisor never monitors
  have hzero : ∀ i, 0 < μ.w i → μ.pt i = 0 := by
    intro i hi
    have heq := μ.eq_of_le_exp (f := fun α => ν.exp (fun d => supPay P V Cj c n N α d))
      (b := Veq) hVeq.le hsup i hi
    rcases μ.pt_mem i with h | h
    · exact h
    · exfalso
      by_cases h1 : μ.pt i = αmin
      · rw [h1, hUmin] at heq; linarith
      · have h2 := hUup _ h h1
        have h3 : 0 < V * (μ.pt i - αmin) :=
          mul_pos hV (by rcases h.1.lt_or_eq with h4 | h4 <;> [linarith; exact absurd h4.symm h1])
        linarith
  -- then the group does not crowd, and monitoring at `α_min` would pay
  have hsupp := IsMixedNash.support_bestResponse ⟨fun α' hα' => by rw [← hVeq]; exact hsup α' hα',
    hgrp⟩ hzero (exists_traderBR hF hαmin hk hd₀.le hn.le N (mem_insert 0 _))
  have hd : ∀ j, 0 < ν.w j → ν.pt j = d₀ := fun j hj =>
    (traderBR_zero_iff hk hd₀.le _).mp (hsupp j hj)
  have hVeq0 : Veq = 0 := by rw [hVeq, μ.exp_of_pure hzero, hU0]
  have hEd : E = P αmin (snr c n N d₀) := by rw [hE, ν.exp_of_pure hd]
  have hpow := hS αmin hmin_mem _ hSN
  rw [← hEd] at hpow
  have h1 : V * (1 - H / (2 * V) - αmin) ≤ V * (E - αmin) :=
    mul_le_mul_of_nonneg_left (by linarith) hV.le
  have h2 : V * (1 - H / (2 * V) - αmin) - c₀ = H / 2 := by rw [hH]; field_simp; ring
  linarith

end Counterexample

end Paper1Revision49
