import Mathlib.Probability.Distributions.Exponential
import PublicationRevision95d1

/-!
# Paper 1, Revision 95D, part 2: T1.4, T7.1 and the paragraph on sniping

* `appendix_T1_4_dominates`, `appendix_T1_4_value`, `appendix_T1_4_unique`: policies under verified partial tags.
* `appendix_T7_1_fill`, `appendix_T7_1_i`, `appendix_T7_1_i_split`, `appendix_T7_1_ii`: one call auction.
* `sniping_exponential`, `sniping_jitter`, `sniping_window`, `sniping_share`: the probabilities in the paragraph
  "Sniping under the two clocks".
-/

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

/-! ### Theorem T1.4 -/

section Tags

variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]

/-- The labelings that the tags `τ` do not rule out. -/
abbrev Consistent (τ : ι → T) := {π : Equiv.Perm ι // ∀ c, τ (π c) = τ c}

/-- The average intensity of the policy `θ` over group `g`. -/
noncomputable def groupAvg (τ : ι → T) (θ : ι → ℝ) (g : T) : ℝ :=
  (∑ c with τ c = g, θ c)/(Finset.univ.filter fun c => τ c = g).card

/-- The group-average policy. -/
noncomputable def groupPolicy (τ : ι → T) (θ : ι → ℝ) : ι → ℝ := fun c => groupAvg τ θ (τ c)

/-- The minimax loss `max_π {ℓ(S'_π) + C(θ)}` over the labelings consistent with the tags. -/
noncomputable def worst (τ : ι → T) (a : ℝ) (u : ι → ℝ) (ℓ : ℝ → ℝ) (C : (ι → ℝ) → ℝ) (θ : ι → ℝ) : ℝ :=
  Finset.univ.sup' ⟨(⟨1, fun _ => rfl⟩ : Consistent τ), Finset.mem_univ _⟩ fun π => ℓ (postBudget a u θ π.1)+C θ

/-- All policies: intensities in `[0, 1]`. -/
def cube (ι : Type*) : Set (ι → ℝ) := Set.univ.pi fun _ => Icc (0:ℝ) 1

/-- A policy that is constant on the tagged groups. -/
def GroupUniform (τ : ι → T) (θ : ι → ℝ) : Prop := ∀ c d, τ c = τ d → θ c = θ d

/-- The group average is the average of the policy over the consistent relabelings. -/
theorem groupPolicy_eq (τ : ι → T) (θ : ι → ℝ) (c : ι) :
    groupPolicy τ θ c = ∑ π : Consistent τ, (Fintype.card (Consistent τ) : ℝ)⁻¹*θ (π.1 c) := by
  classical
  have hcard : (0:ℝ) < Fintype.card (Consistent τ) := by
    have : Nonempty (Consistent τ) := ⟨⟨1, fun _ => rfl⟩⟩
    exact_mod_cast Fintype.card_pos
  have hconst (d : ι) (hd : τ d = τ c) : ∑ π : Consistent τ, θ (π.1 d) = ∑ π : Consistent τ, θ (π.1 c) := by
    have hsw (x : ι) : τ (Equiv.swap c d x) = τ x := by
      rcases eq_or_ne x c with rfl | hx
      · rw [Equiv.swap_apply_left, hd]
      rcases eq_or_ne x d with rfl | hx'
      · rw [Equiv.swap_apply_right, hd]
      · rw [Equiv.swap_apply_of_ne_of_ne hx hx']
    have hm (π : Consistent τ) (x : ι) : τ ((π.1*Equiv.swap c d) x) = τ x := by
      rw [Equiv.Perm.mul_apply, π.2, hsw]
    refine Finset.sum_nbij' (fun π => ⟨π.1*Equiv.swap c d, hm π⟩) (fun π => ⟨π.1*Equiv.swap c d, hm π⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) (fun π _ => by ext; simp [mul_assoc])
      (fun π _ => by ext; simp [mul_assoc]) (fun π _ => by simp [Equiv.Perm.mul_apply])
  have hgrp (π : Consistent τ) : ∑ d with τ d = τ c, θ (π.1 d) = ∑ d with τ d = τ c, θ d := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp π.1 fun d => if τ d = τ c then θ d else 0]
    exact Finset.sum_congr rfl fun d _ => by rw [π.2]
  have h1 : ∑ d with τ d = τ c, ∑ π : Consistent τ, θ (π.1 d) =
      ((Finset.univ.filter fun d => τ d = τ c).card:ℝ)*∑ π : Consistent τ, θ (π.1 c) := by
    rw [Finset.sum_congr rfl fun d hd => hconst d (Finset.mem_filter.mp hd).2, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun π _ => hgrp π, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h1
  have hg : (0:ℝ) < (Finset.univ.filter fun d => τ d = τ c).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨c, by simp⟩
  unfold groupPolicy groupAvg
  rw [← Finset.mul_sum]
  field_simp
  linarith

theorem groupPolicy_cube (τ : ι → T) (θ : ι → ℝ) (hθ : θ ∈ cube ι) : groupPolicy τ θ ∈ cube ι := by
  intro c _
  have hg : (0:ℝ) < (Finset.univ.filter fun d => τ d = τ c).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨c, by simp⟩
  refine ⟨div_nonneg (Finset.sum_nonneg fun d _ => (hθ d trivial).1) hg.le, (div_le_one hg).mpr ?_⟩
  calc _ ≤ ∑ d with τ d = τ c, (1:ℝ) := Finset.sum_le_sum fun d _ => (hθ d trivial).2
    _ = _ := by simp

/-- Relabeling the policy consistently does not change its worst loss. -/
theorem worst_relabel (τ : ι → T) (a : ℝ) (u : ι → ℝ) (ℓ : ℝ → ℝ) (C : (ι → ℝ) → ℝ) (θ : ι → ℝ)
    (σ : Consistent τ) (hinv : C (fun c => θ (σ.1 c)) = C θ) :
    worst τ a u ℓ C (fun c => θ (σ.1 c)) ≤ worst τ a u ℓ C θ := by
  refine Finset.sup'_le _ _ fun π _ => ?_
  have hm (x : ι) : τ ((π.1*σ.1⁻¹) x) = τ x := by
    have h1 := σ.2 (σ.1⁻¹ x)
    rw [Equiv.Perm.mul_apply, π.2, ← h1]; simp
  have hb : postBudget a u (fun c => θ (σ.1 c)) π.1 = postBudget a u θ (π.1*σ.1⁻¹) := by
    unfold postBudget
    rw [← Equiv.sum_comp σ.1 fun c => θ c*u ((π.1*σ.1⁻¹) c)]
    simp [Equiv.Perm.mul_apply]
  rw [hb, hinv]
  exact Finset.le_sup' (fun π : Consistent τ => ℓ (postBudget a u θ π.1)+C θ)
    (Finset.mem_univ (⟨π.1*σ.1⁻¹, hm⟩ : Consistent τ))

theorem cube_convex : Convex ℝ (cube ι) := convex_pi fun _ _ => convex_Icc 0 1

theorem postBudget_affine (a : ℝ) (u : ι → ℝ) (π : Equiv.Perm ι) (x y : ι → ℝ) (s t : ℝ) (hst : s+t = 1) :
    postBudget a u (s • x+t • y) π = s*postBudget a u x π+t*postBudget a u y π := by
  unfold postBudget
  have : ∑ c, (s • x+t • y) c*u (π c) = s*∑ c, x c*u (π c)+t*∑ c, y c*u (π c) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by simp [add_mul, mul_assoc]
  rw [this]; linear_combination (-a)*hst

theorem worst_convex (τ : ι → T) (a : ℝ) (u : ι → ℝ) (ℓ : ℝ → ℝ) (hℓ : ConvexOn ℝ univ ℓ) (C : (ι → ℝ) → ℝ)
    (hC : ConvexOn ℝ (cube ι) C) : ConvexOn ℝ (cube ι) (worst τ a u ℓ C) := by
  refine ⟨cube_convex, fun x hx y hy s t hs ht hst => Finset.sup'_le _ _ fun π _ => ?_⟩
  have h1 := hℓ.2 (mem_univ (postBudget a u x π.1)) (mem_univ (postBudget a u y π.1)) hs ht hst
  have h2 := hC.2 hx hy hs ht hst
  have h3 := Finset.le_sup' (fun π : Consistent τ => ℓ (postBudget a u x π.1)+C x) (Finset.mem_univ π)
  have h4 := Finset.le_sup' (fun π : Consistent τ => ℓ (postBudget a u y π.1)+C y) (Finset.mem_univ π)
  have h5 := mul_le_mul_of_nonneg_left h3 hs
  have h6 := mul_le_mul_of_nonneg_left h4 ht
  rw [postBudget_affine a u π.1 x y s t hst]
  simp only [smul_eq_mul] at h1 h2 ⊢
  unfold worst
  linarith

theorem worst_strictConvex (τ : ι → T) (a : ℝ) (u : ι → ℝ) (ℓ : ℝ → ℝ) (hℓ : ConvexOn ℝ univ ℓ) (C : (ι → ℝ) → ℝ)
    (hC : StrictConvexOn ℝ (cube ι) C) : StrictConvexOn ℝ (cube ι) (worst τ a u ℓ C) := by
  refine ⟨cube_convex, fun x hx y hy hxy s t hs ht hst => (Finset.sup'_lt_iff _).mpr fun π _ => ?_⟩
  have h1 := hℓ.2 (mem_univ (postBudget a u x π.1)) (mem_univ (postBudget a u y π.1)) hs.le ht.le hst
  have h2 := hC.2 hx hy hxy hs ht hst
  have h3 := Finset.le_sup' (fun π : Consistent τ => ℓ (postBudget a u x π.1)+C x) (Finset.mem_univ π)
  have h4 := Finset.le_sup' (fun π : Consistent τ => ℓ (postBudget a u y π.1)+C y) (Finset.mem_univ π)
  have h5 := mul_le_mul_of_nonneg_left h3 hs.le
  have h6 := mul_le_mul_of_nonneg_left h4 ht.le
  rw [postBudget_affine a u π.1 x y s t hst]
  simp only [smul_eq_mul] at h1 h2 ⊢
  unfold worst
  linarith

theorem worst_continuousOn (τ : ι → T) (a : ℝ) (u : ι → ℝ) (ℓ : ℝ → ℝ) (hℓ : ConvexOn ℝ univ ℓ)
    (C : (ι → ℝ) → ℝ) (hC : ContinuousOn C (cube ι)) : ContinuousOn (worst τ a u ℓ C) (cube ι) := by
  have hℓc : Continuous ℓ := by
    rw [← continuousOn_univ]; exact hℓ.continuousOn isOpen_univ
  refine ContinuousOn.finset_sup'_apply _ fun π _ => ContinuousOn.add ?_ hC
  refine (hℓc.comp ?_).continuousOn
  unfold postBudget; fun_prop

/-- The budget of a policy that is constant on groups, under any consistent labeling. -/
theorem group_budget (τ : ι → T) (a : ℝ) (u : ι → ℝ) (ϑ : T → ℝ) (π : Consistent τ) :
    postBudget a u (fun c => ϑ (τ c)) π.1 = a+∑ g, ϑ g*∑ d with τ d = g, u d := by
  unfold postBudget
  congr 1
  calc ∑ c, ϑ (τ c)*u (π.1 c) = ∑ c, ϑ (τ (π.1 c))*u (π.1 c) := Finset.sum_congr rfl fun c _ => by rw [π.2]
    _ = ∑ d, ϑ (τ d)*u d := Equiv.sum_comp π.1 fun d => ϑ (τ d)*u d
    _ = ∑ g, ∑ d with τ d = g, ϑ (τ d)*u d := (Finset.sum_fiberwise _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun g _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2]

/-- **Theorem T1.4, first part.** `τ` is the verified tag of each class. For a convex loss and a cost that is convex on
`[0, 1]^K` and unchanged by relabelings within groups, the group-average policy has budget `a + ∑_g θ̄_g U_g` under
every consistent labeling and its worst loss is at most that of `θ`. -/
theorem appendix_T1_4_dominates (τ : ι → T) (a : ℝ) (u : ι → ℝ) (ℓ : ℝ → ℝ) (hℓ : ConvexOn ℝ univ ℓ)
    (C : (ι → ℝ) → ℝ) (hC : ConvexOn ℝ (cube ι) C)
    (hinv : ∀ θ ∈ cube ι, ∀ π : Consistent τ, C (fun c => θ (π.1 c)) = C θ) (θ : ι → ℝ) (hθ : θ ∈ cube ι) :
    (∀ π : Consistent τ, postBudget a u (groupPolicy τ θ) π.1 = a+∑ g, groupAvg τ θ g*∑ d with τ d = g, u d) ∧
      groupPolicy τ θ ∈ cube ι ∧ worst τ a u ℓ C (groupPolicy τ θ) ≤ worst τ a u ℓ C θ := by
  refine ⟨fun π => group_budget τ a u (groupAvg τ θ) π, groupPolicy_cube τ θ hθ, ?_⟩
  have hcard : (0:ℝ) < Fintype.card (Consistent τ) := by
    have : Nonempty (Consistent τ) := ⟨⟨1, fun _ => rfl⟩⟩
    exact_mod_cast Fintype.card_pos
  have hJ := (worst_convex τ a u ℓ hℓ C hC).map_sum_le (t := (Finset.univ : Finset (Consistent τ)))
    (w := fun _ => (Fintype.card (Consistent τ) : ℝ)⁻¹) (p := fun π c => θ (π.1 c))
    (fun _ _ => by positivity) (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; field_simp)
    (fun π _ c _ => hθ (π.1 c) trivial)
  have h1 : ∑ π : Consistent τ, (Fintype.card (Consistent τ) : ℝ)⁻¹ • (fun c => θ (π.1 c)) = groupPolicy τ θ := by
    funext c; rw [groupPolicy_eq, Finset.sum_apply]; rfl
  rw [h1] at hJ
  refine hJ.trans ?_
  calc _ ≤ ∑ _π : Consistent τ, (Fintype.card (Consistent τ) : ℝ)⁻¹ • worst τ a u ℓ C θ :=
        Finset.sum_le_sum fun π _ => smul_le_smul_of_nonneg_left
          (worst_relabel τ a u ℓ C θ π (hinv θ hθ π)) (by positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]; field_simp

/-- **Theorem T1.4, the value of tags.** Both minima exist. The minimum over one intensity per group is the minimum over
all policies, and the minimum over one intensity for all classes exceeds it by `V_tag ≥ 0`. At a single intensity the
loss is the same under every labeling, consistent with the tags or not. -/
theorem appendix_T1_4_value (τ : ι → T) (a : ℝ) (u : ι → ℝ) (ℓ : ℝ → ℝ) (hℓ : ConvexOn ℝ univ ℓ)
    (C : (ι → ℝ) → ℝ) (hC : ConvexOn ℝ (cube ι) C) (hCc : ContinuousOn C (cube ι))
    (hinv : ∀ θ ∈ cube ι, ∀ π : Consistent τ, C (fun c => θ (π.1 c)) = C θ) :
    ∃ t ∈ Icc (0:ℝ) 1, ∃ ϑ : T → ℝ, (∀ g, ϑ g ∈ Icc (0:ℝ) 1) ∧
      IsMinOn (fun s : ℝ => worst τ a u ℓ C fun _ => s) (Icc 0 1) t ∧
      IsMinOn (fun ϑ' : T → ℝ => worst τ a u ℓ C fun c => ϑ' (τ c)) (cube T) ϑ ∧
      IsMinOn (worst τ a u ℓ C) (cube ι) (fun c => ϑ (τ c)) ∧
      0 ≤ worst τ a u ℓ C (fun _ => t)-worst τ a u ℓ C (fun c => ϑ (τ c)) ∧
      ∀ (s : ℝ) (π : Equiv.Perm ι), postBudget a u (fun _ => s) π = a+s*∑ d, u d := by
  have hcont := worst_continuousOn τ a u ℓ hℓ C hCc
  have hcomp : IsCompact (cube ι) := isCompact_univ_pi fun _ => isCompact_Icc
  have hmapsU : MapsTo (fun (s : ℝ) (_ : ι) => s) (Icc 0 1) (cube ι) := fun s hs _ _ => hs
  obtain ⟨t, ht, htm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (zero_le_one (α := ℝ)))
    (hcont.comp (f := fun (s : ℝ) (_ : ι) => s) (by fun_prop) hmapsU)
  obtain ⟨θ, hθ, hθm⟩ := hcomp.exists_isMinOn ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩ hcont
  obtain ⟨-, hd2, hd3⟩ := appendix_T1_4_dominates τ a u ℓ hℓ C hC hinv θ hθ
  have hg : ∀ g, groupAvg τ θ g ∈ Icc (0:ℝ) 1 := fun g => by
    by_cases hne : ∃ c, τ c = g
    · obtain ⟨c, rfl⟩ := hne; exact hd2 c trivial
    · have : (Finset.univ.filter fun c => τ c = g) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun c _ h => hne ⟨c, h⟩
      unfold groupAvg; rw [this]; simp
  have hmin : IsMinOn (worst τ a u ℓ C) (cube ι) (fun c => groupAvg τ θ (τ c)) :=
    fun x hx => hd3.trans (hθm hx)
  refine ⟨t, ht, groupAvg τ θ, hg, htm, fun ϑ' hϑ' => hmin fun c _ => hϑ' (τ c) trivial, hmin,
    sub_nonneg.mpr (hmin fun _ _ => ht), fun s π => ?_⟩
  unfold postBudget
  rw [← Finset.mul_sum, Equiv.sum_comp π u]

/-- **Theorem T1.4, uniqueness.** With a cost strictly convex on `[0, 1]^K` there is exactly one minimax policy; it is
constant on the tagged groups. -/
theorem appendix_T1_4_unique (τ : ι → T) (a : ℝ) (u : ι → ℝ) (ℓ : ℝ → ℝ) (hℓ : ConvexOn ℝ univ ℓ)
    (C : (ι → ℝ) → ℝ) (hC : StrictConvexOn ℝ (cube ι) C) (hCc : ContinuousOn C (cube ι))
    (hinv : ∀ θ ∈ cube ι, ∀ π : Consistent τ, C (fun c => θ (π.1 c)) = C θ) :
    ∃ θ ∈ cube ι, GroupUniform τ θ ∧ IsMinOn (worst τ a u ℓ C) (cube ι) θ ∧
      (∀ x ∈ cube ι, IsMinOn (worst τ a u ℓ C) (cube ι) x → x = θ) ∧
      ∀ x ∈ cube ι, GroupUniform τ x → IsMinOn (worst τ a u ℓ C) {y ∈ cube ι | GroupUniform τ y} x → x = θ := by
  have hcomp : IsCompact (cube ι) := isCompact_univ_pi fun _ => isCompact_Icc
  have hs := worst_strictConvex τ a u ℓ hℓ C hC
  obtain ⟨θ, hθ, hθm⟩ := hcomp.exists_isMinOn ⟨fun _ => 0, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩
    (worst_continuousOn τ a u ℓ hℓ C hCc)
  have huniq : ∀ x ∈ cube ι, IsMinOn (worst τ a u ℓ C) (cube ι) x → x = θ := fun x hx hm =>
    hs.eq_of_isMinOn hm hθm hx hθ
  have hgu : GroupUniform τ θ := by
    intro c d hcd
    have hsw (x : ι) : τ (Equiv.swap c d x) = τ x := by
      rcases eq_or_ne x c with rfl | hx
      · rw [Equiv.swap_apply_left, hcd]
      rcases eq_or_ne x d with rfl | hx'
      · rw [Equiv.swap_apply_right, hcd]
      · rw [Equiv.swap_apply_of_ne_of_ne hx hx']
    let σ : Consistent τ := ⟨Equiv.swap c d, hsw⟩
    have h1 : (fun x => θ (σ.1 x)) = θ := huniq _ (fun x _ => hθ (σ.1 x) trivial) fun y hy =>
      (worst_relabel τ a u ℓ C θ σ (hinv θ hθ σ)).trans (hθm hy)
    have h2 := congrFun h1 d
    simpa [σ] using h2
  refine ⟨θ, hθ, hgu, hθm, huniq, fun x hx _ hm => huniq x hx fun y hy => ?_⟩
  have h3 : worst τ a u ℓ C x ≤ worst τ a u ℓ C θ := hm ⟨hθ, hgu⟩
  exact h3.trans (hθm hy)

end Tags

/-! ### Proposition T7.1 -/

section Batch

/-- The pro rata fill of an order of size `u` on a side with total `U` and cap `C`. -/
noncomputable def fill (u U C : ℝ) : ℝ := if 0 < U then u*(min U C/U) else 0

/-- The volume matched by the auction. -/
noncomputable def matched (Ub Us Dbar Sbar : ℝ) : ℝ := min (Ub+Dbar) (Us+Sbar)

/-- **Proposition T7.1(i), the fill rule.** Fills are nonnegative and additive in order size at given `U` and `C`, at
most the order; on an uncongested side with `U > 0` every order is filled in full; the filled total is `min(U, C)`. -/
theorem appendix_T7_1_fill (U C : ℝ) (hU : 0 ≤ U) (hC : 0 ≤ C) :
    (∀ u, 0 ≤ u → 0 ≤ fill u U C ∧ fill u U C ≤ u) ∧
      (∀ u u', fill (u+u') U C = fill u U C+fill u' U C) ∧
      (0 < U → U ≤ C → ∀ u, fill u U C = u) ∧ fill U U C = min U C ∧
      ∀ u u', 0 < u → 0 < u' → fill u U C/u = fill u' U C/u' := by
  unfold fill
  rcases hU.eq_or_lt with rfl | hU'
  · simp [hC]
  · simp only [ite_eq_left hU']
    have h1 : 0 ≤ min U C/U := div_nonneg (le_min hU hC) hU
    have h2 : min U C/U ≤ 1 := (div_le_one hU').mpr (min_le_left _ _)
    refine ⟨fun u hu => ⟨mul_nonneg hu h1, mul_le_of_le_one_right hu h2⟩, fun u u' => by ring, fun _ h u => ?_, ?_, ?_⟩
    · rw [min_eq_left h, div_self hU'.ne', mul_one]
    · field_simp
    · intro u u' hu hu'; field_simp

/-- **Proposition T7.1(i), arrival order.** The submissions of the two sides arrive in the order of the lists. Any other
order of arrival has the same totals, the same matched volume and the same fill for every order size, whatever the
rule `cap` that sets the two caps from the totals. -/
theorem appendix_T7_1_i (buys buys' sells sells' : List ℝ) (hb : buys.Perm buys') (hs : sells.Perm sells')
    (Dbar Sbar : ℝ) (cap : ℝ → ℝ → ℝ) :
    matched buys.sum sells.sum Dbar Sbar = matched buys'.sum sells'.sum Dbar Sbar ∧
      (∀ u, fill u buys.sum (cap buys.sum sells.sum) = fill u buys'.sum (cap buys'.sum sells'.sum)) ∧
      ∀ u, fill u sells.sum (cap sells.sum buys.sum) = fill u sells'.sum (cap sells'.sum buys'.sum) := by
  rw [hb.sum_eq, hs.sum_eq]; exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem fill_sum {K : Type*} (s : Finset K) (v : K → ℝ) (U C : ℝ) :
    ∑ j ∈ s, fill (v j) U C = fill (∑ j ∈ s, v j) U C := by
  unfold fill
  by_cases hU : 0 < U
  · simp only [ite_eq_left hU]; rw [Finset.sum_mul]
  · simp [ite_eq_right hU]

/-- **Proposition T7.1(i), splitting.** Each trader `o` sends the orders `j` with `owner j = o`. A trader's total
fill is the fill of its total, so any two books in which every trader submits the same total give every trader the
same total fill: splitting an order changes nothing. -/
theorem appendix_T7_1_i_split {O J J' : Type*} [Fintype O] [DecidableEq O] [Fintype J] [Fintype J']
    (owner : J → O) (u : J → ℝ) (owner' : J' → O) (u' : J' → ℝ) (C : ℝ)
    (h : ∀ o, ∑ j with owner j = o, u j = ∑ j with owner' j = o, u' j) :
    (∑ j, u j = ∑ j, u' j) ∧
      ∀ o, ∑ j with owner j = o, fill (u j) (∑ j, u j) C = fill (∑ j with owner j = o, u j) (∑ j, u j) C ∧
        ∑ j with owner j = o, fill (u j) (∑ j, u j) C = ∑ j with owner' j = o, fill (u' j) (∑ j, u' j) C := by
  have hU : ∑ j, u j = ∑ j, u' j := by
    rw [← Finset.sum_fiberwise _ owner, ← Finset.sum_fiberwise (Finset.univ : Finset J') owner']
    exact Finset.sum_congr rfl fun o _ => h o
  refine ⟨hU, fun o => ⟨fill_sum _ _ _ _, ?_⟩⟩
  rw [fill_sum, fill_sum, h o, hU]

/-- The kernel `k_m = ∑_i w_i r_i^m` of a finite population. -/
noncomputable def popKernel {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (m : ℕ) : ℝ := ∑ i ∈ s, w i*r i^m

/-- The submitted net flow in batch `t` after the history `x`, from zero initial states. -/
noncomputable def submittedFlow (k : ℕ → ℝ) (x : ℕ → ℝ) (t : ℕ) : ℝ := ∑ m ∈ Finset.range t, k m*x (t-1-m)

/-- The net flow executed in a batch: the fills of the buy orders less those of the sell orders. -/
noncomputable def executedFlow (buys sells : List ℝ) (Cb Cs : ℝ) : ℝ :=
  (buys.map fun u => fill u buys.sum Cb).sum-(sells.map fun u => fill u sells.sum Cs).sum

/-- A market of `N` batches for the population with kernel `k`: nonnegative orders whose net is the submitted flow, both
sides uncongested, and the pricing error moving with the executed net flow `E_t`, the probe `v_t` and the news `ε_t`
as in main-text (1). -/
structure BatchMarket (N : ℕ) (k : ℕ → ℝ) (a κ : ℝ) (v ε x : ℕ → ℝ) (buys sells : ℕ → List ℝ)
    (Cb Cs : ℕ → ℝ) : Prop where
  orders : ∀ t < N, (∀ u ∈ buys t, 0 ≤ u) ∧ ∀ u ∈ sells t, 0 ≤ u
  uncongested : ∀ t < N, (buys t).sum ≤ Cb t ∧ (sells t).sum ≤ Cs t
  submitted : ∀ t < N, (buys t).sum-(sells t).sum = submittedFlow k x t
  price : ∀ t < N, x t = (if t = 0 then 0 else a*x (t-1))+κ*executedFlow (buys t) (sells t) (Cb t) (Cs t)+κ*v t+ε t

/-- On an uncongested side the fills add up to the submitted total. -/
theorem fills_uncongested (l : List ℝ) (hl : ∀ u ∈ l, 0 ≤ u) (C : ℝ) (h : l.sum ≤ C) :
    (l.map fun u => fill u l.sum C).sum = l.sum := by
  rcases (List.sum_nonneg hl).eq_or_lt with h0 | h0
  · rw [← h0]; unfold fill; simp
  · have : (l.map fun u => fill u l.sum C) = l.map id := List.map_congr_left fun u _ => by
      unfold fill; rw [ite_eq_left h0, min_eq_left h, div_self h0.ne', mul_one]; rfl
    rw [this, List.map_id]

/-- **Proposition T7.1(ii).** Two populations, of any sizes and any real weights and rates, with equal moments `k_m` for
`m < N`. Along every path of pricing errors they submit the same aggregate net flow in each of the first `N` batches;
and two uncongested markets with the same `(a, κ)`, probes and news have the same executed net flows and the same
pricing errors, batch by batch, whatever the individual orders are. -/
theorem appendix_T7_1_ii {ι ι' : Type*} (s : Finset ι) (s' : Finset ι') (w r : ι → ℝ) (w' r' : ι' → ℝ) (N : ℕ)
    (hk : ∀ m < N, popKernel s w r m = popKernel s' w' r' m) :
    (∀ x : ℕ → ℝ, ∀ t < N, submittedFlow (popKernel s w r) x t = submittedFlow (popKernel s' w' r') x t) ∧
      ∀ (a κ : ℝ) (v ε x x' : ℕ → ℝ) (buys sells buys' sells' : ℕ → List ℝ) (Cb Cs Cb' Cs' : ℕ → ℝ),
        BatchMarket N (popKernel s w r) a κ v ε x buys sells Cb Cs →
        BatchMarket N (popKernel s' w' r') a κ v ε x' buys' sells' Cb' Cs' →
        ∀ t < N, executedFlow (buys t) (sells t) (Cb t) (Cs t) = executedFlow (buys' t) (sells' t) (Cb' t) (Cs' t) ∧
          executedFlow (buys t) (sells t) (Cb t) (Cs t) = submittedFlow (popKernel s w r) x t ∧ x t = x' t := by
  have h1 (x : ℕ → ℝ) (t : ℕ) (ht : t < N) :
      submittedFlow (popKernel s w r) x t = submittedFlow (popKernel s' w' r') x t :=
    Finset.sum_congr rfl fun m hm => by rw [hk m ((Finset.mem_range.mp hm).trans ht)]
  refine ⟨h1, fun a κ v ε x x' buys sells buys' sells' Cb Cs Cb' Cs' hA hB => ?_⟩
  have hex {k : ℕ → ℝ} {x : ℕ → ℝ} {b c : ℕ → List ℝ} {Db Dc : ℕ → ℝ} (h : BatchMarket N k a κ v ε x b c Db Dc)
      (t : ℕ) (ht : t < N) : executedFlow (b t) (c t) (Db t) (Dc t) = submittedFlow k x t := by
    unfold executedFlow
    rw [fills_uncongested _ (h.orders t ht).1 _ (h.uncongested t ht).1,
      fills_uncongested _ (h.orders t ht).2 _ (h.uncongested t ht).2, h.submitted t ht]
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hflow : submittedFlow (popKernel s w r) x t = submittedFlow (popKernel s' w' r') x' t := by
      rw [h1 x t ht]
      refine Finset.sum_congr rfl fun m hm => ?_
      have := Finset.mem_range.mp hm
      rw [(ih (t-1-m) (by omega) (by omega)).2.2]
    refine ⟨by rw [hex hA t ht, hex hB t ht, hflow], hex hA t ht, ?_⟩
    rw [hA.price t ht, hB.price t ht, hex hA t ht, hex hB t ht, hflow]
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rfl
    · rw [(ih (t-1) (by omega) (by omega)).2.2]

/-- Every population, path of probes and news and horizon has an uncongested market: one order per batch and a cap equal
to it. -/
theorem batchMarket_exists (k : ℕ → ℝ) (a κ : ℝ) (v ε : ℕ → ℝ) (N : ℕ) :
    ∃ (x : ℕ → ℝ) (buys sells : ℕ → List ℝ) (Cb Cs : ℕ → ℝ), BatchMarket N k a κ v ε x buys sells Cb Cs := by
  have hx : ∃ x : ℕ → ℝ, ∀ t, x t = (if t = 0 then 0 else a*x (t-1))+κ*submittedFlow k x t+κ*v t+ε t := by
    let F : (t : ℕ) → ((s : ℕ) → s < t → ℝ) → ℝ := fun t g =>
      (if h : t = 0 then 0 else a*g (t-1) (by omega))+
        κ*∑ m ∈ (Finset.range t).attach, k m*g (t-1-m) (by have := Finset.mem_range.mp m.2; omega)+κ*v t+ε t
    refine ⟨fun t => Nat.strongRecOn (motive := fun _ => ℝ) t F, fun t => ?_⟩
    change Nat.strongRecOn (motive := fun _ => ℝ) t F = _
    rw [Nat.strongRecOn_eq]
    simp only [F, submittedFlow]
    rw [← Finset.sum_attach (Finset.range t)]
    by_cases h : t = 0 <;> simp [h]
  obtain ⟨x, hx⟩ := hx
  have hex (t : ℕ) : executedFlow [max (submittedFlow k x t) 0] [max (-submittedFlow k x t) 0]
      (max (submittedFlow k x t) 0) (max (-submittedFlow k x t) 0) = submittedFlow k x t := by
    unfold executedFlow
    rw [fills_uncongested _ (by simp) _ (by simp), fills_uncongested _ (by simp) _ (by simp)]
    simp only [List.sum_cons, List.sum_nil, add_zero]
    rcases le_total 0 (submittedFlow k x t) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  refine ⟨x, fun t => [max (submittedFlow k x t) 0], fun t => [max (-submittedFlow k x t) 0],
    fun t => max (submittedFlow k x t) 0, fun t => max (-submittedFlow k x t) 0,
    ⟨fun t _ => by simp, fun t _ => ⟨by simp, by simp⟩, fun t _ => ?_, fun t _ => ?_⟩⟩
  · have := hex t
    unfold executedFlow at this
    rw [fills_uncongested _ (by simp) _ (by simp), fills_uncongested _ (by simp) _ (by simp)] at this
    exact this
  · rw [hex]; exact hx t

end Batch

/-! ### Sniping under the two clocks -/

section Sniping

/-- **Exponential clock.** The probability that a batch closes within `Δ` is `1 - e^{-λ Δ} ≤ λ Δ`, and it is the same
for a batch that has already been open for any time `s`. -/
theorem sniping_exponential (lam Δ : ℝ) (hl : 0 < lam) (hΔ : 0 ≤ Δ) :
    expMeasure lam (Iic Δ) = ENNReal.ofReal (1-Real.exp (-(lam*Δ))) ∧
      1-Real.exp (-(lam*Δ)) ≤ lam*Δ ∧
      ∀ s, 0 ≤ s → (expMeasure lam)[|Ioi s] (Iic (s+Δ)) = ENNReal.ofReal (1-Real.exp (-(lam*Δ))) := by
  have hp := isProbabilityMeasure_expMeasure hl
  have hI (x : ℝ) (hx : 0 ≤ x) : expMeasure lam (Iic x) = ENNReal.ofReal (1-Real.exp (-(lam*x))) := by
    have h := cdf_expMeasure_eq hl x
    rw [ite_eq_left hx] at h
    rw [← h, ofReal_cdf]
  refine ⟨hI Δ hΔ, by linarith [Real.add_one_le_exp (-(lam*Δ))], fun s hs => ?_⟩
  have hIoi : expMeasure lam (Ioi s) = ENNReal.ofReal (Real.exp (-(lam*s))) := by
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hI s hs, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by
        have : Real.exp (-(lam*s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith)]
    congr 1; ring
  have hIoc : expMeasure lam (Ioi s ∩ Iic (s+Δ)) =
      ENNReal.ofReal (Real.exp (-(lam*s))-Real.exp (-(lam*(s+Δ)))) := by
    rw [Ioi_inter_Iic, ← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.mpr (by linarith))
      measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _), hI _ (by linarith), hI s hs,
      ← ENNReal.ofReal_sub _ (by
        have : Real.exp (-(lam*s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        linarith)]
    congr 1; ring
  rw [cond_apply measurableSet_Ioi, hIoi, hIoc, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show -(lam*(s+Δ)) = -(lam*s)+-(lam*Δ) by ring, Real.exp_add]
  have := (Real.exp_pos (-(lam*s))).ne'
  field_simp

/-- The share of a uniform arrival on `[0, T]` in the last `Δ`. -/
theorem uniform_last (T Δ : ℝ) (hT : 0 < T) (_h0 : 0 ≤ Δ) (h : Δ ≤ T) :
    volume[|Icc 0 T] (Icc (T-Δ) T) = ENNReal.ofReal (Δ/T) := by
  rw [cond_apply measurableSet_Icc, inter_eq_self_of_subset_right (Icc_subset_Icc (by linarith) le_rfl),
    Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by
      rw [inv_nonneg]; linarith)]
  congr 1; rw [sub_zero]; field_simp; ring

/-- **Jittered clock, arrival.** The batch lasts `τ + ζ` with `ζ` uniform on `[0, τ_j]`, and `Δ ≤ τ`. Given the
duration, a signal arriving uniformly in the batch falls in its last `Δ` with probability `Δ/(τ + ζ)`; averaged over the
jitter this is at most `Δ/τ`. -/
theorem sniping_jitter (τ τj Δ : ℝ) (hτj : 0 < τj) (hΔ : 0 < Δ) (h : Δ ≤ τ) :
    (∀ ζ, 0 ≤ ζ → volume[|Icc 0 (τ+ζ)] (Icc (τ+ζ-Δ) (τ+ζ)) = ENNReal.ofReal (Δ/(τ+ζ))) ∧
      ∫⁻ ζ, volume[|Icc 0 (τ+ζ)] (Icc (τ+ζ-Δ) (τ+ζ)) ∂(volume[|Icc 0 τj]) ≤ ENNReal.ofReal (Δ/τ) := by
  have h1 (ζ : ℝ) (hζ : 0 ≤ ζ) : volume[|Icc 0 (τ+ζ)] (Icc (τ+ζ-Δ) (τ+ζ)) = ENNReal.ofReal (Δ/(τ+ζ)) :=
    uniform_last (τ+ζ) Δ (by linarith) hΔ.le (by linarith)
  refine ⟨h1, ?_⟩
  have hv : volume (Icc (0:ℝ) τj) ≠ 0 := by rw [Real.volume_Icc]; simpa using hτj
  have : IsProbabilityMeasure (volume[|Icc 0 τj]) :=
    cond_isProbabilityMeasure_of_finite hv (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  calc _ ≤ ∫⁻ _, ENNReal.ofReal (Δ/τ) ∂(volume[|Icc 0 τj]) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_cond_mem measurableSet_Icc] with ζ hζ
        rw [h1 ζ hζ.1]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hΔ.le (by linarith) (by linarith [hζ.1]))
    _ = _ := by simp

/-- **Jittered clock, inside the closing window.** On entering the window the remaining time is uniform on `[0, τ_j]`
and the batch closes within `Δ` with probability `min(1, Δ/τ_j)`. After `s < τ_j` in the window, given that the batch is
still open, the probability is `min(1, Δ/(τ_j - s))`, which is nondecreasing in `s`. -/
theorem sniping_window (τj Δ : ℝ) (hτj : 0 < τj) (hΔ : 0 < Δ) :
    volume[|Icc 0 τj] (Iic Δ) = ENNReal.ofReal (min 1 (Δ/τj)) ∧
      (∀ s, 0 ≤ s → s < τj →
        (volume[|Icc 0 τj])[|Ioi s] (Iic (s+Δ)) = ENNReal.ofReal (min 1 (Δ/(τj-s)))) ∧
      ∀ s s', 0 ≤ s → s ≤ s' → s' < τj → min 1 (Δ/(τj-s)) ≤ min 1 (Δ/(τj-s')) := by
  have hw (s : ℝ) (hs : s < τj) : min τj (s+Δ)-s = (τj-s)*min 1 (Δ/(τj-s)) := by
    rw [mul_min_of_nonneg _ _ (by linarith), mul_one, mul_div_cancel₀ _ (by linarith : τj-s ≠ 0), ← min_sub_sub_right]
    congr 1; ring
  refine ⟨?_, fun s hs hs' => ?_, fun s s' hs hss hs' => min_le_min le_rfl
    (div_le_div_of_nonneg_left hΔ.le (by linarith) (by linarith))⟩
  · rw [cond_apply measurableSet_Icc, show Icc 0 τj ∩ Iic Δ = Icc 0 (min τj Δ) by
        ext x; simp [and_assoc], Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_mul (by rw [inv_nonneg]; linarith)]
    congr 1
    have := hw 0 hτj
    simp only [zero_add, sub_zero] at this ⊢
    rw [this]; field_simp
  · rw [cond_cond_eq_cond_inter' measurableSet_Icc measurableSet_Ioi (by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top),
      cond_apply (measurableSet_Icc.inter measurableSet_Ioi)]
    have e1 : Icc 0 τj ∩ Ioi s = Ioc s τj := by
      ext x; simp only [mem_inter_iff, mem_Icc, mem_Ioi, mem_Ioc]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by linarith [h.1], h.2⟩, h.1⟩⟩
    rw [e1, Ioc_inter_Iic, Real.volume_Ioc, Real.volume_Ioc, ← ENNReal.ofReal_inv_of_pos (by linarith),
      ← ENNReal.ofReal_mul (by rw [inv_nonneg]; linarith), hw s hs']
    congr 1
    have : τj-s ≠ 0 := by linarith
    field_simp

/-- The share `Δ/W` lies in `[0, 1]` for `0 ≤ Δ ≤ W` and decreases strictly in the length `W`. -/
theorem sniping_share (Δ W W' : ℝ) (hΔ : 0 < Δ) (h : Δ ≤ W) (hW : W < W') :
    Δ/W ∈ Icc (0:ℝ) 1 ∧ Δ/W' < Δ/W :=
  ⟨⟨div_nonneg hΔ.le (by linarith), (div_le_one (by linarith)).mpr h⟩,
    div_lt_div_of_pos_left hΔ (by linarith) hW⟩

end Sniping

end Paper1Revision95D
