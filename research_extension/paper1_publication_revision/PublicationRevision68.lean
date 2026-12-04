import Mathlib.Topology.Sion
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Paper 1, revision 68: the minimax step behind the duality formulas

Online Supplement, Theorem `thm:questions`(iv) and Section S18, equation (14). Both proofs exchange a supremum over a
convex, weak-* compact set of measures with an infimum over coefficient vectors, "by Sion's minimax theorem". The
registers listed that exchange as proved on paper only.

This file proves the exchange once, in the form both results use. `X` is a compact convex set in a topological
vector space, `F` a normed space of coefficient vectors, `obj` the linear answer and `pair x c` the pairing of the
measurements of `x` with the coefficients `c`.

* `exists_maximin_ge`: for `Λ(x, c)` concave and continuous in `x` on `X`, convex and continuous in `c`, there is
  `x⋆ ∈ X` such that every number `d` with `d ≤ sup_x Λ(x, c)` for all `c` (attained at some `x`) satisfies
  `d ≤ Λ(x⋆, c)` for all `c`. This is `max_x inf_c Λ ≥ inf_c max_x Λ` with the outer maximum attained. The proof is
  Mathlib's `Sion.minimax'` for the extended-real function `-Λ`.
* `norm_constraint_duality`: with `Λ(x, c) = obj x - pair x c + δ ‖c‖`, the point `x⋆` satisfies the constraint
  `pair x⋆ c ≤ δ ‖c‖` for every `c`, and `obj x⋆` is at least every lower bound of the dual objective
  `c ↦ max_x (obj x - pair x c) + δ ‖c‖`.

Revision 69 applies the second statement to measures on a compact space.
-/

namespace Paper1Revision68

open Set Filter Topology

section Maximin

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {F : Type*} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
  [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]

/-- **Max-min is at least min-max, with the maximum attained.** `X` compact and convex, `Λ(·, c)` concave and
continuous on `X`, `Λ(x, ·)` convex and continuous. There is `x⋆ ∈ X` with `d ≤ Λ(x⋆, c)` for every `c`, for every
`d` that is below `max_x Λ(x, c)` for every `c`. -/
theorem exists_maximin_ge {X : Set E} (ne_X : X.Nonempty) (cX : Convex ℝ X) (kX : IsCompact X)
    (Λ : E → F → ℝ)
    (hcont_x : ∀ c, ContinuousOn (fun x => Λ x c) X)
    (hconc_x : ∀ c, ConcaveOn ℝ X (fun x => Λ x c))
    (hcont_c : ∀ x ∈ X, Continuous (fun c => Λ x c))
    (hconv_c : ∀ x ∈ X, ConvexOn ℝ univ (fun c => Λ x c)) :
    ∃ x ∈ X, ∀ d : ℝ, (∀ c, ∃ y ∈ X, d ≤ Λ y c) → ∀ c, d ≤ Λ x c := by
  have hmono : Monotone Real.toEReal := fun a b h => EReal.coe_le_coe_iff.2 h
  set f : E → F → EReal := fun x c => ((-(Λ x c) : ℝ) : EReal) with hf
  have hfy : ∀ c ∈ (univ : Set F), LowerSemicontinuousOn (fun x : E => f x c) X := by
    intro c _
    have h1 : ContinuousOn (fun x : E => f x c) X :=
      continuous_coe_real_ereal.comp_continuousOn (hcont_x c).neg
    exact h1.lowerSemicontinuousOn
  have hfy' : ∀ c ∈ (univ : Set F), QuasiconvexOn ℝ X (fun x => f x c) := by
    intro c _
    have h1 : ConvexOn ℝ X (fun x => -(Λ x c)) := (hconc_x c).neg
    exact QuasiconvexOn.monotone_comp (g := Real.toEReal) hmono h1.quasiconvexOn
  have hfx : ∀ x ∈ X, UpperSemicontinuousOn (fun c : F => f x c) univ := by
    intro x hx
    have h1 : Continuous (fun c : F => f x c) :=
      continuous_coe_real_ereal.comp (hcont_c x hx).neg
    exact h1.upperSemicontinuous.upperSemicontinuousOn _
  have hfx' : ∀ x ∈ X, QuasiconcaveOn ℝ univ (fun c => f x c) := by
    intro x hx
    have h1 : ConcaveOn ℝ univ (fun c => -(Λ x c)) := (hconv_c x hx).neg
    exact QuasiconcaveOn.monotone_comp (g := Real.toEReal) hmono h1.quasiconcaveOn
  have hmm : (⨅ x ∈ X, ⨆ c ∈ (univ : Set F), f x c) = ⨆ c ∈ (univ : Set F), ⨅ x ∈ X, f x c :=
    Sion.minimax' ne_X cX kX hfy hfy' convex_univ hfx hfx'
  have hlsc : LowerSemicontinuousOn (fun x => ⨆ c ∈ (univ : Set F), f x c) X := fun x hx => by
    apply lowerSemicontinuousWithinAt_iSup
    intro i
    exact lowerSemicontinuousWithinAt_iSup fun hi => hfy i hi x hx
  obtain ⟨a, ha, ha'⟩ := LowerSemicontinuousOn.exists_isMinOn ne_X kX hlsc
  refine ⟨a, ha, fun d hd c => ?_⟩
  have h1 : (⨆ c ∈ (univ : Set F), ⨅ x ∈ X, f x c) ≤ ((-d : ℝ) : EReal) := by
    refine iSup₂_le fun c' _ => ?_
    obtain ⟨y, hy, hdy⟩ := hd c'
    exact (iInf₂_le y hy).trans (EReal.coe_le_coe_iff.2 (neg_le_neg hdy))
  have h2 : (⨆ c ∈ (univ : Set F), f a c) ≤ ⨅ x ∈ X, ⨆ c ∈ (univ : Set F), f x c :=
    le_iInf₂ fun x hx => isMinOn_iff.mp ha' x hx
  have h3 : f a c ≤ ((-d : ℝ) : EReal) :=
    (le_iSup₂ (f := fun c _ => f a c) c (mem_univ c)).trans (h2.trans (hmm.le.trans h1))
  have h4 : -(Λ a c) ≤ -d := EReal.coe_le_coe_iff.1 h3
  linarith

end Maximin

section NormConstraint

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Duality under a norm constraint.** `obj` is the answer, `pair x c` pairs the measurements of `x` with a
coefficient vector `c`, and `x₀` is a point of `X` that satisfies the constraint `pair x₀ c ≤ δ ‖c‖` for all `c`.
There is a point `x⋆ ∈ X` that satisfies the constraint and whose answer is at least every lower bound of the dual
objective `c ↦ max_y (obj y - pair y c) + δ ‖c‖`. -/
theorem norm_constraint_duality {X : Set E} (cX : Convex ℝ X) (kX : IsCompact X)
    (obj : E → ℝ) (pair : E → F → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hobj_cont : ContinuousOn obj X) (hobj_conc : ConcaveOn ℝ X obj)
    (hpair_cont_x : ∀ c, ContinuousOn (fun x => pair x c) X)
    (hpair_conv_x : ∀ c, ConvexOn ℝ X (fun x => pair x c))
    (hpair_cont_c : ∀ x ∈ X, Continuous (fun c => pair x c))
    (hpair_conc_c : ∀ x ∈ X, ConcaveOn ℝ univ (fun c => pair x c))
    (hpair_hom : ∀ x ∈ X, ∀ (s : ℝ) (c : F), 0 ≤ s → pair x (s • c) = s * pair x c)
    {x₀ : E} (hx₀ : x₀ ∈ X) (hfeas₀ : ∀ c, pair x₀ c ≤ δ * ‖c‖) :
    ∃ x ∈ X, (∀ c, pair x c ≤ δ * ‖c‖) ∧
      ∀ d : ℝ, (∀ c, ∃ y ∈ X, d ≤ obj y - pair y c + δ * ‖c‖) → d ≤ obj x := by
  have hnorm : ConvexOn ℝ (univ : Set F) (fun c : F => δ * ‖c‖) := by
    have h := (convexOn_univ_norm (E := F)).smul hδ
    simpa [smul_eq_mul] using h
  obtain ⟨x, hx, hmax⟩ := exists_maximin_ge ⟨x₀, hx₀⟩ cX kX
    (fun x c => obj x - pair x c + δ * ‖c‖)
    (fun c => (hobj_cont.sub (hpair_cont_x c)).add continuousOn_const)
    (fun c => (hobj_conc.sub (hpair_conv_x c)).add_const _)
    (fun x hx => (continuous_const.sub (hpair_cont_c x hx)).add (continuous_const.mul continuous_norm))
    (fun x hx => ((convexOn_const (obj x) convex_univ).sub (hpair_conc_c x hx)).add hnorm)
  have hzero : pair x 0 = 0 := by
    have h := hpair_hom x hx 0 0 le_rfl
    simpa using h
  refine ⟨x, hx, ?_, ?_⟩
  · -- the constraint: otherwise scaling `c` sends `Λ(x, s c)` to `-∞`, below `obj x₀`
    have hlow : ∀ c, obj x₀ ≤ obj x - pair x c + δ * ‖c‖ :=
      hmax (obj x₀) fun c => ⟨x₀, hx₀, by have := hfeas₀ c; linarith⟩
    intro c
    by_contra hc
    have hc := not_le.mp hc
    set γ : ℝ := pair x c - δ * ‖c‖ with hγ
    have hγpos : 0 < γ := by rw [hγ]; linarith
    set s : ℝ := (|obj x - obj x₀| + 1) / γ with hs
    have hspos : 0 < s := div_pos (by positivity) hγpos
    have h1 := hlow (s • c)
    rw [hpair_hom x hx s c hspos.le, norm_smul, Real.norm_eq_abs, abs_of_pos hspos] at h1
    have h2 : s * γ = |obj x - obj x₀| + 1 := by rw [hs]; field_simp
    have h3 : obj x - obj x₀ ≤ |obj x - obj x₀| := le_abs_self _
    have h4 : s * pair x c - δ * (s * ‖c‖) = s * γ := by rw [hγ]; ring
    linarith
  · intro d hd
    have h := hmax d hd 0
    rw [hzero, norm_zero] at h
    linarith

end NormConstraint

end Paper1Revision68
