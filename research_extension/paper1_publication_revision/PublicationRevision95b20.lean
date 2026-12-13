import PublicationRevision86

/-!
# Paper 1, Revision 95b, part 20: prices do not say which account is the largest class

`supp_S5_1_iii_label`: the sentence on labels in Proposition S5.1(iii). Renaming the classes changes neither the kernel nor the law of
any price record, and it moves the label of the largest class.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Paper1Revision95B

open Paper1Revision40 Paper1Revision82 Paper1Revision84 Paper1Revision86

/-- A price process of an economy is a price process of the same economy with the classes renamed. -/
theorem relabel_process {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {w r : Fin K → ℝ} {a κ : ℝ}
    {e x : ℤ → Ω → ℝ} (π : Equiv.Perm (Fin K)) (h : PassiveProcess P univ w r a κ e x) :
    PassiveProcess P univ (w ∘ π) (r ∘ π) a κ e x := by
  obtain ⟨y, h⟩ := h
  obtain ⟨C, h1, h2⟩ := h.bounded
  refine ⟨fun i => y (π i), ⟨h.memx, fun i _ t => h.memy (π i) (mem_univ _) t, fun t => ?_,
    fun i _ t => h.memory (π i) (mem_univ _) t, ⟨C, h1, fun i _ t => h2 (π i) (mem_univ _) t⟩⟩⟩
  filter_upwards [h.price t] with ω hω
  rw [hω]
  congr 3
  exact (Equiv.sum_comp π fun i => w i/(1-r i)*y i t ω).symm

/-- **Proposition S5.1(iii), the label.** Let class `i` be the only largest class of an economy and let `π` be a renaming of
the classes that moves it. The renamed economy has the same kernel at every lag, the same stationary price process satisfies the
equations of both, and the only largest class of the renamed economy is `π⁻¹ i ≠ i`. So no price record, of any length, says
which label the largest class carries. -/
theorem supp_S5_1_iii_label {K : ℕ} (w r : Fin K → ℝ) (i : Fin K) (hi : ∀ j, j ≠ i → w j/(1-r j) < w i/(1-r i))
    (π : Equiv.Perm (Fin K)) (hπ : π.symm i ≠ i) :
    (∀ j, kernelTap univ (w ∘ π) (r ∘ π) j = kernelTap univ w r j) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a κ : ℝ) (e x : ℤ → Ω → ℝ),
      PassiveProcess P univ w r a κ e x ↔ PassiveProcess P univ (w ∘ π) (r ∘ π) a κ e x) ∧
    (∀ j, j ≠ π.symm i → (w ∘ π) j/(1-(r ∘ π) j) < (w ∘ π) (π.symm i)/(1-(r ∘ π) (π.symm i))) ∧ π.symm i ≠ i := by
  have hk : ∀ j, kernelTap univ (w ∘ π) (r ∘ π) j = kernelTap univ w r j := fun j => by
    unfold kernelTap; exact Equiv.sum_comp π fun i => w i*r i^j
  refine ⟨hk, fun P a κ e x => ?_, fun j hj => ?_, hπ⟩
  · refine ⟨relabel_process π, fun h => ?_⟩
    have h1 := relabel_process π.symm h
    rwa [Function.comp_assoc, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, Function.comp_id] at h1
  · simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact hi _ fun h => hj (by rw [← h, Equiv.symm_apply_apply])

end Paper1Revision95B
