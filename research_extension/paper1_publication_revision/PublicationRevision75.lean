import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic

/-!
# Paper 1, revision 75: class-specific price impact (Technical Appendix, Proposition `prop:hetimpact`)

Technical Appendix, Section `app:hetimpact`. Each class `i` has its own price impact `κ i`, of either sign, activity
weight `q i`, merged weight `w i` and memory rate `r i`. Prices depend on the classes through the impact-weighted
kernel `∑ i, κ i * w i * r i ^ m`, and the budget is `a + ∑ i, κ i * q i`.

* `impactKernel_rescale`, `impactBudget_rescale`: dividing a class's impact by `c i ≠ 0` and multiplying its weights
  by `c i` changes neither the kernel nor the budget, so impacts and weights are not identified separately.
* `impactKernel_common`, `impactBudget_common`: with one impact for every class, the kernel is that impact times the
  kernel of the weights, and the budget is the budget of the main text.
* `impact_uniform_cut_kernel`, `impact_uniform_cut_budget`: scaling every class's flow by `θ` scales the kernel by `θ`, and the
  budget becomes `a + θ * (budget - a)`, whatever the impacts.
* `halt_budget`, `halt_raises_iff`: halting class `d` changes the budget by `- κ d * q d`; it raises the budget
  exactly when `κ d * q d < 0`.
* `same_memory_flow`, `same_memory_halt_gap`: two classes with one memory. Moving `d / q₁` of impact to the first
  class and `d / q₂` away from the second leaves their joint contribution to the price unchanged at every value `y`
  of the common signal, and changes the budget after a halt of the first class by `d`.
* `small_gain_cut`: if the loop gain `g` has modulus below one and `0 ≤ a < 1`, the gain after a uniform cut,
  `a + θ (g - a)`, has modulus below one for every `θ` in `[0, 1]`.

On paper only: that the price law is a function of the kernel (the model's recursion), the identification of a signed
measure from its moments, the identification of every impact when the memory rates are distinct, the necessity of
budget below one, and the passage from the bound on the loop gain to stability (the maximum principle).
-/

namespace Paper1Revision75

open Finset

/-- Tap `m` of the impact-weighted kernel. -/
noncomputable def impactKernel {K : ℕ} (κ w r : Fin K → ℝ) (m : ℕ) : ℝ := ∑ i, κ i * w i * r i ^ m

/-- The budget with class-specific impacts. -/
noncomputable def impactBudget {K : ℕ} (a : ℝ) (κ q : Fin K → ℝ) : ℝ := a + ∑ i, κ i * q i

theorem impactKernel_rescale {K : ℕ} (κ w r c : Fin K → ℝ) (hc : ∀ i, c i ≠ 0) (m : ℕ) :
    impactKernel (fun i => κ i / c i) (fun i => c i * w i) r m = impactKernel κ w r m := by
  unfold impactKernel
  apply Finset.sum_congr rfl
  intro i _
  have h := hc i
  field_simp

theorem impactBudget_rescale {K : ℕ} (a : ℝ) (κ q c : Fin K → ℝ) (hc : ∀ i, c i ≠ 0) :
    impactBudget a (fun i => κ i / c i) (fun i => c i * q i) = impactBudget a κ q := by
  unfold impactBudget
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h := hc i
  field_simp

theorem impactKernel_common {K : ℕ} (lam : ℝ) (w r : Fin K → ℝ) (m : ℕ) :
    impactKernel (fun _ => lam) w r m = lam * ∑ i, w i * r i ^ m := by
  unfold impactKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem impactBudget_common {K : ℕ} (a lam : ℝ) (q : Fin K → ℝ) :
    impactBudget a (fun _ => lam) q = a + lam * ∑ i, q i := by
  unfold impactBudget
  rw [Finset.mul_sum]

theorem impact_uniform_cut_kernel {K : ℕ} (θ : ℝ) (κ w r : Fin K → ℝ) (m : ℕ) :
    impactKernel κ (fun i => θ * w i) r m = θ * impactKernel κ w r m := by
  unfold impactKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem impact_uniform_cut_budget {K : ℕ} (a θ : ℝ) (κ q : Fin K → ℝ) :
    impactBudget a κ (fun i => θ * q i) = a + θ * (impactBudget a κ q - a) := by
  unfold impactBudget
  have h : ∑ i, κ i * (θ * q i) = θ * ∑ i, κ i * q i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  ring

theorem halt_budget {K : ℕ} (a : ℝ) (κ q q' : Fin K → ℝ) (d : Fin K) (hd : q' d = 0)
    (hne : ∀ i, i ≠ d → q' i = q i) : impactBudget a κ q' = impactBudget a κ q - κ d * q d := by
  unfold impactBudget
  have h1 := Finset.add_sum_erase Finset.univ (fun i => κ i * q' i) (Finset.mem_univ d)
  have h2 := Finset.add_sum_erase Finset.univ (fun i => κ i * q i) (Finset.mem_univ d)
  have h3 : ∑ i ∈ Finset.univ.erase d, κ i * q' i = ∑ i ∈ Finset.univ.erase d, κ i * q i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hne i (Finset.ne_of_mem_erase hi)]
  simp only [hd, mul_zero, zero_add] at h1
  linarith

theorem halt_raises_iff {K : ℕ} (a : ℝ) (κ q q' : Fin K → ℝ) (d : Fin K) (hd : q' d = 0)
    (hne : ∀ i, i ≠ d → q' i = q i) : impactBudget a κ q < impactBudget a κ q' ↔ κ d * q d < 0 := by
  rw [halt_budget a κ q q' d hd hne]
  constructor <;> intro h <;> linarith

theorem same_memory_flow (κ₁ κ₂ q₁ q₂ d y : ℝ) (h1 : q₁ ≠ 0) (h2 : q₂ ≠ 0) :
    (κ₁ + d / q₁) * (q₁ * y) + (κ₂ - d / q₂) * (q₂ * y) = κ₁ * (q₁ * y) + κ₂ * (q₂ * y) := by
  field_simp
  ring

theorem same_memory_halt_gap (a κ₂ q₂ d : ℝ) (h2 : q₂ ≠ 0) :
    (a + κ₂ * q₂) - (a + (κ₂ - d / q₂) * q₂) = d := by
  field_simp
  ring

theorem small_gain_cut (a θ : ℝ) (g : ℂ) (ha0 : 0 ≤ a) (ha1 : a < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hg : ‖g‖ < 1) : ‖(a : ℂ) + (θ : ℂ) * (g - (a : ℂ))‖ < 1 := by
  have hrw : (a : ℂ) + (θ : ℂ) * (g - (a : ℂ)) = ((1 - θ) * a : ℝ) + (θ : ℂ) * g := by
    push_cast
    ring
  rw [hrw]
  have h1 : ‖(((1 - θ) * a : ℝ) : ℂ)‖ = (1 - θ) * a := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by linarith) ha0)]
  have h2 : ‖(θ : ℂ) * g‖ = θ * ‖g‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ0]
  have h3 := norm_add_le ((((1 - θ) * a : ℝ)) : ℂ) ((θ : ℂ) * g)
  rw [h1, h2] at h3
  rcases eq_or_lt_of_le hθ0 with h0 | hpos
  · rw [← h0] at h3
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h3
    rw [← h0]
    simp only [sub_zero, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    simpa [Complex.norm_real, Real.norm_of_nonneg ha0] using ha1
  · have h4 : θ * ‖g‖ < θ := by nlinarith
    have h5 : (1 - θ) * a ≤ 1 - θ := by nlinarith
    linarith

end Paper1Revision75
