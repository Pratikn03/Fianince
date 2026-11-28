import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paper 1, revision of 28 November 2026: the uniform cut in equilibrium and the other new results

Deterministic steps of Main Theorem 7.3 (the uniform cut in the dealer equilibrium), Theorem 7.4(iv) (the pilot in
equilibrium), Theorem 7.1(iii) (the budget from the summed impulse response of reset records), the two-sided bound
in Theorem 7.11(ii), and Theorem 5.2 (one passive pricing-error record). Populations are finite: group `i ∈ s` has
merged weight `w i` and memory rate `r i`.

* `S_M(z) = Σ w_i/(z − r_i)` is `p1SM`; the low-impact dealer root `κ_−(D)` is `p1KappaMinus`; the post-cut
  equilibrium condition (Main equation (Fcut)) is `p1Fcut`; the post-cut budget formula of Theorem 7.3(i) is
  `p1PostBudget`; the budget of the reduced form is `p1ReducedBudget`.
-/

namespace CurrentMM

open Finset Set Filter Topology

/-! ### Definitions -/

/-- The Stieltjes transform `S_M(z) = Σ_i w_i/(z − r_i)` of a finite population. -/
noncomputable def p1SM {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ s, w i / (z - r i)

/-- The low-impact dealer root `κ_−(D) = D{(D − ā) − [(D − ā)² − 4A²σ_F²σ_ξ²]^{1/2}}/(2Aσ_ξ²)`. -/
noncomputable def p1KappaMinus (abar A sF2 sX2 D : ℝ) : ℝ :=
  D * ((D - abar) - Real.sqrt ((D - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2)) / (2 * A * sX2)

/-- Main equation (Fcut): `F(D; θ) = D − 1 + θ κ_−(D) S_M(D)`. -/
noncomputable def p1Fcut {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (abar A sF2 sX2 θ D : ℝ) : ℝ :=
  D - 1 + θ * p1KappaMinus abar A sF2 sX2 D * p1SM s w r D

/-- The post-cut budget of Theorem 7.3(i) as a function of the root: `1 − (1 − ā/D) S_M(1)/S_M(D)`. -/
noncomputable def p1PostBudget {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (abar D : ℝ) : ℝ :=
  1 - (1 - abar / D) * p1SM s w r 1 / p1SM s w r D

/-- The budget of the reduced form at a root `D` with impact `κ`: `a* + κ* Σ_i w̃_i/(1 − r_i)` with `a* = ā/D`,
`κ* = κ/D` and effective weights `w̃_i = θ w_i (D − ā)/(D − r_i)`. -/
noncomputable def p1ReducedBudget {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (abar κ θ D : ℝ) : ℝ :=
  abar / D + (κ / D) * ∑ i ∈ s, (θ * w i * (D - abar) / (D - r i)) / (1 - r i)

/-! ### Theorem 7.3(i): the post-cut budget -/

/-- **Theorem 7.3(i).** At a root `D` of the post-cut equilibrium condition (`κθ S_M(D) = 1 − D`), the budget of
the reduced form is `1 − (1 − ā/D) S_M(1)/S_M(D)`; the cut level `θ` and the impact `κ` cancel. -/
theorem p1_eqcut_budget {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (abar κ θ D : ℝ)
    (hD0 : D ≠ 0) (hD1 : D ≠ 1) (hrD : ∀ i ∈ s, r i ≠ D) (hr1 : ∀ i ∈ s, r i ≠ 1)
    (hS : p1SM s w r D ≠ 0) (hroot : κ * θ * p1SM s w r D = 1 - D) :
    p1ReducedBudget s w r abar κ θ D = p1PostBudget s w r abar D := by
  have h3 : 1 - D ≠ 0 := sub_ne_zero.mpr (Ne.symm hD1)
  have hpf : ∑ i ∈ s, (θ * w i * (D - abar) / (D - r i)) / (1 - r i)
      = θ * (D - abar) / (1 - D) * (p1SM s w r D - p1SM s w r 1) := by
    unfold p1SM
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : D - r i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hrD i hi))
    have h2 : 1 - r i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hr1 i hi))
    field_simp
    ring
  unfold p1ReducedBudget p1PostBudget
  rw [hpf]
  have hk : κ / D * (θ * (D - abar) / (1 - D) * (p1SM s w r D - p1SM s w r 1))
      = (κ * θ * p1SM s w r D) * (D - abar) * (p1SM s w r D - p1SM s w r 1)
          / (D * (1 - D) * p1SM s w r D) := by
    field_simp
  rw [hk, hroot]
  field_simp
  ring

/-- **The first autoregressive coefficient reads off the dealer root.** At a root, `φ₀ = a* + κ* k̃₀ = 1 + ā − D`,
where `k̃₀ = Σ_i w̃_i` is the effective mass. -/
theorem p1_eqcut_phi0 {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (abar κ θ D : ℝ) (hD0 : D ≠ 0)
    (hroot : κ * θ * p1SM s w r D = 1 - D) :
    abar / D + (κ / D) * ∑ i ∈ s, θ * w i * (D - abar) / (D - r i) = 1 + abar - D := by
  have e1 : ∑ i ∈ s, θ * w i * (D - abar) / (D - r i) = θ * (D - abar) * p1SM s w r D := by
    unfold p1SM
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  have e2 : κ / D * (θ * (D - abar) * p1SM s w r D) = (κ * θ * p1SM s w r D) * (D - abar) / D := by ring
  rw [e2, hroot]
  field_simp
  ring

/-! ### Theorem 7.3(ii): direction -/

theorem p1_SM_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w r : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) (z : ℝ)
    (hz : ∀ i ∈ s, r i < z) : 0 < p1SM s w r z :=
  Finset.sum_pos (fun i hi => div_pos (hw i hi) (sub_pos.mpr (hz i hi))) hs

/-- `S_M` is strictly decreasing to the right of every memory rate. -/
theorem p1_SM_strictAntiOn {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w r : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (lo : ℝ) (hlo : ∀ i ∈ s, r i ≤ lo) :
    StrictAntiOn (p1SM s w r) (Ioi lo) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  unfold p1SM
  apply Finset.sum_lt_sum_of_nonempty hs
  intro i hi
  have hxi : 0 < x - r i := by linarith [hlo i hi]
  have hyi : 0 < y - r i := by linarith [hlo i hi]
  rw [div_lt_div_iff₀ hyi hxi]
  nlinarith [hw i hi]

theorem p1_SM_continuousOn {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (lo : ℝ) (hlo : ∀ i ∈ s, r i ≤ lo) :
    ContinuousOn (p1SM s w r) (Ioi lo) := by
  unfold p1SM
  refine continuousOn_finsetSum s fun i hi => ?_
  refine ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) fun z hz => ?_
  simp only [Set.mem_Ioi] at hz
  have := hlo i hi
  exact sub_ne_zero.mpr (by intro h; rw [h] at hz; linarith)

/-- **Theorem 7.3(ii), first claim.** The post-cut budget `1 − (1 − ā/D) S_M(1)/S_M(D)` is strictly decreasing in
`D` to the right of `ā ≥ 0` and of every memory rate (all rates below one, weights positive). -/
theorem p1_postBudget_strictAntiOn {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w r : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (abar lo : ℝ) (habar : 0 ≤ abar) (hlo : abar < lo) (hrlo : ∀ i ∈ s, r i ≤ lo)
    (hr1 : ∀ i ∈ s, r i < 1) :
    StrictAntiOn (p1PostBudget s w r abar) (Ioi lo) := by
  intro x hx y hy hxy
  have hx' : lo < x := hx
  have hy' : lo < y := hy
  unfold p1PostBudget
  have hx0 : 0 < x := by linarith
  have hS1 : 0 < p1SM s w r 1 := p1_SM_pos s hs w r hw 1 hr1
  have hSx : 0 < p1SM s w r x := p1_SM_pos s hs w r hw x fun i hi => by linarith [hrlo i hi]
  have hSy : 0 < p1SM s w r y := p1_SM_pos s hs w r hw y fun i hi => by linarith [hrlo i hi]
  have hSxy : p1SM s w r y < p1SM s w r x := p1_SM_strictAntiOn s hs w r hw lo hrlo hx hy hxy
  have hax : 0 < 1 - abar / x := by
    rw [sub_pos, div_lt_one hx0]
    linarith
  have hxy' : 1 - abar / x ≤ 1 - abar / y := by
    have : abar / y ≤ abar / x := div_le_div_of_nonneg_left habar hx0 hxy.le
    linarith
  have hq : p1SM s w r 1 / p1SM s w r x < p1SM s w r 1 / p1SM s w r y := by
    rw [div_lt_div_iff₀ hSx hSy]
    nlinarith
  have key : (1 - abar / x) * p1SM s w r 1 / p1SM s w r x
      < (1 - abar / y) * p1SM s w r 1 / p1SM s w r y := by
    rw [mul_div_assoc, mul_div_assoc]
    calc (1 - abar / x) * (p1SM s w r 1 / p1SM s w r x)
        < (1 - abar / x) * (p1SM s w r 1 / p1SM s w r y) := mul_lt_mul_of_pos_left hq hax
      _ ≤ (1 - abar / y) * (p1SM s w r 1 / p1SM s w r y) :=
          mul_le_mul_of_nonneg_right hxy' (div_pos hS1 hSy).le
  linarith

/-- The dealer root `κ_−(D)` is positive to the right of `ā` (with `A, σ_F², σ_ξ² > 0`). -/
theorem p1_kappaMinus_pos (abar A sF2 sX2 D : ℝ) (hA : 0 < A) (hF : 0 < sF2) (hX : 0 < sX2) (hD : 0 < D)
    (hDa : abar < D) : 0 < p1KappaMinus abar A sF2 sX2 D := by
  unfold p1KappaMinus
  have hc : 0 < 4 * A ^ 2 * sF2 * sX2 := by positivity
  have hu : 0 < D - abar := sub_pos.mpr hDa
  have hsq : Real.sqrt ((D - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2) < D - abar := by
    rw [Real.sqrt_lt' hu]
    linarith
  have h1 : 0 < (D - abar) - Real.sqrt ((D - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2) := by linarith
  exact div_pos (mul_pos hD h1) (by positivity)

theorem p1_kappaMinus_continuous (abar A sF2 sX2 : ℝ) :
    Continuous fun D => p1KappaMinus abar A sF2 sX2 D := by
  unfold p1KappaMinus
  fun_prop

/-- `κ_−(D) ≤ D(D − ā)/(2Aσ_ξ²)`: in particular `κ_− ≤ 1/(2Aσ_ξ²)` on `[ā, 1]` when `ā ≥ 0`. -/
theorem p1_kappaMinus_le (abar A sF2 sX2 D : ℝ) (hA : 0 < A) (hX : 0 < sX2) (hD : 0 ≤ D) :
    p1KappaMinus abar A sF2 sX2 D ≤ D * (D - abar) / (2 * A * sX2) := by
  unfold p1KappaMinus
  have h2 : 0 < 2 * A * sX2 := by positivity
  apply div_le_div_of_nonneg_right _ h2.le
  have : 0 ≤ Real.sqrt ((D - abar) ^ 2 - 4 * A ^ 2 * sF2 * sX2) := Real.sqrt_nonneg _
  nlinarith

/-- **A cut moves the largest root up (abstract form).** Let `G` be continuous and positive on `[D, 1]`, `D` a
root of `x − 1 + θ G(x)` and `0 ≤ θ' < θ`. Then the largest root of `x − 1 + θ' G(x)` in `(·, 1]` lies strictly
above `D`. No derivative condition is used. -/
theorem p1_cut_raises_largest_root (G : ℝ → ℝ) (θ θ' D D' : ℝ) (hθ' : 0 ≤ θ') (hθθ' : θ' < θ) (hD : D ≤ 1)
    (hG : ContinuousOn G (Icc D 1)) (hGpos : ∀ x ∈ Icc D 1, 0 < G x) (hroot : D - 1 + θ * G D = 0)
    (hlargest : ∀ x ∈ Ioc D' 1, x - 1 + θ' * G x ≠ 0) :
    D < D' := by
  have hGD := hGpos D ⟨le_rfl, hD⟩
  have hFD : D - 1 + θ' * G D < 0 := by nlinarith [mul_pos (sub_pos.mpr hθθ') hGD]
  have hG1 := hGpos 1 ⟨hD, le_rfl⟩
  have hF1 : 0 ≤ (1 : ℝ) - 1 + θ' * G 1 := by nlinarith
  have hcont : ContinuousOn (fun x => x - 1 + θ' * G x) (Icc D 1) :=
    (continuousOn_id.sub continuousOn_const).add (continuousOn_const.mul hG)
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hD hcont ⟨hFD.le, hF1⟩
  have hx0' : x - 1 + θ' * G x = 0 := hx0
  have hxD : D < x := by
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst h
      linarith
    · exact h
  by_contra hcon
  have hcon' : D' ≤ D := le_of_not_gt hcon
  exact hlargest x ⟨by linarith, hx.2⟩ hx0'

/-- **Theorem 7.3(ii), principal equilibrium.** Let `D` be any root of (Fcut) at cut level `θ` and `0 ≤ θ' < θ`.
Every `D'` with no root of (Fcut) at level `θ'` in `(D', 1]` (in particular the largest root, the principal
equilibrium after the cut) satisfies `D < D'`, and the post-cut budget `1 − (1 − ā/D) S_M(1)/S_M(D)` is strictly
lower at `D'` than at `D`. So on the principal equilibrium a cut lowers the budget. -/
theorem p1_eqcut_principal_cut_lowers_budget {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w r : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (abar A sF2 sX2 lo θ θ' D D' : ℝ) (habar : 0 ≤ abar) (hA : 0 < A)
    (hF : 0 < sF2) (hX : 0 < sX2) (hlo : abar < lo) (hrlo : ∀ i ∈ s, r i ≤ lo) (hθ' : 0 ≤ θ')
    (hθθ' : θ' < θ) (hDlo : lo < D) (hD1 : D ≤ 1) (hroot : p1Fcut s w r abar A sF2 sX2 θ D = 0)
    (hlargest : ∀ x ∈ Ioc D' 1, p1Fcut s w r abar A sF2 sX2 θ' x ≠ 0) :
    D < D' ∧ p1PostBudget s w r abar D' < p1PostBudget s w r abar D := by
  set G : ℝ → ℝ := fun x => p1KappaMinus abar A sF2 sX2 x * p1SM s w r x with hGdef
  have hsub : Icc D 1 ⊆ Ioi lo := fun x hx => lt_of_lt_of_le hDlo hx.1
  have hGc : ContinuousOn G (Icc D 1) :=
    ((p1_kappaMinus_continuous abar A sF2 sX2).continuousOn.mul
      (p1_SM_continuousOn s w r lo hrlo)).mono hsub
  have hGp : ∀ x ∈ Icc D 1, 0 < G x := by
    intro x hx
    have hxlo : lo < x := hsub hx
    have hx0 : 0 < x := by linarith
    exact mul_pos (p1_kappaMinus_pos abar A sF2 sX2 x hA hF hX hx0 (by linarith))
      (p1_SM_pos s hs w r hw x fun i hi => by linarith [hrlo i hi])
  have hF : ∀ t x, p1Fcut s w r abar A sF2 sX2 t x = x - 1 + t * G x := by
    intro t x
    simp only [p1Fcut, hGdef]
    ring
  have hDD' : D < D' := by
    refine p1_cut_raises_largest_root G θ θ' D D' hθ' hθθ' hD1 hGc hGp ?_ ?_
    · rw [← hF]; exact hroot
    · intro x hx; rw [← hF]; exact hlargest x hx
  refine ⟨hDD', ?_⟩
  have hr1 : ∀ i ∈ s, r i < 1 := fun i hi => by linarith [hrlo i hi]
  exact p1_postBudget_strictAntiOn s hs w r hw abar lo habar hlo hrlo hr1 hDlo
    (show lo < D' by linarith) hDD'

/-! ### Theorem 7.3(ii): roots away from the principal one -/

/-- Near a zero with negative derivative, a function is positive just to the left. -/
theorem p1_pos_left_of_neg_deriv (f : ℝ → ℝ) (d D : ℝ) (hf : HasDerivAt f d D) (hd : d < 0) (h0 : f D = 0) :
    ∃ δ > 0, ∀ x ∈ Ioo (D - δ) D, 0 < f x := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hf
  have hev : ∀ᶠ y in 𝓝[≠] D, slope f D y < 0 := ht.eventually (gt_mem_nhds hd)
  have hsub : Iio D ⊆ ({D}ᶜ : Set ℝ) := fun y hy => Set.mem_compl_singleton_iff.mpr (ne_of_lt hy)
  have hev' : ∀ᶠ y in 𝓝[<] D, slope f D y < 0 := hev.filter_mono (nhdsWithin_mono D hsub)
  obtain ⟨l, hl, hIoo⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev'
  have hl' : l < D := hl
  refine ⟨D - l, by linarith, fun x hx => ?_⟩
  have hx' : x ∈ Ioo l D := ⟨by linarith [hx.1], hx.2⟩
  have hs : slope f D x < 0 := hIoo hx'
  rw [slope_def_field, h0, sub_zero] at hs
  have hxD : x - D < 0 := by linarith [hx.2]
  rcases div_neg_iff.mp hs with h | h
  · exact h.1
  · linarith [h.2]

/-- Near a zero with positive derivative, a function is positive just to the right. -/
theorem p1_pos_right_of_pos_deriv (f : ℝ → ℝ) (d D : ℝ) (hf : HasDerivAt f d D) (hd : 0 < d) (h0 : f D = 0) :
    ∃ δ > 0, ∀ x ∈ Ioo D (D + δ), 0 < f x := by
  have ht := hasDerivAt_iff_tendsto_slope.mp hf
  have hev : ∀ᶠ y in 𝓝[≠] D, 0 < slope f D y := ht.eventually (lt_mem_nhds hd)
  have hsub : Ioi D ⊆ ({D}ᶜ : Set ℝ) := fun y hy => Set.mem_compl_singleton_iff.mpr (ne_of_gt hy)
  have hev' : ∀ᶠ y in 𝓝[>] D, 0 < slope f D y := hev.filter_mono (nhdsWithin_mono D hsub)
  obtain ⟨u, hu, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev'
  have hu' : D < u := hu
  refine ⟨u - D, by linarith, fun x hx => ?_⟩
  have hx' : x ∈ Ioo D u := ⟨hx.1, by linarith [hx.2]⟩
  have hs : 0 < slope f D x := hIoo hx'
  rw [slope_def_field, h0, sub_zero] at hs
  have hxD : 0 < x - D := by linarith [hx.1]
  rcases div_pos_iff.mp hs with h | h
  · exact h.1
  · linarith [h.2]

/-- **Theorem 7.3(ii), a root where `∂_D F < 0`.** For every `ε > 0` there is `η > 0` such that every cut
`θ' ∈ (θ − η, θ)` leaves a root of (Fcut) in `(D − ε, D)`, and the post-cut budget there is strictly higher than
at `D`: on such a root a cut raises the budget. -/
theorem p1_eqcut_negslope_cut_raises_budget {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w r : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (abar A sF2 sX2 lo θ D d : ℝ) (habar : 0 ≤ abar) (hA : 0 < A) (hF : 0 < sF2)
    (hX : 0 < sX2) (hlo : abar < lo) (hrlo : ∀ i ∈ s, r i ≤ lo) (hDlo : lo < D) (hD1 : D ≤ 1)
    (hroot : p1Fcut s w r abar A sF2 sX2 θ D = 0)
    (hderiv : HasDerivAt (p1Fcut s w r abar A sF2 sX2 θ) d D) (hd : d < 0) :
    ∀ ε > 0, ∃ η > 0, ∀ θ', θ - η < θ' → θ' < θ →
      ∃ D', D - ε < D' ∧ D' < D ∧ p1Fcut s w r abar A sF2 sX2 θ' D' = 0 ∧
        p1PostBudget s w r abar D < p1PostBudget s w r abar D' := by
  intro ε hε
  set G : ℝ → ℝ := fun x => p1KappaMinus abar A sF2 sX2 x * p1SM s w r x with hGdef
  have hFG : ∀ t x, p1Fcut s w r abar A sF2 sX2 t x = x - 1 + t * G x := by
    intro t x
    simp only [p1Fcut, hGdef]
    ring
  have hGc : ContinuousOn G (Ioi lo) :=
    (p1_kappaMinus_continuous abar A sF2 sX2).continuousOn.mul (p1_SM_continuousOn s w r lo hrlo)
  have hGp : ∀ x, lo < x → 0 < G x := by
    intro x hxlo
    have hx0 : 0 < x := by linarith
    exact mul_pos (p1_kappaMinus_pos abar A sF2 sX2 x hA hF hX hx0 (by linarith))
      (p1_SM_pos s hs w r hw x fun i hi => by linarith [hrlo i hi])
  obtain ⟨δ0, hδ0, hpos⟩ := p1_pos_left_of_neg_deriv _ d D hderiv hd hroot
  set t0 := min ε (min δ0 (D - lo)) / 2 with ht0
  have hm1 : min ε (min δ0 (D - lo)) ≤ ε := min_le_left _ _
  have hm2 : min ε (min δ0 (D - lo)) ≤ δ0 := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : min ε (min δ0 (D - lo)) ≤ D - lo := (min_le_right _ _).trans (min_le_right _ _)
  have hmpos : 0 < min ε (min δ0 (D - lo)) := lt_min hε (lt_min hδ0 (by linarith))
  set x0 := D - t0 with hx0def
  have hx0lo : lo < x0 := by rw [hx0def, ht0]; linarith
  have hx0D : x0 < D := by rw [hx0def, ht0]; linarith
  have hx0ε : D - ε < x0 := by rw [hx0def, ht0]; linarith
  have hFx0 : 0 < p1Fcut s w r abar A sF2 sX2 θ x0 := hpos x0 ⟨by rw [hx0def, ht0]; linarith, hx0D⟩
  have hGx0 := hGp x0 hx0lo
  have hGD := hGp D hDlo
  refine ⟨p1Fcut s w r abar A sF2 sX2 θ x0 / G x0, div_pos hFx0 hGx0, fun θ' hθ'1 hθ'2 => ?_⟩
  have hA0 : 0 < p1Fcut s w r abar A sF2 sX2 θ' x0 := by
    have hlt : (θ - θ') * G x0 < p1Fcut s w r abar A sF2 sX2 θ x0 :=
      (lt_div_iff₀ hGx0).mp (by linarith)
    have e : p1Fcut s w r abar A sF2 sX2 θ' x0 = p1Fcut s w r abar A sF2 sX2 θ x0 - (θ - θ') * G x0 := by
      rw [hFG, hFG]; ring
    rw [e]; linarith
  have hAD : p1Fcut s w r abar A sF2 sX2 θ' D < 0 := by
    rw [hFG] at hroot ⊢
    nlinarith [mul_pos (sub_pos.mpr hθ'2) hGD]
  have hcont : ContinuousOn (p1Fcut s w r abar A sF2 sX2 θ') (Icc x0 D) := by
    have : ContinuousOn (fun x => x - 1 + θ' * G x) (Icc x0 D) :=
      ((continuousOn_id.sub continuousOn_const).add (continuousOn_const.mul hGc)).mono
        fun x hx => lt_of_lt_of_le hx0lo hx.1
    exact this.congr fun x _ => hFG θ' x
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx0D.le hcont ⟨hAD.le, hA0.le⟩
  have hy0' : p1Fcut s w r abar A sF2 sX2 θ' y = 0 := hy0
  have hyx0 : x0 < y := by
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [← h] at hy0'; linarith
    · exact h
  have hyD : y < D := by
    rcases eq_or_lt_of_le hy.2 with h | h
    · rw [h] at hy0'; linarith
    · exact h
  have hr1 : ∀ i ∈ s, r i < 1 := fun i hi => by linarith [hrlo i hi]
  refine ⟨y, by linarith, hyD, hy0', ?_⟩
  exact p1_postBudget_strictAntiOn s hs w r hw abar lo habar hlo hrlo hr1 (show lo < y by linarith) hDlo hyD

/-- **Theorem 7.3(ii), a root where `∂_D F > 0`.** For every `ε > 0` there is `η > 0` such that every cut
`θ' ∈ (θ − η, θ)` leaves a root of (Fcut) in `(D, D + ε)`, and the post-cut budget there is strictly lower than
at `D`. -/
theorem p1_eqcut_posslope_cut_lowers_budget {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w r : ι → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) (abar A sF2 sX2 lo θ D d : ℝ) (habar : 0 ≤ abar) (hA : 0 < A) (hF : 0 < sF2)
    (hX : 0 < sX2) (hlo : abar < lo) (hrlo : ∀ i ∈ s, r i ≤ lo) (hDlo : lo < D) (hD1 : D ≤ 1)
    (hroot : p1Fcut s w r abar A sF2 sX2 θ D = 0)
    (hderiv : HasDerivAt (p1Fcut s w r abar A sF2 sX2 θ) d D) (hd : 0 < d) :
    ∀ ε > 0, ∃ η > 0, ∀ θ', θ - η < θ' → θ' < θ →
      ∃ D', D < D' ∧ D' < D + ε ∧ p1Fcut s w r abar A sF2 sX2 θ' D' = 0 ∧
        p1PostBudget s w r abar D' < p1PostBudget s w r abar D := by
  intro ε hε
  set G : ℝ → ℝ := fun x => p1KappaMinus abar A sF2 sX2 x * p1SM s w r x with hGdef
  have hFG : ∀ t x, p1Fcut s w r abar A sF2 sX2 t x = x - 1 + t * G x := by
    intro t x
    simp only [p1Fcut, hGdef]
    ring
  have hGc : ContinuousOn G (Ioi lo) :=
    (p1_kappaMinus_continuous abar A sF2 sX2).continuousOn.mul (p1_SM_continuousOn s w r lo hrlo)
  have hGp : ∀ x, lo < x → 0 < G x := by
    intro x hxlo
    have hx0 : 0 < x := by linarith
    exact mul_pos (p1_kappaMinus_pos abar A sF2 sX2 x hA hF hX hx0 (by linarith))
      (p1_SM_pos s hs w r hw x fun i hi => by linarith [hrlo i hi])
  obtain ⟨δ0, hδ0, hpos⟩ := p1_pos_right_of_pos_deriv _ d D hderiv hd hroot
  set t0 := min ε δ0 / 2 with ht0
  have hm1 : min ε δ0 ≤ ε := min_le_left _ _
  have hm2 : min ε δ0 ≤ δ0 := min_le_right _ _
  have hmpos : 0 < min ε δ0 := lt_min hε hδ0
  set x0 := D + t0 with hx0def
  have hx0D : D < x0 := by rw [hx0def, ht0]; linarith
  have hx0ε : x0 < D + ε := by rw [hx0def, ht0]; linarith
  have hx0lo : lo < x0 := by linarith
  have hFx0 : 0 < p1Fcut s w r abar A sF2 sX2 θ x0 := hpos x0 ⟨hx0D, by rw [hx0def, ht0]; linarith⟩
  have hGx0 := hGp x0 hx0lo
  have hGD := hGp D hDlo
  refine ⟨p1Fcut s w r abar A sF2 sX2 θ x0 / G x0, div_pos hFx0 hGx0, fun θ' hθ'1 hθ'2 => ?_⟩
  have hA0 : 0 < p1Fcut s w r abar A sF2 sX2 θ' x0 := by
    have hlt : (θ - θ') * G x0 < p1Fcut s w r abar A sF2 sX2 θ x0 :=
      (lt_div_iff₀ hGx0).mp (by linarith)
    have e : p1Fcut s w r abar A sF2 sX2 θ' x0 = p1Fcut s w r abar A sF2 sX2 θ x0 - (θ - θ') * G x0 := by
      rw [hFG, hFG]; ring
    rw [e]; linarith
  have hAD : p1Fcut s w r abar A sF2 sX2 θ' D < 0 := by
    rw [hFG] at hroot ⊢
    nlinarith [mul_pos (sub_pos.mpr hθ'2) hGD]
  have hcont : ContinuousOn (p1Fcut s w r abar A sF2 sX2 θ') (Icc D x0) := by
    have : ContinuousOn (fun x => x - 1 + θ' * G x) (Icc D x0) :=
      ((continuousOn_id.sub continuousOn_const).add (continuousOn_const.mul hGc)).mono
        fun x hx => lt_of_lt_of_le hDlo hx.1
    exact this.congr fun x _ => hFG θ' x
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx0D.le hcont ⟨hAD.le, hA0.le⟩
  have hy0' : p1Fcut s w r abar A sF2 sX2 θ' y = 0 := hy0
  have hyD : D < y := by
    rcases eq_or_lt_of_le hy.1 with h | h
    · rw [← h] at hy0'; linarith
    · exact h
  have hyx0 : y < x0 := by
    rcases eq_or_lt_of_le hy.2 with h | h
    · rw [h] at hy0'; linarith
    · exact h
  have hr1 : ∀ i ∈ s, r i < 1 := fun i hi => by linarith [hrlo i hi]
  refine ⟨y, hyD, by linarith, hy0', ?_⟩
  exact p1_postBudget_strictAntiOn s hs w r hw abar lo habar hlo hrlo hr1 hDlo (show lo < y by linarith) hyD

/-! ### Theorem 7.4(iv): the pilot in equilibrium -/

/-- Effective taps of a population at dealer root `D`: `k̃_j = Σ_i w_i r_i^j (D − ā)/(D − r_i)`. -/
noncomputable def p1EffTap {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (abar D : ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ s, w i * r i ^ j * ((D - abar) / (D - r i))

/-- `Σ_n r^{m+n}/D^{n+1} = r^m/(D − r)` for `|r| < D`. -/
theorem p1_hasSum_shifted_geom (r D : ℝ) (m : ℕ) (hD : 0 < D) (hr : |r| < D) :
    HasSum (fun n : ℕ => r ^ (m + n) / D ^ (n + 1)) (r ^ m / (D - r)) := by
  have hq : |r / D| < 1 := by
    rw [abs_div, abs_of_pos hD, div_lt_one hD]
    exact hr
  have hrD : r < D := lt_of_le_of_lt (le_abs_self r) hr
  have hDr : D - r ≠ 0 := sub_ne_zero.mpr (ne_of_gt hrD)
  have hg := (hasSum_geometric_of_abs_lt_one hq).mul_left (r ^ m / D)
  have e1 : (fun n : ℕ => r ^ (m + n) / D ^ (n + 1)) = fun n : ℕ => r ^ m / D * (r / D) ^ n := by
    funext n
    rw [pow_add, div_pow, pow_succ]
    field_simp
  have e2 : r ^ m / (D - r) = r ^ m / D * (1 - r / D)⁻¹ := by
    have hD0 : D ≠ 0 := ne_of_gt hD
    field_simp
  rw [e1, e2]
  exact hg

/-- **Theorem 7.4(iv), the correction.** Let `R` (the groups with `p`) be removed by a restriction, `D` the dealer
root before it and `D'` during the pilot. With `k̃` the effective taps before (all groups, root `D`) and `k̃'`
those during the pilot (retained groups, root `D'`), the removed groups' effective moments are
`k̃_m − ((D − ā)/(D' − ā)) {k̃'_m + (D' − D) Σ_n k̃'_{m+n}/D^{n+1}}`; the series converges. -/
theorem p1_pilot_equilibrium_correction {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (w r : ι → ℝ) (abar D D' : ℝ) (m : ℕ) (hD : 0 < D) (hrD : ∀ i ∈ s, |r i| < D)
    (hrD' : ∀ i ∈ s, r i ≠ D') (hD'a : D' ≠ abar) :
    HasSum (fun n : ℕ => p1EffTap (s.filter fun i => ¬ p i) w r abar D' (m + n) / D ^ (n + 1))
        (∑ i ∈ s.filter (fun i => ¬ p i), w i * r i ^ m * ((D' - abar) / (D' - r i)) / (D - r i)) ∧
      ∑ i ∈ s.filter p, w i * r i ^ m * ((D - abar) / (D - r i))
        = p1EffTap s w r abar D m - (D - abar) / (D' - abar) *
            (p1EffTap (s.filter fun i => ¬ p i) w r abar D' m +
              (D' - D) * ∑' n : ℕ, p1EffTap (s.filter fun i => ¬ p i) w r abar D' (m + n) / D ^ (n + 1)) := by
  set sR := s.filter fun i => ¬ p i with hsR
  have hmem : ∀ i ∈ sR, i ∈ s := fun i hi => (Finset.mem_filter.mp hi).1
  have hHS : HasSum (fun n : ℕ => p1EffTap sR w r abar D' (m + n) / D ^ (n + 1))
      (∑ i ∈ sR, w i * r i ^ m * ((D' - abar) / (D' - r i)) / (D - r i)) := by
    have hterm : ∀ i ∈ sR, HasSum (fun n : ℕ => w i * ((D' - abar) / (D' - r i)) * (r i ^ (m + n) / D ^ (n + 1)))
        (w i * ((D' - abar) / (D' - r i)) * (r i ^ m / (D - r i))) :=
      fun i hi => (p1_hasSum_shifted_geom (r i) D m hD (hrD i (hmem i hi))).mul_left _
    have hsum := hasSum_sum hterm
    convert hsum using 1
    · funext n
      unfold p1EffTap
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hHS, ?_⟩
  rw [hHS.tsum_eq]
  have hsplit : p1EffTap s w r abar D m = ∑ i ∈ s.filter p, w i * r i ^ m * ((D - abar) / (D - r i))
      + ∑ i ∈ sR, w i * r i ^ m * ((D - abar) / (D - r i)) := by
    unfold p1EffTap
    rw [hsR, Finset.sum_filter_add_sum_filter_not]
  have hret : ∑ i ∈ sR, w i * r i ^ m * ((D - abar) / (D - r i))
      = (D - abar) / (D' - abar) * (p1EffTap sR w r abar D' m +
          (D' - D) * ∑ i ∈ sR, w i * r i ^ m * ((D' - abar) / (D' - r i)) / (D - r i)) := by
    unfold p1EffTap
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := hmem i hi
    have h1 : D - r i ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt (le_abs_self (r i)) (hrD i hi')))
    have h2 : D' - r i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hrD' i hi'))
    have h3 : D' - abar ≠ 0 := sub_ne_zero.mpr hD'a
    field_simp
    ring
  rw [hsplit, hret]
  ring

/-! ### Theorem 7.11(ii): the two-sided test -/

/-- **Theorem 7.11(ii), two-sided test: crowding.** If the group's distance `δ ∈ [0, δ₀]` does at least as well as
`δ = 0` against a test with `P_d(0) = α` and two-sided power `P_d(J) − α ≥ β₂ min{J, J̄}`, and the stakes are high
(`Lβ₂J̄ > kδ₀²`), then `δ^{n−1} ≤ 2kδ₀/(Lβ₂cN)`. -/
theorem p1_twosided_crowding (Pd : ℝ → ℝ) (k δ0 L β2 Jbar c N α δ : ℝ) (n : ℕ) (hn : 2 ≤ n) (hk : 0 < k)
    (hδ0 : 0 < δ0) (hL : 0 < L) (hβ2 : 0 < β2) (hc : 0 < c) (hN : 0 < N) (hδ : 0 ≤ δ)
    (hP0 : Pd 0 = α) (hpow : ∀ J, 0 ≤ J → β2 * min J Jbar ≤ Pd J - α) (hstakes : k * δ0 ^ 2 < L * β2 * Jbar)
    (hopt : k * (δ0 - δ) ^ 2 + L * Pd (c * N * δ ^ n) ≤ k * δ0 ^ 2 + L * Pd 0) :
    δ ^ (n - 1) ≤ 2 * k * δ0 / (L * β2 * c * N) := by
  set J := c * N * δ ^ n with hJ
  have hJ0 : 0 ≤ J := by positivity
  have hgain : L * (Pd J - α) ≤ k * δ0 ^ 2 - k * (δ0 - δ) ^ 2 := by rw [← hP0]; linarith
  have hcap1 : k * δ0 ^ 2 - k * (δ0 - δ) ^ 2 ≤ k * δ0 ^ 2 := by nlinarith [sq_nonneg (δ0 - δ)]
  have hcap2 : k * δ0 ^ 2 - k * (δ0 - δ) ^ 2 ≤ 2 * k * δ0 * δ := by nlinarith [sq_nonneg δ]
  have hJlt : J < Jbar := by
    by_contra hcon
    have hge : Jbar ≤ J := le_of_not_gt hcon
    have hmin : min J Jbar = Jbar := min_eq_right hge
    have := hpow J hJ0
    rw [hmin] at this
    have : L * (β2 * Jbar) ≤ L * (Pd J - α) := mul_le_mul_of_nonneg_left this hL.le
    nlinarith
  have hmin : min J Jbar = J := min_eq_left hJlt.le
  have hP := hpow J hJ0
  rw [hmin] at hP
  have hmain : L * β2 * (c * N * δ ^ n) ≤ 2 * k * δ0 * δ := by
    have : L * (β2 * J) ≤ L * (Pd J - α) := mul_le_mul_of_nonneg_left hP hL.le
    rw [hJ] at this
    nlinarith
  have hden : 0 < L * β2 * c * N := by positivity
  rw [le_div_iff₀ hden]
  rcases eq_or_lt_of_le hδ with h | h
  · rw [← h, zero_pow (by omega)]
    simp only [zero_mul]
    positivity
  · have hn1 : n = (n - 1) + 1 := by omega
    have hpow' : δ ^ n = δ ^ (n - 1) * δ := by
      conv_lhs => rw [hn1]
      rw [pow_succ]
    rw [hpow'] at hmain
    have : (δ ^ (n - 1) * (L * β2 * c * N)) * δ ≤ (2 * k * δ0) * δ := by nlinarith
    exact le_of_mul_le_mul_right this h

/-- **Theorem 7.11(ii), two-sided test: information and value.** If `δ^{n−1} ≤ 2kδ₀/(Lβ₂cN)` (`n ≥ 2`), the
supervisor's divergence `J* = cNδⁿ` satisfies `J* ≤ (2kδ₀/(Lβ₂))^{n/(n−1)} (cN)^{−1/(n−1)}`, and the value bound of
part (i) gives `V* √(J*/2) ≤ (V*/√2) (2kδ₀/(Lβ₂))^{n/(2(n−1))} (cN)^{−1/(2(n−1))}`. -/
theorem p1_twosided_value_bound (Vstar k δ0 L β2 c N δ : ℝ) (n : ℕ) (hn : 2 ≤ n) (hV : 0 ≤ Vstar)
    (hk : 0 < k) (hδ0 : 0 < δ0) (hL : 0 < L) (hβ2 : 0 < β2) (hc : 0 < c) (hN : 0 < N) (hδ : 0 ≤ δ)
    (hcrowd : δ ^ (n - 1) ≤ 2 * k * δ0 / (L * β2 * c * N)) :
    c * N * δ ^ n ≤ (2 * k * δ0 / (L * β2)) ^ ((n : ℝ) / (n - 1)) * (c * N) ^ (-(1 : ℝ) / (n - 1)) ∧
      Vstar * Real.sqrt (c * N * δ ^ n / 2)
        ≤ Vstar / Real.sqrt 2 * (2 * k * δ0 / (L * β2)) ^ ((n : ℝ) / (2 * (n - 1)))
            * (c * N) ^ (-(1 : ℝ) / (2 * (n - 1))) := by
  set X := 2 * k * δ0 / (L * β2) with hX
  set Y := c * N with hY
  have hX0 : 0 < X := by positivity
  have hY0 : 0 < Y := by positivity
  have hq : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hq0 : 0 < (n : ℝ) - 1 := by linarith
  have hB : 2 * k * δ0 / (L * β2 * c * N) = X / Y := by
    rw [hX, hY]
    field_simp
  rw [hB] at hcrowd
  -- δ ≤ (X/Y)^{1/(n-1)}
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hδB : δ ≤ (X / Y) ^ (1 / ((n : ℝ) - 1)) := by
    have h1 : (δ ^ (n - 1)) ^ (1 / ((n : ℝ) - 1)) ≤ (X / Y) ^ (1 / ((n : ℝ) - 1)) :=
      Real.rpow_le_rpow (by positivity) hcrowd (by positivity)
    have h2 : (δ ^ (n - 1)) ^ (1 / ((n : ℝ) - 1)) = δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδ, hcast, mul_one_div_cancel (ne_of_gt hq0), Real.rpow_one]
    rwa [h2] at h1
  have hδn : δ ^ n ≤ (X / Y) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
    have h1 : δ ^ n ≤ ((X / Y) ^ (1 / ((n : ℝ) - 1))) ^ n := pow_le_pow_left₀ hδ hδB n
    have h2 : ((X / Y) ^ (1 / ((n : ℝ) - 1))) ^ n = (X / Y) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rwa [h2] at h1
  have hJ : Y * δ ^ n ≤ X ^ ((n : ℝ) / ((n : ℝ) - 1)) * Y ^ (-(1 : ℝ) / ((n : ℝ) - 1)) := by
    have h1 : Y * δ ^ n ≤ Y * (X / Y) ^ ((n : ℝ) / ((n : ℝ) - 1)) := mul_le_mul_of_nonneg_left hδn hY0.le
    have h2 : Y * (X / Y) ^ ((n : ℝ) / ((n : ℝ) - 1))
        = X ^ ((n : ℝ) / ((n : ℝ) - 1)) * Y ^ (-(1 : ℝ) / ((n : ℝ) - 1)) := by
      rw [Real.div_rpow hX0.le hY0.le]
      have h3 : Y ^ (-(1 : ℝ) / ((n : ℝ) - 1)) = Y / Y ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
        rw [eq_div_iff (by positivity), ← Real.rpow_add hY0]
        have : -(1 : ℝ) / ((n : ℝ) - 1) + (n : ℝ) / ((n : ℝ) - 1) = 1 := by
          field_simp
          ring
        rw [this, Real.rpow_one]
      rw [h3]
      field_simp
    rwa [h2] at h1
  refine ⟨by rw [← hY, mul_assoc] at *; simpa [hY, mul_assoc] using hJ, ?_⟩
  have hsq : Real.sqrt (c * N * δ ^ n / 2)
      ≤ Real.sqrt (X ^ ((n : ℝ) / ((n : ℝ) - 1)) * Y ^ (-(1 : ℝ) / ((n : ℝ) - 1)) / 2) := by
    apply Real.sqrt_le_sqrt
    have : c * N * δ ^ n = Y * δ ^ n := by rw [hY]
    rw [this]
    linarith
  have hval : Real.sqrt (X ^ ((n : ℝ) / ((n : ℝ) - 1)) * Y ^ (-(1 : ℝ) / ((n : ℝ) - 1)) / 2)
      = 1 / Real.sqrt 2 * X ^ ((n : ℝ) / (2 * ((n : ℝ) - 1))) * Y ^ (-(1 : ℝ) / (2 * ((n : ℝ) - 1))) := by
    rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul (by positivity)]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le, ← Real.rpow_mul hY0.le]
    have e1 : (n : ℝ) / ((n : ℝ) - 1) * (1 / 2) = (n : ℝ) / (2 * ((n : ℝ) - 1)) := by
      field_simp
    have e2 : -(1 : ℝ) / ((n : ℝ) - 1) * (1 / 2) = -(1 : ℝ) / (2 * ((n : ℝ) - 1)) := by
      field_simp
    rw [e1, e2]
    ring
  calc Vstar * Real.sqrt (c * N * δ ^ n / 2)
      ≤ Vstar * Real.sqrt (X ^ ((n : ℝ) / ((n : ℝ) - 1)) * Y ^ (-(1 : ℝ) / ((n : ℝ) - 1)) / 2) :=
        mul_le_mul_of_nonneg_left hsq hV
    _ = Vstar / Real.sqrt 2 * X ^ ((n : ℝ) / (2 * ((n : ℝ) - 1))) * Y ^ (-(1 : ℝ) / (2 * ((n : ℝ) - 1))) := by
        rw [hval]
        ring

/-- At `n = 4` the two-sided value bound is of order `N^{-1/6}`. -/
theorem p1_twosided_value_bound_n4 (Vstar k δ0 L β2 c N δ : ℝ) (hV : 0 ≤ Vstar) (hk : 0 < k) (hδ0 : 0 < δ0)
    (hL : 0 < L) (hβ2 : 0 < β2) (hc : 0 < c) (hN : 0 < N) (hδ : 0 ≤ δ)
    (hcrowd : δ ^ 3 ≤ 2 * k * δ0 / (L * β2 * c * N)) :
    Vstar * Real.sqrt (c * N * δ ^ 4 / 2)
      ≤ Vstar / Real.sqrt 2 * (2 * k * δ0 / (L * β2)) ^ ((2 : ℝ) / 3) * (c * N) ^ (-(1 : ℝ) / 6) := by
  have h := (p1_twosided_value_bound Vstar k δ0 L β2 c N δ 4 (by norm_num) hV hk hδ0 hL hβ2 hc hN hδ
    (by simpa using hcrowd)).2
  have e1 : ((4 : ℕ) : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1)) = (2 : ℝ) / 3 := by norm_num
  have e2 : -(1 : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1)) = -(1 : ℝ) / 6 := by norm_num
  rw [e1, e2] at h
  simpa using h

/-! ### Theorem 7.1(iii): the budget from the summed impulse response of reset records -/

/-- Coefficients of `Φ(z) = a z + κ Σ_i w_i z/(1 − r_i z)`: `φ_0 = 0`, `φ_{t+1} = a [t = 0] + κ Σ_i w_i r_i^t`. -/
noncomputable def p1PhiCoef {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (if t = 0 then a else 0) + κ * ∑ i ∈ s, w i * r i ^ t

theorem p1_PhiCoef_nonneg {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, 0 ≤ r i) (t : ℕ) : 0 ≤ p1PhiCoef s w r a κ t := by
  cases t with
  | zero => simp [p1PhiCoef]
  | succ t =>
    simp only [p1PhiCoef]
    have h1 : 0 ≤ (if t = 0 then a else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ ∑ i ∈ s, w i * r i ^ t :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hr i hi) t)
    exact add_nonneg h1 (mul_nonneg hκ h2)

/-- The power series of `Φ`: `Σ_t φ_t z^t = a z + κ Σ_i w_i z/(1 − r_i z)` when every `|r_i z| < 1`. -/
theorem p1_PhiCoef_hasSum {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ z : ℝ) (hrz : ∀ i ∈ s, |r i * z| < 1) :
    HasSum (fun t => p1PhiCoef s w r a κ t * z ^ t) (a * z + κ * ∑ i ∈ s, w i * z / (1 - r i * z)) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, p1PhiCoef, zero_mul, sub_zero]
  have h1 : HasSum (fun t : ℕ => (if t = 0 then a else 0) * z ^ (t + 1)) (a * z) := by
    have := hasSum_ite_eq 0 (a * z)
    convert this using 1
    funext t
    split_ifs with h
    · subst h; ring
    · ring
  have h2 : HasSum (fun t : ℕ => κ * ∑ i ∈ s, w i * r i ^ t * z ^ (t + 1))
      (κ * ∑ i ∈ s, w i * z / (1 - r i * z)) := by
    apply HasSum.mul_left
    apply hasSum_sum
    intro i hi
    have hg := (hasSum_geometric_of_abs_lt_one (hrz i hi)).mul_left (w i * z)
    have hne : 1 - r i * z ≠ 0 := by
      intro h
      have h' : r i * z = 1 := by linarith
      have := hrz i hi
      rw [h', abs_one] at this
      exact lt_irrefl _ this
    convert hg using 1
    · funext t
      rw [mul_pow, pow_succ]
      ring
    · field_simp
  convert h1.add h2 using 1
  funext t
  rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The reset response obeys the renewal equation.** The response of the closed loop to a unit probe,
`h_0 = κ`, `h_{t+1} = a h_t + κ Σ_{j ≤ t} k_j h_{t−j}` with `k_j = Σ_i w_i r_i^j`, satisfies
`h_{t+1} = Σ_{k ≤ t+1} φ_k h_{t+1−k}` for the coefficients of `Φ`. -/
theorem p1_reset_renewal {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ : ℝ) (h : ℕ → ℝ)
    (hrec : ∀ t, h (t + 1) = a * h t + κ * ∑ j ∈ range (t + 1), (∑ i ∈ s, w i * r i ^ j) * h (t - j))
    (t : ℕ) : h (t + 1) = ∑ k ∈ range (t + 2), p1PhiCoef s w r a κ k * h (t + 1 - k) := by
  rw [Finset.sum_range_succ', hrec t]
  simp only [p1PhiCoef, zero_mul, add_zero]
  have hk : ∀ k ∈ range (t + 1), ((if k = 0 then a else 0) + κ * ∑ i ∈ s, w i * r i ^ k) * h (t + 1 - (k + 1))
      = (if k = 0 then a * h t else 0) + κ * ((∑ i ∈ s, w i * r i ^ k) * h (t - k)) := by
    intro k _
    have e : t + 1 - (k + 1) = t - k := by omega
    rw [e]
    split_ifs with hk0
    · subst hk0; simp only [Nat.sub_zero]; ring
    · ring
  rw [Finset.sum_congr rfl hk, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

/-- **Geometric domination of the renewal response.** If `φ_0 = 0`, `φ ≥ 0`, every partial sum of
`Σ_k φ_k ρ^k` is at most `q ≤ 1`, and `h` solves the renewal equation from `h_0 = κ ≥ 0`, then
`0 ≤ h_t` and `h_t ρ^t ≤ κ` for every `t`. -/
theorem p1_renewal_geometric (φ h : ℕ → ℝ) (κ ρ q : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hq : q ≤ 1)
    (hφ0 : φ 0 = 0) (hφ : ∀ k, 0 ≤ φ k) (hpart : ∀ T, ∑ k ∈ range (T + 1), φ k * ρ ^ k ≤ q)
    (h0 : h 0 = κ) (hrec : ∀ t, h (t + 1) = ∑ k ∈ range (t + 2), φ k * h (t + 1 - k)) :
    ∀ t, 0 ≤ h t ∧ h t * ρ ^ t ≤ κ := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    cases t with
    | zero => simp [h0, hκ]
    | succ t =>
      rw [hrec t]
      have hterm : ∀ k ∈ range (t + 2), 0 ≤ φ k * h (t + 1 - k) ∧
          φ k * h (t + 1 - k) * ρ ^ (t + 1) ≤ φ k * ρ ^ k * κ := by
        intro k hk
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · subst hk0
          simp [hφ0]
        · have hlt : t + 1 - k < t + 1 := by omega
          obtain ⟨h1, h2⟩ := ih (t + 1 - k) hlt
          have hk' : k ≤ t + 1 := by
            have := Finset.mem_range.mp hk
            omega
          refine ⟨mul_nonneg (hφ k) h1, ?_⟩
          have hp : ρ ^ (t + 1) = ρ ^ k * ρ ^ (t + 1 - k) := (pow_mul_pow_sub ρ hk').symm
          rw [hp]
          have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hφ k) (pow_nonneg hρ.le k))
          calc φ k * h (t + 1 - k) * (ρ ^ k * ρ ^ (t + 1 - k))
              = φ k * ρ ^ k * (h (t + 1 - k) * ρ ^ (t + 1 - k)) := by ring
            _ ≤ φ k * ρ ^ k * κ := h3
      constructor
      · exact Finset.sum_nonneg fun k hk => (hterm k hk).1
      · calc (∑ k ∈ range (t + 2), φ k * h (t + 1 - k)) * ρ ^ (t + 1)
            = ∑ k ∈ range (t + 2), φ k * h (t + 1 - k) * ρ ^ (t + 1) := Finset.sum_mul _ _ _
          _ ≤ ∑ k ∈ range (t + 2), φ k * ρ ^ k * κ := Finset.sum_le_sum fun k hk => (hterm k hk).2
          _ = (∑ k ∈ range (t + 2), φ k * ρ ^ k) * κ := (Finset.sum_mul _ _ _).symm
          _ ≤ q * κ := mul_le_mul_of_nonneg_right (hpart (t + 1)) hκ
          _ ≤ κ := by nlinarith

/-- **The summed impulse response.** Under geometric domination with `ρ > 1`, `Σ_t h_t = κ/(1 − S)` where
`S = Σ_k φ_k < 1`; equivalently `S = 1 − κ/H`. -/
theorem p1_renewal_hasSum (φ h : ℕ → ℝ) (κ S ρ : ℝ) (hρ : 1 < ρ) (hφ0 : φ 0 = 0) (hφ : ∀ k, 0 ≤ φ k)
    (hS : HasSum φ S) (hS1 : S < 1) (hh : ∀ t, 0 ≤ h t ∧ h t * ρ ^ t ≤ κ) (h0 : h 0 = κ)
    (hrec : ∀ t, h (t + 1) = ∑ k ∈ range (t + 2), φ k * h (t + 1 - k)) :
    HasSum h (κ / (1 - S)) := by
  have hρ0 : 0 < ρ := by linarith
  have hbound : ∀ t, h t ≤ κ * (ρ⁻¹) ^ t := by
    intro t
    have := (hh t).2
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hρ0 t)]
    exact this
  have hsumm : Summable h :=
    Summable.of_nonneg_of_le (fun t => (hh t).1) hbound
      ((summable_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) (inv_lt_one_of_one_lt₀ hρ)).mul_left κ)
  have hnφ : Summable fun k => ‖φ k‖ := hS.summable.congr fun k => (Real.norm_of_nonneg (hφ k)).symm
  have hnh : Summable fun k => ‖h k‖ := hsumm.congr fun k => (Real.norm_of_nonneg (hh k).1).symm
  have hconv := hasSum_sum_range_mul_of_summable_norm hnφ hnh
  have hH : HasSum h (∑' t, h t) := hsumm.hasSum
  have hconv' : HasSum (fun n => ∑ k ∈ range (n + 1), φ k * h (n - k)) (∑' t, h t - κ) := by
    have e : (fun n => ∑ k ∈ range (n + 1), φ k * h (n - k)) = fun n => h n - (if n = 0 then κ else 0) := by
      funext n
      cases n with
      | zero => simp [hφ0, h0]
      | succ t =>
        rw [hrec t]
        simp
    rw [e]
    exact hH.sub (hasSum_ite_eq 0 κ)
  have heq : ∑' t, h t - κ = S * ∑' t, h t := by
    rw [hS.tsum_eq] at hconv
    exact hconv'.unique hconv
  have hS1' : 1 - S ≠ 0 := by linarith
  have hval : ∑' t, h t = κ / (1 - S) := by
    field_simp
    linarith
  rw [← hval]
  exact hH

/-- **The increment of `Φ` above one.** For `z ∈ [1, z₁]`, `z₁ = (1 + 1/r̄)/2`,
`Φ(z) ≤ Φ(1) + Λ (z − 1)` with `Λ = a + 4κW̄/(1 − r̄)²`. -/
theorem p1_Phi_increment {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ rbar Wbar z : ℝ)
    (hκ : 0 ≤ κ) (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∑ i ∈ s, w i ≤ Wbar) (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ rbar)
    (hrbar : 0 < rbar) (hrbar1 : rbar < 1) (hz1 : 1 ≤ z) (hz : z ≤ (1 + 1 / rbar) / 2) :
    a * z + κ * ∑ i ∈ s, w i * z / (1 - r i * z)
      ≤ (a + κ * ∑ i ∈ s, w i / (1 - r i)) + (a + 4 * κ * Wbar / (1 - rbar) ^ 2) * (z - 1) := by
  have hz0 : 0 ≤ z - 1 := by linarith
  have hpb : 0 < 1 - rbar := by linarith
  have hterm : ∀ i ∈ s, w i * z / (1 - r i * z) ≤ w i / (1 - r i) + 4 * w i * (z - 1) / (1 - rbar) ^ 2 := by
    intro i hi
    obtain ⟨hr0, hrr⟩ := hr i hi
    have hrz : r i * z ≤ (1 + rbar) / 2 := by
      calc r i * z ≤ rbar * z := mul_le_mul_of_nonneg_right hrr (by linarith)
        _ ≤ rbar * ((1 + 1 / rbar) / 2) := mul_le_mul_of_nonneg_left hz hrbar.le
        _ = (1 + rbar) / 2 := by field_simp; ring
    have h1 : (1 - rbar) / 2 ≤ 1 - r i * z := by linarith
    have h2 : 1 - rbar ≤ 1 - r i := by linarith
    have hp1 : 0 < 1 - r i * z := by linarith
    have hp2 : 0 < 1 - r i := by linarith
    have hne1 : 1 - r i * z ≠ 0 := ne_of_gt hp1
    have hne2 : 1 - r i ≠ 0 := ne_of_gt hp2
    have key : w i * z / (1 - r i * z) - w i / (1 - r i) = w i * (z - 1) / ((1 - r i * z) * (1 - r i)) := by
      rw [div_sub_div _ _ hne1 hne2]
      congr 1
      ring
    have hden : (1 - rbar) ^ 2 / 4 ≤ (1 - r i * z) * (1 - r i) := by
      have := mul_le_mul h1 h2 hpb.le hp1.le
      nlinarith
    have hnum : 0 ≤ w i * (z - 1) := mul_nonneg (hw i hi) hz0
    have h3 : w i * (z - 1) / ((1 - r i * z) * (1 - r i)) ≤ w i * (z - 1) / ((1 - rbar) ^ 2 / 4) :=
      div_le_div_of_nonneg_left hnum (by positivity) hden
    have e : w i * (z - 1) / ((1 - rbar) ^ 2 / 4) = 4 * w i * (z - 1) / (1 - rbar) ^ 2 := by
      field_simp
    linarith
  have hsum : ∑ i ∈ s, w i * z / (1 - r i * z)
      ≤ ∑ i ∈ s, w i / (1 - r i) + 4 * (∑ i ∈ s, w i) * (z - 1) / (1 - rbar) ^ 2 := by
    have e : 4 * (∑ i ∈ s, w i) * (z - 1) / (1 - rbar) ^ 2 = ∑ i ∈ s, 4 * w i * (z - 1) / (1 - rbar) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    rw [e, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm
  have hW' : 4 * (∑ i ∈ s, w i) * (z - 1) / (1 - rbar) ^ 2 ≤ 4 * Wbar * (z - 1) / (1 - rbar) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num : (0:ℝ) ≤ 4)) hz0
    linarith
  have hκs := mul_le_mul_of_nonneg_left (hsum.trans (add_le_add (le_refl _) hW')) hκ
  have e2 : (a + 4 * κ * Wbar / (1 - rbar) ^ 2) * (z - 1)
      = a * (z - 1) + κ * (4 * Wbar * (z - 1) / (1 - rbar) ^ 2) := by
    field_simp
  rw [e2]
  nlinarith

/-- **The radius `ρ₀`.** With `S = Φ(1) ≤ 1 − m` and `ρ₀ = 1 + min{m/(2Λ), z₁ − 1}`, `Φ(ρ₀) ≤ 1 − m/2`, every
`r_i ρ₀ < 1`, and `ρ₀ > 1`. -/
theorem p1_Phi_at_rho0 {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (a κ rbar Wbar m ρ0 : ℝ)
    (hκ : 0 ≤ κ) (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∑ i ∈ s, w i ≤ Wbar) (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ rbar)
    (hrbar : 0 < rbar) (hrbar1 : rbar < 1) (hm : 0 < m) (hΛ : 0 < a + 4 * κ * Wbar / (1 - rbar) ^ 2)
    (hS : a + κ * ∑ i ∈ s, w i / (1 - r i) ≤ 1 - m)
    (hρ0 : ρ0 = 1 + min (m / (2 * (a + 4 * κ * Wbar / (1 - rbar) ^ 2))) ((1 + 1 / rbar) / 2 - 1)) :
    1 < ρ0 ∧ (∀ i ∈ s, |r i * ρ0| < 1) ∧
      a * ρ0 + κ * ∑ i ∈ s, w i * ρ0 / (1 - r i * ρ0) ≤ 1 - m / 2 := by
  set Λ := a + 4 * κ * Wbar / (1 - rbar) ^ 2 with hΛdef
  have hz1 : 1 < (1 + 1 / rbar) / 2 := by
    have : 1 < 1 / rbar := by rw [lt_div_iff₀ hrbar]; linarith
    linarith
  have hmin_pos : 0 < min (m / (2 * Λ)) ((1 + 1 / rbar) / 2 - 1) :=
    lt_min (by positivity) (by linarith)
  have hρ1 : 1 < ρ0 := by rw [hρ0]; linarith
  have hρz : ρ0 ≤ (1 + 1 / rbar) / 2 := by
    rw [hρ0]
    have := min_le_right (m / (2 * Λ)) ((1 + 1 / rbar) / 2 - 1)
    linarith
  have hρm : (ρ0 - 1) ≤ m / (2 * Λ) := by
    rw [hρ0]
    have := min_le_left (m / (2 * Λ)) ((1 + 1 / rbar) / 2 - 1)
    linarith
  refine ⟨hρ1, fun i hi => ?_, ?_⟩
  · obtain ⟨hr0, hrr⟩ := hr i hi
    have hle : r i * ρ0 ≤ (1 + rbar) / 2 := by
      calc r i * ρ0 ≤ rbar * ρ0 := mul_le_mul_of_nonneg_right hrr (by linarith)
        _ ≤ rbar * ((1 + 1 / rbar) / 2) := mul_le_mul_of_nonneg_left hρz hrbar.le
        _ = (1 + rbar) / 2 := by field_simp; ring
    rw [abs_of_nonneg (mul_nonneg hr0 (by linarith))]
    linarith
  · have hinc := p1_Phi_increment s w r a κ rbar Wbar ρ0 hκ hw hW hr hrbar hrbar1 hρ1.le hρz
    have hΛm : Λ * (ρ0 - 1) ≤ m / 2 := by
      have := mul_le_mul_of_nonneg_left hρm hΛ.le
      calc Λ * (ρ0 - 1) ≤ Λ * (m / (2 * Λ)) := this
        _ = m / 2 := by field_simp
    linarith

/-- **The depth.** If `L ≥ log(8/(ε(1 − ρ⁻¹)))/log ρ` then `ρ^{−L}/(1 − ρ⁻¹) ≤ ε/8`: the depth is of order
`log(1/ε)`. -/
theorem p1_depth_for_tail (ρ ε : ℝ) (L : ℕ) (hρ : 1 < ρ) (hε : 0 < ε)
    (hL : Real.log (8 / (ε * (1 - ρ⁻¹))) / Real.log ρ ≤ L) : (ρ⁻¹) ^ L / (1 - ρ⁻¹) ≤ ε / 8 := by
  have hρ0 : 0 < ρ := by linarith
  have hlog : 0 < Real.log ρ := Real.log_pos hρ
  have hq : 0 < 1 - ρ⁻¹ := by
    have := inv_lt_one_of_one_lt₀ hρ
    linarith
  have hA : 0 < 8 / (ε * (1 - ρ⁻¹)) := by positivity
  have h1 : Real.log (8 / (ε * (1 - ρ⁻¹))) ≤ Real.log (ρ ^ L) := by
    rw [Real.log_pow]
    rwa [div_le_iff₀ hlog] at hL
  have h2 : 8 / (ε * (1 - ρ⁻¹)) ≤ ρ ^ L := (Real.log_le_log_iff hA (pow_pos hρ0 L)).mp h1
  rw [inv_pow, div_le_iff₀ hq]
  rw [div_le_iff₀ (by positivity)] at h2
  have hpL : 0 < ρ ^ L := pow_pos hρ0 L
  rw [inv_eq_one_div, div_le_iff₀ hpL]
  nlinarith

/-- **The tail of the summed response.** Under geometric domination, `|H − Σ_{t<L} h_t| ≤ κρ^{−L}/(1 − ρ⁻¹)`. -/
theorem p1_renewal_tail (h : ℕ → ℝ) (κ ρ H : ℝ) (L : ℕ) (hρ : 1 < ρ) (hh : ∀ t, 0 ≤ h t ∧ h t * ρ ^ t ≤ κ)
    (hH : HasSum h H) : |H - ∑ t ∈ range L, h t| ≤ κ * (ρ⁻¹) ^ L / (1 - ρ⁻¹) := by
  have hρ0 : 0 < ρ := by linarith
  have hshift : HasSum (fun t => h (t + L)) (H - ∑ t ∈ range L, h t) := (hasSum_nat_add_iff' L).mpr hH
  have hnn : 0 ≤ H - ∑ t ∈ range L, h t := hshift.nonneg fun t => (hh (t + L)).1
  rw [abs_of_nonneg hnn]
  have hg : HasSum (fun t : ℕ => κ * (ρ⁻¹) ^ L * (ρ⁻¹) ^ t) (κ * (ρ⁻¹) ^ L * (1 - ρ⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) (inv_lt_one_of_one_lt₀ hρ)).mul_left _
  have hle : ∀ t, h (t + L) ≤ κ * (ρ⁻¹) ^ L * (ρ⁻¹) ^ t := by
    intro t
    have h1 := (hh (t + L)).2
    have hp : 0 < ρ ^ (t + L) := pow_pos hρ0 _
    have h2 : h (t + L) ≤ κ / ρ ^ (t + L) := by rw [le_div_iff₀ hp]; exact h1
    calc h (t + L) ≤ κ / ρ ^ (t + L) := h2
      _ = κ * (ρ⁻¹) ^ L * (ρ⁻¹) ^ t := by
          rw [inv_pow, inv_pow, pow_add]
          field_simp
  have := hasSum_le hle hshift hg
  calc H - ∑ t ∈ range L, h t ≤ κ * (ρ⁻¹) ^ L * (1 - ρ⁻¹)⁻¹ := this
    _ = κ * (ρ⁻¹) ^ L / (1 - ρ⁻¹) := by rw [div_eq_mul_inv]

/-- **From the summed response to the budget.** If `H ≥ κ > 0` and `|Ĥ − H| ≤ κε/4` with `0 ≤ ε ≤ 2`, then
`Ĥ ≥ κ/2` and `Ŝ = 1 − κ/Ĥ` is within `ε` of `S = 1 − κ/H`. -/
theorem p1_budget_from_summed_response (κ H Hhat ε : ℝ) (hκ : 0 < κ) (hH : κ ≤ H) (hε : 0 ≤ ε)
    (hε2 : ε ≤ 2) (herr : |Hhat - H| ≤ κ * ε / 4) :
    κ / 2 ≤ Hhat ∧ |(1 - κ / Hhat) - (1 - κ / H)| ≤ ε := by
  have h1 := abs_le.mp herr
  have hlow : κ / 2 ≤ Hhat := by nlinarith
  have hH0 : 0 < H := by linarith
  have hHh0 : 0 < Hhat := by linarith
  refine ⟨hlow, ?_⟩
  have e : (1 - κ / Hhat) - (1 - κ / H) = κ * (Hhat - H) / (Hhat * H) := by
    field_simp
    ring
  rw [e, abs_div, abs_mul, abs_of_pos hκ, abs_of_pos (mul_pos hHh0 hH0), div_le_iff₀ (mul_pos hHh0 hH0)]
  have h2 : κ * |Hhat - H| ≤ κ * (κ * ε / 4) := mul_le_mul_of_nonneg_left herr hκ.le
  have h3 : κ * (κ * ε / 4) ≤ ε * (κ / 2 * κ) := by nlinarith
  have h4 : ε * (κ / 2 * κ) ≤ ε * (Hhat * H) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hlow hH hκ.le hHh0.le) hε
  linarith

/-! ### Theorem 7.3(iii)–(iv): perturbation of the largest root and of the budget -/

/-- The post-cut budget of Theorem 7.3(i) for a general transform `S`. -/
noncomputable def p1PostBudgetFn (S : ℝ → ℝ) (abar D : ℝ) : ℝ := 1 - (1 - abar / D) * S 1 / S D

theorem p1_postBudget_eq_fn {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (abar D : ℝ) :
    p1PostBudget s w r abar D = p1PostBudgetFn (p1SM s w r) abar D := rfl

/-- Matching moments `0, …, n` cancels every shifted monomial `(u − x₀)^k`, `k ≤ n`. -/
theorem p1_moment_match_shift {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a x : ι → ℝ) (b y : κ → ℝ) (n : ℕ)
    (hmom : ∀ m ≤ n, ∑ i ∈ s, a i * x i ^ m = ∑ j ∈ t, b j * y j ^ m) (x0 : ℝ) (k : ℕ) (hk : k ≤ n) :
    ∑ i ∈ s, a i * (x i - x0) ^ k = ∑ j ∈ t, b j * (y j - x0) ^ k := by
  have expand : ∀ u : ℝ, (u - x0) ^ k = ∑ m ∈ range (k + 1), u ^ m * (-x0) ^ (k - m) * (k.choose m : ℝ) := by
    intro u
    rw [sub_eq_add_neg, add_pow]
  simp only [expand, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := by
    have := Finset.mem_range.mp hm
    omega
  have e1 : ∑ i ∈ s, a i * (x i ^ m * (-x0) ^ (k - m) * (k.choose m : ℝ))
      = (∑ i ∈ s, a i * x i ^ m) * ((-x0) ^ (k - m) * (k.choose m : ℝ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ j ∈ t, b j * (y j ^ m * (-x0) ^ (k - m) * (k.choose m : ℝ))
      = (∑ j ∈ t, b j * y j ^ m) * ((-x0) ^ (k - m) * (k.choose m : ℝ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2, hmom m hmn]

/-- **Moment matching and Taylor's theorem.** If two nonnegative atomic measures on `[lo, hi]` match moments
`0, …, n`, then for every `f` that is `C^{n+1}` on the window with `|f^{(n+1)}| ≤ C`,
`|∫ f dQ_A − ∫ f dQ_B| ≤ (Q_A + Q_B)(window) · C (hi − lo)^{n+1}/n!`. -/
theorem p1_moment_match_taylor (f : ℝ → ℝ) (lo hi C : ℝ) (n : ℕ) (hlh : lo ≤ hi)
    (hf : ContDiffOn ℝ (n + 1) f (Icc lo hi))
    (hC : ∀ u ∈ Icc lo hi, ‖iteratedDerivWithin (n + 1) f (Icc lo hi) u‖ ≤ C)
    {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a x : ι → ℝ) (b y : κ → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ j ∈ t, 0 ≤ b j) (hx : ∀ i ∈ s, x i ∈ Icc lo hi)
    (hy : ∀ j ∈ t, y j ∈ Icc lo hi) (hmom : ∀ m ≤ n, ∑ i ∈ s, a i * x i ^ m = ∑ j ∈ t, b j * y j ^ m) :
    |∑ i ∈ s, a i * f (x i) - ∑ j ∈ t, b j * f (y j)|
      ≤ (∑ i ∈ s, a i + ∑ j ∈ t, b j) * (C * (hi - lo) ^ (n + 1) / n.factorial) := by
  set T : ℝ → ℝ := fun u => taylorWithinEval f n (Icc lo hi) lo u with hT
  set R : ℝ := C * (hi - lo) ^ (n + 1) / n.factorial with hR
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC lo ⟨le_rfl, hlh⟩)
  have hrem : ∀ u ∈ Icc lo hi, |f u - T u| ≤ R := by
    intro u hu
    have h1 := taylor_mean_remainder_bound hlh hf hu hC
    rw [Real.norm_eq_abs] at h1
    have h2 : C * (u - lo) ^ (n + 1) / n.factorial ≤ R := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hC0
      exact pow_le_pow_left₀ (by linarith [hu.1]) (by linarith [hu.2]) _
    exact h1.trans h2
  have hTs : ∑ i ∈ s, a i * T (x i) = ∑ k ∈ range (n + 1),
        (((k.factorial : ℕ) : ℝ)⁻¹ * iteratedDerivWithin k f (Icc lo hi) lo) * ∑ i ∈ s, a i * (x i - lo) ^ k := by
    simp only [hT, taylor_within_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hTt : ∑ j ∈ t, b j * T (y j) = ∑ k ∈ range (n + 1),
        (((k.factorial : ℕ) : ℝ)⁻¹ * iteratedDerivWithin k f (Icc lo hi) lo) * ∑ j ∈ t, b j * (y j - lo) ^ k := by
    simp only [hT, taylor_within_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hpoly : ∑ i ∈ s, a i * T (x i) = ∑ j ∈ t, b j * T (y j) := by
    rw [hTs, hTt]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    rw [p1_moment_match_shift s t a x b y n hmom lo k hkn]
  have hdiff : ∑ i ∈ s, a i * f (x i) - ∑ j ∈ t, b j * f (y j)
      = ∑ i ∈ s, a i * (f (x i) - T (x i)) - ∑ j ∈ t, b j * (f (y j) - T (y j)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hpoly]
    ring
  rw [hdiff]
  have h1 : |∑ i ∈ s, a i * (f (x i) - T (x i))| ≤ (∑ i ∈ s, a i) * R := by
    calc |∑ i ∈ s, a i * (f (x i) - T (x i))| ≤ ∑ i ∈ s, |a i * (f (x i) - T (x i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, a i * R := Finset.sum_le_sum fun i hi => by
          rw [abs_mul, abs_of_nonneg (ha i hi)]
          exact mul_le_mul_of_nonneg_left (hrem _ (hx i hi)) (ha i hi)
      _ = (∑ i ∈ s, a i) * R := (Finset.sum_mul _ _ _).symm
  have h2 : |∑ j ∈ t, b j * (f (y j) - T (y j))| ≤ (∑ j ∈ t, b j) * R := by
    calc |∑ j ∈ t, b j * (f (y j) - T (y j))| ≤ ∑ j ∈ t, |b j * (f (y j) - T (y j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ t, b j * R := Finset.sum_le_sum fun j hj => by
          rw [abs_mul, abs_of_nonneg (hb j hj)]
          exact mul_le_mul_of_nonneg_left (hrem _ (hy j hj)) (hb j hj)
      _ = (∑ j ∈ t, b j) * R := (Finset.sum_mul _ _ _).symm
  calc |∑ i ∈ s, a i * (f (x i) - T (x i)) - ∑ j ∈ t, b j * (f (y j) - T (y j))|
      ≤ |∑ i ∈ s, a i * (f (x i) - T (x i))| + |∑ j ∈ t, b j * (f (y j) - T (y j))| := abs_sub _ _
    _ ≤ (∑ i ∈ s, a i) * R + (∑ j ∈ t, b j) * R := add_le_add h1 h2
    _ = (∑ i ∈ s, a i + ∑ j ∈ t, b j) * R := by ring

/-- A derivative bounded below by `ν` gives linear bounds on each side of a zero. -/
theorem p1_linear_bounds_of_deriv (F F' : ℝ → ℝ) (lo DA ν : ℝ) (hlo : lo ≤ DA) (hDA1 : DA ≤ 1)
    (hF : ∀ x ∈ Icc lo 1, HasDerivAt F (F' x) x) (hF' : ∀ x ∈ Icc lo 1, ν ≤ F' x) (h0 : F DA = 0) :
    (∀ x ∈ Icc DA 1, ν * (x - DA) ≤ F x) ∧ (∀ x ∈ Icc lo DA, F x ≤ -(ν * (DA - x))) := by
  set g : ℝ → ℝ := fun x => F x - ν * x with hg
  have hgd : ∀ x ∈ Icc lo 1, HasDerivAt g (F' x - ν) x := by
    intro x hx
    have h1 := (hF x hx).sub ((hasDerivAt_id x).const_mul ν)
    rw [mul_one] at h1
    exact h1
  have hmono : MonotoneOn g (Icc lo 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc lo 1)
    · intro x hx
      exact (hgd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hgd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hgd x (interior_subset hx)).deriv]
      linarith [hF' x (interior_subset hx)]
  constructor
  · intro x hx
    have := hmono ⟨hlo, hDA1⟩ ⟨le_trans hlo hx.1, hx.2⟩ hx.1
    simp only [hg] at this
    linarith
  · intro x hx
    have := hmono ⟨hx.1, le_trans hx.2 hDA1⟩ ⟨hlo, hDA1⟩ hx.2
    simp only [hg] at this
    linarith

/-- **The largest root moves little.** If `F_A` has linear bounds with slope `ν` around its zero `D_A` on
`[D_A − δ₁, 1]`, `F_B` is continuous there with `F_B(1) > 0`, `|F_A − F_B| ≤ e` with `2e/ν ≤ δ₁`, and `D_B ≤ 1` is
the largest zero of `F_B`, then `|D_A − D_B| ≤ 2e/ν`. -/
theorem p1_largest_root_perturbation (FA FB : ℝ → ℝ) (DA DB ν δ1 e : ℝ) (hν : 0 < ν) (he : 0 ≤ e)
    (heδ : 2 * e / ν ≤ δ1) (hDA1 : DA ≤ 1)
    (hup : ∀ x ∈ Icc DA 1, ν * (x - DA) ≤ FA x) (hdn : ∀ x ∈ Icc (DA - δ1) DA, FA x ≤ -(ν * (DA - x)))
    (hclose : ∀ x ∈ Icc (DA - δ1) 1, |FA x - FB x| ≤ e)
    (hFBc : ContinuousOn FB (Icc (DA - δ1) 1)) (hFB1 : 0 < FB 1)
    (hDB : FB DB = 0) (hDB1 : DB ≤ 1) (hDBl : ∀ x ∈ Ioc DB 1, FB x ≠ 0) : |DA - DB| ≤ 2 * e / ν := by
  have hq : 0 ≤ 2 * e / ν := by positivity
  have hνq : ν * (2 * e / ν) = 2 * e := by field_simp
  have hupper : DB ≤ DA + 2 * e / ν := by
    by_contra hcon
    have hlt : DA + 2 * e / ν < DB := lt_of_not_ge hcon
    have hmem : DB ∈ Icc DA 1 := ⟨by linarith, hDB1⟩
    have h1 := hup DB hmem
    have h2 := (abs_le.mp (hclose DB ⟨by linarith, hDB1⟩)).2
    have h3 : ν * (2 * e / ν) < ν * (DB - DA) := mul_lt_mul_of_pos_left (by linarith) hν
    rw [hDB] at h2
    linarith
  have hlower : DA - 2 * e / ν ≤ DB := by
    set x0 := DA - 2 * e / ν with hx0
    have hx0m : x0 ∈ Icc (DA - δ1) DA := ⟨by linarith, by linarith⟩
    have hFAx0 := hdn x0 hx0m
    have hcl := (abs_le.mp (hclose x0 ⟨hx0m.1, by linarith⟩)).1
    have hFBx0 : FB x0 ≤ 0 := by
      have : DA - x0 = 2 * e / ν := by rw [hx0]; ring
      rw [this, hνq] at hFAx0
      linarith
    have hx01 : x0 ≤ 1 := by linarith
    have hcont : ContinuousOn FB (Icc x0 1) := hFBc.mono fun x hx => ⟨by linarith [hx.1, hx0m.1], hx.2⟩
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx01 hcont ⟨hFBx0, hFB1.le⟩
    by_contra hcon
    have hlt : DB < x0 := lt_of_not_ge hcon
    exact hDBl y ⟨by linarith [hy.1], hy.2⟩ hy0
  rw [abs_le]
  constructor <;> linarith

/-- `|κ_−(D)| ≤ 1/(2Aσ_ξ²)` on `(ā, 1]` (`ā ≥ 0`). -/
theorem p1_kappaMinus_abs_le (abar A sF2 sX2 D : ℝ) (habar : 0 ≤ abar) (hA : 0 < A) (hF : 0 < sF2)
    (hX : 0 < sX2) (hD : abar < D) (hD1 : D ≤ 1) : |p1KappaMinus abar A sF2 sX2 D| ≤ 1 / (2 * A * sX2) := by
  have hD0 : 0 < D := by linarith
  have hpos := p1_kappaMinus_pos abar A sF2 sX2 D hA hF hX hD0 hD
  rw [abs_of_pos hpos]
  have h1 := p1_kappaMinus_le abar A sF2 sX2 D hA hX hD0.le
  have h2 : D * (D - abar) ≤ 1 := by nlinarith
  exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))

/-- The Stieltjes transform at `D ∈ (max r, 1]` is at least its value at one (nonnegative weights). -/
theorem p1_SM_ge_one {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (D : ℝ)
    (hrD : ∀ i ∈ s, r i < D) (hD1 : D ≤ 1) : p1SM s w r 1 ≤ p1SM s w r D := by
  unfold p1SM
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 : 0 < D - r i := sub_pos.mpr (hrD i hi)
  exact div_le_div_of_nonneg_left (hw i hi) h1 (by linarith)

/-- `S_M` is Lipschitz with constant `(Σ w)/μ²` on points at least `μ` above every rate. -/
theorem p1_SM_lipschitz {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (μ d0 : ℝ)
    (hμ : 0 < μ) (hrd : ∀ i ∈ s, r i + μ ≤ d0) (D1 D2 : ℝ) (h1 : d0 ≤ D1) (h2 : d0 ≤ D2) :
    |p1SM s w r D1 - p1SM s w r D2| ≤ (∑ i ∈ s, w i) / μ ^ 2 * |D1 - D2| := by
  unfold p1SM
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ s, |w i / (D1 - r i) - w i / (D2 - r i)| ≤ w i / μ ^ 2 * |D1 - D2| := by
    intro i hi
    have hμ1 : μ ≤ D1 - r i := by linarith [hrd i hi]
    have hμ2 : μ ≤ D2 - r i := by linarith [hrd i hi]
    have hp1 : 0 < D1 - r i := by linarith
    have hp2 : 0 < D2 - r i := by linarith
    have e : w i / (D1 - r i) - w i / (D2 - r i) = w i * (D2 - D1) / ((D1 - r i) * (D2 - r i)) := by
      rw [div_sub_div _ _ (ne_of_gt hp1) (ne_of_gt hp2)]
      congr 1
      ring
    rw [e, abs_div, abs_mul, abs_of_nonneg (hw i hi), abs_of_pos (mul_pos hp1 hp2), abs_sub_comm D2 D1,
      div_le_iff₀ (mul_pos hp1 hp2)]
    have hprod : μ ^ 2 ≤ (D1 - r i) * (D2 - r i) := by nlinarith
    have hwd : 0 ≤ w i * |D1 - D2| := mul_nonneg (hw i hi) (abs_nonneg _)
    calc w i * |D1 - D2| = w i / μ ^ 2 * |D1 - D2| * μ ^ 2 := by field_simp
      _ ≤ w i / μ ^ 2 * |D1 - D2| * ((D1 - r i) * (D2 - r i)) :=
          mul_le_mul_of_nonneg_left hprod (mul_nonneg (div_nonneg (hw i hi) (by positivity)) (abs_nonneg _))
  calc |∑ i ∈ s, (w i / (D1 - r i) - w i / (D2 - r i))|
      ≤ ∑ i ∈ s, |w i / (D1 - r i) - w i / (D2 - r i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, w i / μ ^ 2 * |D1 - D2| := Finset.sum_le_sum hterm
    _ = (∑ i ∈ s, w i) / μ ^ 2 * |D1 - D2| := by rw [← Finset.sum_mul, ← Finset.sum_div]

/-- **The post-cut budget is Lipschitz in the root.** If `S` is Lipschitz with constant `ℓ` on `[d₀, 1]` and
`S(D) ≥ S(1) ≥ s₀ > 0` there (`0 ≤ ā ≤ d₀`), then the budget `1 − (1 − ā/D) S(1)/S(D)` is Lipschitz with constant
`ā/d₀² + ℓ/s₀`. -/
theorem p1_postBudgetFn_lipschitz (S : ℝ → ℝ) (abar d0 s0 ℓ : ℝ) (habar : 0 ≤ abar) (hd0 : abar ≤ d0)
    (hd0p : 0 < d0) (hs0 : 0 < s0) (hℓ : 0 ≤ ℓ) (hS1 : s0 ≤ S 1) (hmono : ∀ D ∈ Icc d0 1, S 1 ≤ S D)
    (hlip : ∀ D1 ∈ Icc d0 1, ∀ D2 ∈ Icc d0 1, |S D1 - S D2| ≤ ℓ * |D1 - D2|)
    (D1 D2 : ℝ) (h1 : D1 ∈ Icc d0 1) (h2 : D2 ∈ Icc d0 1) :
    |p1PostBudgetFn S abar D1 - p1PostBudgetFn S abar D2| ≤ (abar / d0 ^ 2 + ℓ / s0) * |D1 - D2| := by
  unfold p1PostBudgetFn
  have hD1p : 0 < D1 := by linarith [h1.1]
  have hD2p : 0 < D2 := by linarith [h2.1]
  have hS1p : 0 < S 1 := by linarith
  have hSD1 : S 1 ≤ S D1 := hmono D1 h1
  have hSD2 : S 1 ≤ S D2 := hmono D2 h2
  have hSD1p : 0 < S D1 := by linarith
  have hSD2p : 0 < S D2 := by linarith
  have hx2a : 0 ≤ 1 - abar / D2 := by
    rw [sub_nonneg, div_le_one hD2p]
    linarith [h2.1]
  have hx2b : 1 - abar / D2 ≤ 1 := by
    have : 0 ≤ abar / D2 := div_nonneg habar hD2p.le
    linarith
  have hy1a : 0 ≤ S 1 / S D1 := div_nonneg hS1p.le hSD1p.le
  have hy1b : S 1 / S D1 ≤ 1 := (div_le_one hSD1p).mpr hSD1
  have hxd : |(1 - abar / D1) - (1 - abar / D2)| ≤ abar / d0 ^ 2 * |D1 - D2| := by
    have e : (1 - abar / D1) - (1 - abar / D2) = abar * (D1 - D2) / (D1 * D2) := by
      field_simp
      ring
    rw [e, abs_div, abs_mul, abs_of_nonneg habar, abs_of_pos (mul_pos hD1p hD2p),
      div_le_iff₀ (mul_pos hD1p hD2p)]
    have hd02 : d0 ^ 2 ≤ D1 * D2 := by nlinarith [h1.1, h2.1]
    have hd0sq : 0 < d0 ^ 2 := by positivity
    calc abar * |D1 - D2| = abar / d0 ^ 2 * |D1 - D2| * d0 ^ 2 := by field_simp
      _ ≤ abar / d0 ^ 2 * |D1 - D2| * (D1 * D2) := mul_le_mul_of_nonneg_left hd02 (by positivity)
  have hyd : |S 1 / S D1 - S 1 / S D2| ≤ ℓ / s0 * |D1 - D2| := by
    have e : S 1 / S D1 - S 1 / S D2 = S 1 * (S D2 - S D1) / (S D1 * S D2) := by
      field_simp
    rw [e, abs_div, abs_mul, abs_of_pos hS1p, abs_of_pos (mul_pos hSD1p hSD2p),
      div_le_iff₀ (mul_pos hSD1p hSD2p)]
    have hl := hlip D2 h2 D1 h1
    rw [abs_sub_comm D2 D1] at hl
    have hprod : S 1 * s0 ≤ S D1 * S D2 := by nlinarith
    calc S 1 * |S D2 - S D1| ≤ S 1 * (ℓ * |D1 - D2|) := mul_le_mul_of_nonneg_left hl hS1p.le
      _ = ℓ / s0 * |D1 - D2| * (S 1 * s0) := by field_simp
      _ ≤ ℓ / s0 * |D1 - D2| * (S D1 * S D2) := mul_le_mul_of_nonneg_left hprod (by positivity)
  have e2 : (1 - (1 - abar / D1) * S 1 / S D1) - (1 - (1 - abar / D2) * S 1 / S D2)
      = (1 - abar / D2) * (S 1 / S D2 - S 1 / S D1) + (S 1 / S D1) * ((1 - abar / D2) - (1 - abar / D1)) := by
    ring
  rw [e2]
  calc |(1 - abar / D2) * (S 1 / S D2 - S 1 / S D1) + S 1 / S D1 * ((1 - abar / D2) - (1 - abar / D1))|
      ≤ |(1 - abar / D2) * (S 1 / S D2 - S 1 / S D1)| + |S 1 / S D1 * ((1 - abar / D2) - (1 - abar / D1))| :=
        abs_add_le _ _
    _ ≤ 1 * |S 1 / S D1 - S 1 / S D2| + 1 * |(1 - abar / D1) - (1 - abar / D2)| := by
        rw [abs_mul, abs_mul, abs_sub_comm (S 1 / S D2), abs_sub_comm (1 - abar / D2),
          abs_of_nonneg hx2a, abs_of_nonneg hy1a]
        exact add_le_add (mul_le_mul_of_nonneg_right hx2b (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hy1b (abs_nonneg _))
    _ ≤ ℓ / s0 * |D1 - D2| + abar / d0 ^ 2 * |D1 - D2| := by linarith
    _ = (abar / d0 ^ 2 + ℓ / s0) * |D1 - D2| := by ring

/-- **The budget moves little with the transform.** If `|S_A − S_B| ≤ η ≤ s₀/2` at `1` and at `D`, with
`S_A(D) ≥ S_A(1) ≥ s₀ > 0` and `0 ≤ ā ≤ D`, the two post-cut budgets at `D` differ by at most `4η/s₀`. No property
of `S_B` beyond closeness is used. -/
theorem p1_postBudgetFn_perturb (SA SB : ℝ → ℝ) (abar D s0 η : ℝ) (habar : 0 ≤ abar) (hD : 0 < D)
    (hDa : abar ≤ D) (hs0 : 0 < s0) (hSA1 : s0 ≤ SA 1) (hmono : SA 1 ≤ SA D) (hη : 0 ≤ η)
    (hηs : η ≤ s0 / 2) (h1 : |SA 1 - SB 1| ≤ η) (hDη : |SA D - SB D| ≤ η) :
    |p1PostBudgetFn SA abar D - p1PostBudgetFn SB abar D| ≤ 4 * η / s0 := by
  unfold p1PostBudgetFn
  have hSA1p : 0 < SA 1 := by linarith
  have hSADp : 0 < SA D := by linarith
  have hSBD : s0 / 2 ≤ SB D := by linarith [(abs_le.mp hDη).2]
  have hSBDp : 0 < SB D := by linarith
  have hx0 : 0 ≤ 1 - abar / D := by rw [sub_nonneg, div_le_one hD]; exact hDa
  have hx1 : 1 - abar / D ≤ 1 := by
    have : 0 ≤ abar / D := div_nonneg habar hD.le
    linarith
  have e : (1 - (1 - abar / D) * SA 1 / SA D) - (1 - (1 - abar / D) * SB 1 / SB D)
      = (1 - abar / D) * ((SA D * (SB 1 - SA 1) + SA 1 * (SA D - SB D)) / (SA D * SB D)) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_nonneg hx0, abs_div, abs_of_pos (mul_pos hSADp hSBDp)]
  have hnum : |SA D * (SB 1 - SA 1) + SA 1 * (SA D - SB D)| ≤ 2 * SA D * η := by
    have ha := abs_le.mp hDη
    have hb := abs_le.mp h1
    rw [abs_le]
    constructor <;> nlinarith
  have hfrac : |SA D * (SB 1 - SA 1) + SA 1 * (SA D - SB D)| / (SA D * SB D) ≤ 4 * η / s0 := by
    rw [div_le_iff₀ (mul_pos hSADp hSBDp)]
    calc |SA D * (SB 1 - SA 1) + SA 1 * (SA D - SB D)| ≤ 2 * SA D * η := hnum
      _ = 4 * η / s0 * (SA D * (s0 / 2)) := by field_simp; ring
      _ ≤ 4 * η / s0 * (SA D * SB D) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hSBD hSADp.le) (by positivity)
  calc (1 - abar / D) * (|SA D * (SB 1 - SA 1) + SA 1 * (SA D - SB D)| / (SA D * SB D))
      ≤ 1 * (|SA D * (SB 1 - SA 1) + SA 1 * (SA D - SB D)| / (SA D * SB D)) :=
        mul_le_mul_of_nonneg_right hx1 (by positivity)
    _ ≤ 4 * η / s0 := by linarith

/-- **Theorem 7.3(iii)–(iv), the deterministic core.** Let `F_X(D) = D − 1 + θ κ_−(D) S_X(D)` for two transforms.
If `S_A` is positive, at least `S_A(1) ≥ s₀` on `[d₀, 1]` and `ℓ`-Lipschitz there, `|S_A − S_B| ≤ η ≤ s₀/2` on
`[d₀, 1]`, `∂_D F_A ≥ ν` on `[D_A − δ₁, 1] ⊆ [d₀, 1]` with `F_A(D_A) = 0`, `S_B` is continuous, `0 < θ ≤ 1`, and
`2e/ν ≤ δ₁` with `e = η/(2Aσ_ξ²)`, then the largest root `D_B` of `F_B` is within `2e/ν` of `D_A` and the post-cut
budgets differ by at most `(ā/d₀² + ℓ/s₀)(2e/ν) + 4η/s₀`. -/
theorem p1_eqcut_perturbation (SA SB FA' : ℝ → ℝ) (abar A sF2 sX2 θ d0 s0 ℓ η ν δ1 DA DB : ℝ)
    (habar : 0 ≤ abar) (hd0a : abar < d0) (hA : 0 < A) (hF : 0 < sF2) (hX : 0 < sX2) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hs0 : 0 < s0) (hSA1 : s0 ≤ SA 1) (hmono : ∀ D ∈ Icc d0 1, SA 1 ≤ SA D) (hℓ : 0 ≤ ℓ)
    (hlip : ∀ D1 ∈ Icc d0 1, ∀ D2 ∈ Icc d0 1, |SA D1 - SA D2| ≤ ℓ * |D1 - D2|)
    (hclose : ∀ z ∈ Icc d0 1, |SA z - SB z| ≤ η) (hη : 0 ≤ η) (hηs : η ≤ s0 / 2)
    (hν : 0 < ν) (hd0δ : d0 ≤ DA - δ1) (hDA1 : DA ≤ 1)
    (hFA : ∀ x ∈ Icc (DA - δ1) 1,
      HasDerivAt (fun D => D - 1 + θ * p1KappaMinus abar A sF2 sX2 D * SA D) (FA' x) x)
    (hFAν : ∀ x ∈ Icc (DA - δ1) 1, ν ≤ FA' x)
    (hDA : DA - 1 + θ * p1KappaMinus abar A sF2 sX2 DA * SA DA = 0)
    (hSBc : ContinuousOn SB (Icc d0 1)) (hsmall : 2 * (η / (2 * A * sX2)) / ν ≤ δ1)
    (hDB1 : DB ≤ 1) (hDB : DB - 1 + θ * p1KappaMinus abar A sF2 sX2 DB * SB DB = 0)
    (hDBl : ∀ x ∈ Ioc DB 1, x - 1 + θ * p1KappaMinus abar A sF2 sX2 x * SB x ≠ 0) :
    |DA - DB| ≤ 2 * (η / (2 * A * sX2)) / ν ∧
      |p1PostBudgetFn SA abar DA - p1PostBudgetFn SB abar DB|
        ≤ (abar / d0 ^ 2 + ℓ / s0) * (2 * (η / (2 * A * sX2)) / ν) + 4 * η / s0 := by
  set e := η / (2 * A * sX2) with he
  have he0 : 0 ≤ e := by positivity
  have hδ1 : 0 ≤ δ1 := le_trans (by positivity) hsmall
  have hd0p : 0 < d0 := by linarith
  set FA : ℝ → ℝ := fun D => D - 1 + θ * p1KappaMinus abar A sF2 sX2 D * SA D with hFAdef
  set FB : ℝ → ℝ := fun D => D - 1 + θ * p1KappaMinus abar A sF2 sX2 D * SB D with hFBdef
  obtain ⟨hup, hdn⟩ := p1_linear_bounds_of_deriv FA FA' (DA - δ1) DA ν (by linarith) hDA1 hFA hFAν hDA
  have hsub : Icc (DA - δ1) 1 ⊆ Icc d0 1 := fun x hx => ⟨le_trans hd0δ hx.1, hx.2⟩
  have hcloseF : ∀ x ∈ Icc (DA - δ1) 1, |FA x - FB x| ≤ e := by
    intro x hx
    have hx' := hsub hx
    have hk := p1_kappaMinus_abs_le abar A sF2 sX2 x habar hA hF hX (by linarith [hx'.1]) hx'.2
    have hS := hclose x hx'
    have e1 : FA x - FB x = θ * p1KappaMinus abar A sF2 sX2 x * (SA x - SB x) := by
      simp only [hFAdef, hFBdef]
      ring
    rw [e1, abs_mul, abs_mul, abs_of_pos hθ]
    calc θ * |p1KappaMinus abar A sF2 sX2 x| * |SA x - SB x| ≤ 1 * (1 / (2 * A * sX2)) * η :=
          mul_le_mul (mul_le_mul hθ1 hk (abs_nonneg _) zero_le_one) hS (abs_nonneg _) (by positivity)
      _ = e := by rw [he]; ring
  have hFBc : ContinuousOn FB (Icc (DA - δ1) 1) := by
    have hk : ContinuousOn (fun D => p1KappaMinus abar A sF2 sX2 D) (Icc (DA - δ1) 1) :=
      (p1_kappaMinus_continuous abar A sF2 sX2).continuousOn
    exact (continuousOn_id.sub continuousOn_const).add
      ((continuousOn_const.mul hk).mul (hSBc.mono hsub))
  have hFB1 : 0 < FB 1 := by
    have hSB1 : s0 / 2 ≤ SB 1 := by
      have := (abs_le.mp (hclose 1 ⟨by linarith, le_rfl⟩)).2
      linarith
    have hk1 := p1_kappaMinus_pos abar A sF2 sX2 1 hA hF hX one_pos (by linarith)
    simp only [hFBdef, sub_self, zero_add]
    exact mul_pos (mul_pos hθ hk1) (by linarith)
  have hroot := p1_largest_root_perturbation FA FB DA DB ν δ1 e hν he0 hsmall hDA1 hup hdn hcloseF hFBc hFB1
    hDB hDB1 hDBl
  refine ⟨hroot, ?_⟩
  have hDBm : DB ∈ Icc d0 1 := by
    have := (abs_le.mp hroot).2
    exact ⟨by linarith, hDB1⟩
  have hDAm : DA ∈ Icc d0 1 := ⟨by linarith, hDA1⟩
  have hL := p1_postBudgetFn_lipschitz SA abar d0 s0 ℓ habar hd0a.le hd0p hs0 hℓ hSA1 hmono hlip DA DB hDAm hDBm
  have hP := p1_postBudgetFn_perturb SA SB abar DB s0 η habar (by linarith [hDBm.1]) (by linarith [hDBm.1])
    hs0 hSA1 (hmono DB hDBm) hη hηs (hclose 1 ⟨by linarith, le_rfl⟩) (hclose DB hDBm)
  calc |p1PostBudgetFn SA abar DA - p1PostBudgetFn SB abar DB|
      ≤ |p1PostBudgetFn SA abar DA - p1PostBudgetFn SA abar DB|
        + |p1PostBudgetFn SA abar DB - p1PostBudgetFn SB abar DB| := abs_sub_le _ _ _
    _ ≤ (abar / d0 ^ 2 + ℓ / s0) * |DA - DB| + 4 * η / s0 := add_le_add hL hP
    _ ≤ (abar / d0 ^ 2 + ℓ / s0) * (2 * e / ν) + 4 * η / s0 := by
        have : 0 ≤ abar / d0 ^ 2 + ℓ / s0 := by positivity
        nlinarith

/-- **Theorem 7.3(iii).** Two finite populations `M_A = g Q_A` and `M_B = g Q_B`: the atoms of `Q_A, Q_B` lie in
the window `[lo, hi]` with weights `a, b ≥ 0` and masses at most `W̄`, and match moments `0, …, n`
(`n = 2K − 2`). Suppose every `u ↦ g(u)/(z − u)`, `z ∈ [d₀, 1]`, is `C^{n+1}` on the window with
`(n+1)`-th derivative at most `C`, the window lies at least `μ` below `d₀`, `S_{M_A}(1) ≥ s₀`, `∂_D F_A ≥ ν` on
`[D_A − δ₁, 1] ⊆ [d₀, 1]` and the smallness conditions hold. Then the post-cut budgets at the root `D_A` of `F_A`
and at the largest root `D_B` of `F_B` differ by at most `(ā/d₀² + W_g/(μ² s₀))(2e/ν) + 4η/s₀`, with
`η = 2W̄ C (hi − lo)^{n+1}/n!` and `e = η/(2Aσ_ξ²)`; for a window of length `2Δη` this is `O((Δη)^{2K−1})`. -/
theorem p1_eqcut_iii {ι κ : Type*} (sA : Finset ι) (sB : Finset κ) (a x : ι → ℝ) (b y : κ → ℝ) (g : ℝ → ℝ)
    (lo hi C Wbar Wg μ : ℝ) (n : ℕ) (abar A sF2 sX2 θ d0 s0 ν δ1 DA DB : ℝ) (FA' : ℝ → ℝ)
    (hlh : lo ≤ hi) (ha : ∀ i ∈ sA, 0 ≤ a i) (hb : ∀ j ∈ sB, 0 ≤ b j)
    (hx : ∀ i ∈ sA, x i ∈ Icc lo hi) (hy : ∀ j ∈ sB, y j ∈ Icc lo hi)
    (hmom : ∀ m ≤ n, ∑ i ∈ sA, a i * x i ^ m = ∑ j ∈ sB, b j * y j ^ m)
    (hWa : ∑ i ∈ sA, a i ≤ Wbar) (hWb : ∑ j ∈ sB, b j ≤ Wbar)
    (hg : ∀ u ∈ Icc lo hi, 0 ≤ g u) (hWg : ∑ i ∈ sA, a i * g (x i) ≤ Wg)
    (hfz : ∀ z ∈ Icc d0 1, ContDiffOn ℝ (n + 1) (fun u => g u / (z - u)) (Icc lo hi))
    (hCz : ∀ z ∈ Icc d0 1, ∀ u ∈ Icc lo hi,
      ‖iteratedDerivWithin (n + 1) (fun u => g u / (z - u)) (Icc lo hi) u‖ ≤ C)
    (hμ : 0 < μ) (hgap : hi + μ ≤ d0) (habar : 0 ≤ abar) (hd0a : abar < d0) (hA : 0 < A) (hF : 0 < sF2)
    (hX : 0 < sX2) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hs0 : 0 < s0)
    (hSA1 : s0 ≤ p1SM sA (fun i => a i * g (x i)) x 1)
    (hηs : 2 * Wbar * (C * (hi - lo) ^ (n + 1) / n.factorial) ≤ s0 / 2)
    (hν : 0 < ν) (hδ1 : 0 < δ1) (hd0δ : d0 ≤ DA - δ1) (hDA1 : DA ≤ 1)
    (hFA : ∀ u ∈ Icc (DA - δ1) 1,
      HasDerivAt (fun D => p1Fcut sA (fun i => a i * g (x i)) x abar A sF2 sX2 θ D) (FA' u) u)
    (hFAν : ∀ u ∈ Icc (DA - δ1) 1, ν ≤ FA' u)
    (hDA : p1Fcut sA (fun i => a i * g (x i)) x abar A sF2 sX2 θ DA = 0)
    (hsmall : 2 * (2 * Wbar * (C * (hi - lo) ^ (n + 1) / n.factorial) / (2 * A * sX2)) / ν ≤ δ1)
    (hDB1 : DB ≤ 1) (hDB : p1Fcut sB (fun j => b j * g (y j)) y abar A sF2 sX2 θ DB = 0)
    (hDBl : ∀ u ∈ Ioc DB 1, p1Fcut sB (fun j => b j * g (y j)) y abar A sF2 sX2 θ u ≠ 0) :
    |p1PostBudget sA (fun i => a i * g (x i)) x abar DA - p1PostBudget sB (fun j => b j * g (y j)) y abar DB|
      ≤ (abar / d0 ^ 2 + Wg / μ ^ 2 / s0) *
          (2 * (2 * Wbar * (C * (hi - lo) ^ (n + 1) / n.factorial) / (2 * A * sX2)) / ν)
        + 4 * (2 * Wbar * (C * (hi - lo) ^ (n + 1) / n.factorial)) / s0 := by
  set SA := p1SM sA (fun i => a i * g (x i)) x with hSA
  set SB := p1SM sB (fun j => b j * g (y j)) y with hSB
  set η := 2 * Wbar * (C * (hi - lo) ^ (n + 1) / n.factorial) with hη
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hCz 1 ⟨by linarith [hd0δ, hDA1, hδ1], le_rfl⟩ lo ⟨le_rfl, hlh⟩)
  have hη0 : 0 ≤ η := by
    have hW0 : 0 ≤ Wbar := le_trans (Finset.sum_nonneg ha) hWa
    have : 0 ≤ (hi - lo) ^ (n + 1) := pow_nonneg (by linarith) _
    positivity
  have hwA : ∀ i ∈ sA, 0 ≤ a i * g (x i) := fun i hi' => mul_nonneg (ha i hi') (hg _ (hx i hi'))
  have hclose : ∀ z ∈ Icc d0 1, |SA z - SB z| ≤ η := by
    intro z hz
    have e1 : SA z = ∑ i ∈ sA, a i * (fun u => g u / (z - u)) (x i) := by
      simp only [hSA, p1SM]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : SB z = ∑ j ∈ sB, b j * (fun u => g u / (z - u)) (y j) := by
      simp only [hSB, p1SM]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]
    have hT := p1_moment_match_taylor (fun u => g u / (z - u)) lo hi C n hlh (hfz z hz) (hCz z hz)
      sA sB a x b y ha hb hx hy hmom
    have hR0 : 0 ≤ C * (hi - lo) ^ (n + 1) / n.factorial := by
      have : 0 ≤ (hi - lo) ^ (n + 1) := pow_nonneg (by linarith) _
      positivity
    calc _ ≤ (∑ i ∈ sA, a i + ∑ j ∈ sB, b j) * (C * (hi - lo) ^ (n + 1) / n.factorial) := hT
      _ ≤ (Wbar + Wbar) * (C * (hi - lo) ^ (n + 1) / n.factorial) :=
          mul_le_mul_of_nonneg_right (add_le_add hWa hWb) hR0
      _ = η := by rw [hη]; ring
  have hmono : ∀ D ∈ Icc d0 1, SA 1 ≤ SA D := fun D hD =>
    p1_SM_ge_one sA _ x hwA D (fun i hi' => by linarith [(hx i hi').2, hD.1]) hD.2
  have hWg0 : 0 ≤ Wg := le_trans (Finset.sum_nonneg hwA) hWg
  have hlip : ∀ D1 ∈ Icc d0 1, ∀ D2 ∈ Icc d0 1, |SA D1 - SA D2| ≤ Wg / μ ^ 2 * |D1 - D2| := by
    intro D1 h1 D2 h2
    have := p1_SM_lipschitz sA _ x hwA μ d0 hμ (fun i hi' => by linarith [(hx i hi').2]) D1 D2 h1.1 h2.1
    calc |SA D1 - SA D2| ≤ (∑ i ∈ sA, a i * g (x i)) / μ ^ 2 * |D1 - D2| := this
      _ ≤ Wg / μ ^ 2 * |D1 - D2| :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hWg (by positivity)) (abs_nonneg _)
  have hSBc : ContinuousOn SB (Icc d0 1) :=
    (p1_SM_continuousOn sB _ y hi fun j hj => (hy j hj).2).mono fun z hz => by
      show hi < z
      linarith [hz.1]
  have h := p1_eqcut_perturbation SA SB FA' abar A sF2 sX2 θ d0 s0 (Wg / μ ^ 2) η ν δ1 DA DB habar hd0a hA hF
    hX hθ hθ1 hs0 hSA1 hmono (by positivity) hlip hclose hη0 hηs hν hd0δ hDA1 hFA hFAν hDA hSBc hsmall hDB1 hDB
    hDBl
  exact h.2

/-! ### Theorem 7.3(iv): reconstruction of the transform and the error of the lag sum -/

/-- Autoregressive coefficients of the reduced form at a root `D` (no cut): `φ_j = a*[j = 0] + κ* k̃_j`, with
`a* = ā/D`, `κ* = κ/D` and `k̃` the effective taps. -/
noncomputable def p1ARCoef {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (abar κ D : ℝ) (j : ℕ) : ℝ :=
  (if j = 0 then abar / D else 0) + κ / D * p1EffTap s w r abar D j

/-- **Main equation (SMfromphi).** For `|r_i| < z`, the series `Ψ(z) = Σ_j φ_j z^{−(j+1)}` converges and
`S_M(z) = {φ_0 − a* + (D − z)(Ψ(z) − a*/z)}/(κ*(D − ā))`. -/
theorem p1_reconstruction {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (abar κ D z : ℝ) (hz : 0 < z)
    (hrz : ∀ i ∈ s, |r i| < z) (hrD : ∀ i ∈ s, r i ≠ D) (hD : D ≠ 0) (hκ : κ ≠ 0) (hDa : D ≠ abar) :
    HasSum (fun j => p1ARCoef s w r abar κ D j / z ^ (j + 1))
        (abar / D / z + κ / D * ∑ i ∈ s, w i * ((D - abar) / (D - r i)) / (z - r i)) ∧
      p1SM s w r z = (p1ARCoef s w r abar κ D 0 - abar / D +
        (D - z) * (∑' j, p1ARCoef s w r abar κ D j / z ^ (j + 1) - abar / D / z)) / (κ / D * (D - abar)) := by
  have hHS : HasSum (fun j => p1ARCoef s w r abar κ D j / z ^ (j + 1))
      (abar / D / z + κ / D * ∑ i ∈ s, w i * ((D - abar) / (D - r i)) / (z - r i)) := by
    have h1 : HasSum (fun j : ℕ => (if j = 0 then abar / D else 0) / z ^ (j + 1)) (abar / D / z) := by
      have := hasSum_ite_eq 0 (abar / D / z)
      convert this using 1
      funext j
      split_ifs with h
      · subst h; ring
      · simp
    have h2 : HasSum (fun j : ℕ => κ / D * p1EffTap s w r abar D j / z ^ (j + 1))
        (κ / D * ∑ i ∈ s, w i * ((D - abar) / (D - r i)) / (z - r i)) := by
      have hterm : ∀ i ∈ s, HasSum (fun j : ℕ => w i * ((D - abar) / (D - r i)) * (r i ^ (0 + j) / z ^ (j + 1)))
          (w i * ((D - abar) / (D - r i)) * (r i ^ 0 / (z - r i))) :=
        fun i hi => (p1_hasSum_shifted_geom (r i) z 0 hz (hrz i hi)).mul_left _
      have hs := (hasSum_sum hterm).mul_left (κ / D)
      convert hs using 1
      · funext j
        unfold p1EffTap
        rw [mul_div_assoc, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      · congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
    convert h1.add h2 using 1
    funext j
    unfold p1ARCoef
    ring
  refine ⟨hHS, ?_⟩
  rw [hHS.tsum_eq]
  have hDa' : D - abar ≠ 0 := sub_ne_zero.mpr hDa
  have hz0 : z ≠ 0 := ne_of_gt hz
  have key : p1EffTap s w r abar D 0 + (D - z) * ∑ i ∈ s, w i * ((D - abar) / (D - r i)) / (z - r i)
      = (D - abar) * p1SM s w r z := by
    unfold p1EffTap p1SM
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : z - r i ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt (le_abs_self (r i)) (hrz i hi)))
    have h2 : D - r i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hrD i hi))
    field_simp
    ring
  have e0 : p1ARCoef s w r abar κ D 0 = abar / D + κ / D * p1EffTap s w r abar D 0 := by
    simp [p1ARCoef]
  rw [e0, eq_div_iff (mul_ne_zero (div_ne_zero hκ hD) hDa')]
  have : abar / D + κ / D * p1EffTap s w r abar D 0 - abar / D +
      (D - z) * (abar / D / z + κ / D * ∑ i ∈ s, w i * ((D - abar) / (D - r i)) / (z - r i) - abar / D / z)
      = κ / D * (p1EffTap s w r abar D 0 + (D - z) * ∑ i ∈ s, w i * ((D - abar) / (D - r i)) / (z - r i)) := by
    ring
  rw [this, key]
  ring

/-- Cauchy–Schwarz for a finite lag window: `Σ_{j<L} |e_j| ≤ √L (Σ_{j<L} e_j²)^{1/2}`. -/
theorem p1_sum_abs_le_sqrt (L : ℕ) (e : ℕ → ℝ) :
    ∑ j ∈ range L, |e j| ≤ Real.sqrt L * Real.sqrt (∑ j ∈ range L, e j ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range L) (fun j => |e j|) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq_abs] at hcs
  have h0 : 0 ≤ ∑ j ∈ range L, |e j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  rw [← Real.sqrt_mul (Nat.cast_nonneg L)]
  apply Real.le_sqrt_of_sq_le
  linarith

/-- **Theorem 7.3(iv), Step 2: the error of the lag sum.** If the coefficients obey `0 ≤ φ_j ≤ B r̄^j`, the
estimated first `L` coefficients are within `E` in Euclidean norm, and `r̄ < z₀ ≤ z`, `z₀ ≤ 1`, then
`|Σ_{j<L} φ̂_j z^{−(j+1)} − Ψ(z)| ≤ E √L z₀^{−L} + B (r̄/z₀)^L/(z₀ − r̄)`. -/
theorem p1_psi_error (φ φhat : ℕ → ℝ) (L : ℕ) (z z0 rbar B E Ψ : ℝ) (hz0 : 0 < z0) (hz0z : z0 ≤ z)
    (hz01 : z0 ≤ 1) (hrbar : 0 ≤ rbar) (hrz0 : rbar < z0) (hB : 0 ≤ B)
    (hφ : ∀ j, 0 ≤ φ j ∧ φ j ≤ B * rbar ^ j)
    (hE : Real.sqrt (∑ j ∈ range L, (φhat j - φ j) ^ 2) ≤ E)
    (hΨ : HasSum (fun j => φ j / z ^ (j + 1)) Ψ) :
    |∑ j ∈ range L, φhat j / z ^ (j + 1) - Ψ| ≤ E * Real.sqrt L * z0⁻¹ ^ L + B * (rbar / z0) ^ L / (z0 - rbar) := by
  have hz : 0 < z := lt_of_lt_of_le hz0 hz0z
  set τ := Ψ - ∑ j ∈ range L, φ j / z ^ (j + 1) with hτ
  have hshift : HasSum (fun j => φ (j + L) / z ^ (j + L + 1)) τ := (hasSum_nat_add_iff' L).mpr hΨ
  have hτ0 : 0 ≤ τ := hshift.nonneg fun j => div_nonneg (hφ (j + L)).1 (pow_nonneg hz.le _)
  have hq0 : 0 ≤ rbar / z := div_nonneg hrbar hz.le
  have hq1 : rbar / z < 1 := by rw [div_lt_one hz]; linarith
  have hgeom : HasSum (fun j : ℕ => B * rbar ^ L / z ^ (L + 1) * (rbar / z) ^ j)
      (B * rbar ^ L / z ^ (L + 1) * (1 - rbar / z)⁻¹) := (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  have hle : ∀ j, φ (j + L) / z ^ (j + L + 1) ≤ B * rbar ^ L / z ^ (L + 1) * (rbar / z) ^ j := by
    intro j
    have h1 : φ (j + L) / z ^ (j + L + 1) ≤ B * rbar ^ (j + L) / z ^ (j + L + 1) :=
      div_le_div_of_nonneg_right (hφ (j + L)).2 (pow_nonneg hz.le _)
    have h2 : B * rbar ^ (j + L) / z ^ (j + L + 1) = B * rbar ^ L / z ^ (L + 1) * (rbar / z) ^ j := by
      rw [div_pow, pow_add, show j + L + 1 = j + (L + 1) by ring, pow_add]
      field_simp
    linarith
  have hτle : τ ≤ B * (rbar / z0) ^ L / (z0 - rbar) := by
    have h1 := hasSum_le hle hshift hgeom
    have h2 : B * rbar ^ L / z ^ (L + 1) * (1 - rbar / z)⁻¹ = B * (rbar / z) ^ L / (z - rbar) := by
      have hzr : z - rbar ≠ 0 := by linarith
      rw [div_pow]
      field_simp
      ring
    have h3 : (rbar / z) ^ L ≤ (rbar / z0) ^ L :=
      pow_le_pow_left₀ hq0 (div_le_div_of_nonneg_left hrbar hz0 hz0z) L
    have h4 : B * (rbar / z) ^ L / (z - rbar) ≤ B * (rbar / z0) ^ L / (z0 - rbar) := by
      have hzr : 0 < z0 - rbar := by linarith
      calc B * (rbar / z) ^ L / (z - rbar) ≤ B * (rbar / z0) ^ L / (z - rbar) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hB) (by linarith)
        _ ≤ B * (rbar / z0) ^ L / (z0 - rbar) :=
            div_le_div_of_nonneg_left (by positivity) hzr (by linarith)
    linarith
  have hmain : |∑ j ∈ range L, (φhat j - φ j) / z ^ (j + 1)| ≤ E * Real.sqrt L * z0⁻¹ ^ L := by
    have hpow : ∀ j ∈ range L, (z ^ (j + 1))⁻¹ ≤ z0⁻¹ ^ L := by
      intro j hj
      have hjL : j + 1 ≤ L := Finset.mem_range.mp hj
      have hz0i : 1 ≤ z0⁻¹ := by rw [le_inv_comm₀ one_pos hz0, inv_one]; exact hz01
      calc (z ^ (j + 1))⁻¹ = z⁻¹ ^ (j + 1) := (inv_pow z (j + 1)).symm
        _ ≤ z0⁻¹ ^ (j + 1) := pow_le_pow_left₀ (inv_nonneg.mpr hz.le) (inv_anti₀ hz0 hz0z) _
        _ ≤ z0⁻¹ ^ L := pow_le_pow_right₀ hz0i hjL
    have hcs := p1_sum_abs_le_sqrt L (fun j => φhat j - φ j)
    have hzinv : 0 ≤ z0⁻¹ ^ L := pow_nonneg (inv_nonneg.mpr hz0.le) _
    calc |∑ j ∈ range L, (φhat j - φ j) / z ^ (j + 1)|
        ≤ ∑ j ∈ range L, |(φhat j - φ j) / z ^ (j + 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range L, |φhat j - φ j| * z0⁻¹ ^ L := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_div, abs_of_pos (pow_pos hz _), div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (hpow j hj) (abs_nonneg _)
      _ = (∑ j ∈ range L, |φhat j - φ j|) * z0⁻¹ ^ L := (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.sqrt L * E) * z0⁻¹ ^ L := by
          apply mul_le_mul_of_nonneg_right _ hzinv
          exact hcs.trans (mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg _))
      _ = E * Real.sqrt L * z0⁻¹ ^ L := by ring
  have hdecomp : ∑ j ∈ range L, φhat j / z ^ (j + 1) - Ψ
      = ∑ j ∈ range L, (φhat j - φ j) / z ^ (j + 1) - τ := by
    rw [hτ]
    simp only [sub_div, Finset.sum_sub_distrib]
    ring
  calc |∑ j ∈ range L, φhat j / z ^ (j + 1) - Ψ|
      = |∑ j ∈ range L, (φhat j - φ j) / z ^ (j + 1) - τ| := by rw [hdecomp]
    _ ≤ |∑ j ∈ range L, (φhat j - φ j) / z ^ (j + 1)| + |τ| := abs_sub _ _
    _ = |∑ j ∈ range L, (φhat j - φ j) / z ^ (j + 1)| + τ := by rw [abs_of_nonneg hτ0]
    _ ≤ E * Real.sqrt L * z0⁻¹ ^ L + B * (rbar / z0) ^ L / (z0 - rbar) := add_le_add hmain hτle

/-- **Theorem 7.3(iv), the lag exponents.** For `L` between `log T/(2 log(1/r̄))` and that plus one (the ceiling
in the statement) and `γ = log(z₀/r̄)/log(1/r̄)`: `r̄^L ≤ T^{−1/2}`, `z₀^{−L} ≤ z₀^{−1} T^{(1−γ)/2}` and
`(r̄/z₀)^L ≤ z₀^{−1} T^{−γ/2}`. -/
theorem p1_lag_exponents (T rbar z0 : ℝ) (L : ℕ) (hT : 1 ≤ T) (hr : 0 < rbar) (hrz : rbar < z0)
    (hz1 : z0 ≤ 1) (hL1 : Real.log T / (2 * Real.log (1 / rbar)) ≤ L)
    (hL2 : (L : ℝ) ≤ Real.log T / (2 * Real.log (1 / rbar)) + 1) :
    rbar ^ L ≤ T ^ (-(1 : ℝ) / 2) ∧
      z0⁻¹ ^ L ≤ z0⁻¹ * T ^ ((1 - Real.log (z0 / rbar) / Real.log (1 / rbar)) / 2) ∧
      (rbar / z0) ^ L ≤ z0⁻¹ * T ^ (-(Real.log (z0 / rbar) / Real.log (1 / rbar)) / 2) := by
  have hT0 : 0 < T := by linarith
  have hz0 : 0 < z0 := by linarith
  have hr1 : rbar < 1 := by linarith
  set ℓ := Real.log (1 / rbar) with hℓ
  have hℓ0 : 0 < ℓ := by
    rw [hℓ]
    apply Real.log_pos
    rw [lt_div_iff₀ hr]
    linarith
  have hlogr : Real.log rbar = -ℓ := by rw [hℓ, one_div, Real.log_inv]; ring
  have hlz : Real.log (z0⁻¹) = -Real.log z0 := Real.log_inv z0
  have hlz0 : 0 ≤ Real.log (z0⁻¹) := by
    rw [hlz]
    have := Real.log_nonpos hz0.le hz1
    linarith
  have hgam : Real.log (z0 / rbar) = Real.log z0 + ℓ := by
    rw [Real.log_div (ne_of_gt hz0) (ne_of_gt hr), hlogr]
    ring
  have hL1' : Real.log T ≤ L * (2 * ℓ) := (div_le_iff₀ (by positivity)).mp hL1
  have h1 : rbar ^ L ≤ T ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr, Real.rpow_def_of_pos hT0]
    apply Real.exp_le_exp.mpr
    rw [hlogr]
    nlinarith
  have h2 : z0⁻¹ ^ L ≤ z0⁻¹ * T ^ ((1 - Real.log (z0 / rbar) / ℓ) / 2) := by
    have hzi : 0 < z0⁻¹ := inv_pos.mpr hz0
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hzi, Real.rpow_def_of_pos hT0]
    conv_rhs => rw [← Real.exp_log hzi, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e : Real.log T * ((1 - Real.log (z0 / rbar) / ℓ) / 2) = Real.log (z0⁻¹) * (Real.log T / (2 * ℓ)) := by
      rw [hgam, hlz]
      field_simp
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hL2 hlz0
    linarith
  refine ⟨h1, h2, ?_⟩
  have h3 : (rbar / z0) ^ L = rbar ^ L * z0⁻¹ ^ L := by rw [div_eq_mul_inv, mul_pow]
  rw [h3]
  calc rbar ^ L * z0⁻¹ ^ L ≤ T ^ (-(1 : ℝ) / 2) * (z0⁻¹ * T ^ ((1 - Real.log (z0 / rbar) / ℓ) / 2)) :=
        mul_le_mul h1 h2 (pow_nonneg (inv_nonneg.mpr hz0.le) _) (Real.rpow_nonneg hT0.le _)
    _ = z0⁻¹ * (T ^ (-(1 : ℝ) / 2) * T ^ ((1 - Real.log (z0 / rbar) / ℓ) / 2)) := by ring
    _ = z0⁻¹ * T ^ (-(Real.log (z0 / rbar) / ℓ) / 2) := by
        rw [← Real.rpow_add hT0]
        congr 2
        ring

/-! ### Theorem 5.2: one passive pricing-error record (deterministic steps) -/

/-- **Theorem 5.2, the symbol.** With nonnegative coefficients `θ_j` summing to `S − a`, `a ≥ 0` and
`S ≤ 1 − m`, the symbol `A(z) = 1 − a z − Σ_j θ_j z^{j+1}` converges on the closed unit disc and satisfies
`m ≤ |A(z)| ≤ 2` there; in particular it has no zero in the disc. -/
theorem p1_symbol_bounds (a S m : ℝ) (θ : ℕ → ℝ) (ha : 0 ≤ a) (hθ : ∀ j, 0 ≤ θ j)
    (hsum : HasSum θ (S - a)) (hS : S ≤ 1 - m) (hm : 0 ≤ m) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Summable (fun j => (θ j : ℂ) * z ^ (j + 1)) ∧
      m ≤ ‖1 - (a : ℂ) * z - ∑' j, (θ j : ℂ) * z ^ (j + 1)‖ ∧
      ‖1 - (a : ℂ) * z - ∑' j, (θ j : ℂ) * z ^ (j + 1)‖ ≤ 2 := by
  have hnorm : ∀ j, ‖(θ j : ℂ) * z ^ (j + 1)‖ ≤ θ j := by
    intro j
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hθ j)]
    calc θ j * ‖z‖ ^ (j + 1) ≤ θ j * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz) (hθ j)
      _ = θ j := mul_one _
  have hsumm : Summable (fun j => (θ j : ℂ) * z ^ (j + 1)) := Summable.of_norm_bounded hsum.summable hnorm
  have hnsumm : Summable (fun j => ‖(θ j : ℂ) * z ^ (j + 1)‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) hnorm hsum.summable
  have htsum : ‖∑' j, (θ j : ℂ) * z ^ (j + 1)‖ ≤ S - a :=
    (norm_tsum_le_tsum_norm hnsumm).trans
      ((hnsumm.tsum_le_tsum hnorm hsum.summable).trans hsum.tsum_eq.le)
  have haz : ‖(a : ℂ) * z‖ ≤ a := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
    calc a * ‖z‖ ≤ a * 1 := mul_le_mul_of_nonneg_left hz ha
      _ = a := mul_one a
  have hX : ‖(a : ℂ) * z + ∑' j, (θ j : ℂ) * z ^ (j + 1)‖ ≤ 1 - m :=
    (norm_add_le _ _).trans (by linarith)
  have e : (1 : ℂ) - (a : ℂ) * z - ∑' j, (θ j : ℂ) * z ^ (j + 1)
      = 1 - ((a : ℂ) * z + ∑' j, (θ j : ℂ) * z ^ (j + 1)) := by ring
  rw [e]
  refine ⟨hsumm, ?_, ?_⟩
  · have := norm_sub_norm_le (1 : ℂ) ((a : ℂ) * z + ∑' j, (θ j : ℂ) * z ^ (j + 1))
    rw [norm_one] at this
    linarith
  · have := norm_sub_le (1 : ℂ) ((a : ℂ) * z + ∑' j, (θ j : ℂ) * z ^ (j + 1))
    rw [norm_one] at this
    linarith

/-- **Theorem 5.2, the budget step.** If the omitted tail lies in `[0, ρ_L]`,
`|Σ_{j<L}(θ̂_j − θ_j) − tail| ≤ √L ‖θ̂ − θ_{0:L−1}‖₂ + ρ_L`. -/
theorem p1_passive_budget_step (L : ℕ) (θ θhat : ℕ → ℝ) (tail ρL : ℝ) (htail0 : 0 ≤ tail)
    (htail : tail ≤ ρL) :
    |∑ j ∈ range L, (θhat j - θ j) - tail|
      ≤ Real.sqrt L * Real.sqrt (∑ j ∈ range L, (θhat j - θ j) ^ 2) + ρL := by
  calc |∑ j ∈ range L, (θhat j - θ j) - tail| ≤ |∑ j ∈ range L, (θhat j - θ j)| + |tail| := abs_sub _ _
    _ ≤ ∑ j ∈ range L, |θhat j - θ j| + tail := by
        rw [abs_of_nonneg htail0]
        exact add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
    _ ≤ Real.sqrt L * Real.sqrt (∑ j ∈ range L, (θhat j - θ j) ^ 2) + ρL :=
        add_le_add (p1_sum_abs_le_sqrt L _) htail

/-- **Theorem 5.2(i), the record length.** If the coefficient error is at most
`8√L{(m√(Tβ))⁻¹ + ρ_L/(m²β)}`, the depth makes `8Lρ_L/(m²β) + ρ_L ≤ ε/2` and `T ≥ 256L²/(m²βε²)`, then
`√L E + ρ_L ≤ ε`, so the budget is within `ε`. -/
theorem p1_passive_budget_rate (L E ρL m β T ε : ℝ) (hL : 0 < L) (hm : 0 < m) (hβ : 0 < β) (hT : 0 < T)
    (hε : 0 < ε) (hE : E ≤ 8 * Real.sqrt L * (1 / (m * Real.sqrt (T * β)) + ρL / (m ^ 2 * β)))
    (hLρ : 8 * L * ρL / (m ^ 2 * β) + ρL ≤ ε / 2) (hT256 : 256 * L ^ 2 / (m ^ 2 * β * ε ^ 2) ≤ T) :
    Real.sqrt L * E + ρL ≤ ε := by
  have hsL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
  have hsq : 0 < Real.sqrt (T * β) := Real.sqrt_pos.mpr (mul_pos hT hβ)
  have hTβ : 16 * L / (m * ε) ≤ Real.sqrt (T * β) := by
    apply Real.le_sqrt_of_sq_le
    have e : (16 * L / (m * ε)) ^ 2 = 256 * L ^ 2 / (m ^ 2 * β * ε ^ 2) * β := by
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hT256 hβ.le
  have h1 : 8 * L * (1 / (m * Real.sqrt (T * β))) ≤ ε / 2 := by
    rw [mul_one_div, div_le_iff₀ (mul_pos hm hsq)]
    have := mul_le_mul_of_nonneg_left hTβ (by positivity : 0 ≤ ε / 2 * m)
    calc 8 * L = ε / 2 * m * (16 * L / (m * ε)) := by field_simp; ring
      _ ≤ ε / 2 * m * Real.sqrt (T * β) := this
      _ = ε / 2 * (m * Real.sqrt (T * β)) := by ring
  have h2 : Real.sqrt L * E ≤ 8 * L * (1 / (m * Real.sqrt (T * β))) + 8 * L * ρL / (m ^ 2 * β) := by
    calc Real.sqrt L * E
        ≤ Real.sqrt L * (8 * Real.sqrt L * (1 / (m * Real.sqrt (T * β)) + ρL / (m ^ 2 * β))) :=
          mul_le_mul_of_nonneg_left hE (Real.sqrt_nonneg L)
      _ = 8 * (Real.sqrt L * Real.sqrt L) * (1 / (m * Real.sqrt (T * β)) + ρL / (m ^ 2 * β)) := by ring
      _ = 8 * L * (1 / (m * Real.sqrt (T * β))) + 8 * L * ρL / (m ^ 2 * β) := by rw [hsL]; ring
  linarith

/-- **Theorem 5.2(ii), the record length for the taps.** If the tap error is at most
`(8√L/κ){(m√(Tβ))⁻¹ + ρ_L/(m²β)}`, the depth makes `8√Lρ_L/(κm²β) ≤ τ/2` and `T ≥ 256L/(κ²m²βτ²)`, then the
taps are within `τ`. -/
theorem p1_passive_taps_rate (L E ρL m β T τ κ : ℝ) (hL : 0 < L) (hm : 0 < m) (hβ : 0 < β) (hT : 0 < T)
    (hτ : 0 < τ) (hκ : 0 < κ)
    (hE : E ≤ 8 * Real.sqrt L / κ * (1 / (m * Real.sqrt (T * β)) + ρL / (m ^ 2 * β)))
    (hLρ : 8 * Real.sqrt L * ρL / (κ * m ^ 2 * β) ≤ τ / 2)
    (hT256 : 256 * L / (κ ^ 2 * m ^ 2 * β * τ ^ 2) ≤ T) : E ≤ τ := by
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsq : 0 < Real.sqrt (T * β) := Real.sqrt_pos.mpr (mul_pos hT hβ)
  have hTβ : 16 * Real.sqrt L / (κ * m * τ) ≤ Real.sqrt (T * β) := by
    apply Real.le_sqrt_of_sq_le
    have e : (16 * Real.sqrt L / (κ * m * τ)) ^ 2 = 256 * L / (κ ^ 2 * m ^ 2 * β * τ ^ 2) * β := by
      rw [div_pow, mul_pow, Real.sq_sqrt hL.le]
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hT256 hβ.le
  have h1 : 8 * Real.sqrt L / κ * (1 / (m * Real.sqrt (T * β))) ≤ τ / 2 := by
    have e : 8 * Real.sqrt L / κ * (1 / (m * Real.sqrt (T * β))) = 8 * Real.sqrt L / (κ * m * Real.sqrt (T * β)) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    calc 8 * Real.sqrt L = τ / 2 * (κ * m) * (16 * Real.sqrt L / (κ * m * τ)) := by field_simp; ring
      _ ≤ τ / 2 * (κ * m) * Real.sqrt (T * β) := mul_le_mul_of_nonneg_left hTβ (by positivity)
      _ = τ / 2 * (κ * m * Real.sqrt (T * β)) := by ring
  have h2 : 8 * Real.sqrt L / κ * (ρL / (m ^ 2 * β)) = 8 * Real.sqrt L * ρL / (κ * m ^ 2 * β) := by
    field_simp
  calc E ≤ 8 * Real.sqrt L / κ * (1 / (m * Real.sqrt (T * β)) + ρL / (m ^ 2 * β)) := hE
    _ = 8 * Real.sqrt L / κ * (1 / (m * Real.sqrt (T * β))) + 8 * Real.sqrt L / κ * (ρL / (m ^ 2 * β)) := by
        ring
    _ ≤ τ / 2 + τ / 2 := by rw [h2]; exact add_le_add h1 hLρ
    _ = τ := by ring

/-- **The omitted taps.** With `θ_j = κ Σ_i w_i r_i^j`, `0 ≤ r_i ≤ r̄ < 1`, the taps beyond depth `L` sum to
`κ Σ_i w_i r_i^L/(1 − r_i) ≤ κ W̄ r̄^L/(1 − r̄) = ρ_L`. -/
theorem p1_tap_tail {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (κ rbar Wbar : ℝ) (L : ℕ) (hκ : 0 ≤ κ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hW : ∑ i ∈ s, w i ≤ Wbar) (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ rbar)
    (hrbar0 : 0 ≤ rbar) (hrbar1 : rbar < 1) :
    HasSum (fun j => κ * ∑ i ∈ s, w i * r i ^ (j + L)) (κ * ∑ i ∈ s, w i * r i ^ L / (1 - r i)) ∧
      κ * ∑ i ∈ s, w i * r i ^ L / (1 - r i) ≤ κ * Wbar * rbar ^ L / (1 - rbar) := by
  constructor
  · apply HasSum.mul_left
    apply hasSum_sum
    intro i hi
    obtain ⟨h0, h1⟩ := hr i hi
    have hg := (hasSum_geometric_of_lt_one h0 (by linarith : r i < 1)).mul_left (w i * r i ^ L)
    convert hg using 1
    · funext j
      rw [pow_add]
      ring
    · rw [div_eq_mul_inv]
  · have hpb : 0 < 1 - rbar := by linarith
    have hterm : ∀ i ∈ s, w i * r i ^ L / (1 - r i) ≤ w i * (rbar ^ L / (1 - rbar)) := by
      intro i hi
      obtain ⟨h0, h1⟩ := hr i hi
      have hpr : 0 < 1 - r i := by linarith
      have hn : w i * r i ^ L ≤ w i * rbar ^ L :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 L) (hw i hi)
      calc w i * r i ^ L / (1 - r i) ≤ w i * rbar ^ L / (1 - r i) := div_le_div_of_nonneg_right hn hpr.le
        _ ≤ w i * rbar ^ L / (1 - rbar) :=
            div_le_div_of_nonneg_left (mul_nonneg (hw i hi) (pow_nonneg hrbar0 L)) hpb (by linarith)
        _ = w i * (rbar ^ L / (1 - rbar)) := by ring
    have hq : 0 ≤ rbar ^ L / (1 - rbar) := div_nonneg (pow_nonneg hrbar0 L) hpb.le
    calc κ * ∑ i ∈ s, w i * r i ^ L / (1 - r i) ≤ κ * ∑ i ∈ s, w i * (rbar ^ L / (1 - rbar)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hκ
      _ = κ * ((∑ i ∈ s, w i) * (rbar ^ L / (1 - rbar))) := by rw [Finset.sum_mul]
      _ ≤ κ * (Wbar * (rbar ^ L / (1 - rbar))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW hq) hκ
      _ = κ * Wbar * rbar ^ L / (1 - rbar) := by ring

end CurrentMM
