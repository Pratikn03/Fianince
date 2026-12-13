import PublicationRevision95c1
import PublicationRevision41b
import PublicationRevision86b
import PublicationRevision91e

/-!
# Paper 1, revision 95c, part 4: Corollary S8.5 (`cor:posthaltflip`)

Part (i): a halt at fixed `(a, κ)` lowers the budget by `κ q_i` and keeps Schur stability. The dealer capacity `A*` of
a population is defined as the supremum of the risk aversions `A` at which a linear equilibrium exists on the
admissible interval; below it one exists and above it none does. For one group at memory `0.7` with weight `0.02`,
`A*` lies in `[0.25465, 0.25475]`. Part (ii): the opposite outcomes of the halt in a moment-matched pair and the
number of reset records.
-/

namespace Paper1Revision95C

open Set Filter Topology MeasureTheory ProbabilityTheory CurrentMM Paper1Revision41
open scoped NNReal ENNReal

/-! ### The halt at fixed persistence and impact -/

/-- **Corollary S8.5(i), the halt at fixed `(a, κ)`.** Removing group `i` lowers the budget by `κ q_i`; if
`κ q_i > S - s̄` the budget falls below `s̄`, and the loop is Schur stable before and after. -/
theorem supp_S8_5_i_halt {K : ℕ} (a κ sbar : ℝ) (q η : Fin K → ℝ) (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hq : ∀ i, 0 ≤ q i)
    (hη : ∀ i, η i ∈ Ioc (0:ℝ) 1) (hS : econBudget a κ q < 1) (i : Fin K) (hi : econBudget a κ q-sbar < κ*q i) :
    econBudget a κ (Function.update q i 0) = econBudget a κ q-κ*q i ∧
    econBudget a κ (Function.update q i 0) < sbar ∧
    (∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ cohortTransC a κ q η z = ζ • z) → ‖ζ‖ < 1) ∧
    (∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ cohortTransC a κ (Function.update q i 0) η z = ζ • z) → ‖ζ‖ < 1) := by
  have hne : Nonempty (Fin K) := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_min η
  have hst (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k) (hpS : econBudget a κ p < 1) (ζ : ℂ)
      (hz : ∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ cohortTransC a κ p η z = ζ • z) : ‖ζ‖ < 1 := by
    have := Paper1Revision91.positive_margin a κ (econBudget a κ p) (η j) p η ha hκ hp (hη j).1 (hη j).2
      (fun k => ⟨hj k, (hη k).2⟩) le_rfl hpS ζ hz
    have h1 : 0 < η j*(1-econBudget a κ p) := mul_pos (hη j).1 (by linarith)
    linarith
  have e : econBudget a κ (Function.update q i 0) = econBudget a κ q-κ*q i := by
    unfold econBudget
    rw [Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.sum_sdiff (Finset.subset_univ {i}) (f := q)]
    simp; ring
  have h0 : 0 ≤ κ*q i := mul_nonneg hκ (hq i)
  refine ⟨e, by rw [e]; linarith, hst q hq hS, hst _ (fun k => ?_) (by rw [e]; linarith)⟩
  rcases eq_or_ne k i with rfl | h
  · simp
  · rw [Function.update_of_ne h]; exact hq k

/-! ### The dealer capacity of a population -/

/-- A linear equilibrium exists on the admissible interval at risk aversion `A`. -/
def Supports {K : ℕ} (sF sXi abar : ℝ) (w r : Fin K → ℝ) (A : ℝ) : Prop :=
  ∃ κ D V : ℝ, D ∈ Adm A sF sXi abar r ∧ D = 1-κ*∑ i, w i/(D-r i) ∧ κ*(D-abar) = A*V*D ∧ V = sF^2+κ^2*sXi^2/D^2

/-- The existence threshold `A*` of a population: the supremum of the risk aversions that support an equilibrium. -/
noncomputable def capacity {K : ℕ} (sF sXi abar : ℝ) (w r : Fin K → ℝ) : ℝ :=
  sSup {A | 0 < A ∧ Supports sF sXi abar w r A}

section Capacity

variable {K : ℕ} {sF sXi abar : ℝ} {w r : Fin K → ℝ}

/-- If at some `D₀` in the admissible range the impact that clears the cohort equation is at least what dealers with
risk aversion `A` ask for, an equilibrium exists at some `D ∈ [D₀, 1]`. -/
theorem supports_of (hK : 0 < K) (hF : 0 < sF) (hX : 0 < sXi) (ha : 0 ≤ abar) (hw : ∀ i, 0 < w i) {A D₀ : ℝ}
    (hA : 0 < A) (hD1 : D₀ ≤ 1) (hr : ∀ i, r i < D₀) (hm : abar+2*A*sF*sXi < D₀)
    (hh : A*(D₀^2*sF^2+((1-D₀)/∑ i, w i/(D₀-r i))^2*sXi^2) ≤ (1-D₀)/(∑ i, w i/(D₀-r i))*(D₀-abar)*D₀) :
    Supports sF sXi abar w r A := by
  have hSp (D : ℝ) (hD : D ∈ Icc D₀ 1) : 0 < ∑ i, w i/(D-r i) :=
    Paper1Revision66.SM_pos hK w r D hw fun i => (hr i).trans_le hD.1
  have hSc : ContinuousOn (fun D => ∑ i, w i/(D-r i)) (Icc D₀ 1) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.div (by fun_prop) fun D hD =>
      (sub_pos.mpr ((hr i).trans_le hD.1)).ne'
  have hkc : ContinuousOn (fun D => (1-D)/∑ i, w i/(D-r i)) (Icc D₀ 1) :=
    ContinuousOn.div (by fun_prop) hSc fun D hD => (hSp D hD).ne'
  have hc : ContinuousOn (fun D => A*(D^2*sF^2+((1-D)/∑ i, w i/(D-r i))^2*sXi^2)-
      (1-D)/(∑ i, w i/(D-r i))*(D-abar)*D) (Icc D₀ 1) := by fun_prop
  obtain ⟨D, hD, h0⟩ := intermediate_value_Icc hD1 hc (show (0:ℝ) ∈ Icc _ _ from
    ⟨by linarith, by simp only [sub_self, zero_div, zero_mul, sub_zero]; positivity⟩)
  simp only at h0
  have hS := hSp D hD
  have hD0 : 0 < D := by
    have : 0 < 2*A*sF*sXi := by positivity
    linarith [hD.1]
  set k := (1-D)/∑ i, w i/(D-r i) with hk
  refine ⟨k, D, _, ⟨max_lt (hm.trans_le hD.1) ?_, hD.2⟩, by rw [hk, div_mul_cancel₀ _ hS.ne']; ring, ?_, rfl⟩
  · have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := r)
    rw [← hj]; exact (hr j).trans_le hD.1
  · have e : A*(sF^2+k^2*sXi^2/D^2)*D = A*(D^2*sF^2+k^2*sXi^2)/D := by field_simp
    rw [e, eq_div_iff hD0.ne']; linarith

theorem supports_data (hA : 0 < sF ∧ 0 < sXi) (ha : 0 ≤ abar) {A : ℝ} (hA0 : 0 < A) {κ D V : ℝ}
    (hD : D ∈ Adm A sF sXi abar r) (h2 : κ*(D-abar) = A*V*D) (h3 : V = sF^2+κ^2*sXi^2/D^2) :
    (∀ i, r i < D) ∧ abar+2*A*sF*sXi < D ∧ 0 < D ∧ 0 < κ ∧ A*(D^2*sF^2+κ^2*sXi^2) = κ*(D-abar)*D := by
  have h4 := hA.1
  have h5 := hA.2
  have hr (i : Fin K) : r i < D := ((le_ciSup (Set.finite_range r).bddAbove i).trans (le_max_right _ _)).trans_lt hD.1
  have hm : abar+2*A*sF*sXi < D := (le_max_left _ _).trans_lt hD.1
  have hp : 0 < 2*A*sF*sXi := by positivity
  have hD0 : 0 < D := by linarith
  have hκ : 0 < κ := by
    have : 0 < κ*(D-abar) := by rw [h2, h3]; positivity
    exact pos_of_mul_pos_left this (by linarith)
  refine ⟨hr, hm, hD0, hκ, ?_⟩
  rw [h3] at h2
  have e : A*(sF^2+κ^2*sXi^2/D^2)*D = A*(D^2*sF^2+κ^2*sXi^2)/D := by field_simp
  rw [e, eq_div_iff hD0.ne'] at h2
  linarith

/-- Fewer risk-averse dealers support what more risk-averse ones do. -/
theorem supports_down (hK : 0 < K) (hF : 0 < sF) (hX : 0 < sXi) (ha : 0 ≤ abar) (hw : ∀ i, 0 < w i) {A A' : ℝ}
    (hA' : 0 < A') (hle : A' ≤ A) (h : Supports sF sXi abar w r A) : Supports sF sXi abar w r A' := by
  obtain ⟨κ, D, V, hD, h1, h2, h3⟩ := h
  obtain ⟨hr, hm, hD0, hκ, he⟩ := supports_data ⟨hF, hX⟩ ha (hA'.trans_le hle) hD h2 h3
  have hS := Paper1Revision66.SM_pos hK w r D hw hr
  have hk : (1-D)/(∑ i, w i/(D-r i)) = κ := by rw [div_eq_iff hS.ne']; linarith
  have hm' : 2*A'*sF*sXi ≤ 2*A*sF*sXi := by gcongr
  refine supports_of hK hF hX ha hw hA' hD.2 hr (by linarith) ?_
  rw [hk, ← he]
  gcongr

theorem supports_bdd (hF : 0 < sF) (hX : 0 < sXi) (ha : 0 ≤ abar) {A : ℝ} (hA : 0 < A)
    (h : Supports sF sXi abar w r A) : A ≤ (1-abar)/(2*sF*sXi) := by
  obtain ⟨κ, D, V, hD, h1, h2, h3⟩ := h
  obtain ⟨hr, hm, hD0, hκ, he⟩ := supports_data ⟨hF, hX⟩ ha hA hD h2 h3
  rw [le_div_iff₀ (by positivity)]
  linarith [hD.2]

/-- **Corollary S8.5(i), dealer capacity.** Every population with positive weights and memory rates in `[0, 1)` has a
positive finite threshold `A*`: for `0 < A < A*` a linear equilibrium exists on the admissible interval, and for `A >
A*` none does. So a halt after which `A` exceeds the `A*` of the remaining population leaves no linear equilibrium
there. -/
theorem supp_S8_5_i_capacity (hK : 0 < K) (hF : 0 < sF) (hX : 0 < sXi) (ha : 0 ≤ abar) (ha1 : abar < 1)
    (hw : ∀ i, 0 < w i) (hr1 : ∀ i, r i < 1) :
    0 < capacity sF sXi abar w r ∧ capacity sF sXi abar w r ≤ (1-abar)/(2*sF*sXi) ∧
    (∀ A, 0 < A → A < capacity sF sXi abar w r → Supports sF sXi abar w r A) ∧
    (∀ A, capacity sF sXi abar w r < A → ¬ Supports sF sXi abar w r A) := by
  have hne : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_max r
  set D₀ := (max abar (r j)+1)/2 with hD
  have hmx : max abar (r j) < 1 := max_lt ha1 (hr1 j)
  have d1 : D₀ < 1 := by linarith
  have d2 : abar < D₀ := by linarith [le_max_left abar (r j)]
  have d3 (i : Fin K) : r i < D₀ := by linarith [hj i, le_max_right abar (r j)]
  have hS := Paper1Revision66.SM_pos hK w r D₀ hw d3
  set k := (1-D₀)/∑ i, w i/(D₀-r i) with hk
  have hk0 : 0 < k := div_pos (by linarith) hS
  have hD0 : 0 < D₀ := by linarith
  set h0 := k*(D₀-abar)*D₀/(D₀^2*sF^2+k^2*sXi^2) with hh
  have hh0 : 0 < h0 := div_pos (mul_pos (mul_pos hk0 (by linarith)) hD0) (by positivity)
  set A₀ := min h0 ((D₀-abar)/(4*sF*sXi)) with hA
  have hA0 : 0 < A₀ := lt_min hh0 (div_pos (by linarith) (by positivity))
  have hsup : Supports sF sXi abar w r A₀ := by
    refine supports_of hK hF hX ha hw hA0 d1.le d3 ?_ ?_
    · have h1 : A₀ ≤ (D₀-abar)/(4*sF*sXi) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    · have h1 : A₀ ≤ h0 := min_le_left _ _
      rw [hh, le_div_iff₀ (by positivity)] at h1
      exact h1
  have hB : BddAbove {A | 0 < A ∧ Supports sF sXi abar w r A} :=
    ⟨_, fun A hA => supports_bdd hF hX ha hA.1 hA.2⟩
  refine ⟨hA0.trans_le (le_csSup hB ⟨hA0, hsup⟩), csSup_le ⟨A₀, hA0, hsup⟩ fun A hA => supports_bdd hF hX ha hA.1 hA.2,
    fun A h1 h2 => ?_, fun A h1 h2 => ?_⟩
  · have hnes : {A | 0 < A ∧ Supports sF sXi abar w r A}.Nonempty := ⟨A₀, hA0, hsup⟩
    obtain ⟨A', hA', hlt⟩ := exists_lt_of_lt_csSup hnes h2
    exact supports_down hK hF hX ha hw h1 hlt.le hA'.2
  · have hpos : 0 < A := (hA0.trans_le (le_csSup hB ⟨hA0, hsup⟩)).trans h1
    exact absurd (le_csSup hB ⟨hpos, h2⟩) (not_le.mpr h1)

end Capacity

/-! ### The printed numbers: one group at memory `0.7` with weight `0.02`, `σ_F = 1`, `σ_ξ = 1/2`, `ā = 0.6` -/

theorem one_group_none {A : ℝ} (hA : 25475/100000 ≤ A) :
    ¬ Supports 1 (1/2) (6/10) (fun _ : Fin 1 => 2/100) (fun _ => 7/10) A := by
  rintro ⟨κ, D, V, hD, h1, h2, h3⟩
  have hA0 : 0 < A := by linarith
  obtain ⟨hr, hm, hD0, hκ, he⟩ := supports_data (sF := 1) (sXi := 1/2) (abar := 6/10) ⟨one_pos, by norm_num⟩
    (by norm_num) hA0 hD h2 h3
  have hr0 := hr 0
  have hd : D-7/10 ≠ 0 := (sub_pos.mpr hr0).ne'
  have hk : κ = 50*(1-D)*(D-7/10) := by
    simp only [Fin.sum_univ_one] at h1
    have h5 : κ*(2/100/(D-7/10)) = 1-D := by linarith
    rw [← mul_div_assoc, div_eq_iff hd] at h5
    linarith
  have h4 : 25475/100000*(D^2*1^2+κ^2*(1/2)^2) ≤ A*(D^2*1^2+κ^2*(1/2)^2) :=
    mul_le_mul_of_nonneg_right hA (by positivity)
  rw [he, hk] at h4
  nlinarith [sq_nonneg (D-901/1000), sq_nonneg ((D-901/1000)*(D-901/1000+97672/418438)),
    sq_nonneg (D-901/1000-1/100000)]

/-- **Corollary S8.5(i), the printed numbers.** At `σ_F² = 1`, `σ_ξ² = 1/4`, `ā = 0.6`, one group at memory `0.7` with
weight `0.02` has `0.25465 ≤ A* ≤ 0.25475`, which rounds to the printed `0.2547`, and `A = 0.26` supports no linear
equilibrium on the admissible interval. With a second group of the same kind and dealers with `A = 0.1` an equilibrium
exists, so a halt of that group that raises `A` to `0.26` removes it. -/
theorem supp_S8_5_i_numbers :
    capacity 1 (1/2) (6/10) (fun _ : Fin 1 => 2/100) (fun _ => 7/10) ∈ Icc (25465/100000:ℝ) (25475/100000) ∧
    ¬ Supports 1 (1/2) (6/10) (fun _ : Fin 1 => 2/100) (fun _ => 7/10) (26/100) ∧
    Supports 1 (1/2) (6/10) (fun _ : Fin 2 => 2/100) (fun _ => 7/10) (1/10) := by
  have hlow : Supports 1 (1/2) (6/10) (fun _ : Fin 1 => 2/100) (fun _ => 7/10) (25465/100000) := by
    refine supports_of one_pos one_pos (by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num)
      (D₀ := 901/1000) (by norm_num) (fun _ => by norm_num) (by norm_num) ?_
    simp only [Fin.sum_univ_one]; norm_num
  refine ⟨⟨le_csSup ⟨_, fun A hA => supports_bdd one_pos (by norm_num) (by norm_num) hA.1 hA.2⟩ ⟨by norm_num, hlow⟩,
    csSup_le ⟨_, by norm_num, hlow⟩ fun A hA => ?_⟩, one_group_none (by norm_num), ?_⟩
  · by_contra h
    exact one_group_none (not_le.mp h).le hA.2
  · refine supports_of two_pos one_pos (by norm_num) (by norm_num) (fun _ => by norm_num) (by norm_num)
      (D₀ := 9/10) (by norm_num) (fun _ => by norm_num) (by norm_num) ?_
    simp only [Fin.sum_univ_two]; norm_num

/-! ### The targeted miss -/

/-- **Corollary S8.5(ii).** Two `K`-group economies with the same `(a, κ, W)`, memory rates `r_c + Δs` and `r_c + Δs'`
and weights `Wω`, `Wω'` whose moments agree below `2K - 1`. If the budget of the first is below `s̄ + κ q_max` and the
budget of the second is above `s̄ + κ q'_max`, halting the largest group brings the first below the ceiling and leaves
the second above it, and telling them apart with both errors at most `1/4` takes `N ≥ c σ² Δ^{-(4K-2)}` reset records,
with `c` free of `Δ`, of the horizon and of the pair. -/
theorem supp_S8_5_ii {K : ℕ} (hK : 2 ≤ K) (a κ rc Δ W μ s sbar : ℝ) (ha : 0 ≤ a) (hκ : 0 < κ) (hW : 0 < W) (hμ : 0 < μ)
    (hrc : 0 ≤ rc) (hΔ : 0 < Δ) (hwin : rc+Δ ≤ 1-μ) (hs : a+κ*(W/μ) ≤ s) (hs1 : s < 1)
    (ω sn ω' sn' : Fin K → ℝ) (hω : ∀ i, 0 ≤ ω i) (hω' : ∀ i, 0 ≤ ω' i) (hm : ∑ i, ω i = 1) (hm' : ∑ i, ω' i = 1)
    (hsn : ∀ i, |sn i| ≤ 1) (hsn' : ∀ i, |sn' i| ≤ 1)
    (hmom : ∀ j < 2*K-1, ∑ i, ω i*sn i^j = ∑ i, ω' i*sn' i^j) (hne : (Finset.univ : Finset (Fin K)).Nonempty) :
    let q := fun i => W*ω i/(1-(rc+Δ*sn i))
    let q' := fun i => W*ω' i/(1-(rc+Δ*sn' i))
    econBudget a κ q < min 1 (sbar+κ*Finset.univ.sup' hne q) → sbar+κ*Finset.univ.sup' hne q' < econBudget a κ q' →
    econBudget a κ q-κ*Finset.univ.sup' hne q < sbar ∧ sbar < econBudget a κ q'-κ*Finset.univ.sup' hne q' ∧
    ∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ B : Set (ObservationRecord (N*T)), MeasurableSet B →
      (gaussianRecordLaw (N*T) (p1RepeatedMean N T (actualCohortImpulse a κ q fun i => 1-(rc+Δ*sn i))) v).real B ≤ 1/4 →
      (gaussianRecordLaw (N*T) (p1RepeatedMean N T (actualCohortImpulse a κ q' fun i => 1-(rc+Δ*sn' i))) v).real Bᶜ
        ≤ 1/4 →
      (v:ℝ)*(μ^(4*K)*(1-s)^4/(16*κ^4*W^2))/Δ^(4*K-2) ≤ N := by
  intro q q' h1 h2
  refine ⟨by linarith [h1.trans_le (min_le_right _ _)], by linarith, fun N T v hv B hB e0 e1 => ?_⟩
  have hd (t : Fin K → ℝ) (ht : ∀ i, |t i| ≤ 1) (i : Fin K) : 1-(rc+Δ*t i) ≠ 0 := by
    have := (abs_le.mp (ht i)).2
    have h3 : Δ*t i ≤ Δ*1 := mul_le_mul_of_nonneg_left this hΔ.le
    intro h; linarith
  have h := reset_matched_count (2*K-1) a κ rc Δ W μ s hκ hW hμ hrc hΔ hwin (by rw [abs_of_nonneg ha]; exact hs) hs1 q
    (fun i => 1-(rc+Δ*sn i)) q' (fun i => 1-(rc+Δ*sn' i)) ω sn ω' sn' (fun i => by ring) (fun i => by ring)
    (fun i => div_mul_cancel₀ _ (hd sn hsn i)) (fun i => div_mul_cancel₀ _ (hd sn' hsn' i)) hω hω' hm hm' hsn hsn' hmom
    N T v hv B hB e0 e1
  have e2 : 2*(2*K-1+1) = 4*K := by omega
  have e3 : 2*(2*K-1) = 4*K-2 := by omega
  rw [e2, e3] at h
  refine le_trans (le_of_eq ?_) h
  ring

end Paper1Revision95C
