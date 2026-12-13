import PublicationRevision89b

/-!
# Paper 1, Revision 89e: small feedback, without hypotheses on the interval or on the impact function

Main Theorem 5.1(iv) and Online Supplement Theorem S3.1(iv), the analytic part.

`CurrentMM.p1_inventory_small_feedback_uniform` assumes `D_min < 1 - δ` and bounds on `κ_-` and its first two
derivatives on `[1 - δ, 1 + δ]`. Neither is printed. Both are removed here: the expansion is made on a shorter interval
that depends on the dealer primitives and `δ` only, the bounds on it follow from compactness, and the supremum over the
shorter interval is at most the printed `ε`.

* `feedbackNorm`: the printed `ε = sup_{|D - 1| ≤ δ} (|S_M(D)| + |S_M'(D)|)`.
* `small_feedback_core`: the fixed point on the shorter interval, its uniqueness and the second-order errors.
* `small_feedback_solution`: the unique solution of the printed system in one neighbourhood of `(κ_-, 1)`, which is
  fixed before the population, with errors at most `C ε²`, and at most `C S_M(1) ε` for nonnegative weights.
* `schur_small_nonneg`, `schur_small_signed`: stability, with a threshold that does not depend on the population for
  nonnegative weights, and depends on the memory rates for weights of both signs. Rates may repeat.
* `norm_le_mass`: for fixed rates and nonnegative weights, `S_M(1) ≥ c ε`.
-/

open Set Filter Topology
open scoped BigOperators

namespace Paper1Revision89

open CurrentMM (p1_kappaMinus p1_kappaPlus p1_fragilityDisc p1_kappaMinusDeriv p1_kappaMinusSecondDeriv)

/-- `Λ₀ = (1 - ā)² - 4 A² σ_F² σ_ξ²`. -/
noncomputable def Lambda0 (E : Dealers) : ℝ := (1-E.ab)^2 - 4*E.A^2*E.sF^2*E.sX^2

/-- The low-impact root of the no-feedback benchmark, `κ_- = ((1 - ā) - √Λ₀)/(2 A σ_ξ²)`. -/
noncomputable def kappaLow (E : Dealers) : ℝ := ((1-E.ab) - Real.sqrt (Lambda0 E))/(2*E.A*E.sX^2)

/-- The high-impact root of the no-feedback benchmark, `κ_+ = ((1 - ā) + √Λ₀)/(2 A σ_ξ²)`. -/
noncomputable def kappaHigh (E : Dealers) : ℝ := ((1-E.ab) + Real.sqrt (Lambda0 E))/(2*E.A*E.sX^2)

/-- The printed first-order coefficient of the impact, `κ_-² (ā + 2 A κ_- σ_ξ²)/√Λ₀`. -/
noncomputable def impactSlope (E : Dealers) : ℝ :=
  (kappaLow E)^2*(E.ab+2*E.A*kappaLow E*E.sX^2)/Real.sqrt (Lambda0 E)

/-- The first two equations of the printed system, with `V` replaced by its formula. -/
def Solves (E : Dealers) {K : ℕ} (w r : Fin K → ℝ) (κ D : ℝ) : Prop :=
  D = 1-κ*∑ i, w i/(D-r i) ∧ κ*(D-E.ab) = E.A*(E.sF^2+κ^2*E.sX^2/D^2)*D

theorem kappaMinus_one (E : Dealers) : p1_kappaMinus E.A E.sF E.sX E.ab 1 = kappaLow E := by
  unfold p1_kappaMinus kappaLow p1_fragilityDisc Lambda0; rw [one_mul]

theorem disc_one (E : Dealers) : p1_fragilityDisc E.A E.sF E.sX E.ab 1 = Lambda0 E := rfl

/-! ### The impact function near one -/

theorem disc_pos {E : Dealers} {D : ℝ} (h : E.ab+2*E.A*E.sF*E.sX < D) : 0 < p1_fragilityDisc E.A E.sF E.sX E.ab D := by
  have h1 : 0 < 2*E.A*E.sF*E.sX := by have := E.A0; have := E.F0; have := E.X0; positivity
  exact (CurrentMM.p1_fragility_discriminant_pos_iff _ _ _ _ D E.A0 E.F0 E.X0 (by linarith)).mpr h

theorem lambda0_pos_iff (E : Dealers) : 0 < Lambda0 E ↔ E.ab+2*E.A*E.sF*E.sX < 1 := by
  rw [← disc_one]
  exact CurrentMM.p1_fragility_discriminant_pos_iff _ _ _ _ 1 E.A0 E.F0 E.X0 E.ab1

theorem secondDeriv_continuousOn {E : Dealers} {I : Set ℝ} (hI : ∀ D ∈ I, 0 < p1_fragilityDisc E.A E.sF E.sX E.ab D) :
    ContinuousOn (p1_kappaMinusSecondDeriv E.A E.sF E.sX E.ab) I := by
  have hs : ContinuousOn (fun D => Real.sqrt (p1_fragilityDisc E.A E.sF E.sX E.ab D)) I := by
    unfold p1_fragilityDisc; fun_prop
  unfold p1_kappaMinusSecondDeriv
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun D hD => ?_
  have h1 := Real.sqrt_pos.mpr (hI D hD)
  have := E.A0; have := E.X0
  positivity

/-- **Which root.** At `D` above `D_min`, a solution of the dealers' condition below the vertex of the quadratic is the
low-impact root `κ_-(D)`. -/
theorem kappa_of_below_vertex {E : Dealers} {κ D : ℝ} (hD : E.ab+2*E.A*E.sF*E.sX < D)
    (h : κ*(D-E.ab) = E.A*(E.sF^2+κ^2*E.sX^2/D^2)*D) (hv : κ < D*(D-E.ab)/(2*E.A*E.sX^2)) :
    κ = p1_kappaMinus E.A E.sF E.sX E.ab D := by
  have hA := E.A0; have hF := E.F0; have hX := E.X0; have ha := E.ab0
  have h2 : 0 < 2*E.A*E.sF*E.sX := by positivity
  have hD0 : 0 < D := by linarith
  have hd := disc_pos hD
  have hs := Real.sq_sqrt hd.le
  have hs0 := Real.sqrt_pos.mpr hd
  set s := Real.sqrt (p1_fragilityDisc E.A E.sF E.sX E.ab D) with hsd
  have hdisc : s^2 = (D-E.ab)^2 - 4*E.A^2*E.sF^2*E.sX^2 := hs
  have hq : E.A*E.sX^2*κ^2 - D*(D-E.ab)*κ + E.A*E.sF^2*D^2 = 0 := by
    field_simp at h
    nlinarith [h]
  have hfac : (2*E.A*E.sX^2*κ - D*(D-E.ab) - D*s)*(2*E.A*E.sX^2*κ - D*(D-E.ab) + D*s) = 0 := by
    linear_combination 4*E.A*E.sX^2*hq - D^2*hdisc
  rw [lt_div_iff₀ (by positivity)] at hv
  have h3 : 2*E.A*E.sX^2*κ - D*(D-E.ab) - D*s ≠ 0 := by
    have := mul_pos hD0 hs0
    intro h0; nlinarith
  have h4 := (mul_eq_zero.mp hfac).resolve_left h3
  unfold p1_kappaMinus
  rw [← hsd, eq_div_iff (by positivity)]
  linarith

/-- Above `D_min` the low-impact root is positive, solves the dealers' condition and lies below the vertex. -/
theorem kappaMinus_spec {E : Dealers} {D : ℝ} (hD : E.ab+2*E.A*E.sF*E.sX < D) :
    0 < p1_kappaMinus E.A E.sF E.sX E.ab D ∧
    p1_kappaMinus E.A E.sF E.sX E.ab D*(D-E.ab) =
      E.A*(E.sF^2+(p1_kappaMinus E.A E.sF E.sX E.ab D)^2*E.sX^2/D^2)*D ∧
    p1_kappaMinus E.A E.sF E.sX E.ab D < D*(D-E.ab)/(2*E.A*E.sX^2) := by
  have hA := E.A0; have hF := E.F0; have hX := E.X0; have ha := E.ab0
  have h2 : 0 < 2*E.A*E.sF*E.sX := by positivity
  have hD0 : 0 < D := by linarith
  have hd := disc_pos hD
  obtain ⟨h1, -, h3, -, -⟩ := CurrentMM.p1_fragility_quadratic_roots_ordered E.A E.sF E.sX E.ab D hA hF hX ha
    (by linarith) hd
  refine ⟨h1, ?_, ?_⟩
  · field_simp
    linear_combination -h3
  · unfold p1_kappaMinus
    refine div_lt_div_of_pos_right ?_ (by positivity)
    exact mul_lt_mul_of_pos_left (by have := Real.sqrt_pos.mpr hd; linarith) hD0

/-- **The expansion on a short interval.** The interval `[1 - δ', 1 + δ']`, the constants and the threshold depend on
the dealer primitives and `δ` only. `S` is any function with derivative `S'` and `|S| + |S'| ≤ e` on the interval. -/
theorem small_feedback_core (E : Dealers) (hΛ : 0 < Lambda0 E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ/2 ∧ E.ab+2*E.A*E.sF*E.sX < 1-δ' ∧ ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, 0 < C ∧ ∃ e₀ : ℝ, 0 < e₀ ∧
      (∀ D ∈ Icc (1-δ') (1+δ'), p1_kappaMinus E.A E.sF E.sX E.ab D ≤ M) ∧
      ∀ (S S' : ℝ → ℝ) (e : ℝ), 0 ≤ e → e ≤ e₀ → (∀ D ∈ Icc (1-δ') (1+δ'), HasDerivAt S (S' D) D) →
        (∀ D ∈ Icc (1-δ') (1+δ'), |S D| + |S' D| ≤ e) →
        ∃ D, |D-1| < δ' ∧ D = 1-p1_kappaMinus E.A E.sF E.sX E.ab D*S D ∧
          |D-(1-kappaLow E*S 1)| ≤ C*e^2 ∧
          |p1_kappaMinus E.A E.sF E.sX E.ab D-(kappaLow E+impactSlope E*S 1)| ≤ C*e^2 ∧
          ∀ D₂ ∈ Icc (1-δ') (1+δ'), D₂ = 1-p1_kappaMinus E.A E.sF E.sX E.ab D₂*S D₂ → D₂ = D := by
  have hA := E.A0; have hF := E.F0; have hX := E.X0; have ha := E.ab0
  have hmin := (lambda0_pos_iff E).mp hΛ
  set m := E.ab+2*E.A*E.sF*E.sX with hm
  let δ' := min (δ/2) ((1-m)/2)
  have hδ'0 : 0 < δ' := lt_min (by linarith) (by linarith)
  have hδ'1 : δ' ≤ δ/2 := min_le_left _ _
  have hδ'2 : m < 1-δ' := by have : δ' ≤ (1-m)/2 := min_le_right _ _; linarith
  have hd : ∀ D ∈ Icc (1-δ') (1+δ'), 0 < p1_fragilityDisc E.A E.sF E.sX E.ab D := fun D hD =>
    disc_pos (lt_of_lt_of_le hδ'2 hD.1)
  have hcomp : IsCompact (Icc (1-δ') (1+δ')) := isCompact_Icc
  have h0 : ContinuousOn (p1_kappaMinus E.A E.sF E.sX E.ab) (Icc (1-δ') (1+δ')) := fun D hD =>
    (CurrentMM.p1_hasDerivAt_kappaMinus _ _ _ _ D hA hX (hd D hD)).continuousAt.continuousWithinAt
  have h1 : ContinuousOn (p1_kappaMinusDeriv E.A E.sF E.sX E.ab) (Icc (1-δ') (1+δ')) := fun D hD =>
    (CurrentMM.p1_hasDerivAt_kappaMinusDeriv _ _ _ _ D hA hX (hd D hD)).continuousAt.continuousWithinAt
  obtain ⟨B0, hB0⟩ := hcomp.exists_bound_of_continuousOn h0
  obtain ⟨B1, hB1⟩ := hcomp.exists_bound_of_continuousOn h1
  obtain ⟨B2, hB2⟩ := hcomp.exists_bound_of_continuousOn (secondDeriv_continuousOn hd)
  let M := max (max B0 1) (max B1 B2)
  have hM1 : 1 ≤ M := (le_max_right B0 1).trans (le_max_left _ _)
  have hM0 : 0 < M := by linarith
  have hb0 : ∀ D ∈ Icc (1-δ') (1+δ'), |p1_kappaMinus E.A E.sF E.sX E.ab D| ≤ M := fun D hD =>
    (hB0 D hD).trans ((le_max_left B0 1).trans (le_max_left _ _))
  have hb1 : ∀ D ∈ Icc (1-δ') (1+δ'), |p1_kappaMinusDeriv E.A E.sF E.sX E.ab D| ≤ M := fun D hD =>
    (hB1 D hD).trans ((le_max_left B1 B2).trans (le_max_right _ _))
  have hb2 : ∀ D ∈ Icc (1-δ') (1+δ'), |p1_kappaMinusSecondDeriv E.A E.sF E.sX E.ab D| ≤ M := fun D hD =>
    (hB2 D hD).trans ((le_max_right B1 B2).trans (le_max_right _ _))
  let C := M*(M+M) + (M*M*(M+M)+M*M^2/2)
  have hC : 0 < C := by positivity
  let e₀ := min (δ'/(2*M)) (1/(4*M))
  have he₀ : 0 < e₀ := lt_min (by positivity) (by positivity)
  refine ⟨δ', hδ'0, hδ'1, hδ'2, M, hM0, C, hC, e₀, he₀, fun D hD => (le_abs_self _).trans (hb0 D hD), ?_⟩
  intro S S' e he0 he hS hSb
  have hm1 : M*e ≤ δ'/2 := by
    have h2 : e ≤ δ'/(2*M) := he.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h2; linarith
  have hm2 : (M+M)*e < 1 := by
    have h2 : e ≤ 1/(4*M) := he.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2; linarith
  obtain ⟨D, ⟨hDI, hDfix, hDe, hke⟩, -⟩ := CurrentMM.p1_inventory_small_feedback_uniform E.A E.sF E.sX E.ab δ' M M M e
    hA hF hX ha hδ'0 hδ'2 hb0 hb1 hb2 hM0 hM0.le hM0.le he0 (by linarith) hm2 S S' hS hSb
  rw [kappaMinus_one] at hDe hke
  rw [disc_one] at hke
  have hsq : 0 ≤ e^2 := sq_nonneg e
  have hC1 : M*(M+M) ≤ C := by have : 0 ≤ M*M*(M+M)+M*M^2/2 := by positivity
                               simp only [C]; linarith
  have hC2 : M*M*(M+M)+M*M^2/2 ≤ C := by have : 0 ≤ M*(M+M) := by positivity
                                         simp only [C]; linarith
  have hnear : ∀ D ∈ Icc (1-δ') (1+δ'), D = 1-p1_kappaMinus E.A E.sF E.sX E.ab D*S D → |D-1| ≤ M*e :=
    fun D hD h => by
      have h2 : D-1 = -(p1_kappaMinus E.A E.sF E.sX E.ab D*S D) := by linarith
      rw [h2, abs_neg, abs_mul]
      exact mul_le_mul (hb0 D hD) ((le_add_of_nonneg_right (abs_nonneg _)).trans (hSb D hD)) (abs_nonneg _) hM0.le
  refine ⟨D, by linarith [hnear D hDI hDfix], hDfix, hDe.trans (mul_le_mul_of_nonneg_right hC1 hsq), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (hke.trans (mul_le_mul_of_nonneg_right hC2 hsq))
    unfold impactSlope; rfl
  · intro D₂ hD₂ h₂
    let Φ : ℝ → ℝ := fun D => 1-p1_kappaMinus E.A E.sF E.sX E.ab D*S D
    have hΦd : ∀ D ∈ Icc (1-δ') (1+δ'), HasDerivAt Φ
        (-(p1_kappaMinusDeriv E.A E.sF E.sX E.ab D*S D+p1_kappaMinus E.A E.sF E.sX E.ab D*S' D)) D := fun D hD =>
      ((CurrentMM.p1_hasDerivAt_kappaMinus _ _ _ _ D hA hX (hd D hD)).fun_mul (hS D hD)).const_sub 1
    have hΦb : ∀ D ∈ Icc (1-δ') (1+δ'),
        ‖-(p1_kappaMinusDeriv E.A E.sF E.sX E.ab D*S D+p1_kappaMinus E.A E.sF E.sX E.ab D*S' D)‖ ≤ M*e := fun D hD => by
      rw [norm_neg, Real.norm_eq_abs]
      calc |p1_kappaMinusDeriv E.A E.sF E.sX E.ab D*S D+p1_kappaMinus E.A E.sF E.sX E.ab D*S' D|
          ≤ |p1_kappaMinusDeriv E.A E.sF E.sX E.ab D| *|S D|+|p1_kappaMinus E.A E.sF E.sX E.ab D| *|S' D| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ M*|S D|+M*|S' D| := add_le_add (mul_le_mul_of_nonneg_right (hb1 D hD) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hb0 D hD) (abs_nonneg _))
        _ = M*(|S D|+|S' D|) := by ring
        _ ≤ M*e := mul_le_mul_of_nonneg_left (hSb D hD) hM0.le
    have h3 := (convex_Icc (1-δ') (1+δ')).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hΦd z hz).hasDerivWithinAt) hΦb hDI hD₂
    have h4 : Φ D₂-Φ D = D₂-D := by simp only [Φ]; rw [← h₂, ← hDfix]
    rw [h4] at h3
    by_contra hne
    have h5 : 0 < ‖D₂-D‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith

/-! ### The printed size of the feedback -/

section Norm

variable {K : ℕ}

/-- The aggregate feedback transform `S_M(D) = ∑ w_i/(D - r_i)`. -/
noncomputable def SM (w r : Fin K → ℝ) (D : ℝ) : ℝ := ∑ i, w i/(D-r i)

/-- The printed `ε = sup_{|D - 1| ≤ δ} (|S_M(D)| + |S_M'(D)|)`. -/
noncomputable def feedbackNorm (w r : Fin K → ℝ) (δ : ℝ) : ℝ :=
  sSup ((fun D => |SM w r D|+|deriv (SM w r) D|) '' Icc (1-δ) (1+δ))

theorem SM_hasDerivAt (w r : Fin K → ℝ) {D : ℝ} (h : ∀ i, D ≠ r i) :
    HasDerivAt (SM w r) (-∑ i, w i/(D-r i)^2) D := by
  unfold SM
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h1 : HasDerivAt (fun x => x-r i) 1 D := (hasDerivAt_id D).sub_const (r i)
  have h2 := (hasDerivAt_const D (w i)).fun_div h1 (sub_ne_zero.mpr (h i))
  refine h2.congr_deriv ?_
  ring

theorem feedbackNorm_bddAbove (w r : Fin K → ℝ) {δ : ℝ} (hr : ∀ i, r i < 1-δ) :
    BddAbove ((fun D => |SM w r D|+|deriv (SM w r) D|) '' Icc (1-δ) (1+δ)) := by
  have hne : ∀ D ∈ Icc (1-δ) (1+δ), ∀ i, D ≠ r i := fun D hD i => by
    have := hr i; have := hD.1; intro h; linarith
  have h1 : ContinuousOn (fun D => |SM w r D|+|-∑ i, w i/(D-r i)^2|) (Icc (1-δ) (1+δ)) := by
    unfold SM
    refine ContinuousOn.add (ContinuousOn.abs (continuousOn_finsetSum _ fun i _ => ?_))
      (ContinuousOn.abs (ContinuousOn.neg (continuousOn_finsetSum _ fun i _ => ?_)))
    · exact continuousOn_const.div (by fun_prop) fun D hD => sub_ne_zero.mpr (hne D hD i)
    · exact continuousOn_const.div (by fun_prop) fun D hD => pow_ne_zero 2 (sub_ne_zero.mpr (hne D hD i))
  have h2 : (fun D => |SM w r D|+|deriv (SM w r) D|) '' Icc (1-δ) (1+δ) =
      (fun D => |SM w r D|+|-∑ i, w i/(D-r i)^2|) '' Icc (1-δ) (1+δ) :=
    Set.image_congr fun D hD => by rw [(SM_hasDerivAt w r (hne D hD)).deriv]
  rw [h2]
  exact (isCompact_Icc.image_of_continuousOn h1).bddAbove

theorem le_feedbackNorm (w r : Fin K → ℝ) {δ : ℝ} (hr : ∀ i, r i < 1-δ) {D : ℝ} (hD : D ∈ Icc (1-δ) (1+δ)) :
    |SM w r D|+|deriv (SM w r) D| ≤ feedbackNorm w r δ :=
  le_csSup (feedbackNorm_bddAbove w r hr) ⟨D, hD, rfl⟩

theorem feedbackNorm_nonneg (w r : Fin K → ℝ) {δ : ℝ} (hδ : 0 < δ) (hr : ∀ i, r i < 1-δ) : 0 ≤ feedbackNorm w r δ :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    (le_feedbackNorm w r hr (D := 1) ⟨by linarith, by linarith⟩)

theorem abs_SM_one_le (w r : Fin K → ℝ) {δ : ℝ} (hδ : 0 < δ) (hr : ∀ i, r i < 1-δ) :
    |SM w r 1| ≤ feedbackNorm w r δ :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans (le_feedbackNorm w r hr (D := 1) ⟨by linarith, by linarith⟩)

/-- **`S_M(1) ≥ c ε` for nonnegative weights.** The constant depends on the memory rates and `δ`, not on the weights. -/
theorem norm_le_mass (r : Fin K → ℝ) {δ : ℝ} (hδ : 0 < δ) (hr0 : ∀ i, 0 ≤ r i) (hr : ∀ i, r i < 1-δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Fin K → ℝ, (∀ i, 0 ≤ w i) → c*feedbackNorm w r δ ≤ SM w r 1 := by
  let B : ℝ := 1+∑ i, (1/(1-δ-r i)+1/(1-δ-r i)^2)
  have ht : ∀ i, 0 < 1-δ-r i := fun i => by have := hr i; linarith
  have hB : 0 < B := by
    have : 0 ≤ ∑ i, (1/(1-δ-r i)+1/(1-δ-r i)^2) := Finset.sum_nonneg fun i _ => by have := ht i; positivity
    simp only [B]; linarith
  refine ⟨1/B, by positivity, fun w hw => ?_⟩
  have hle : feedbackNorm w r δ ≤ B*SM w r 1 := by
    refine csSup_le ⟨_, 1, ⟨by linarith, by linarith⟩, rfl⟩ ?_
    rintro _ ⟨D, hD, rfl⟩
    have hDr : ∀ i, 1-δ-r i ≤ D-r i := fun i => by have := hD.1; linarith
    have hne : ∀ i, D ≠ r i := fun i h => by have := ht i; have := hDr i; rw [h] at this; linarith
    simp only
    rw [(SM_hasDerivAt w r hne).deriv, abs_neg]
    have h1 : 0 ≤ SM w r D := Finset.sum_nonneg fun i _ =>
      div_nonneg (hw i) ((ht i).le.trans (hDr i))
    have h2 : 0 ≤ ∑ i, w i/(D-r i)^2 := Finset.sum_nonneg fun i _ => div_nonneg (hw i) (sq_nonneg _)
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    unfold SM
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 : 1/(D-r i) ≤ 1/(1-δ-r i) := one_div_le_one_div_of_le (ht i) (hDr i)
    have h4 : 1/(D-r i)^2 ≤ 1/(1-δ-r i)^2 :=
      one_div_le_one_div_of_le (pow_pos (ht i) 2) (pow_le_pow_left₀ (ht i).le (hDr i) 2)
    have h5 : 1/(1-δ-r i)+1/(1-δ-r i)^2 ≤ B := by
      have := Finset.single_le_sum (f := fun i => 1/(1-δ-r i)+1/(1-δ-r i)^2)
        (fun j _ => by have := ht j; positivity) (Finset.mem_univ i)
      simp only [B]; linarith
    have h6 : 1 ≤ 1/(1-r i) := by
      rw [le_div_iff₀ (by have := ht i; linarith)]; have := hr0 i; linarith
    calc w i/(D-r i)+w i/(D-r i)^2 = w i*(1/(D-r i)+1/(D-r i)^2) := by ring
      _ ≤ w i*B := mul_le_mul_of_nonneg_left (by linarith) (hw i)
      _ ≤ w i*B*(1/(1-r i)) := le_mul_of_one_le_right (mul_nonneg (hw i) hB.le) h6
      _ = B*(w i/(1-r i)) := by ring
  rw [one_div, inv_mul_le_iff₀ hB]
  exact hle

end Norm

/-! ### The solution near the benchmark -/

/-- **The printed system has one solution near `(κ_-, 1)`.** The neighbourhood `U`, the constants and the threshold
depend on the dealer primitives and `δ` only. The errors of the printed expansions are at most `C ε²`; for nonnegative
weights they are also at most `C S_M(1) ε`. -/
theorem small_feedback_solution (E : Dealers) (hΛ : 0 < Lambda0 E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (kappaLow E, (1:ℝ)) ∈ U ∧ ∃ M : ℝ, 0 < M ∧ ∃ C : ℝ, 0 < C ∧ ∃ e₀ : ℝ, 0 < e₀ ∧
      ∀ {K : ℕ} (w r : Fin K → ℝ), (∀ i, r i < 1-δ) → feedbackNorm w r δ ≤ e₀ →
        ∃ κ D : ℝ, (κ, D) ∈ U ∧ Solves E w r κ D ∧ 0 < κ ∧ κ ≤ M ∧ |D-1| ≤ δ/2 ∧ E.ab < D ∧
          |D-(1-kappaLow E*SM w r 1)| ≤ C*(feedbackNorm w r δ)^2 ∧
          |κ-(kappaLow E+impactSlope E*SM w r 1)| ≤ C*(feedbackNorm w r δ)^2 ∧
          ((∀ i, 0 ≤ w i) → |D-(1-kappaLow E*SM w r 1)| ≤ C*(SM w r 1*feedbackNorm w r δ) ∧
            |κ-(kappaLow E+impactSlope E*SM w r 1)| ≤ C*(SM w r 1*feedbackNorm w r δ)) ∧
          ∀ κ' D' : ℝ, (κ', D') ∈ U → Solves E w r κ' D' → κ' = κ ∧ D' = D := by
  have hA := E.A0; have hF := E.F0; have hX := E.X0; have ha := E.ab0
  obtain ⟨δ', hδ'0, hδ'1, hmin, M, hM, C, hC, e₀, he₀, hκM, hcore⟩ := small_feedback_core E hΛ hδ
  have h2pos : 0 < 2*E.A*E.sF*E.sX := by positivity
  let U : Set (ℝ × ℝ) := {p | |p.2-1| < δ' ∧ p.1 < p.2*(p.2-E.ab)/(2*E.A*E.sX^2)}
  let L : ℝ := 2+4/δ'
  have hL : 0 < L := by positivity
  have hL1 : 1 ≤ L := by have : 0 < 4/δ' := by positivity
                         simp only [L]; linarith
  refine ⟨U, ?_, ⟨by simpa using hδ'0, ?_⟩, M, hM, C*L^2, by positivity, e₀/L, by positivity, ?_⟩
  · have h1 : Continuous fun p : ℝ × ℝ => |p.2-1| := by fun_prop
    have h2 : Continuous fun p : ℝ × ℝ => p.2*(p.2-E.ab)/(2*E.A*E.sX^2) := by fun_prop
    exact (isOpen_lt h1 continuous_const).inter (isOpen_lt continuous_fst h2)
  · have h := (kappaMinus_spec (E := E) (D := 1) (by linarith)).2.2
    rw [kappaMinus_one] at h
    exact h
  intro K w r hr hε
  set ε := feedbackNorm w r δ with hεd
  have hε0 : 0 ≤ ε := feedbackNorm_nonneg w r hδ hr
  have hsub : ∀ D ∈ Icc (1-δ') (1+δ'), D ∈ Icc (1-δ) (1+δ) := fun D hD =>
    ⟨by have := hD.1; linarith, by have := hD.2; linarith⟩
  have hne : ∀ D ∈ Icc (1-δ') (1+δ'), ∀ i, D ≠ r i := fun D hD i h => by
    have := hr i; have := (hsub D hD).1; linarith
  have hder : ∀ D ∈ Icc (1-δ') (1+δ'), HasDerivAt (SM w r) (deriv (SM w r) D) D := fun D hD =>
    (SM_hasDerivAt w r (hne D hD)).differentiableAt.hasDerivAt
  have hbd : ∀ D ∈ Icc (1-δ') (1+δ'), |SM w r D|+|deriv (SM w r) D| ≤ ε := fun D hD =>
    le_feedbackNorm w r hr (hsub D hD)
  have hεe : ε*L ≤ e₀ := by rwa [le_div_iff₀ hL] at hε
  have hε1 : ε ≤ e₀ := (le_mul_of_one_le_right hε0 hL1).trans hεe
  obtain ⟨D, hD1, hDfix, hDe, hke, huniq⟩ := hcore (SM w r) (deriv (SM w r)) ε hε0 hε1 hder hbd
  have hDI : D ∈ Icc (1-δ') (1+δ') := by
    have := abs_lt.mp hD1; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hDm : E.ab+2*E.A*E.sF*E.sX < D := lt_of_lt_of_le hmin hDI.1
  obtain ⟨hk0, hkf, hkv⟩ := kappaMinus_spec hDm
  have hCL : C ≤ C*L^2 := le_mul_of_one_le_right hC.le (one_le_pow₀ hL1)
  refine ⟨p1_kappaMinus E.A E.sF E.sX E.ab D, D, ⟨hD1, hkv⟩, ⟨hDfix, hkf⟩, hk0, hκM D hDI, by linarith, by linarith,
    hDe.trans (mul_le_mul_of_nonneg_right hCL (sq_nonneg ε)), hke.trans (mul_le_mul_of_nonneg_right hCL (sq_nonneg ε)),
    fun hw => ?_, ?_⟩
  · -- with nonnegative weights the feedback on the short interval is bounded by `S_M(1)`
    have hS0 : 0 ≤ SM w r 1 := Finset.sum_nonneg fun i _ => div_nonneg (hw i) (by have := hr i; linarith)
    have hSε : SM w r 1 ≤ ε := (le_abs_self _).trans (abs_SM_one_le w r hδ hr)
    have hbd' : ∀ D ∈ Icc (1-δ') (1+δ'), |SM w r D|+|deriv (SM w r) D| ≤ SM w r 1*L := fun D hD => by
      have hgap : ∀ i, (1-r i)/2 ≤ D-r i ∧ δ' ≤ D-r i := fun i => by
        have := hr i; have := hD.1; constructor <;> linarith
      have hp : ∀ i, 0 < 1-r i := fun i => by have := hr i; linarith
      rw [(SM_hasDerivAt w r (hne D hD)).deriv, abs_neg]
      have h1 : 0 ≤ SM w r D := Finset.sum_nonneg fun i _ => div_nonneg (hw i) (hδ'0.le.trans (hgap i).2)
      have h2 : 0 ≤ ∑ i, w i/(D-r i)^2 := Finset.sum_nonneg fun i _ => div_nonneg (hw i) (sq_nonneg _)
      rw [abs_of_nonneg h1, abs_of_nonneg h2]
      unfold SM
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have hDr : 0 < D-r i := lt_of_lt_of_le hδ'0 (hgap i).2
      have h3 : 1/(D-r i) ≤ 2/(1-r i) := by
        rw [div_le_div_iff₀ hDr (hp i)]; linarith [(hgap i).1]
      have h4 : 1/(D-r i)^2 ≤ 2/(1-r i)*(1/δ') := by
        calc 1/(D-r i)^2 = 1/(D-r i)*(1/(D-r i)) := by rw [sq, one_div_mul_one_div]
          _ ≤ 2/(1-r i)*(1/δ') := mul_le_mul h3 (one_div_le_one_div_of_le hδ'0 (hgap i).2) (by positivity)
              (by have := hp i; positivity)
      have h5 : 0 ≤ 1/(1-r i)*(1/δ') := by have := hp i; positivity
      calc w i/(D-r i)+w i/(D-r i)^2 = w i*(1/(D-r i)+1/(D-r i)^2) := by ring
        _ ≤ w i*(2/(1-r i)+2/(1-r i)*(1/δ')) := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (hw i)
        _ ≤ w i*(1/(1-r i)*L) := by
            refine mul_le_mul_of_nonneg_left ?_ (hw i)
            have e1 : 1/(1-r i)*L = 2/(1-r i)+4*(1/(1-r i)*(1/δ')) := by simp only [L]; ring
            have e2 : 2/(1-r i)*(1/δ') = 2*(1/(1-r i)*(1/δ')) := by ring
            rw [e1, e2]; linarith
        _ = w i/(1-r i)*L := by ring
    obtain ⟨D₂, hD21, hD2fix, hD2e, hk2e, -⟩ := hcore (SM w r) (deriv (SM w r)) (SM w r 1*L) (by positivity)
      ((mul_le_mul_of_nonneg_right hSε hL.le).trans hεe) hder hbd'
    have hD2I : D₂ ∈ Icc (1-δ') (1+δ') := by
      have := abs_lt.mp hD21; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hDD := huniq D₂ hD2I hD2fix
    rw [hDD] at hD2e hk2e
    have hfin : C*(SM w r 1*L)^2 ≤ C*L^2*(SM w r 1*ε) := by
      have h1 : C*(SM w r 1*L)^2 = C*L^2*(SM w r 1*SM w r 1) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSε hS0) (by positivity)
    exact ⟨hD2e.trans hfin, hk2e.trans hfin⟩
  · rintro κ' D' ⟨hU1, hU2⟩ ⟨hs1, hs2⟩
    have hDI' : D' ∈ Icc (1-δ') (1+δ') := by
      have := abs_lt.mp hU1; exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hκ' := kappa_of_below_vertex (lt_of_lt_of_le hmin hDI'.1) hs2 hU2
    have hDD := huniq D' hDI' (by rw [← hκ']; exact hs1)
    subst hDD
    exact ⟨hκ', rfl⟩

/-! ### Stability -/

section Stability

variable {K : ℕ}

/-- **Stability for nonnegative weights, with a threshold that does not depend on the population.** -/
theorem schur_small_nonneg {E : Dealers} {w r : Fin K → ℝ} {κ D δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M)
    (hw : ∀ i, 0 ≤ w i) (hr0 : ∀ i, 0 ≤ r i) (hr : ∀ i, r i < 1-δ) (hκ : 0 < κ) (hκM : κ ≤ M) (hD1 : |D-1| ≤ δ/2)
    (hab : E.ab < D) (hs : D = 1-κ*∑ i, w i/(D-r i)) (hε : M*feedbackNorm w r δ < δ) : SchurStable κ D E.ab w r := by
  have hDl := (abs_le.mp hD1).1
  have hDu := (abs_le.mp hD1).2
  have hgap : ∀ i, 0 < D-r i := fun i => by have := hr i; linarith
  have hg : ∀ i, 0 ≤ w i/(D-r i) := fun i => div_nonneg (hw i) (hgap i).le
  have h1 : ∑ i, |w i/(D-r i)|/(1-r i) ≤ SM w r D/δ := by
    unfold SM
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_of_nonneg (hg i)]
    exact div_le_div_of_nonneg_left (hg i) hδ (by have := hr i; linarith)
  have h2 : SM w r D ≤ feedbackNorm w r δ := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans
    (le_feedbackNorm w r hr (D := D) ⟨by linarith, by linarith⟩))
  have h3 : 0 ≤ ∑ i, |w i/(D-r i)|/(1-r i) := Finset.sum_nonneg fun i _ =>
    div_nonneg (abs_nonneg _) (by have := hr i; linarith)
  refine Paper1Revision59.inventory_schur_stable_of_abs κ D E.ab w r hκ E.ab0 hab E.ab1 hr0
    (fun i => by have := hr i; linarith) (fun i => by have := hgap i; intro h; rw [h] at this; linarith) hs ?_
  calc κ*∑ i, |w i/(D-r i)|/(1-r i) ≤ M*(feedbackNorm w r δ/δ) :=
        mul_le_mul hκM (h1.trans (div_le_div_of_nonneg_right h2 hδ.le)) h3 hM.le
    _ = M*feedbackNorm w r δ/δ := by ring
    _ < 1 := by rw [div_lt_one hδ]; exact hε

/-- Groups with one rate merged: distinct rates, the same merged measure. -/
theorem merge_rates (r : Fin K → ℝ) : ∃ (N : ℕ) (ρ : Fin N → ℝ), Function.Injective ρ ∧ (∀ k, ∃ i, ρ k = r i) ∧
    ∀ w : Fin K → ℝ, ∃ W : Fin N → ℝ, SameMeasure W ρ w r := by
  classical
  set R : Finset ℝ := Finset.univ.image r with hR
  let ρ : Fin R.card → ℝ := fun k => (R.equivFin.symm k : ℝ)
  have hρ : Function.Injective ρ := Subtype.val_injective.comp R.equivFin.symm.injective
  refine ⟨R.card, ρ, hρ, fun k => ?_, fun w => ⟨fun k => CurrentMM.mergedWeight Finset.univ r w (ρ k), fun y => ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (R.equivFin.symm k).2
    exact ⟨i, hi.symm⟩
  · by_cases hy : y ∈ R
    · have hk : ρ (R.equivFin ⟨y, hy⟩) = y := by simp [ρ]
      have hf : Finset.univ.filter (fun k => ρ k = y) = {R.equivFin ⟨y, hy⟩} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => hρ (h.trans hk.symm), fun h => by rw [h, hk]⟩
      unfold CurrentMM.mergedWeight
      rw [hf, Finset.sum_singleton, hk]
    · have h1 : Finset.univ.filter (fun k => ρ k = y) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun k _ h => hy (h ▸ (R.equivFin.symm k).2)
      have h2 : Finset.univ.filter (fun i => r i = y) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ h => hy (h ▸ Finset.mem_image_of_mem r (Finset.mem_univ i))
      unfold CurrentMM.mergedWeight
      rw [h1, h2]; simp

/-- **Stability for weights of both signs, with a threshold that depends on the memory rates.** The rates may repeat:
`ε` bounds the merged weights, and stability depends on the population only through them. -/
theorem schur_small_signed (r : Fin K → ℝ) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hr0 : ∀ i, 0 ≤ r i)
    (hr : ∀ i, r i < 1-δ) : ∃ e₁ : ℝ, 0 < e₁ ∧ ∀ {E : Dealers} (w : Fin K → ℝ) (κ D : ℝ), 0 < κ → κ ≤ M →
      |D-1| ≤ δ/2 → E.ab < D → D = 1-κ*∑ i, w i/(D-r i) → feedbackNorm w r δ ≤ e₁ → SchurStable κ D E.ab w r := by
  obtain ⟨N, ρ, hρ, hρr, hmerge⟩ := merge_rates r
  have hρ0 : ∀ k, 0 ≤ ρ k := fun k => by obtain ⟨i, hi⟩ := hρr k; rw [hi]; exact hr0 i
  have hρ1 : ∀ k, ρ k < 1-δ := fun k => by obtain ⟨i, hi⟩ := hρr k; rw [hi]; exact hr i
  obtain ⟨e₁, he₁, h⟩ := Paper1Revision61.inventory_schur_stable_small_signed ρ δ M hδ hM hρ hρ0 hρ1
  refine ⟨e₁, he₁, fun {E} w κ D hκ hκM hD1 hab hs hε => ?_⟩
  obtain ⟨W, hW⟩ := hmerge w
  have hD0 : 0 < D := E.ab0.trans_lt hab
  have hS : SchurStable κ D E.ab W ρ := h W κ D E.ab hκ hκM hD1 E.ab0 hab E.ab1 (by rw [hW.stieltjes]; exact hs)
    fun D' hD' => by
      have h1 : Paper1Revision61.SM W ρ D' = SM w r D' := hW.stieltjes D'
      rw [h1]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((le_feedbackNorm w r hr hD').trans hε)
  have habs {n : ℕ} {s : Fin n → ℝ} (h0 : ∀ i, 0 ≤ s i) (h1 : ∀ i, s i < 1-δ) : ∀ i, |s i| < 1 := fun i => by
    rw [abs_of_nonneg (h0 i)]; have := h1 i; linarith
  exact schur_of_sameMeasure hκ.ne' hD0.ne' (habs hρ0 hρ1) (habs hr0 hr) hW hS

end Stability

end Paper1Revision89
