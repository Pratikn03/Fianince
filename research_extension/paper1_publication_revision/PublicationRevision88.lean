import PublicationRevision88b

/-!
# Paper 1, Revision 88: identification in equilibrium and the low-impact branch

Main Theorem 5.3 (`n:thm_eqreduced`), Online Supplement Theorem S3.2 (`thm:eqreduced`) and the identification part of
Theorem S4.3 (`thm:minphase`), for finitely many groups. Weights have any sign unless a statement says otherwise.

* `low_impact_iff`, `high_impact_iff`, `dealer_fold_iff`: which root of the dealers' quadratic a solution is.
* `main_5_3_i`, `main_5_3_ii`, `main_5_3_iii`, `main_5_3_iii_principal`, `main_5_3_iv_uniform`,
  `main_5_3_iv`.
* `supp_S3_2_i`, `supp_S3_2_ii`, `supp_S3_2_iii`, `supp_S3_2_iv_realization`, `supp_S3_2_iv_branch`.
* `supp_S4_3_i`, `supp_S4_3_ii`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision88

open Paper1Revision27 Paper1Revision31 Paper1Revision33 Paper1Revision82 Paper1Revision84
open Paper1Revision38 (causalInverse causalInverse_zero)
open CurrentMM (mergedWeight p1KappaMinus p1Fcut p1SM)

/-- The low-impact root `κ_-(D)` in the standard deviations `σ_F`, `σ_ξ`. -/
noncomputable def kappaLow (a A sF sX D : ℝ) : ℝ := p1KappaMinus a A (sF^2) (sX^2) D

/-- The high-impact root `κ_+(D)`. -/
noncomputable def kappaHigh (a A sF sX D : ℝ) : ℝ :=
  D*((D-a)+Real.sqrt ((D-a)^2-4*A^2*sF^2*sX^2))/(2*A*sX^2)

/-- Admissible dealer primitives: carry share in `[0, 1)`, positive risk aversion and standard deviations. -/
structure Primitives (a A sF sX : ℝ) : Prop where
  a0 : 0 ≤ a
  a1 : a < 1
  A0 : 0 < A
  F0 : 0 < sF
  X0 : 0 < sX

/-- A stationary linear equilibrium in the sense of Main Theorem 5.1(i): `(κ, D, V)` solves the system and the state
dynamics are Schur stable. Nothing is assumed on the signs of the weights or on the size of `D`. -/
structure InventoryEq (a A sF sX κ D V : ℝ) {K : ℕ} (w r : Fin K → ℝ) : Prop where
  D_ne : D ≠ 0
  pole : ∀ i, D ≠ r i
  cohort : D = 1-κ*finiteStieltjes Finset.univ w r D
  dealer : κ*(D-a) = A*V*D
  variance : V = sF^2+κ^2*sX^2/D^2
  stable : SchurStable κ D a w r

namespace InventoryEq

variable {a A sF sX κ D V : ℝ} {K : ℕ} {w r : Fin K → ℝ}

theorem root (h : InventoryEq a A sF sX κ D V w r) : D-1+κ*finiteStieltjes Finset.univ w r D = 0 := by
  linarith [h.cohort]

theorem V_pos (hp : Primitives a A sF sX) (h : InventoryEq a A sF sX κ D V w r) : 0 < V := by
  rw [h.variance]; have := hp.F0; positivity

theorem κ_pos (hp : Primitives a A sF sX) (h : InventoryEq a A sF sX κ D V w r) (hD : a < D) : 0 < κ := by
  have h1 : 0 < κ*(D-a) := by
    rw [h.dealer]; exact mul_pos (mul_pos hp.A0 (h.V_pos hp)) (hp.a0.trans_lt hD)
  exact pos_of_mul_pos_left h1 (sub_pos.mpr hD).le

theorem causalPair (h : InventoryEq a A sF sX κ D V w r) (hκ : κ ≠ 0) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) :
    CausalPair (populationTap Finset.univ w r D a κ) (causalInverse (populationTap Finset.univ w r D a κ)) :=
  causalPair_of_schur hκ h.D_ne (fun i => sub_ne_zero.mpr (h.pole i)) h.root
    (fun i => by rw [abs_of_nonneg (hr0 i)]; exact hr1 i) h.stable

end InventoryEq

/-! ### The branch of the dealers' quadratic -/

section Branch

variable {a A sF sX κ D : ℝ}

/-- At a solution of the dealers' condition the discriminant is a square. -/
theorem dealer_disc (hp : Primitives a A sF sX) (hD : a < D) (hκ : 0 < κ)
    (h : κ*(D-a) = A*(sF^2+κ^2*sX^2/D^2)*D) :
    Real.sqrt ((D-a)^2-4*A^2*sF^2*sX^2) = A*|sF^2*D^2-κ^2*sX^2|/(κ*D) := by
  have hD0 : 0 < D := hp.a0.trans_lt hD
  have hA := hp.A0
  have h1 : D-a = A*(sF^2*D^2+κ^2*sX^2)/(κ*D) := by
    rw [eq_div_iff (by positivity)]
    field_simp at h
    linear_combination h
  have h2 : (D-a)^2-4*A^2*sF^2*sX^2 = (A*|sF^2*D^2-κ^2*sX^2|/(κ*D))^2 := by
    rw [h1, div_pow, div_pow, mul_pow A |_|, sq_abs]
    field_simp
    ring
  rw [h2, Real.sqrt_sq (by positivity)]

/-- The two roots at a solution `κ`: `κ` and `(σ_F D/σ_ξ)²/κ`. -/
theorem dealer_roots (hp : Primitives a A sF sX) (hD : a < D) (hκ : 0 < κ)
    (h : κ*(D-a) = A*(sF^2+κ^2*sX^2/D^2)*D) :
    (κ*sX ≤ sF*D → kappaLow a A sF sX D = κ ∧ kappaHigh a A sF sX D = sF^2*D^2/(κ*sX^2)) ∧
    (sF*D ≤ κ*sX → kappaHigh a A sF sX D = κ ∧ kappaLow a A sF sX D = sF^2*D^2/(κ*sX^2)) := by
  have hD0 : 0 < D := hp.a0.trans_lt hD
  have hA := hp.A0
  have hX := hp.X0
  have hF := hp.F0
  have h1 : D-a = A*(sF^2*D^2+κ^2*sX^2)/(κ*D) := by
    rw [eq_div_iff (by positivity)]
    field_simp at h
    linear_combination h
  have hs := dealer_disc hp hD hκ h
  unfold kappaLow p1KappaMinus kappaHigh
  rw [hs]
  constructor <;> intro hle
  · have h2 : κ^2*sX^2 ≤ sF^2*D^2 := by
      rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hle 2
    rw [abs_of_nonneg (by linarith), h1]
    constructor <;> field_simp <;> ring
  · have h2 : sF^2*D^2 ≤ κ^2*sX^2 := by
      rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hle 2
    rw [abs_of_nonpos (by linarith), h1]
    constructor <;> field_simp <;> ring

/-- **A solution of the dealers' condition is the strictly smaller root exactly when `κ/D · σ_ξ < σ_F`.** -/
theorem low_impact_iff (hp : Primitives a A sF sX) (hD : a < D) (hκ : 0 < κ)
    (h : κ*(D-a) = A*(sF^2+κ^2*sX^2/D^2)*D) :
    κ/D*sX < sF ↔ κ = kappaLow a A sF sX D ∧ κ < kappaHigh a A sF sX D := by
  have hD0 : 0 < D := hp.a0.trans_lt hD
  have hX := hp.X0
  have hF := hp.F0
  obtain ⟨h1, h2⟩ := dealer_roots hp hD hκ h
  have e : κ/D*sX < sF ↔ κ*sX < sF*D := by rw [div_mul_eq_mul_div, div_lt_iff₀ hD0]
  rw [e]
  constructor
  · intro hlt
    obtain ⟨h3, h4⟩ := h1 hlt.le
    refine ⟨h3.symm, ?_⟩
    rw [h4, lt_div_iff₀ (by positivity)]
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ κ*sX) hlt]
  · rintro ⟨-, h5⟩
    by_contra hcon
    exact absurd (h2 (not_lt.mp hcon)).1 h5.ne'

/-- With the volatility ordering reversed the same solution is the strictly larger root. -/
theorem high_impact_iff (hp : Primitives a A sF sX) (hD : a < D) (hκ : 0 < κ)
    (h : κ*(D-a) = A*(sF^2+κ^2*sX^2/D^2)*D) :
    sF < κ/D*sX ↔ κ = kappaHigh a A sF sX D ∧ kappaLow a A sF sX D < κ := by
  have hD0 : 0 < D := hp.a0.trans_lt hD
  have hX := hp.X0
  have hF := hp.F0
  obtain ⟨h1, h2⟩ := dealer_roots hp hD hκ h
  have e : sF < κ/D*sX ↔ sF*D < κ*sX := by rw [div_mul_eq_mul_div, lt_div_iff₀ hD0]
  rw [e]
  constructor
  · intro hlt
    obtain ⟨h3, h4⟩ := h2 hlt.le
    refine ⟨h3.symm, ?_⟩
    rw [h4, div_lt_iff₀ (by positivity)]
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ sF*D) hlt]
  · rintro ⟨-, h5⟩
    by_contra hcon
    exact absurd (h1 (not_lt.mp hcon)).1 h5.ne

/-- With equality the two roots coincide. -/
theorem dealer_fold_iff (hp : Primitives a A sF sX) (hD : a < D) (hκ : 0 < κ)
    (h : κ*(D-a) = A*(sF^2+κ^2*sX^2/D^2)*D) :
    κ/D*sX = sF ↔ κ = kappaLow a A sF sX D ∧ κ = kappaHigh a A sF sX D := by
  have h1 := low_impact_iff hp hD hκ h
  have h2 := high_impact_iff hp hD hκ h
  obtain ⟨h3, h4⟩ := dealer_roots hp hD hκ h
  have hD0 : 0 < D := hp.a0.trans_lt hD
  have e : κ/D*sX = sF ↔ κ*sX = sF*D := by rw [div_mul_eq_mul_div, div_eq_iff hD0.ne']
  constructor
  · intro he
    have := e.mp he
    exact ⟨(h3 this.le).1.symm, (h4 this.ge).1.symm⟩
  · rintro ⟨h5, h6⟩
    rcases lt_trichotomy (κ/D*sX) sF with h7 | h7 | h7
    · exact absurd h6 (h1.mp h7).2.ne
    · exact h7
    · exact absurd h5 (h2.mp h7).2.ne'

end Branch

theorem InventoryEq.feedback {a A sF sX κ D V : ℝ} {K : ℕ} {w r : Fin K → ℝ}
    (h : InventoryEq a A sF sX κ D V w r) : κ*∑ i, w i/(D-r i) = 1-D := by
  have h1 := h.cohort
  unfold finiteStieltjes at h1
  linarith

/-! ### Main Theorem 5.3(i)-(ii) and Supplement Theorem S3.2(i)-(ii) -/

/-- The budget (3) of a closed loop with persistence `a`, impact `κ`, weights `w` and memory rates `r`. -/
noncomputable def loopBudget {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) : ℝ := a+κ*∑ i, w i/(1-r i)

/-- **Main Theorem 5.3(i).** Along every path of an equilibrium (any initial state, any shocks) whose groups follow
the filters `y_{i,t} = (1-η_i) y_{i,t-1} + η_i x_t` and submit `q_i y_{i,t-1}`, the pricing error follows the closed
loop (1) with persistence `ā/D`, impact `κ/D`, the same adaptation rates, and intensities `q̃_i` with
`q̃_i η_i = w_i (D-ā)/(D-r_i)`, `w_i = q_i η_i`. The budget of that loop is the displayed `S*`. -/
theorem main_5_3_i {a A sF sX κ D V : ℝ} {K : ℕ} {q η : Fin K → ℝ} (hη : ∀ i, η i ≠ 0)
    (hE : InventoryEq a A sF sX κ D V (fun i => q i*η i) (fun i => 1-η i))
    {ξ H x : ℕ → ℝ} {y : Fin K → ℕ → ℝ}
    (hy : ∀ i t, y i (t+1) = (1-η i)*y i t+η i*x (t+1))
    (hH : ∀ t, H (t+1) = a*H t-(∑ i, q i*y i t+ξ (t+1)))
    (hx : ∀ t, x t = -κ*H t+κ*∑ i, q i*y i t/(D-(1-η i))) :
    let wt := effectiveMass (fun i => q i*η i) (fun i => 1-η i) D a
    (∀ t, x (t+1) = a/D*x t+κ/D*(∑ i, wt i/η i*y i t)+κ/D*ξ (t+1)) ∧
    (∀ i, wt i = q i*η i*(D-a)/(D-(1-η i))) ∧
    loopBudget (a/D) (κ/D) wt (fun i => 1-η i) = a/D+κ/D*∑ i, wt i/(1-(1-η i)) := by
  intro wt
  refine ⟨fun t => ?_, fun i => rfl, rfl⟩
  have hD := hE.D_ne
  have hDr (i : Fin K) : D-(1-η i) ≠ 0 := sub_ne_zero.mpr (hE.pole i)
  have hS : κ*∑ i, q i*η i/(D-(1-η i)) = 1-D := hE.feedback
  have h1 := CurrentMM.p1_eq_reduced_form a κ D (H t) (ξ (t+1)) (x t) (x (t+1)) (fun i => 1-η i)
    (fun i => κ/(D-(1-η i))) (fun i => q i*y i t) hD hDr (fun i => div_mul_cancel₀ _ (hDr i))
    (by rw [hx t, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring)
    (by
      have h2 := hx (t+1)
      have h3 : κ*∑ i, q i*y i (t+1)/(D-(1-η i)) =
          (∑ i, κ/(D-(1-η i))*(1-η i)*(q i*y i t))+x (t+1)*(κ*∑ i, q i*η i/(D-(1-η i))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hy i t]; ring
      rw [h3, hS, hH t] at h2
      linear_combination h2)
  rw [h1, mul_add, add_assoc, add_comm (κ/D*ξ (t+1)), ← add_assoc, ← add_assoc]
  congr 3
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hη i; have := hDr i
  simp only [wt, effectiveMass]
  field_simp

/-- **Supplement Theorem S3.2(i).** The reduced form in the flows, path by path; the transfer function from flow to
price (the generating function of the response to a unit flow shock at rest, with `x = 1/z`, is `κ* z ∏(z-r_i)` over
the denominator of (7) at the effective parameters); and stability of the equilibrium is stability of the loop. -/
theorem supp_S3_2_i {a A sF sX κ D V : ℝ} {K : ℕ} {w r : Fin K → ℝ}
    (hE : InventoryEq a A sF sX κ D V w r) (hκ : κ ≠ 0) (hDa : D ≠ a) (hr1 : ∀ i, r i ≠ 1) :
    (∀ {ξ H x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}, (∀ i t, u i (t+1) = r i*u i t+w i*x t) →
      (∀ t, H (t+1) = a*H t-(∑ i, u i (t+1)+ξ (t+1))) →
      (∀ t, x t = -κ*H t+κ*∑ i, u i (t+1)/(D-r i)) →
      ∀ t, x (t+1) = a/D*x t+κ/D*(ξ (t+1)+∑ i, (D-a)/(D-r i)*u i (t+1)) ∧
        ∀ i, (D-a)/(D-r i)*u i (t+1) = r i*((D-a)/(D-r i)*u i t)+effectiveMass w r D a i*x t) ∧
    (∀ n, statePrice κ D r (shockState κ D a w r n) =
      ((CurrentMM.actualCohortImpulse (a/D) (κ/D) (fun i => effectiveMass w r D a i/(1-r i)) (fun i => 1-r i) n
        : ℝ):ℂ)) ∧
    PowerSeries.mk (fun n => κ/D*causalInverse (populationTap Finset.univ w r D a κ) n) *
        ((CurrentMM.tfBottomRev (a/D) (κ/D) (effectiveMass w r D a) r : Polynomial ℝ) : PowerSeries ℝ) =
      ((CurrentMM.tfTopRev (κ/D) r : Polynomial ℝ) : PowerSeries ℝ) ∧
    (SchurStable κ D a w r ↔ ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧
      loopTransC (a/D) (κ/D) (effectiveMass w r D a) r z = ζ • z) → ‖ζ‖ < 1) := by
  have hD := hE.D_ne
  have hDr (i : Fin K) : D-r i ≠ 0 := sub_ne_zero.mpr (hE.pole i)
  have hS : κ*∑ i, w i/(D-r i) = 1-D := hE.feedback
  have h1r (i : Fin K) : 1-r i ≠ 0 := sub_ne_zero.mpr (hr1 i).symm
  set Q : Fin K → ℝ := fun i => effectiveMass w r D a i/(1-r i) with hQ
  have hresp (n : ℕ) : κ/D*causalInverse (populationTap Finset.univ w r D a κ) n =
      CurrentMM.actualCohortImpulse (a/D) (κ/D) Q (fun i => 1-r i) n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => rw [causalInverse_zero, mul_one, CurrentMM.p1_impulse_zero]
      | succ n =>
        rw [causalInverse_step, CurrentMM.p1_impulse_closed_loop_recursion, ← ih n (by omega), Finset.mul_sum,
          Finset.mul_sum]
        have h2 : a/D*(κ/D*causalInverse (populationTap Finset.univ w r D a κ) n) =
            ∑ k ∈ Finset.range (n+1), (if k = 0 then a/D else 0)*
              (κ/D*causalInverse (populationTap Finset.univ w r D a κ) (n-k)) := by
          rw [Finset.sum_range_succ']; simp
        rw [h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← ih (n-k) (by omega)]
        have h3 : CurrentMM.cohortKernel Q (fun i => 1-r i) k = ∑ i, effectiveMass w r D a i*r i^k := by
          unfold CurrentMM.cohortKernel
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hQ]; simp only
          rw [div_mul_cancel₀ _ (h1r i)]; ring
        rw [h3]; unfold populationTap; ring
  refine ⟨fun {ξ H x u} hu hH hx t => ⟨?_, fun i => ?_⟩, fun n => ?_, ?_, ?_⟩
  · refine CurrentMM.p1_eq_reduced_form a κ D (H t) (ξ (t+1)) (x t) (x (t+1)) r
      (fun i => κ/(D-r i)) (fun i => u i (t+1)) hD hDr (fun i => div_mul_cancel₀ _ (hDr i))
      (by rw [hx t, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring) ?_
    have h2 := hx (t+1)
    have h3 : κ*∑ i, u i (t+1+1)/(D-r i) =
        (∑ i, κ/(D-r i)*r i*u i (t+1))+x (t+1)*(κ*∑ i, w i/(D-r i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hu i (t+1)]; ring
    rw [h3, hS, hH t] at h2
    linear_combination h2
  · rw [hu i t]; unfold effectiveMass; ring
  · rw [shock_response hD hDr hE.root n, hresp n]
  · simp_rw [hresp]
    have h := CurrentMM.p1_impulse_generating (a/D) (κ/D) Q (fun i => 1-r i)
    have e1 : (fun i => Q i*(1-r i)) = effectiveMass w r D a := by
      funext i; simp only [hQ]; exact div_mul_cancel₀ _ (h1r i)
    have e2 : (fun i => 1-(1-r i)) = r := by funext i; ring
    rw [e1, e2] at h
    exact h
  · exact schurStable_iff_loop hκ hD hDa hDr hE.root

open Polynomial in
/-- **Supplement Theorem S3.2(ii)**, for nonzero weights of any sign: the zeros of the transfer function from flow
shocks to the pricing error are `0` and the memory rates, none cancels against the denominator, and all lie in the
open unit disk. -/
theorem supp_S3_2_ii {a A sF sX κ D V : ℝ} {K : ℕ} {w r : Fin K → ℝ}
    (hE : InventoryEq a A sF sX κ D V w r) (ha : 0 < a) (hκ : κ ≠ 0) (hDa : D ≠ a)
    (hinj : Function.Injective r) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hw : ∀ i, w i ≠ 0) :
    (∀ z : ℂ, ((CurrentMM.tfTop (κ/D) r).map (algebraMap ℝ ℂ)).eval z = 0 ↔ z = 0 ∨ ∃ i, z = (r i:ℂ)) ∧
    (∀ z : ℂ, ((CurrentMM.tfTop (κ/D) r).map (algebraMap ℝ ℂ)).eval z = 0 →
      ((CurrentMM.tfBottom (a/D) (κ/D) (effectiveMass w r D a) r).map (algebraMap ℝ ℂ)).eval z ≠ 0) ∧
    (∀ z : ℂ, ((CurrentMM.tfTop (κ/D) r).map (algebraMap ℝ ℂ)).eval z = 0 → ‖z‖ < 1) :=
  CurrentMM.p1_thm_minphase_zeros (a/D) (κ/D) (effectiveMass w r D a) r (div_ne_zero ha.ne' hE.D_ne)
    (div_ne_zero hκ hE.D_ne) hinj hr0 hr1
    (fun i => div_ne_zero (mul_ne_zero (hw i) (sub_ne_zero.mpr hDa)) (sub_ne_zero.mpr (hE.pole i)))

open Polynomial in
/-- **Main Theorem 5.3(ii).** -/
theorem main_5_3_ii {a A sF sX κ D V : ℝ} (hp : Primitives a A sF sX) {K : ℕ} {w r : Fin K → ℝ}
    (hE : InventoryEq a A sF sX κ D V w r) (ha : 0 < a) (hDa : a < D) (_hDr : ∀ i, r i < D)
    (hinj : Function.Injective r) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hw : ∀ i, 0 < w i) :
    (∀ z : ℂ, ((CurrentMM.tfTop (κ/D) r).map (algebraMap ℝ ℂ)).eval z = 0 ↔ z = 0 ∨ ∃ i, z = (r i:ℂ)) ∧
    (∀ z : ℂ, ((CurrentMM.tfTop (κ/D) r).map (algebraMap ℝ ℂ)).eval z = 0 →
      ((CurrentMM.tfBottom (a/D) (κ/D) (effectiveMass w r D a) r).map (algebraMap ℝ ℂ)).eval z ≠ 0) :=
  have h := supp_S3_2_ii hE ha (hE.κ_pos hp hDa).ne' hDa.ne' hinj hr0 hr1 (fun i => (hw i).ne')
  ⟨h.1, h.2.1⟩

/-! ### Main Theorem 5.3(iii): what the law of the pricing-error record identifies -/

/-- The first autoregressive coefficient of the reduced form is `1 + ā - D`. -/
theorem InventoryEq.phi_zero {a A sF sX κ D V : ℝ} {K : ℕ} {w r : Fin K → ℝ}
    (h : InventoryEq a A sF sX κ D V w r) : populationTap Finset.univ w r D a κ 0 = 1+a-D := by
  have hS := h.feedback
  have hD := h.D_ne
  unfold populationTap effectiveMass
  simp only [ite_true, pow_zero, mul_one]
  have : κ/D*∑ i, w i*(D-a)/(D-r i) = (D-a)/D*(κ*∑ i, w i/(D-r i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, hS]
  field_simp; ring

/-- A bound below one on finitely many memory rates in `[0, 1)`. -/
theorem rates_bound {K : ℕ} (r : Fin K → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) :
    ∃ b < 1, ∀ i ∈ (Finset.univ : Finset (Fin K)), r i ∈ Icc 0 b := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; exact ⟨0, one_pos, fun i => i.elim0⟩
  · have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    refine ⟨Finset.univ.sup' hne r, ?_, fun i hi => ⟨hr0 i, Finset.le_sup' r hi⟩⟩
    rw [Finset.sup'_lt_iff]; exact fun i _ => hr1 i

/-- The autoregressive form of the pricing error, `x_t = κ* ξ_t + ∑_j φ_j x_{t-1-j}`, as an identity in `L²`; the
series converges in `L²` because the coefficients are absolutely summable. -/
theorem autoregressive_form {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a A sF sX κ D V : ℝ} {K : ℕ} {w r : Fin K → ℝ} (hE : InventoryEq a A sF sX κ D V w r)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ} {v : ℝ≥0}
    (hx : StationaryPath P Finset.univ w r a κ D ξ H x u) (hξ : GaussianShocks P ξ v) (t : ℤ) :
    (hx.memx t).toLp (x t) = (κ/D) • (shock_memLp hξ.law t).toLp (ξ t) +
      ∑' j : ℕ, populationTap Finset.univ w r D a κ j • (hx.memx (t-1-(j:ℤ))).toLp (x (t-1-(j:ℤ))) := by
  obtain ⟨b, hb1, hr⟩ := rates_bound r hr0 hr1
  obtain ⟨U, hL, C, hC, hU⟩ := hx.toEqPath (shock_memLp hξ.law)
  have hu (i : Fin K) (hi : i ∈ Finset.univ) (t : ℤ) : U i (t+1) = ∑' j : ℕ,
      (w i*r i^j) • (hx.memx (t-(j:ℤ))).toLp (x (t-(j:ℤ))) :=
    bounded_flow_unique (r i) (w i) C C (by
      rw [abs_of_nonneg (hr i hi).1]; exact (hr i hi).2.trans_lt hb1) (U i) _ (hU i hi) hC (hL.flow i hi) t
  have hred := hL.reduced hE.root hE.D_ne (fun i _ => sub_ne_zero.mpr (hE.pole i)) (t-1)
  rw [← feedback_taps Finset.univ w r a κ D b C hb1 hr (fun t => (hx.memx t).toLp (x t)) hC U hu (t-1)]
  simp only [sub_add_cancel] at hred ⊢
  rw [hred]; abel

/-- The law of a record of a Schur-stable equilibrium, weights of any sign. -/
theorem InventoryEq.record_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a A sF sX κ D V : ℝ} {K : ℕ} {w r : Fin K → ℝ} (hE : InventoryEq a A sF sX κ D V w r) (hκ : κ ≠ 0)
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ} {v : ℝ≥0}
    (hx : StationaryPath P Finset.univ w r a κ D ξ H x u) (hξ : GaussianShocks P ξ v) (n : ℕ) (offset : ℤ) :
    P.map (errorRecord x n offset) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n
      (innovationCovariance (causalInverse (populationTap Finset.univ w r D a κ)) ((κ/D)^2*v))) := by
  obtain ⟨b, hb1, hr⟩ := rates_bound r hr0 hr1
  exact record_law_of_causalPair hx hξ hE.root hE.D_ne (fun i _ => sub_ne_zero.mpr (hE.pole i)) hb1 hr
    (hE.causalPair hκ hr0 hr1) n offset

/-- Equal Gaussian laws of all records have equal covariance sequences. -/
theorem covariance_of_record_laws {ψ ψ' : ℕ → ℝ} {σ σ' : ℝ} (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (hψ : Summable (fun j => ‖ψ j‖)) (hψ' : Summable (fun j => ‖ψ' j‖))
    (h : ∀ n : ℕ, multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
        (covarianceSection n (innovationCovariance ψ σ)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (covarianceSection n (innovationCovariance ψ' σ'))) (k : ℤ) :
    innovationCovariance ψ σ k = innovationCovariance ψ' σ' k := by
  have hnat (m : ℕ) : innovationCovariance ψ σ (m:ℤ) = innovationCovariance ψ' σ' (m:ℤ) := by
    have h1 := congrArg (fun μ => cov[fun x : EuclideanSpace ℝ (Fin (m+1)) => x (Fin.last m), fun x => x 0; μ])
      (h (m+1))
    simp only at h1
    rw [covariance_eval_multivariateGaussian (section_posSemidef ψ σ hσ hψ _),
      covariance_eval_multivariateGaussian (section_posSemidef ψ' σ' hσ' hψ' _)] at h1
    simpa [covarianceSection] using h1
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · exact hnat m
  · rw [innovation_covariance_even ψ σ hψ, innovation_covariance_even ψ' σ' hψ', hnat]

/-- The autoregressive coefficients depend on the population only through the merged measure. -/
theorem populationTap_of_merged {K K' : ℕ} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} (D a κ : ℝ)
    (h : ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) :
    populationTap Finset.univ w r D a κ = populationTap Finset.univ w' r' D a κ := by
  funext j
  have h1 := CurrentMM.p1_weighted_sum_eq_of_mergedWeight_eq Finset.univ Finset.univ r w r' w'
    (fun ρ => (D-a)/(D-ρ)*ρ^j) h
  unfold populationTap effectiveMass
  congr 2
  convert h1 using 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-- **The effective merged measure is in one-to-one correspondence with the primitive one** among populations with
memory rates below a given `D` (first sentence of Main Theorem 5.3(iii)); the factor `(D-ā)/(D-r)` is positive. -/
theorem effective_measure_iff {K K' : ℕ} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} {D a : ℝ} (hDa : a < D)
    (hr : ∀ i, r i < D) (hr' : ∀ i, r' i < D) :
    (∀ i, 0 < (D-a)/(D-r i)) ∧
    ((∀ ρ, mergedWeight Finset.univ r (effectiveMass w r D a) ρ =
        mergedWeight Finset.univ r' (effectiveMass w' r' D a) ρ) ↔
      ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) := by
  have hpos := sub_pos.mpr hDa
  have key {n : ℕ} (v s : Fin n → ℝ) (ρ : ℝ) :
      mergedWeight Finset.univ s (effectiveMass v s D a) ρ = (D-a)/(D-ρ)*mergedWeight Finset.univ s v ρ := by
    unfold mergedWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (Finset.mem_filter.mp hi).2]; unfold effectiveMass; ring
  have hempty {n : ℕ} (v s : Fin n → ℝ) (hs : ∀ i, s i < D) (ρ : ℝ) (hρ : D ≤ ρ) :
      mergedWeight Finset.univ s v ρ = 0 := by
    unfold mergedWeight
    rw [Finset.filter_eq_empty_iff.mpr fun i _ (h : s i = ρ) =>
      absurd (hs i) (not_lt.mpr (h ▸ hρ)), Finset.sum_empty]
  refine ⟨fun i => div_pos hpos (sub_pos.mpr (hr i)), fun h ρ => ?_, fun h ρ => by rw [key, key, h]⟩
  rcases lt_or_ge ρ D with hρ | hρ
  · have h1 := h ρ
    rw [key, key] at h1
    exact mul_left_cancel₀ (div_pos hpos (sub_pos.mpr hρ)).ne' h1
  · rw [hempty _ _ hr ρ hρ, hempty _ _ hr' ρ hρ]

/-- **Main Theorem 5.3(iii).** Two stationary equilibria with the same dealer primitives, on the low-impact root, with
memory rates in `[0, 1)` and below `D > ā`, weights of any sign and any numbers of groups; their pricing errors are
stationary processes driven by independent Gaussian flow shocks of variance `σ_ξ²`, possibly on different probability
spaces. `φ` denotes the autoregressive coefficients (`populationTap`, `autoregressive_form`).

1. If the two records have the same law at every length, then the coefficients agree, `D = 1 + ā - φ_0 = D'`, the
   effective persistence and impact `ā/D`, `κ_-(D)/D` agree, and the merged measures agree.
2. Conversely, with a common `D` and equal merged measures all records have the same law. So the laws of the records
   agree if and only if the pairs `(D, M)` agree. -/
theorem main_5_3_iii {a A sF sX : ℝ} (hp : Primitives a A sF sX) {v : ℝ≥0} (hv : (v:ℝ) = sX^2)
    {K K' : ℕ} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} {κ D V κ' D' V' : ℝ}
    (hE : InventoryEq a A sF sX κ D V w r) (hE' : InventoryEq a A sF sX κ' D' V' w' r')
    (hDa : a < D) (hDa' : a < D') (hr : ∀ i, r i < D) (hr' : ∀ i, r' i < D')
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (hr0' : ∀ i, 0 ≤ r' i) (hr1' : ∀ i, r' i < 1)
    (hlow : κ = kappaLow a A sF sX D) (hlow' : κ' = kappaLow a A sF sX D')
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    {ξ' H' x' : ℤ → Ω' → ℝ} {u' : Fin K' → ℤ → Ω' → ℝ}
    (hx : StationaryPath P Finset.univ w r a κ D ξ H x u) (hξ : GaussianShocks P ξ v)
    (hx' : StationaryPath P' Finset.univ w' r' a κ' D' ξ' H' x' u') (hξ' : GaussianShocks P' ξ' v) :
    let φ := populationTap Finset.univ w r D a κ
    let φ' := populationTap Finset.univ w' r' D' a κ'
    ((∀ n, P.map (errorRecord x n 0) = P'.map (errorRecord x' n 0)) →
      φ = φ' ∧ D = 1+a-φ 0 ∧ D = D' ∧ a/D = a/D' ∧ κ/D = kappaLow a A sF sX D/D ∧ κ/D = κ'/D' ∧
        ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) ∧
    ((D = D' ∧ ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) ↔
      ∀ n, P.map (errorRecord x n 0) = P'.map (errorRecord x' n 0)) := by
  intro φ φ'
  have hκ := hE.κ_pos hp hDa
  have hκ' := hE'.κ_pos hp hDa'
  have hD0 : 0 < D := hp.a0.trans_lt hDa
  have hD0' : 0 < D' := hp.a0.trans_lt hDa'
  have hv0 : (0:ℝ) < v := by rw [hv]; have := hp.X0; positivity
  have hc := hE.causalPair hκ.ne' hr0 hr1
  have hc' := hE'.causalPair hκ'.ne' hr0' hr1'
  have main : (∀ n, P.map (errorRecord x n 0) = P'.map (errorRecord x' n 0)) →
      φ = φ' ∧ D = D' ∧ ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ := by
    intro h
    obtain ⟨-, hφ, -⟩ := taps_identified hc hc' (σ := (κ/D)^2*v) (σ' := (κ'/D')^2*v) (by positivity)
      (covariance_of_record_laws (by positivity) (by positivity) hc.response hc'.response fun n => by
        rw [← hE.record_law hκ.ne' hr0 hr1 hx hξ n 0, ← hE'.record_law hκ'.ne' hr0' hr1' hx' hξ' n 0, h n])
    have h0 := congrFun hφ 0
    rw [hE.phi_zero, hE'.phi_zero] at h0
    have hDD : D = D' := by linarith
    subst hDD
    have hκκ : κ = κ' := hlow.trans hlow'.symm
    subst hκκ
    refine ⟨hφ, rfl, (effective_measure_iff hDa hr hr').2.mp ?_⟩
    refine CurrentMM.p1_thm_merged_measure_identified _ _ _ _ _ _ fun m => ?_
    have h1 := congrFun hφ m
    unfold populationTap at h1
    exact mul_left_cancel₀ (div_pos hκ hD0).ne' (add_left_cancel h1)
  refine ⟨fun h => ?_, fun ⟨hDD, hM⟩ n => ?_, fun h => (main h).2⟩
  · obtain ⟨hφ, hDD, hM⟩ := main h
    refine ⟨hφ, ?_, hDD, by rw [hDD], by rw [← hlow], ?_, hM⟩
    · have : φ 0 = 1+a-D := hE.phi_zero
      linarith
    · rw [hlow, hlow', hDD]
  · subst hDD
    have hκκ : κ = κ' := hlow.trans hlow'.symm
    subst hκκ
    rw [hE.record_law hκ.ne' hr0 hr1 hx hξ n 0, hE'.record_law hκ'.ne' hr0' hr1' hx' hξ' n 0,
      populationTap_of_merged D a κ hM]

/-! ### The principal root, and nonemptiness -/

/-- On `D - ā ≥ 2 A σ_F σ_ξ` the low-impact root solves the dealers' condition. -/
theorem kappaLow_dealer {a A sF sX D : ℝ} (hp : Primitives a A sF sX) (hD : a+2*A*sF*sX ≤ D) :
    kappaLow a A sF sX D*(D-a) = A*(sF^2+(kappaLow a A sF sX D)^2*sX^2/D^2)*D := by
  have hA := hp.A0
  have hX := hp.X0
  have hF := hp.F0
  have ht : 0 < 2*A*sF*sX := by positivity
  have hD0 : 0 < D := by linarith [hp.a0]
  have hS := Real.sq_sqrt (show 0 ≤ (D-a)^2-4*A^2*sF^2*sX^2 by nlinarith)
  unfold kappaLow p1KappaMinus
  set S := Real.sqrt ((D-a)^2-4*A^2*sF^2*sX^2)
  field_simp
  linear_combination (-1)*hS

/-- The rationalized impact function of Revisions 33-85 is the low-impact root. -/
theorem dealerImpact_eq_kappaLow {a A sF sX D : ℝ} (hp : Primitives a A sF sX) (hD : a+2*A*sF*sX ≤ D) :
    dealerImpact a (2*A*sF*sX) (2*A*sF^2) D = kappaLow a A sF sX D := by
  have hA := hp.A0
  have hX := hp.X0
  have hF := hp.F0
  have ht : 0 < 2*A*sF*sX := by positivity
  have hD0 : 0 < D := by linarith [hp.a0]
  have hS := Real.sq_sqrt (show 0 ≤ (D-a)^2-4*A^2*sF^2*sX^2 by nlinarith)
  have hd : (D-a)^2-(2*A*sF*sX)^2 = (D-a)^2-4*A^2*sF^2*sX^2 := by ring
  unfold dealerImpact dealerDen kappaLow p1KappaMinus
  rw [hd]
  have hden : 0 < (D-a)+Real.sqrt ((D-a)^2-4*A^2*sF^2*sX^2) :=
    add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  set S := Real.sqrt ((D-a)^2-4*A^2*sF^2*sX^2)
  field_simp
  linear_combination hS

/-- The principal equilibrium: the largest root of `F(D) = D - 1 + κ_-(D) S_M(D)` on `(max(D_min, max r_i), 1]`. -/
def PrincipalRoot (a A sF sX : ℝ) {K : ℕ} (w r : Fin K → ℝ) (D : ℝ) : Prop :=
  IsGreatest {z | a+2*A*sF*sX < z ∧ (∀ i, r i < z) ∧ z ≤ 1 ∧
    p1Fcut Finset.univ w r a A (sF^2) (sX^2) 1 z = 0} D

/-- Every admissible root of `F` is a low-impact equilibrium when the weights are positive: it solves the system of
Main Theorem 5.1(i) and its dynamics are Schur stable. -/
theorem equilibrium_of_root {a A sF sX : ℝ} (hp : Primitives a A sF sX) {K : ℕ} {w r : Fin K → ℝ} {D : ℝ}
    (hw : ∀ i, 0 < w i) (hr0 : ∀ i, 0 ≤ r i) (hD : a+2*A*sF*sX < D) (hr : ∀ i, r i < D)
    (hF : p1Fcut Finset.univ w r a A (sF^2) (sX^2) 1 D = 0) :
    InventoryEq a A sF sX (kappaLow a A sF sX D) D (sF^2+(kappaLow a A sF sX D)^2*sX^2/D^2) w r := by
  have hA := hp.A0
  have hX := hp.X0
  have hF0 := hp.F0
  have ht : 0 < 2*A*sF*sX := by positivity
  have hD0 : 0 < D := by linarith [hp.a0]
  have hroot : D = 1-kappaLow a A sF sX D*finiteStieltjes Finset.univ w r D := by
    have e : p1Fcut Finset.univ w r a A (sF^2) (sX^2) 1 D =
        D-1+kappaLow a A sF sX D*finiteStieltjes Finset.univ w r D := by
      unfold p1Fcut kappaLow finiteStieltjes p1SM; ring
    rw [e] at hF; linarith
  have hκ : 0 < kappaLow a A sF sX D :=
    CurrentMM.p1_kappaMinus_pos a A _ _ D hA (by positivity) (by positivity) hD0 (by linarith)
  exact ⟨hD0.ne', fun i => (hr i).ne', hroot, kappaLow_dealer hp hD.le, rfl,
    Paper1Revision59.inventory_equilibrium_schur_stable _ D a w r hκ hp.a0 (by linarith) hr0 hr hw hroot⟩

/-- **The hypotheses of Main Theorem 5.3(iii) can be met**: at every admissible root of a positive population there is
a probability space with the Gaussian flow shocks and a stationary equilibrium process driven by them. -/
theorem stationary_equilibrium_exists {a A sF sX κ D V : ℝ} {K : ℕ} {w r : Fin K → ℝ}
    (hE : InventoryEq a A sF sX κ D V w r) (hκ : κ ≠ 0) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (v : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ H x : ℤ → Ω → ℝ)
      (u : Fin K → ℤ → Ω → ℝ), GaussianShocks P ξ v ∧ StationaryPath P Finset.univ w r a κ D ξ H x u := by
  obtain ⟨Ω, _, P, _, ξ, hξ⟩ := gaussianShocks_exist v
  obtain ⟨b, hb1, hr⟩ := rates_bound r hr0 hr1
  obtain ⟨H, x, u, h⟩ := stationaryPath_exists_of_causalPair P Finset.univ w r a κ D b ξ (shock_memLp hξ.law) _
    (shock_norm hξ.law) hE.root hκ hE.D_ne (fun i _ => sub_ne_zero.mpr (hE.pole i)) hb1 hr
    (hE.causalPair hκ hr0 hr1)
  exact ⟨Ω, _, P, inferInstance, ξ, H, x, u, hξ, h⟩

/-- For positive weights equal merged measures have the same memory rates. -/
theorem rates_lt_of_merged {K K' : ℕ} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} (hw : ∀ i, 0 < w i) {z : ℝ}
    (h : ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) (hz : ∀ i, r' i < z) (i : Fin K) :
    r i < z := by
  by_contra hcon
  have h1 : 0 < mergedWeight Finset.univ r w (r i) :=
    Finset.sum_pos (fun j _ => hw j) ⟨i, by simp⟩
  rw [h (r i)] at h1
  unfold mergedWeight at h1
  rw [Finset.filter_eq_empty_iff.mpr fun j _ (h : r' j = r i) =>
    absurd (hz j) (not_lt.mpr (h ▸ not_lt.mp hcon)), Finset.sum_empty] at h1
  exact lt_irrefl _ h1

/-- **The principal root depends on the population only through the merged measure.** -/
theorem principalRoot_of_merged {a A sF sX : ℝ} {K K' : ℕ} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} {D D' : ℝ}
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) (hD : PrincipalRoot a A sF sX w r D)
    (hD' : PrincipalRoot a A sF sX w' r' D')
    (h : ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) : D = D' := by
  have hF (z : ℝ) : p1Fcut Finset.univ w r a A (sF^2) (sX^2) 1 z = p1Fcut Finset.univ w' r' a A (sF^2) (sX^2) 1 z := by
    unfold p1Fcut p1SM
    have := CurrentMM.p1_weighted_sum_eq_of_mergedWeight_eq Finset.univ Finset.univ r w r' w' (fun ρ => 1/(z-ρ)) h
    simp only [mul_one_div] at this
    rw [this]
  refine hD.unique ?_
  have hset : {z | a+2*A*sF*sX < z ∧ (∀ i, r i < z) ∧ z ≤ 1 ∧ p1Fcut Finset.univ w r a A (sF^2) (sX^2) 1 z = 0} =
      {z | a+2*A*sF*sX < z ∧ (∀ i, r' i < z) ∧ z ≤ 1 ∧ p1Fcut Finset.univ w' r' a A (sF^2) (sX^2) 1 z = 0} := by
    ext z
    simp only [mem_ofPred_eq, hF]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, rates_lt_of_merged hw' (fun ρ => (h ρ).symm) h2, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, rates_lt_of_merged hw h h2, h3⟩⟩
  rw [hset]; exact hD'

/-- **Main Theorem 5.3(iii), the minimal identifying functional.** On the principal equilibrium of positive
populations the records have the same law at every length if and only if the merged measures agree. -/
theorem main_5_3_iii_principal {a A sF sX : ℝ} (hp : Primitives a A sF sX) {v : ℝ≥0} (hv : (v:ℝ) = sX^2)
    {K K' : ℕ} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} {D D' : ℝ}
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) (hr0 : ∀ i, 0 ≤ r i) (hr0' : ∀ i, 0 ≤ r' i)
    (hD : PrincipalRoot a A sF sX w r D) (hD' : PrincipalRoot a A sF sX w' r' D')
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    {ξ' H' x' : ℤ → Ω' → ℝ} {u' : Fin K' → ℤ → Ω' → ℝ}
    (hx : StationaryPath P Finset.univ w r a (kappaLow a A sF sX D) D ξ H x u) (hξ : GaussianShocks P ξ v)
    (hx' : StationaryPath P' Finset.univ w' r' a (kappaLow a A sF sX D') D' ξ' H' x' u')
    (hξ' : GaussianShocks P' ξ' v) :
    (∀ n, P.map (errorRecord x n 0) = P'.map (errorRecord x' n 0)) ↔
      ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ := by
  obtain ⟨h1, h2, h3, h4⟩ := hD.1
  obtain ⟨h1', h2', h3', h4'⟩ := hD'.1
  have ht : 0 < 2*A*sF*sX := by have := hp.A0; have := hp.F0; have := hp.X0; positivity
  have h := main_5_3_iii hp hv (equilibrium_of_root hp hw hr0 h1 h2 h4) (equilibrium_of_root hp hw' hr0' h1' h2' h4')
    (by linarith) (by linarith) h2 h2' hr0 (fun i => (h2 i).trans_le h3) hr0' (fun i => (h2' i).trans_le h3') rfl rfl
    hx hξ hx' hξ'
  exact ⟨fun hl => (h.1 hl).2.2.2.2.2.2, fun hM => h.2.mp ⟨principalRoot_of_merged hw hw' hD hD' hM, hM⟩⟩

/-- **Supplement Theorem S3.2(iii).** The effective weights are `(D-ā)/(D-r_i) w_i`, a positive factor when `D` exceeds
`ā` and every rate, and the effective parameters determine the equilibrium ones. -/
theorem supp_S3_2_iii {a A sF sX κ D V : ℝ} {K : ℕ} {w r : Fin K → ℝ}
    (hE : InventoryEq a A sF sX κ D V w r) (hDa : D ≠ a) :
    (∀ i, effectiveMass w r D a i = (D-a)/(D-r i)*w i) ∧
    (a < D → (∀ i, r i < D) → ∀ i, 0 < (D-a)/(D-r i)) ∧
    D = 1-κ/D*(∑ i, effectiveMass w r D a i)/(1-a/D) ∧ a = a/D*D ∧ κ = κ/D*D ∧
    ∀ i, w i = effectiveMass w r D a i*(D-r i)/(D-a) := by
  have hD := hE.D_ne
  have hda : D-a ≠ 0 := sub_ne_zero.mpr hDa
  have hS := hE.feedback
  refine ⟨fun i => by unfold effectiveMass; ring, fun h1 h2 i => div_pos (sub_pos.mpr h1) (sub_pos.mpr (h2 i)), ?_,
    (div_mul_cancel₀ _ hD).symm, (div_mul_cancel₀ _ hD).symm, fun i => ?_⟩
  · have h1 : ∑ i, effectiveMass w r D a i = (D-a)*∑ i, w i/(D-r i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by unfold effectiveMass; ring
    have h2 : 1-a/D = (D-a)/D := by field_simp
    have h3 : κ/D*((D-a)*∑ i, w i/(D-r i))/((D-a)/D) = κ*∑ i, w i/(D-r i) := by field_simp
    rw [h1, h2, h3, hS]; ring
  · have := sub_ne_zero.mpr (hE.pole i)
    unfold effectiveMass; field_simp

/-! ### Supplement Theorem S4.3 -/

/-- The closed loop of Section 2 with persistence `a`, impact `κ`, merged weights `w` and memory rates `r` is Schur
stable: the eigenvalues of its transition lie in the open unit disk. -/
def LoopStable {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) : Prop :=
  ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ loopTransC a κ w r z = ζ • z) → ‖ζ‖ < 1

/-- The transfer function (7), `H(z) = κ z ∏(z-r_i) / ((z-a) ∏(z-r_i) - κ ∑ w_i z ∏_{j≠i}(z-r_j))`. -/
noncomputable def transferH {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) (z : ℂ) : ℂ :=
  ((CurrentMM.tfTop κ r).map (algebraMap ℝ ℂ)).eval z/((CurrentMM.tfBottom a κ w r).map (algebraMap ℝ ℂ)).eval z

theorem poles_of_loopStable {K : ℕ} {a κ : ℝ} {w r : Fin K → ℝ} (ha : a ≠ 0) (hκ : κ ≠ 0)
    (hinj : Function.Injective r) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hw : ∀ i, w i ≠ 0)
    (hs : LoopStable a κ w r) (ζ : ℂ) (hζ : ((CurrentMM.tfBottom a κ w r).map (algebraMap ℝ ℂ)).eval ζ = 0) :
    ‖ζ‖ < 1 := by
  have h1 (i : Fin K) : 1-r i ≠ 0 := (sub_pos.mpr (hr1 i)).ne'
  have hq (i : Fin K) : w i/(1-r i) ≠ 0 := div_ne_zero (hw i) (h1 i)
  have e1 : (fun i => w i/(1-r i)*(1-r i)) = w := by funext i; exact div_mul_cancel₀ _ (h1 i)
  have e2 : (fun i => 1-(1-r i)) = r := by funext i; ring
  have h2 := loop_iff_cohort a κ (fun i => w i/(1-r i)) (fun i => 1-r i) hq ζ
  have h3 := CurrentMM.p1_eigen_iff_bottom_root a κ (fun i => w i/(1-r i)) (fun i => 1-r i) ha hκ
    (fun i => sub_pos.mpr (hr1 i)) (fun i => by linarith [hr0 i]) hq (fun i j h => hinj (by simpa using h)) ζ
  rw [e1, e2] at h2 h3
  exact hs ζ (h2.mpr (h3.mpr hζ))

open Polynomial in
/-- **Supplement Theorem S4.3(i).** -/
theorem supp_S4_3_i {K : ℕ} {a κ : ℝ} {w r : Fin K → ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hinj : Function.Injective r) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hw : ∀ i, w i ≠ 0)
    (hs : LoopStable a κ w r) :
    (∀ z : ℂ, ((CurrentMM.tfTop κ r).map (algebraMap ℝ ℂ)).eval z = 0 ↔ z = 0 ∨ ∃ i, z = (r i:ℂ)) ∧
    (∀ z : ℂ, ((CurrentMM.tfTop κ r).map (algebraMap ℝ ℂ)).eval z = 0 →
      ((CurrentMM.tfBottom a κ w r).map (algebraMap ℝ ℂ)).eval z ≠ 0) ∧
    (∀ z : ℂ, ((CurrentMM.tfTop κ r).map (algebraMap ℝ ℂ)).eval z = 0 → ‖z‖ < 1) ∧
    (∀ z : ℂ, ((CurrentMM.tfBottom a κ w r).map (algebraMap ℝ ℂ)).eval z = 0 → ‖z‖ < 1) := by
  have h := CurrentMM.p1_thm_minphase_zeros a κ w r ha.ne' hκ.ne' hinj hr0 hr1 hw
  exact ⟨h.1, h.2.1, h.2.2, poles_of_loopStable ha.ne' hκ.ne' hinj hr0 hr1 hw hs⟩

/-- With distinct rates the merged weight at a rate is the weight of its group. -/
theorem merged_at_node {K : ℕ} (r w : Fin K → ℝ) (hinj : Function.Injective r) (i : Fin K) :
    mergedWeight Finset.univ r w (r i) = w i := by
  unfold mergedWeight
  rw [Finset.sum_eq_single_of_mem i (by simp) fun j hj hne => absurd (hinj (Finset.mem_filter.mp hj).2) hne]

open Complex in
/-- **Supplement Theorem S4.3(ii).** Two stable economies of the class of part (i), each driven by one innovation
sequence with positive variance, with the same price spectrum `σ² |H(e^{iω})|²/(2π)`: `σ² κ²`, the normalized response
`H/κ` and the set of memory rates agree. If in addition the impacts, or the innovation variances, agree, then all
parameters, `H` and the merged measure agree (the persistence need not be known). -/
theorem supp_S4_3_ii {K K' : ℕ} {a κ s a' κ' s' : ℝ} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hinj : Function.Injective r) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hw : ∀ i, w i ≠ 0) (hst : LoopStable a κ w r) (hs : 0 < s)
    (ha' : 0 < a') (hκ' : 0 < κ') (hinj' : Function.Injective r') (hr0' : ∀ i, 0 < r' i) (hr1' : ∀ i, r' i < 1)
    (hw' : ∀ i, w' i ≠ 0) (hst' : LoopStable a' κ' w' r') (hs' : 0 < s')
    (hspec : ∀ ω : ℝ, s*‖transferH a κ w r (exp (ω*I))‖^2/(2*Real.pi) =
      s'*‖transferH a' κ' w' r' (exp (ω*I))‖^2/(2*Real.pi)) :
    s*κ^2 = s'*κ'^2 ∧ (∀ z, transferH a κ w r z/κ = transferH a' κ' w' r' z/κ') ∧ Set.range r = Set.range r' ∧
    ((κ = κ' ∨ s = s') → κ = κ' ∧ s = s' ∧ a = a' ∧ (∀ z, transferH a κ w r z = transferH a' κ' w' r' z) ∧
      ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) := by
  have hp := poles_of_loopStable ha.ne' hκ.ne' hinj hr0 hr1 hw hst
  have hp' := poles_of_loopStable ha'.ne' hκ'.ne' hinj' hr0' hr1' hw' hst'
  obtain ⟨h1, h2, h3⟩ := CurrentMM.p1_thm_minphase_spectrum_H a κ a' κ' s s' w r w' r' ha.ne' hκ.ne' ha'.ne' hκ'.ne'
    hinj hinj' hr0 hr1 hr0' hr1' hw hw' hs hs' hp hp' hspec
  have h4 := CurrentMM.p1_thm_minphase_spectrum_rates a κ a' κ' s s' w r w' r' ha.ne' hκ.ne' ha'.ne' hκ'.ne'
    hinj hinj' hr0 hr1 hr0' hr1' hw hw' hs hs' hp hp' hspec
  have hn (c : ℝ) (hc : 0 < c) {n : ℕ} (v t : Fin n → ℝ) (b : ℝ) (z : ℂ) : transferH b c v t z/c =
      z*((CurrentMM.tfDen t).map (algebraMap ℝ ℂ)).eval z/
        ((CurrentMM.tfBottom b c v t).map (algebraMap ℝ ℂ)).eval z := by
    have hcC : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    unfold transferH CurrentMM.tfTop
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Complex.coe_algebraMap]
    field_simp
  have h5 (z : ℂ) : transferH a κ w r z/κ = transferH a' κ' w' r' z/κ' := by rw [hn κ hκ, hn κ' hκ', h2, h3]
  refine ⟨h1, h5, h4, fun hor => ?_⟩
  have hκκ : κ = κ' := by
    rcases hor with h | h
    · exact h
    · subst h
      have : κ^2 = κ'^2 := mul_left_cancel₀ hs.ne' h1
      exact (pow_left_inj₀ hκ.le hκ'.le two_ne_zero).mp this
  subst hκκ
  obtain ⟨h6, h7⟩ := CurrentMM.p1_merged_from_polys a a' κ hκ.ne' w r w' r' hinj' (fun i => (hr0 i).ne') h2 h3
  refine ⟨rfl, mul_right_cancel₀ (pow_ne_zero 2 hκ.ne') h1, h6, fun z => ?_, fun ρ => ?_⟩
  · have hκC : (κ:ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
    exact (div_left_inj' hκC).mp (h5 z)
  · by_cases hρ : ρ ∈ Set.range r
    · obtain ⟨j, hj⟩ := h4 ▸ hρ
      obtain ⟨i, rfl⟩ := hρ
      rw [merged_at_node r w hinj i, ← hj, merged_at_node r' w' hinj' j]
      exact h7 i j hj.symm
    · have hρ' : ρ ∉ Set.range r' := h4 ▸ hρ
      unfold mergedWeight
      rw [Finset.filter_eq_empty_iff.mpr fun i _ h => hρ ⟨i, h⟩,
        Finset.filter_eq_empty_iff.mpr fun i _ h => hρ' ⟨i, h⟩, Finset.sum_empty, Finset.sum_empty]

/-! ### Main Theorem 5.3(iv) and Supplement Theorem S3.2(iv) -/

open Paper1Revision55c (PosEq IsEqPath eqState effQ effRate)
open CurrentMM (actualCohortImpulse cohortKernel ObservationRecord gaussianRecordLaw p1RepeatedMean)

/-- The reset experiment in an equilibrium: the price path from the rest state when the flow is one unit at date `0`
and zero afterwards. Dealers price the probe as noise, so it enters as exogenous flow. -/
noncomputable def resetPrice {K : ℕ} (E : PosEq K) (t : ℕ) : ℝ :=
  (-E.κ*(eqState E (fun t => if t = 0 then 1 else 0) 0 0 (t+1)).1 +
    ∑ i, E.β i*E.r i*(eqState E (fun t => if t = 0 then 1 else 0) 0 0 t).2 i)/E.D

/-- The reset price is the price of the equilibrium path, and it is the impulse response of the effective loop. -/
theorem resetPrice_eq {K : ℕ} (E : PosEq K) :
    (∃ (Hs : ℕ → ℝ) (u : Fin K → ℕ → ℝ), Hs 0 = 0 ∧ (∀ i, u i 0 = 0) ∧
      IsEqPath E (fun t => if t = 0 then 1 else 0) Hs (resetPrice E) u) ∧
    ∀ t, resetPrice E t = actualCohortImpulse E.astar E.kstar (effQ E) (effRate E) t := by
  have h := Paper1Revision55c.eqPath_exists E (fun t => if t = 0 then 1 else 0) 0 0
  exact ⟨⟨_, _, rfl, fun i => rfl, h⟩, fun t => (Paper1Revision55c.eqPath_reset E h rfl (fun i => rfl) t).1⟩

/-- A test between two reset experiments whose mean responses differ by at most `G` in `ℓ²`. -/
theorem reset_test_bound (h h' : ℕ → ℝ) (G : ℝ) (N T : ℕ)
    (hG : ∑ t ∈ Finset.range T, (h t-h' t)^2 ≤ G^2) (v : ℝ≥0) (hv : v ≠ 0) (α β : ℝ) (hαβ : α+β ≤ 1)
    (S : Set (ObservationRecord (N*T))) (hS : MeasurableSet S)
    (h0 : (gaussianRecordLaw (N*T) (p1RepeatedMean N T h) v).real S ≤ α)
    (h1 : (gaussianRecordLaw (N*T) (p1RepeatedMean N T h') v).real Sᶜ ≤ β) :
    4*(v:ℝ)*(1-α-β)^2 ≤ N*G^2 := by
  have htest := CurrentMM.p1_test_error_kl_lower_bound_general _ _ hS α β hαβ h0 h1
  rw [CurrentMM.p1_repeated_record_kl N T _ _ v hv] at htest
  have hvpos : 0 < (v:ℝ) := by positivity
  have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htest
  rw [le_div_iff₀ (by positivity)] at hle
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_le_mul_of_nonneg_left hG hN]

/-- The responses of two closed loops with the same `(a, κ)` whose weights match moments of order below `n` on nodes
in `c + d [-1, 1]`. -/
theorem matched_response_gap {K : ℕ} (n : ℕ) (a κ c d W s : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd0 : 0 < c+d)
    (hcd : c+d < 1) (hs : |a|+|κ| * (W/(1-(c+d))) ≤ s) (hs1 : s < 1) (w t w' t' q rate q' rate' : Fin K → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, 0 ≤ w' i) (hW : ∑ i, w i ≤ W) (hW' : ∑ i, w' i ≤ W)
    (ht : ∀ i, |t i| ≤ 1) (ht' : ∀ i, |t' i| ≤ 1) (hm : ∀ j < n, ∑ i, w i*t i^j = ∑ i, w' i*t' i^j)
    (hr : ∀ i, 1-rate i = c+d*t i) (hr' : ∀ i, 1-rate' i = c+d*t' i) (hq : ∀ i, q i*rate i = w i)
    (hq' : ∀ i, q' i*rate' i = w' i) (T : ℕ) :
    ∑ j ∈ Finset.range T, (actualCohortImpulse a κ q rate j-actualCohortImpulse a κ q' rate' j)^2 ≤
      (2*κ^2*W/((1-(c+d))^(n+1)*(1-s)^2)*d^n)^2 := by
  have hk (m : ℕ) : cohortKernel q rate m = CurrentMM.mgKernel Finset.univ w t c d m := by
    unfold cohortKernel CurrentMM.mgKernel
    exact Finset.sum_congr rfl fun i _ => by rw [hq i, hr i]
  have hk' (m : ℕ) : cohortKernel q' rate' m = CurrentMM.mgKernel Finset.univ w' t' c d m := by
    unfold cohortKernel CurrentMM.mgKernel
    exact Finset.sum_congr rfl fun i _ => by rw [hq' i, hr' i]
  have hK1 (n : ℕ) : ∑ m ∈ Finset.range n, |cohortKernel q rate m| ≤ W/(1-(c+d)) := by
    simp only [hk, CurrentMM.mgKernel]
    exact CurrentMM.p1_population_kernel_l1 w t c d W hc hd hcd hw hW ht n
  have hK1' (n : ℕ) : ∑ m ∈ Finset.range n, |cohortKernel q' rate' m| ≤ W/(1-(c+d)) := by
    simp only [hk', CurrentMM.mgKernel]
    exact CurrentMM.p1_population_kernel_l1 w' t' c d W hc hd hcd hw' hW' ht' n
  have hE (N : ℕ) : ∑ m ∈ Finset.range N, |cohortKernel q rate m-cohortKernel q' rate' m| ≤
      2*W*d^n/(1-(c+d))^(n+1) := by
    simp only [hk, hk']
    exact CurrentMM.p1_kc_kernel_gap_l1 Finset.univ Finset.univ w t w' t' c d W n hc hd hcd0 hcd
      (fun i _ => hw i) (fun i _ => hw' i) (fun i _ => ht i) (fun i _ => ht' i)
      hW hW' (fun j hj => by simpa [CurrentMM.mgMoment] using hm j hj) N
  have hH1 := CurrentMM.p1_response_l1 a κ _ s (cohortKernel q' rate') _ (CurrentMM.p1_impulse_zero a κ q' rate')
    (CurrentMM.p1_impulse_closed_loop_recursion a κ q' rate') hK1' hs hs1
  have hD := CurrentMM.p1_response_diff_l1 a κ _ s _ (|κ|/(1-s)) (cohortKernel q rate) (cohortKernel q' rate')
    _ _ (CurrentMM.p1_impulse_zero a κ _ _) (CurrentMM.p1_impulse_zero a κ _ _)
    (CurrentMM.p1_impulse_closed_loop_recursion a κ _ _) (CurrentMM.p1_impulse_closed_loop_recursion a κ _ _)
    hK1 hs hs1 hE hH1
  have h1s : 0 < 1-s := by linarith
  have h1x : 0 < 1-(c+d) := by linarith
  have hDval : |κ| * (2*W*d^n/(1-(c+d))^(n+1))*(|κ|/(1-s))/(1-s) =
      2*κ^2*W/((1-(c+d))^(n+1)*(1-s)^2)*d^n := by
    rw [← sq_abs κ]
    field_simp [h1s.ne', h1x.ne']
  refine (CurrentMM.p1_sq_sum_le_sq_abs_sum _ _).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) ?_ 2)
  rw [← hDval]
  exact hD T

/-- The realization of Theorem S3.2(iv): given effective parameters `(a*, κ*)`, effective weights `w̃` with total `W`
on rates `r`, and variances, the equilibrium with `D = 1 - κ* W/(1-a*)`, `ā = a* D`, `κ = κ* D`,
`A = κ* D (1-a*)/(σ_F² + κ*² σ_ξ²)` and weights `w̃_i (D-r_i)/(D-ā)`. -/
theorem supp_S3_2_iv_realization {K : ℕ} (as ks W R sF sX : ℝ) (wt r : Fin K → ℝ) (has : 0 ≤ as) (has1 : as < 1)
    (hks : 0 < ks) (hW : 0 < W) (hsF : 0 < sF) (hsX : 0 < sX) (hR0 : 0 ≤ R) (hR1 : R < 1) (hstab : as+ks*W/(1-R) < 1)
    (hwt : ∀ i, 0 < wt i) (hsum : ∑ i, wt i = W) (hr0 : ∀ i, 0 ≤ r i) (hrR : ∀ i, r i ≤ R) :
    ∃ E : PosEq K, E.D = 1-ks*W/(1-as) ∧ E.ab = as*E.D ∧ E.κ = ks*E.D ∧
      E.A = ks*E.D*(1-as)/(sF^2+ks^2*sX^2) ∧ E.sF2 = sF^2 ∧ E.sX2 = sX^2 ∧ E.r = r ∧
      (∀ i, E.w i = wt i*(E.D-r i)/(E.D-E.ab)) ∧ R < E.D ∧ E.D < 1 ∧
      E.astar = as ∧ E.kstar = ks ∧ (∀ i, E.wt i = wt i) := by
  have h1a : 0 < 1-as := by linarith
  have h1R : 0 < 1-R := by linarith
  have hkW : 0 < ks*W := mul_pos hks hW
  have hlt : ks*W/(1-as) < 1-R := by
    have h1 : ks*W/(1-R) < 1-as := by linarith
    rw [div_lt_iff₀ h1R] at h1
    rw [div_lt_iff₀ h1a]; linarith
  set D := 1-ks*W/(1-as) with hD
  have hRD : R < D := by linarith
  have hD0 : 0 < D := by linarith
  have hD1 : D < 1 := by have : 0 < ks*W/(1-as) := by positivity
                         linarith
  have hDa : 0 < D-as*D := by have : D-as*D = D*(1-as) := by ring
                              rw [this]; positivity
  have hDr (i : Fin K) : 0 < D-r i := by linarith [hrR i]
  have hV : 0 < sF^2+ks^2*sX^2 := by positivity
  let E : PosEq K :=
    { A := ks*D*(1-as)/(sF^2+ks^2*sX^2), sF2 := sF^2, sX2 := sX^2, ab := as*D, κ := ks*D, D := D
      V := sF^2+ks^2*sX^2, w := fun i => wt i*(D-r i)/(D-as*D), r := r
      hA := by positivity
      hsF2 := by positivity
      hsX2 := by positivity
      hab0 := by positivity
      hab1 := by nlinarith
      hκ := by positivity
      hw := fun i => div_pos (mul_pos (hwt i) (hDr i)) hDa
      hr0 := hr0
      hr1 := fun i => by linarith [hrR i]
      hDr := fun i => by linarith [hrR i]
      hcoh := by
        have := CurrentMM.p1_eq_realize_D as ks W D wt r hsum h1a.ne' hD0.ne' hD fun i => (hDr i).ne'
        linarith
      hdeal := CurrentMM.p1_eq_realize_dealer as ks D _ hV.ne'
      hV := by field_simp }
  refine ⟨E, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun i => rfl, hRD, hD1, ?_, ?_, fun i => ?_⟩
  · change as*D/D = as; field_simp
  · change ks*D/D = ks; field_simp
  · change (D-as*D)*(wt i*(D-r i)/(D-as*D))/(D-r i) = wt i
    have := (hDr i).ne'
    field_simp

/-- The realized equilibrium in the vocabulary of this file. -/
theorem posEq_inventoryEq {K : ℕ} (E : PosEq K) {sF sX : ℝ} (hF : E.sF2 = sF^2) (hX : E.sX2 = sX^2) :
    InventoryEq E.ab E.A sF sX E.κ E.D E.V E.w E.r where
  D_ne := E.D_pos.ne'
  pole := fun i => (E.hDr i).ne'
  cohort := E.hcoh
  dealer := E.hdeal
  variance := by rw [E.hV, hF, hX]
  stable := Paper1Revision59.inventory_equilibrium_schur_stable E.κ E.D E.ab E.w E.r E.hκ E.hab0 E.D_gt_ab E.hr0 E.hDr
    E.hw E.hcoh

/-- A strictly low-impact solution has `D` strictly above `D_min = ā + 2 A σ_F σ_ξ`. -/
theorem low_impact_interior {a A sF sX κ D : ℝ} (hA : 0 < A) (hF : 0 < sF) (hX : 0 < sX) (hD : 0 < D) (hκ : 0 < κ)
    (h : κ*(D-a) = A*(sF^2+κ^2*sX^2/D^2)*D) (hlow : κ/D*sX < sF) : a+2*A*sF*sX < D := by
  have hk : 0 < κ/D := div_pos hκ hD
  have h1 : κ/D*(D-a) = A*(sF^2+(κ/D)^2*sX^2) := by
    have e : κ/D*(D-a) = κ*(D-a)/D := by ring
    rw [e, h]; field_simp
  have h2 : 0 < A*(sF-κ/D*sX)^2 := mul_pos hA (pow_pos (sub_pos.mpr hlow) 2)
  have h3 : κ/D*(2*A*sF*sX) < κ/D*(D-a) := by rw [h1]; nlinarith
  linarith [lt_of_mul_lt_mul_left h3 hk.le]

/-- What part (iv) says about the two economies: identical primitives, common `(κ, D)`, effective parameters
`(a*, κ*)` and total effective weight `W`, memory rates in the window, equal effective moments of order
`0, …, 2K-2` and unequal ones of order `2K-1`, and both on the low-impact root, which is strictly smaller than the
high-impact one, with `D` strictly inside the admissible interval `(max(D_min, max r_i), 1]`. -/
structure HardPair {K : ℕ} (as ks W rc Δ sF sX : ℝ) (E E' : PosEq K) : Prop where
  same : E.A = E'.A ∧ E.sF2 = E'.sF2 ∧ E.sX2 = E'.sX2 ∧ E.ab = E'.ab ∧ E.κ = E'.κ ∧ E.D = E'.D
  sdF : E.sF2 = sF^2
  sdX : E.sX2 = sX^2
  effective : E.astar = as ∧ E'.astar = as ∧ E.kstar = ks ∧ E'.kstar = ks
  mass : ∑ i, E.wt i = W ∧ ∑ i, E'.wt i = W
  window : (∀ i, E.r i ∈ Icc (rc-Δ) (rc+Δ)) ∧ ∀ i, E'.r i ∈ Icc (rc-Δ) (rc+Δ)
  moments : ∀ j < 2*K-1, ∑ i, E.wt i*E.r i^j = ∑ i, E'.wt i*E'.r i^j
  differ : ∑ i, E.wt i*E.r i^(2*K-1) ≠ ∑ i, E'.wt i*E'.r i^(2*K-1)
  interval : E.ab+2*E.A*sF*sX < E.D ∧ E.D ≤ 1
  low : E.κ = kappaLow E.ab E.A sF sX E.D ∧ E.κ < kappaHigh E.ab E.A sF sX E.D
  low' : E'.κ = kappaLow E'.ab E'.A sF sX E'.D ∧ E'.κ < kappaHigh E'.ab E'.A sF sX E'.D
  equilibrium : InventoryEq E.ab E.A sF sX E.κ E.D E.V E.w E.r
  equilibrium' : InventoryEq E'.ab E'.A sF sX E'.κ E'.D E'.V E'.w E'.r

/-- Moments of `c + d t` from moments of `t`. -/
theorem shifted_moment {K : ℕ} (w t w' t' : Fin K → ℝ) (c d : ℝ) (n : ℕ)
    (h : ∀ j < n, ∑ i, w i*t i^j = ∑ i, w' i*t' i^j) :
    (∀ j < n, ∑ i, w i*(c+d*t i)^j = ∑ i, w' i*(c+d*t' i)^j) ∧
    ∑ i, w i*(c+d*t i)^n-∑ i, w' i*(c+d*t' i)^n = d^n*(∑ i, w i*t i^n-∑ i, w' i*t' i^n) := by
  have e (v s : Fin K → ℝ) (j : ℕ) : ∑ i, v i*(c+d*s i)^j =
      ∑ m ∈ Finset.range (j+1), d^m*c^(j-m)*(j.choose m)*∑ i, v i*s i^m := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_comm, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [mul_pow]; ring
  constructor
  · intro j hj
    rw [e, e]
    exact Finset.sum_congr rfl fun m hm => by rw [h m (by have := Finset.mem_range.mp hm; omega)]
  · rw [e, e, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl fun m hm => by rw [h m (Finset.mem_range.mp hm)]]
    simp; ring

/-- The pair: for nodes `sG`, `sR` in `[-1, 1]` with positive weights of mass one whose moments agree below order
`2K-1` and differ there, the two realizations form a `HardPair`. -/
theorem hardPair_of_rules {K : ℕ} {as ks W rc Δ sF sX : ℝ} (has : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks)
    (hW : 0 < W) (hΔ : 0 < Δ) (hlo : 0 ≤ rc-Δ) (hhi : rc+Δ < 1) (hst : as+ks*W/(1-(rc+Δ)) < 1)
    (hsX : 0 < sX) (hsF : ks*sX < sF) {sG wG sR wR : Fin K → ℝ} (hG : ∀ i, |sG i| ≤ 1) (hR : ∀ i, |sR i| ≤ 1)
    (hwG : ∀ i, 0 < wG i) (hwR : ∀ i, 0 < wR i) (hGs : ∑ i, wG i = 1) (hRs : ∑ i, wR i = 1)
    (hmom : ∀ j < 2*K-1, ∑ i, wG i*sG i^j = ∑ i, wR i*sR i^j)
    (hgap : ∑ i, wG i*sG i^(2*K-1) ≠ ∑ i, wR i*sR i^(2*K-1)) :
    ∃ E E' : PosEq K, HardPair as ks W rc Δ sF sX E E' ∧ (E.r = fun i => rc+Δ*sG i) ∧ (E'.r = fun i => rc+Δ*sR i) ∧
      (∀ i, E.wt i = W*wG i) ∧ ∀ i, E'.wt i = W*wR i := by
  have hsF0 : 0 < sF := (by positivity : 0 < ks*sX).trans hsF
  have hb (t : Fin K → ℝ) (ht : ∀ i, |t i| ≤ 1) (i : Fin K) : rc+Δ*t i ∈ Icc (rc-Δ) (rc+Δ) := by
    have := abs_le.mp (ht i); constructor <;> nlinarith
  have hmass (ω : Fin K → ℝ) (h : ∑ i, ω i = 1) : ∑ i, W*ω i = W := by rw [← Finset.mul_sum, h, mul_one]
  obtain ⟨E, hD, hab, hκ, hA, hF, hX, hr, -, hRD, hD1, hstar, hkstar, hwt⟩ :=
    supp_S3_2_iv_realization as ks W (rc+Δ) sF sX
    (fun i => W*wG i) (fun i => rc+Δ*sG i) has has1 hks hW hsF0 hsX (by linarith) hhi hst
    (fun i => mul_pos hW (hwG i)) (hmass wG hGs) (fun i => hlo.trans (hb sG hG i).1) (fun i => (hb sG hG i).2)
  obtain ⟨E', hD', hab', hκ', hA', hF', hX', hr', -, hRD', hD1', hstar', hkstar', hwt'⟩ :=
    supp_S3_2_iv_realization as ks W (rc+Δ) sF sX
    (fun i => W*wR i) (fun i => rc+Δ*sR i) has has1 hks hW hsF0 hsX (by linarith) hhi hst
    (fun i => mul_pos hW (hwR i)) (hmass wR hRs) (fun i => hlo.trans (hb sR hR i).1) (fun i => (hb sR hR i).2)
  have hDD : E.D = E'.D := by rw [hD, hD']
  have hdeal (E : PosEq K) (hF : E.sF2 = sF^2) (hX : E.sX2 = sX^2) :
      E.κ*(E.D-E.ab) = E.A*(sF^2+E.κ^2*sX^2/E.D^2)*E.D := by
    rw [← hF, ← hX, ← E.hV]; exact E.hdeal
  have low (E : PosEq K) (hF : E.sF2 = sF^2) (hX : E.sX2 = sX^2) (hk : E.kstar = ks) :
      (E.κ = kappaLow E.ab E.A sF sX E.D ∧ E.κ < kappaHigh E.ab E.A sF sX E.D) := by
    refine (low_impact_iff ⟨E.hab0, E.hab1, E.hA, hsF0, hsX⟩ E.D_gt_ab E.hκ (hdeal E hF hX)).mp ?_
    change E.kstar*sX < sF
    rw [hk]; exact hsF
  have hmomW : ∀ j < 2*K-1, ∑ i, W*wG i*sG i^j = ∑ i, W*wR i*sR i^j := fun j hj => by
    simp_rw [mul_assoc, ← Finset.mul_sum]; rw [hmom j hj]
  have hshift := shifted_moment (fun i => W*wG i) sG (fun i => W*wR i) sR rc Δ (2*K-1) hmomW
  refine ⟨E, E', ?_, hr, hr', hwt, hwt'⟩
  refine ⟨⟨by rw [hA, hA', hDD], hF.trans hF'.symm, hX.trans hX'.symm, by rw [hab, hab', hDD],
    by rw [hκ, hκ', hDD], hDD⟩, hF, hX, ⟨hstar, hstar', hkstar, hkstar'⟩, ?_, ?_, ?_, ?_, ⟨?_, hD1.le⟩,
    low E hF hX hkstar, low E' hF' hX' hkstar', posEq_inventoryEq E hF hX, posEq_inventoryEq E' hF' hX'⟩
  · simp_rw [hwt, hwt']; exact ⟨hmass wG hGs, hmass wR hRs⟩
  · rw [hr, hr']; exact ⟨hb sG hG, hb sR hR⟩
  · simp_rw [hwt, hwt', hr, hr']; exact hshift.1
  · simp_rw [hwt, hwt', hr, hr']
    rw [← sub_ne_zero, hshift.2]
    refine mul_ne_zero (pow_ne_zero _ hΔ.ne') ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [← mul_sub]
    exact mul_ne_zero hW.ne' (sub_ne_zero.mpr hgap)
  · refine low_impact_interior E.hA hsF0 hsX E.D_pos E.hκ (hdeal E hF hX) ?_
    change E.kstar*sX < sF
    rw [hkstar]; exact hsF

/-- **Main Theorem 5.3(iv) with explicit uniformity.** For `K ≥ 2` and effective parameters `(a*, κ*, W̃)` there is
`c > 0`, depending only on `K`, `κ*`, `W̃` and the stability level `s < 1`, such that for every window
`r_c + Δη [-1,1]` in `[0, 1)` with `a* + κ* W̃/(1-r_c-Δη) ≤ s` and all `σ_F > κ* σ_ξ > 0` there are two low-impact
equilibria with identical primitives (`HardPair`), and every test that tells them apart from `N` reset experiments,
each recording `T` prices with Gaussian noise of variance `σ²`, with both errors at most `1/4`, has
`N ≥ c σ² (Δη)^{-(4K-2)}`. -/
theorem main_5_3_iv_uniform (K : ℕ) (hK : 2 ≤ K) (as ks W s : ℝ) (has : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks)
    (hW : 0 < W) (hs1 : s < 1) :
    ∃ c > 0, ∀ rc Δ sF sX : ℝ, 0 < Δ → 0 ≤ rc-Δ → rc+Δ < 1 → as+ks*W/(1-rc-Δ) ≤ s →
      0 < sX → ks*sX < sF →
      ∃ E E' : PosEq K, HardPair as ks W rc Δ sF sX E E' ∧
        ∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ S : Set (ObservationRecord (N*T)), MeasurableSet S →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T (resetPrice E)) v).real S ≤ 1/4 →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T (resetPrice E')) v).real Sᶜ ≤ 1/4 →
          c*v/Δ^(4*K-2) ≤ N := by
  obtain ⟨sG, wG, sR, wR, -, -, -, -, hG, hR, hwG, hwR, hGs, hRs, hmom, hgap⟩ :=
    CurrentMM.p1_gauss_radau_general_K_exists K hK
  have h1s : 0 < 1-s := by linarith
  set C : ℝ := 2*ks^2*W/((ks*W)^(2*K)*(1-s)^2) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨1/C^2, by positivity, fun rc Δ sF sX hΔ hlo hhi hst hsX hsF => ?_⟩
  have hR1 : 0 < 1-(rc+Δ) := by linarith
  have hrc : 0 ≤ rc := by linarith
  have hst' : as+ks*W/(1-(rc+Δ)) ≤ s := by rw [← sub_sub]; exact hst
  have hmass (ω : Fin K → ℝ) (h : ∑ i, ω i = 1) : ∑ i, W*ω i = W := by rw [← Finset.mul_sum, h, mul_one]
  have hmomW : ∀ j < 2*K-1, ∑ i, W*wG i*sG i^j = ∑ i, W*wR i*sR i^j := fun j hj => by
    simp_rw [mul_assoc, ← Finset.mul_sum]; rw [hmom j hj]
  obtain ⟨E, E', hpair, hr, hr', hwt, hwt'⟩ := hardPair_of_rules has has1 hks hW hΔ hlo hhi (hst'.trans_lt hs1) hsX hsF
    hG hR hwG hwR hGs hRs hmom hgap
  refine ⟨E, E', hpair, fun N T v hv S hS h0 h1 => ?_⟩
  obtain ⟨hstar, hstar', hkstar, hkstar'⟩ := hpair.effective
  have hresp : resetPrice E = actualCohortImpulse as ks (effQ E) (effRate E) := by
    funext t; rw [(resetPrice_eq E).2 t, hstar, hkstar]
  have hresp' : resetPrice E' = actualCohortImpulse as ks (effQ E') (effRate E') := by
    funext t; rw [(resetPrice_eq E').2 t, hstar', hkstar']
  rw [hresp] at h0
  rw [hresp'] at h1
  have hη (E : PosEq K) (i : Fin K) : effQ E i*effRate E i = E.wt i :=
    div_mul_cancel₀ _ (sub_pos.mpr (E.hr1 i)).ne'
  have hgapT := matched_response_gap (2*K-1) as ks rc Δ W s hrc hΔ.le (by linarith) hhi
    (by rw [abs_of_nonneg has, abs_of_pos hks, ← mul_div_assoc]; exact hst') hs1 (fun i => W*wG i) sG
    (fun i => W*wR i) sR (effQ E) (effRate E) (effQ E') (effRate E') (fun i => (mul_pos hW (hwG i)).le)
    (fun i => (mul_pos hW (hwR i)).le) (hmass wG hGs).le (hmass wR hRs).le hG hR hmomW
    (fun i => by unfold effRate; rw [hr]; ring) (fun i => by unfold effRate; rw [hr']; ring)
    (fun i => by rw [hη, hwt]) (fun i => by rw [hη, hwt']) T
  have hlow : ks*W ≤ 1-(rc+Δ) := by
    have h2 : ks*W/(1-(rc+Δ)) ≤ 1 := by linarith
    rwa [div_le_one hR1] at h2
  have h2K : 2*K-1+1 = 2*K := by omega
  rw [h2K] at hgapT
  have hCle : 2*ks^2*W/((1-(rc+Δ))^(2*K)*(1-s)^2)*Δ^(2*K-1) ≤ C*Δ^(2*K-1) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlow _) (by positivity))
  have htest := reset_test_bound _ _ (C*Δ^(2*K-1)) N T (hgapT.trans (pow_le_pow_left₀ (by positivity) hCle 2)) v hv
    (1/4) (1/4) (by norm_num) S hS h0 h1
  have hpow : (C*Δ^(2*K-1))^2 = C^2*Δ^(4*K-2) := by rw [mul_pow, ← pow_mul]; congr 2; omega
  rw [hpow] at htest
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Main Theorem 5.3(iv).** Given `K ≥ 2`, `(a*, κ*)`, a center `r_c ∈ (0,1)` and a total effective weight `W̃` with
`a* + κ* W̃/(1-r_c) < 1`, there are `Δ₀ > 0` and `c > 0` such that for every half-width `Δη ∈ (0, Δ₀]` the window lies
in `(0,1)`, the uniform stability condition `a* + κ* W̃/(1-r_c-Δη) < 1` holds, and for all `σ_F > κ* σ_ξ > 0` there are
two low-impact inventory equilibria with identical primitives whose reset experiments need
`N ≥ c σ² (Δη)^{-(4K-2)}`; `c` does not depend on `Δη`, the variances or the number of recorded prices. -/
theorem main_5_3_iv (K : ℕ) (hK : 2 ≤ K) (as ks W rc : ℝ) (has : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks)
    (hW : 0 < W) (hrc : 0 < rc) (hrc1 : rc < 1) (hst : as+ks*W/(1-rc) < 1) :
    ∃ Δ₀ > 0, ∃ c > 0, ∀ Δ ∈ Ioc 0 Δ₀, 0 < rc-Δ ∧ rc+Δ < 1 ∧ as+ks*W/(1-rc-Δ) < 1 ∧
      ∀ sF sX : ℝ, 0 < sX → ks*sX < sF →
      ∃ E E' : PosEq K, HardPair as ks W rc Δ sF sX E E' ∧
        ∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ S : Set (ObservationRecord (N*T)), MeasurableSet S →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T (resetPrice E)) v).real S ≤ 1/4 →
          (gaussianRecordLaw (N*T) (p1RepeatedMean N T (resetPrice E')) v).real Sᶜ ≤ 1/4 →
          c*v/Δ^(4*K-2) ≤ N := by
  set s : ℝ := (as+ks*W/(1-rc)+1)/2 with hs
  have hs1 : s < 1 := by linarith
  have h1 : 0 < 1-rc := by linarith
  have h1a : 0 < s-as := by have : 0 < ks*W/(1-rc) := by positivity
                            linarith
  have hkW : 0 < ks*W := mul_pos hks hW
  obtain ⟨c, hc, h⟩ := main_5_3_iv_uniform K hK as ks W s has has1 hks hW hs1
  have hg : 0 < 1-rc-ks*W/(s-as) := by
    rw [sub_pos, div_lt_iff₀ h1a]
    have h2 : ks*W/(1-rc) < s-as := by linarith
    rw [div_lt_iff₀ h1] at h2; linarith
  refine ⟨min (rc/2) (1-rc-ks*W/(s-as)), lt_min (by linarith) hg, c, hc, fun Δ hΔ => ?_⟩
  have hΔ1 : Δ ≤ rc/2 := hΔ.2.trans (min_le_left _ _)
  have hΔ2 : Δ ≤ 1-rc-ks*W/(s-as) := hΔ.2.trans (min_le_right _ _)
  have hpos : 0 < ks*W/(s-as) := by positivity
  have hst2 : as+ks*W/(1-rc-Δ) ≤ s := by
    have h3 : ks*W/(1-rc-Δ) ≤ s-as := by
      rw [div_le_iff₀ (by linarith)]
      have h4 : ks*W/(s-as) ≤ 1-rc-Δ := by linarith
      rw [div_le_iff₀ h1a] at h4; linarith
    linarith
  exact ⟨by linarith, by linarith, hst2.trans_lt hs1, fun sF sX hsX hsF =>
    h rc Δ sF sX hΔ.1 (by linarith) (by linarith) hst2 hsX hsF⟩

/-- **Supplement Theorem S3.2(iv), branch and map.** In the realization `κ = κ* D` is the low-impact root when
`σ_F > κ* σ_ξ` and the high-impact root when `σ_F < κ* σ_ξ`; and for a known `D` the primitive weights are a Lipschitz
function of the effective weights and memory rates. -/
theorem supp_S3_2_iv_branch {K : ℕ} (E : PosEq K) {sF sX : ℝ} (hsF : 0 < sF) (hsX : 0 < sX) (hF : E.sF2 = sF^2)
    (hX : E.sX2 = sX^2) :
    (E.kstar*sX < sF ↔ E.κ = kappaLow E.ab E.A sF sX E.D ∧ E.κ < kappaHigh E.ab E.A sF sX E.D) ∧
    (sF < E.kstar*sX ↔ E.κ = kappaHigh E.ab E.A sF sX E.D ∧ kappaLow E.ab E.A sF sX E.D < E.κ) ∧
    ∀ (D ab r r' w w' B : ℝ), ab < D → 0 ≤ r → r ≤ D → |w'| ≤ B →
      |w*(D-r)/(D-ab)-w'*(D-r')/(D-ab)| ≤ D/(D-ab)*|w-w'|+B/(D-ab)*|r-r'| := by
  have hd : E.κ*(E.D-E.ab) = E.A*(sF^2+E.κ^2*sX^2/E.D^2)*E.D := by
    rw [← hF, ← hX, ← E.hV]; exact E.hdeal
  have hp : Primitives E.ab E.A sF sX := ⟨E.hab0, E.hab1, E.hA, hsF, hsX⟩
  refine ⟨low_impact_iff hp E.D_gt_ab E.hκ hd, high_impact_iff hp E.D_gt_ab E.hκ hd, ?_⟩
  intro D ab r r' w w' B hab hr hrD hB
  have h1 : 0 < D-ab := sub_pos.mpr hab
  have e : w*(D-r)/(D-ab)-w'*(D-r')/(D-ab) = (D-r)/(D-ab)*(w-w')+w'/(D-ab)*(r'-r) := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith) h1.le)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) h1.le) (abs_nonneg _)
  · rw [abs_mul, abs_div, abs_of_pos h1, abs_sub_comm r' r]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hB h1.le) (abs_nonneg _)

end Paper1Revision88
