import PublicationRevision90c

/-!
# Paper 1, Revision 90d: the two-population example of Main Theorem 7.3(i), and Theorem 7.3(iv)

* `main_7_3_i_example`: two populations with the same pre-cut principal root, impact, effective parameters and budget
  whose budgets after the same cut differ; the primitives are rational and there is no numerical step. It is an example
  of the printed clause; the decimal values quoted in the paper belong to other examples and are not proved here.
* `main_7_3_iv`: part (iv) with the printed search interval and the printed probability.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology Nat NNReal

namespace Paper1Revision90

universe u v

open CurrentMM (p1KappaMinus p1PostBudgetFn p1SM)
open Paper1Revision88 (Primitives kappaLow loopBudget)
open Paper1Revision33 (effectiveMass dealerImpact finiteStieltjes)

/-! ### The example: `ā = 2/5`, `A = 1/5`, `σ_F = 3/5`, `σ_ξ = 1` -/

theorem example_primitives : Primitives (2/5) (1/5) (3/5) 1 := by constructor <;> norm_num

theorem example_floor : dealerFloor (2/5) (1/5) (3/5) 1 = 16/25 := by unfold dealerFloor; norm_num

theorem example_kappa (z : ℝ) :
    kappaLow (2/5) (1/5) (3/5) 1 z = z*((z-2/5)-Real.sqrt ((z-2/5)^2-36/625))/(2/5) := by
  unfold kappaLow p1KappaMinus; norm_num

/-- The transform of one group with weight `5/8` at `3/10`. -/
theorem example_SA (z : ℝ) : p1SM Finset.univ (fun _ : Fin 1 => (5/8:ℝ)) (fun _ => 3/10) z = 5/8/(z-3/10) := by
  simp [p1SM]

/-- The transform of weights `9/16`, `15/112` at `1/10`, `1/2`. -/
theorem example_SB (z : ℝ) : p1SM Finset.univ ![(9/16:ℝ), 15/112] ![1/10, 1/2] z =
    9/16/(z-1/10)+15/112/(z-1/2) := by
  simp [p1SM, Fin.sum_univ_two]

theorem sqrt_at (y s : ℝ) (hs : 0 ≤ s) (h : y^2-36/625 = s^2) : Real.sqrt (y^2-36/625) = s := by
  rw [h]; exact Real.sqrt_sq hs

/-- The square root lies below its tangent. -/
theorem sqrt_tangent (y y0 s0 c : ℝ) (hs0 : 0 ≤ s0) (h0 : y0^2-36/625 = s0^2) (hc : s0*c = y0) (hc1 : 1 ≤ c)
    (hy : y0 ≤ y) : Real.sqrt (y^2-36/625) ≤ s0+c*(y-y0) := by
  refine Real.sqrt_le_iff.mpr ⟨by nlinarith, ?_⟩
  have h1 : 0 ≤ (c^2-1)*(y-y0)^2 := mul_nonneg (by nlinarith) (sq_nonneg _)
  nlinarith

/-- **Two populations share every pre-cut equilibrium object and differ after the cut** (Main Theorem 7.3(i), last
sentence). One group `(w, r) = (5/8, 3/10)` and two groups `(9/16, 1/10)`, `(15/112, 1/2)` face the same dealers with
`Λ₀ > 0`. `D = 4/5` is the largest pre-cut root on `(D_min, 1]` for both (every memory rate is below `D_min`), so `κ`,
`ā/D` and `κ/D` agree, and so do the pre-cut budgets. After the cut with `θ = 1464/2275` both have a largest root, and
the budgets there are different. -/
theorem main_7_3_i_example :
    ∃ (a A sF sX θ D DA DB : ℝ) (w r : Fin 1 → ℝ) (w' r' : Fin 2 → ℝ), Primitives a A sF sX ∧
      0 < (1-a)^2-4*A^2*sF^2*sX^2 ∧ (∀ i, 0 < w i) ∧ (∀ i, 0 < w' i) ∧ (∀ i, 0 < r i) ∧ (∀ i, 0 < r' i) ∧
      (∀ i, r i < dealerFloor a A sF sX) ∧ (∀ i, r' i < dealerFloor a A sF sX) ∧ θ ∈ Ioo (0:ℝ) 1 ∧
      LargestRoot a A sF sX 1 (dealerFloor a A sF sX) (p1SM Finset.univ w r) D ∧
      LargestRoot a A sF sX 1 (dealerFloor a A sF sX) (p1SM Finset.univ w' r') D ∧
      loopBudget (a/D) (kappaLow a A sF sX D/D) (effectiveMass (fun i => 1*w i) r D a) r =
        loopBudget (a/D) (kappaLow a A sF sX D/D) (effectiveMass (fun i => 1*w' i) r' D a) r' ∧
      LargestRoot a A sF sX θ (dealerFloor a A sF sX) (p1SM Finset.univ w r) DA ∧
      LargestRoot a A sF sX θ (dealerFloor a A sF sX) (p1SM Finset.univ w' r') DB ∧
      loopBudget (a/DA) (kappaLow a A sF sX DA/DA) (effectiveMass (fun i => θ*w i) r DA a) r ≠
        loopBudget (a/DB) (kappaLow a A sF sX DB/DB) (effectiveMass (fun i => θ*w' i) r' DB a) r' := by
  have hp := example_primitives
  set SA := p1SM Finset.univ (fun _ : Fin 1 => (5/8:ℝ)) (fun _ => 3/10) with hSA
  set SB := p1SM Finset.univ ![(9/16:ℝ), 15/112] ![1/10, 1/2] with hSB
  have hw' : ∀ i, 0 < (![(9/16:ℝ), 15/112]) i := by intro i; fin_cases i <;> norm_num
  have hr0' : ∀ i, 0 < (![(1/10:ℝ), 1/2]) i := by intro i; fin_cases i <;> norm_num
  have hrf' : ∀ i, (![(1/10:ℝ), 1/2]) i < dealerFloor (2/5) (1/5) (3/5) 1 := by
    rw [example_floor]; intro i; fin_cases i <;> norm_num
  have hrf : ∀ _ : Fin 1, (3/10:ℝ) < dealerFloor (2/5) (1/5) (3/5) 1 := by rw [example_floor]; norm_num
  -- the impact at the two rational points, and a lower bound to their right
  have hk1 : kappaLow (2/5) (1/5) (3/5) 1 (4/5) = 4/25 := by
    rw [example_kappa, sqrt_at _ (8/25) (by norm_num) (by norm_num)]; norm_num
  have hk2 : kappaLow (2/5) (1/5) (3/5) 1 (91/100) = 273/2000 := by
    rw [example_kappa, sqrt_at _ (9/20) (by norm_num) (by norm_num)]; norm_num
  have hlow1 (z : ℝ) (hz : 4/5 < z) : z*(2/25-1/4*(z-4/5))/(2/5) ≤ kappaLow (2/5) (1/5) (3/5) 1 z := by
    rw [example_kappa]
    have h := sqrt_tangent (z-2/5) (2/5) (8/25) (5/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith)
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by norm_num)
    linarith
  have hlow2 (z : ℝ) (hz : 91/100 < z) : z*(3/50-2/15*(z-91/100))/(2/5) ≤ kappaLow (2/5) (1/5) (3/5) 1 z := by
    rw [example_kappa]
    have h := sqrt_tangent (z-2/5) (51/100) (9/20) (17/15) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith)
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by norm_num)
    linarith
  have hA1 : LargestRoot (2/5) (1/5) (3/5) 1 1 (dealerFloor (2/5) (1/5) (3/5) 1) SA (4/5) := by
    refine ⟨⟨by rw [example_floor]; norm_num, by norm_num, by unfold postCutF; rw [hk1, hSA, example_SA]; norm_num⟩, ?_⟩
    rintro z ⟨-, hz1, hz0⟩
    by_contra hcon
    have hz := not_le.mp hcon
    have h := hlow1 z hz
    unfold postCutF at hz0
    rw [hSA, example_SA, one_mul] at hz0
    have hd : 0 < z-3/10 := by linarith
    have h2 : z-1+z*(2/25-1/4*(z-4/5))/(2/5)*(5/8/(z-3/10)) ≤ 0 := by
      rw [← hz0]; gcongr
    have e : z-1+z*(2/25-1/4*(z-4/5))/(2/5)*(5/8/(z-3/10)) =
        (z-4/5)*(39/64*z-3/8)/(z-3/10) := by
      have hi := mul_inv_cancel₀ hd.ne'
      simp only [div_eq_mul_inv (b := z-3/10)]
      linear_combination (-(z-1))*hi
    rw [e] at h2
    have : 0 < (z-4/5)*(39/64*z-3/8)/(z-3/10) :=
      div_pos (mul_pos (by linarith) (by linarith)) hd
    linarith
  have hB1 : LargestRoot (2/5) (1/5) (3/5) 1 1 (dealerFloor (2/5) (1/5) (3/5) 1) SB (4/5) := by
    refine ⟨⟨by rw [example_floor]; norm_num, by norm_num, by unfold postCutF; rw [hk1, hSB, example_SB]; norm_num⟩, ?_⟩
    rintro z ⟨-, hz1, hz0⟩
    by_contra hcon
    have hz := not_le.mp hcon
    have h := hlow1 z hz
    unfold postCutF at hz0
    rw [hSB, example_SB, one_mul] at hz0
    have hd1 : 0 < z-1/10 := by linarith
    have hd2 : 0 < z-1/2 := by linarith
    have h2 : z-1+z*(2/25-1/4*(z-4/5))/(2/5)*(9/16/(z-1/10)+15/112/(z-1/2)) ≤ 0 := by
      rw [← hz0]; gcongr
    have e : z-1+z*(2/25-1/4*(z-4/5))/(2/5)*(9/16/(z-1/10)+15/112/(z-1/2)) =
        (z-4/5)*(253/448*z^2-61/128*z+1/16)/((z-1/10)*(z-1/2)) := by
      have hi := mul_inv_cancel₀ hd1.ne'
      have hj := mul_inv_cancel₀ hd2.ne'
      simp only [div_eq_mul_inv (b := z-1/10), div_eq_mul_inv (b := z-1/2), div_eq_mul_inv (b := (z-1/10)*(z-1/2)),
        mul_inv]
      linear_combination (-(z-1)*(z-1/2)*(z-1/2)⁻¹-z*(2/25-1/4*(z-4/5))/(2/5)*(15/112)*(z-1/2)⁻¹)*hi+
        (-(z-1)-z*(2/25-1/4*(z-4/5))/(2/5)*(9/16)*(z-1/10)⁻¹)*hj
    rw [e] at h2
    have : 0 < (z-4/5)*(253/448*z^2-61/128*z+1/16)/((z-1/10)*(z-1/2)) :=
      div_pos (mul_pos (by linarith) (by nlinarith)) (mul_pos hd1 hd2)
    linarith
  have hA2 : LargestRoot (2/5) (1/5) (3/5) 1 (1464/2275) (dealerFloor (2/5) (1/5) (3/5) 1) SA (91/100) := by
    refine ⟨⟨by rw [example_floor]; norm_num, by norm_num, by unfold postCutF; rw [hk2, hSA, example_SA]; norm_num⟩, ?_⟩
    rintro z ⟨-, hz1, hz0⟩
    by_contra hcon
    have hz := not_le.mp hcon
    have h := hlow2 z hz
    unfold postCutF at hz0
    rw [hSA, example_SA] at hz0
    have hd : 0 < z-3/10 := by linarith
    have h2 : z-1+1464/2275*(z*(3/50-2/15*(z-91/100))/(2/5))*(5/8/(z-3/10)) ≤ 0 := by
      rw [← hz0]; gcongr
    have e : z-1+1464/2275*(z*(3/50-2/15*(z-91/100))/(2/5))*(5/8/(z-3/10)) =
        (z-91/100)*(394/455*z-30/91)/(z-3/10) := by
      have hi := mul_inv_cancel₀ hd.ne'
      simp only [div_eq_mul_inv (b := z-3/10)]
      linear_combination (-(z-1))*hi
    rw [e] at h2
    have : 0 < (z-91/100)*(394/455*z-30/91)/(z-3/10) :=
      div_pos (mul_pos (by linarith) (by linarith)) hd
    linarith
  have hr1' : ∀ i, (![(1/10:ℝ), 1/2]) i < 1 := fun i => (hrf' i).trans (by rw [example_floor]; norm_num)
  obtain ⟨DB, hDB, hlt, -⟩ := (main_7_3_ii hp two_pos hw' hr1' le_rfl fun i => (hrf' i).le).2.1 1 (1464/2275) (4/5)
    (by norm_num) (by norm_num) hB1.1.1 (by norm_num) hB1.1.2.2
  have hfl := example_floor
  have bud {K : ℕ} (w r : Fin K → ℝ) (θ D : ℝ) (hr : ∀ i, r i < dealerFloor (2/5) (1/5) (3/5) 1)
      (hD : LargestRoot (2/5) (1/5) (3/5) 1 θ (dealerFloor (2/5) (1/5) (3/5) 1) (p1SM Finset.univ w r) D)
      (hS : p1SM Finset.univ w r D ≠ 0) :=
    budget_at_root hp ((floor_gt hp).trans hD.1.1) (fun i => ((hr i).trans hD.1.1).ne)
      (fun i => ((hr i).trans (by rw [hfl]; norm_num)).ne) hS hD.1.2.2
  have hSApos : SA (91/100) = 125/122 := by rw [hSA, example_SA]; norm_num
  have hSA1 : SA 1 = 25/28 := by rw [hSA, example_SA]; norm_num
  have hSB1 : SB 1 = 25/28 := by rw [hSB, example_SB]; norm_num
  have hSAD : SA (4/5) = 5/4 := by rw [hSA, example_SA]; norm_num
  have hSBD : SB (4/5) = 5/4 := by rw [hSB, example_SB]; norm_num
  have hDB1 := hDB.1.2.1
  have hSBpos : 0 < SB DB := by
    rw [hSB, example_SB]
    exact add_pos (div_pos (by norm_num) (by linarith)) (div_pos (by norm_num) (by linarith))
  refine ⟨2/5, 1/5, 3/5, 1, 1464/2275, 4/5, 91/100, DB, fun _ => 5/8, fun _ => 3/10, ![9/16, 15/112], ![1/10, 1/2],
    hp, by norm_num, fun _ => by norm_num, hw', fun _ => by norm_num, hr0', hrf, hrf', by norm_num, hA1, hB1, ?_, hA2,
    hDB, ?_⟩
  · rw [bud _ _ 1 _ hrf hA1 (by rw [← hSA, hSAD]; norm_num), bud _ _ 1 _ hrf' hB1 (by rw [← hSB, hSBD]; norm_num)]
    unfold p1PostBudgetFn
    rw [← hSA, ← hSB, hSA1, hSB1, hSAD, hSBD]
  · rw [bud _ _ _ _ hrf hA2 (by rw [← hSA, hSApos]; norm_num), bud _ _ _ _ hrf' hDB hSBpos.ne']
    unfold p1PostBudgetFn
    rw [← hSA, ← hSB, hSA1, hSB1, hSApos]
    intro heq
    have hroot : DB-1+1464/2275*kappaLow (2/5) (1/5) (3/5) 1 DB*SB DB = 0 := hDB.1.2.2
    rw [example_kappa] at hroot
    set y := DB-2/5 with hy
    have hsq := Real.sq_sqrt (show 0 ≤ y^2-36/625 by nlinarith)
    set s := Real.sqrt (y^2-36/625) with hs
    have hy0 : 0 < y := by linarith
    have hDB0 : 0 < DB := by linarith
    -- equal budgets fix `S_B(D_B)` in terms of `D_B`
    have h1 : y = DB*SB DB*(51/91*(122/125)) := by
      have h3 : (1-2/5/DB)*(25/28)/SB DB = (1-2/5/(91/100))*(25/28)/(125/122) := by linarith
      rw [div_eq_iff hSBpos.ne'] at h3
      have h4 : DB*(1-2/5/DB) = y := by rw [hy]; field_simp
      have h5 : 1-2/5/DB = 51/91*(122/125)*SB DB := by linarith
      rw [← h4, h5]; ring
    have h2 : (y-s)*y = 17/50*(3/5-y) := by
      have h3 : 1464/2275*(DB*(y-s)/(2/5))*SB DB = 3/5-y := by linarith [hroot, hy]
      have h4 : (y-s)*(DB*SB DB) = (3/5-y)*(2275/1464*(2/5)) := by rw [← h3]; ring
      calc (y-s)*y = (y-s)*(DB*SB DB)*(51/91*(122/125)) := by nth_rewrite 2 [h1]; ring
        _ = 17/50*(3/5-y) := by rw [h4]; ring
    have h3 : (y^2-36/625)*y^2 = (y^2-17/50*(3/5-y))^2 := by
      have : s*y = y^2-17/50*(3/5-y) := by linarith
      rw [← this, mul_pow, hsq]
    have h4 : (y-51/100)*(17/25*y^2+14/125*y-51/625) = 0 := by linear_combination (-1)*h3
    have h5 : 0 < 17/25*y^2+14/125*y-51/625 := by nlinarith
    have h6 : y = 51/100 := by
      have := (mul_eq_zero.mp h4).resolve_right h5.ne'
      linarith
    have h7 : DB = 91/100 := by linarith
    rw [h7, hSB, example_SB] at h1
    rw [h6] at h1
    norm_num at h1

/-! ### Part (iv) -/

open Paper1Revision34 (fitOrder)
open Paper1Revision40 (errorCutFromRecord)
open Paper1Revision82 (StationaryPath)
open Paper1Revision84 (CutClass GaussianShocks errorRecord cutBudget)

/-- The true budget in `main_7_3_iv` is the formula of part (i). -/
theorem cutBudget_eq {ι : Type*} (a : ℝ) (s : Finset ι) (w r : ι → ℝ) (R : ℝ) (hS : finiteStieltjes s w r R ≠ 0) :
    cutBudget a s w r R = 1-(1-a/R)*finiteStieltjes s w r 1/finiteStieltjes s w r R := by
  unfold cutBudget Paper1Revision32.priceCutBudget
  by_cases hR : R = 0
  · subst hR; simp
  · field_simp

/-- **Main Theorem 7.3(iv)** for finite populations, with the printed search interval `[max(D_min, r̄) + μ, 1]` and the
printed probability. `C` and the threshold for the record length are fixed before the probability space, the
population (any finite number of groups), the roots and the offset of the record. `CutClass` collects the printed
conditions on the population; the hypothesis on `D` is that it is a root of `F(·; 1)`, which the principal root is. -/
theorem main_7_3_iv {a A sF sX : ℝ} (hp : Primitives a A sF sX) {θ rbar μ δ₁ ν Wmin Wbar m β : ℝ} {q : ℝ≥0}
    (hθ : θ ∈ Icc (0:ℝ) 1) (hr : 0 < rbar) (hμ : 0 < μ) (hδ₁ : 0 < δ₁) (hν : 0 < ν)
    (hWmin : 0 < Wmin) (hW : Wmin ≤ Wbar) (hm : 0 < m) (hq : 0 < q) (hβ : 0 < β) (hβ1 : β < 1/2)
    (hrμ : rbar+μ < 1) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∃ hl : 0 < fitOrder rbar n,
      ∀ {Ω : Type v} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {ι : Type u} (s : Finset ι)
        (w r : ι → ℝ) (D R : ℝ) (ξ H x : ℤ → Ω → ℝ) (u : ι → ℤ → Ω → ℝ) (offset : ℤ),
      CutClass a (2*A*sF*sX) (2*A*sF^2) θ rbar (max (dealerFloor a A sF sX) rbar+μ) δ₁ ν Wmin Wbar m s w r D R →
      StationaryPath P s w r a (dealerImpact a (2*A*sF*sX) (2*A*sF^2) D) D ξ H x u → GaussianShocks P ξ q →
      1-2*β ≤ P.real {ω | ∃ est, errorCutFromRecord n (fitOrder rbar n) hl (errorRecord x n offset ω) a θ
          (max (dealerFloor a A sF sX) rbar+μ) (dealerImpact a (2*A*sF*sX) (2*A*sF^2)) = some est ∧
        |est-cutBudget a s w r R| ≤
          C*Real.log n*(n:ℝ)^(-(Real.log ((rbar+μ)/rbar)/Real.log (1/rbar))/2)} := by
  have hA := hp.A0
  have hF := hp.F0
  have hX := hp.X0
  have ht : 0 < 2*A*sF*sX := by positivity
  have hc : 0 < 2*A*sF^2 := by positivity
  set f := max (dealerFloor a A sF sX) rbar+μ with hf
  have hfa : a+2*A*sF*sX < f := by
    have : a+2*A*sF*sX ≤ max (dealerFloor a A sF sX) rbar := le_max_left _ _
    linarith
  have hfr : rbar+μ ≤ f := by have := le_max_right (dealerFloor a A sF sX) rbar; linarith
  rcases lt_or_ge f 1 with hf1 | hf1
  · obtain ⟨J, hJ, hev⟩ := Paper1Revision85.error_rate_on_equilibrium.{u, v} a (2*A*sF*sX) (2*A*sF^2) θ rbar μ f δ₁ ν
      Wmin Wbar m (2*β) q hp.a0 ht hc hθ.1 hr hf1 hfa hfr hμ hδ₁ hν hWmin hW hm hq (by linarith) (by linarith)
    refine ⟨J, hJ, hev.mono fun n hn => ?_⟩
    obtain ⟨hl, hn⟩ := hn
    refine ⟨hl, ?_⟩
    intro Ω _ P _ ι s w r D R ξ H x u offset hcl hpath hξ
    have h1 := hn P s w r D R ξ H x u offset hcl hpath hξ
    set E := {ω | ∃ est, errorCutFromRecord n (fitOrder rbar n) hl (errorRecord x n offset ω) a θ f
      (dealerImpact a (2*A*sF*sX) (2*A*sF^2)) = some est ∧ |est-cutBudget a s w r R| ≤
        J*Real.log n*(n:ℝ)^(-(Real.log ((rbar+μ)/rbar)/Real.log (1/rbar))/2)} with hE
    have h2 : P.real univ ≤ P.real E+P.real Eᶜ := by
      rw [← union_compl_self E]; exact measureReal_union_le _ _
    rw [probReal_univ] at h2
    have h3 : P.real Eᶜ ≤ 2*β := h1
    linarith
  · -- the class is empty when the search interval has no interior
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with n hn
    refine ⟨(Paper1Revision34.fit_order_bounds rbar n hr (by linarith) hn).1, ?_⟩
    intro Ω _ P _ ι s w r D R ξ H x u offset hcl hpath hξ
    exfalso
    have hD : D = 1 := le_antisymm hcl.root_mem.2 (hf1.trans hcl.root_mem.1)
    have hroot := hcl.root
    rw [hD, sub_self, zero_add] at hroot
    have h1 : 0 < dealerImpact a (2*A*sF*sX) (2*A*sF^2) 1 := by
      have : f ≤ 1 := hcl.root_mem.1.trans hcl.root_mem.2
      rw [Paper1Revision88.dealerImpact_eq_kappaLow hp (by linarith)]
      exact CurrentMM.p1_kappaMinus_pos a A _ _ 1 hA (by positivity) (by positivity) one_pos hp.a1
    have h2 := (Paper1Revision33.finite_stieltjes_mass_bounds s w r rbar μ 1 hμ hrμ.le le_rfl hcl.weight hcl.memory).1
    have h3 : 0 < finiteStieltjes s w r 1 := hWmin.trans_le (hcl.mass_low.trans h2)
    exact (mul_pos h1 h3).ne' hroot

end Paper1Revision90
