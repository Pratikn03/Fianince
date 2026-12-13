import PublicationRevision84
import PublicationRevision95c1
import PublicationRevision95g3

/-!
# Paper 1, Revision 95G, part 4: the fold of Proposition T21.1(iii) and the slope condition of Main Theorem 7.3(iv)

The slope condition of Main Theorem 7.3(iv) is on `F(·; θ)`, the dealer equation after the cut, and the proposition
fixes `0 < θ < 1`. Equality in (eq:rootslope) makes the slope of `F(·; 1)` vanish at `D`. It does not make the slope
condition fail: `F(z; θ) = (1 - θ)(z - 1) + θ F(z; 1)` and `F(·; 1)` is convex.

* `slope_after_cut`: if the slope of `F(·; 1)` at `D` is nonnegative, that of `F(·; θ)` is at least `1 - θ` on `[D, 1]`.
* `fold_slope_condition`: so at a fold the slope condition holds for every `θ < 1`, with `ν = 1 - θ` and `δ₁ = D_θ - D`.
* `fold_in_class`: at a fold, without a group of memory zero, the population is in the class of Theorem 7.3(iv).
* `fold_counterexample`: the fold of the printed example, with `θ = 1/2`, meets every hypothesis of Theorem 7.3(iv).
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

namespace Paper1Revision95G

open CurrentMM (p1KappaMinus p1SM)
open Paper1Revision88 (Primitives kappaLow dealerImpact_eq_kappaLow)
open Paper1Revision90 (postCutF LargestRoot dealerFloor)
open Paper1Revision33 (effectiveMass finiteStieltjes dealerImpact)
open Paper1Revision84 (CutClass GaussianShocks equilibrium_process_exists)
open Paper1Revision82 (StationaryPath)
open Paper1Revision95C (FragilityData Adm Dlow)
open Paper1Revision55a (fragG)

/-- `κ_-(z) ∑ w_i/(z - r_i)` is convex on `[D, 1]` (from Theorem S8.1). -/
theorem feedback_convex {N : ℕ} (hN : 0 < N) {a A sF sX D : ℝ} (hp : Primitives a A sF sX) {w r : Fin N → ℝ}
    (hw : ∀ i, 0 < w i) (hr0 : ∀ i, 0 ≤ r i) (hr : ∀ i, r i < D) (hD : dealerFloor a A sF sX < D) (hD1 : D < 1) :
    ConvexOn ℝ (Icc D 1) (fun z => kappaLow a A sF sX z*∑ i, w i/(z-r i)) := by
  have hA := hp.A0
  have hF := hp.F0
  have hX := hp.X0
  have hpos : 0 < 2*A*sF*sX := by positivity
  unfold dealerFloor at hD
  have hdata : FragilityData A sF sX a w r := by
    refine ⟨hN, hA, hF, hX, hp.a0, hp.a1, hw, hr0, fun i => (hr i).trans hD1, ?_⟩
    have e : (1-a)^2-4*A^2*sF^2*sX^2 = (1-a-2*A*sF*sX)*(1-a+2*A*sF*sX) := by ring
    rw [e]; exact mul_pos (by linarith) (by linarith [hp.a1])
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := r)
  have hlow : Dlow A sF sX a r < D := max_lt hD (by rw [← hj]; exact hr j)
  exact hdata.g_convex.convexOn.subset (fun z hz => ⟨hlow.trans_le hz.1, hz.2⟩) (convex_Icc D 1)

section General

variable {K : ℕ} {E : Economy K} {D : ℝ}

/-- `F(·; 1)` is convex on `[D, 1]`, with or without a group of memory zero. -/
theorem dealer_convex (h : E.Admissible) (hD : E.IsRoot 1 D) : ConvexOn ℝ (Icc D 1) (E.F 1) := by
  obtain ⟨-, hD0, hr, -, -, -, -⟩ := root_basic h hD.1
  obtain ⟨-, -, hD1, -, -⟩ := atoms_facts h hD
  have hfl : dealerFloor E.a E.A E.sF E.sX < D := (le_max_left _ _).trans_lt hD.1
  have hg : ConvexOn ℝ (Icc D 1) (fun z => kappaLow E.a E.A E.sF E.sX z*E.S z) := by
    rcases h.w0.eq_or_lt with h0 | h0
    · refine (feedback_convex h.K0 h.prim h.wpos (fun i => (h.r0 i).le) hr hfl hD1).congr fun z _ => ?_
      simp only [E.S_eq, ← h0, zero_div, zero_add]
    · refine feedback_convex (Nat.succ_pos K) h.prim (w := E.weights) (r := E.rates) (fun i => ?_) (fun i => ?_)
        (fun i => ?_) hfl hD1
      · unfold Economy.weights; refine Fin.cases ?_ (fun j => ?_) i
        · simpa using h0
        · simpa using h.wpos j
      · unfold Economy.rates; refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · simpa using (h.r0 j).le
      · unfold Economy.rates; refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hD0
        · simpa using hr j
  have hl : ConvexOn ℝ (Icc D 1) (fun z : ℝ => z-1) :=
    (convexOn_id (convex_Icc D 1)).sub (concaveOn_const 1 (convex_Icc D 1))
  refine (hl.add hg).congr fun z _ => ?_
  simp only [Pi.add_apply, Economy.F, postCutF, one_mul]

/-- The slope after a cut: `∂ F(z; θ) = (1 - θ) + θ ∂ F(z; 1)`. -/
theorem deriv_after_cut (h : E.Admissible) {z : ℝ} (hz : E.low < z) (θ : ℝ) :
    deriv (E.F θ) z = (1-θ)+θ*deriv (E.F 1) z := by
  have h1 := (dealer_differentiableAt (θ := 1) h hz).hasDerivAt
  have e : E.F θ = fun x => (1-θ)*(x-1)+θ*E.F 1 x := by
    funext x; simp only [Economy.F, postCutF]; ring
  have h2 := (((hasDerivAt_id' z).sub_const 1).const_mul (1-θ)).add (h1.const_mul θ)
  rw [mul_one] at h2
  rw [e]
  exact h2.deriv

/-- **The slope after a cut.** If the slope of `F(·; 1)` at the pre-cut root `D` is nonnegative, the slope of `F(·; θ)`,
`0 ≤ θ ≤ 1`, is at least `1 - θ` on `[D, 1]`. -/
theorem slope_after_cut (h : E.Admissible) (hD : E.IsRoot 1 D) (hs : 0 ≤ deriv (E.F 1) D) {θ : ℝ} (hθ : 0 ≤ θ)
    {z : ℝ} (hz : z ∈ Icc D 1) : 1-θ ≤ deriv (E.F θ) z := by
  have hmono := (dealer_convex h hD).monotoneOn_deriv fun x hx => dealer_differentiableAt h (hD.1.trans_le hx.1)
  have h1 := hmono ⟨le_rfl, hD.2.1⟩ hz hz.1
  rw [deriv_after_cut h (hD.1.trans_le hz.1)]
  have := mul_nonneg hθ (hs.trans h1)
  linarith

/-- **At a fold the slope condition of Main Theorem 7.3(iv) holds for every `0 ≤ θ < 1`.** `D` is a root of `F(·; 1)`
with zero slope and `D ≥ max(D_min, r̄) + μ`; `D_θ` is the principal root of `F(·; θ)`. Then the slope of `F(·; θ)` at
`D` is `1 - θ`, `D_θ > D`, and with `δ₁ = D_θ - D > 0` and `ν = 1 - θ > 0`: `D_θ - δ₁ ≥ max(D_min, r̄) + μ` and
`∂ F(·; θ) ≥ ν` on `[D_θ - δ₁, 1]`. -/
theorem fold_slope_condition (h : E.Admissible) (hD : E.IsRoot 1 D) (hfold : HasDerivAt (E.F 1) 0 D) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) {rbar μ : ℝ} (hμ : max (dealerFloor E.a E.A E.sF E.sX) rbar+μ ≤ D) {Dθ : ℝ}
    (hDθ : E.IsPrincipal θ Dθ) :
    deriv (E.F θ) D = 1-θ ∧ 0 < 1-θ ∧ 0 < Dθ-D ∧
      max (dealerFloor E.a E.A E.sF E.sX) rbar+μ ≤ Dθ-(Dθ-D) ∧
      ∀ z ∈ Icc (Dθ-(Dθ-D)) 1, 1-θ ≤ deriv (E.F θ) z := by
  have hlt : D < Dθ := by
    rcases hθ.eq_or_lt with h0 | h0
    · have h1 := hDθ.1.2.2
      rw [← h0] at h1
      unfold postCutF at h1
      have := (atoms_facts h hD).2.2.1
      linarith
    · linarith [((isPrincipal_iff_cutRoot h hD h0 hθ1 Dθ).mp hDθ).1.1]
  refine ⟨by rw [deriv_after_cut h hD.1, hfold.deriv]; ring, by linarith, by linarith, by linarith, fun z hz => ?_⟩
  rw [sub_sub_cancel] at hz
  exact slope_after_cut h hD hfold.deriv.ge hθ hz

/-- **A fold is in the class of Main Theorem 7.3(iv).** Without a group of memory zero, with rates at most `r̄`, total
weight in `[W_min, W̄]`, effective budget at most `1 - m` and `D ≥ max(D_min, r̄) + μ`, the population at a fold meets
the conditions `CutClass` of Theorem 7.3(iv) at every cut `0 ≤ θ < 1`, with `δ₁ = D_θ - D` and `ν = 1 - θ`. -/
theorem fold_in_class (h : E.Admissible) (h0 : E.w0 = 0) (hD : E.IsRoot 1 D) (hfold : HasDerivAt (E.F 1) 0 D) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ < 1) {rbar μ Wmin Wbar m : ℝ}
    (hμ : max (dealerFloor E.a E.A E.sF E.sX) rbar+μ ≤ D) (hr : ∀ i, E.r i ≤ rbar) (hW : Wmin ≤ ∑ i, E.w i)
    (hW' : ∑ i, E.w i ≤ Wbar) (hb : E.budget 1 D ≤ 1-m) {Dθ : ℝ} (hDθ : E.IsPrincipal θ Dθ) :
    CutClass E.a (2*E.A*E.sF*E.sX) (2*E.A*E.sF^2) θ rbar (max (dealerFloor E.a E.A E.sF E.sX) rbar+μ) (Dθ-D) (1-θ)
      Wmin Wbar m Finset.univ E.w E.r D Dθ := by
  obtain ⟨-, -, hδ, hfl, hsl⟩ := fold_slope_condition h hD hfold hθ hθ1 hμ hDθ
  have hS (z : ℝ) : finiteStieltjes Finset.univ E.w E.r z = E.S z := by
    rw [E.S_eq, h0, zero_div, zero_add]; rfl
  have hfloor : dealerFloor E.a E.A E.sF E.sX < D := (le_max_left _ _).trans_lt hD.1
  have hI (z : ℝ) (hz : D ≤ z) : dealerImpact E.a (2*E.A*E.sF*E.sX) (2*E.A*E.sF^2) z = kappaLow E.a E.A E.sF E.sX z :=
    dealerImpact_eq_kappaLow h.prim (hfloor.le.trans hz)
  refine ⟨⟨hμ, hD.2.1⟩, ⟨by linarith, hDθ.1.2.1⟩, hfl, hW, hW', fun i _ => (h.wpos i).le,
    fun i _ => ⟨(h.r0 i).le, hr i⟩, ?_, ?_, fun z hz => ?_, ?_⟩
  · rw [hS, hI D le_rfl]
    have := hD.2.2
    simpa only [Economy.F, postCutF, one_mul] using this
  · rw [hS, hI Dθ (by linarith)]
    exact hDθ.1.2.2
  · rw [interior_Icc, sub_sub_cancel] at hz
    have he : (fun x => x-1+θ*dealerImpact E.a (2*E.A*E.sF*E.sX) (2*E.A*E.sF^2) x*
        finiteStieltjes Finset.univ E.w E.r x) =ᶠ[𝓝 z] E.F θ := by
      filter_upwards [lt_mem_nhds hz.1] with x hx
      rw [hS, hI x hx.le]; rfl
    rw [he.deriv_eq]
    exact hsl z (by rw [sub_sub_cancel]; exact ⟨hz.1.le, hz.2.le⟩)
  · refine le_of_eq_of_le ?_ hb
    rw [hI D le_rfl]
    unfold Economy.budget Paper1Revision88.loopBudget finiteStieltjes Economy.weights Economy.rates effectiveMass
    rw [Fin.sum_univ_succ]
    simp [h0]

end General

/-! ## The fold of the printed example -/

/-- `ā = r = 0.20`, `w = 0.15`, `σ_ξ = 1`, `σ_F = ϱ = √(15/7)`, `A = 0.60/(1 + ϱ²) = 21/110`; no trader of memory
zero. -/
noncomputable def foldEconomy : Economy 1 :=
  ⟨1/5, 21/110, Real.sqrt (15/7), 1, 0, fun _ => 3/20, fun _ => 1/5⟩

theorem foldEconomy_facts : foldEconomy.Admissible ∧ foldEconomy.Generates exampleLaw (4/5) ∧
    foldEconomy.sF/foldEconomy.innov (4/5) = Real.sqrt (15/7) ∧
    dealerFloor foldEconomy.a foldEconomy.A foldEconomy.sF foldEconomy.sX ≤ 39/50 := by
  have hq : Real.sqrt (15/7)^2 = 15/7 := Real.sq_sqrt (by norm_num)
  have hq0 : 0 < Real.sqrt (15/7) := Real.sqrt_pos.mpr (by norm_num)
  have hq1 : Real.sqrt (15/7) ≤ 3/2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hadm : foldEconomy.Admissible :=
    ⟨⟨by norm_num [foldEconomy], by norm_num [foldEconomy], by norm_num [foldEconomy], hq0, by norm_num [foldEconomy]⟩,
      one_pos, le_rfl, fun _ => by norm_num [foldEconomy], fun _ => by norm_num [foldEconomy],
      fun _ => by norm_num [foldEconomy]⟩
  have hfl : dealerFloor foldEconomy.a foldEconomy.A foldEconomy.sF foldEconomy.sX ≤ 39/50 := by
    change 1/5+2*(21/110)*Real.sqrt (15/7)*1 ≤ 39/50
    linarith
  have himp : foldEconomy.impact (4/5) = 4/5 := by
    change 4/5*((4/5-1/5)-Real.sqrt ((4/5-1/5)^2-4*(21/110)^2*Real.sqrt (15/7)^2*1^2))/(2*(21/110)*1^2) = 4/5
    rw [hq, show ((4/5-1/5)^2-4*(21/110)^2*(15/7)*1^2 : ℝ) = (12/55)^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hin : foldEconomy.innov (4/5) = 1 := by
    unfold Economy.innov; rw [himp]; norm_num [foldEconomy]
  have hmz : foldEconomy.massZero (4/5) = 1/4 := by
    unfold Economy.massZero; rw [himp]; norm_num [foldEconomy]
  have hat (i : Fin 1) : foldEconomy.atom (4/5) i = 3/20 := by
    unfold Economy.atom; rw [himp]; norm_num [foldEconomy]
  have hroot : foldEconomy.IsRoot 1 (4/5) := by
    refine ⟨max_lt (by linarith) ?_, by norm_num, ?_⟩
    · have : (⨆ i, foldEconomy.r i) = 1/5 := by simp [foldEconomy]
      rw [this]; norm_num
    · have e1 : foldEconomy.F 1 (4/5) = 4/5-1+foldEconomy.impact (4/5)*foldEconomy.S (4/5) := by
        unfold Economy.F postCutF Economy.impact; ring
      rw [e1, himp, Economy.S_eq]
      norm_num [foldEconomy]
  refine ⟨hadm, ⟨hadm, hroot, fun j => ?_, hin⟩, by rw [hin, div_one]; rfl, hfl⟩
  rw [Economy.tap_eq, hmz]
  simp only [hat]
  rfl

/-- **The words "at which the slope condition of Main Theorem 7.3(iv) fails" are false for the cuts of the
proposition.** The printed example at `ϱ = √(15/7)`: the pair `(0.20, ϱ)` is a compatible candidate, (eq:rootslope)
holds with equality,
`D = 0.80` is the principal root of `F(·; 1)` and its slope there is zero, a fold. At `θ = 1/2` there is a principal
root `D_θ > D`, and every condition of Theorem 7.3(iv) on the population holds (`CutClass`), with `r̄ = 0.20`,
`μ = 0.02`, `δ₁ = D_θ - D`, `ν = 1/2`, total weight `0.15` and margin `1/2` for the budget; stationary equilibrium
processes with Gaussian shocks exist. -/
theorem fold_counterexample :
    exampleLaw.Compatible (1/5) (Real.sqrt (15/7)) ∧
    Paper1Revision95D.rootSlope exampleLaw.φ0 exampleLaw.c exampleLaw.r (1/5) (Real.sqrt (15/7)) = 0 ∧
    foldEconomy.Generates exampleLaw (4/5) ∧ foldEconomy.IsPrincipal 1 (4/5) ∧ HasDerivAt (foldEconomy.F 1) 0 (4/5) ∧
    ∃ Dθ, foldEconomy.IsPrincipal (1/2) Dθ ∧ 4/5 < Dθ ∧
      (∀ z ∈ Icc (Dθ-(Dθ-4/5)) 1, 1/2 ≤ deriv (foldEconomy.F (1/2)) z) ∧
      CutClass foldEconomy.a (2*foldEconomy.A*foldEconomy.sF*foldEconomy.sX) (2*foldEconomy.A*foldEconomy.sF^2) (1/2)
        (1/5) (max (dealerFloor foldEconomy.a foldEconomy.A foldEconomy.sF foldEconomy.sX) (1/5)+1/50) (Dθ-4/5) (1/2)
        (3/20) (3/20) (1/2) Finset.univ foldEconomy.w foldEconomy.r (4/5) Dθ ∧
      ∀ q : ℝ≥0, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (ξ H x : ℤ → Ω → ℝ) (u : Fin 1 → ℤ → Ω → ℝ), GaussianShocks P ξ q ∧
          StationaryPath P Finset.univ foldEconomy.w foldEconomy.r foldEconomy.a
            (dealerImpact foldEconomy.a (2*foldEconomy.A*foldEconomy.sF*foldEconomy.sX)
              (2*foldEconomy.A*foldEconomy.sF^2) (4/5)) (4/5) ξ H x u := by
  obtain ⟨hadm, hg, hϱ, hfl⟩ := foldEconomy_facts
  have hq : Real.sqrt (15/7)^2 = 15/7 := Real.sq_sqrt (by norm_num)
  have hq1 : 1 < Real.sqrt (15/7) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφ : exampleLaw.φ0 = 2/5 := by norm_num [exampleLaw, RecordLaw.φ0]
  have hslope : Paper1Revision95D.rootSlope exampleLaw.φ0 exampleLaw.c exampleLaw.r (1/5) (Real.sqrt (15/7)) = 0 := by
    unfold Paper1Revision95D.rootSlope
    rw [hφ, hq]
    norm_num [exampleLaw]
  have ha : foldEconomy.a = 1/5 := rfl
  have hfold := appendix_T21_1_iii_fold exampleLaw_valid hg
  rw [ha, hϱ, hslope] at hfold
  have hcand : exampleLaw.Candidate (1/5) (Real.sqrt (15/7)) := by
    refine ⟨hq1, ?_, ?_⟩
    · rw [hφ, show (⨆ i, exampleLaw.r i) = 1/5 by simp [exampleLaw]]; norm_num
    · unfold RecordLaw.aMax; rw [hφ]; norm_num [exampleLaw]
  have hp := (hfold.2 rfl).1
  obtain ⟨Dθ, hDθ⟩ := (appendix_T21_1_iii_reduction exampleLaw_valid (by norm_num : (0:ℝ) < 1/2) (by norm_num) hg).1
  have hμ : max (dealerFloor foldEconomy.a foldEconomy.A foldEconomy.sF foldEconomy.sX) (1/5)+1/50 ≤ (4/5 : ℝ) := by
    have := max_le hfl (by norm_num : (1/5:ℝ) ≤ 39/50)
    linarith
  obtain ⟨-, -, hlt, -, hsl⟩ := fold_slope_condition hadm hg.root hfold.1 (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) hμ hDθ
  have hsum : ∑ i, foldEconomy.w i = 3/20 := by simp [foldEconomy]
  have hbud : foldEconomy.budget 1 (4/5) ≤ 1-1/2 := by
    have himp : foldEconomy.impact (4/5)/(4/5) = 1 := by
      have := hg.innov
      unfold Economy.innov at this
      simpa [foldEconomy, exampleLaw] using this
    unfold Economy.budget Paper1Revision88.loopBudget
    change foldEconomy.a/(4/5)+foldEconomy.impact (4/5)/(4/5)*_ ≤ _
    rw [himp]
    unfold Economy.weights Economy.rates effectiveMass
    rw [Fin.sum_univ_succ]
    norm_num [foldEconomy]
  have hcl := fold_in_class hadm rfl hg.root hfold.1 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hμ
    (fun _ => le_rfl) hsum.ge hsum.le hbud hDθ
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at hcl hsl
  refine ⟨⟨hcand, 1, foldEconomy, _, hg, ha, hϱ, hp⟩, hslope, hg, hp, hfold.1, Dθ, hDθ, by linarith, hsl, hcl,
    fun q => ?_⟩
  have hA := hadm.prim.A0
  have hF := hadm.prim.F0
  have hX := hadm.prim.X0
  have hfl' : foldEconomy.a+2*foldEconomy.A*foldEconomy.sF*foldEconomy.sX ≤
      max (dealerFloor foldEconomy.a foldEconomy.A foldEconomy.sF foldEconomy.sX) (1/5) := le_max_left _ _
  obtain ⟨Ω, i1, P, i2, ξ, -, H, x, u, g1, -, -, g2⟩ := equilibrium_process_exists hadm.prim.a0
    (by positivity : 0 < 2*foldEconomy.A*foldEconomy.sF*foldEconomy.sX)
    (by positivity : 0 < 2*foldEconomy.A*foldEconomy.sF^2) (by norm_num) (by norm_num : (0:ℝ) < 1/50)
    (by linarith) (by gcongr; exact le_max_right _ _) (by norm_num) (by norm_num)
    hcl q q
  exact ⟨Ω, i1, P, i2, ξ, H, x, u, g1, g2⟩

end Paper1Revision95G
