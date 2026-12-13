import PublicationRevision88d
import PublicationRevision90

/-!
# Paper 1, Revision 90g: additions to Revisions 88 and 90

* `main_5_3_iii_sentence`: the last sentence of Main Theorem 5.3(iii) and of Theorem S3.2(iii) as a statement about the
  population: the set of low-impact equilibrium laws depends on a positive population only through its merged measure,
  and any one of these laws determines the merged measure.
* `hardPair_parameters`, `hardPair_form_window`, `hardPairs_end_close`: along the pairs of Main Theorem 5.3(iv) the
  dealer primitives, `D` and `g` do not depend on the spacing, `g > 0` on the whole window, and the constants of Main
  Theorem 7.3(iii) are common to all pairs.
* `threshold_set`: a test with values in `[0, 1]` can be replaced by a rejection region without increasing the sum of
  the two errors. `main_5_3_iv_randomized`, `main_5_3_iv_uniform_randomized`, `supp_S16_1_randomized` and
  `supp_S16_1_finite_randomized` state the sample sizes for such tests, for records of any finite length and for
  complete price responses. A rejection region `S` is the test `1_S`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision90

open CurrentMM (mergedWeight p1SM p1PostBudgetFn gaussianRecordLaw p1RepeatedMean ObservationRecord)
open Paper1Revision33 (populationTap effectiveMass finiteStieltjes)
open Paper1Revision55c (PosEq)
open Paper1Revision82 (StationaryPath)
open Paper1Revision84 (GaussianShocks errorRecord)
open Paper1Revision88

/-! ### The last sentence of Theorem 5.3(iii) -/

/-- `L n`, `n = 0, 1, …`, are the laws of `n` consecutive pricing errors in some low-impact stationary equilibrium of
the population `(w, r)` with impact `κ` and root `D` above `ā` and every memory rate. -/
def IsEquilibriumLaw (a A sF sX : ℝ) (v : ℝ≥0) {K : ℕ} (w r : Fin K → ℝ) (κ D : ℝ)
    (L : ∀ n, Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∃ V, InventoryEq a A sF sX κ D V w r) ∧ a < D ∧ (∀ i, r i < D) ∧ κ = kappaLow a A sF sX D ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ H x : ℤ → Ω → ℝ)
      (u : Fin K → ℤ → Ω → ℝ), GaussianShocks P ξ v ∧ StationaryPath P Finset.univ w r a κ D ξ H x u ∧
        ∀ n, L n = P.map (errorRecord x n 0)

/-- The probability space in `IsEquilibriumLaw` is no restriction: every process on any space has such a law. -/
theorem equilibriumLaw_of_process {a A sF sX : ℝ} (hp : Primitives a A sF sX) {v : ℝ≥0} {K : ℕ} {w r : Fin K → ℝ}
    {κ D V : ℝ} (hE : InventoryEq a A sF sX κ D V w r) (hDa : a < D) (hr : ∀ i, r i < D) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i < 1) (hlow : κ = kappaLow a A sF sX D) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ} (hξ : GaussianShocks P ξ v)
    (hx : StationaryPath P Finset.univ w r a κ D ξ H x u) :
    IsEquilibriumLaw a A sF sX v w r κ D fun n => P.map (errorRecord x n 0) := by
  have hκ := hE.kappa_ne hp
  obtain ⟨Ω', _, P', _, ξ', H', x', u', hξ', hx'⟩ := stationary_equilibrium_exists hE hκ hr0 hr1 v
  refine ⟨⟨V, hE⟩, hDa, hr, hlow, Ω', _, P', inferInstance, ξ', H', x', u', hξ', hx', fun n => ?_⟩
  change P.map (errorRecord x n 0) = _
  rw [hE.record_law hκ hr0 hr1 hx hξ n 0, hE.record_law hκ hr0 hr1 hx' hξ' n 0]

/-- A low-impact equilibrium of a positive population is one, with the same `(κ, D, V)`, of every positive population
with the same merged measure. -/
theorem equilibrium_of_merged {a A sF sX : ℝ} (hp : Primitives a A sF sX) {K K' : ℕ} {w r : Fin K → ℝ}
    {w' r' : Fin K' → ℝ} (hw' : ∀ i, 0 < w' i) (hr0' : ∀ i, 0 ≤ r' i) {κ D V : ℝ}
    (hM : ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ)
    (hE : InventoryEq a A sF sX κ D V w r) (hDa : a < D) (hr : ∀ i, r i < D) :
    InventoryEq a A sF sX κ D V w' r' ∧ ∀ i, r' i < D := by
  have hr' := rates_lt_of_merged hw' (fun ρ => (hM ρ).symm) hr
  have hS : finiteStieltjes Finset.univ w r D = finiteStieltjes Finset.univ w' r' D := by
    have := CurrentMM.p1_weighted_sum_eq_of_mergedWeight_eq Finset.univ Finset.univ r w r' w' (fun ρ => 1/(D-ρ)) hM
    simpa only [mul_one_div, finiteStieltjes] using this
  have hc := hE.cohort
  rw [hS] at hc
  exact ⟨⟨hE.D_ne, fun i => (hr' i).ne', hc, hE.dealer, hE.variance,
    Paper1Revision59.inventory_equilibrium_schur_stable κ D a w' r' (hE.κ_pos hp hDa) hp.a0 hDa hr0' hr' hw' hc⟩, hr'⟩

/-- **Main Theorem 5.3(iii), last sentence** (and Theorem S3.2(iii), last sentence): among positive populations with
given dealer primitives, equilibrium prices reveal the merged measure and nothing about the population beyond it.

1. If the merged measures agree, the two populations have the same low-impact equilibrium laws, with the same `κ` and
   `D`.
2. If some low-impact equilibrium law of one population is a low-impact equilibrium law of the other, the merged
   measures agree, and so do `κ` and `D`.
3. So, when the first population has a low-impact equilibrium, the two sets of equilibrium laws are equal if and only
   if the merged measures agree.

One population can have several laws (`Paper1Revision88.same_population_two_laws`). -/
theorem main_5_3_iii_sentence {a A sF sX : ℝ} (hp : Primitives a A sF sX) {v : ℝ≥0} (hv : (v:ℝ) = sX^2) {K K' : ℕ}
    {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i < 1) (hr0' : ∀ i, 0 ≤ r' i) (hr1' : ∀ i, r' i < 1) :
    ((∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) →
      ∀ κ D L, IsEquilibriumLaw a A sF sX v w r κ D L ↔ IsEquilibriumLaw a A sF sX v w' r' κ D L) ∧
    (∀ κ D κ' D' L, IsEquilibriumLaw a A sF sX v w r κ D L → IsEquilibriumLaw a A sF sX v w' r' κ' D' L →
      κ = κ' ∧ D = D' ∧ ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) ∧
    ((∃ κ D L, IsEquilibriumLaw a A sF sX v w r κ D L) →
      ({L | ∃ κ D, IsEquilibriumLaw a A sF sX v w r κ D L} = {L | ∃ κ D, IsEquilibriumLaw a A sF sX v w' r' κ D L} ↔
        ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ)) := by
  have transfer {n n' : ℕ} {q s : Fin n → ℝ} {q' s' : Fin n' → ℝ} (hq' : ∀ i, 0 < q' i) (hs0 : ∀ i, 0 ≤ s i)
      (hs1 : ∀ i, s i < 1) (hs0' : ∀ i, 0 ≤ s' i) (hs1' : ∀ i, s' i < 1)
      (hM : ∀ ρ, mergedWeight Finset.univ s q ρ = mergedWeight Finset.univ s' q' ρ) (κ D : ℝ)
      (L : ∀ n, Measure (EuclideanSpace ℝ (Fin n))) (h : IsEquilibriumLaw a A sF sX v q s κ D L) :
      IsEquilibriumLaw a A sF sX v q' s' κ D L := by
    obtain ⟨⟨V, hE⟩, hDa, hsD, hlow, Ω, _, P, _, ξ, H, x, u, hξ, hx, hL⟩ := h
    obtain ⟨hE', hsD'⟩ := equilibrium_of_merged hp hq' hs0' hM hE hDa hsD
    have hκ := hE.kappa_ne hp
    obtain ⟨Ω', _, P', _, ξ', H', x', u', hξ', hx'⟩ := stationary_equilibrium_exists hE' hκ hs0' hs1' v
    refine ⟨⟨V, hE'⟩, hDa, hsD', hlow, Ω', _, P', inferInstance, ξ', H', x', u', hξ', hx', fun n => ?_⟩
    rw [hL n, hE.record_law hκ hs0 hs1 hx hξ n 0, hE'.record_law hκ hs0' hs1' hx' hξ' n 0,
      populationTap_of_merged D a κ hM]
  have first (hM : ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) (κ D : ℝ)
      (L : ∀ n, Measure (EuclideanSpace ℝ (Fin n))) :
      IsEquilibriumLaw a A sF sX v w r κ D L ↔ IsEquilibriumLaw a A sF sX v w' r' κ D L :=
    ⟨transfer hw' hr0 hr1 hr0' hr1' hM κ D L, transfer hw hr0' hr1' hr0 hr1 (fun ρ => (hM ρ).symm) κ D L⟩
  have second (κ D κ' D' : ℝ) (L : ∀ n, Measure (EuclideanSpace ℝ (Fin n)))
      (h : IsEquilibriumLaw a A sF sX v w r κ D L) (h' : IsEquilibriumLaw a A sF sX v w' r' κ' D' L) :
      κ = κ' ∧ D = D' ∧ ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ := by
    obtain ⟨⟨V, hE⟩, hDa, hrD, hlow, Ω, _, P, _, ξ, H, x, u, hξ, hx, hL⟩ := h
    obtain ⟨⟨V', hE'⟩, hDa', hrD', hlow', Ω', _, P', _, ξ', H', x', u', hξ', hx', hL'⟩ := h'
    have h1 := (main_5_3_iii hp hv hE hE' hDa hDa' hrD hrD' hr0 hr1 hr0' hr1' hlow hlow' hx hξ hx' hξ').1
      fun n => (hL n).symm.trans (hL' n)
    refine ⟨?_, h1.2.2.1, h1.2.2.2.2.2.2⟩
    rw [hlow, hlow', h1.2.2.1]
  refine ⟨first, second, fun ⟨κ, D, L, h⟩ => ⟨fun hset => ?_, fun hM => ?_⟩⟩
  · obtain ⟨κ', D', h'⟩ := hset.subset ⟨κ, D, h⟩
    exact (second κ D κ' D' L h h').2.2
  · ext L
    exact exists_congr fun κ => exists_congr fun D => first hM κ D L

/-! ### The pairs of Theorem 5.3(iv) along the spacing -/

/-- `D = 1 - κ* W/(1 - a*)`, `ā = a* D`, `κ = κ* D` and `A = κ* D (1 - a*)/(σ_F² + κ*² σ_ξ²)` for both economies of a
`HardPair`: no dealer object depends on the spacing or on the center. -/
theorem hardPair_parameters {K : ℕ} {as ks W rc Δ sF sX : ℝ} {E E' : PosEq K}
    (h : HardPair as ks W rc Δ sF sX E E') :
    let D₀ := 1-ks*W/(1-as)
    E.D = D₀ ∧ E'.D = D₀ ∧ E.ab = as*D₀ ∧ E'.ab = as*D₀ ∧ E.κ = ks*D₀ ∧ E'.κ = ks*D₀ ∧
      E.A = ks*D₀*(1-as)/(sF^2+ks^2*sX^2) ∧ E'.A = ks*D₀*(1-as)/(sF^2+ks^2*sX^2) := by
  intro D₀
  have key (E : PosEq K) (h1 : E.astar = as) (h2 : E.kstar = ks) (h3 : ∑ i, E.wt i = W) (h4 : E.sF2 = sF^2)
      (h5 : E.sX2 = sX^2) : E.D = D₀ ∧ E.ab = as*D₀ ∧ E.κ = ks*D₀ ∧ E.A = ks*D₀*(1-as)/(sF^2+ks^2*sX^2) := by
    have hD0 := E.D_pos
    have h1a : 0 < 1-as := by have := E.astar_lt_one; linarith
    have hab : E.ab = as*E.D := by rw [← h1]; unfold PosEq.astar; rw [div_mul_cancel₀ _ hD0.ne']
    have hκ : E.κ = ks*E.D := by rw [← h2]; unfold PosEq.kstar; rw [div_mul_cancel₀ _ hD0.ne']
    have hDab : E.D-E.ab = E.D*(1-as) := by rw [hab]; ring
    have hD : E.D = D₀ := by
      have e : ∑ i, E.wt i = E.D*(1-as)*∑ i, E.w i/(E.D-E.r i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by unfold PosEq.wt; rw [hDab]; ring
      have h6 := E.hcoh
      rw [hκ] at h6
      have h7 : ks*W/(1-as) = ks*E.D*∑ i, E.w i/(E.D-E.r i) := by rw [← h3, e]; field_simp
      simp only [D₀]; rw [h7]; exact h6
    have hV : E.V = sF^2+ks^2*sX^2 := by rw [E.hV, h4, h5, hκ]; field_simp
    have hA : E.A = ks*E.D*(1-as)/(sF^2+ks^2*sX^2) := by
      rw [eq_div_iff (by rw [← hV]; exact E.V_pos.ne'), ← hV]
      have h8 := E.hdeal
      rw [hκ, hDab] at h8
      refine mul_right_cancel₀ hD0.ne' ?_
      linarith
    exact ⟨hD, by rw [hab, hD], by rw [hκ, hD], by rw [hA, hD]⟩
  obtain ⟨e1, e2, e3, e4⟩ := h.effective
  obtain ⟨s1, s2, s3, -, -, -⟩ := h.same
  obtain ⟨a1, a2, a3, a4⟩ := key E e1 e3 h.mass.1 h.sdF h.sdX
  obtain ⟨b1, b2, b3, b4⟩ := key E' e2 e4 h.mass.2 (s2.symm.trans h.sdF) (s3.symm.trans h.sdX)
  exact ⟨a1, b1, a2, b2, a3, b3, a4, b4⟩

/-- **The pairs of Main Theorem 5.3(iv) in the form of Main Theorem 7.3(iii), with one function `g` for all spacings.**
`g(r) = (D₀ - r)/(D₀ (1 - a*))`, `D₀ = 1 - κ* W/(1 - a*)`, depends on `(a*, κ*, W)` only. Under the uniform stability
condition `D₀` exceeds the right end of the window and `g > 0` on the whole window. -/
theorem hardPair_form_window {K : ℕ} {as ks W rc Δ sF sX : ℝ} {E E' : PosEq K}
    (h : HardPair as ks W rc Δ sF sX E E') (hhi : rc+Δ < 1) (hst : as+ks*W/(1-(rc+Δ)) < 1) :
    let D₀ := 1-ks*W/(1-as)
    let g := fun r => (D₀-r)/(D₀*(1-as))
    rc+Δ < D₀ ∧ (∀ r, AnalyticAt ℝ g r) ∧ (∀ r ∈ Icc (rc-Δ) (rc+Δ), 0 < g r) ∧
      (∀ i, E.w i = g (E.r i)*E.wt i) ∧ (∀ i, E'.w i = g (E'.r i)*E'.wt i) ∧
      (atoms E.wt E.r) (Icc (rc-Δ) (rc+Δ))ᶜ = 0 ∧ (atoms E'.wt E'.r) (Icc (rc-Δ) (rc+Δ))ᶜ = 0 ∧
      (atoms E.wt E.r).real univ = W ∧ (atoms E'.wt E'.r).real univ = W ∧
      MatchedTo (2*K-2) (atoms E.wt E.r) (atoms E'.wt E'.r) := by
  intro D₀ g
  obtain ⟨d1, -, d3, -⟩ := hardPair_parameters h
  obtain ⟨-, -, f1, f2, -, -, f3, f4, f5⟩ := hardPair_form h
  have h1a : 0 < 1-as := by have := E.astar_lt_one; have := h.effective.1; linarith
  have hD₀ : 0 < D₀ := by have := E.D_pos; rwa [d1] at this
  have hg (r : ℝ) : (E.D-r)/(E.D-E.ab) = g r := by
    have e : D₀-as*D₀ = D₀*(1-as) := by ring
    simp only [g]; rw [d1, d3, e]
  have hlt : rc+Δ < D₀ := by
    have h2 : 0 < 1-(rc+Δ) := by linarith
    have h3 : ks*W/(1-(rc+Δ)) < 1-as := by linarith
    rw [div_lt_iff₀ h2] at h3
    have h4 : ks*W/(1-as) < 1-(rc+Δ) := by rw [div_lt_iff₀ h1a]; linarith
    simp only [D₀]; linarith
  refine ⟨hlt, fun r => by fun_prop, fun r hr => div_pos (by linarith [hr.2]) (mul_pos hD₀ h1a), fun i => ?_,
    fun i => ?_, atoms_window measurableSet_Icc h.window.1, atoms_window measurableSet_Icc h.window.2, f3, f4, f5⟩
  · rw [← hg]; exact f1 i
  · rw [← hg]; exact f2 i

/-- **Main Theorem 7.3(iii) along the pairs of Main Theorem 5.3(iv).** The effective parameters `(a*, κ*, W)`, the
center and the variances are fixed, so the dealer primitives `(a* D₀, A, σ_F², σ_ξ²)` and `g` are. One threshold `Δ₀`
and one constant `C` serve every pair with `Δη ≤ Δ₀`, every cut and every pair of post-cut roots. -/
theorem hardPairs_end_close {K : ℕ} (hK : 1 ≤ K) {as ks W rc sF sX : ℝ} (has : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks)
    (hW : 0 < W) (hrc1 : rc < 1) (hst : as+ks*W/(1-rc) < 1) (hsF : 0 < sF) (hsX : 0 < sX)
    {ν δ1 μ : ℝ} (hν : 0 < ν) (hδ : 0 < δ1) (hμ : 0 < μ) :
    ∃ Δ₀ > 0, ∃ C > 0, ∀ rbar < 1, ∀ Δ : ℝ, 0 < Δ → Δ ≤ Δ₀ → Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 rbar →
      ∀ E E' : PosEq K, HardPair as ks W rc Δ sF sX E E' →
      ∀ θ ∈ Icc (0:ℝ) 1, ∀ lo lo' Dθ : ℝ, lo ≤ max (dealerFloor E.ab E.A sF sX) rbar →
        lo' ≤ max (dealerFloor E.ab E.A sF sX) rbar →
        LargestRoot E.ab E.A sF sX θ lo (p1SM Finset.univ E.w E.r) Dθ →
        max (dealerFloor E.ab E.A sF sX) rbar+μ ≤ Dθ-δ1 →
        (∀ z ∈ Icc (Dθ-δ1) 1, ν ≤ deriv (postCutF E.ab E.A sF sX θ (p1SM Finset.univ E.w E.r)) z) →
      ∃ DB, LargestRoot E'.ab E'.A sF sX θ lo' (p1SM Finset.univ E'.w E'.r) DB ∧ DB ∈ Icc (Dθ-δ1) 1 ∧
        |Dθ-DB| ≤ C*Δ^(2*K-1) ∧
        |p1PostBudgetFn (p1SM Finset.univ E.w E.r) E.ab Dθ-
          p1PostBudgetFn (p1SM Finset.univ E'.w E'.r) E'.ab DB| ≤ C*Δ^(2*K-1) := by
  have h1a : 0 < 1-as := by linarith
  have h1r : 0 < 1-rc := by linarith
  set D₀ := 1-ks*W/(1-as) with hD₀
  have hV : 0 < sF^2+ks^2*sX^2 := by positivity
  have hq : 0 < ks*W/(1-as) := by positivity
  have hrD : rc < D₀ := by
    have h3 : ks*W/(1-rc) < 1-as := by linarith
    rw [div_lt_iff₀ h1r] at h3
    have h4 : ks*W/(1-as) < 1-rc := by rw [div_lt_iff₀ h1a]; linarith
    linarith
  by_cases hD0 : 0 < D₀
  · have hprim : Primitives (as*D₀) (ks*D₀*(1-as)/(sF^2+ks^2*sX^2)) sF sX :=
      ⟨by positivity, by nlinarith, by positivity, hsF, hsX⟩
    obtain ⟨Δ₀, hΔ₀, C, hC, hmain⟩ := main_7_3_iii_at hK hprim (g := fun r => (D₀-r)/(D₀*(1-as))) (rc := rc)
      (by fun_prop) (div_pos (by linarith) (by positivity)) hν hδ hμ hW (Wbar := W)
    refine ⟨Δ₀, hΔ₀, C, hC, ?_⟩
    intro rbar hrbar Δ hΔ hΔ0 hsub E E' hpair θ hθ lo lo' Dθ hlo hlo' hroot hgap hslope
    obtain ⟨d1, d2, d3, d4, -, -, d7, d8⟩ := hardPair_parameters hpair
    obtain ⟨-, -, f1, f2, -, -, f3, f4, f5⟩ := hardPair_form hpair
    have hg (r : ℝ) : (E.D-r)/(E.D-E.ab) = (D₀-r)/(D₀*(1-as)) := by
      have e : D₀-as*D₀ = D₀*(1-as) := by ring
      rw [d1, d3, e]
    have hS : transformOf (fun r => (D₀-r)/(D₀*(1-as))) (atoms E.wt E.r) = p1SM Finset.univ E.w E.r := by
      rw [transform_atoms fun i => (E.wt_pos i).le]
      congr 1; funext i; rw [← hg]; exact (f1 i).symm
    have hS' : transformOf (fun r => (D₀-r)/(D₀*(1-as))) (atoms E'.wt E'.r) = p1SM Finset.univ E'.w E'.r := by
      rw [transform_atoms fun i => (E'.wt_pos i).le]
      congr 1; funext i; rw [← hg]; exact (f2 i).symm
    have hm := hmain rbar hrbar Δ hΔ hΔ0 hsub (atoms E.wt E.r) (atoms E'.wt E'.r)
      (atoms_window measurableSet_Icc hpair.window.1) (atoms_window measurableSet_Icc hpair.window.2)
      (by rw [f3]; exact ⟨le_rfl, le_rfl⟩) (by rw [f4]; exact ⟨le_rfl, le_rfl⟩) f5 θ hθ lo lo' Dθ
    rw [hS, hS'] at hm
    rw [d3, d7] at hlo hlo' hroot hgap hslope
    rw [d3, d4, d8]
    exact hm hlo hlo' hroot hgap hslope
  · -- no pair exists when `D₀ ≤ 0`
    refine ⟨1, one_pos, 1, one_pos, ?_⟩
    intro rbar _ Δ _ _ _ E E' hpair
    have := E.D_pos
    rw [(hardPair_parameters hpair).1] at this
    exact absurd this hD0

/-! ### Randomized tests -/

/-- For every test `φ` with values in `[0, 1]` there is a rejection region `{φ > t}` whose two error probabilities have
a sum no larger than the sum of the two errors of `φ`. -/
theorem threshold_set {X : Type*} [MeasurableSpace X] (P Q : Measure X) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (φ : X → ℝ) (hφ : Measurable φ) (h01 : ∀ y, φ y ∈ Icc (0:ℝ) 1) :
    ∃ S, MeasurableSet S ∧ P.real S+Q.real Sᶜ ≤ (∫ y, φ y ∂P)+(∫ y, (1-φ y) ∂Q) := by
  let vol : Measure ℝ := volume.restrict (Ioc 0 1)
  have hprob : IsProbabilityMeasure vol := ⟨by simp [vol]⟩
  have hint (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable φ ρ :=
    (integrable_const (1:ℝ)).mono' hφ.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (h01 y).1]; exact (h01 y).2)
  have hanti (ρ : Measure X) [IsProbabilityMeasure ρ] : Antitone fun t : ℝ => ρ.real {y | t < φ y} :=
    fun s t hst => measureReal_mono fun y hy => hst.trans_lt hy
  have hintt (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable (fun t : ℝ => ρ.real {y | t < φ y}) vol :=
    (integrable_const (1:ℝ)).mono' (hanti ρ).measurable.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hlayer (ρ : Measure X) [IsProbabilityMeasure ρ] :
      (∫ y, φ y ∂ρ) = ∫ t, (ρ.real {y | t < φ y}) ∂vol := by
    rw [(hint ρ).integral_eq_integral_meas_lt (ae_of_all _ fun y => (h01 y).1)]
    have hzero : ∀ t ∈ Ioi (0:ℝ) \ Ioc 0 1, ρ.real {y | t < φ y} = 0 := by
      intro t ht
      have h1 : 1 < t := by
        by_contra hcon
        exact ht.2 ⟨ht.1, not_lt.mp hcon⟩
      have : {y | t < φ y} = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        absurd ((h1.trans hy).trans_le (h01 y).2) (lt_irrefl _)
      rw [this, measureReal_empty]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hzero)
  obtain ⟨t, ht⟩ := exists_le_integral (μ := vol) ((hintt P).sub (hintt Q))
  have hset : MeasurableSet {y | t < φ y} := measurableSet_lt measurable_const hφ
  refine ⟨{y | t < φ y}, hset, ?_⟩
  simp only [Pi.sub_apply] at ht
  rw [integral_sub (hintt P) (hintt Q), ← hlayer, ← hlayer] at ht
  rw [measureReal_compl hset, probReal_univ, integral_sub (integrable_const _) (hint Q), integral_const,
    probReal_univ, one_smul]
  linarith

/-- The testing inequality for tests with values in `[0, 1]` and both errors at most `1/4`, for records of any finite
length and for complete records. -/
theorem reset_randomized_bound {h h' : ℕ → ℝ} {G : ℝ} (hG : ∀ T, ∑ t ∈ Finset.range T, (h t-h' t)^2 ≤ G^2) :
    (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : ObservationRecord (N*T) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
      ∫ y, φ y ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T h) v) ≤ 1/4 →
      ∫ y, (1-φ y) ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T h') v) ≤ 1/4 → (v:ℝ) ≤ N*G^2) ∧
    ∀ (N : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : (Fin N × ℕ → ℝ) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
      ∫ y, φ y ∂(fullResetLaw N h v) ≤ 1/4 → ∫ y, (1-φ y) ∂(fullResetLaw N h' v) ≤ 1/4 → (v:ℝ) ≤ N*G^2 := by
  have square {x y z : ℝ} (hx : 0 ≤ x) (hz : z ≤ 1/2) : x ≤ 4*x*(1-y-(z-y))^2 := by
    have e : 1-y-(z-y) = 1-z := by ring
    rw [e]
    have h1 : (1/2)^2 ≤ (1-z)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith
  refine ⟨fun N T v hv φ hφ h01 h0 h1 => ?_, fun N v hv φ hφ h01 h0 h1 => ?_⟩
  · obtain ⟨S, hS, hsum⟩ := threshold_set (gaussianRecordLaw (N*T) (p1RepeatedMean N T h) v)
      (gaussianRecordLaw (N*T) (p1RepeatedMean N T h') v) φ hφ h01
    set α := (gaussianRecordLaw (N*T) (p1RepeatedMean N T h) v).real S
    set β := (gaussianRecordLaw (N*T) (p1RepeatedMean N T h') v).real Sᶜ
    have hab : α+β ≤ 1/2 := by linarith
    have hb := reset_test_bound h h' G N T (hG T) v hv α ((α+β)-α) (by linarith) S hS le_rfl (by linarith)
    exact (square v.2 hab).trans hb
  · obtain ⟨S, hS, hsum⟩ := threshold_set (fullResetLaw N h v) (fullResetLaw N h' v) φ hφ h01
    set α := (fullResetLaw N h v).real S
    set β := (fullResetLaw N h' v).real Sᶜ
    have hab : α+β ≤ 1/2 := by linarith
    have hb := full_reset_test_bound h h' G N hG v hv α ((α+β)-α) (by linarith) S hS le_rfl (by linarith)
    exact (square v.2 hab).trans hb

/-- The sample size from a response gap `C (Δη)^{2K-1}`, for randomized tests. -/
theorem reset_randomized_sample {K : ℕ} (hK : 1 ≤ K) {h h' : ℕ → ℝ} {C Δ : ℝ} (hC : 0 < C) (hΔ : 0 < Δ)
    (hG : ∀ T, ∑ t ∈ Finset.range T, (h t-h' t)^2 ≤ (C*Δ^(2*K-1))^2) :
    (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : ObservationRecord (N*T) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
      ∫ y, φ y ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T h) v) ≤ 1/4 →
      ∫ y, (1-φ y) ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T h') v) ≤ 1/4 → 1/C^2*v/Δ^(4*K-2) ≤ N) ∧
    ∀ (N : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : (Fin N × ℕ → ℝ) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
      ∫ y, φ y ∂(fullResetLaw N h v) ≤ 1/4 → ∫ y, (1-φ y) ∂(fullResetLaw N h' v) ≤ 1/4 →
      1/C^2*v/Δ^(4*K-2) ≤ N := by
  have hpow : (C*Δ^(2*K-1))^2 = C^2*Δ^(4*K-2) := by rw [mul_pow, ← pow_mul]; congr 2; omega
  obtain ⟨b1, b2⟩ := reset_randomized_bound hG
  rw [hpow] at b1 b2
  have fin {N : ℕ} {v : ℝ≥0} (h : (v:ℝ) ≤ N*(C^2*Δ^(4*K-2))) : 1/C^2*v/Δ^(4*K-2) ≤ N :=
    sample_bound hC (by positivity) (by linarith)
  exact ⟨fun N T v hv φ hφ h01 h0 h1 => fin (b1 N T v hv φ hφ h01 h0 h1),
    fun N v hv φ hφ h01 h0 h1 => fin (b2 N v hv φ hφ h01 h0 h1)⟩

/-- **Main Theorem 5.3(iv) for randomized tests, with an explicit stability level**: the pairs and the constant of
`Paper1Revision88.main_5_3_iv_uniform`, `c = {2 κ*² W/((κ* W)^{2K} (1-s)²)}^{-2}`. -/
theorem main_5_3_iv_uniform_randomized (K : ℕ) (hK : 2 ≤ K) (as ks W s : ℝ) (has : 0 ≤ as) (has1 : as < 1)
    (hks : 0 < ks) (hW : 0 < W) (hs1 : s < 1) (rc Δ sF sX : ℝ) (hΔ : 0 < Δ) (hlo : 0 ≤ rc-Δ) (hhi : rc+Δ < 1)
    (hst : as+ks*W/(1-rc-Δ) ≤ s) (hsX : 0 < sX) (hsF : ks*sX < sF) :
    let c := 1/(2*ks^2*W/((ks*W)^(2*K)*(1-s)^2))^2
    0 < c ∧ ∃ E E' : PosEq K, HardPair as ks W rc Δ sF sX E E' ∧
      (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : ObservationRecord (N*T) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
        ∫ y, φ y ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T (resetPrice E)) v) ≤ 1/4 →
        ∫ y, (1-φ y) ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T (resetPrice E')) v) ≤ 1/4 →
        c*v/Δ^(4*K-2) ≤ N) ∧
      ∀ (N : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : (Fin N × ℕ → ℝ) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
        ∫ y, φ y ∂(fullResetLaw N (resetPrice E) v) ≤ 1/4 →
        ∫ y, (1-φ y) ∂(fullResetLaw N (resetPrice E') v) ≤ 1/4 → c*v/Δ^(4*K-2) ≤ N := by
  intro c
  have h1s : 0 < 1-s := by linarith
  have hC0 : 0 < 2*ks^2*W/((ks*W)^(2*K)*(1-s)^2) := by positivity
  obtain ⟨_, _, hpairs⟩ := main_5_3_iv_uniform K hK as ks W s has has1 hks hW hs1
  obtain ⟨E, E', hpair, -⟩ := hpairs rc Δ sF sX hΔ hlo hhi hst hsX hsF
  refine ⟨by positivity, E, E', hpair, ?_⟩
  have hR1 : 0 < 1-(rc+Δ) := by linarith
  have hst' : as+ks*W/(1-(rc+Δ)) ≤ s := by rw [← sub_sub]; exact hst
  have hlow : ks*W ≤ 1-(rc+Δ) := by
    have h2 : ks*W/(1-(rc+Δ)) ≤ 1 := by linarith
    rwa [div_le_one hR1] at h2
  refine reset_randomized_sample (by omega) hC0 hΔ fun T => ?_
  refine (hardPair_response_gap hpair has hks hΔ hlo hhi hst' hs1 T).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  rw [show 2*K-1+1 = 2*K by omega]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlow _) (by positivity))

/-- **Main Theorem 5.3(iv) for randomized tests**, in the form of `Paper1Revision88.main_5_3_iv`. -/
theorem main_5_3_iv_randomized (K : ℕ) (hK : 2 ≤ K) (as ks W rc : ℝ) (has : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks)
    (hW : 0 < W) (hrc : 0 < rc) (hrc1 : rc < 1) (hst : as+ks*W/(1-rc) < 1) :
    ∃ Δ₀ > 0, ∃ c > 0, ∀ Δ ∈ Ioc 0 Δ₀, 0 < rc-Δ ∧ rc+Δ < 1 ∧ as+ks*W/(1-rc-Δ) < 1 ∧
      ∀ sF sX : ℝ, 0 < sX → ks*sX < sF →
      ∃ E E' : PosEq K, HardPair as ks W rc Δ sF sX E E' ∧
      (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : ObservationRecord (N*T) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
        ∫ y, φ y ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T (resetPrice E)) v) ≤ 1/4 →
        ∫ y, (1-φ y) ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T (resetPrice E')) v) ≤ 1/4 →
        c*v/Δ^(4*K-2) ≤ N) ∧
      ∀ (N : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : (Fin N × ℕ → ℝ) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
        ∫ y, φ y ∂(fullResetLaw N (resetPrice E) v) ≤ 1/4 →
        ∫ y, (1-φ y) ∂(fullResetLaw N (resetPrice E') v) ≤ 1/4 → c*v/Δ^(4*K-2) ≤ N := by
  set s : ℝ := (as+ks*W/(1-rc)+1)/2 with hs
  have hs1 : s < 1 := by linarith
  have h1 : 0 < 1-rc := by linarith
  have h1a : 0 < s-as := by
    have : 0 < ks*W/(1-rc) := by positivity
    linarith
  have h1s : 0 < 1-s := by linarith
  have hg : 0 < 1-rc-ks*W/(s-as) := by
    rw [sub_pos, div_lt_iff₀ h1a]
    have h2 : ks*W/(1-rc) < s-as := by linarith
    rw [div_lt_iff₀ h1] at h2; linarith
  refine ⟨min (rc/2) (1-rc-ks*W/(s-as)), lt_min (by linarith) hg, 1/(2*ks^2*W/((ks*W)^(2*K)*(1-s)^2))^2,
    by positivity, fun Δ hΔ => ?_⟩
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
    (main_5_3_iv_uniform_randomized K hK as ks W s has has1 hks hW hs1 rc Δ sF sX hΔ.1 (by linarith) (by linarith)
      hst2 hsX hsF).2⟩

/-- **Proposition S16.1 with randomized tests.** The statement of `supp_S16_1`; `C` and `c` come from the same bounds
(`principal_barrier_gap`), and the test is any measurable `φ` from the record to `[0, 1]`. -/
theorem supp_S16_1_randomized {K : ℕ} (hK : 1 ≤ K) {a A sF sX : ℝ} (hp : Primitives a A sF sX) {g : ℝ → ℝ} {α β : ℝ}
    (hαβ : α ≤ β) (hg : AnalyticOnNhd ℝ g (Icc α β)) (hgpos : ∀ u ∈ Icc α β, 0 < g u)
    {rbar ν δ1 μ Wmin Wbar m : ℝ} (hrbar : rbar < 1) (hν : 0 < ν) (hδ : 0 < δ1) (hμ : 0 < μ) (hWmin : 0 < Wmin)
    (hm : 0 < m) :
    ∃ C > 0, ∃ c > 0, ∀ rc Δ : ℝ, 0 < Δ → Icc (rc-Δ) (rc+Δ) ⊆ Icc α β → Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 rbar →
      ∀ (QA QB : Measure ℝ) [IsFiniteMeasure QA] [IsFiniteMeasure QB],
        QA (Icc (rc-Δ) (rc+Δ))ᶜ = 0 → QB (Icc (rc-Δ) (rc+Δ))ᶜ = 0 →
        QA.real univ ∈ Icc Wmin Wbar → QB.real univ ∈ Icc Wmin Wbar → MatchedTo (2*K-2) QA QB →
      ∀ loA loB DA DB : ℝ, loA ≤ max (dealerFloor a A sF sX) rbar → loB ≤ max (dealerFloor a A sF sX) rbar →
        dealerFloor a A sF sX ≤ loB → (∀ᵐ r ∂QB, r ≤ loB) →
        LargestRoot a A sF sX 1 loA (transformOf g QA) DA → LargestRoot a A sF sX 1 loB (transformOf g QB) DB →
        max (dealerFloor a A sF sX) rbar+μ ≤ DA-δ1 →
        (∀ z ∈ Icc (DA-δ1) 1, ν ≤ deriv (postCutF a A sF sX 1 (transformOf g QA)) z) →
        budgetOf a A sF sX g QA DA ≤ 1-m → budgetOf a A sF sX g QB DB ≤ 1-m →
      |DA-DB| ≤ C*Δ^(2*K-1) ∧
      (Summable (fun j => (tapOf a A sF sX g QA DA j-tapOf a A sF sX g QB DB j)^2) ∧
        Real.sqrt (∑' j, (tapOf a A sF sX g QA DA j-tapOf a A sF sX g QB DB j)^2) ≤ C*Δ^(2*K-1)) ∧
      (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : ObservationRecord (N*T) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
        ∫ y, φ y ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T (responseOf a A sF sX g QA DA)) v) ≤ 1/4 →
        ∫ y, (1-φ y) ∂(gaussianRecordLaw (N*T) (p1RepeatedMean N T (responseOf a A sF sX g QB DB)) v) ≤ 1/4 →
        c*v/Δ^(4*K-2) ≤ N) ∧
      ∀ (N : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : (Fin N × ℕ → ℝ) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
        ∫ y, φ y ∂(fullResetLaw N (responseOf a A sF sX g QA DA) v) ≤ 1/4 →
        ∫ y, (1-φ y) ∂(fullResetLaw N (responseOf a A sF sX g QB DB) v) ≤ 1/4 → c*v/Δ^(4*K-2) ≤ N := by
  obtain ⟨C, hC, C₂, hC₂, h⟩ := principal_barrier_gap hK hp hαβ hg hgpos hrbar hν hδ hμ hWmin hm (Wbar := Wbar)
  refine ⟨C, hC, 1/C₂^2, by positivity, ?_⟩
  intro rc Δ hΔ hsub hsub0 QA QB _ _ hQA hQB hmA hmB hmatch loA loB DA DB hloA hloB hflB haeB hrA hrB hgap hslope hbA
    hbB
  obtain ⟨h1, h2, h3⟩ := h rc Δ hΔ hsub hsub0 QA QB hQA hQB hmA hmB hmatch loA loB DA DB hloA hloB hflB haeB hrA hrB
    hgap hslope hbA hbB
  exact ⟨h1, h2, reset_randomized_sample hK hC₂ hΔ h3⟩

/-- **Proposition S16.1 for finite populations, with randomized tests**; compare `supp_S16_1_finite`. -/
theorem supp_S16_1_finite_randomized {K : ℕ} (hK : 1 ≤ K) {a A sF sX : ℝ} (hp : Primitives a A sF sX) {g : ℝ → ℝ}
    {α β : ℝ} (hαβ : α ≤ β) (hg : AnalyticOnNhd ℝ g (Icc α β)) (hgpos : ∀ u ∈ Icc α β, 0 < g u)
    {rbar ν δ1 μ Wmin Wbar m : ℝ} (hrbar : rbar < 1) (hν : 0 < ν) (hδ : 0 < δ1) (hμ : 0 < μ) (hWmin : 0 < Wmin)
    (hm : 0 < m) :
    ∃ C > 0, ∃ c > 0, ∀ rc Δ : ℝ, 0 < Δ → Icc (rc-Δ) (rc+Δ) ⊆ Icc α β → Icc (rc-Δ) (rc+Δ) ⊆ Icc 0 rbar →
      ∀ {M M' : ℕ} (q r : Fin M → ℝ) (q' r' : Fin M' → ℝ), (∀ i, 0 < q i) → (∀ i, 0 < q' i) →
        (∀ i, r i ∈ Icc (rc-Δ) (rc+Δ)) → (∀ i, r' i ∈ Icc (rc-Δ) (rc+Δ)) →
        ∑ i, q i ∈ Icc Wmin Wbar → ∑ i, q' i ∈ Icc Wmin Wbar →
        (∀ j ≤ 2*K-2, ∑ i, q i*r i^j = ∑ i, q' i*r' i^j) →
      ∀ DA DB : ℝ, let w := fun i => g (r i)*q i
        let w' := fun i => g (r' i)*q' i
        PrincipalRoot a A sF sX w r DA → PrincipalRoot a A sF sX w' r' DB →
        max (dealerFloor a A sF sX) rbar+μ ≤ DA-δ1 →
        (∀ z ∈ Icc (DA-δ1) 1, ν ≤ deriv (CurrentMM.p1Fcut Finset.univ w r a A (sF^2) (sX^2) 1) z) →
        loopBudget (a/DA) (kappaLow a A sF sX DA/DA) (effectiveMass w r DA a) r ≤ 1-m →
        loopBudget (a/DB) (kappaLow a A sF sX DB/DB) (effectiveMass w' r' DB a) r' ≤ 1-m →
      |DA-DB| ≤ C*Δ^(2*K-1) ∧
      (Summable (fun j => (populationTap Finset.univ w r DA a (kappaLow a A sF sX DA) j-
          populationTap Finset.univ w' r' DB a (kappaLow a A sF sX DB) j)^2) ∧
        Real.sqrt (∑' j, (populationTap Finset.univ w r DA a (kappaLow a A sF sX DA) j-
          populationTap Finset.univ w' r' DB a (kappaLow a A sF sX DB) j)^2) ≤ C*Δ^(2*K-1)) ∧
      (∀ (N T : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : ObservationRecord (N*T) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
        ∫ y, φ y ∂(gaussianRecordLaw (N*T)
          (p1RepeatedMean N T (equilibriumResponse (kappaLow a A sF sX DA) DA a w r)) v) ≤ 1/4 →
        ∫ y, (1-φ y) ∂(gaussianRecordLaw (N*T)
          (p1RepeatedMean N T (equilibriumResponse (kappaLow a A sF sX DB) DB a w' r')) v) ≤ 1/4 →
        c*v/Δ^(4*K-2) ≤ N) ∧
      ∀ (N : ℕ) (v : ℝ≥0), v ≠ 0 → ∀ φ : (Fin N × ℕ → ℝ) → ℝ, Measurable φ → (∀ y, φ y ∈ Icc (0:ℝ) 1) →
        ∫ y, φ y ∂(fullResetLaw N (equilibriumResponse (kappaLow a A sF sX DA) DA a w r) v) ≤ 1/4 →
        ∫ y, (1-φ y) ∂(fullResetLaw N (equilibriumResponse (kappaLow a A sF sX DB) DB a w' r') v) ≤ 1/4 →
        c*v/Δ^(4*K-2) ≤ N := by
  obtain ⟨C, hC, c, hc, h⟩ := supp_S16_1_randomized hK hp hαβ hg hgpos hrbar hν hδ hμ hWmin hm (Wbar := Wbar)
  refine ⟨C, hC, c, hc, ?_⟩
  intro rc Δ hΔ hsub hsub0 M M' q r q' r' hq hq' hr hr' hmA hmB hmom DA DB w w' hrA hrB hgap hslope hbA hbB
  have hq0 (i : Fin M) : 0 ≤ q i := (hq i).le
  have hq0' (i : Fin M') : 0 ≤ q' i := (hq' i).le
  have pos {n : ℕ} (p : Fin n → ℝ) (hp : Wmin ≤ ∑ i, p i) : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hp; linarith
    · exact h0
  obtain ⟨loA, -, hA2, -, hA4⟩ := largestRoot_of_principal (pos q hmA.1) (fun i => (hsub0 (hr i)).2) hrA
  obtain ⟨loB, hB1, hB2, hB3, hB4⟩ := largestRoot_of_principal (pos q' hmB.1) (fun i => (hsub0 (hr' i)).2) hrB
  have resp {n : ℕ} (p s : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (D : ℝ)
      (hD : PrincipalRoot a A sF sX (fun i => g (s i)*p i) s D) :
      equilibriumResponse (kappaLow a A sF sX D) D a (fun i => g (s i)*p i) s =
        responseOf a A sF sX g (atoms p s) D := by
    funext n
    have hfl := floor_gt hp
    have hD0 : 0 < D := by have := hD.1.1; have := hp.a0; unfold dealerFloor at hfl; linarith
    have hroot : D-1+kappaLow a A sF sX D*
        Paper1Revision33.finiteStieltjes Finset.univ (fun i => g (s i)*p i) s D = 0 := by
      have h4 := hD.1.2.2.2
      unfold CurrentMM.p1Fcut at h4
      rw [one_mul] at h4
      exact h4
    unfold equilibriumResponse responseOf
    rw [Paper1Revision88.shock_response hD0.ne' (fun i => (sub_pos.mpr (hD.1.2.1 i)).ne') hroot, tapOf_atoms hp0,
      Complex.ofReal_re]
  have h1 := h rc Δ hΔ hsub hsub0 (atoms q r) (atoms q' r') (atoms_window measurableSet_Icc hr)
    (atoms_window measurableSet_Icc hr') (by rwa [atoms_mass hq0]) (by rwa [atoms_mass hq0'])
    (atoms_matched hq0 hq0' hmom) loA loB DA DB hA2 hB2 hB1
    (ae_iff.mpr (atoms_window (I := {x | x ≤ loB}) measurableSet_Iic hB3))
    (by rw [transform_atoms hq0]; exact hA4) (by rw [transform_atoms hq0']; exact hB4) hgap
    (by rw [transform_atoms hq0]; exact hslope) (by rw [budgetOf_atoms hq0]; exact hbA)
    (by rw [budgetOf_atoms hq0']; exact hbB)
  rw [tapOf_atoms hq0, tapOf_atoms hq0', ← resp q r hq0 DA hrA, ← resp q' r' hq0' DB hrB] at h1
  exact h1

end Paper1Revision90
