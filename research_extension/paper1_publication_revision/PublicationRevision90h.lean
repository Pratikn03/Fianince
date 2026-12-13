import PublicationRevision89b
import PublicationRevision90g
import PublicationRevision95a10

/-!
# Paper 1, Revision 90h: Supplement Theorem S3.2(iii) at any root, and S3.2(iv) for recovering the true weights

* `supp_S3_2_iii_record`: equal record laws at every length identify `(κ, D, M)` at every stationary equilibrium, on
  either root of the dealers' quadratic and with `D` anywhere except at a memory rate; weights of any sign.
* `supp_S3_2_iii_identify`: the set of all stationary equilibrium laws depends on the population only through the merged
  measure, and each of these laws determines the merged measure. The populations have no memory rate at which the
  weights cancel; positive weights satisfy this.
* `radau_lt_gauss`: the nodes of the left Gauss-Radau rule lie strictly below those of the Gauss rule, one by one.
* `supp_S3_2_iv_recover`: every estimator of the true weights in equilibrium needs `N ≥ c σ² (Δη)^{-(4K-2)}` reset
  experiments, with one `c` for all spacings that Theorem S4.1 allows. `supp_S3_2_iv_minimax` adds the matching upper
  bound for an observer who knows `D`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision90

open CurrentMM (mergedWeight)
open Paper1Revision33 (populationTap effectiveMass finiteStieltjes)
open Paper1Revision55c (PosEq effQ effRate)
open Paper1Revision82 (StationaryPath)
open Paper1Revision84 (GaussianShocks errorRecord)
open Paper1Revision88
open Paper1Revision38 (causalInverse)

/-! ### Identification at any root -/

/-- `D ≠ ā` holds at every stationary equilibrium. -/
theorem root_ne_carry {a A sF sX κ D V : ℝ} (hp : Primitives a A sF sX) {K : ℕ} {w r : Fin K → ℝ}
    (hE : InventoryEq a A sF sX κ D V w r) : D ≠ a := by
  intro h
  have h1 := hE.dealer
  rw [h, sub_self, mul_zero] at h1
  rw [h] at hE
  exact mul_ne_zero (mul_pos hp.A0 (hE.V_pos hp)).ne' hE.D_ne h1.symm

/-- The factor `(D-ā)/(D-r)` never vanishes, so the effective and the primitive merged measures determine each other
whenever `D ≠ ā` and `D` is not a memory rate. -/
theorem effective_measure_iff_any {K K' : ℕ} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} {D a : ℝ} (hDa : D ≠ a)
    (hr : ∀ i, D ≠ r i) (hr' : ∀ i, D ≠ r' i) :
    (∀ ρ, mergedWeight Finset.univ r (effectiveMass w r D a) ρ =
        mergedWeight Finset.univ r' (effectiveMass w' r' D a) ρ) ↔
      ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ := by
  have key {n : ℕ} (v s : Fin n → ℝ) (ρ : ℝ) :
      mergedWeight Finset.univ s (effectiveMass v s D a) ρ = (D-a)/(D-ρ)*mergedWeight Finset.univ s v ρ := by
    unfold mergedWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (Finset.mem_filter.mp hi).2]; unfold effectiveMass; ring
  have hempty {n : ℕ} (v s : Fin n → ℝ) (hs : ∀ i, D ≠ s i) : mergedWeight Finset.univ s v D = 0 := by
    unfold mergedWeight
    rw [Finset.filter_eq_empty_iff.mpr fun i _ (h : s i = D) => hs i h.symm, Finset.sum_empty]
  refine ⟨fun h ρ => ?_, fun h ρ => by rw [key, key, h]⟩
  by_cases hρ : ρ = D
  · rw [hρ, hempty _ _ hr, hempty _ _ hr']
  · have h1 := h ρ
    rw [key, key] at h1
    exact mul_left_cancel₀ (div_ne_zero (sub_ne_zero.mpr hDa) (sub_ne_zero.mpr (Ne.symm hρ))) h1

/-- **Supplement Theorem S3.2(iii), what the record identifies, at any root.** Two stationary equilibria with the same
dealer primitives: weights of any sign, memory rates in `[0, 1)`, `D` above or below `ā` and the memory rates, on either
root of the dealers' quadratic. If the pricing-error records have the same law at every length, the autoregressive
coefficients, `D = 1 + ā - φ_0`, `κ` and the merged measure agree. Conversely `(κ, D, M)` determines the laws. -/
theorem supp_S3_2_iii_record {a A sF sX : ℝ} (hp : Primitives a A sF sX) {v : ℝ≥0} (hv : (v:ℝ) = sX^2)
    {K K' : ℕ} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} {κ D V κ' D' V' : ℝ}
    (hE : InventoryEq a A sF sX κ D V w r) (hE' : InventoryEq a A sF sX κ' D' V' w' r')
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (hr0' : ∀ i, 0 ≤ r' i) (hr1' : ∀ i, r' i < 1)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    {ξ' H' x' : ℤ → Ω' → ℝ} {u' : Fin K' → ℤ → Ω' → ℝ}
    (hx : StationaryPath P Finset.univ w r a κ D ξ H x u) (hξ : GaussianShocks P ξ v)
    (hx' : StationaryPath P' Finset.univ w' r' a κ' D' ξ' H' x' u') (hξ' : GaussianShocks P' ξ' v) :
    ((∀ n, P.map (errorRecord x n 0) = P'.map (errorRecord x' n 0)) →
      populationTap Finset.univ w r D a κ = populationTap Finset.univ w' r' D' a κ' ∧
        D = 1+a-populationTap Finset.univ w r D a κ 0 ∧ D = D' ∧ κ = κ' ∧
        ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) ∧
    (D = D' → κ = κ' → (∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) →
      ∀ n, P.map (errorRecord x n 0) = P'.map (errorRecord x' n 0)) := by
  have hκ := hE.kappa_ne hp
  have hκ' := hE'.kappa_ne hp
  have hv0 : (0:ℝ) < v := by rw [hv]; have := hp.X0; positivity
  have hc := hE.causalPair hκ hr0 hr1
  have hc' := hE'.causalPair hκ' hr0' hr1'
  refine ⟨fun h => ?_, fun hDD hκκ hM n => ?_⟩
  · have hs : 0 < (κ/D)^2*(v:ℝ) := mul_pos (sq_pos_of_ne_zero (div_ne_zero hκ hE.D_ne)) hv0
    have hs' : 0 < (κ'/D')^2*(v:ℝ) := mul_pos (sq_pos_of_ne_zero (div_ne_zero hκ' hE'.D_ne)) hv0
    obtain ⟨hσ, hφ, -⟩ := taps_identified hc hc' (σ := (κ/D)^2*v) (σ' := (κ'/D')^2*v) hs'
      (covariance_of_record_laws hs.le hs'.le hc.response hc'.response fun n => by
        rw [← hE.record_law hκ hr0 hr1 hx hξ n 0, ← hE'.record_law hκ' hr0' hr1' hx' hξ' n 0, h n])
    have h0 := congrFun hφ 0
    rw [hE.phi_zero, hE'.phi_zero] at h0
    have hDD : D = D' := by linarith
    subst hDD
    -- the innovation variance gives `|κ|`, the dealers' condition its sign
    have hsq : κ^2 = κ'^2 := by
      have h1 := mul_right_cancel₀ hv0.ne' hσ
      rw [div_pow, div_pow] at h1
      exact (div_left_inj' (pow_ne_zero 2 hE.D_ne)).mp h1
    have hκκ : κ = κ' := by
      have hVV : V = V' := by rw [hE.variance, hE'.variance, hsq]
      have h1 := hE.dealer
      rw [hVV, ← hE'.dealer] at h1
      exact mul_right_cancel₀ (sub_ne_zero.mpr (root_ne_carry hp hE)) h1
    subst hκκ
    refine ⟨hφ, by rw [hE.phi_zero]; ring, rfl, rfl,
      (effective_measure_iff_any (root_ne_carry hp hE) hE.pole hE'.pole).mp ?_⟩
    refine CurrentMM.p1_thm_merged_measure_identified _ _ _ _ _ _ fun m => ?_
    have h1 := congrFun hφ m
    unfold populationTap at h1
    exact mul_left_cancel₀ (div_ne_zero hκ hE.D_ne) (add_left_cancel h1)
  · subst hDD hκκ
    rw [hE.record_law hκ hr0 hr1 hx hξ n 0, hE'.record_law hκ' hr0' hr1' hx' hξ' n 0,
      populationTap_of_merged D a κ hM]

/-- `L n`, `n = 0, 1, …`, are the laws of `n` consecutive pricing errors in some stationary equilibrium of the
population `(w, r)` with impact `κ` and root `D`: any solution of the system of Theorem S3.1(i) with stable dynamics.
Neither the size of `D` nor the branch of the dealers' quadratic is restricted. -/
def IsStationaryLaw (a A sF sX : ℝ) (v : ℝ≥0) {K : ℕ} (w r : Fin K → ℝ) (κ D : ℝ)
    (L : ∀ n, Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∃ V, InventoryEq a A sF sX κ D V w r) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ H x : ℤ → Ω → ℝ)
      (u : Fin K → ℤ → Ω → ℝ), GaussianShocks P ξ v ∧ StationaryPath P Finset.univ w r a κ D ξ H x u ∧
        ∀ n, L n = P.map (errorRecord x n 0)

/-- The probability space in `IsStationaryLaw` is no restriction. -/
theorem stationaryLaw_of_process {a A sF sX : ℝ} (hp : Primitives a A sF sX) {v : ℝ≥0} {K : ℕ} {w r : Fin K → ℝ}
    {κ D V : ℝ} (hE : InventoryEq a A sF sX κ D V w r) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    (hξ : GaussianShocks P ξ v) (hx : StationaryPath P Finset.univ w r a κ D ξ H x u) :
    IsStationaryLaw a A sF sX v w r κ D fun n => P.map (errorRecord x n 0) := by
  have hκ := hE.kappa_ne hp
  obtain ⟨Ω', _, P', _, ξ', H', x', u', hξ', hx'⟩ := stationary_equilibrium_exists hE hκ hr0 hr1 v
  refine ⟨⟨V, hE⟩, Ω', _, P', inferInstance, ξ', H', x', u', hξ', hx', fun n => ?_⟩
  change P.map (errorRecord x n 0) = _
  rw [hE.record_law hκ hr0 hr1 hx hξ n 0, hE.record_law hκ hr0 hr1 hx' hξ' n 0]

/-- Equal merged measures without cancelled rates: an equilibrium of one population is an equilibrium of the other,
with the same `(κ, D, V)`. -/
theorem equilibrium_of_merged_any {a A sF sX : ℝ} (hp : Primitives a A sF sX) {K K' : ℕ} {w r : Fin K → ℝ}
    {w' r' : Fin K' → ℝ} (hw' : ∀ j, mergedWeight Finset.univ r' w' (r' j) ≠ 0) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i < 1) (hr0' : ∀ i, 0 ≤ r' i) (hr1' : ∀ i, r' i < 1) {κ D V : ℝ}
    (hM : ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ)
    (hE : InventoryEq a A sF sX κ D V w r) : InventoryEq a A sF sX κ D V w' r' := by
  have hpole (j : Fin K') : D ≠ r' j := by
    intro hj
    have h1 := hw' j
    rw [← hM, mergedWeight] at h1
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    exact hE.pole i (hj.trans (Finset.mem_filter.mp hi).2.symm)
  have hS : finiteStieltjes Finset.univ w r D = finiteStieltjes Finset.univ w' r' D := by
    have := CurrentMM.p1_weighted_sum_eq_of_mergedWeight_eq Finset.univ Finset.univ r w r' w' (fun ρ => 1/(D-ρ)) hM
    simpa only [mul_one_div, finiteStieltjes] using this
  have hc := hE.cohort
  rw [hS] at hc
  exact ⟨hE.D_ne, hpole, hc, hE.dealer, hE.variance, Paper1Revision89.schur_of_sameMeasure (hE.kappa_ne hp) hE.D_ne
    (fun i => by rw [abs_of_nonneg (hr0 i)]; exact hr1 i) (fun i => by rw [abs_of_nonneg (hr0' i)]; exact hr1' i) hM
    hE.stable⟩

/-- **Supplement Theorem S3.2(iii), last sentence: the merged measure is exactly what equilibrium prices identify**, for
all stationary equilibria. Memory rates in `[0, 1)`, given dealer primitives, weights of any sign such that no merged
weight at a memory rate of the population is zero (`supp_S3_2_iii_positive`: positive weights).

1. Equal merged measures: the same equilibrium laws, with the same `κ` and `D`.
2. One common equilibrium law: equal `κ`, `D` and merged measures. This part needs no condition on the weights.
3. If the first population has a stationary equilibrium, the two sets of laws are equal if and only if the merged
   measures agree.

The condition on the weights is needed in part 1 only: a group whose merged weight is zero has no effect on prices, but
the price law of Theorem S3.1(i) with `D` equal to its memory rate is not defined. -/
theorem supp_S3_2_iii_identify {a A sF sX : ℝ} (hp : Primitives a A sF sX) {v : ℝ≥0} (hv : (v:ℝ) = sX^2) {K K' : ℕ}
    {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i < 1) (hr0' : ∀ i, 0 ≤ r' i)
    (hr1' : ∀ i, r' i < 1) (hw : ∀ i, mergedWeight Finset.univ r w (r i) ≠ 0)
    (hw' : ∀ j, mergedWeight Finset.univ r' w' (r' j) ≠ 0) :
    ((∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) →
      ∀ κ D L, IsStationaryLaw a A sF sX v w r κ D L ↔ IsStationaryLaw a A sF sX v w' r' κ D L) ∧
    (∀ κ D κ' D' L, IsStationaryLaw a A sF sX v w r κ D L → IsStationaryLaw a A sF sX v w' r' κ' D' L →
      κ = κ' ∧ D = D' ∧ ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) ∧
    ((∃ κ D L, IsStationaryLaw a A sF sX v w r κ D L) →
      ({L | ∃ κ D, IsStationaryLaw a A sF sX v w r κ D L} = {L | ∃ κ D, IsStationaryLaw a A sF sX v w' r' κ D L} ↔
        ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ)) := by
  have transfer {n n' : ℕ} {q s : Fin n → ℝ} {q' s' : Fin n' → ℝ}
      (hq' : ∀ j, mergedWeight Finset.univ s' q' (s' j) ≠ 0) (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i < 1)
      (hs0' : ∀ i, 0 ≤ s' i) (hs1' : ∀ i, s' i < 1)
      (hM : ∀ ρ, mergedWeight Finset.univ s q ρ = mergedWeight Finset.univ s' q' ρ) (κ D : ℝ)
      (L : ∀ n, Measure (EuclideanSpace ℝ (Fin n))) (h : IsStationaryLaw a A sF sX v q s κ D L) :
      IsStationaryLaw a A sF sX v q' s' κ D L := by
    obtain ⟨⟨V, hE⟩, Ω, _, P, _, ξ, H, x, u, hξ, hx, hL⟩ := h
    have hE' := equilibrium_of_merged_any hp hq' hs0 hs1 hs0' hs1' hM hE
    obtain ⟨Ω', _, P', _, ξ', H', x', u', hξ', hx'⟩ :=
      stationary_equilibrium_exists hE' (hE.kappa_ne hp) hs0' hs1' v
    exact ⟨⟨V, hE'⟩, Ω', _, P', inferInstance, ξ', H', x', u', hξ', hx', fun n => (hL n).trans
      ((supp_S3_2_iii_record hp hv hE hE' hs0 hs1 hs0' hs1' hx hξ hx' hξ').2 rfl rfl hM n)⟩
  have first (hM : ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ) (κ D : ℝ)
      (L : ∀ n, Measure (EuclideanSpace ℝ (Fin n))) :
      IsStationaryLaw a A sF sX v w r κ D L ↔ IsStationaryLaw a A sF sX v w' r' κ D L :=
    ⟨transfer hw' hr0 hr1 hr0' hr1' hM κ D L, transfer hw hr0' hr1' hr0 hr1 (fun ρ => (hM ρ).symm) κ D L⟩
  have second (κ D κ' D' : ℝ) (L : ∀ n, Measure (EuclideanSpace ℝ (Fin n)))
      (h : IsStationaryLaw a A sF sX v w r κ D L) (h' : IsStationaryLaw a A sF sX v w' r' κ' D' L) :
      κ = κ' ∧ D = D' ∧ ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ := by
    obtain ⟨⟨V, hE⟩, Ω, _, P, _, ξ, H, x, u, hξ, hx, hL⟩ := h
    obtain ⟨⟨V', hE'⟩, Ω', _, P', _, ξ', H', x', u', hξ', hx', hL'⟩ := h'
    obtain ⟨-, -, h1, h2, h3⟩ := (supp_S3_2_iii_record hp hv hE hE' hr0 hr1 hr0' hr1' hx hξ hx' hξ').1
      fun n => (hL n).symm.trans (hL' n)
    exact ⟨h2, h1, h3⟩
  refine ⟨first, second, fun ⟨κ, D, L, h⟩ => ⟨fun hset => ?_, fun hM => ?_⟩⟩
  · obtain ⟨κ', D', h'⟩ := hset.subset ⟨κ, D, h⟩
    exact (second κ D κ' D' L h h').2.2
  · ext L
    exact exists_congr fun κ => exists_congr fun D => first hM κ D L

/-- The condition on the weights holds for positive weights. -/
theorem supp_S3_2_iii_positive {K : ℕ} {w r : Fin K → ℝ} (hw : ∀ i, 0 < w i) (i : Fin K) :
    mergedWeight Finset.univ r w (r i) ≠ 0 := by
  unfold mergedWeight
  exact (Finset.sum_pos (fun j _ => hw j) ⟨i, by simp⟩).ne'

/-! ### The nodes of the two rules -/

section Nodes

open Polynomial Paper1Revision95A

variable {K : ℕ}

/-- The sign of the node polynomial at a point that is not a node. -/
theorem nodePoly_sign (s : Fin K → ℝ) {x : ℝ} (hx : ∀ i, s i ≠ x) :
    0 < (-1:ℝ)^(Finset.univ.filter fun i => x < s i).card*(nodePoly s).eval x := by
  have e1 : (-1:ℝ)^(Finset.univ.filter fun i => x < s i).card = ∏ i, if x < s i then (-1:ℝ) else 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [e1, nodePoly, eval_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun i _ => ?_
  simp only [eval_sub, eval_X, eval_C]
  split_ifs with h
  · linarith
  · have := lt_of_le_of_ne (not_lt.mp h) (hx i)
    linarith

/-- The Gauss node polynomial changes sign between consecutive Radau nodes. -/
theorem nodePoly_alternates {sG ωG sR ωR : Fin K → ℝ} (hK : 2 ≤ K) (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (j : ℕ) (hj : j+1 < K) (h0 : (nodePoly sG).eval (sR ⟨j, by omega⟩) ≠ 0) :
    (nodePoly sG).eval (sR ⟨j, by omega⟩)*(nodePoly sG).eval (sR ⟨j+1, hj⟩) < 0 := by
  obtain ⟨-, -, -, rp, -, -⟩ := hR.facts hK
  let a : Fin K := ⟨j, by omega⟩
  let b : Fin K := ⟨j+1, hj⟩
  have hab : a ≠ b := fun h => by have := Fin.mk.inj_iff.mp h; omega
  have hlt : sR a < sR b := hR.mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
  let I : Finset (Fin K) := (Finset.univ.erase a).erase b
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have hcard : I.card = K-2 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  let q : ℝ[X] := ∏ i ∈ I, (X-C (sR i))
  have hqd : q.natDegree = K-2 := by
    rw [show q = ∏ i ∈ I, (X-C (sR i)) from rfl, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (sR i)]
    simp [hcard]
  have horth := nodePoly_orth hG.exact q (by rw [hqd]; omega)
  have hsum := hR.exact (nodePoly sG*q) (natDegree_mul_le.trans (by rw [nodePoly_natDegree, hqd]; omega))
  rw [horth, zero_div] at hsum
  have hq0 (i : Fin K) (hi : i ∈ I) : q.eval (sR i) = 0 := by
    rw [show q = ∏ i ∈ I, (X-C (sR i)) from rfl, eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  have hsplit : ωR a*((nodePoly sG).eval (sR a)*q.eval (sR a))+
      ωR b*((nodePoly sG).eval (sR b)*q.eval (sR b)) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb,
      Finset.sum_eq_zero (s := I) fun i hi => by rw [eval_mul, hq0 i hi, mul_zero, mul_zero], add_zero, eval_mul,
      eval_mul] at hsum
    exact hsum
  have hqq : 0 < q.eval (sR a)*q.eval (sR b) := by
    rw [show q = ∏ i ∈ I, (X-C (sR i)) from rfl, eval_prod, eval_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun i hi => ?_
    simp only [eval_sub, eval_X, eval_C]
    have hib := (Finset.mem_erase.mp hi).1
    have hia := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rcases lt_or_gt_of_ne hia with h | h
    · have h1 := hR.mono h
      have h2 := h1.trans hlt
      exact mul_pos (by linarith) (by linarith)
    · have h3 : b < i := lt_of_le_of_ne (Fin.mk_le_of_le_val (Nat.succ_le_of_lt (Fin.lt_def.mp h))) hib.symm
      have h1 := hR.mono h3
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hA := rp a
  have hB := rp b
  have hne : (nodePoly sG).eval (sR a) ≠ 0 := h0
  have hqa : q.eval (sR a) ≠ 0 := fun h => by rw [h, zero_mul] at hqq; exact lt_irrefl _ hqq
  -- multiply the relation by `P(sR a) q(sR b)`
  have h1 : ωR b*(q.eval (sR b))^2*((nodePoly sG).eval (sR a)*(nodePoly sG).eval (sR b)) =
      -(ωR a*((nodePoly sG).eval (sR a))^2*(q.eval (sR a)*q.eval (sR b))) := by
    linear_combination ((nodePoly sG).eval (sR a)*q.eval (sR b))*hsplit
  have hqb : q.eval (sR b) ≠ 0 := fun h => by rw [h, mul_zero] at hqq; exact lt_irrefl _ hqq
  have h2 : 0 < ωR a*((nodePoly sG).eval (sR a))^2*(q.eval (sR a)*q.eval (sR b)) :=
    mul_pos (mul_pos hA (sq_pos_of_ne_zero hne)) hqq
  have h3 : 0 < ωR b*(q.eval (sR b))^2 := mul_pos hB (sq_pos_of_ne_zero hqb)
  by_contra hcon
  have h4 := mul_nonneg h3.le (not_lt.mp hcon)
  change 0 ≤ ωR b*(q.eval (sR b))^2*((nodePoly sG).eval (sR a)*(nodePoly sG).eval (sR b)) at h4
  linarith

/-- **Each node of the left Gauss-Radau rule lies strictly below the node of the Gauss rule with the same index.** -/
theorem radau_lt_gauss {sG ωG sR ωR : Fin K → ℝ} (hK : 2 ≤ K) (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (i : Fin K) : sR i < sG i := by
  obtain ⟨gin, -, -, -⟩ := hG.facts hK
  obtain ⟨r0, -, -, -, -, -⟩ := hR.facts hK
  let P := nodePoly sG
  let n : Fin K → ℕ := fun j => (Finset.univ.filter fun i => sR j < sG i).card
  have hne : ∀ j : ℕ, ∀ hj : j < K, P.eval (sR ⟨j, hj⟩) ≠ 0 ∧ 0 < (-1:ℝ)^(K+j)*P.eval (sR ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hx : ∀ i, sG i ≠ sR ⟨0, hj⟩ := fun i h => by
        have h1 := (gin i).1; rw [h] at h1; rw [show sR ⟨0, hj⟩ = -1 from r0] at h1; exact lt_irrefl _ h1
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨i, hi⟩ := (nodePoly_eval sG _).mp h; exact hx i hi
      · have h1 := nodePoly_sign sG hx
        have h2 : (Finset.univ.filter fun i => sR ⟨0, hj⟩ < sG i) = Finset.univ :=
          Finset.filter_true_of_mem fun i _ => by rw [show sR ⟨0, hj⟩ = -1 from r0]; exact (gin i).1
        rw [h2, Finset.card_univ, Fintype.card_fin] at h1
        simpa using h1
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := nodePoly_alternates hK hG hR j hj h1
      have h4 : P.eval (sR ⟨j+1, hj⟩) ≠ 0 := fun h => by
        change P.eval _*P.eval _ < 0 at h3
        rw [h, mul_zero] at h3; exact lt_irrefl _ h3
      refine ⟨h4, ?_⟩
      change P.eval (sR ⟨j, by omega⟩)*P.eval (sR ⟨j+1, hj⟩) < 0 at h3
      have e : (-1:ℝ)^(K+(j+1)) = -(-1:ℝ)^(K+j) := by rw [← add_assoc, pow_succ]; ring
      have hs : ((-1:ℝ)^(K+j))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      by_contra hcon
      have h5 := not_lt.mp hcon
      rw [e] at h5
      have h6 := mul_nonneg h2.le (by linarith : 0 ≤ (-1:ℝ)^(K+j)*P.eval (sR ⟨j+1, hj⟩))
      have h7 : (-1:ℝ)^(K+j)*P.eval (sR ⟨j, by omega⟩)*((-1:ℝ)^(K+j)*P.eval (sR ⟨j+1, hj⟩)) =
          ((-1:ℝ)^(K+j))^2*(P.eval (sR ⟨j, by omega⟩)*P.eval (sR ⟨j+1, hj⟩)) := by ring
      rw [h7, hs, one_mul] at h6
      linarith
  have hnot (j : Fin K) (i : Fin K) : sG i ≠ sR j := fun h => (hne j j.2).1 ((nodePoly_eval sG _).mpr ⟨i, h⟩)
  -- the number of Gauss nodes above the `j`-th Radau node has the parity of `K - j`
  have hpar (j : Fin K) : Even (n j+(K+j)) := by
    have h1 := nodePoly_sign sG (hnot j)
    have h2 := (hne j j.2).2
    change 0 < (-1:ℝ)^(n j)*P.eval (sR j) at h1
    by_contra hcon
    have h3 : (-1:ℝ)^(n j+(K+j)) = -1 := (Nat.not_even_iff_odd.mp hcon).neg_one_pow
    have h4 := mul_pos h1 h2
    have h5 : (-1:ℝ)^(n j)*P.eval (sR j)*((-1:ℝ)^(K+(j:ℕ))*P.eval (sR ⟨j, j.2⟩)) =
        (-1:ℝ)^(n j+(K+j))*(P.eval (sR j))^2 := by rw [pow_add]; ring
    rw [h5, h3] at h4
    nlinarith [sq_nonneg (P.eval (sR j))]
  have hmono (j : ℕ) (hj : j+1 < K) : n ⟨j+1, hj⟩ ≤ n ⟨j, by omega⟩ :=
    Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (hR.mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))).trans hi
  have hcount : ∀ d j : ℕ, ∀ hj : j < K, K = j+1+d → K ≤ n ⟨j, hj⟩+j := by
    intro d
    induction d with
    | zero =>
      intro j hj hd
      obtain ⟨m, hm⟩ := hpar ⟨j, hj⟩
      simp only at hm
      omega
    | succ d ih =>
      intro j hj hd
      have h1 := ih (j+1) (by omega) (by omega)
      have h2 := hmono j (by omega)
      obtain ⟨m, hm⟩ := hpar ⟨j, hj⟩
      obtain ⟨m', hm'⟩ := hpar ⟨j+1, by omega⟩
      simp only at hm hm'
      omega
  by_contra hcon
  have h1 := hcount (K-1-i) i i.2 (by have := i.2; omega)
  have h2 : n i ≤ (Finset.univ.filter fun l : Fin K => i < l).card := by
    refine Finset.card_le_card fun l hl => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
    by_contra hli
    have := hG.mono.monotone (not_lt.mp hli)
    linarith [not_lt.mp hcon]
  have h3 : (Finset.univ.filter fun l : Fin K => i < l).card = K-1-i := by
    rw [show (Finset.univ.filter fun l : Fin K => i < l) = Finset.Ioi i by ext; simp, Fin.card_Ioi]
  have := i.2
  change K ≤ n i+i at h1
  omega

/-- **The true weights of the two economies differ by a fixed amount.** `x > 0` is the distance from the center to `D`;
for every spacing below `x` some pair of weights `ω_i (x - Δ s_i)` differs by at least a constant. -/
theorem true_weight_gap (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    {x : ℝ} (hx : 0 < x) : ∃ g > 0, ∃ i, ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ x → g ≤ ωR i*(x-Δ*sR i)-ωG i*(x-Δ*sG i) := by
  obtain ⟨i, hi, h1, h2⟩ := largest_radau_interior hK hR
  obtain ⟨-, -, gp, -⟩ := hG.facts hK
  have hgap : 0 < ωR i-ωG i := by
    have h3 := appendix_T2_2 hK hG hR
    have h4 := le_largest hK ωG i
    rw [hi] at h3; linarith
  have hm : 0 < 1-max (sR i) 0 := by rw [sub_pos]; exact max_lt h2 one_pos
  refine ⟨(ωR i-ωG i)*(x*(1-max (sR i) 0)), mul_pos hgap (mul_pos hx hm), i, fun Δ hΔ hΔx => ?_⟩
  have h3 : x*(1-max (sR i) 0) ≤ x-Δ*sR i := by
    have h5 : Δ*sR i ≤ x*max (sR i) 0 :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hΔ).trans (mul_le_mul_of_nonneg_right hΔx (le_max_right _ _))
    linarith
  have h4 : 0 ≤ ωG i*(Δ*(sG i-sR i)) :=
    mul_nonneg (gp i).le (mul_nonneg hΔ (sub_nonneg.mpr (radau_lt_gauss hK hG hR i).le))
  have h5 := mul_le_mul_of_nonneg_left h3 hgap.le
  linarith

end Nodes

/-! ### Recovering the true weights in equilibrium -/

section Recover

open Paper1Revision95A
open Paper1Revision41 (PronyClass)

variable {K : ℕ}

/-- The reset price of an equilibrium is the reset response of the effective economy. -/
theorem resetPrice_response (E : PosEq K) {a κ : ℝ} (h1 : E.astar = a) (h2 : E.kstar = κ) :
    resetPrice E = resetResponse a κ E.wt E.r := by
  funext t
  rw [(resetPrice_eq E).2 t, h1, h2]
  unfold resetResponse
  congr 1

/-- The true weights in terms of the effective ones and the fixed root. -/
theorem trueWeight_eq {as ks W rc Δ sF sX : ℝ} {E E' : PosEq K} (h : HardPair as ks W rc Δ sF sX E E') (i : Fin K) :
    E.w i = E.wt i*((1-ks*W/(1-as))-E.r i)/((1-ks*W/(1-as))*(1-as)) ∧
      E'.w i = E'.wt i*((1-ks*W/(1-as))-E'.r i)/((1-ks*W/(1-as))*(1-as)) := by
  obtain ⟨d1, d2, d3, d4, -⟩ := hardPair_parameters h
  have key (E : PosEq K) (D₀ : ℝ) (h1 : E.D = D₀) (h2 : E.ab = as*D₀) : E.w i = E.wt i*(D₀-E.r i)/(D₀*(1-as)) := by
    have h3 := (sub_pos.mpr (E.hDr i)).ne'
    have h4 := (sub_pos.mpr E.D_gt_ab).ne'
    have e : D₀*(1-as) = E.D-E.ab := by rw [h1, h2]; ring
    rw [e, ← h1]
    unfold PosEq.wt; field_simp
  exact ⟨key E _ d1 d3, key E' _ d2 d4⟩

/-- **Supplement Theorem S3.2(iv), the lower bound for recovering the true weights in equilibrium.** Fix `K ≥ 2`, the
two rules, the effective parameters `(a*, κ*, W)` and the center. There are `c > 0` and an accuracy `τ > 0` such that
for every spacing allowed by Theorem S4.1 (`0 < Δη < min(r_c, 1-r_c)` and window budget below one, with no common
margin) and all variances with `σ_F > κ* σ_ξ`, the two economies of Theorem S4.1 are the price responses of two
low-impact equilibria with identical primitives, and every estimator of the true weights that misses by `τ` or more in
some entry with probability at most `1/4` in both needs `N ≥ c σ² (Δη)^{-(4K-2)}` reset experiments, of any depth, `T
= ∞` included. The estimator is an arbitrary function of the record. -/
theorem supp_S3_2_iv_recover (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG)
    (hR : RadauRule K sR ωR) (as ks W rc : ℝ) (has : 0 ≤ as) (hks : 0 < ks) (hW : 0 < W) (hrc : rc < 1) :
    ∃ c > 0, ∃ τ > 0, ∀ Δ : ℝ, 0 < Δ → Δ < min rc (1-rc) → as+ks*(W/(1-rc-Δ)) < 1 →
      ∀ sF sX : ℝ, 0 < sX → ks*sX < sF → ∃ E E' : PosEq K, HardPair as ks W rc Δ sF sX E E' ∧
        (E.r = fun i => rc+Δ*sG i) ∧ (E'.r = fun i => rc+Δ*sR i) ∧
        (∀ i, E.wt i = W*ωG i) ∧ (∀ i, E'.wt i = W*ωR i) ∧ (∃ i, 2*τ ≤ |E.w i-E'.w i|) ∧
        ∀ (N : ℕ) (T : ℕ∞) (v : ℝ≥0), v ≠ 0 → ∀ wh : (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) → Fin K → ℝ,
          (resetRecord N T (resetPrice E) v).real {y | ∃ i, τ ≤ |wh y i-E.w i|} ≤ 1/4 →
          (resetRecord N T (resetPrice E') v).real {y | ∃ i, τ ≤ |wh y i-E'.w i|} ≤ 1/4 →
          c*v*(Δ^(4*K-2))⁻¹ ≤ N := by
  by_cases hex : as+ks*(W/(1-rc)) < 1
  swap
  · -- no spacing is allowed
    refine ⟨1, one_pos, 1, one_pos, fun Δ hΔ hlt hS => absurd ?_ hex⟩
    have h1 := (lt_min_iff.mp hlt).2
    have h2 : W/(1-rc) ≤ W/(1-rc-Δ) := div_le_div_of_nonneg_left hW.le (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonneg_left h2 hks.le]
  have hu : 0 < 1-rc := by linarith
  have has1 : as < 1 := by have : 0 < ks*(W/(1-rc)) := by positivity
                           linarith
  have h1a : 0 < 1-as := by linarith
  set D₀ := 1-ks*W/(1-as) with hD₀
  have hx : 0 < D₀-rc := by
    have h3 : ks*W/(1-rc) < 1-as := by rw [mul_div_assoc]; linarith
    rw [div_lt_iff₀ hu] at h3
    have h4 : ks*W/(1-as) < 1-rc := by rw [div_lt_iff₀ h1a]; linarith
    linarith
  obtain ⟨-, gn, gp, gs⟩ := hG.facts hK
  obtain ⟨-, rn, -, rp, rs, -⟩ := hR.facts hK
  obtain ⟨g, hg, i₀, hgap⟩ := true_weight_gap hK hG hR hx
  have hmean {s ω : Fin K → ℝ} (hu : UnitRule s ω) (hω : ∀ i, 0 < ω i) (hs : StrictMono s) : ∑ i, ω i*s i < 1 := by
    refine hu.mean_lt ⟨0, by omega⟩ (hω _) (lt_of_lt_of_le (hs (?_ : _ < (⟨1, by omega⟩ : Fin K)))
        (abs_le.mp (hu.node _)).2)
    exact Fin.mk_lt_mk.mpr one_pos
  have hμ := max_lt (hmean (hG.unit hK) gp hG.mono) (hmean (hR.unit hK) rp hR.mono)
  obtain ⟨m, hm, hbud⟩ := common_margin (a := as) hks hW hrc hμ
  have hCpos := respConst_pos hks hW hm (2*K-1)
  have hmg := momentGap_pos (by omega : 1 ≤ K)
  by_cases hD0 : 0 < D₀
  swap
  · -- no spacing is allowed when `D₀ ≤ 0`, since `D₀ > r_c > Δ > 0`
    refine ⟨1, one_pos, 1, one_pos, fun Δ hΔ hlt _ => absurd ?_ hD0⟩
    have h1 := (lt_min_iff.mp hlt).1
    linarith
  refine ⟨min (ks^2*(W*momentGap K)) (1/respConst ks W m (2*K-1)^2), by positivity, W*g/(D₀*(1-as))/2,
    by positivity, fun Δ hΔ hlt hS sF sX hsX hsF => ?_⟩
  obtain ⟨hlt1, hlt2⟩ := lt_min_iff.mp hlt
  have hlt3 : rc+Δ < 1 := by linarith
  have hS' : as+ks*W/(1-(rc+Δ)) < 1 := by rw [← sub_sub, mul_div_assoc]; exact hS
  have hmom : ∀ j < 2*K-1, ∑ i, ωG i*sG i^j = ∑ i, ωR i*sR i^j := fun j hj =>
    exact_moments (n := 2*K-2) (fun p hp => hG.exact p (hp.trans (by omega))) hR.exact j (by omega)
  have hmne : ∑ i, ωG i*sG i^(2*K-1) ≠ ∑ i, ωR i*sR i^(2*K-1) := by
    have h := (merged_moments (by omega : 1 ≤ K) hG hR 1 0 1).2
    simp only [one_mul, zero_add, one_pow, mul_one] at h
    intro he
    rw [he, sub_self] at h
    exact hmg.ne h
  obtain ⟨E, E', hpair, hr, hr', hwt, hwt'⟩ := hardPair_of_rules has has1 hks hW hΔ (by linarith) hlt3 hS' hsX hsF
    gn rn gp rp gs rs hmom hmne
  obtain ⟨e1, e2, e3, e4⟩ := hpair.effective
  have hDlt := (hardPair_form_window hpair hlt3 hS').1
  have hw (i : Fin K) : E.w i = W/(D₀*(1-as))*(ωG i*(D₀-rc-Δ*sG i)) ∧
      E'.w i = W/(D₀*(1-as))*(ωR i*(D₀-rc-Δ*sR i)) := by
    obtain ⟨q1, q2⟩ := trueWeight_eq hpair i
    rw [q1, q2, hwt, hwt', hr, hr']
    constructor <;> ring
  have hfar : 2*(W*g/(D₀*(1-as))/2) ≤ |E.w i₀-E'.w i₀| := by
    have h1 := hgap Δ hΔ.le (by linarith)
    have h2 : 0 < W/(D₀*(1-as)) := by positivity
    rw [(hw i₀).1, (hw i₀).2, abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos h2]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (le_abs_self _)) h2.le
    refine le_trans (le_of_eq ?_) h3
    ring
  refine ⟨E, E', hpair, hr, hr', hwt, hwt', ⟨i₀, hfar⟩, fun N T v hv wh h1 h2 => ?_⟩
  have hres : resetPrice E = resetResponse as ks (fun i => W*ωG i) fun i => rc+Δ*sG i := by
    rw [resetPrice_response E e1 e3, hr]; congr 1; funext i; exact hwt i
  have hres' : resetPrice E' = resetResponse as ks (fun i => W*ωR i) fun i => rc+Δ*sR i := by
    rw [resetPrice_response E' e2 e4, hr']; congr 1; funext i; exact hwt' i
  rw [hres] at h1
  rw [hres'] at h2
  have hwm : ks*W ≤ 1-(rc+Δ) :=
    window_margin (m := 1-(as+ks*(W/(1-rc-Δ)))) has (by linarith) hlt3 (by linarith)
  obtain ⟨-, -, -, -, -, -, -, h7⟩ := reset_pair hK hG hR has hks hW hm hΔ (by linarith) hlt3 hwm
    (hbud Δ hΔ hlt3 hS (hG.unit hK) (le_max_left _ _)) (hbud Δ hΔ hlt3 hS (hR.unit hK) (le_max_right _ _))
  refine cover_test _ _ (h7 N T v hv) (eq_univ_of_forall fun y => ?_) h1 h2
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hcon
  have h3 := hcon.1 i₀
  have h4 := hcon.2 i₀
  have h5 : |E.w i₀-E'.w i₀| ≤ |wh y i₀-E.w i₀|+|wh y i₀-E'.w i₀| := by
    have e : E.w i₀-E'.w i₀ = -(wh y i₀-E.w i₀)+(wh y i₀-E'.w i₀) := by ring
    rw [e]; exact (abs_add_le _ _).trans (by rw [abs_neg])
  linarith

/-- The equilibria of the class of Theorem S4.2: effective parameters `(a*, κ*)`, memory rates `r_c + Δη s` with `s` in
the class, effective weights in the class, and window budget below one. -/
structure InClass (C : PronyClass K) (as ks rc Δ : ℝ) (E : PosEq K) : Prop where
  astar : E.astar = as
  kstar : E.kstar = ks
  rates : ∃ s ∈ C.S, E.r = fun i => rc+Δ*s i
  weights : ∀ i, E.wt i ∈ Icc C.ωmin C.ωmax
  budget : as+ks*((∑ i, E.wt i)/(1-rc-Δ)) < 1

/-- On the class `D` exceeds the right end of the window. -/
theorem InClass.root_gt {C : PronyClass K} {as ks rc Δ : ℝ} {E : PosEq K} (h : InClass C as ks rc Δ E)
    (has1 : as < 1) (h1 : rc+Δ < 1) : rc+Δ < E.D ∧ E.ab = as*E.D := by
  have h1a : 0 < 1-as := by linarith
  have hD0 := E.D_pos
  have hab : E.ab = as*E.D := by rw [← h.astar]; unfold PosEq.astar; rw [div_mul_cancel₀ _ hD0.ne']
  have hκD : E.κ = ks*E.D := by rw [← h.kstar]; unfold PosEq.kstar; rw [div_mul_cancel₀ _ hD0.ne']
  have hDab : E.D-E.ab = E.D*(1-as) := by rw [hab]; ring
  have hDval : E.D = 1-ks*(∑ i, E.wt i)/(1-as) := by
    have e : ∑ i, E.wt i = E.D*(1-as)*∑ i, E.w i/(E.D-E.r i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by unfold PosEq.wt; rw [hDab]; ring
    have h2 := E.hcoh
    rw [hκD] at h2
    rw [e]
    have h3 : ks*(E.D*(1-as)*∑ i, E.w i/(E.D-E.r i))/(1-as) = ks*E.D*∑ i, E.w i/(E.D-E.r i) := by field_simp
    rw [h3]; exact h2
  refine ⟨?_, hab⟩
  have h2 : 0 < 1-rc-Δ := by linarith
  have h3 : ks*(∑ i, E.wt i)/(1-rc-Δ) < 1-as := by rw [mul_div_assoc]; linarith [h.budget]
  rw [div_lt_iff₀ h2] at h3
  have h4 : ks*(∑ i, E.wt i)/(1-as) < 1-rc-Δ := by rw [div_lt_iff₀ h1a]; linarith
  rw [hDval]; linarith

/-- **Supplement Theorem S3.2(iv), last sentences: `N* ≍ σ² (Δη)^{-(4K-2)}` in equilibrium.** On a class that contains
the effective weights and rates of the Gauss and Gauss-Radau pair, for every small enough accuracy `τ` of the true
weights: with `N` reset experiments of depth `T ≥ 2K + 1` some estimator that uses `D` (`wh D y`) has error probability
at most `1/4` at every equilibrium of the class whenever `N ≥ C' σ² (Δη)^{-(4K-2)}`, and no estimator does, even one
that uses `D`, when `N < c σ² (Δη)^{-(4K-2)}`. The constants hold for all spacings that Theorem S4.1 allows. -/
theorem supp_S3_2_iv_minimax (hK : 2 ≤ K) {sG ωG sR ωR : Fin K → ℝ} (hG : GaussRule K sG ωG) (hR : RadauRule K sR ωR)
    (C : PronyClass K) (as ks W rc : ℝ) (has : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hW : 0 < W) (hrc0 : 0 < rc)
    (hrc : rc < 1) (hGC : sG ∈ C.S ∧ ∀ i, W*ωG i ∈ Icc C.ωmin C.ωmax)
    (hRC : sR ∈ C.S ∧ ∀ i, W*ωR i ∈ Icc C.ωmin C.ωmax) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioc 0 τ₀, ∃ c > 0, ∃ C' > 0, ∀ Δ : ℝ, 0 < Δ → Δ < min rc (1-rc) →
      as+ks*(W/(1-rc-Δ)) < 1 → ∀ (N : ℕ) (T : ℕ∞) (v : ℝ≥0), ((2*K:ℕ):ℕ∞) < T → 0 < v →
        (C'*v*(Δ^(4*K-2))⁻¹ ≤ N → ∃ wh : ℝ → (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) → Fin K → ℝ,
          ∀ E : PosEq K, InClass C as ks rc Δ E →
            (resetRecord N T (resetPrice E) v).real {y | ∃ i, τ ≤ |wh E.D y i-E.w i|} ≤ 1/4) ∧
        ((∃ wh : ℝ → (Fin N × {t : ℕ // (t:ℕ∞) < T} → ℝ) → Fin K → ℝ, ∀ E : PosEq K, InClass C as ks rc Δ E →
            (resetRecord N T (resetPrice E) v).real {y | ∃ i, τ ≤ |wh E.D y i-E.w i|} ≤ 1/4) →
          c*v*(Δ^(4*K-2))⁻¹ ≤ N) := by
  obtain ⟨c, hc, τ₀, hτ₀, hlow⟩ := supp_S3_2_iv_recover hK hG hR as ks W rc has hks hW hrc
  refine ⟨τ₀, hτ₀, fun τ hτ => ⟨c, hc, ?_⟩⟩
  have h1a : 0 < 1-as := by linarith
  have hωM : 0 < C.ωmax := C.ωmin_pos.trans_le C.ωle
  set L := 1/(1-as)+(C.ωmax+1)/(rc*(1-as)) with hL
  have hL0 : 0 < L := by positivity
  set ε := min 1 (τ/(2*L)) with hε
  have hε0 : 0 < ε := lt_min one_pos (div_pos hτ.1 (by positivity))
  have hεL : ε*L < τ := by
    have h1 : ε*(2*L) ≤ τ := by
      have := min_le_right 1 (τ/(2*L))
      rwa [le_div_iff₀ (by positivity)] at this
    have := mul_pos hε0 hL0
    linarith
  obtain ⟨C', hC', hup⟩ := main_6_1_iii (by omega : 1 ≤ K) C as ks ε (1/4) hks hε0 (by norm_num) (by norm_num)
  refine ⟨C', hC', fun Δ hΔ hlt hS N T v hT hv => ⟨fun hN => ?_, fun ⟨wh, hwh⟩ => ?_⟩⟩
  · obtain ⟨hlt1, hlt2⟩ := lt_min_iff.mp hlt
    have hlt3 : rc+Δ < 1 := by linarith
    refine ⟨fun D y i => (pronyFit K as ks rc Δ y).2 i*(D-(rc+Δ*(pronyFit K as ks rc Δ y).1 i))/(D*(1-as)), ?_⟩
    intro E hE
    obtain ⟨s, hs, hr⟩ := hE.rates
    obtain ⟨hDw, hab⟩ := hE.root_gt has1 hlt3
    have hres : resetPrice E = resetResponse as ks E.wt fun i => rc+Δ*s i := by
      rw [resetPrice_response E hE.astar hE.kstar, hr]
    rw [hres]
    refine (measureReal_mono fun y hy hcon => ?_).trans (hup rc Δ hΔ hlt1 hlt3 s hs E.wt hE.weights N T v hT hv hN)
    obtain ⟨i, hi⟩ := hy
    obtain ⟨p1, p2⟩ := hcon i
    set rh := (pronyFit K as ks rc Δ y).1 i
    set ωh := (pronyFit K as ks rc Δ y).2 i
    have hD0 := E.D_pos
    have hDab : E.D-E.ab = E.D*(1-as) := by rw [hab]; ring
    have hwi : E.w i = E.wt i*(E.D-(rc+Δ*s i))/(E.D*(1-as)) := by
      have h3 := (sub_pos.mpr (E.hDr i)).ne'
      have h4 := (sub_pos.mpr E.D_gt_ab).ne'
      have h5 : rc+Δ*s i = E.r i := by rw [hr]
      rw [h5, ← hDab]
      unfold PosEq.wt; field_simp
    have hri0 : 0 ≤ rc+Δ*s i := by have := E.hr0 i; rwa [hr] at this
    have hriD : rc+Δ*s i < E.D := by have := E.hDr i; rwa [hr] at this
    have hωh : |ωh| ≤ C.ωmax+1 := by
      have h2 := abs_le.mp p2
      have h3 := (hE.weights i).1
      have h4 := (hE.weights i).2
      have h5 := C.ωmin_pos
      have h6 : ε ≤ 1 := min_le_left _ _
      rw [abs_le]; constructor <;> linarith
    have hΔ1 : Δ ≤ 1 := by linarith
    have hden : 0 < E.D*(1-as) := mul_pos hD0 h1a
    have e : ωh*(E.D-(rc+Δ*rh))/(E.D*(1-as))-E.w i =
        (E.D-(rc+Δ*s i))/(E.D*(1-as))*(ωh-E.wt i)+ωh/(E.D*(1-as))*(Δ*(s i-rh)) := by
      rw [hwi]; field_simp; ring
    have t1 : |(E.D-(rc+Δ*s i))/(E.D*(1-as))*(ωh-E.wt i)| ≤ 1/(1-as)*ε := by
      rw [abs_mul, abs_of_pos (div_pos (by linarith) hden)]
      refine mul_le_mul ?_ p2 (abs_nonneg _) (by positivity)
      rw [div_le_div_iff₀ hden h1a, one_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) h1a.le
    have t2 : |ωh/(E.D*(1-as))*(Δ*(s i-rh))| ≤ (C.ωmax+1)/(rc*(1-as))*ε := by
      rw [abs_mul, abs_div, abs_of_pos hden, abs_mul, abs_of_pos hΔ, abs_sub_comm]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · refine div_le_div₀ (by positivity) hωh (by positivity) ?_
        exact mul_le_mul_of_nonneg_right (by linarith) h1a.le
      · calc Δ*|rh-s i| ≤ 1*ε := mul_le_mul hΔ1 p1 (abs_nonneg _) zero_le_one
          _ = ε := one_mul _
    have hi' : τ ≤ |ωh*(E.D-(rc+Δ*rh))/(E.D*(1-as))-E.w i| := hi
    rw [e] at hi'
    have h9 := hi'.trans ((abs_add_le _ _).trans (add_le_add t1 t2))
    have h10 : 1/(1-as)*ε+(C.ωmax+1)/(rc*(1-as))*ε = ε*L := by rw [hL]; ring
    linarith
  · have hsF : ks*1 < ks+1 := by linarith
    obtain ⟨E, E', hpair, hr, hr', hwt, hwt', -, hl⟩ := hlow Δ hΔ hlt hS (ks+1) 1 one_pos hsF
    obtain ⟨e1, e2, e3, e4⟩ := hpair.effective
    have hcls : InClass C as ks rc Δ E := ⟨e1, e3, ⟨sG, hGC.1, hr⟩, fun i => by rw [hwt]; exact hGC.2 i,
      by rw [hpair.mass.1]; exact hS⟩
    have hcls' : InClass C as ks rc Δ E' := ⟨e2, e4, ⟨sR, hRC.1, hr'⟩, fun i => by rw [hwt']; exact hRC.2 i,
      by rw [hpair.mass.2]; exact hS⟩
    have hDD : E'.D = E.D := hpair.same.2.2.2.2.2.symm
    have h1 := hwh E hcls
    have h2 := hwh E' hcls'
    rw [hDD] at h2
    refine hl N T v hv.ne' (wh E.D) ((measureReal_mono ?_).trans h1) ((measureReal_mono ?_).trans h2)
    · rintro y ⟨i, hi⟩; exact ⟨i, hτ.2.trans hi⟩
    · rintro y ⟨i, hi⟩; exact ⟨i, hτ.2.trans hi⟩

end Recover

end Paper1Revision90
