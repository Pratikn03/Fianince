import PublicationRevision55c
import PublicationRevision62

/-!
# Paper 1, revision 64: Corollary S8.2(ii) (`cor:eqdisclosure`), the reduction and the composition

Online Supplement, Corollary `cor:eqdisclosure`(ii): "Tagging cuts the experiments needed by a factor of order
`(Δη)^-(4K-2)` for weights and `(Δη)^-(4K-4)` for rates."

Revision 55c proves three separate pieces on the hard pair of equilibria: a lower bound for every price-only *test*
between the two equilibria, sample sizes at which the tagged estimators recover the true weights and a true rate, and
the arithmetic of the two factors. This file joins them:

* `posEq_D_eq`, `posEq_w_eq`: in a positive-impact equilibrium, `D = 1 - κ* ∑ w̃_i / (1 - a*)` and the true weights
  are `w_i = w̃_i (D - r_i) / (D (1 - a*))`;
* `IsHardPair`, `hardPair_exists`, `hardPair_price_record`: the two equilibria of Revision 55c (same primitives, same
  `(κ, D)`), whose price-only reset records are the records of the lower bound;
* `hardPair_weight_gap`, `hardPair_rate_gap`: the true weights of the first group differ by at least
  `2(K-1) W (D - c) / (4^(K-1) D (1 - a*))`, a fixed amount, and its rates by `2Δη/(2K-1)`;
* `recovery_decides`, `price_only_recovery_lower`: **the reduction from recovery to the pair test.** A price-only
  procedure that recovers the true weights (or the rates) of both equilibria within less than half that gap, with
  probability at least `1 - α₀ > 1/2`, needs `N ≥ c₀ (Δη)^-(4K-2)` experiments;
* `TaggedRecovers`, `minTaggedCount`, `minTaggedCount_spec` and the rate versions: the least number of tagged
  experiments at which some procedure recovers the true weights (a true rate) is at most the explicit count of
  Revision 55c, which is free of `Δη` for weights and of order `(Δη)^-2` for rates;
* `cor_eqdisclosure_ii_weights`, `cor_eqdisclosure_ii_rates`: **the composition.** The ratio of the price-only count
  to the least tagged count is at least `c (Δη)^-(4K-2)` for weights and `c (Δη)^-(4K-4)` for rates, for every
  price-only count at which recovery is possible, and for the least such count taken as an extended number.

Not in this file: the matching upper bounds on the ratio (a price-only procedure that recovers at
`C (Δη)^-(4K-2)` experiments on the equilibrium class, and lower bounds on the tagged counts).
-/

namespace Paper1Revision64

open Finset CurrentMM MeasureTheory ProbabilityTheory Paper1Revision55c Paper1Revision52 Paper1Revision62
open scoped ENNReal NNReal

/-! ### True and effective parameters of an equilibrium -/

/-- `D = 1 - κ* ∑ w̃_i / (1 - a*)`. -/
theorem posEq_D_eq {K : ℕ} (P : PosEq K) : P.D = 1 - P.kstar * (∑ i, P.wt i) / (1 - P.astar) := by
  have hDab : P.D - P.ab ≠ 0 := (sub_pos.mpr P.D_gt_ab).ne'
  have hD : P.D ≠ 0 := P.D_pos.ne'
  have hsum : ∑ i, P.wt i = (P.D - P.ab) * ∑ i, P.w i / (P.D - P.r i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by unfold PosEq.wt; ring
  have h := P.hcoh
  have h1 : 1 - P.astar = (P.D - P.ab) / P.D := by unfold PosEq.astar; field_simp
  have h2 : P.kstar * ((P.D - P.ab) * ∑ i, P.w i / (P.D - P.r i)) / ((P.D - P.ab) / P.D) =
      P.κ * ∑ i, P.w i / (P.D - P.r i) := by
    unfold PosEq.kstar
    field_simp
  rw [hsum, h1, h2]
  exact h

/-- The true weights in terms of the effective ones: `w_i = w̃_i (D - r_i) / (D (1 - a*))`. -/
theorem posEq_w_eq {K : ℕ} (P : PosEq K) (i : Fin K) :
    P.w i = P.wt i * (P.D - P.r i) / (P.D * (1 - P.astar)) := by
  have hDab : P.D - P.ab ≠ 0 := (sub_pos.mpr P.D_gt_ab).ne'
  have hD : P.D ≠ 0 := P.D_pos.ne'
  have hDr : P.D - P.r i ≠ 0 := (sub_pos.mpr (P.hDr i)).ne'
  have h1 : P.D * (1 - P.astar) = P.D - P.ab := by unfold PosEq.astar; field_simp
  rw [h1]
  unfold PosEq.wt
  field_simp

/-! ### The hard pair of equilibria -/

/-- Two equilibria with effective persistence `as`, effective impact `ks`, memory rates `1 - rate`, `1 - rate'` and
effective weights `q̃ · rate`, `q̃' · rate'`. -/
def IsHardPair {L : ℕ} (as ks : ℝ) (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ) (P P' : PosEq (L + 1)) : Prop :=
  P.astar = as ∧ P.kstar = ks ∧ P'.astar = as ∧ P'.kstar = ks ∧
  (∀ i, P.r i = 1 - rate i) ∧ (∀ i, P'.r i = 1 - rate' i) ∧
  (∀ i, P.wt i = qtilde i * rate i) ∧ (∀ i, P'.wt i = qtilde' i * rate' i)

/-- The hard pair exists, with the same primitives `(A, σ_F², σ_ξ², ā)` and the same `(κ, D)` (Revision 55c). -/
theorem hardPair_exists (L : ℕ) (as ks c d W s sF2 sX2 : ℝ) (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hd : 0 < d) (hdc : d ≤ c) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L)) :
    ∃ P P' : PosEq (L + 1),
      P.A = P'.A ∧ P.sF2 = P'.sF2 ∧ P.sX2 = P'.sX2 ∧ P.ab = P'.ab ∧ P.κ = P'.κ ∧ P.D = P'.D ∧
      IsHardPair as ks qtilde rate qtilde' rate' P P' := by
  obtain ⟨P, P', h1, h2, h3, h4, h5, h6, hr1, hr2, ha, hk, ha', hk', hw, hw', -⟩ :=
    cor_eqdisclosure_ii_pair L as ks c d W s sF2 sX2 0 0 qtilde rate qtilde' rate' 1 one_ne_zero has0 has1 hks hsF2
      hsX2 hd hdc hcd hW hs hs1 hr hr' hq hq'
  exact ⟨P, P', h1, h2, h3, h4, h5, h6, ha, hk, ha', hk', hr1, hr2, hw, hw'⟩

/-- Total effective weight and `D` on the hard pair: `∑ w̃_i = W` and `D = 1 - κ* W / (1 - a*)` for both. -/
theorem hardPair_D {L : ℕ} (as ks W : ℝ) (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (P P' : PosEq (L + 1)) (hP : IsHardPair as ks qtilde rate qtilde' rate' P P') :
    ∑ i, P.wt i = W ∧ ∑ i, P'.wt i = W ∧ P.D = 1 - ks * W / (1 - as) ∧ P'.D = 1 - ks * W / (1 - as) := by
  obtain ⟨ha, hk, ha', hk', -, -, hw, hw'⟩ := hP
  obtain ⟨hmA, hmB⟩ := p1_gm_pair_mass L W
  have hsA : ∑ i, P.wt i = W := by
    rw [← hmA]
    exact sum_congr rfl fun i _ => by rw [hw i, hq i]
  have hsB : ∑ i, P'.wt i = W := by
    rw [← hmB]
    exact sum_congr rfl fun i _ => by rw [hw' i, hq' i]
  refine ⟨hsA, hsB, ?_, ?_⟩
  · rw [posEq_D_eq P, hsA, ha, hk]
  · rw [posEq_D_eq P', hsB, ha', hk']

/-- **The price-only reset record of each equilibrium of the pair is the record of the lower bound**: from the
reset state with a unit flow shock, the price response is `actualCohortImpulse a* κ* q̃ rate`. -/
theorem hardPair_price_record {L : ℕ} (as ks : ℝ) (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (P P' : PosEq (L + 1)) (hP : IsHardPair as ks qtilde rate qtilde' rate' P P') :
    (∀ (Hs x : ℕ → ℝ) (u : Fin (L + 1) → ℕ → ℝ), IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u →
      Hs 0 = 0 → (∀ i, u i 0 = 0) → ∀ t, x t = actualCohortImpulse as ks qtilde rate t) ∧
    (∀ (Hs x : ℕ → ℝ) (u : Fin (L + 1) → ℕ → ℝ), IsEqPath P' (fun t => if t = 0 then 1 else 0) Hs x u →
      Hs 0 = 0 → (∀ i, u i 0 = 0) → ∀ t, x t = actualCohortImpulse as ks qtilde' rate' t) := by
  obtain ⟨ha, hk, ha', hk', hr, hr', hw, hw'⟩ := hP
  have hrate : ∀ i, rate i ≠ 0 := fun i => by
    have := P.hr1 i
    rw [hr i] at this
    linarith
  have hrate' : ∀ i, rate' i ≠ 0 := fun i => by
    have := P'.hr1 i
    rw [hr' i] at this
    linarith
  have hQ : effQ P = qtilde := by
    funext i
    unfold effQ
    rw [hw i, hr i]
    field_simp [hrate i]
    ring
  have hR : effRate P = rate := by
    funext i
    unfold effRate
    rw [hr i]
    ring
  have hQ' : effQ P' = qtilde' := by
    funext i
    unfold effQ
    rw [hw' i, hr' i]
    field_simp [hrate' i]
    ring
  have hR' : effRate P' = rate' := by
    funext i
    unfold effRate
    rw [hr' i]
    ring
  constructor
  · intro Hs x u hp hH0 hu0 t
    rw [(eqPath_reset P hp hH0 hu0 t).1, ha, hk, hQ, hR]
  · intro Hs x u hp hH0 hu0 t
    rw [(eqPath_reset P' hp hH0 hu0 t).1, ha', hk', hQ', hR']

/-- **The true weights of the first group differ by a fixed amount**: at least
`2(K-1) W (D - c) / (4^(K-1) D (1 - a*))`, `K = L + 1 ≥ 2`, whatever the spacing. -/
theorem hardPair_weight_gap (L : ℕ) (hL : 1 ≤ L) (as ks c d W : ℝ) (has1 : as < 1) (hd : 0 ≤ d) (hW : 0 < W)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (P P' : PosEq (L + 1)) (hP : IsHardPair as ks qtilde rate qtilde' rate' P P') :
    2 * L * W * (P.D - c) / (4 ^ L * P.D * (1 - as)) ≤ P.w 0 - P'.w 0 := by
  obtain ⟨-, -, hDA, hDB⟩ := hardPair_D as ks W qtilde rate qtilde' rate' hq hq' P P' hP
  obtain ⟨ha, hk, ha', hk', hrP, hrP', hw, hw'⟩ := hP
  have hDeq : P'.D = P.D := by rw [hDA, hDB]
  have hD : 0 < P.D := P.D_pos
  have h1as : 0 < 1 - as := by linarith
  have hwA : P.w 0 = W * ((2 * L + 1 : ℕ) : ℝ) / 2 ^ (2 * L) * (P.D - (c + d * gridNode L 1)) /
      (P.D * (1 - as)) := by
    rw [posEq_w_eq P 0, hw 0, hrP 0, hq 0, hr 0, ha]
    simp only [Fin.val_zero, mul_zero, zero_add, Nat.choose_one_right]
  have hwB : P'.w 0 = W * ((1 : ℕ) : ℝ) / 2 ^ (2 * L) * (P.D - (c + d * gridNode L 0)) /
      (P.D * (1 - as)) := by
    rw [posEq_w_eq P' 0, hw' 0, hrP' 0, hq' 0, hr' 0, ha', hDeq]
    simp only [Fin.val_zero, mul_zero, Nat.choose_zero_right]
  have h4 : (4 : ℝ) ^ L = 2 ^ (2 * L) := by rw [pow_mul]; norm_num
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h2L : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
  have hg0 : gridNode L 0 = -1 := by unfold gridNode; simp
  have hdiff : P.w 0 - P'.w 0 =
      W * (2 * L * (P.D - c) + (2 * L - 2) * d) / (4 ^ L * P.D * (1 - as)) := by
    rw [hwA, hwB, hg0, h4]
    unfold gridNode
    push_cast
    field_simp
    ring
  rw [hdiff]
  apply div_le_div_of_nonneg_right _ (mul_pos (mul_pos (by positivity) hD) h1as).le
  nlinarith [mul_nonneg (mul_nonneg hW.le (by linarith : (0 : ℝ) ≤ 2 * L - 2)) hd]

/-- **The rates of the first group differ by `2Δη/(2K-1)`.** -/
theorem hardPair_rate_gap (L : ℕ) (as ks c d : ℝ) (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (P P' : PosEq (L + 1)) (hP : IsHardPair as ks qtilde rate qtilde' rate' P P') :
    P.r 0 - P'.r 0 = 2 * d / (2 * L + 1) := by
  obtain ⟨-, -, -, -, hrP, hrP', -, -⟩ := hP
  rw [hrP 0, hrP' 0, hr 0, hr' 0]
  simp only [Fin.val_zero, mul_zero, zero_add]
  unfold gridNode
  push_cast
  ring

/-! ### The reduction from recovery to the pair test -/

/-- If an estimate is within `tol` of `vA` with probability at least `1 - α₀` under `μA` and within `tol` of `vB`
with probability at least `1 - α₀` under `μB`, and the first coordinates differ by more than `2 tol`, then the event
"within `tol` of `vB`" is a test of `μA` against `μB` with both error probabilities at most `α₀`. -/
theorem recovery_decides {n L : ℕ} (μA μB : Measure (ObservationRecord n)) [IsProbabilityMeasure μA]
    [IsProbabilityMeasure μB] (est : ObservationRecord n → Fin (L + 1) → ℝ)
    (hest : ∀ i, Measurable fun x => est x i) (vA vB : Fin (L + 1) → ℝ) (tol α₀ : ℝ)
    (hgap : 2 * tol < vA 0 - vB 0)
    (hA : 1 - α₀ ≤ μA.real (recoverEvent est vA tol)) (hB : 1 - α₀ ≤ μB.real (recoverEvent est vB tol)) :
    MeasurableSet (recoverEvent est vB tol) ∧ μA.real (recoverEvent est vB tol) ≤ α₀ ∧
      μB.real (recoverEvent est vB tol)ᶜ ≤ α₀ := by
  have hmA := measurableSet_recoverEvent est vA tol hest
  have hmB := measurableSet_recoverEvent est vB tol hest
  have hdisj : recoverEvent est vB tol ⊆ (recoverEvent est vA tol)ᶜ := by
    intro x hxB hxA
    have h1 : |est x 0 - vA 0| ≤ tol := hxA 0
    have h2 : |est x 0 - vB 0| ≤ tol := hxB 0
    have h3 := abs_le.mp h1
    have h4 := abs_le.mp h2
    linarith [h3.1, h4.2]
  refine ⟨hmB, ?_, ?_⟩
  · have h := measureReal_mono (μ := μA) hdisj
    rw [measureReal_compl hmA, probReal_univ] at h
    linarith
  · rw [measureReal_compl hmB, probReal_univ]
    linarith

/-- **Price-only recovery needs `c₀ (Δη)^-(4K-2)` experiments.** Let `vA`, `vB` be the vectors to recover in the two
equilibria of the hard pair (true weights, or rates), with first coordinates more than `2 tol` apart. If some
price-only procedure recovers them within `tol` with probability at least `1 - α₀ > 1/2` on a class containing both,
from `N` reset experiments of depth `T`, then `N ≥ 4 v (1 - 2α₀)² / C² · d^-(4K-2)`. -/
theorem price_only_recovery_lower (L : ℕ) (as ks c d W s sF2 sX2 : ℝ) (N T : ℕ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ) (variance : ℝ≥0) (hv : variance ≠ 0)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hd : 0 < d) (hdc : d ≤ c) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (vA vB : Fin (L + 1) → ℝ) (tol α₀ : ℝ) (hgap : 2 * tol < vA 0 - vB 0) (hα : α₀ < 1 / 2)
    (Pcls : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (vA, actualCohortImpulse as ks qtilde rate) ∈ Pcls)
    (hPB : (vB, actualCohortImpulse as ks qtilde' rate') ∈ Pcls)
    (hrec : RecoversWeights N T L variance tol α₀ Pcls) :
    4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 /
        d ^ (4 * (L + 1) - 2) ≤ N := by
  obtain ⟨est, hest, hall⟩ := hrec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLB⟩ :=
    cor_eqdisclosure_ii_pair L as ks c d W s sF2 sX2 N T qtilde rate qtilde' rate' variance hv has0 has1 hks hsF2
      hsX2 hd hdc hcd hW hs hs1 hr hr' hq hq'
  obtain ⟨hm, h1, h2⟩ := recovery_decides (tapLaw N T (actualCohortImpulse as ks qtilde rate) variance)
    (tapLaw N T (actualCohortImpulse as ks qtilde' rate') variance) est hest vA vB tol α₀ hgap (hall _ hPA)
    (hall _ hPB)
  have h := hLB α₀ α₀ (by linarith) _ hm h1 h2
  have e : 1 - α₀ - α₀ = 1 - 2 * α₀ := by ring
  rwa [e] at h

/-! ### The tagged side: least counts -/

/-- The tagged record used for the weights: each group's first flow in each of `N` reset experiments, with
independent `N(0, v_f)` noise. -/
noncomputable def taggedLaw {K : ℕ} (N : ℕ) (m : Fin K → ℝ) (vf : ℝ≥0) : Measure (Fin K → Fin N → ℝ) :=
  Measure.pi fun i : Fin K => Measure.pi fun _ : Fin N => gaussianReal (m i) vf

/-- Some procedure recovers the true weights of every equilibrium of the class `Cls` from `N` tagged reset
experiments: within `ε` in every group, except with probability at most `β`. -/
def TaggedRecovers {K : ℕ} (Cls : Set (PosEq K)) (N : ℕ) (vf : ℝ≥0) (ε β : ℝ) : Prop :=
  ∃ est : (Fin K → Fin N → ℝ) → Fin K → ℝ, (∀ i, Measurable fun X => est X i) ∧
    ∀ P ∈ Cls, ∀ (Hs x : ℕ → ℝ) (u : Fin K → ℕ → ℝ),
      IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u → Hs 0 = 0 → (∀ i, u i 0 = 0) →
      taggedLaw N (fun i => u i 1) vf (⋃ i : Fin K, {X | ε ≤ |est X i - P.w i|}) ≤ ENNReal.ofReal β

/-- The tagged experiments needed for the weights: the least positive `N` at which some procedure recovers them. -/
noncomputable def minTaggedCount {K : ℕ} (Cls : Set (PosEq K)) (vf : ℝ≥0) (ε β : ℝ) : ℕ :=
  sInf {N | 0 < N ∧ TaggedRecovers Cls N vf ε β}

/-- On a class with common effective impact `κ*`, `N ≥ K v_f/(κ*² ε² β)` tagged experiments recover the true
weights (the estimator of Revision 55c). -/
theorem tagged_recovers {K : ℕ} (Cls : Set (PosEq K)) (ks : ℝ) (hks : ∀ P ∈ Cls, P.kstar = ks) (N : ℕ)
    (hN : 0 < N) (vf : ℝ≥0) (ε β : ℝ) (hε : 0 < ε) (hsize : K * (vf : ℝ) ≤ N * ks ^ 2 * ε ^ 2 * β) :
    TaggedRecovers Cls N vf ε β := by
  refine ⟨fun X i => (∑ e, X i e) / N / ks, fun i => by fun_prop, fun P hP Hs x u hp hH0 hu0 => ?_⟩
  have h := eq_tagged_weight_sample_size P hp hH0 hu0 N hN vf ε β hε (by rw [hks P hP]; exact hsize)
  rw [hks P hP] at h
  exact h

/-- The least tagged count for the weights is positive and at most `⌈K v_f/(κ*² ε² β)⌉`, a number free of the
memory rates and their spacing. -/
theorem minTaggedCount_spec {K : ℕ} (hK : 0 < K) (Cls : Set (PosEq K)) (ks : ℝ) (hks0 : 0 < ks)
    (hks : ∀ P ∈ Cls, P.kstar = ks) (vf : ℝ≥0) (hvf : vf ≠ 0) (ε β : ℝ) (hε : 0 < ε) (hβ : 0 < β) :
    0 < minTaggedCount Cls vf ε β ∧
      minTaggedCount Cls vf ε β ≤ ⌈K * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β)⌉₊ := by
  have hvf0 : (0 : ℝ) < vf := lt_of_le_of_ne (NNReal.coe_nonneg vf) (fun h => hvf (NNReal.coe_eq_zero.mp h.symm))
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hden : 0 < ks ^ 2 * ε ^ 2 * β := by positivity
  have hx : 0 < K * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β) := by positivity
  have hN0 : 0 < ⌈K * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β)⌉₊ := Nat.ceil_pos.mpr hx
  have hsize : K * (vf : ℝ) ≤ ⌈K * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β)⌉₊ * ks ^ 2 * ε ^ 2 * β := by
    have h := Nat.le_ceil (K * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β))
    rw [div_le_iff₀ hden] at h
    linarith
  have hmem : ⌈K * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β)⌉₊ ∈ {N | 0 < N ∧ TaggedRecovers Cls N vf ε β} :=
    ⟨hN0, tagged_recovers Cls ks hks _ hN0 vf ε β hε hsize⟩
  exact ⟨(Nat.sInf_mem ⟨_, hmem⟩).1, Nat.sInf_le hmem⟩

/-- Sensitivity of the tagged rate estimate to the three sample means (the constant of Revision 55c). -/
noncomputable def rateLip (ks ωmin ωmax B : ℝ) : ℝ :=
  (2 * (ωmax * |ks| + ωmax * (|ks| + B)) / (ωmin ^ 2 * |ks|) + 1) / |ks|

/-- Some procedure recovers the true memory rate of group `i` in every equilibrium of the class `Cls` from `N`
tagged reset experiments (the group's first two flows and the second price, with independent `N(0, v_f)` noise):
within `tol`, except with probability at most `β`. -/
def TaggedRateRecovers {K : ℕ} (Cls : Set (PosEq K)) (i : Fin K) (N : ℕ) (vf : ℝ≥0) (tol β : ℝ) : Prop :=
  ∃ est : (Fin 3 → Fin N → ℝ) → ℝ, Measurable est ∧
    ∀ P ∈ Cls, ∀ (Hs x : ℕ → ℝ) (u : Fin K → ℕ → ℝ),
      IsEqPath P (fun t => if t = 0 then 1 else 0) Hs x u → Hs 0 = 0 → (∀ j, u j 0 = 0) →
      (Measure.pi fun j : Fin 3 => Measure.pi fun _ : Fin N => gaussianReal (![u i 1, u i 2, x 1] j) vf)
        {X | tol < |est X - P.r i|} ≤ ENNReal.ofReal β

/-- The tagged experiments needed for the rate of group `i`. -/
noncomputable def minTaggedRateCount {K : ℕ} (Cls : Set (PosEq K)) (i : Fin K) (vf : ℝ≥0) (tol β : ℝ) : ℕ :=
  sInf {N | 0 < N ∧ TaggedRateRecovers Cls i N vf tol β}

/-- On a class with common effective impact, the true weight of group `i` in `[ω_min, ω_max]` and the second price
tap bounded by `B`, `N ≥ 3 v_f/(e² β)` tagged experiments recover the rate of group `i` within `rateLip · e`. -/
theorem tagged_rate_recovers {K : ℕ} (Cls : Set (PosEq K)) (i : Fin K) (ks ωmin ωmax B : ℝ) (hωmin : 0 < ωmin)
    (hks : ∀ P ∈ Cls, P.kstar = ks) (hw1 : ∀ P ∈ Cls, ωmin ≤ P.w i) (hw2 : ∀ P ∈ Cls, P.w i ≤ ωmax)
    (hB : ∀ P ∈ Cls, |P.astar * P.kstar + P.kstar ^ 2 * ∑ j, P.wt j| ≤ B)
    (N : ℕ) (hN : 0 < N) (vf : ℝ≥0) (e β : ℝ) (he0 : 0 < e) (he : e ≤ ωmin * |ks| / 2)
    (hsize : 3 * (vf : ℝ) ≤ N * e ^ 2 * β) :
    TaggedRateRecovers Cls i N vf (rateLip ks ωmin ωmax B * e) β := by
  refine ⟨fun X => ((∑ n, X 1 n) / N * ks / ((∑ n, X 0 n) / N) - (∑ n, X 2 n) / N) / ks, by fun_prop,
    fun P hP Hs x u hp hH0 hu0 => ?_⟩
  have hx1 : |x 1| ≤ B := by
    rw [(eqPath_reset_taps P hp hH0 hu0).2.2.2]
    exact hB P hP
  have h := eq_tagged_rate_sample_size P hp hH0 hu0 N hN i ωmin ωmax B hωmin (hw1 P hP) (hw2 P hP) hx1 vf e β he0
    (by rw [hks P hP]; exact he) hsize
  rw [hks P hP] at h
  exact h

/-- The least tagged count for the rate of group `i` at tolerance `τ` is positive and at most
`⌈3 v_f rateLip² / (τ² β)⌉`. -/
theorem minTaggedRateCount_spec {K : ℕ} (Cls : Set (PosEq K)) (i : Fin K) (ks ωmin ωmax B : ℝ) (hks0 : 0 < ks)
    (hωmin : 0 < ωmin) (hωle : ωmin ≤ ωmax) (hB0 : 0 ≤ B)
    (hks : ∀ P ∈ Cls, P.kstar = ks) (hw1 : ∀ P ∈ Cls, ωmin ≤ P.w i) (hw2 : ∀ P ∈ Cls, P.w i ≤ ωmax)
    (hB : ∀ P ∈ Cls, |P.astar * P.kstar + P.kstar ^ 2 * ∑ j, P.wt j| ≤ B)
    (vf : ℝ≥0) (hvf : vf ≠ 0) (τ β : ℝ) (hτ : 0 < τ) (hβ : 0 < β)
    (hτle : τ ≤ rateLip ks ωmin ωmax B * ωmin * |ks| / 2) :
    0 < minTaggedRateCount Cls i vf τ β ∧
      minTaggedRateCount Cls i vf τ β ≤ ⌈3 * (vf : ℝ) * rateLip ks ωmin ωmax B ^ 2 / (τ ^ 2 * β)⌉₊ := by
  have hvf0 : (0 : ℝ) < vf := lt_of_le_of_ne (NNReal.coe_nonneg vf) (fun h => hvf (NNReal.coe_eq_zero.mp h.symm))
  have hωmax : 0 < ωmax := lt_of_lt_of_le hωmin hωle
  have habs : 0 < |ks| := abs_pos.mpr hks0.ne'
  have hLc : 0 < rateLip ks ωmin ωmax B := by unfold rateLip; positivity
  set Lc := rateLip ks ωmin ωmax B with hLcdef
  have hden : 0 < τ ^ 2 * β := by positivity
  have hx : 0 < 3 * (vf : ℝ) * Lc ^ 2 / (τ ^ 2 * β) := by positivity
  have hN0 : 0 < ⌈3 * (vf : ℝ) * Lc ^ 2 / (τ ^ 2 * β)⌉₊ := Nat.ceil_pos.mpr hx
  have he0 : 0 < τ / Lc := div_pos hτ hLc
  have he : τ / Lc ≤ ωmin * |ks| / 2 := by
    rw [div_le_iff₀ hLc]
    linarith
  have hsize : 3 * (vf : ℝ) ≤ ⌈3 * (vf : ℝ) * Lc ^ 2 / (τ ^ 2 * β)⌉₊ * (τ / Lc) ^ 2 * β := by
    have h := Nat.le_ceil (3 * (vf : ℝ) * Lc ^ 2 / (τ ^ 2 * β))
    rw [div_le_iff₀ hden] at h
    have hLc2 : 0 < Lc ^ 2 := by positivity
    have hform : (⌈3 * (vf : ℝ) * Lc ^ 2 / (τ ^ 2 * β)⌉₊ : ℝ) * (τ / Lc) ^ 2 * β =
        (⌈3 * (vf : ℝ) * Lc ^ 2 / (τ ^ 2 * β)⌉₊ : ℝ) * (τ ^ 2 * β) / Lc ^ 2 := by
      field_simp
    rw [hform, le_div_iff₀ hLc2]
    linarith
  have hrec := tagged_rate_recovers Cls i ks ωmin ωmax B hωmin hks hw1 hw2 hB _ hN0 vf (τ / Lc) β he0 he hsize
  rw [← hLcdef, mul_div_cancel₀ τ hLc.ne'] at hrec
  have hmem : ⌈3 * (vf : ℝ) * Lc ^ 2 / (τ ^ 2 * β)⌉₊ ∈ {N | 0 < N ∧ TaggedRateRecovers Cls i N vf τ β} :=
    ⟨hN0, hrec⟩
  exact ⟨(Nat.sInf_mem ⟨_, hmem⟩).1, Nat.sInf_le hmem⟩

/-! ### The composition -/

/-- **Corollary S8.2(ii), weights.** On the hard pair of equilibria (`K = L + 1 ≥ 2` groups, spacing `d = Δη`), fix
a tolerance below half the gap of the true weights, confidence `1 - α₀ > 1/2` for the price-only observer, and
accuracy `ε` and confidence `1 - β` for the tagged observer. Then

* every number `N` of price-only reset experiments at which some procedure recovers the true weights on a class
  containing the pair has `N ≥ c₀ d^-(4K-2)`;
* the least number of tagged experiments is positive and at most `N_t = ⌈K v_f/(κ*² ε² β)⌉`, free of `d`;
* hence `N / minTaggedCount ≥ (c₀/N_t) d^-(4K-2)`, and the same with the least price-only count taken as an
  extended number (infinite if no number suffices). -/
theorem cor_eqdisclosure_ii_weights (L : ℕ) (hL : 1 ≤ L) (as ks c d W s sF2 sX2 : ℝ) (T : ℕ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ) (variance : ℝ≥0) (hv : variance ≠ 0) (vf : ℝ≥0) (hvf : vf ≠ 0)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hd : 0 < d) (hdc : d ≤ c) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (P P' : PosEq (L + 1)) (hP : IsHardPair as ks qtilde rate qtilde' rate' P P')
    (tol α₀ ε β : ℝ) (htol : 2 * tol < 2 * L * W * (P.D - c) / (4 ^ L * P.D * (1 - as))) (hα : α₀ < 1 / 2)
    (hε : 0 < ε) (hβ : 0 < β) (Pcls : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (P.w, actualCohortImpulse as ks qtilde rate) ∈ Pcls)
    (hPB : (P'.w, actualCohortImpulse as ks qtilde' rate') ∈ Pcls) :
    (∀ N : ℕ, RecoversWeights N T L variance tol α₀ Pcls →
      4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 / d ^ (4 * (L + 1) - 2) ≤ N) ∧
    0 < minTaggedCount {P, P'} vf ε β ∧
    minTaggedCount {P, P'} vf ε β ≤ ⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β)⌉₊ ∧
    (∀ N : ℕ, RecoversWeights N T L variance tol α₀ Pcls →
      4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 /
        (⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β)⌉₊ : ℝ) / d ^ (4 * (L + 1) - 2) ≤
        (N : ℝ) / minTaggedCount {P, P'} vf ε β) ∧
    ENNReal.ofReal (4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 /
        (⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β)⌉₊ : ℝ) / d ^ (4 * (L + 1) - 2)) *
        (minTaggedCount {P, P'} vf ε β : ℝ≥0∞) ≤ minRecoveryCountE T L variance tol α₀ Pcls := by
  have hgap := hardPair_weight_gap L hL as ks c d W has1 hd.le hW qtilde rate qtilde' rate' hr hr' hq hq' P P' hP
  have hprice : ∀ N : ℕ, RecoversWeights N T L variance tol α₀ Pcls →
      4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 / d ^ (4 * (L + 1) - 2) ≤ N :=
    fun N hrec => price_only_recovery_lower L as ks c d W s sF2 sX2 N T qtilde rate qtilde' rate' variance hv has0
      has1 hks hsF2 hsX2 hd hdc hcd hW hs hs1 hr hr' hq hq' P.w P'.w tol α₀ (lt_of_lt_of_le htol hgap) hα Pcls hPA
      hPB hrec
  have hcls : ∀ Q ∈ ({P, P'} : Set (PosEq (L + 1))), Q.kstar = ks := by
    intro Q hQ
    rcases Set.mem_insert_iff.mp hQ with h | h
    · rw [h]; exact hP.2.1
    · rw [Set.mem_singleton_iff.mp h]; exact hP.2.2.2.1
  obtain ⟨hmpos, hmle⟩ := minTaggedCount_spec (Nat.succ_pos L) {P, P'} ks hks hcls vf hvf ε β hε hβ
  set c0 := 4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
    (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 with hc0
  set Nt := ⌈((L + 1 : ℕ) : ℝ) * (vf : ℝ) / (ks ^ 2 * ε ^ 2 * β)⌉₊ with hNt
  set m := minTaggedCount {P, P'} vf ε β with hm
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hNtr : (m : ℝ) ≤ Nt := by exact_mod_cast hmle
  have hNt0 : (0 : ℝ) < Nt := lt_of_lt_of_le hmr hNtr
  have hratio : ∀ N : ℕ, RecoversWeights N T L variance tol α₀ Pcls →
      c0 / (Nt : ℝ) / d ^ (4 * (L + 1) - 2) ≤ (N : ℝ) / m := by
    intro N hrec
    have h := hprice N hrec
    calc c0 / (Nt : ℝ) / d ^ (4 * (L + 1) - 2) = c0 / d ^ (4 * (L + 1) - 2) / Nt := div_right_comm _ _ _
      _ ≤ (N : ℝ) / Nt := div_le_div_of_nonneg_right h hNt0.le
      _ ≤ (N : ℝ) / m := div_le_div_of_nonneg_left (Nat.cast_nonneg N) hmr hNtr
  refine ⟨hprice, hmpos, hmle, hratio, ?_⟩
  refine le_iInf₂ fun N hN => ?_
  have h := hratio N hN
  rw [le_div_iff₀ hmr] at h
  have hy : 0 ≤ c0 / (Nt : ℝ) / d ^ (4 * (L + 1) - 2) := by rw [hc0]; positivity
  calc ENNReal.ofReal (c0 / (Nt : ℝ) / d ^ (4 * (L + 1) - 2)) * (m : ℝ≥0∞)
      = ENNReal.ofReal (c0 / (Nt : ℝ) / d ^ (4 * (L + 1) - 2) * (m : ℝ)) := by
        rw [ENNReal.ofReal_mul hy, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (N : ℝ) := ENNReal.ofReal_le_ofReal h
    _ = (N : ℝ≥0∞) := ENNReal.ofReal_natCast N

/-- **Corollary S8.2(ii), rates.** On the hard pair of equilibria with `d = Δη ≤ 1`, fix a tolerance `φ d` for the
rates with `φ < 1/(2K-1)` (so that recovering the rates decides between the two equilibria), with the true weight
of the first group in `[ω_min, ω_max]` in both. Then

* every number `N` of price-only reset experiments at which some procedure recovers the rates within `φ d` on a
  class containing the pair has `N ≥ c₀ d^-(4K-2)`;
* the least number of tagged experiments for the rate of the first group is positive and at most
  `⌈3 v_f Λ²/(φ² d² β)⌉`, of order `d^-2` (`Λ = rateLip`);
* hence `N / minTaggedRateCount ≥ c₀ / (3 v_f Λ²/(φ² β) + 1) · d^-(4K-4)`. -/
theorem cor_eqdisclosure_ii_rates (L : ℕ) (as ks c d W s sF2 sX2 : ℝ) (T : ℕ)
    (qtilde rate qtilde' rate' : Fin (L + 1) → ℝ) (variance : ℝ≥0) (hv : variance ≠ 0) (vf : ℝ≥0) (hvf : vf ≠ 0)
    (has0 : 0 ≤ as) (has1 : as < 1) (hks : 0 < ks) (hsF2 : 0 < sF2) (hsX2 : 0 < sX2)
    (hd : 0 < d) (hd1 : d ≤ 1) (hdc : d ≤ c) (hcd : c + d < 1) (hW : 0 < W)
    (hs : |as| + |ks| * (W / (1 - (c + d))) ≤ s) (hs1 : s < 1)
    (hr : ∀ i : Fin (L + 1), 1 - rate i = c + d * gridNode L (2 * (i : ℕ) + 1))
    (hr' : ∀ i : Fin (L + 1), 1 - rate' i = c + d * gridNode L (2 * (i : ℕ)))
    (hq : ∀ i : Fin (L + 1), qtilde i * rate i = W * ((2 * L + 1).choose (2 * (i : ℕ) + 1) : ℝ) / 2 ^ (2 * L))
    (hq' : ∀ i : Fin (L + 1), qtilde' i * rate' i = W * ((2 * L + 1).choose (2 * (i : ℕ)) : ℝ) / 2 ^ (2 * L))
    (P P' : PosEq (L + 1)) (hP : IsHardPair as ks qtilde rate qtilde' rate' P P')
    (ωmin ωmax : ℝ) (hωmin : 0 < ωmin) (hw1 : ωmin ≤ P.w 0) (hw2 : P.w 0 ≤ ωmax) (hw1' : ωmin ≤ P'.w 0)
    (hw2' : P'.w 0 ≤ ωmax)
    (φ α₀ β : ℝ) (hφ0 : 0 < φ) (hφ : φ < 1 / (2 * L + 1)) (hα : α₀ < 1 / 2) (hβ : 0 < β)
    (hφd : φ * d ≤ rateLip ks ωmin ωmax (as * ks + ks ^ 2 * W) * ωmin * |ks| / 2)
    (Rcls : Set ((Fin (L + 1) → ℝ) × (ℕ → ℝ)))
    (hPA : (P.r, actualCohortImpulse as ks qtilde rate) ∈ Rcls)
    (hPB : (P'.r, actualCohortImpulse as ks qtilde' rate') ∈ Rcls) :
    (∀ N : ℕ, RecoversWeights N T L variance (φ * d) α₀ Rcls →
      4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 / d ^ (4 * (L + 1) - 2) ≤ N) ∧
    0 < minTaggedRateCount {P, P'} 0 vf (φ * d) β ∧
    minTaggedRateCount {P, P'} 0 vf (φ * d) β ≤
      ⌈3 * (vf : ℝ) * rateLip ks ωmin ωmax (as * ks + ks ^ 2 * W) ^ 2 / ((φ * d) ^ 2 * β)⌉₊ ∧
    (∀ N : ℕ, RecoversWeights N T L variance (φ * d) α₀ Rcls →
      4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 /
        (3 * (vf : ℝ) * rateLip ks ωmin ωmax (as * ks + ks ^ 2 * W) ^ 2 / (φ ^ 2 * β) + 1) / d ^ (4 * L) ≤
        (N : ℝ) / minTaggedRateCount {P, P'} 0 vf (φ * d) β) := by
  obtain ⟨hsA, hsB, -, -⟩ := hardPair_D as ks W qtilde rate qtilde' rate' hq hq' P P' hP
  have hrgap := hardPair_rate_gap L as ks c d qtilde rate qtilde' rate' hr hr' P P' hP
  have h2L : (0 : ℝ) < 2 * L + 1 := by positivity
  have hgap : 2 * (φ * d) < P.r 0 - P'.r 0 := by
    rw [hrgap]
    rw [lt_div_iff₀ h2L] at hφ
    rw [lt_div_iff₀ h2L]
    nlinarith
  have hprice : ∀ N : ℕ, RecoversWeights N T L variance (φ * d) α₀ Rcls →
      4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
        (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 / d ^ (4 * (L + 1) - 2) ≤ N :=
    fun N hrec => price_only_recovery_lower L as ks c d W s sF2 sX2 N T qtilde rate qtilde' rate' variance hv has0
      has1 hks hsF2 hsX2 hd hdc hcd hW hs hs1 hr hr' hq hq' P.r P'.r (φ * d) α₀ hgap hα Rcls hPA hPB hrec
  have hB0 : 0 ≤ as * ks + ks ^ 2 * W := by positivity
  have hcls : ∀ (X : PosEq (L + 1) → Prop), X P → X P' → ∀ Q ∈ ({P, P'} : Set (PosEq (L + 1))), X Q := by
    intro X hXP hXP' Q hQ
    rcases Set.mem_insert_iff.mp hQ with h | h
    · rw [h]; exact hXP
    · rw [Set.mem_singleton_iff.mp h]; exact hXP'
  have hBP : |P.astar * P.kstar + P.kstar ^ 2 * ∑ j, P.wt j| ≤ as * ks + ks ^ 2 * W := by
    rw [hP.1, hP.2.1, hsA, abs_of_nonneg hB0]
  have hBP' : |P'.astar * P'.kstar + P'.kstar ^ 2 * ∑ j, P'.wt j| ≤ as * ks + ks ^ 2 * W := by
    rw [hP.2.2.1, hP.2.2.2.1, hsB, abs_of_nonneg hB0]
  have hτ : 0 < φ * d := mul_pos hφ0 hd
  obtain ⟨hmpos, hmle⟩ := minTaggedRateCount_spec {P, P'} 0 ks ωmin ωmax (as * ks + ks ^ 2 * W) hks hωmin
    (hw1.trans hw2) hB0 (hcls (fun Q => Q.kstar = ks) hP.2.1 hP.2.2.2.1)
    (hcls (fun Q => ωmin ≤ Q.w 0) hw1 hw1') (hcls (fun Q => Q.w 0 ≤ ωmax) hw2 hw2')
    (hcls (fun Q => |Q.astar * Q.kstar + Q.kstar ^ 2 * ∑ j, Q.wt j| ≤ as * ks + ks ^ 2 * W) hBP hBP')
    vf hvf (φ * d) β hτ hβ hφd
  refine ⟨hprice, hmpos, hmle, fun N hrec => ?_⟩
  have hvf0 : (0 : ℝ) ≤ vf := NNReal.coe_nonneg vf
  set Lc := rateLip ks ωmin ωmax (as * ks + ks ^ 2 * W) with hLc
  set c0 := 4 * (variance : ℝ) * (1 - 2 * α₀) ^ 2 /
    (2 * ks ^ 2 * W / ((1 - (c + d)) ^ (2 * L + 2) * (1 - s) ^ 2)) ^ 2 with hc0
  set x := 3 * (vf : ℝ) * Lc ^ 2 / (φ ^ 2 * β) with hx
  set Nt := ⌈3 * (vf : ℝ) * Lc ^ 2 / ((φ * d) ^ 2 * β)⌉₊ with hNt
  set m := minTaggedRateCount {P, P'} 0 vf (φ * d) β with hm
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hNtr : (m : ℝ) ≤ Nt := by exact_mod_cast hmle
  have hNt0 : (0 : ℝ) < Nt := lt_of_lt_of_le hmr hNtr
  have hd2 : 0 < d ^ 2 := by positivity
  have hxd : 3 * (vf : ℝ) * Lc ^ 2 / ((φ * d) ^ 2 * β) = x / d ^ 2 := by
    rw [hx]
    field_simp
  have hNtle : (Nt : ℝ) ≤ (x + 1) / d ^ 2 := by
    have h1 : (Nt : ℝ) < x / d ^ 2 + 1 := by
      rw [hNt, hxd]
      exact Nat.ceil_lt_add_one (div_nonneg hx0 hd2.le)
    have h2 : (1 : ℝ) ≤ 1 / d ^ 2 := by
      rw [le_div_iff₀ hd2]
      nlinarith
    have h3 : (x + 1) / d ^ 2 = x / d ^ 2 + 1 / d ^ 2 := by ring
    linarith
  have h := hprice N hrec
  have hp : d ^ (4 * (L + 1) - 2) = d ^ (4 * L) * d ^ 2 := by
    rw [← pow_add]
    congr 1
  have hd4 : 0 < d ^ (4 * L) := by positivity
  calc c0 / (x + 1) / d ^ (4 * L) = c0 / d ^ (4 * (L + 1) - 2) / ((x + 1) / d ^ 2) := by
        rw [hp]
        field_simp
    _ ≤ (N : ℝ) / ((x + 1) / d ^ 2) := div_le_div_of_nonneg_right h (by positivity)
    _ ≤ (N : ℝ) / Nt := div_le_div_of_nonneg_left (Nat.cast_nonneg N) hNt0 hNtle
    _ ≤ (N : ℝ) / m := div_le_div_of_nonneg_left (Nat.cast_nonneg N) hmr hNtr

end Paper1Revision64
