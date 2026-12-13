import PublicationRevision88c

/-!
# Paper 1, Revision 88d: the impact is nonzero; one population can have two low-impact equilibria

* `InventoryEq.kappa_ne`: at every solution of the system of Main Theorem 5.1(i) the impact is nonzero, so the
  hypothesis `κ ≠ 0` of `supp_S3_2_i` and `supp_S3_2_ii` always holds. `supp_S3_2_i_all`, `supp_S3_2_ii_all` state the
  two parts without it.
* `same_population_two_laws`: one positive group and one set of dealer primitives with two low-impact equilibria whose
  pricing-error records have different laws. So the merged measure alone does not determine the law of the record, and
  the last sentence of Main Theorem 5.3(iii) needs a fixed root, as in `main_5_3_iii`, or the principal root, as in
  `main_5_3_iii_principal`.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision88

open Paper1Revision33 Paper1Revision82 Paper1Revision84

theorem InventoryEq.kappa_ne {a A sF sX κ D V : ℝ} {K : ℕ} {w r : Fin K → ℝ} (hp : Primitives a A sF sX)
    (h : InventoryEq a A sF sX κ D V w r) : κ ≠ 0 := by
  intro h0
  have h1 := h.dealer
  rw [h0, zero_mul] at h1
  exact mul_ne_zero (mul_pos hp.A0 (h.V_pos hp)).ne' h.D_ne h1.symm

/-- **Supplement Theorem S3.2(i)**, with the printed hypotheses (memory rates in `[0, 1)` in the model). -/
theorem supp_S3_2_i_all {a A sF sX κ D V : ℝ} (hp : Primitives a A sF sX) {K : ℕ} {w r : Fin K → ℝ}
    (hE : InventoryEq a A sF sX κ D V w r) (hDa : D ≠ a) (hr1 : ∀ i, r i < 1) :
    (∀ {ξ H x : ℕ → ℝ} {u : Fin K → ℕ → ℝ}, (∀ i t, u i (t+1) = r i*u i t+w i*x t) →
      (∀ t, H (t+1) = a*H t-(∑ i, u i (t+1)+ξ (t+1))) →
      (∀ t, x t = -κ*H t+κ*∑ i, u i (t+1)/(D-r i)) →
      ∀ t, x (t+1) = a/D*x t+κ/D*(ξ (t+1)+∑ i, (D-a)/(D-r i)*u i (t+1)) ∧
        ∀ i, (D-a)/(D-r i)*u i (t+1) = r i*((D-a)/(D-r i)*u i t)+effectiveMass w r D a i*x t) ∧
    PowerSeries.mk (fun n => κ/D*Paper1Revision38.causalInverse (populationTap Finset.univ w r D a κ) n) *
        ((CurrentMM.tfBottomRev (a/D) (κ/D) (effectiveMass w r D a) r : Polynomial ℝ) : PowerSeries ℝ) =
      ((CurrentMM.tfTopRev (κ/D) r : Polynomial ℝ) : PowerSeries ℝ) ∧
    (SchurStable κ D a w r ↔ LoopStable (a/D) (κ/D) (effectiveMass w r D a) r) := by
  obtain ⟨h1, -, h2, h3⟩ := supp_S3_2_i hE (hE.kappa_ne hp) hDa fun i => (hr1 i).ne
  exact ⟨h1, h2, h3⟩

open Polynomial in
/-- **Supplement Theorem S3.2(ii)**, with the printed hypotheses. -/
theorem supp_S3_2_ii_all {a A sF sX κ D V : ℝ} (hp : Primitives a A sF sX) {K : ℕ} {w r : Fin K → ℝ}
    (hE : InventoryEq a A sF sX κ D V w r) (ha : 0 < a) (hDa : D ≠ a)
    (hinj : Function.Injective r) (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hw : ∀ i, w i ≠ 0) :
    (∀ z : ℂ, ((CurrentMM.tfTop (κ/D) r).map (algebraMap ℝ ℂ)).eval z = 0 ↔ z = 0 ∨ ∃ i, z = (r i:ℂ)) ∧
    (∀ z : ℂ, ((CurrentMM.tfTop (κ/D) r).map (algebraMap ℝ ℂ)).eval z = 0 →
      ((CurrentMM.tfBottom (a/D) (κ/D) (effectiveMass w r D a) r).map (algebraMap ℝ ℂ)).eval z ≠ 0) ∧
    (∀ z : ℂ, ((CurrentMM.tfTop (κ/D) r).map (algebraMap ℝ ℂ)).eval z = 0 → ‖z‖ < 1) :=
  supp_S3_2_ii hE ha (hE.kappa_ne hp) hDa hinj hr0 hr1 hw

/-- **One population, two low-impact equilibria, two laws.** `ā = 2/5`, `A = 1/5`, `σ_F = 3/5`, `σ_ξ = 1`, one group
with weight `33/215` and memory rate `728/1075`; `D = 4/5` and `D' = 91/100`. Both equilibria exist as stationary
processes (`stationary_equilibrium_exists`), and whatever processes realize them, some record length has different
laws. -/
theorem same_population_two_laws :
    ∃ (a A sF sX D D' V V' : ℝ) (w r : Fin 1 → ℝ) (v : ℝ≥0), Primitives a A sF sX ∧ (v:ℝ) = sX^2 ∧
      (∀ i, 0 < w i) ∧ (∀ i, r i ∈ Ioo (0:ℝ) 1) ∧ (∀ i, r i < D) ∧ (∀ i, r i < D') ∧ D ≠ D' ∧ D ≤ 1 ∧ D' ≤ 1 ∧
      InventoryEq a A sF sX (kappaLow a A sF sX D) D V w r ∧
      InventoryEq a A sF sX (kappaLow a A sF sX D') D' V' w r ∧
      ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
        [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ H x : ℤ → Ω → ℝ} {u : Fin 1 → ℤ → Ω → ℝ}
        {ξ' H' x' : ℤ → Ω' → ℝ} {u' : Fin 1 → ℤ → Ω' → ℝ},
        StationaryPath P Finset.univ w r a (kappaLow a A sF sX D) D ξ H x u → GaussianShocks P ξ v →
        StationaryPath P' Finset.univ w r a (kappaLow a A sF sX D') D' ξ' H' x' u' → GaussianShocks P' ξ' v →
        ¬ ∀ n, P.map (errorRecord x n 0) = P'.map (errorRecord x' n 0) := by
  have hp : Primitives (2/5) (1/5) (3/5) 1 := by constructor <;> norm_num
  have sq (y s : ℝ) (hs : 0 ≤ s) (h : y = s^2) : Real.sqrt y = s := by rw [h]; exact Real.sqrt_sq hs
  have k1 : kappaLow (2/5) (1/5) (3/5) 1 (4/5) = 4/25 := by
    unfold kappaLow CurrentMM.p1KappaMinus
    rw [sq _ (8/25) (by norm_num) (by norm_num)]; norm_num
  have k2 : kappaLow (2/5) (1/5) (3/5) 1 (91/100) = 273/2000 := by
    unfold kappaLow CurrentMM.p1KappaMinus
    rw [sq _ (9/20) (by norm_num) (by norm_num)]; norm_num
  have hw : ∀ i : Fin 1, (0:ℝ) < (fun _ => 33/215) i := fun _ => by norm_num
  have hr0 : ∀ i : Fin 1, (0:ℝ) ≤ (fun _ => 728/1075) i := fun _ => by norm_num
  have e1 := equilibrium_of_root hp hw hr0 (D := 4/5) (by norm_num) (fun _ => by norm_num) (by
    unfold CurrentMM.p1Fcut CurrentMM.p1SM
    rw [show CurrentMM.p1KappaMinus (2/5) (1/5) ((3/5)^2) (1^2) (4/5) = 4/25 from k1]
    simp; norm_num)
  have e2 := equilibrium_of_root hp hw hr0 (D := 91/100) (by norm_num) (fun _ => by norm_num) (by
    unfold CurrentMM.p1Fcut CurrentMM.p1SM
    rw [show CurrentMM.p1KappaMinus (2/5) (1/5) ((3/5)^2) (1^2) (91/100) = 273/2000 from k2]
    simp; norm_num)
  refine ⟨2/5, 1/5, 3/5, 1, 4/5, 91/100, _, _, fun _ => 33/215, fun _ => 728/1075, 1, hp, by norm_num, hw,
    fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num, by norm_num, by norm_num, by norm_num, e1, e2, ?_⟩
  intro Ω Ω' _ _ P P' _ _ ξ H x u ξ' H' x' u' hx hξ hx' hξ' hlaw
  have h := (main_5_3_iii hp (v := 1) (by norm_num) e1 e2 (by norm_num) (by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) hr0 (fun _ => by norm_num) hr0 (fun _ => by norm_num) rfl rfl hx hξ hx' hξ').1 hlaw
  exact absurd h.2.2.1 (by norm_num)

end Paper1Revision88
