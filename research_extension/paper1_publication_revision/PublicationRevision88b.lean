import PublicationRevision88a
import PublicationRevision67
import PublicationRevision55c

/-!
# Paper 1, Revision 88b: stationary equilibria with weights of any sign

Revisions 82 and 84 treat nonnegative populations. Here the weights have any sign and the hypothesis is the one
printed in Main Theorem 5.1(i): the state dynamics are Schur stable (every eigenvalue of `inventoryTransC`,
Revision 59, lies in the open unit disk).

* `causalPair_of_schur`: the autoregressive coefficients of the reduced form and their impulse response are
  absolutely summable.
* `record_law_of_causalPair`, `stationaryPath_exists_of_causalPair`: the law of a record, and existence of the process.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision88

open Paper1Revision27 Paper1Revision31 Paper1Revision33 Paper1Revision82 Paper1Revision84
open Paper1Revision59 (inventoryTransC)
open Paper1Revision67 (shockVec inventoryLin powers_decay_of_eigenvalues_lt_one)
open Paper1Revision38 (causalInverse causalInverse_zero)

/-- The state dynamics of the inventory economy are Schur stable: every eigenvalue of the transition of
`(H_t, u_{·,t+1})` lies in the open unit disk (Main Theorem 5.1(i)). -/
def SchurStable {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ) : Prop :=
  ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ inventoryTransC κ D ab w r z = ζ • z) → ‖ζ‖ < 1

section State

variable {K : ℕ} (κ D ab : ℝ) (w r : Fin K → ℝ)

/-- The pricing law `x = -κ H + κ ∑ u_i/(D - r_i)` on a state. -/
noncomputable def statePrice (z : Option (Fin K) → ℂ) : ℂ :=
  -(κ:ℂ)*z none + (κ:ℂ)*∑ i, z (some i)/((D:ℂ)-(r i:ℂ))

/-- The state `n` dates after a unit flow shock at rest. -/
noncomputable def shockState (n : ℕ) : Option (Fin K) → ℂ := (inventoryTransC κ D ab w r)^[n] (shockVec κ D w)

variable {κ D ab w r}

theorem statePrice_trans (hD0 : D ≠ 0) (hDr : ∀ i, D-r i ≠ 0) (hroot : D-1+κ*finiteStieltjes Finset.univ w r D = 0)
    (z : Option (Fin K) → ℂ) :
    (∀ j, inventoryTransC κ D ab w r z (some j) =
      (r j:ℂ)*z (some j) + (w j:ℂ)*statePrice κ D r (inventoryTransC κ D ab w r z)) ∧
    statePrice κ D r (inventoryTransC κ D ab w r z) = ((ab/D:ℝ):ℂ)*statePrice κ D r z +
      (((D-ab)/D:ℝ):ℂ)*∑ i, ((κ/(D-r i):ℝ):ℂ)*z (some i) := by
  have hDC : (D:ℂ) ≠ 0 := by exact_mod_cast hD0
  have hrC (i : Fin K) : (D:ℂ)-(r i:ℂ) ≠ 0 := by exact_mod_cast hDr i
  have hS : (κ:ℂ)*∑ i, (w i:ℂ)/((D:ℂ)-(r i:ℂ)) = 1-(D:ℂ) := by
    have : ((κ*finiteStieltjes Finset.univ w r D : ℝ):ℂ) = ((1-D : ℝ):ℂ) := by congr 1; linarith
    simpa [finiteStieltjes] using this
  set X : ℂ := (-(κ:ℂ)*((ab:ℂ)*z none - ∑ k, z (some k)) + (κ:ℂ)*∑ k, (r k:ℂ)*z (some k)/((D:ℂ)-(r k:ℂ)))/(D:ℂ)
    with hX
  have hj (j : Fin K) : inventoryTransC κ D ab w r z (some j) = (r j:ℂ)*z (some j) + (w j:ℂ)*X := rfl
  have hsum : ∑ i, ((r i:ℂ)*z (some i)+(w i:ℂ)*X)/((D:ℂ)-(r i:ℂ)) =
      ∑ i, (r i:ℂ)*z (some i)/((D:ℂ)-(r i:ℂ)) + X*∑ i, (w i:ℂ)/((D:ℂ)-(r i:ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hDX : (D:ℂ)*X = -(κ:ℂ)*((ab:ℂ)*z none - ∑ k, z (some k)) +
      (κ:ℂ)*∑ k, (r k:ℂ)*z (some k)/((D:ℂ)-(r k:ℂ)) := by rw [hX]; field_simp
  have hp : statePrice κ D r (inventoryTransC κ D ab w r z) = X := by
    have hn : inventoryTransC κ D ab w r z none = (ab:ℂ)*z none - ∑ k, z (some k) := rfl
    unfold statePrice
    simp only [hj, hn]
    rw [hsum, mul_add]
    linear_combination X*hS - hDX
  refine ⟨fun j => by rw [hp]; exact hj j, ?_⟩
  rw [hp, hX, div_eq_iff hDC]
  unfold statePrice
  have h1 : ∑ i, ((κ/(D-r i):ℝ):ℂ)*z (some i) = (κ:ℂ)*∑ i, z (some i)/((D:ℂ)-(r i:ℂ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have h2 : ∑ k, (r k:ℂ)*z (some k)/((D:ℂ)-(r k:ℂ)) =
      (D:ℂ)*∑ i, z (some i)/((D:ℂ)-(r i:ℂ)) - ∑ i, z (some i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hrC i
    field_simp; ring
  rw [h1, h2]
  push_cast
  field_simp
  ring

theorem statePrice_shock (hD0 : D ≠ 0) (hroot : D-1+κ*finiteStieltjes Finset.univ w r D = 0) :
    statePrice κ D r (shockVec κ D w) = ((κ/D:ℝ):ℂ) := by
  have hDC : (D:ℂ) ≠ 0 := by exact_mod_cast hD0
  have hS : (κ:ℂ)*∑ i, (w i:ℂ)/((D:ℂ)-(r i:ℂ)) = 1-(D:ℂ) := by
    have : ((κ*finiteStieltjes Finset.univ w r D : ℝ):ℂ) = ((1-D : ℝ):ℂ) := by congr 1; linarith
    simpa [finiteStieltjes] using this
  have h1 : ∑ i, (w i:ℂ)*((κ:ℂ)/(D:ℂ))/((D:ℂ)-(r i:ℂ)) =
      ((κ:ℂ)/(D:ℂ))*∑ i, (w i:ℂ)/((D:ℂ)-(r i:ℂ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [statePrice, shockVec, Option.elim_none, Option.elim_some]
  rw [h1]
  push_cast
  field_simp
  linear_combination (κ:ℂ)*hS

/-- The flow of group `j` after a shock is the discounted sum of past price responses. -/
theorem shockState_flow (hD0 : D ≠ 0) (hDr : ∀ i, D-r i ≠ 0)
    (hroot : D-1+κ*finiteStieltjes Finset.univ w r D = 0) (j : Fin K) (n : ℕ) :
    shockState κ D ab w r n (some j) =
      ∑ k ∈ Finset.range (n+1), ((w j*r j^k:ℝ):ℂ)*statePrice κ D r (shockState κ D ab w r (n-k)) := by
  induction n with
  | zero =>
    have h1 : shockVec κ D w (some j) = (w j:ℂ)*((κ/D:ℝ):ℂ) := by simp [shockVec]
    simp only [shockState, Function.iterate_zero, id_eq, zero_add, Finset.sum_range_one, pow_zero, mul_one,
      Nat.sub_zero, h1, statePrice_shock hD0 hroot]
  | succ n ih =>
    have hs : shockState κ D ab w r (n+1) = inventoryTransC κ D ab w r (shockState κ D ab w r n) :=
      Function.iterate_succ_apply' _ _ _
    rw [Finset.sum_range_succ', hs, (statePrice_trans hD0 hDr hroot _).1 j, ih, Finset.mul_sum]
    simp only [Nat.add_sub_add_right, pow_zero, mul_one, Nat.sub_zero, hs]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring

/-- **The price response to a unit flow shock is `κ/D` times the impulse response of the reduced form.** -/
theorem shock_response (hD0 : D ≠ 0) (hDr : ∀ i, D-r i ≠ 0)
    (hroot : D-1+κ*finiteStieltjes Finset.univ w r D = 0) (n : ℕ) :
    statePrice κ D r (shockState κ D ab w r n) =
      ((κ/D*causalInverse (populationTap Finset.univ w r D ab κ) n:ℝ):ℂ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [causalInverse_zero, mul_one]; exact statePrice_shock hD0 hroot
    | succ n =>
      have hs : shockState κ D ab w r (n+1) = inventoryTransC κ D ab w r (shockState κ D ab w r n) :=
        Function.iterate_succ_apply' _ _ _
      rw [hs, (statePrice_trans hD0 hDr hroot _).2, causalInverse_step, ih n (by omega)]
      simp only [shockState_flow hD0 hDr hroot]
      have h1 : ∑ i, ((κ/(D-r i):ℝ):ℂ)*∑ k ∈ Finset.range (n+1), ((w i*r i^k:ℝ):ℂ)*
          statePrice κ D r (shockState κ D ab w r (n-k)) =
          ((∑ k ∈ Finset.range (n+1), (∑ i, κ/(D-r i)*(w i*r i^k))*
            (κ/D*causalInverse (populationTap Finset.univ w r D ab κ) (n-k)) : ℝ):ℂ) := by
        push_cast
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i _ => ?_
        rw [ih (n-k) (by omega)]; push_cast; ring
      rw [h1]
      norm_cast
      have h2 : ab/D*(κ/D*causalInverse (populationTap Finset.univ w r D ab κ) n) =
          ∑ k ∈ Finset.range (n+1), (if k = 0 then ab/D else 0)*
            (κ/D*causalInverse (populationTap Finset.univ w r D ab κ) (n-k)) := by
        rw [Finset.sum_range_succ']; simp
      rw [h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h3 : (D-ab)/D*(∑ i, κ/(D-r i)*(w i*r i^k)) = κ/D*∑ i, effectiveMass w r D ab i*r i^k := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by unfold effectiveMass; ring
      unfold populationTap at *
      linear_combination (κ/D*causalInverse (fun j => (if j = 0 then ab/D else 0)+
        κ/D*∑ i, effectiveMass w r D ab i*r i^j) (n-k))*h3

/-- The autoregressive coefficients of the reduced form are absolutely summable when the memory rates are in
`(-1, 1)`. -/
theorem populationTap_summable (hr : ∀ i, |r i| < 1) :
    Summable (fun j => ‖populationTap Finset.univ w r D ab κ j‖) := by
  have h1 : Summable (fun j : ℕ => if j = 0 then ab/D else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun j hj => by simp at hj; simp [hj]
  have h2 : Summable (fun j : ℕ => ∑ i, effectiveMass w r D ab i*r i^j) :=
    summable_sum fun i _ => (summable_geometric_of_abs_lt_one (hr i)).mul_left _
  exact (h1.add (h2.mul_left (κ/D))).norm

/-- **Schur stability gives summable autoregressive coefficients and a summable impulse response.** -/
theorem causalPair_of_schur (hκ : κ ≠ 0) (hD0 : D ≠ 0) (hDr : ∀ i, D-r i ≠ 0)
    (hroot : D-1+κ*finiteStieltjes Finset.univ w r D = 0) (hr : ∀ i, |r i| < 1) (hs : SchurStable κ D ab w r) :
    CausalPair (populationTap Finset.univ w r D ab κ) (causalInverse (populationTap Finset.univ w r D ab κ)) := by
  refine ⟨populationTap_summable hr, ?_, causalInverse_zero _, causalInverse_step _⟩
  obtain ⟨q, hq0, hq1, hev⟩ := powers_decay_of_eigenvalues_lt_one (inventoryLin κ D ab w r)
    (fun ζ ⟨z, hz, h⟩ => hs ζ ⟨z, hz, h⟩)
  let L : ℝ := ‖(κ:ℂ)‖+‖(κ:ℂ)‖*∑ i, ‖((D:ℂ)-(r i:ℂ))⁻¹‖
  have hL (z : Option (Fin K) → ℂ) : ‖statePrice κ D r z‖ ≤ L*‖z‖ := by
    unfold statePrice
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · rw [norm_mul, norm_neg]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z _) (norm_nonneg _)
    · rw [norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [div_eq_inv_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z _) (norm_nonneg _)
  have hL0 : 0 ≤ L := by positivity
  have hkD : 0 < ‖κ/D‖ := norm_pos_iff.mpr (div_ne_zero hκ hD0)
  have hgeo : Summable (fun n : ℕ => q^n*(‖κ/D‖⁻¹*(L*‖shockVec κ D w‖))) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_right _
  refine hgeo.of_norm_bounded_eventually_nat ?_
  filter_upwards [hev] with n hn
  have h1 := (hL (shockState κ D ab w r n)).trans (mul_le_mul_of_nonneg_left (hn (shockVec κ D w)) hL0)
  rw [shock_response hD0 hDr hroot, Complex.norm_real, norm_mul] at h1
  rw [norm_norm]
  calc ‖causalInverse (populationTap Finset.univ w r D ab κ) n‖ =
        ‖κ/D‖⁻¹*(‖κ/D‖*‖causalInverse (populationTap Finset.univ w r D ab κ) n‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hkD.ne', one_mul]
    _ ≤ ‖κ/D‖⁻¹*(L*(q^n*‖shockVec κ D w‖)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hkD.le)
    _ = q^n*(‖κ/D‖⁻¹*(L*‖shockVec κ D w‖)) := by ring

end State

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- The pricing error of a stationary equilibrium is the causal filter of the flow shocks, for weights of any sign. -/
theorem stationaryPath_eq_filter {P : Measure Ω} {s : Finset ι} {w r : ι → ℝ} {a k D b : ℝ} {ξ H x : ℤ → Ω → ℝ}
    {u : ι → ℤ → Ω → ℝ} (h : StationaryPath P s w r a k D ξ H x u)
    (hξ : ∀ t, MemLp (ξ t) 2 P) (K : ℝ) (hK : ∀ t, ‖(hξ t).toLp (ξ t)‖ ≤ K)
    (hroot : D-1+k*finiteStieltjes s w r D = 0) (hD : D ≠ 0) (hDr : ∀ i ∈ s, D-r i ≠ 0)
    (hb1 : b < 1) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) {ψ : ℕ → ℝ} (hp : CausalPair (populationTap s w r D a k) ψ) (t : ℤ) :
    x t =ᵐ[P] ((∑' j : ℕ, ((k/D)*ψ j) • (hξ (t-(j:ℤ))).toLp (ξ (t-(j:ℤ))) : Lp ℝ 2 P) : Ω → ℝ) := by
  obtain ⟨U, hE, C, hx, hU⟩ := h.toEqPath hξ
  have hu (i : ι) (hi : i ∈ s) (t : ℤ) : U i (t+1) = ∑' j : ℕ, (w i*r i^j) • (h.memx (t-(j:ℤ))).toLp (x (t-(j:ℤ))) :=
    bounded_flow_unique (r i) (w i) C C (by
      rw [abs_of_nonneg (hr i hi).1]; exact (hr i hi).2.trans_lt hb1) (U i) _ (hU i hi) hx (hE.flow i hi) t
  have hf := bounded_ar_unique_summable hp C (‖k/D‖*K) (fun t => (k/D) • (hξ t).toLp (ξ t))
    (fun t => (h.memx t).toLp (x t))
    (fun t => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hK t) (norm_nonneg _)) hx
    (fun t => by
      have hred := hE.reduced hroot hD hDr (t-1)
      rw [← feedback_taps s w r a k D b C hb1 hr (fun t => (h.memx t).toLp (x t)) hx U hu (t-1)]
      simp only [sub_add_cancel] at hred ⊢
      rw [hred]
      abel) t
  have hf' : (h.memx t).toLp (x t) = ∑' j : ℕ, ((k/D)*ψ j) • (hξ (t-(j:ℤ))).toLp (ξ (t-(j:ℤ))) := by
    refine hf.trans (tsum_congr fun j => ?_)
    rw [smul_smul, mul_comm]
  rw [← hf']
  exact (h.memx t).coeFn_toLp.symm

/-- **The law of the pricing-error record, weights of any sign.** -/
theorem record_law_of_causalPair {P : Measure Ω} [IsProbabilityMeasure P] {s : Finset ι} {w r : ι → ℝ} {a k D b : ℝ}
    {ξ H x : ℤ → Ω → ℝ} {u : ι → ℤ → Ω → ℝ} (h : StationaryPath P s w r a k D ξ H x u) {v : ℝ≥0}
    (hs : GaussianShocks P ξ v) (hroot : D-1+k*finiteStieltjes s w r D = 0) (hD : D ≠ 0) (hDr : ∀ i ∈ s, D-r i ≠ 0)
    (hb1 : b < 1) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) {ψ : ℕ → ℝ} (hp : CausalPair (populationTap s w r D a k) ψ) (n : ℕ)
    (offset : ℤ) :
    P.map (errorRecord x n offset) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance ψ ((k/D)^2*v))) := by
  have hψ : Summable (fun j => ‖(k/D)*ψ j‖) := by simp only [norm_mul]; exact hp.response.mul_left _
  have hlawF := Paper1Revision40.actual_error_record_law P (fun t => (shock_memLp hs.law t).toLp (ξ t)) v
    (lp_shock_indep hs.law hs.indep) (lp_shock_law hs.law) (fun j => (k/D)*ψ j) hψ n offset
    (section_posSemidef _ _ v.2 hψ n)
  rw [innovationCovariance_scale] at hlawF
  rw [← hlawF]
  apply Measure.map_congr
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, x (offset+i.val) ω = _ := ae_all_iff.mpr fun i =>
    stationaryPath_eq_filter h (shock_memLp hs.law) _ (shock_norm hs.law) hroot hD hDr hb1 hr hp (offset+i.val)
  filter_upwards [hall] with ω hω
  exact congrArg (WithLp.toLp 2) (funext hω)

/-- **Existence of the stationary process, weights of any sign.** -/
theorem stationaryPath_exists_of_causalPair (P : Measure Ω) (s : Finset ι) (w r : ι → ℝ)
    (a k D b : ℝ) (ξ : ℤ → Ω → ℝ) (hξ : ∀ t, MemLp (ξ t) 2 P) (K : ℝ)
    (hK : ∀ t, ‖(hξ t).toLp (ξ t)‖ ≤ K)
    (hroot : D-1+k*finiteStieltjes s w r D = 0) (hk : k ≠ 0) (hD : D ≠ 0) (hDr : ∀ i ∈ s, D-r i ≠ 0)
    (hb1 : b < 1) (hr : ∀ i ∈ s, r i ∈ Icc 0 b) {ψ : ℕ → ℝ} (hp : CausalPair (populationTap s w r D a k) ψ) :
    ∃ (H x : ℤ → Ω → ℝ) (u : ι → ℤ → Ω → ℝ), StationaryPath P s w r a k D ξ H x u := by
  obtain ⟨H, x, u, hE, C, hH, hx, hu⟩ := eqPath_exists s w r a k D (fun t => (hξ t).toLp (ξ t)) hroot hk hD hDr b K
    hb1 hr hp.summable ψ hp.response hp.zero hp.step hK
  have hsum (c : ι → ℝ) (t : ℤ) : ((∑ i ∈ s, c i • u i t : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ i ∈ s, c i*u i t ω := by
    have h1 := Lp.coeFn_fun_finsetSum s (fun i => c i • u i t)
    have h2 : ∀ᵐ ω ∂P, ∀ i ∈ s, (c i • u i t : Lp ℝ 2 P) ω = c i*u i t ω := by
      rw [Filter.eventually_all_finset]
      intro i _
      filter_upwards [Lp.coeFn_smul (c i) (u i t)] with ω h3
      rw [h3, Pi.smul_apply, smul_eq_mul]
    filter_upwards [h1, h2] with ω h3 h4
    rw [h3]; exact Finset.sum_congr rfl h4
  have hsq (F : Lp ℝ 2 P) (hF : ‖F‖ ≤ C) : (∫ ω, (F ω)^2 ∂P) ≤ C^2 := by
    have h1 : (∫ ω, (F ω)^2 ∂P) = ‖F‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun ω => by simp [pow_two])
    rw [h1]; exact pow_le_pow_left₀ (norm_nonneg _) hF 2
  refine ⟨fun t => H t, fun t => x t, fun i t => u i t, fun t => Lp.memLp _, fun t => Lp.memLp _,
    fun i _ t => Lp.memLp _, fun t => ?_, fun t => ?_, fun i hi t => ?_, C^2, fun t => hsq _ (hx t),
    fun i hi t => hsq _ (hu i hi t)⟩
  · have h1 := hsum (fun _ => 1) (t+1)
    simp only [one_smul, one_mul] at h1
    have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hE.inventory t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, (hξ (t+1)).coeFn_toLp, h1,
      Lp.coeFn_sub (a • H t - ∑ i ∈ s, u i (t+1)) ((hξ (t+1)).toLp (ξ (t+1))),
      Lp.coeFn_sub (a • H t) (∑ i ∈ s, u i (t+1)), Lp.coeFn_smul a (H t)] with ω e1 e4 e5 e6 e7 e8
    rw [e1, e6, Pi.sub_apply, e7, Pi.sub_apply, e8, Pi.smul_apply, e4, e5, smul_eq_mul]
  · have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hE.price t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, hsum (fun i => k/(D-r i)*r i) t, Lp.coeFn_smul D (x t),
      Lp.coeFn_add (-(k • H t)) (∑ i ∈ s, (k/(D-r i)*r i) • u i t),
      Lp.coeFn_neg (k • H t), Lp.coeFn_smul k (H t)] with ω e1 e4 e5 e6 e7 e8
    rw [← smul_eq_mul, ← Pi.smul_apply, ← e5, e1, e6, Pi.add_apply, e7, Pi.neg_apply, e8, Pi.smul_apply, e4,
      smul_eq_mul]
  · have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hE.flow i hi t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, Lp.coeFn_add (r i • u i t) (w i • x t),
      Lp.coeFn_smul (r i) (u i t), Lp.coeFn_smul (w i) (x t)] with ω e1 e5 e6 e7
    rw [e1, e5, Pi.add_apply, e6, e7, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- Independent Gaussian shocks on the whole time line exist. -/
theorem gaussianShocks_exist (q : ℝ≥0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ : ℤ → Ω → ℝ),
      GaussianShocks P ξ q := by
  let P : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ => gaussianReal 0 q)
  have l1 (t : ℤ) : P.map (fun ω : ℤ → ℝ => ω t) = gaussianReal 0 q := Measure.infinitePi_map_eval _ t
  refine ⟨_, _, P, inferInstance, fun t ω => ω t, fun t => ⟨(measurable_pi_apply t).aemeasurable, l1 t⟩, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun t => measurable_pi_apply t)]
  simp only [l1]
  exact Measure.map_id

end Law

section ClosedLoop

open CurrentMM (cohortTransC)

variable {K : ℕ}

/-- The closed loop of Theorem S3.2(i) without shocks, on the state `(x_t, ũ_{·,t+1})`:
`x' = a x + κ ∑ ũ`, `ũ_i' = r_i ũ_i + w_i x'`. -/
noncomputable def loopTransC (a κ : ℝ) (w r : Fin K → ℝ) (z : Option (Fin K) → ℂ) : Option (Fin K) → ℂ :=
  fun i => i.elim ((a:ℂ)*z none + (κ:ℂ)*∑ j, z (some j))
    (fun j => (r j:ℂ)*z (some j) + (w j:ℂ)*((a:ℂ)*z none + (κ:ℂ)*∑ k, z (some k)))

/-- The change of state from `(H_t, u_{·,t+1})` to `(x_t, ũ_{·,t+1})`. -/
noncomputable def toLoopState (κ D ab : ℝ) (r : Fin K → ℝ) (z : Option (Fin K) → ℂ) : Option (Fin K) → ℂ :=
  fun i => i.elim (statePrice κ D r z) (fun j => (((D-ab)/(D-r j):ℝ):ℂ)*z (some j))

theorem toLoopState_trans {κ D ab : ℝ} {w r : Fin K → ℝ} (hD0 : D ≠ 0) (hDr : ∀ i, D-r i ≠ 0)
    (hroot : D-1+κ*finiteStieltjes Finset.univ w r D = 0) (z : Option (Fin K) → ℂ) :
    toLoopState κ D ab r (inventoryTransC κ D ab w r z) =
      loopTransC (ab/D) (κ/D) (effectiveMass w r D ab) r (toLoopState κ D ab r z) := by
  obtain ⟨h1, h2⟩ := statePrice_trans (ab := ab) hD0 hDr hroot z
  have h3 : ((ab/D:ℝ):ℂ)*statePrice κ D r z + ((κ/D:ℝ):ℂ)*∑ j, (((D-ab)/(D-r j):ℝ):ℂ)*z (some j) =
      statePrice κ D r (inventoryTransC κ D ab w r z) := by
    rw [h2, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  funext i
  cases i with
  | none => exact h3.symm
  | some j =>
    simp only [toLoopState, loopTransC, Option.elim_none, Option.elim_some]
    rw [h3, h1 j]
    unfold effectiveMass
    push_cast; ring

/-- **The equilibrium is stable if and only if the closed loop is** (Theorem S3.2(i)), weights of any sign. -/
theorem schurStable_iff_loop {κ D ab : ℝ} {w r : Fin K → ℝ} (hκ : κ ≠ 0) (hD0 : D ≠ 0) (hDa : D ≠ ab)
    (hDr : ∀ i, D-r i ≠ 0) (hroot : D-1+κ*finiteStieltjes Finset.univ w r D = 0) :
    SchurStable κ D ab w r ↔ ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧
      loopTransC (ab/D) (κ/D) (effectiveMass w r D ab) r z = ζ • z) → ‖ζ‖ < 1 := by
  have hκC : (κ:ℂ) ≠ 0 := by exact_mod_cast hκ
  have hc (i : Fin K) : (((D-ab)/(D-r i):ℝ):ℂ) ≠ 0 := by
    exact_mod_cast div_ne_zero (sub_ne_zero.mpr hDa) (hDr i)
  have hsmul (ζ : ℂ) (z : Option (Fin K) → ℂ) : toLoopState κ D ab r (ζ • z) = ζ • toLoopState κ D ab r z := by
    funext i
    cases i with
    | none =>
      simp only [toLoopState, statePrice, Option.elim_none, Pi.smul_apply, smul_eq_mul]
      have : ∑ i, ζ*z (some i)/((D:ℂ)-(r i:ℂ)) = ζ*∑ i, z (some i)/((D:ℂ)-(r i:ℂ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
    | some j => simp only [toLoopState, Option.elim_some, Pi.smul_apply, smul_eq_mul]; ring
  have hinj : Function.Injective (toLoopState κ D ab r) := by
    intro z z' h
    have hs (j : Fin K) : z (some j) = z' (some j) := mul_left_cancel₀ (hc j) (congrFun h (some j))
    funext i
    cases i with
    | none =>
      have h0 : statePrice κ D r z = statePrice κ D r z' := congrFun h none
      unfold statePrice at h0
      simp only [hs] at h0
      exact mul_left_cancel₀ (neg_ne_zero.mpr hκC) (add_right_cancel h0)
    | some j => exact hs j
  have hsurj : Function.Surjective (toLoopState κ D ab r) := by
    intro y
    let v : Fin K → ℂ := fun j => (((D-ab)/(D-r j):ℝ):ℂ)⁻¹*y (some j)
    refine ⟨fun i => i.elim ((κ:ℂ)⁻¹*((κ:ℂ)*∑ i, v i/((D:ℂ)-(r i:ℂ)) - y none)) v, ?_⟩
    funext i
    cases i with
    | none =>
      simp only [toLoopState, statePrice, Option.elim_none, Option.elim_some]
      field_simp; ring
    | some j =>
      simp only [toLoopState, Option.elim_some, v]
      rw [← mul_assoc, mul_inv_cancel₀ (hc j), one_mul]
  have hzero : toLoopState κ D ab r 0 = 0 := by simpa using hsmul 0 0
  refine ⟨fun h ζ ⟨y, hy, he⟩ => ?_, fun h ζ ⟨z, hz, he⟩ => ?_⟩
  · obtain ⟨z, rfl⟩ := hsurj y
    refine h ζ ⟨z, fun h0 => hy (by rw [h0, hzero]), hinj ?_⟩
    rw [toLoopState_trans hD0 hDr hroot, he, hsmul]
  · refine h ζ ⟨toLoopState κ D ab r z, fun h0 => hz (hinj (h0.trans hzero.symm)), ?_⟩
    rw [← toLoopState_trans hD0 hDr hroot, he, hsmul]

/-- With nonzero weights and positive adaptation rates the closed loop on `(x, ũ)` and the cohort economy of
Section 2 on `(x, y)` have the same eigenvalues. -/
theorem loop_iff_cohort (a κ : ℝ) (q rate : Fin K → ℝ) (hq : ∀ i, q i ≠ 0) (ζ : ℂ) :
    (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ loopTransC a κ (fun i => q i*rate i) (fun i => 1-rate i) z = ζ • z) ↔
      ∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ cohortTransC a κ q rate z = ζ • z := by
  have hqC (i : Fin K) : (q i:ℂ) ≠ 0 := by exact_mod_cast hq i
  constructor
  · rintro ⟨z, hz, he⟩
    refine ⟨fun i => i.elim (z none) (fun j => (q j:ℂ)⁻¹*z (some j)), fun h0 => hz ?_, ?_⟩
    · funext i
      cases i with
      | none => exact congrFun h0 none
      | some j => exact (mul_eq_zero.mp (congrFun h0 (some j))).resolve_left (inv_ne_zero (hqC j))
    · have hs : ∑ j, (q j:ℂ)*((q j:ℂ)⁻¹*z (some j)) = ∑ j, z (some j) :=
        Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, mul_inv_cancel₀ (hqC j), one_mul]
      funext i
      cases i with
      | none =>
        have := congrFun he none
        simp only [loopTransC, Option.elim_none, Pi.smul_apply, smul_eq_mul] at this
        simp only [cohortTransC, Option.elim_none, Option.elim_some, Pi.smul_apply, smul_eq_mul, hs]
        exact this
      | some j =>
        have := congrFun he (some j)
        simp only [loopTransC, Option.elim_some, Pi.smul_apply, smul_eq_mul] at this
        simp only [cohortTransC, Option.elim_none, Option.elim_some, Pi.smul_apply, smul_eq_mul, hs]
        refine mul_left_cancel₀ (hqC j) ?_
        have hj := hqC j
        push_cast at this
        field_simp
        linear_combination this
  · rintro ⟨z, hz, he⟩
    refine ⟨fun i => i.elim (z none) (fun j => (q j:ℂ)*z (some j)), fun h0 => hz ?_, ?_⟩
    · funext i
      cases i with
      | none => exact congrFun h0 none
      | some j => exact (mul_eq_zero.mp (congrFun h0 (some j))).resolve_left (hqC j)
    · funext i
      cases i with
      | none =>
        have := congrFun he none
        simp only [cohortTransC, Option.elim_none, Pi.smul_apply, smul_eq_mul] at this
        simp only [loopTransC, Option.elim_none, Option.elim_some, Pi.smul_apply, smul_eq_mul]
        exact this
      | some j =>
        have := congrFun he (some j)
        simp only [cohortTransC, Option.elim_some, Pi.smul_apply, smul_eq_mul] at this
        simp only [loopTransC, Option.elim_none, Option.elim_some, Pi.smul_apply, smul_eq_mul]
        push_cast
        linear_combination (q j:ℂ)*this

end ClosedLoop

end Paper1Revision88
