import PublicationRevision89a
import PublicationRevision67

/-!
# Paper 1, Revision 89b: the state dynamics, Schur stability and the flow shock

The state of the inventory economy is `(H_t, u_{·,t+1})` and moves by `z_{t+1} = T z_t + ξ_{t+1} b`
(`Paper1Revision59.inventoryTransC`, `Paper1Revision67.shockVec`). This file proves the facts about `T` and `b` that
Theorem 5.1 uses.

* `unstable_mode_is_excited`: an eigenvalue of `T` outside the open unit disk has a left eigenvector that the flow
  shock excites. So the shock reaches every mode that does not decay.
* `schur_iff_shock_decays`: the dynamics are Schur stable if and only if the response `Tⁿ b` to one shock tends to zero.
* `stateR`, `shockR`: the same system on real vectors; `state_step`: the economy's recursion.
* `SameMeasure`, `response_alike`, `schur_of_sameMeasure`: the responses of inventory and price, and Schur
  stability, depend on the population only through its merged measure.
-/

open Set Filter Topology
open scoped BigOperators

namespace Paper1Revision89

open Paper1Revision59 Paper1Revision67
open CurrentMM (mergedWeight)

variable {K : ℕ}

/-- The induced state dynamics are Schur stable: every eigenvalue of the transition lies in the open unit disk. -/
def SchurStable (κ D ab : ℝ) (w r : Fin K → ℝ) : Prop :=
  ∀ ζ : ℂ, (∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ inventoryTransC κ D ab w r z = ζ • z) → ‖ζ‖ < 1

/-- **The flow shock excites every mode that does not decay.** If `ζ` with `‖ζ‖ ≥ 1` is an eigenvalue of the
transition, some linear functional `φ ≠ 0` satisfies `φ (T z) = ζ φ z` and `φ b ≠ 0`. Weights may have any sign, vanish
or share a rate. -/
theorem unstable_mode_is_excited {κ D ab : ℝ} {w r : Fin K → ℝ} (hκ : κ ≠ 0) (hD : D ≠ 0)
    (hr : ∀ i, |r i| < 1) {ζ : ℂ} (hζ : 1 ≤ ‖ζ‖)
    (he : ∃ z : Option (Fin K) → ℂ, z ≠ 0 ∧ inventoryTransC κ D ab w r z = ζ • z) :
    ∃ φ : (Option (Fin K) → ℂ) →ₗ[ℂ] ℂ, (∀ z, φ (inventoryTransC κ D ab w r z) = ζ*φ z) ∧ φ (shockVec κ D w) ≠ 0 := by
  classical
  obtain ⟨z₀, hz₀, hT⟩ := he
  set S : (Option (Fin K) → ℂ) →ₗ[ℂ] (Option (Fin K) → ℂ) := inventoryLin κ D ab w r - ζ • LinearMap.id with hS
  have hSz : S z₀ = 0 := by
    have : inventoryLin κ D ab w r z₀ = ζ • z₀ := hT
    simp [hS, this]
  have hninj : ¬ Function.Injective S := fun h => hz₀ (h (by rw [hSz, map_zero]))
  have hrange : LinearMap.range S < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => hninj ?_
    exact LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp h)
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ hrange
  have hφT : ∀ z, φ (inventoryTransC κ D ab w r z) = ζ*φ z := fun z => by
    have h1 : φ (S z) = 0 := LinearMap.mem_ker.mp (hφ ⟨z, rfl⟩)
    have h2 : S z = inventoryTransC κ D ab w r z - ζ • z := rfl
    rw [h2, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
    exact h1
  refine ⟨φ, hφT, fun hb => hφ0 ?_⟩
  have hκC : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have hDC : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have hζ0 : ζ ≠ 0 := fun h => by rw [h, norm_zero] at hζ; linarith
  let eH : Option (Fin K) → ℂ := Pi.single none 1
  let e : Fin K → Option (Fin K) → ℂ := fun j => Pi.single (some j) 1
  let g : Option (Fin K) → ℂ := fun i => i.elim 0 (fun j => (w j : ℂ))
  -- the price of a state, before the shock
  let X : (Option (Fin K) → ℂ) → ℂ := fun z => (-(κ : ℂ)*((ab : ℂ)*z none - ∑ k, z (some k))
        + (κ : ℂ)*∑ k, (r k : ℂ)*z (some k)/((D : ℂ) - (r k : ℂ)))/(D : ℂ)
  have hbv : shockVec κ D w = -eH + ((κ : ℂ)/(D : ℂ)) • g := by
    funext i
    cases i with
    | none => simp [shockVec, eH, g]
    | some j => simp [shockVec, eH, g, mul_comm]
  have hg : φ g = (D : ℂ)/(κ : ℂ)*φ eH := by
    rw [hbv, map_add, map_neg, map_smul, smul_eq_mul] at hb
    field_simp
    field_simp at hb
    linear_combination hb
  have hTH : inventoryTransC κ D ab w r eH = (ab : ℂ) • eH + (-(κ : ℂ)*(ab : ℂ)/(D : ℂ)) • g := by
    funext i
    cases i with
    | none => simp [inventoryTransC, eH, g]
    | some j => simp [inventoryTransC, eH, g]; ring
  have hφH : φ eH = 0 := by
    have h1 := hφT eH
    rw [hTH, map_add, map_smul, map_smul, hg, smul_eq_mul, smul_eq_mul] at h1
    have h2 : ζ*φ eH = 0 := by rw [← h1]; field_simp; ring
    exact (mul_eq_zero.mp h2).resolve_left hζ0
  have hφg : φ g = 0 := by rw [hg, hφH, mul_zero]
  have hTe : ∀ j, inventoryTransC κ D ab w r (e j) = -eH + (r j : ℂ) • e j + X (e j) • g := fun j => by
    funext i
    cases i with
    | none => simp [inventoryTransC, eH, g, e, Pi.single_apply]
    | some k =>
      simp only [inventoryTransC, Option.elim_some, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, X, g]
      have h1 : eH (some k) = 0 := by simp [eH]
      rw [h1]
      by_cases hk : k = j
      · subst hk; simp [e]; ring
      · have h2 : e j (some k) = 0 := by simp [e, hk]
        rw [h2]; ring
  have hφe : ∀ j, φ (e j) = 0 := fun j => by
    have h1 := hφT (e j)
    rw [hTe, map_add, map_add, map_neg, map_smul, map_smul, hφH, hφg, smul_zero, add_zero, neg_zero, zero_add,
      smul_eq_mul] at h1
    have h2 : (ζ-(r j : ℂ))*φ (e j) = 0 := by rw [sub_mul, ← h1, sub_self]
    refine (mul_eq_zero.mp h2).resolve_left fun h3 => ?_
    have h4 : ‖ζ‖ = |r j| := by rw [sub_eq_zero.mp h3, Complex.norm_real, Real.norm_eq_abs]
    have := hr j
    linarith
  refine LinearMap.pi_ext' fun i => ?_
  ext
  cases i with
  | none => simpa [eH] using hφH
  | some j => simpa [e] using hφe j

/-- **Schur stability is the decay of the response to one shock.** -/
theorem schur_iff_shock_decays {κ D ab : ℝ} {w r : Fin K → ℝ} (hκ : κ ≠ 0) (hD : D ≠ 0)
    (hr : ∀ i, |r i| < 1) :
    SchurStable κ D ab w r ↔ Tendsto (fun n => (inventoryTransC κ D ab w r)^[n] (shockVec κ D w)) atTop (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨q, hq0, hq1, hev⟩ := powers_decay_of_eigenvalues_lt_one (inventoryLin κ D ab w r)
      (fun ζ ⟨z, hz, hz'⟩ => h ζ ⟨z, hz, hz'⟩)
    refine squeeze_zero_norm' ?_ (by simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖shockVec κ D w‖)
    filter_upwards [hev] with n hn
    exact hn _
  · intro h ζ he
    by_contra hζ
    obtain ⟨φ, hφ, hφb⟩ := unstable_mode_is_excited hκ hD hr (not_lt.mp hζ) he
    have hpow : ∀ n, φ ((inventoryTransC κ D ab w r)^[n] (shockVec κ D w)) = ζ^n*φ (shockVec κ D w) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', hφ, ih, pow_succ]; ring
    have hcont : Continuous φ := φ.continuous_of_finiteDimensional
    have h1 := (hcont.tendsto 0).comp h
    rw [map_zero] at h1
    have h2 : Tendsto (fun n => ‖φ ((inventoryTransC κ D ab w r)^[n] (shockVec κ D w))‖) atTop (𝓝 0) := by
      simpa using h1.norm
    have h3 : ∀ n : ℕ, ‖φ (shockVec κ D w)‖ ≤ ‖φ ((inventoryTransC κ D ab w r)^[n] (shockVec κ D w))‖ := fun n => by
      rw [hpow, norm_mul, norm_pow]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (not_lt.mp hζ))
    have h4 := ge_of_tendsto' h2 h3
    exact hφb (norm_le_zero_iff.mp h4)

/-! ### The same system on real vectors -/

/-- The price at the next date before the shock, `(-κ (ā H - ∑ u) + κ ∑ r_k u_k/(D - r_k))/D`. -/
noncomputable def priceMean (κ D ab : ℝ) (r : Fin K → ℝ) (z : Option (Fin K) → ℝ) : ℝ :=
  (-κ*(ab*z none - ∑ k, z (some k)) + κ*∑ k, r k*z (some k)/(D-r k))/D

/-- The transition on real states, as a linear map. -/
noncomputable def stateR (κ D ab : ℝ) (w r : Fin K → ℝ) : (Option (Fin K) → ℝ) →ₗ[ℝ] (Option (Fin K) → ℝ) where
  toFun z i := i.elim (ab*z none - ∑ j, z (some j)) (fun j => r j*z (some j) + w j*priceMean κ D ab r z)
  map_add' z z' := by
    funext i
    have h1 : ∑ k, r k*(z (some k)+z' (some k))/(D-r k) =
        ∑ k, r k*z (some k)/(D-r k) + ∑ k, r k*z' (some k)/(D-r k) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    cases i with
    | none => simp only [Option.elim_none, Pi.add_apply, Finset.sum_add_distrib]; ring
    | some j => simp only [Option.elim_some, Pi.add_apply, priceMean, Finset.sum_add_distrib, h1]; ring
  map_smul' c z := by
    funext i
    have h1 : ∑ k, r k*(c*z (some k))/(D-r k) = c*∑ k, r k*z (some k)/(D-r k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have h2 : ∑ k, c*z (some k) = c*∑ k, z (some k) := (Finset.mul_sum _ _ _).symm
    cases i with
    | none => simp only [Option.elim_none, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h2]; ring
    | some j => simp only [Option.elim_some, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, priceMean, h1, h2]; ring

/-- The load of a unit flow shock on the state: `-1` on inventory, `w_j κ/D` on the next trade of group `j`. -/
noncomputable def shockR (κ D : ℝ) (w : Fin K → ℝ) : Option (Fin K) → ℝ := fun i => i.elim (-1) (fun j => w j*(κ/D))

/-- A real state as a complex one. -/
def castC (z : Option (Fin K) → ℝ) : Option (Fin K) → ℂ := fun i => (z i : ℂ)

theorem castC_state (κ D ab : ℝ) (w r : Fin K → ℝ) (z : Option (Fin K) → ℝ) :
    castC (stateR κ D ab w r z) = inventoryTransC κ D ab w r (castC z) := by
  funext i
  cases i with
  | none => simp [castC, stateR, inventoryTransC]
  | some j => simp [castC, stateR, inventoryTransC, priceMean]

theorem castC_shock (κ D : ℝ) (w : Fin K → ℝ) : castC (shockR κ D w) = shockVec κ D w := by
  funext i
  cases i with
  | none => simp [castC, shockR, shockVec]
  | some j => simp [castC, shockR, shockVec]

theorem castC_iterate (κ D ab : ℝ) (w r : Fin K → ℝ) (n : ℕ) (z : Option (Fin K) → ℝ) :
    castC ((stateR κ D ab w r)^[n] z) = (inventoryTransC κ D ab w r)^[n] (castC z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', castC_state, ih]

theorem norm_castC (z : Option (Fin K) → ℝ) : ‖castC z‖ = ‖z‖ := by
  simp [Pi.norm_def, castC, Complex.nnnorm_real]

/-- Geometric decay of every real path without shocks, under Schur stability. -/
theorem SchurStable.decay {κ D ab : ℝ} {w r : Fin K → ℝ} (h : SchurStable κ D ab w r) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ z, ‖(stateR κ D ab w r)^[n] z‖ ≤ q^n*‖z‖ := by
  obtain ⟨q, hq0, hq1, hev⟩ := powers_decay_of_eigenvalues_lt_one (inventoryLin κ D ab w r)
    (fun ζ ⟨z, hz, hz'⟩ => h ζ ⟨z, hz, hz'⟩)
  refine ⟨q, hq0, hq1, ?_⟩
  filter_upwards [hev] with n hn z
  have := hn (castC z)
  rw [← norm_castC, castC_iterate, ← norm_castC z]
  exact this

/-- The response of the state `n` dates after a unit flow shock. -/
noncomputable def response (κ D ab : ℝ) (w r : Fin K → ℝ) (n : ℕ) : Option (Fin K) → ℝ :=
  (stateR κ D ab w r)^[n] (shockR κ D w)

theorem response_summable {κ D ab : ℝ} {w r : Fin K → ℝ} (h : SchurStable κ D ab w r) (i : Option (Fin K)) :
    Summable (fun n => ‖response κ D ab w r n i‖) := by
  obtain ⟨q, hq0, hq1, hev⟩ := h.decay
  refine (((summable_geometric_of_lt_one hq0 hq1).mul_right ‖shockR κ D w‖)).of_norm_bounded_eventually_nat ?_
  filter_upwards [hev] with n hn
  rw [norm_norm]
  exact (norm_le_pi_norm _ i).trans (hn _)

/-! ### The economy's recursion -/

/-- The state `(H, v)` as one vector. -/
def mkState (H : ℝ) (v : Fin K → ℝ) : Option (Fin K) → ℝ := fun i => i.elim H v

@[simp] theorem mkState_none (H : ℝ) (v : Fin K → ℝ) : mkState H v none = H := rfl
@[simp] theorem mkState_some (H : ℝ) (v : Fin K → ℝ) (j : Fin K) : mkState H v (some j) = v j := rfl

/-- The pricing error that the printed law gives at a state. -/
noncomputable def statePrice (κ D : ℝ) (r : Fin K → ℝ) (z : Option (Fin K) → ℝ) : ℝ :=
  lawPrice κ (printedLoad κ D r) (z none) (fun i => z (some i))

theorem loads_mean {κ D ab H ξ : ℝ} {r v : Fin K → ℝ} (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i) :
    -κ*ab*H + ∑ i, (κ+printedLoad κ D r i*r i)*v i + κ*ξ = D*(priceMean κ D ab r (mkState H v) + κ/D*ξ) := by
  have h1 : ∑ i, (κ+printedLoad κ D r i*r i)*v i = κ*∑ i, v i + κ*∑ i, r i*v i/(D-r i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := sub_ne_zero.mpr (hDr i)
    unfold printedLoad; field_simp
  rw [h1]
  unfold priceMean
  simp only [mkState_none, mkState_some]
  field_simp; ring

/-- The next pricing error from its own equation: its mean plus `κ/D` times the flow shock. -/
theorem price_next {κ D ab H ξ x : ℝ} {w r v : Fin K → ℝ} (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i)
    (hroot : D = 1-κ*∑ i, w i/(D-r i))
    (h : x = lawPrice κ (printedLoad κ D r) (nextInventory ab H v ξ) (nextTrades w r v x)) :
    x = priceMean κ D ab r (mkState H v) + κ/D*ξ := by
  have h1 := price_solve h
  rw [printedLoad_sum, ← hroot, loads_mean hD0 hDr] at h1
  exact mul_left_cancel₀ hD0 h1

/-- The state after one date: `T z + ξ b`. -/
theorem state_step (κ D ab H ξ : ℝ) (w r v : Fin K → ℝ) :
    mkState (nextInventory ab H v ξ) (nextTrades w r v (priceMean κ D ab r (mkState H v) + κ/D*ξ)) =
      stateR κ D ab w r (mkState H v) + ξ • shockR κ D w := by
  funext i
  cases i with
  | none => simp [nextInventory, customerFlow, stateR, shockR]; ring
  | some j => simp [nextTrades, stateR, shockR]; ring

/-- The printed law at the next state gives the next pricing error. -/
theorem statePrice_step {κ D ab : ℝ} {w r : Fin K → ℝ} (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i)
    (hroot : D = 1-κ*∑ i, w i/(D-r i)) (z : Option (Fin K) → ℝ) (ξ : ℝ) :
    statePrice κ D r (stateR κ D ab w r z + ξ • shockR κ D w) = priceMean κ D ab r z + κ/D*ξ := by
  have hz : z = mkState (z none) (fun i => z (some i)) := by funext i; cases i <;> rfl
  have hD' : 1-∑ i, printedLoad κ D r i*w i = D := by rw [printedLoad_sum, ← hroot]
  have h := isNextPrice_affine ab κ w r (printedLoad κ D r) (by rw [hD']; exact hD0) (z none) (fun i => z (some i)) ξ
  rw [hD'] at h
  have h1 : (-κ*ab*z none + ∑ i, (κ+printedLoad κ D r i*r i)*z (some i))/D + κ/D*ξ =
      priceMean κ D ab r z + κ/D*ξ := by
    have h2 := loads_mean (κ := κ) (ab := ab) (H := z none) (ξ := ξ) (v := fun i => z (some i)) hD0 hDr
    rw [← hz] at h2
    have h3 : (-κ*ab*z none + ∑ i, (κ+printedLoad κ D r i*r i)*z (some i))/D + κ/D*ξ =
        (-κ*ab*z none + ∑ i, (κ+printedLoad κ D r i*r i)*z (some i) + κ*ξ)/D := by ring
    rw [h3, h2, mul_div_cancel_left₀ _ hD0]
  beta_reduce at h
  rw [h1] at h
  rw [h]
  have h4 := state_step κ D ab (z none) ξ w r (fun i => z (some i))
  rw [← hz] at h4
  rw [← h4]
  rfl

theorem statePrice_add (κ D : ℝ) (r : Fin K → ℝ) (z z' : Option (Fin K) → ℝ) :
    statePrice κ D r (z+z') = statePrice κ D r z + statePrice κ D r z' := by
  simp only [statePrice, lawPrice, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

theorem statePrice_smul (κ D : ℝ) (r : Fin K → ℝ) (c : ℝ) (z : Option (Fin K) → ℝ) :
    statePrice κ D r (c • z) = c*statePrice κ D r z := by
  simp only [statePrice, lawPrice, Pi.smul_apply, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- The pricing law as a linear map of the state. -/
noncomputable def statePriceL (κ D : ℝ) (r : Fin K → ℝ) : (Option (Fin K) → ℝ) →ₗ[ℝ] ℝ where
  toFun := statePrice κ D r
  map_add' := statePrice_add κ D r
  map_smul' c z := by rw [statePrice_smul]; rfl

/-! ### Invariance in the merged measure -/

/-- Two populations have the same merged measure: the same total weight at every memory rate. -/
def SameMeasure {K' : ℕ} (w r : Fin K → ℝ) (w' r' : Fin K' → ℝ) : Prop :=
  ∀ ρ, mergedWeight Finset.univ r w ρ = mergedWeight Finset.univ r' w' ρ

theorem SameMeasure.sum_eq {K' : ℕ} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} (h : SameMeasure w r w' r') (g : ℝ → ℝ) :
    ∑ i, w i*g (r i) = ∑ j, w' j*g (r' j) :=
  CurrentMM.p1_weighted_sum_eq_of_mergedWeight_eq Finset.univ Finset.univ r w r' w' g h

theorem SameMeasure.stieltjes {K' : ℕ} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} (h : SameMeasure w r w' r') (D : ℝ) :
    ∑ i, w i/(D-r i) = ∑ j, w' j/(D-r' j) := by
  simpa [div_eq_mul_inv] using h.sum_eq (fun ρ => (D-ρ)⁻¹)

/-- States of two populations that all public variables treat alike. -/
structure Alike {K' : ℕ} (D : ℝ) (r : Fin K → ℝ) (r' : Fin K' → ℝ) (z : Option (Fin K) → ℝ)
    (z' : Option (Fin K') → ℝ) : Prop where
  inventory : z none = z' none
  flow : ∀ m : ℕ, ∑ i, z (some i)*r i^m = ∑ j, z' (some j)*r' j^m
  load : ∀ m : ℕ, ∑ i, z (some i)*(r i^m/(D-r i)) = ∑ j, z' (some j)*(r' j^m/(D-r' j))

theorem Alike.priceMean {K' : ℕ} {κ D ab : ℝ} {r : Fin K → ℝ} {r' : Fin K' → ℝ} {z : Option (Fin K) → ℝ}
    {z' : Option (Fin K') → ℝ} (h : Alike D r r' z z') :
    Paper1Revision89.priceMean κ D ab r z = Paper1Revision89.priceMean κ D ab r' z' := by
  have h1 := h.flow 0
  have h2 := h.load 1
  simp only [pow_zero, mul_one, pow_one] at h1 h2
  have h3 : ∑ i, r i*z (some i)/(D-r i) = ∑ j, r' j*z' (some j)/(D-r' j) := by
    calc ∑ i, r i*z (some i)/(D-r i) = ∑ i, z (some i)*(r i/(D-r i)) := Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j, z' (some j)*(r' j/(D-r' j)) := h2
      _ = _ := Finset.sum_congr rfl fun i _ => by ring
  unfold Paper1Revision89.priceMean
  rw [h.inventory, h1, h3]

theorem Alike.statePrice {K' : ℕ} {κ D : ℝ} {r : Fin K → ℝ} {r' : Fin K' → ℝ} {z : Option (Fin K) → ℝ}
    {z' : Option (Fin K') → ℝ} (h : Alike D r r' z z') :
    Paper1Revision89.statePrice κ D r z = Paper1Revision89.statePrice κ D r' z' := by
  have h2 := h.load 0
  simp only [pow_zero] at h2
  unfold Paper1Revision89.statePrice lawPrice printedLoad
  have e1 : ∑ i, κ/(D-r i)*z (some i) = κ*∑ i, z (some i)*(1/(D-r i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ j, κ/(D-r' j)*z' (some j) = κ*∑ j, z' (some j)*(1/(D-r' j)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, h2, h.inventory]

theorem Alike.step {K' : ℕ} {κ D ab : ℝ} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} (hM : SameMeasure w r w' r')
    {z : Option (Fin K) → ℝ} {z' : Option (Fin K') → ℝ} (h : Alike D r r' z z') :
    Alike D r r' (stateR κ D ab w r z) (stateR κ D ab w' r' z') := by
  have hX := h.priceMean (κ := κ) (ab := ab)
  refine ⟨?_, fun m => ?_, fun m => ?_⟩
  · have h1 := h.flow 0
    simp only [pow_zero, mul_one] at h1
    simp only [stateR, LinearMap.coe_mk, AddHom.coe_mk, Option.elim_none]
    rw [h.inventory, h1]
  · simp only [stateR, LinearMap.coe_mk, AddHom.coe_mk, Option.elim_some]
    have e1 : ∑ i, (r i*z (some i)+w i*Paper1Revision89.priceMean κ D ab r z)*r i^m =
        ∑ i, z (some i)*r i^(m+1) + Paper1Revision89.priceMean κ D ab r z*∑ i, w i*r i^m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ j, (r' j*z' (some j)+w' j*Paper1Revision89.priceMean κ D ab r' z')*r' j^m =
        ∑ j, z' (some j)*r' j^(m+1) + Paper1Revision89.priceMean κ D ab r' z'*∑ j, w' j*r' j^m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, h.flow (m+1), hX, hM.sum_eq (fun ρ => ρ^m)]
  · simp only [stateR, LinearMap.coe_mk, AddHom.coe_mk, Option.elim_some]
    have e1 : ∑ i, (r i*z (some i)+w i*Paper1Revision89.priceMean κ D ab r z)*(r i^m/(D-r i)) =
        ∑ i, z (some i)*(r i^(m+1)/(D-r i)) + Paper1Revision89.priceMean κ D ab r z*∑ i, w i*(r i^m/(D-r i)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ j, (r' j*z' (some j)+w' j*Paper1Revision89.priceMean κ D ab r' z')*(r' j^m/(D-r' j)) =
        ∑ j, z' (some j)*(r' j^(m+1)/(D-r' j)) +
          Paper1Revision89.priceMean κ D ab r' z'*∑ j, w' j*(r' j^m/(D-r' j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, h.load (m+1), hX, hM.sum_eq (fun ρ => ρ^m/(D-ρ))]

/-- **The responses to a shock are alike for populations with the same merged measure.** -/
theorem response_alike {K' : ℕ} (κ D ab : ℝ) {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} (hM : SameMeasure w r w' r')
    (n : ℕ) : Alike D r r' (response κ D ab w r n) (response κ D ab w' r' n) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun m => ?_, fun m => ?_⟩
    · have := hM.sum_eq (fun ρ => κ/D*ρ^m)
      simp only [response, Function.iterate_zero, id_eq, shockR, Option.elim_some]
      calc ∑ i, w i*(κ/D)*r i^m = ∑ i, w i*(κ/D*r i^m) := Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j, w' j*(κ/D*r' j^m) := this
        _ = _ := Finset.sum_congr rfl fun i _ => by ring
    · have := hM.sum_eq (fun ρ => κ/D*(ρ^m/(D-ρ)))
      simp only [response, Function.iterate_zero, id_eq, shockR, Option.elim_some]
      calc ∑ i, w i*(κ/D)*(r i^m/(D-r i)) = ∑ i, w i*(κ/D*(r i^m/(D-r i))) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j, w' j*(κ/D*(r' j^m/(D-r' j))) := this
        _ = _ := Finset.sum_congr rfl fun i _ => by ring
  | succ n ih =>
    unfold response
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.step hM

/-- A path `y_{n+1} = r y_n + e_n` with `|r| < 1` and `e_n → 0` tends to zero. -/
theorem tendsto_zero_of_contraction {r : ℝ} (hr : |r| < 1) {y e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hy : ∀ n, y (n+1) = r*y n + e n) : Tendsto y atTop (𝓝 0) := by
  -- the norm is dominated by the same recursion with nonnegative terms
  have hb : ∀ ε > 0, ∀ᶠ n in atTop, |y n| ≤ ε := by
    intro ε hε
    have h1r : 0 < 1-|r| := by linarith
    have he' : Tendsto (fun n => |e n|) atTop (𝓝 0) := by simpa using he.abs
    obtain ⟨N, hN⟩ := eventually_atTop.mp (he'.eventually
      (gt_mem_nhds (show (0:ℝ) < ε/2*(1-|r|) by positivity)))
    have hstep : ∀ k, |y (N+k)| ≤ |r|^k*|y N| + ε/2 := by
      intro k
      induction k with
      | zero => simp; positivity
      | succ k ih =>
        have h2 := (hN (N+k) (by omega)).le
        calc |y (N+(k+1))| = |r*y (N+k) + e (N+k)| := by rw [← hy]; rfl
          _ ≤ |r| *|y (N+k)| + |e (N+k)| := by rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ |r| *(|r|^k*|y N| + ε/2) + ε/2*(1-|r|) := by gcongr
          _ = |r|^(k+1)*|y N| + ε/2 := by ring
    have hlim : Tendsto (fun k => |r|^k*|y N|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr).mul_const |y N|
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos hε)))
    refine eventually_atTop.mpr ⟨N+k₀, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
    linarith [hstep k, hk₀ k (by omega)]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb (ε/2) (half_pos hε))
  exact ⟨N, fun n hn => by rw [Real.dist_eq, sub_zero]; linarith [hN n hn]⟩

/-- **Schur stability depends on the population only through its merged measure.** -/
theorem schur_of_sameMeasure {K' : ℕ} {κ D ab : ℝ} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} (hκ : κ ≠ 0) (hD : D ≠ 0)
    (hr : ∀ i, |r i| < 1) (hr' : ∀ j, |r' j| < 1)
    (hM : SameMeasure w r w' r') (h : SchurStable κ D ab w r) : SchurStable κ D ab w' r' := by
  have hcast {K₁ : ℕ} (w₁ r₁ : Fin K₁ → ℝ) (n : ℕ) : (inventoryTransC κ D ab w₁ r₁)^[n] (shockVec κ D w₁) =
      castC (response κ D ab w₁ r₁ n) := by unfold response; rw [castC_iterate, castC_shock]
  rw [schur_iff_shock_decays hκ hD hr] at h
  rw [schur_iff_shock_decays hκ hD hr']
  simp only [hcast] at h ⊢
  have hreal : Tendsto (fun n => response κ D ab w r n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
    simpa only [norm_castC] using h
  have hmean : Tendsto (fun n => priceMean κ D ab r' (response κ D ab w' r' n)) atTop (𝓝 0) := by
    have h1 : ∀ n, priceMean κ D ab r' (response κ D ab w' r' n) = priceMean κ D ab r (response κ D ab w r n) :=
      fun n => ((response_alike κ D ab hM n).priceMean).symm
    simp only [h1]
    have hc : Continuous (priceMean κ D ab r) := by unfold priceMean; fun_prop
    have := (hc.tendsto 0).comp hreal
    have h0 : priceMean κ D ab r 0 = 0 := by simp [priceMean]
    rw [h0] at this
    exact this
  have hreal' : Tendsto (fun n => response κ D ab w' r' n) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    cases i with
    | none =>
      have h1 := (tendsto_pi_nhds.mp hreal) none
      simp only [(response_alike κ D ab hM _).inventory] at h1
      exact h1
    | some j =>
      refine tendsto_zero_of_contraction (hr' j)
        (e := fun n => w' j*priceMean κ D ab r' (response κ D ab w' r' n)) (by simpa using hmean.const_mul (w' j))
        fun n => ?_
      show ((stateR κ D ab w' r')^[n+1] (shockR κ D w')) (some j) = _
      rw [Function.iterate_succ_apply']
      rfl
  rw [tendsto_zero_iff_norm_tendsto_zero] at hreal' ⊢
  simpa only [norm_castC] using hreal'

end Paper1Revision89
