import PublicationRevision89d
import PublicationRevision89e

/-!
# Paper 1, Revision 89: Main Theorem 5.1 and Online Supplement Theorem S3.1 from the model

An equilibrium is defined from the model and not from the fixed-point system:

* `IsEquilibrium`: a linear pricing law under which the market clears at every state (`ClearsEverywhere`: the inventory
  solves the CARA dealers' problem at the next price that the law implies) and for which a stationary economy exists
  (`StationaryEconomy`: strictly stationary, square integrable, known to the dealers as printed).
* `IsTuple`: the printed law with `(κ, D)`, `D ≠ 0`, `D ≠ r_i`, is such an equilibrium with one-step variance `V`.

Results: `main_5_1_i`, `main_5_1_i_every_law`, `main_5_1_i_impact`, `main_5_1_clearing`; `main_5_1_ii`,
`main_5_1_ii_path`, `main_5_1_ii_roots`, `main_5_1_ii_approx`; `main_5_1_iii`, `main_5_1_iii_reduced`,
`main_5_1_iii_process`, `main_5_1_iii_measure`; `main_5_1_iv`; and the same clauses of Theorem S3.1 (`supp_S3_1_i` to
`supp_S3_1_iv`).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision89

variable {K : ℕ}

/-- **A stationary linear equilibrium.** The market clears at every state, with one-step price variance `V`, and the law
is the pricing law of a stationary economy on some probability space. -/
structure IsEquilibrium (E : Dealers) (w r : Fin K → ℝ) (κ : ℝ) (β : Fin K → ℝ) (V : ℝ) : Prop where
  clears : ClearsEverywhere E w r κ β V
  stationary : ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝓕 : Filtration ℤ m₀) (news ξ H x : ℤ → Ω → ℝ) (u : Fin K → ℤ → Ω → ℝ),
      StationaryEconomy E w r κ β P 𝓕 news ξ H x u

/-- The printed pricing law with parameters `(κ, D)` is an equilibrium with one-step variance `V`. -/
structure IsTuple (E : Dealers) (w r : Fin K → ℝ) (κ D V : ℝ) : Prop where
  D_ne : D ≠ 0
  pole : ∀ i, D ≠ r i
  eq : IsEquilibrium E w r κ (printedLoad κ D r) V

/-- The printed system (eq-system). -/
def PrintedSystem (E : Dealers) (w r : Fin K → ℝ) (κ D V : ℝ) : Prop :=
  D = 1-κ*SM w r D ∧ κ*(D-E.ab) = E.A*V*D ∧ V = E.sF^2+κ^2*E.sX^2/D^2

theorem rate_facts {r : Fin K → ℝ} (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) :
    (∀ i, r i ≠ 0) ∧ (∀ i, |r i| < 1) ∧ (∀ i, 0 ≤ r i) ∧ ∀ i, r i < 1 :=
  ⟨fun i => (hr i).1.ne', fun i => by rw [abs_of_pos (hr i).1]; exact (hr i).2, fun i => (hr i).1.le, fun i => (hr i).2⟩

/-! ### The setting -/

/-- The groups' rule of the setting: if `y_t = (1 - η) y_{t-1} + η x_t` and `u_{t+1} = q y_t`, then
`u_{t+1} = r u_t + w x_t` with `r = 1 - η` and `w = q η`. -/
theorem setting_group_rule (q η : ℝ) (x y u : ℤ → ℝ) (hy : ∀ t, y t = (1-η)*y (t-1)+η*x t)
    (hu : ∀ t, u (t+1) = q*y t) (t : ℤ) : u (t+1) = (1-η)*u t+q*η*x t := by
  have h := hu (t-1)
  rw [sub_add_cancel] at h
  rw [hu, hy, h]; ring

/-- `S_M(1) = ∑ q_i` for `w_i = q_i η_i` and `r_i = 1 - η_i`. -/
theorem SM_one_eq_sum (q η : Fin K → ℝ) (hη : ∀ i, η i ≠ 0) : SM (fun i => q i*η i) (fun i => 1-η i) 1 = ∑ i, q i := by
  unfold SM
  exact Finset.sum_congr rfl fun i _ => by rw [sub_sub_cancel]; exact mul_div_cancel_right₀ _ (hη i)

/-- The printed demand: a holding is optimal if and only if it equals `(E_t p_{t+1} - p_t)/(A V)`. -/
theorem setting_demand (E : Dealers) (F x m c W0 h : ℝ) :
    IsMaxOn (dealerUtility E F x (fun ξ => m+c*ξ) W0) univ h ↔
      h = ((∫ s, (F+s.1+(m+c*s.2)) ∂(shockLaw E))-(F+x))/
        (E.A*Var[fun s => F+s.1+(m+c*s.2); shockLaw E]) := by
  have e : (fun s : ℝ × ℝ => F+s.1+(m+c*s.2)) = fun s => F+m+(s.1+c*s.2) := by funext s; ring
  have hV : 0 < E.sF^2+c^2*E.sX^2 := by have := E.F0; positivity
  have hA := E.A0
  rw [demand_iff, e, mean_step, variance_step, eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-! ### Part (i) -/

/-- The reverse direction of part (i): a solution of the system with Schur stable dynamics is an equilibrium. -/
theorem equilibrium_of_system {E : Dealers} {w r : Fin K → ℝ} (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) {κ D V : ℝ} (hD0 : D ≠ 0)
    (hDr : ∀ i, D ≠ r i) (hS : SchurStable κ D E.ab w r) (hs : PrintedSystem E w r κ D V) :
    IsEquilibrium E w r κ (printedLoad κ D r) V := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hD' : 1-∑ i, printedLoad κ D r i*w i = D := by rw [printedLoad_sum]; exact h1.symm
  refine ⟨?_, ?_⟩
  · rw [clears_iff E w r (rate_facts hr).1, hD']
    refine ⟨hD0, h2, fun i => ?_, h3⟩
    have h5 : D-r i ≠ 0 := sub_ne_zero.mpr (hDr i)
    unfold printedLoad
    field_simp
  · obtain ⟨P, hP, news, ξ, hsh⟩ := shocks_exist E
    obtain ⟨𝓕, H, x, u, h, -⟩ := economy_exists hD0 hDr h1 hS P hsh
    exact ⟨_, _, P, hP, 𝓕, news, ξ, H, x, u, h⟩

/-- **Every stationary linear equilibrium.** A linear law `x_t = -κ H_t + ∑ β_i u_{i,t+1}` is an equilibrium with
one-step variance `V` if and only if, for some `D ≠ 0` with `D ≠ r_i`, it is the printed law, the state dynamics are
Schur stable and `(κ, D, V)` solves the printed system. This holds for any number of groups, also none, and for weights
of any sign. -/
theorem main_5_1_i_every_law (E : Dealers) (w r : Fin K → ℝ) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) (κ : ℝ) (β : Fin K → ℝ)
    (V : ℝ) : IsEquilibrium E w r κ β V ↔ ∃ D : ℝ, D ≠ 0 ∧ (∀ i, D ≠ r i) ∧ β = printedLoad κ D r ∧
      SchurStable κ D E.ab w r ∧ PrintedSystem E w r κ D V := by
  constructor
  · rintro ⟨hc, Ω, m₀, P, hP, 𝓕, news, ξ, H, x, u, h⟩
    have hκ := impact_ne_zero (rate_facts hr).1 hc
    obtain ⟨hD0, hDr, hβ⟩ := printed_form (rate_facts hr).1 hc
    obtain ⟨-, h2, -, h3⟩ := (clears_iff E w r (rate_facts hr).1 κ β V).mp hc
    set D := 1-∑ i, β i*w i with hD
    have hroot : D = 1-κ*∑ i, w i/(D-r i) := by rw [← printedLoad_sum, ← hβ]
    rw [hβ] at h
    exact ⟨D, hD0, hDr, hβ, schur_of_economy hκ hD0 hDr (rate_facts hr).2.1 hroot h, hroot, h2, h3⟩
  · rintro ⟨D, hD0, hDr, rfl, hS, hs⟩
    exact equilibrium_of_system hr hD0 hDr hS hs

/-- **Main Theorem 5.1(i).** The printed pricing law with `D ≠ 0`, `D ≠ r_i` is an equilibrium with one-step variance
`V` if and only if the state dynamics are Schur stable and `(κ, D, V)` solves the printed system. There is at least one
group, as in the printed sum (its weight may be zero); without groups `D` does not enter the law
(`no_groups_D_free`). -/
theorem main_5_1_i (E : Dealers) (hK : 0 < K) (w r : Fin K → ℝ) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) (κ D V : ℝ)
    (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i) :
    IsEquilibrium E w r κ (printedLoad κ D r) V ↔ SchurStable κ D E.ab w r ∧ PrintedSystem E w r κ D V := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3⟩ := (printed_clears_iff E hK w r (rate_facts hr).1 κ D V hD0 hDr).mp h.clears
    obtain ⟨Ω, m₀, P, hP, 𝓕, news, ξ, H, x, u, he⟩ := h.stationary
    exact ⟨schur_of_economy (impact_ne_zero (rate_facts hr).1 h.clears) hD0 hDr (rate_facts hr).2.1 h1 he, h1, h2, h3⟩
  · rintro ⟨hS, hs⟩
    exact equilibrium_of_system hr hD0 hDr hS hs

/-- Without groups the printed law does not depend on `D`, so the system cannot be necessary for a chosen `D`. -/
theorem no_groups_D_free (κ D D' : ℝ) (r : Fin 0 → ℝ) : printedLoad κ D r = printedLoad κ D' r :=
  funext fun i => i.elim0

/-- The next pricing error moves by `κ/D` per unit of the flow shock, for any solution of the first equation. -/
theorem impact_step {E : Dealers} {w r : Fin K → ℝ} {κ D : ℝ} (hD0 : D ≠ 0) (hs : D = 1-κ*SM w r D)
    {X : ℝ → (Fin K → ℝ) → ℝ → ℝ} (hX : IsNextPrice E.ab κ w r (printedLoad κ D r) X) (H : ℝ) (v : Fin K → ℝ)
    (ξ y : ℝ) : X H v (ξ+y)-X H v ξ = κ/D*y := by
  have hD' : 1-∑ i, printedLoad κ D r i*w i = D := by rw [printedLoad_sum]; exact hs.symm
  rw [nextPrice_affine hX (by rw [hD']; exact hD0), hD']
  ring

/-- **An unexpected unit of order flow moves the price by `κ/D`, at every state** of an equilibrium with the printed
law and at least one group. -/
theorem main_5_1_i_impact {E : Dealers} (hK : 0 < K) {w r : Fin K → ℝ} (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) {κ D V : ℝ}
    (h : IsTuple E w r κ D V) {X : ℝ → (Fin K → ℝ) → ℝ → ℝ} (hX : IsNextPrice E.ab κ w r (printedLoad κ D r) X)
    (H : ℝ) (v : Fin K → ℝ) (ξ y : ℝ) : X H v (ξ+y)-X H v ξ = κ/D*y :=
  impact_step h.D_ne ((main_5_1_i E hK w r hr κ D V h.D_ne h.pole).mp h.eq).2.1 hX H v ξ y

/-- The same along a path, for any solution of the first equation. -/
theorem impact_path {Ω : Type*} {m₀ : MeasurableSpace Ω} {E : Dealers} {w r : Fin K → ℝ} {κ D : ℝ}
    (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i) (hs : D = 1-κ*SM w r D) {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℤ m₀} {news ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    (h : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕 news ξ H x u) (t : ℤ) (F : Ω → ℝ)
    (hF : Measurable[𝓕 t] F) (hF1 : Integrable F P) :
    let Y := fun ω => customerFlow (fun i => u i (t+1) ω) (ξ (t+1) ω)
    let p := fun ω => F ω+news (t+1) ω+x (t+1) ω
    p - P[p | 𝓕 t] =ᵐ[P] news (t+1) + (κ/D) • (Y - P[Y | 𝓕 t]) := by
  intro Y p
  let m : Ω → ℝ := fun ω => F ω+priceMean κ D E.ab r (StationaryEconomy.state H u t ω)
  have hpc : Continuous (priceMean κ D E.ab r) := by unfold priceMean; fun_prop
  have hmk : Measurable[𝓕 t] m := hF.add (hpc.measurable.comp (h.state_known t))
  have hL1 : ∀ i, Integrable (fun ω => StationaryEconomy.state H u t ω i) P := fun i =>
    (h.state_memLp t i).integrable (by norm_num)
  have hm1 : Integrable m P := by
    refine hF1.add ?_
    unfold priceMean
    refine Integrable.div_const (((((hL1 none).const_mul E.ab).sub (integrable_finsetSum _ fun k _ =>
      hL1 (some k))).const_mul (-κ)).add ((integrable_finsetSum _ fun k _ => ?_).const_mul κ)) D
    exact ((hL1 (some k)).const_mul (r k)).div_const _
  have hpae : p =ᵐ[P] fun ω => m ω+(news (t+1) ω+κ/D*ξ (t+1) ω) := by
    filter_upwards [h.next_price hD0 hDr hs t] with ω hω
    simp only [p, m]; rw [hω]; ring
  have h1 : P[p | 𝓕 t] =ᵐ[P] m := (condExp_congr_ae hpae).trans
    (condExp_step E (𝓕.le t) _ _ m (h.shocks.meas (t+1)) (h.shocks.law (t+1)) (h.shock_new t) hmk hm1 (κ/D))
  -- expected order flow is the sum of the announced trades
  let s : Ω → ℝ := fun ω => ∑ i, u i (t+1) ω
  have hsk : Measurable[𝓕 t] s := Finset.measurable_sum _ fun i _ => h.u_known i t
  have hs1 : Integrable s P := integrable_finsetSum _ fun i _ => (h.squ i (t+1)).integrable (by norm_num)
  have hξ1 : Integrable (ξ (t+1)) P :=
    (Paper1Revision82.shock_memLp (fun t => h.shocks.shock_memLp t) (t+1)).integrable (by norm_num)
  have h2 : P[ξ (t+1) | 𝓕 t] =ᵐ[P] fun _ => 0 := by
    have h3 := condExp_indep_eq (f := ξ (t+1)) (h.shocks.meas (t+1)).comap_le (𝓕.le t)
      ((comap_measurable (fun ω => (news (t+1) ω, ξ (t+1) ω))).snd).stronglyMeasurable (h.shock_new t)
    rwa [(h.shocks.shock_memLp (t+1)).integral_eq, integral_id_gaussianReal] at h3
  have h4 : P[Y | 𝓕 t] =ᵐ[P] s := by
    have h5 : Y = s + ξ (t+1) := rfl
    rw [h5]
    filter_upwards [condExp_add hs1 hξ1 (𝓕 t), h2] with ω h6 h7
    rw [h6, Pi.add_apply, h7, condExp_of_stronglyMeasurable (𝓕.le t) hsk.stronglyMeasurable hs1, add_zero]
  filter_upwards [hpae, h1, h4] with ω h5 h6 h7
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h5, h6, h7]
  simp only [Y, s, customerFlow]; ring

/-- **The impact along the path.** In a stationary economy of an equilibrium, the surprise in the next price is the news
about the fundamental plus `κ/D` times the surprise in the next order flow `Y_{t+1} = ∑ u_{i,t+1} + ξ_{t+1}`, both
measured against the dealers' conditional expectation. -/
theorem main_5_1_i_impact_path {Ω : Type*} {m₀ : MeasurableSpace Ω} {E : Dealers} (hK : 0 < K) {w r : Fin K → ℝ}
    (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) {κ D V : ℝ} (he : IsTuple E w r κ D V) {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℤ m₀} {news ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    (h : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕 news ξ H x u) (t : ℤ) (F : Ω → ℝ)
    (hF : Measurable[𝓕 t] F) (hF1 : Integrable F P) :
    let Y := fun ω => customerFlow (fun i => u i (t+1) ω) (ξ (t+1) ω)
    let p := fun ω => F ω+news (t+1) ω+x (t+1) ω
    p - P[p | 𝓕 t] =ᵐ[P] news (t+1) + (κ/D) • (Y - P[Y | 𝓕 t]) :=
  impact_path he.D_ne he.pole ((main_5_1_i E hK w r hr κ D V he.D_ne he.pole).mp he.eq).2.1 h t F hF hF1

/-- **Market clearing along the path.** In a stationary economy whose law clears the market at every state, the
dealers' conditional expectation and variance of the next price satisfy `H_t = (E_t p_{t+1} - p_t)/(A V)` with
`V = Var_t(p_{t+1})`, almost surely at every date. `F` is the fundamental at date `t`, known to the dealers. -/
theorem main_5_1_clearing {Ω : Type*} {m₀ : MeasurableSpace Ω} {E : Dealers} {w r : Fin K → ℝ}
    (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) {κ V : ℝ} {β : Fin K → ℝ} (hc : ClearsEverywhere E w r κ β V) {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℤ m₀} {news ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    (h : StationaryEconomy E w r κ β P 𝓕 news ξ H x u) (t : ℤ) (F : Ω → ℝ) (hF : Measurable[𝓕 t] F)
    (hF1 : Integrable F P) :
    let p := fun ω => F ω+x t ω
    let p' := fun ω => F ω+news (t+1) ω+x (t+1) ω
    Var[p'; P | 𝓕 t] =ᵐ[P] (fun _ => V) ∧ H t =ᵐ[P] fun ω => (P[p' | 𝓕 t] ω-p ω)/(E.A*V) := by
  intro p p'
  have hrf := rate_facts hr
  obtain ⟨hD0, hDr, hβ⟩ := printed_form hrf.1 hc
  obtain ⟨-, h2, -, h3⟩ := (clears_iff E w r hrf.1 κ β V).mp hc
  set D := 1-∑ i, β i*w i with hDd
  have hs : D = 1-κ*SM w r D := by unfold SM; rw [← printedLoad_sum, ← hβ]
  rw [hβ] at h
  have hV0 : 0 < V := by rw [h3]; have := E.F0; positivity
  let m : Ω → ℝ := fun ω => F ω+priceMean κ D E.ab r (StationaryEconomy.state H u t ω)
  have hpc : Continuous (priceMean κ D E.ab r) := by unfold priceMean; fun_prop
  have hmk : Measurable[𝓕 t] m := hF.add (hpc.measurable.comp (h.state_known t))
  have hL1 : ∀ i, Integrable (fun ω => StationaryEconomy.state H u t ω i) P := fun i =>
    (h.state_memLp t i).integrable (by norm_num)
  have hm1 : Integrable m P := by
    refine hF1.add ?_
    unfold priceMean
    refine Integrable.div_const (((((hL1 none).const_mul E.ab).sub (integrable_finsetSum _ fun k _ =>
      hL1 (some k))).const_mul (-κ)).add ((integrable_finsetSum _ fun k _ => ?_).const_mul κ)) D
    exact ((hL1 (some k)).const_mul (r k)).div_const _
  have hpae : p' =ᵐ[P] fun ω => m ω+(news (t+1) ω+κ/D*ξ (t+1) ω) := by
    filter_upwards [h.next_price hD0 hDr hs t] with ω hω
    simp only [p', m]; rw [hω]; ring
  have h1 : P[p' | 𝓕 t] =ᵐ[P] m := (condExp_congr_ae hpae).trans
    (condExp_step E (𝓕.le t) _ _ m (h.shocks.meas (t+1)) (h.shocks.law (t+1)) (h.shock_new t) hmk hm1 (κ/D))
  refine ⟨?_, ?_⟩
  · refine (condVar_congr_ae hpae).trans ((condVar_step E (𝓕.le t) _ _ m (h.shocks.meas (t+1)) (h.shocks.law (t+1))
      (h.shock_new t) hmk hm1 (κ/D)).trans (ae_of_all _ fun ω => ?_))
    simp only
    rw [h3, div_pow]; ring
  · filter_upwards [h1, h.price t] with ω h4 h5
    have hE := E.A0
    rw [h4, eq_div_iff (by positivity)]
    simp only [m, p]
    rw [h5]
    have h6 := loads_mean (κ := κ) (ab := E.ab) (H := H t ω) (ξ := 0) (v := fun i => u i (t+1) ω) hD0 hDr
    have h7 : ∑ i, (κ+printedLoad κ D r i*r i)*u i (t+1) ω = D*∑ i, printedLoad κ D r i*u i (t+1) ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := sub_ne_zero.mpr (hDr i)
      unfold printedLoad; field_simp; ring
    rw [h7] at h6
    simp only [mul_zero, add_zero] at h6
    have h8 : priceMean κ D E.ab r (StationaryEconomy.state H u t ω) =
        -κ*E.ab*H t ω/D+∑ i, printedLoad κ D r i*u i (t+1) ω := by
      refine mul_left_cancel₀ hD0 ?_
      unfold StationaryEconomy.state
      rw [← h6]; field_simp
    rw [h8]
    unfold lawPrice
    field_simp
    linear_combination (-(H t ω))*h2

/-- The fundamental as a random walk from date `0`: `F_n = F_0 + ΔF_1 + … + ΔF_n` is known at date `n` and integrable,
so `main_5_1_clearing` and `main_5_1_i_impact_path` apply to the price `p_n = F_n + x_n` at every date `n ≥ 0`. -/
theorem fundamental_known {Ω : Type*} {m₀ : MeasurableSpace Ω} {E : Dealers} {w r β : Fin K → ℝ} {κ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℤ m₀} {news ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    (h : StationaryEconomy E w r κ β P 𝓕 news ξ H x u) (F0 : ℝ) (n : ℕ) :
    Measurable[𝓕 n] (fun ω => F0+∑ k ∈ Finset.range n, news (k+1) ω) ∧
      Integrable (fun ω => F0+∑ k ∈ Finset.range n, news (k+1) ω) P := by
  constructor
  · refine measurable_const.add (Finset.measurable_sum _ fun k hk => ?_)
    refine ((h.shock_known (k+1)).fst).mono (𝓕.mono ?_) le_rfl
    have := Finset.mem_range.mp hk; omega
  · refine (integrable_const _).add (integrable_finsetSum _ fun k _ => ?_)
    have hl : HasLaw (news (k+1)) (gaussianReal 0 (sqNN E.sF)) P := by
      refine ⟨(h.shocks.meas (k+1)).fst.aemeasurable, ?_⟩
      change P.map (Prod.fst ∘ fun ω => (news (k+1) ω, ξ (k+1) ω)) = _
      rw [← Measure.map_map measurable_fst (h.shocks.meas (k+1)), h.shocks.law (k+1)]
      unfold shockLaw
      exact measurePreserving_fst.map_eq
    exact memLp_one_iff_integrable.mp (hl.memLp (p := 1)
      ((memLp_id_gaussianReal (p := 1)).congr_norm (by fun_prop) (by simp)))

/-- Dealer primitives for the examples: `ā = 1/4`, `A = 1/3`, `σ_F = 1`, `σ_ξ = 3/4`. -/
noncomputable def exampleDealers : Dealers :=
  ⟨1/4, 1/3, 1, 3/4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The hypotheses can be met: with these dealers, one group with rate `1/2` and weight `1/16` has the equilibrium
`κ = 1`, `D = 3/4`, `V = 2`. -/
theorem equilibrium_example :
    IsTuple exampleDealers (fun _ : Fin 1 => (1/16 : ℝ)) (fun _ => (1/2 : ℝ)) 1 (3/4) 2 := by
  refine ⟨by norm_num, fun _ => by norm_num, equilibrium_of_system (fun _ => by constructor <;> norm_num)
    (by norm_num) (fun _ => by norm_num) ?_ ?_⟩
  · exact Paper1Revision59.inventory_equilibrium_schur_stable 1 (3/4) (1/4) _ _ one_pos (by norm_num) (by norm_num)
      (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by norm_num)
  · refine ⟨by norm_num [SM], ?_, ?_⟩ <;> norm_num [exampleDealers]

/-- **Invariance needs `D ≠ r_i` in both populations.** Add to the example a second group with weight zero and memory
rate `3/4 = D`. The merged measure is the same, but no linear law with `κ = 1` is an equilibrium any more: a state with
an outstanding trade of that group has no finite coefficient. So "solely through `M`" holds for the values of `D` that
are not memory rates of either population, as in `main_5_1_iii`. -/
theorem zero_weight_group_matters :
    SameMeasure (fun _ : Fin 1 => (1/16 : ℝ)) (fun _ => (1/2 : ℝ)) ![1/16, 0] ![1/2, 3/4] ∧
      IsTuple exampleDealers (fun _ : Fin 1 => (1/16 : ℝ)) (fun _ => (1/2 : ℝ)) 1 (3/4) 2 ∧
      ∀ β V, ¬ IsEquilibrium exampleDealers ![1/16, 0] ![1/2, 3/4] 1 β V := by
  refine ⟨fun ρ => ?_, equilibrium_example, fun β V h => ?_⟩
  · unfold CurrentMM.mergedWeight
    rw [Finset.sum_filter, Finset.sum_filter]
    simp only [Fin.sum_univ_two, Finset.univ_unique, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h1 : (1/2 : ℝ) = ρ <;> by_cases h2 : (3/4 : ℝ) = ρ <;> simp only [h1, h2, ite_true, ite_false, add_zero]
  · have hr : ∀ i, (![1/2, 3/4] : Fin 2 → ℝ) i ≠ 0 := fun i => by fin_cases i <;> norm_num
    obtain ⟨-, -, h1, -⟩ := (clears_iff exampleDealers _ _ hr 1 β V).mp h.clears
    have e0 := h1 0
    have e1 := h1 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at e0 e1
    have e2 : β 0 = 4 := by nlinarith [sq_nonneg (β 0-4)]
    rw [e2] at e1
    norm_num at e1

/-- **One realized state says nothing about the coefficients.** At the state `H = 0`, `u = 0` the market clears under
every linear law with a determined next price, so clearing there does not imply the printed system; clearing at every
state does (`main_5_1_i`). -/
theorem single_state_is_not_enough (E : Dealers) (w r β : Fin K → ℝ) (κ F W0 : ℝ) {X : ℝ → (Fin K → ℝ) → ℝ → ℝ}
    (hD : 1-∑ i, β i*w i ≠ 0) (hX : IsNextPrice E.ab κ w r β X) :
    IsMaxOn (dealerUtility E F (lawPrice κ β 0 0) (X 0 0) W0) univ 0 := by
  rw [nextPrice_affine hX hD, demand_iff]
  simp [lawPrice]

/-! ### Part (ii): no feedback -/

/-- **Main Theorem 5.1(ii), the equilibria without feedback.** With zero weights, the equilibria are exactly the laws
with `D = 1` whose impact solves `κ (1 - ā) = A (σ_F² + κ² σ_ξ²)`; then `V = σ_F² + κ² σ_ξ²`. -/
theorem main_5_1_ii (E : Dealers) (r : Fin K → ℝ) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) (κ : ℝ) (β : Fin K → ℝ) (V : ℝ) :
    IsEquilibrium E (fun _ => 0) r κ β V ↔
      κ*(1-E.ab) = E.A*(E.sF^2+κ^2*E.sX^2) ∧ β = printedLoad κ 1 r ∧ V = E.sF^2+κ^2*E.sX^2 := by
  rw [main_5_1_i_every_law E _ r hr]
  constructor
  · rintro ⟨D, -, -, hβ, -, h1, h2, h3⟩
    have hD : D = 1 := by rw [h1]; simp [SM]
    subst hD
    simp only [one_pow, div_one, mul_one] at h2 h3
    exact ⟨by rw [h2, h3], hβ, h3⟩
  · rintro ⟨h1, hβ, h3⟩
    have hκ : 0 < κ := by
      have h4 : 0 < κ*(1-E.ab) := by rw [h1]; have := E.A0; have := E.F0; positivity
      exact pos_of_mul_pos_left h4 (by linarith [E.ab1])
    refine ⟨1, one_ne_zero, fun i => (hr i).2.ne', hβ, ?_, by simp [SM], by rw [h1, h3]; ring, by rw [h3]; ring⟩
    exact Paper1Revision59.inventory_schur_stable_of_abs κ 1 E.ab _ r hκ E.ab0 E.ab1 E.ab1 (rate_facts hr).2.2.1
      (rate_facts hr).2.2.2 (fun i => (hr i).2.ne') (by simp) (by simp)

/-- With zero weights and at least one group, an equilibrium tuple has `D = 1`. -/
theorem main_5_1_ii_D (E : Dealers) (hK : 0 < K) (r : Fin K → ℝ) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) {κ D V : ℝ}
    (h : IsTuple E (fun _ => 0) r κ D V) : D = 1 := by
  have := ((main_5_1_i E hK _ r hr κ D V h.D_ne h.pole).mp h.eq).2.1
  rw [this]; simp [SM]

/-- **Main Theorem 5.1(ii), the price law.** In a stationary economy without feedback (zero weights) the groups do not
trade, the pricing error is `-κ H_t` (so `κ` is the price of a unit of inventory), and `x_t = ā x_{t-1} + κ Y_t` at
every date, almost surely, where `Y_t` is customer flow. -/
theorem main_5_1_ii_path {Ω : Type*} {m₀ : MeasurableSpace Ω} {E : Dealers} {r : Fin K → ℝ}
    (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) {κ : ℝ} {β : Fin K → ℝ} {P : Measure Ω} {𝓕 : Filtration ℤ m₀}
    {news ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ} (h : StationaryEconomy E (fun _ => 0) r κ β P 𝓕 news ξ H x u) :
    ∀ᵐ ω ∂P, ∀ t, (∀ i, u i t ω = 0) ∧ x t ω = -κ*H t ω ∧
      x t ω = E.ab*x (t-1) ω+κ*customerFlow (fun i => u i t ω) (ξ t ω) := by
  have hflow : ∀ i t, ∀ᵐ ω ∂P, u i (t+1) ω = r i*u i t ω := fun i t => by
    filter_upwards [h.flow t] with ω hω
    simpa [nextTrades] using congrFun hω i
  have hu : ∀ i t, ∀ᵐ ω ∂P, u i t ω = 0 := fun i t => by
    have h1 : ∫ ω, (u i (t+1) ω)^2 ∂P = ∫ ω, (u i t ω)^2 ∂P := by
      have e1 := h.moment_const (fun p => p.2.2.2.2 i^2) (by fun_prop) t
      have e2 := h.moment_const (fun p => p.2.2.2.2 i^2) (by fun_prop) (t-1)
      simp only [record, sub_add_cancel] at e1 e2
      exact e1.trans e2.symm
    have h2 : ∫ ω, (u i (t+1) ω)^2 ∂P = (r i)^2*∫ ω, (u i t ω)^2 ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hflow i t] with ω hω
      rw [hω]; ring
    have h3 : (r i)^2 < 1 := by have := (hr i).1; have := (hr i).2; nlinarith
    have h4 : ∫ ω, (u i t ω)^2 ∂P = 0 := by
      rw [h1] at h2
      have : (1-(r i)^2)*∫ ω, (u i t ω)^2 ∂P = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (by linarith)
    have h5 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) (h.squ i t).integrable_sq).mp h4
    filter_upwards [h5] with ω hω
    exact pow_eq_zero_iff (two_ne_zero) |>.mp hω
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun t => hu i t, ae_all_iff.mpr h.price,
    ae_all_iff.mpr h.inventory] with ω h1 h2 h3 t
  refine ⟨fun i => h1 i t, ?_⟩
  have e3 := h3 (t-1)
  rw [sub_add_cancel] at e3
  have e1 := h2 t
  have e2 := h2 (t-1)
  simp only [sub_add_cancel] at e2
  unfold lawPrice at e1 e2
  simp only [h1, mul_zero, Finset.sum_const_zero, add_zero] at e1 e2 e3 ⊢
  refine ⟨e1, ?_⟩
  rw [e1, e2, e3]
  simp only [nextInventory]; ring

theorem benchmark_factor (E : Dealers) (h : 0 ≤ Lambda0 E) (κ : ℝ) :
    κ*(1-E.ab) = E.A*(E.sF^2+κ^2*E.sX^2) ↔ κ = kappaLow E ∨ κ = kappaHigh E := by
  have hA := E.A0; have hX := E.X0
  have hs := Real.sq_sqrt h
  set s := Real.sqrt (Lambda0 E) with hsd
  have hs' : s^2 = (1-E.ab)^2-4*E.A^2*E.sF^2*E.sX^2 := hs
  have hc : 0 < 2*E.A*E.sX^2 := by positivity
  have hfac : (2*E.A*E.sX^2*κ-((1-E.ab)-s))*(2*E.A*E.sX^2*κ-((1-E.ab)+s)) =
      4*E.A*E.sX^2*(E.A*(E.sF^2+κ^2*E.sX^2)-κ*(1-E.ab)) := by linear_combination (-1)*hs'
  have e1 : κ = kappaLow E ↔ 2*E.A*E.sX^2*κ-((1-E.ab)-s) = 0 := by
    unfold kappaLow; rw [← hsd, eq_div_iff hc.ne']; constructor <;> intro h <;> linarith
  have e2 : κ = kappaHigh E ↔ 2*E.A*E.sX^2*κ-((1-E.ab)+s) = 0 := by
    unfold kappaHigh; rw [← hsd, eq_div_iff hc.ne']; constructor <;> intro h <;> linarith
  rw [e1, e2, ← mul_eq_zero, hfac, mul_eq_zero, or_iff_right (by positivity : 4*E.A*E.sX^2 ≠ 0), sub_eq_zero]
  exact eq_comm

/-- **Main Theorem 5.1(ii), existence and the two roots.** Without feedback an equilibrium exists if and only if
`Λ₀ ≥ 0`. If `Λ₀ > 0` then `0 < κ_- < κ_+`, there are exactly two equilibria, with impacts `κ_-` and `κ_+`, and both
are equilibria of the stated class; the low-impact one is `κ_- = ((1 - ā) - √Λ₀)/(2 A σ_ξ²)`. -/
theorem main_5_1_ii_roots (E : Dealers) (r : Fin K → ℝ) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) :
    ((∃ κ β V, IsEquilibrium E (fun _ => 0) r κ β V) ↔ 0 ≤ Lambda0 E) ∧
      (0 < Lambda0 E → 0 < kappaLow E ∧ kappaLow E < kappaHigh E ∧ ∀ κ β V, IsEquilibrium E (fun _ => 0) r κ β V ↔
        (κ = kappaLow E ∨ κ = kappaHigh E) ∧ β = printedLoad κ 1 r ∧ V = E.sF^2+κ^2*E.sX^2) := by
  have hA := E.A0; have hX := E.X0; have hF := E.F0
  constructor
  · have hb := CurrentMM.p1_inventory_benchmark E.A (E.sF^2) (E.sX^2) E.ab (by positivity)
    have hΛ : 0 ≤ Lambda0 E ↔ 4*E.A^2*E.sF^2*E.sX^2 ≤ (1-E.ab)^2 := by unfold Lambda0; exact sub_nonneg
    rw [hΛ, ← hb]
    constructor
    · rintro ⟨κ, β, V, h⟩; exact ⟨κ, ((main_5_1_ii E r hr κ β V).mp h).1⟩
    · rintro ⟨κ, h⟩; exact ⟨κ, _, _, (main_5_1_ii E r hr κ _ _).mpr ⟨h, rfl, rfl⟩⟩
  · intro h
    have hs := Real.sqrt_pos.mpr h
    have hlt : kappaLow E < kappaHigh E := div_lt_div_of_pos_right (by linarith) (by positivity)
    have hk : 0 < kappaLow E := by
      rw [← kappaMinus_one]
      exact (kappaMinus_spec ((lambda0_pos_iff E).mp h)).1
    refine ⟨hk, hlt, fun κ β V => ?_⟩
    rw [main_5_1_ii E r hr, benchmark_factor E h.le]

/-- **The size of `κ_-`.** `A σ_F²/(1 - ā) ≤ κ_- ≤ A σ_F²/(1 - ā) · (1 + ρ)` with `ρ = (2 A σ_F σ_ξ/(1 - ā))²`, so
`κ_-` is about `A σ_F²/(1 - ā)` when `A σ_F σ_ξ` is small beside `1 - ā`. -/
theorem main_5_1_ii_approx (E : Dealers) (h : 0 ≤ Lambda0 E) :
    E.A*E.sF^2/(1-E.ab) ≤ kappaLow E ∧
      kappaLow E ≤ E.A*E.sF^2/(1-E.ab)*(1+(2*E.A*E.sF*E.sX/(1-E.ab))^2) := by
  have hA := E.A0; have hX := E.X0; have hF := E.F0
  have h1 : 0 < 1-E.ab := by linarith [E.ab1]
  have hs0 := Real.sqrt_nonneg (Lambda0 E)
  have hs := Real.sq_sqrt h
  set s := Real.sqrt (Lambda0 E) with hsd
  have hs' : s^2 = (1-E.ab)^2-4*E.A^2*E.sF^2*E.sX^2 := hs
  have hsle : s ≤ 1-E.ab := by
    have : s^2 ≤ (1-E.ab)^2 := by rw [hs']; have : 0 ≤ 4*E.A^2*E.sF^2*E.sX^2 := by positivity
                                  linarith
    exact (sq_le_sq₀ hs0 h1.le).mp this
  have hk : kappaLow E = 2*E.A*E.sF^2/((1-E.ab)+s) := by
    unfold kappaLow
    rw [← hsd, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-1)*hs'
  set T := 4*E.A^2*E.sF^2*E.sX^2 with hT
  have hT0 : 0 ≤ T := by positivity
  rw [hk]
  constructor
  · rw [div_le_div_iff₀ h1 (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hA.le (sq_nonneg E.sF)) (sub_nonneg.mpr hsle)]
  · have e1 : E.A*E.sF^2/(1-E.ab)*(1+(2*E.A*E.sF*E.sX/(1-E.ab))^2) =
        E.A*E.sF^2*((1-E.ab)^2+T)/(1-E.ab)^3 := by rw [hT]; field_simp; ring
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    -- `2 b³ ≤ (b² + T)(b + s)` because `(b - s)(b + s) = T` and `s ≤ b`
    set b := 1-E.ab with hb
    have hTs : T = (b-s)*(b+s) := by linear_combination hs'
    have key : 2*b^3 ≤ (b^2+T)*(b+s) := by
      rw [hTs]
      have : (b^2+(b-s)*(b+s))*(b+s)-2*b^3 = (b-s)*(b*s+(b+s)^2-b^2-b*s) := by ring
      nlinarith [mul_nonneg (sub_nonneg.mpr hsle) (by positivity : 0 ≤ s^2+2*b*s)]
    nlinarith [mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ E.A*E.sF^2)]

/-! ### Part (iii): invariance -/

section Invariance

variable {K' : ℕ}

/-- `S_M` and the merged measure carry the same information: for memory rates below one, two populations have the same
merged measure if and only if their `S_M` agree on an interval `[1, 1 + δ]`; then `S_M` agrees at every real number. -/
theorem main_5_1_iii_measure {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} (hr : ∀ i, r i < 1) (hr' : ∀ j, r' j < 1)
    {δ : ℝ} (hδ : 0 < δ) : (SameMeasure w r w' r' ↔ ∀ z ∈ Icc (1:ℝ) (1+δ), SM w r z = SM w' r' z) ∧
      (SameMeasure w r w' r' → ∀ z, SM w r z = SM w' r' z) :=
  ⟨⟨fun h z _ => h.stieltjes z, fun h => sameMeasure_of_stieltjes hr hr' hδ h⟩, fun h z => h.stieltjes z⟩

/-- **Main Theorem 5.1(iii), the coefficients.** Two populations whose `S_M` agree near one (equivalently, with the same
merged measure) have the same equilibrium tuples `(κ, D, V)`, for every `D` that is not a memory rate of either. -/
theorem main_5_1_iii (E : Dealers) (hK : 0 < K) (hK' : 0 < K') {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ}
    (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) (hr' : ∀ j, r' j ∈ Ioo (0:ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
    (hS : ∀ z ∈ Icc (1:ℝ) (1+δ), SM w r z = SM w' r' z) (κ D V : ℝ) (hDr : ∀ i, D ≠ r i) (hDr' : ∀ j, D ≠ r' j) :
    IsTuple E w r κ D V ↔ IsTuple E w' r' κ D V := by
  have hM : SameMeasure w r w' r' := sameMeasure_of_stieltjes (fun i => (hr i).2) (fun j => (hr' j).2) hδ hS
  have key {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') {w₁ r₁ : Fin n → ℝ} {w₂ r₂ : Fin n' → ℝ}
      (h₁ : ∀ i, r₁ i ∈ Ioo (0:ℝ) 1) (h₂ : ∀ j, r₂ j ∈ Ioo (0:ℝ) 1) (hM₁ : SameMeasure w₁ r₁ w₂ r₂)
      (hD₂ : ∀ j, D ≠ r₂ j) (h : IsTuple E w₁ r₁ κ D V) : IsTuple E w₂ r₂ κ D V := by
    obtain ⟨hSch, hs1, hs2, hs3⟩ := (main_5_1_i E hn w₁ r₁ h₁ κ D V h.D_ne h.pole).mp h.eq
    have hκ := impact_ne_zero (rate_facts h₁).1 h.eq.clears
    refine ⟨h.D_ne, hD₂, (main_5_1_i E hn' w₂ r₂ h₂ κ D V h.D_ne hD₂).mpr ⟨?_, ?_, hs2, hs3⟩⟩
    · exact schur_of_sameMeasure hκ h.D_ne (rate_facts h₁).2.1 (rate_facts h₂).2.1 hM₁ hSch
    · have e : SM w₁ r₁ D = SM w₂ r₂ D := hM₁.stieltjes D
      rw [← e]; exact hs1
  exact ⟨key hK hK' hr hr' hM hDr', key hK' hK hr' hr (fun ρ => (hM ρ).symm) hDr⟩

/-- **The coefficients, without a condition on `D`.** If no merged weight at a memory rate of either population is zero
(for instance, if all weights are positive), the two populations have the same equilibrium tuples. -/
theorem main_5_1_iii_reduced (E : Dealers) (hK : 0 < K) (hK' : 0 < K') {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ}
    (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) (hr' : ∀ j, r' j ∈ Ioo (0:ℝ) 1)
    (hw : ∀ i, CurrentMM.mergedWeight Finset.univ r w (r i) ≠ 0)
    (hw' : ∀ j, CurrentMM.mergedWeight Finset.univ r' w' (r' j) ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hS : ∀ z ∈ Icc (1:ℝ) (1+δ), SM w r z = SM w' r' z) (κ D V : ℝ) :
    IsTuple E w r κ D V ↔ IsTuple E w' r' κ D V := by
  have hM : SameMeasure w r w' r' := sameMeasure_of_stieltjes (fun i => (hr i).2) (fun j => (hr' j).2) hδ hS
  have key {n n' : ℕ} {w₁ r₁ : Fin n → ℝ} {w₂ r₂ : Fin n' → ℝ} (hM₁ : SameMeasure w₁ r₁ w₂ r₂)
      (hw₂ : ∀ j, CurrentMM.mergedWeight Finset.univ r₂ w₂ (r₂ j) ≠ 0) (hD : ∀ i, D ≠ r₁ i) : ∀ j, D ≠ r₂ j := by
    intro j hj
    have h1 := hw₂ j
    rw [← hM₁, CurrentMM.mergedWeight] at h1
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    exact hD i (hj.trans (Finset.mem_filter.mp hi).2.symm)
  constructor
  · intro h
    exact (main_5_1_iii E hK hK' hr hr' hδ hS κ D V h.pole (key hM hw' h.pole)).mp h
  · intro h
    exact (main_5_1_iii E hK hK' hr hr' hδ hS κ D V (key (fun ρ => (hM ρ).symm) hw h.pole) h.pole).mpr h

/-- Positive weights have positive merged weight at every rate, so `main_5_1_iii_reduced` applies to them. -/
theorem merged_ne_zero_of_pos {w r : Fin K → ℝ} (hw : ∀ i, 0 < w i) (i : Fin K) :
    CurrentMM.mergedWeight Finset.univ r w (r i) ≠ 0 := by
  unfold CurrentMM.mergedWeight
  exact (Finset.sum_pos (fun j _ => hw j) ⟨i, by simp⟩).ne'

/-- **Main Theorem 5.1(iii), the price process.** Take stationary economies of two populations whose `S_M` agree near
one, with the same equilibrium coefficients; `D` is not a memory rate of either.

1. If the same shocks drive both, the pricing error, the inventory and the total feedback flow coincide at every date,
   almost surely.
2. On any two probability spaces, the joint law of news, flow shocks, inventory and pricing errors over all dates is
   the same. The price `p_t = F_t + x_t` is a function of these processes and the initial fundamental. -/
theorem main_5_1_iii_process {E : Dealers} (hK : 0 < K) {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ}
    (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1)
    (hr' : ∀ j, r' j ∈ Ioo (0:ℝ) 1) {δ : ℝ} (hδ : 0 < δ) (hS : ∀ z ∈ Icc (1:ℝ) (1+δ), SM w r z = SM w' r' z)
    {κ D V : ℝ} (h : IsTuple E w r κ D V) (hDr' : ∀ j, D ≠ r' j)
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℤ m₀}
    {news ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    (he : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕 news ξ H x u) :
    (∀ {𝓕' : Filtration ℤ m₀} {H' x' : ℤ → Ω → ℝ} {u' : Fin K' → ℤ → Ω → ℝ},
      StationaryEconomy E w' r' κ (printedLoad κ D r') P 𝓕' news ξ H' x' u' →
        ∀ᵐ ω ∂P, ∀ t, x t ω = x' t ω ∧ H t ω = H' t ω ∧ ∑ i, u i t ω = ∑ j, u' j t ω) ∧
    (∀ {Ω' : Type*} {m₀' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓕' : Filtration ℤ m₀'}
      {news' ξ' H' x' : ℤ → Ω' → ℝ} {u' : Fin K' → ℤ → Ω' → ℝ},
      StationaryEconomy E w' r' κ (printedLoad κ D r') P' 𝓕' news' ξ' H' x' u' →
        P.map (fun ω t => (news t ω, ξ t ω, H t ω, x t ω)) =
          P'.map (fun ω t => (news' t ω, ξ' t ω, H' t ω, x' t ω))) := by
  have hM : SameMeasure w r w' r' := sameMeasure_of_stieltjes (fun i => (hr i).2) (fun j => (hr' j).2) hδ hS
  have hκ := impact_ne_zero (rate_facts hr).1 h.eq.clears
  have hs := ((main_5_1_i E hK w r hr κ D V h.D_ne h.pole).mp h.eq).2.1
  exact ⟨fun he' => price_process_invariant hM hκ h.D_ne h.pole hDr' (rate_facts hr).2.1
      (rate_facts hr').2.1 hs he he',
    fun he' => price_law_invariant hM hκ h.D_ne h.pole hDr' (rate_facts hr).2.1
      (rate_facts hr').2.1 hs he he'⟩

end Invariance

/-! ### Part (iv): small feedback -/

/-- The equilibrium near the benchmark and its expansions: one tuple `(κ, D, V)` with `(κ, D) ∈ U`, no other in `U`, and
errors of the printed first-order formulas at most `C ε²`. -/
def ExpandsIn (E : Dealers) (U : Set (ℝ × ℝ)) (C δ : ℝ) (w r : Fin K → ℝ) : Prop :=
  ∃ κ D V : ℝ, (κ, D) ∈ U ∧ IsTuple E w r κ D V ∧
    (∀ κ' D' V', (κ', D') ∈ U → IsTuple E w r κ' D' V' → κ' = κ ∧ D' = D ∧ V' = V) ∧
    |D-(1-kappaLow E*SM w r 1)| ≤ C*(feedbackNorm w r δ)^2 ∧
    |κ-(kappaLow E+(kappaLow E)^2*(E.ab+2*E.A*kappaLow E*E.sX^2)/Real.sqrt (Lambda0 E)*SM w r 1)| ≤
      C*(feedbackNorm w r δ)^2

/-- Feedback raises both impacts: `κ > κ_-`, `κ/D > κ_-`, and the second rises by more than the first. -/
def RaisesImpact (E : Dealers) (κ D : ℝ) : Prop :=
  kappaLow E < κ ∧ kappaLow E < κ/D ∧ κ-kappaLow E < κ/D-kappaLow E

/-- **Main Theorem 5.1(iv).** Let `Λ₀ > 0` and `δ > 0`. There are a neighbourhood `U` of `(κ_-, 1)` and a constant `C`,
which depend only on the dealer primitives and `δ`, such that, with `ε = sup_{|D-1| ≤ δ} (|S_M(D)| + |S_M'(D)|)`:

1. for nonnegative weights there is a threshold for `ε`, the same for every population, below which `U` holds exactly
   one equilibrium and the two printed expansions hold with errors at most `C ε²`;
2. for weights of any sign the same holds with a threshold that depends on the memory rates, which may repeat;
3. for every `c > 0` there is a threshold, the same for every population, below which `S_M(1) ≥ c ε > 0` implies that
   the equilibrium in `U` has higher `κ` and higher `κ/D` than the benchmark;
4. for nonnegative weights, not all zero, the same holds below one threshold, without the condition on `c`;
5. for given memory rates some `c > 0` has `S_M(1) ≥ c ε` for all nonnegative weights. -/
theorem main_5_1_iv (E : Dealers) (hΛ : 0 < Lambda0 E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (kappaLow E, (1:ℝ)) ∈ U ∧ ∃ C : ℝ, 0 < C ∧
      (∃ e₀ : ℝ, 0 < e₀ ∧ ∀ {K : ℕ} (w r : Fin K → ℝ), 0 < K → (∀ i, r i ∈ Ioo (0:ℝ) 1) → (∀ i, r i < 1-δ) →
        (∀ i, 0 ≤ w i) → feedbackNorm w r δ ≤ e₀ → ExpandsIn E U C δ w r) ∧
      (∀ {K : ℕ} (r : Fin K → ℝ), 0 < K → (∀ i, r i ∈ Ioo (0:ℝ) 1) → (∀ i, r i < 1-δ) → ∃ e₀ : ℝ, 0 < e₀ ∧
        ∀ w : Fin K → ℝ, feedbackNorm w r δ ≤ e₀ → ExpandsIn E U C δ w r) ∧
      (∀ c : ℝ, 0 < c → ∃ e₁ : ℝ, 0 < e₁ ∧ ∀ {K : ℕ} (w r : Fin K → ℝ), 0 < K → (∀ i, r i ∈ Ioo (0:ℝ) 1) →
        (∀ i, r i < 1-δ) → 0 < feedbackNorm w r δ → feedbackNorm w r δ ≤ e₁ → c*feedbackNorm w r δ ≤ SM w r 1 →
        ∀ κ D V, (κ, D) ∈ U → IsTuple E w r κ D V → RaisesImpact E κ D) ∧
      (∃ e₁ : ℝ, 0 < e₁ ∧ ∀ {K : ℕ} (w r : Fin K → ℝ), 0 < K → (∀ i, r i ∈ Ioo (0:ℝ) 1) → (∀ i, r i < 1-δ) →
        (∀ i, 0 ≤ w i) → (∃ i, 0 < w i) → feedbackNorm w r δ ≤ e₁ →
        ∀ κ D V, (κ, D) ∈ U → IsTuple E w r κ D V → RaisesImpact E κ D) ∧
      (∀ {K : ℕ} (r : Fin K → ℝ), (∀ i, r i ∈ Ioo (0:ℝ) 1) → (∀ i, r i < 1-δ) → ∃ c : ℝ, 0 < c ∧
        ∀ w : Fin K → ℝ, (∀ i, 0 ≤ w i) → c*feedbackNorm w r δ ≤ SM w r 1) := by
  obtain ⟨U, hU, hU0, M, hM, C, hC, e₀, he₀, hsol⟩ := small_feedback_solution E hΛ hδ
  have hk : 0 < kappaLow E := by
    rw [← kappaMinus_one]; exact (kappaMinus_spec ((lambda0_pos_iff E).mp hΛ)).1
  have hslope : 0 < impactSlope E := by
    have h1 := E.ab0; have h2 := E.A0; have h3 := E.X0; have h4 := Real.sqrt_pos.mpr hΛ
    unfold impactSlope
    have : 0 < E.ab+2*E.A*kappaLow E*E.sX^2 := by positivity
    positivity
  -- a tuple in `U` solves the two-equation system
  have hsolves {K : ℕ} {w r : Fin K → ℝ} (hK : 0 < K) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) {κ D V : ℝ}
      (h : IsTuple E w r κ D V) : Solves E w r κ D ∧ V = E.sF^2+κ^2*E.sX^2/D^2 := by
    obtain ⟨-, h1, h2, h3⟩ := (main_5_1_i E hK w r hr κ D V h.D_ne h.pole).mp h.eq
    exact ⟨⟨h1, by rw [h2, h3]⟩, h3⟩
  -- stability turns the solution into an equilibrium
  have hexp {K : ℕ} (w r : Fin K → ℝ) (hK : 0 < K) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) (hrδ : ∀ i, r i < 1-δ)
      (hε : feedbackNorm w r δ ≤ e₀) (hst : ∀ κ D, 0 < κ → κ ≤ M → |D-1| ≤ δ/2 → E.ab < D →
        D = 1-κ*∑ i, w i/(D-r i) → SchurStable κ D E.ab w r) : ExpandsIn E U C δ w r := by
    obtain ⟨κ, D, hUm, hs, hκ, hκM, hD1, hab, hDe, hke, -, huniq⟩ := hsol w r hrδ hε
    have hD0 : D ≠ 0 := (E.ab0.trans_lt hab).ne'
    have hDr : ∀ i, D ≠ r i := fun i h => by
      have := (abs_le.mp hD1).1; have := hrδ i; linarith
    refine ⟨κ, D, E.sF^2+κ^2*E.sX^2/D^2, hUm, ⟨hD0, hDr, ?_⟩, fun κ' D' V' hU' h' => ?_, hDe, hke⟩
    · exact equilibrium_of_system hr hD0 hDr (hst κ D hκ hκM hD1 hab hs.1) ⟨hs.1, hs.2, rfl⟩
    · obtain ⟨h1, h2⟩ := hsolves hK hr h'
      obtain ⟨rfl, rfl⟩ := huniq κ' D' hU' h1
      exact ⟨rfl, rfl, h2⟩
  have hraise {κ D : ℝ} (h1 : kappaLow E < κ) (hD0 : 0 < D) (hD1 : D < 1) : RaisesImpact E κ D := by
    have h2 : κ < κ/D := by rw [lt_div_iff₀ hD0]; nlinarith
    exact ⟨h1, h1.trans h2, by linarith⟩
  refine ⟨U, hU, hU0, C, hC, ⟨min e₀ (δ/(2*M)), lt_min he₀ (by positivity), ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro K w r hK hr hrδ hw hε
    refine hexp w r hK hr hrδ (hε.trans (min_le_left _ _)) fun κ D hκ hκM hD1 hab hs => ?_
    refine schur_small_nonneg hδ hM hw (fun i => (hr i).1.le) hrδ hκ hκM hD1 hab hs ?_
    have h1 := hε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  · intro K r hK hr hrδ
    obtain ⟨e₁, he₁, hst⟩ := schur_small_signed r hδ hM (fun i => (hr i).1.le) hrδ
    refine ⟨min e₀ e₁, lt_min he₀ he₁, fun w hε => ?_⟩
    exact hexp w r hK hr hrδ (hε.trans (min_le_left _ _)) fun κ D hκ hκM hD1 hab hs =>
      hst w κ D hκ hκM hD1 hab hs (hε.trans (min_le_right _ _))
  · intro c hc
    let a := min (kappaLow E) (impactSlope E)
    have ha : 0 < a := lt_min hk hslope
    refine ⟨min e₀ (a*c/(2*C)), lt_min he₀ (by positivity), ?_⟩
    intro K w r hK hr hrδ hpos hε hcS κ D V hUm ht
    obtain ⟨κ₁, D₁, -, -, -, -, -, hab, hDe, hke, -, huniq⟩ := hsol w r hrδ (hε.trans (min_le_left _ _))
    obtain ⟨rfl, rfl⟩ := huniq κ D hUm (hsolves hK hr ht).1
    have h1 := hε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : C*(feedbackNorm w r δ)^2 < a*SM w r 1 := by
      have e1 := mul_le_mul_of_nonneg_left hcS ha.le
      have e2 := mul_le_mul_of_nonneg_right h1 hpos.le
      have e3 : 0 < a*c*feedbackNorm w r δ := by positivity
      nlinarith
    have hS0 : 0 < SM w r 1 := lt_of_lt_of_le (by positivity) hcS
    have h3 : a*SM w r 1 ≤ kappaLow E*SM w r 1 := mul_le_mul_of_nonneg_right (min_le_left _ _) hS0.le
    have h4 : a*SM w r 1 ≤ impactSlope E*SM w r 1 := mul_le_mul_of_nonneg_right (min_le_right _ _) hS0.le
    exact hraise (by have := (abs_le.mp hke).1; linarith) (E.ab0.trans_lt hab)
      (by have := (abs_le.mp hDe).2; linarith)
  · let a := min (kappaLow E) (impactSlope E)
    have ha : 0 < a := lt_min hk hslope
    refine ⟨min e₀ (a/(2*C)), lt_min he₀ (by positivity), ?_⟩
    rintro K w r hK hr hrδ hw ⟨i₀, hi₀⟩ hε κ D V hUm ht
    obtain ⟨κ₁, D₁, -, -, -, -, -, hab, -, -, hnn, huniq⟩ := hsol w r hrδ (hε.trans (min_le_left _ _))
    obtain ⟨rfl, rfl⟩ := huniq κ D hUm (hsolves hK hr ht).1
    obtain ⟨hDe, hke⟩ := hnn hw
    have hS0 : 0 < SM w r 1 := by
      refine Finset.sum_pos' (fun i _ => div_nonneg (hw i) (by linarith [(hr i).2])) ⟨i₀, Finset.mem_univ _, ?_⟩
      exact div_pos hi₀ (by linarith [(hr i₀).2])
    have h1 := hε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : C*(SM w r 1*feedbackNorm w r δ) < a*SM w r 1 := by
      have e1 := mul_le_mul_of_nonneg_right h1 hS0.le
      have e3 : 0 < a*SM w r 1 := by positivity
      nlinarith
    have h3 : a*SM w r 1 ≤ kappaLow E*SM w r 1 := mul_le_mul_of_nonneg_right (min_le_left _ _) hS0.le
    have h4 : a*SM w r 1 ≤ impactSlope E*SM w r 1 := mul_le_mul_of_nonneg_right (min_le_right _ _) hS0.le
    exact hraise (by have := (abs_le.mp hke).1; linarith) (E.ab0.trans_lt hab)
      (by have := (abs_le.mp hDe).2; linarith)
  · intro K r hr hrδ
    exact norm_le_mass r hδ (fun i => (hr i).1.le) hrδ

/-- The printed `o(ε)`: an error of at most `C ε²` is at most `η ε` once `ε ≤ η/C`, for every `η > 0`. -/
theorem error_is_little_o {C ε η err : ℝ} (hC : 0 < C) (hε : 0 ≤ ε) (h : err ≤ C*ε^2) (hη : ε ≤ η/C) : err ≤ η*ε := by
  rw [le_div_iff₀ hC] at hη
  nlinarith [mul_le_mul_of_nonneg_right hη hε]

/-! ### Online Supplement Theorem S3.1 -/

/-- **Theorem S3.1(i).** The price law is an equilibrium exactly when the dynamics are stable and the system holds, and
an unexpected unit of flow moves the price by `κ/D`. -/
theorem supp_S3_1_i (E : Dealers) (hK : 0 < K) (w r : Fin K → ℝ) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) (κ D V : ℝ)
    (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i) :
    (IsEquilibrium E w r κ (printedLoad κ D r) V ↔ SchurStable κ D E.ab w r ∧ PrintedSystem E w r κ D V) ∧
      (IsEquilibrium E w r κ (printedLoad κ D r) V → ∀ X, IsNextPrice E.ab κ w r (printedLoad κ D r) X →
        ∀ H v ξ, X H v (ξ+1)-X H v ξ = κ/D) := by
  refine ⟨main_5_1_i E hK w r hr κ D V hD0 hDr, fun h X hX H v ξ => ?_⟩
  have := impact_step hD0 ((main_5_1_i E hK w r hr κ D V hD0 hDr).mp h).2.1 hX H v ξ 1
  rwa [mul_one] at this

/-- **Theorem S3.1(ii).** Without feedback: `D = 1`; the benchmark equation; existence if and only if `Λ₀ ≥ 0`; and for
`Λ₀ > 0` exactly the two equilibria `κ_±`. The law `x_t = ā x_{t-1} + κ Y_t` is `main_5_1_ii_path` and the size of `κ_-`
is `main_5_1_ii_approx`. -/
theorem supp_S3_1_ii (E : Dealers) (r : Fin K → ℝ) (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) :
    (∀ κ D V, 0 < K → IsTuple E (fun _ => 0) r κ D V → D = 1 ∧ κ*(1-E.ab) = E.A*(E.sF^2+κ^2*E.sX^2)) ∧
      ((∃ κ β V, IsEquilibrium E (fun _ => 0) r κ β V) ↔ 0 ≤ Lambda0 E) ∧
      (0 < Lambda0 E → kappaLow E < kappaHigh E ∧ ∀ κ,
        (∃ β V, IsEquilibrium E (fun _ => 0) r κ β V) ↔ κ = kappaLow E ∨ κ = kappaHigh E) := by
  obtain ⟨h1, h2⟩ := main_5_1_ii_roots E r hr
  refine ⟨fun κ D V hK h => ⟨main_5_1_ii_D E hK r hr h, ((main_5_1_ii E r hr κ _ V).mp h.eq).1⟩, h1, fun h => ?_⟩
  obtain ⟨-, h3, h4⟩ := h2 h
  refine ⟨h3, fun κ => ⟨fun ⟨β, V, h5⟩ => ((h4 κ β V).mp h5).1, fun h5 => ⟨_, _, (h4 κ _ _).mpr ⟨h5, rfl, rfl⟩⟩⟩⟩

/-- **Theorem S3.1(iii).** Populations with the same merged measure have the same equilibrium coefficients. The price
process is `main_5_1_iii_process`; that `S_M` and `M` carry the same information is `main_5_1_iii_measure`. -/
theorem supp_S3_1_iii (E : Dealers) {K' : ℕ} (hK : 0 < K) (hK' : 0 < K') {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ}
    (hr : ∀ i, r i ∈ Ioo (0:ℝ) 1) (hr' : ∀ j, r' j ∈ Ioo (0:ℝ) 1) (hM : SameMeasure w r w' r') (κ D V : ℝ)
    (hDr : ∀ i, D ≠ r i) (hDr' : ∀ j, D ≠ r' j) : IsTuple E w r κ D V ↔ IsTuple E w' r' κ D V :=
  main_5_1_iii E hK hK' hr hr' one_pos (fun z _ => hM.stieltjes z) κ D V hDr hDr'

/-- **Theorem S3.1(iv).** For small feedback there is one equilibrium near `(κ_-, 1)` with the printed expansions (the
threshold is common to all populations with nonnegative weights, and depends on the memory rates for weights of both
signs), and feedback with nonnegative weights, not all zero, raises `κ` and raises `κ/D` by more. -/
theorem supp_S3_1_iv (E : Dealers) (hΛ : 0 < Lambda0 E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (kappaLow E, (1:ℝ)) ∈ U ∧ ∃ C : ℝ, 0 < C ∧
      (∃ e₀ : ℝ, 0 < e₀ ∧ ∀ {K : ℕ} (w r : Fin K → ℝ), 0 < K → (∀ i, r i ∈ Ioo (0:ℝ) 1) → (∀ i, r i < 1-δ) →
        (∀ i, 0 ≤ w i) → feedbackNorm w r δ ≤ e₀ → ExpandsIn E U C δ w r ∧ ((∃ i, 0 < w i) →
          ∀ κ D V, (κ, D) ∈ U → IsTuple E w r κ D V → RaisesImpact E κ D)) ∧
      (∀ {K : ℕ} (r : Fin K → ℝ), 0 < K → (∀ i, r i ∈ Ioo (0:ℝ) 1) → (∀ i, r i < 1-δ) → ∃ e₀ : ℝ, 0 < e₀ ∧
        ∀ w : Fin K → ℝ, feedbackNorm w r δ ≤ e₀ → ExpandsIn E U C δ w r) := by
  obtain ⟨U, hU, hU0, C, hC, ⟨e₀, he₀, h1⟩, h2, -, ⟨e₁, he₁, h4⟩, -⟩ := main_5_1_iv E hΛ hδ
  refine ⟨U, hU, hU0, C, hC, ⟨min e₀ e₁, lt_min he₀ he₁, fun w r hK hr hrδ hw hε => ?_⟩, h2⟩
  exact ⟨h1 w r hK hr hrδ hw (hε.trans (min_le_left _ _)), fun hp =>
    h4 w r hK hr hrδ hw hp (hε.trans (min_le_right _ _))⟩

/-! ### Link to the processes of Revision 82 -/

/-- A stationary economy with the printed law is a `StationaryPath` of Revision 82, so the laws of the records proved
there, and the results of Revisions 84, 85 and 88 that start from it, apply to the equilibria defined here. -/
theorem StationaryEconomy.toStationaryPath {Ω : Type*} {m₀ : MeasurableSpace Ω} {E : Dealers} {w r : Fin K → ℝ}
    {κ D : ℝ} (hs : D = 1-κ*SM w r D) {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℤ m₀} {news ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    (h : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕 news ξ H x u) :
    Paper1Revision82.StationaryPath P Finset.univ w r E.ab κ D ξ H x u := by
  have hL : ∀ t, MemLp (fun ω => lawPrice κ (printedLoad κ D r) (H t ω) (fun i => u i (t+1) ω)) 2 P := fun t =>
    ((h.sqH t).const_mul (-κ)).add (memLp_finsetSum _ fun i _ => (h.squ i (t+1)).const_mul _)
  have hxL : ∀ t, MemLp (x t) 2 P := fun t => (hL t).ae_eq ((h.price t).mono fun ω hω => hω.symm)
  refine ⟨h.sqH, hxL, fun i _ t => h.squ i t, fun t => ?_, fun t => ?_, fun i _ t => ?_, ?_⟩
  · filter_upwards [h.inventory t] with ω hω
    rw [hω]; simp only [nextInventory, customerFlow]; ring
  · filter_upwards [h.price t, h.flow t] with ω h1 h2
    rw [h2] at h1
    unfold lawPrice nextTrades at h1
    have e : ∑ i, printedLoad κ D r i*(r i*u i t ω+w i*x t ω) =
        ∑ i, κ/(D-r i)*r i*u i t ω + (κ*SM w r D)*x t ω := by
      unfold SM
      rw [← printedLoad_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold printedLoad; ring
    rw [e, show κ*SM w r D = 1-D by linarith] at h1
    linarith
  · filter_upwards [h.flow t] with ω hω
    exact congrFun hω i
  · refine ⟨∫ ω, (x 0 ω)^2 ∂P + ∑ i, ∫ ω, (u i 1 ω)^2 ∂P, fun t => ?_, fun i _ t => ?_⟩
    · have e1 := h.moment_const (fun p => p.2.2.2.1^2) (by fun_prop) t
      simp only [record] at e1
      rw [e1]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _)
    · have e1 := h.moment_const (fun p => p.2.2.2.2 i^2) (by fun_prop) (t-1)
      simp only [record, sub_add_cancel, zero_add] at e1
      rw [e1]
      refine le_trans (Finset.single_le_sum (f := fun i => ∫ ω, (u i 1 ω)^2 ∂P)
        (fun j _ => integral_nonneg fun ω => sq_nonneg _) (Finset.mem_univ i))
        (le_add_of_nonneg_left (integral_nonneg fun ω => sq_nonneg _))

end Paper1Revision89
