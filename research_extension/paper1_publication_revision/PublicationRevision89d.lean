import PublicationRevision89c

/-!
# Paper 1, Revision 89d: existence, uniqueness and invariance of the stationary economy

Second half of the process part of Main Theorem 5.1 (see Revision 89c for the definitions).

* `economy_exists`: under Schur stability a stationary economy exists on every probability space with the shocks.
* `economy_unique`, `economy_response`: given the shocks there is one such economy, and every linear function of its
  state is the sum of its responses to current and past flow shocks.
* `price_process_invariant`, `price_law_invariant`: the pricing error, the inventory and the total feedback flow depend
  on the population only through its merged measure, path by path and in law.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision89

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {K : ℕ}

/-- The law of the whole path of shocks. -/
theorem Shocks.path_law {E : Dealers} {P : Measure Ω} [IsProbabilityMeasure P] {news ξ : ℤ → Ω → ℝ}
    (h : Shocks E P news ξ) : P.map (shockPath news ξ) = Measure.infinitePi (fun _ : ℤ => shockLaw E) := by
  have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map₀ (P := P) (X := fun t ω => (news t ω, ξ t ω))
    (measurable_pi_iff.mpr h.meas).aemeasurable).mp h.indep
  simp only [h.law] at h1
  exact h1

theorem Shocks.shift {E : Dealers} {P : Measure Ω} {news ξ : ℤ → Ω → ℝ} (h : Shocks E P news ξ) (s : ℤ) :
    Shocks E P (fun t => news (t+s)) (fun t => ξ (t+s)) :=
  ⟨fun t => h.meas (t+s), fun t => h.law (t+s), h.indep.precomp (g := fun t : ℤ => t+s) (add_left_injective s)⟩

theorem shockPath_measurable {E : Dealers} {P : Measure Ω} {news ξ : ℤ → Ω → ℝ} (h : Shocks E P news ξ) :
    Measurable (shockPath news ξ) := measurable_pi_iff.mpr h.meas

theorem conv_measurable (c : ℕ → ℝ) (t : ℤ) : Measurable (fun y : ℤ → ℝ × ℝ => conv c y t) :=
  conv_known c (fun y => y) t fun s _ => measurable_pi_apply s

/-- The state of the economy as a function of the path of shocks: the sum of the responses. -/
noncomputable def stateOf (κ D ab : ℝ) (w r : Fin K → ℝ) (y : ℤ → ℝ × ℝ) (t : ℤ) : Option (Fin K) → ℝ :=
  fun i => conv (fun n => response κ D ab w r n i) y t

theorem stateOf_hasSum {E : Dealers} {κ D ab : ℝ} {w r : Fin K → ℝ} (hS : SchurStable κ D ab w r)
    {P : Measure Ω} [IsProbabilityMeasure P] {news ξ : ℤ → Ω → ℝ} (h : Shocks E P news ξ) :
    ∀ᵐ ω ∂P, ∀ t : ℤ, HasSum (fun n : ℕ => ξ (t-(n:ℤ)) ω • response κ D ab w r n)
      (stateOf κ D ab w r (shockPath news ξ ω) t) := by
  rw [ae_all_iff]
  intro t
  have h1 : ∀ᵐ ω ∂P, ∀ i : Option (Fin K), HasSum (fun n : ℕ => response κ D ab w r n i*ξ (t-(n:ℤ)) ω)
      (stateOf κ D ab w r (shockPath news ξ ω) t i) :=
    ae_all_iff.mpr fun i => (conv_hasSum h (response_summable hS i) t).1
  filter_upwards [h1] with ω hω
  rw [Pi.hasSum]
  intro i
  simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using hω i

/-- The constructed state satisfies the recursion of the economy. -/
theorem stateOf_next {E : Dealers} {κ D ab : ℝ} {w r : Fin K → ℝ} (hS : SchurStable κ D ab w r)
    {P : Measure Ω} [IsProbabilityMeasure P] {news ξ : ℤ → Ω → ℝ} (h : Shocks E P news ξ) :
    ∀ᵐ ω ∂P, ∀ t : ℤ, stateOf κ D ab w r (shockPath news ξ ω) (t+1) =
      stateR κ D ab w r (stateOf κ D ab w r (shockPath news ξ ω) t) + ξ (t+1) ω • shockR κ D w := by
  filter_upwards [stateOf_hasSum hS h] with ω hω t
  have hc : Continuous (stateR κ D ab w r) := (stateR κ D ab w r).continuous_of_finiteDimensional
  have h1 : HasSum (fun n : ℕ => ξ (t-(n:ℤ)) ω • response κ D ab w r (n+1))
      (stateR κ D ab w r (stateOf κ D ab w r (shockPath news ξ ω) t)) := by
    have h2 := (hω t).map (stateR κ D ab w r) hc
    refine h2.congr_fun fun n => ?_
    simp only [Function.comp, map_smul]
    unfold response
    rw [Function.iterate_succ_apply']
  have h3 := (hasSum_nat_add_iff' 1).mpr (hω (t+1))
  have h4 : HasSum (fun n : ℕ => ξ (t-(n:ℤ)) ω • response κ D ab w r (n+1))
      (stateOf κ D ab w r (shockPath news ξ ω) (t+1) -
        ∑ i ∈ Finset.range 1, ξ (t+1-(i:ℤ)) ω • response κ D ab w r i) := by
    refine h3.congr_fun fun n => ?_
    rw [show t+1-((n+1 : ℕ):ℤ) = t-(n:ℤ) by push_cast; ring]
  have h5 := h4.unique h1
  rw [← h5]
  simp [response]

/-- **Existence.** If `D = 1 - κ S_M(D)` and the dynamics are Schur stable, every probability space with the shocks
carries a stationary economy with the printed law; the dealers know the past and current shocks, and the state is the
sum of its responses to them. Weights may have any sign. -/
theorem economy_exists {E : Dealers} {w r : Fin K → ℝ} {κ D : ℝ} (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i)
    (hroot : D = 1-κ*∑ i, w i/(D-r i)) (hS : SchurStable κ D E.ab w r) (P : Measure Ω) [IsProbabilityMeasure P]
    {news ξ : ℤ → Ω → ℝ} (h : Shocks E P news ξ) :
    ∃ (𝓕 : Filtration ℤ m₀) (H x : ℤ → Ω → ℝ) (u : Fin K → ℤ → Ω → ℝ),
      StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕 news ξ H x u ∧
        ∀ t ω, StationaryEconomy.state H u t ω = stateOf κ D E.ab w r (shockPath news ξ ω) t := by
  let Z : ℤ → Ω → Option (Fin K) → ℝ := fun t ω => stateOf κ D E.ab w r (shockPath news ξ ω) t
  let 𝓕 : Filtration ℤ m₀ := Filtration.natural (fun t ω => (news t ω, ξ t ω)) fun t => (h.meas t).stronglyMeasurable
  have hknown : ∀ t, ∀ s ≤ t, Measurable[𝓕 t] (fun ω => shockPath news ξ ω s) := fun t s hst =>
    ((Filtration.stronglyAdapted_natural fun t => (h.meas t).stronglyMeasurable) s).measurable.mono (𝓕.mono hst) le_rfl
  have hZk : ∀ t i, Measurable[𝓕 t] (fun ω => Z t ω i) := fun t i => conv_known _ _ t (hknown t)
  have hZL : ∀ t i, MemLp (fun ω => Z t ω i) 2 P := fun t i => (conv_hasSum h (response_summable hS i) t).2
  have hstep := stateOf_next hS h
  let H : ℤ → Ω → ℝ := fun t ω => Z t ω none
  let u : Fin K → ℤ → Ω → ℝ := fun j t ω => Z (t-1) ω (some j)
  let x : ℤ → Ω → ℝ := fun t ω => statePrice κ D r (Z t ω)
  have hu : ∀ t ω, (fun i => u i (t+1) ω) = fun i => Z t ω (some i) := fun t ω => by
    funext i; simp only [u, add_sub_cancel_right]
  have hxk : ∀ t, Measurable[𝓕 t] (x t) := fun t => by
    have h1 : ∀ i : Fin K, Measurable[𝓕 t] (fun ω => printedLoad κ D r i*Z t ω (some i)) := fun i =>
      (hZk t (some i)).const_mul _
    exact ((hZk t none).const_mul (-κ)).add (Finset.measurable_sum _ fun i _ => h1 i)
  refine ⟨𝓕, H, x, u, ?_, fun t ω => by
    funext i
    cases i with
    | none => rfl
    | some j => exact congrFun (hu t ω) j⟩
  refine ⟨h, fun t => ?_, fun t => hknown t t le_rfl, fun t => hZk t none, hxk, fun i t => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_, fun t => hZL t none, fun i t => hZL (t-1) (some i), fun s => ?_⟩
  · exact h.indep.indep_comap_natural_of_lt (fun t => (h.meas t).stronglyMeasurable) (lt_add_one t)
  · have := hZk t (some i)
    simpa only [u, add_sub_cancel_right] using this
  · filter_upwards [hstep] with ω hω
    have h1 := congrFun (hω t) none
    rw [hu]
    change Z (t+1) ω none = _
    rw [show Z (t+1) ω none = _ from h1]
    simp [nextInventory, customerFlow, stateR, shockR, H, Z]; ring
  · filter_upwards [hstep] with ω hω
    have h1 := hω (t-1)
    rw [sub_add_cancel] at h1
    have hx : x t ω = priceMean κ D E.ab r (Z (t-1) ω) + κ/D*ξ t ω := by
      simp only [x]
      rw [show Z t ω = _ from h1, statePrice_step hD0 hDr hroot]
    rw [hu]
    funext i
    rw [show Z t ω (some i) = _ from congrFun h1 (some i)]
    simp only [nextTrades]
    rw [hx]
    simp [stateR, shockR, u, Z]; ring
  · refine ae_of_all _ fun ω => ?_
    rw [hu]
    rfl
  · let Ψ : (ℤ → ℝ × ℝ) → ℤ → ℝ × ℝ × ℝ × ℝ × (Fin K → ℝ) := fun y t =>
      ((y t).1, (y t).2, stateOf κ D E.ab w r y t none, statePrice κ D r (stateOf κ D E.ab w r y t),
        fun j => stateOf κ D E.ab w r y t (some j))
    have hΨ : Measurable Ψ := by
      refine measurable_pi_iff.mpr fun t => ?_
      have h1 : ∀ i, Measurable (fun y => stateOf κ D E.ab w r y t i) := fun i => conv_measurable _ t
      have h2 : Measurable (fun y => statePrice κ D r (stateOf κ D E.ab w r y t)) := by
        unfold statePrice lawPrice
        exact ((h1 none).const_mul _).add (Finset.measurable_sum _ fun i _ => (h1 (some i)).const_mul _)
      have h0 : Measurable (fun y : ℤ → ℝ × ℝ => y t) := measurable_pi_apply t
      exact h0.fst.prodMk (h0.snd.prodMk ((h1 none).prodMk (h2.prodMk (measurable_pi_iff.mpr fun j => h1 (some j)))))
    have hrec : ∀ (s : ℤ), (fun ω t => record news ξ H x u ω (t+s)) =
        Ψ ∘ shockPath (fun t => news (t+s)) (fun t => ξ (t+s)) := fun s => by
      funext ω t
      have h1 : stateOf κ D E.ab w r (shockPath (fun t => news (t+s)) (fun t => ξ (t+s)) ω) t = Z (t+s) ω := by
        funext i
        exact conv_shift _ (shockPath news ξ ω) s t
      simp only [record, Function.comp, Ψ, h1, hu, x, H]
      rfl
    have hrec0 := hrec 0
    simp only [add_zero] at hrec0
    change _ = P.map (fun ω t => record news ξ H x u ω t)
    rw [hrec s, hrec0, ← Measure.map_map hΨ (shockPath_measurable (h.shift s)), ← Measure.map_map hΨ
      (shockPath_measurable h), (h.shift s).path_law, h.path_law]

/-- **Uniqueness.** Two stationary economies with the same law driven by the same shocks have the same state at every
date, almost surely, whatever the dealers' information. -/
theorem economy_unique {E : Dealers} {w r : Fin K → ℝ} {κ D : ℝ} (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i)
    (hroot : D = 1-κ*∑ i, w i/(D-r i)) (hS : SchurStable κ D E.ab w r) {P : Measure Ω} [IsProbabilityMeasure P]
    {news ξ : ℤ → Ω → ℝ} {𝓕 𝓕' : Filtration ℤ m₀} {H x H' x' : ℤ → Ω → ℝ} {u u' : Fin K → ℤ → Ω → ℝ}
    (h : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕 news ξ H x u)
    (h' : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕' news ξ H' x' u') (t : ℤ) :
    StationaryEconomy.state H u t =ᵐ[P] StationaryEconomy.state H' u' t := by
  let d : ℤ → Ω → Option (Fin K) → ℝ := fun t ω =>
    StationaryEconomy.state H u t ω - StationaryEconomy.state H' u' t ω
  obtain ⟨q, hq0, hq1, hev⟩ := hS.decay
  have hd1 : ∀ᵐ ω ∂P, ∀ t, d (t+1) ω = stateR κ D E.ab w r (d t ω) := ae_all_iff.mpr fun t => by
    filter_upwards [h.state_next hD0 hDr hroot t, h'.state_next hD0 hDr hroot t] with ω h1 h2
    simp only [d]
    rw [h1, h2, map_sub]; abel
  have hdn : ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℤ), d (t+n) ω = (stateR κ D E.ab w r)^[n] (d t ω) := by
    filter_upwards [hd1] with ω hω n
    induction n with
    | zero => simp
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', ← ih t, ← hω, Nat.cast_succ, add_assoc]
  have hdL : ∀ t i, MemLp (fun ω => d t ω i) 2 P := fun t i => (h.state_memLp t i).sub (h'.state_memLp t i)
  -- second moments of both states do not depend on the date
  let V : ℤ → ℝ := fun t => ∑ i, ∫ ω, (d t ω i)^2 ∂P
  have hmom {𝓕₁ : Filtration ℤ m₀} {H₁ x₁ : ℤ → Ω → ℝ} {u₁ : Fin K → ℤ → Ω → ℝ}
      (h₁ : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕₁ news ξ H₁ x₁ u₁) (t : ℤ) (i : Option (Fin K)) :
      ∫ ω, (StationaryEconomy.state H₁ u₁ t ω i)^2 ∂P = ∫ ω, (StationaryEconomy.state H₁ u₁ 0 ω i)^2 ∂P := by
    cases i with
    | none => exact h₁.moment_const (fun p => p.2.2.1^2) (by fun_prop) t
    | some j => exact h₁.moment_const (fun p => p.2.2.2.2 j^2) (by fun_prop) t
  let M : ℝ := ∑ i, (2*∫ ω, (StationaryEconomy.state H u 0 ω i)^2 ∂P +
    2*∫ ω, (StationaryEconomy.state H' u' 0 ω i)^2 ∂P)
  have hVM : ∀ t, V t ≤ M := fun t => by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hmom h t i, ← hmom h' t i, ← integral_const_mul, ← integral_const_mul, ← integral_add
      ((h.state_memLp t i).integrable_sq.const_mul 2) ((h'.state_memLp t i).integrable_sq.const_mul 2)]
    refine integral_mono (hdL t i).integrable_sq (((h.state_memLp t i).integrable_sq.const_mul 2).add
      ((h'.state_memLp t i).integrable_sq.const_mul 2)) fun ω => ?_
    simp only [d, Pi.sub_apply]
    nlinarith [sq_nonneg (StationaryEconomy.state H u t ω i + StationaryEconomy.state H' u' t ω i)]
  have hzero : ∀ i, ∫ ω, (d t ω i)^2 ∂P = 0 := fun i => by
    refine le_antisymm ?_ (integral_nonneg fun ω => sq_nonneg _)
    have hb : ∀ᶠ n : ℕ in atTop, ∫ ω, (d t ω i)^2 ∂P ≤ (q^n)^2*M := by
      filter_upwards [hev] with n hn
      have hp : ∀ᵐ ω ∂P, (d t ω i)^2 ≤ (q^n)^2*∑ j, (d (t-n) ω j)^2 := by
        filter_upwards [hdn] with ω hω
        have h1 := hω n (t-n)
        rw [sub_add_cancel] at h1
        have h2 : ‖d (t-n) ω‖^2 ≤ ∑ j, (d (t-n) ω j)^2 := by
          obtain ⟨j, hj⟩ := (Finite.exists_max fun j => ‖d (t-n) ω j‖)
          have h3 : ‖d (t-n) ω‖ ≤ ‖d (t-n) ω j‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hj
          calc ‖d (t-n) ω‖^2 ≤ ‖d (t-n) ω j‖^2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
            _ = (d (t-n) ω j)^2 := by rw [Real.norm_eq_abs, sq_abs]
            _ ≤ _ := Finset.single_le_sum (f := fun j => (d (t-n) ω j)^2) (fun j _ => sq_nonneg _)
                (Finset.mem_univ j)
        have h4 : |d t ω i| ≤ q^n*‖d (t-n) ω‖ := by
          rw [← Real.norm_eq_abs]
          refine (norm_le_pi_norm (d t ω) i).trans ?_
          rw [h1]; exact hn _
        calc (d t ω i)^2 = |d t ω i|^2 := (sq_abs _).symm
          _ ≤ (q^n*‖d (t-n) ω‖)^2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
          _ = (q^n)^2*‖d (t-n) ω‖^2 := mul_pow _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      have hi : Integrable (fun ω => ∑ j, (d (t-n) ω j)^2) P :=
        integrable_finsetSum _ fun j _ => (hdL (t-n) j).integrable_sq
      calc ∫ ω, (d t ω i)^2 ∂P ≤ ∫ ω, (q^n)^2*∑ j, (d (t-n) ω j)^2 ∂P :=
            integral_mono_ae (hdL t i).integrable_sq (hi.const_mul _) hp
        _ = (q^n)^2*V (t-n) := by
            rw [integral_const_mul, integral_finsetSum _ fun j _ => (hdL (t-n) j).integrable_sq]
        _ ≤ (q^n)^2*M := mul_le_mul_of_nonneg_left (hVM _) (sq_nonneg _)
    have hlim : Tendsto (fun n : ℕ => (q^n)^2*M) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).pow 2).mul_const M
    exact ge_of_tendsto hlim hb
  have hae : ∀ᵐ ω ∂P, ∀ i, d t ω i = 0 := ae_all_iff.mpr fun i => by
    have h1 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) (hdL t i).integrable_sq).mp (hzero i)
    filter_upwards [h1] with ω hω
    exact pow_eq_zero_iff (two_ne_zero) |>.mp hω
  filter_upwards [hae] with ω hω
  exact sub_eq_zero.mp (funext hω)

/-- **The economy is the sum of its responses to flow shocks.** Every linear function `L` of the state at date `t` is
`∑_n L(Tⁿ b) ξ_{t-n}`, almost surely, for all dates at once. -/
theorem economy_response {E : Dealers} {w r : Fin K → ℝ} {κ D : ℝ} (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i)
    (hroot : D = 1-κ*∑ i, w i/(D-r i)) (hS : SchurStable κ D E.ab w r) {P : Measure Ω} [IsProbabilityMeasure P]
    {news ξ : ℤ → Ω → ℝ} {𝓕 : Filtration ℤ m₀} {H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    (h : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕 news ξ H x u) (L : (Option (Fin K) → ℝ) →ₗ[ℝ] ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℤ, HasSum (fun n : ℕ => L (response κ D E.ab w r n)*ξ (t-(n:ℤ)) ω)
        (L (StationaryEconomy.state H u t ω)) ∧
      L (StationaryEconomy.state H u t ω) = conv (fun n => L (response κ D E.ab w r n)) (shockPath news ξ ω) t := by
  obtain ⟨𝓕', H', x', u', h', hst⟩ := economy_exists hD0 hDr hroot hS P h.shocks
  -- every stationary economy equals the constructed state
  have hstate : ∀ᵐ ω ∂P, ∀ t : ℤ, HasSum (fun n : ℕ => ξ (t-(n:ℤ)) ω • response κ D E.ab w r n)
      (StationaryEconomy.state H u t ω) := by
    filter_upwards [ae_all_iff.mpr fun t => economy_unique hD0 hDr hroot hS h h' t, stateOf_hasSum hS h.shocks]
      with ω h1 h2 t
    rw [h1 t, hst]
    exact h2 t
  have hc : Continuous L := L.continuous_of_finiteDimensional
  filter_upwards [hstate] with ω hω t
  have h1 : HasSum (fun n : ℕ => L (response κ D E.ab w r n)*ξ (t-(n:ℤ)) ω)
      (L (StationaryEconomy.state H u t ω)) := by
    refine ((hω t).map L hc).congr_fun fun n => ?_
    simp [mul_comm]
  exact ⟨h1, (HasSum.conv_eq (y := shockPath news ξ ω) h1).symm⟩

/-! ### Invariance in the merged measure -/

section Invariance

variable {K' : ℕ}

/-- The path of news, flow shocks, inventory and pricing errors that two populations with the same merged measure
share, as one function of the path of shocks. -/
noncomputable def publicPath (κ D ab : ℝ) (w r : Fin K → ℝ) (y : ℤ → ℝ × ℝ) (t : ℤ) : ℝ × ℝ × ℝ × ℝ :=
  ((y t).1, (y t).2, conv (fun n => response κ D ab w r n none) y t,
    conv (fun n => statePrice κ D r (response κ D ab w r n)) y t)

theorem publicPath_measurable (κ D ab : ℝ) (w r : Fin K → ℝ) : Measurable (publicPath κ D ab w r) := by
  refine measurable_pi_iff.mpr fun t => ?_
  have h0 : Measurable (fun y : ℤ → ℝ × ℝ => y t) := measurable_pi_apply t
  exact h0.fst.prodMk (h0.snd.prodMk ((conv_measurable _ t).prodMk (conv_measurable _ t)))

theorem publicPath_invariant {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} (hM : SameMeasure w r w' r') (κ D ab : ℝ) :
    publicPath κ D ab w r = publicPath κ D ab w' r' := by
  funext y t
  unfold publicPath
  have h1 : (fun n => response κ D ab w r n none) = fun n => response κ D ab w' r' n none :=
    funext fun n => (response_alike κ D ab hM n).inventory
  have h2 : (fun n => statePrice κ D r (response κ D ab w r n)) =
      fun n => statePrice κ D r' (response κ D ab w' r' n) :=
    funext fun n => (response_alike κ D ab hM n).statePrice
  rw [h1, h2]

/-- In a stationary economy news, flow shocks, inventory and pricing errors are `publicPath` of the shocks. -/
theorem economy_publicPath {E : Dealers} {w r : Fin K → ℝ} {κ D : ℝ} (hκ : κ ≠ 0) (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i)
    (hr : ∀ i, |r i| < 1) (hroot : D = 1-κ*∑ i, w i/(D-r i)) {P : Measure Ω} [IsProbabilityMeasure P]
    {news ξ : ℤ → Ω → ℝ} {𝓕 : Filtration ℤ m₀} {H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    (h : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕 news ξ H x u) :
    ∀ᵐ ω ∂P, ∀ t, (news t ω, ξ t ω, H t ω, x t ω) = publicPath κ D E.ab w r (shockPath news ξ ω) t := by
  have hS := schur_of_economy hκ hD0 hDr hr hroot h
  filter_upwards [economy_response hD0 hDr hroot hS h (LinearMap.proj none),
    economy_response hD0 hDr hroot hS h (statePriceL κ D r), ae_all_iff.mpr h.price] with ω h1 h2 h3 t
  have e1 := (h1 t).2
  have e2 := (h2 t).2
  have e3 := h3 t
  unfold publicPath
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext e1 ?_))
  change x t ω = _
  rw [e3]
  exact e2

/-- **The price process depends on the population only through the merged measure, path by path.** Two stationary
economies with the same coefficients and the same shocks, whose populations have the same merged measure, have the same
pricing error, the same inventory and the same total feedback flow at every date, almost surely. -/
theorem price_process_invariant {E : Dealers} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} {κ D : ℝ}
    (hM : SameMeasure w r w' r') (hκ : κ ≠ 0) (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i) (hDr' : ∀ j, D ≠ r' j)
    (hr : ∀ i, |r i| < 1) (hr' : ∀ j, |r' j| < 1) (hroot : D = 1-κ*∑ i, w i/(D-r i)) {P : Measure Ω}
    [IsProbabilityMeasure P] {news ξ : ℤ → Ω → ℝ} {𝓕 𝓕' : Filtration ℤ m₀} {H x H' x' : ℤ → Ω → ℝ}
    {u : Fin K → ℤ → Ω → ℝ} {u' : Fin K' → ℤ → Ω → ℝ}
    (h : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕 news ξ H x u)
    (h' : StationaryEconomy E w' r' κ (printedLoad κ D r') P 𝓕' news ξ H' x' u') :
    ∀ᵐ ω ∂P, ∀ t, x t ω = x' t ω ∧ H t ω = H' t ω ∧ ∑ i, u i t ω = ∑ j, u' j t ω := by
  have hroot' : D = 1-κ*∑ j, w' j/(D-r' j) := by rw [← hM.stieltjes]; exact hroot
  filter_upwards [economy_publicPath hκ hD0 hDr hr hroot h, economy_publicPath hκ hD0 hDr' hr' hroot' h',
    ae_all_iff.mpr h.inventory, ae_all_iff.mpr h'.inventory] with ω h1 h2 h3 h4
  have h5 : ∀ t, H t ω = H' t ω ∧ x t ω = x' t ω := fun t => by
    have := (h1 t).trans ((congrFun (congrFun (publicPath_invariant hM κ D E.ab) _) t).trans (h2 t).symm)
    simp only [Prod.mk.injEq, true_and] at this
    exact this
  intro t
  refine ⟨(h5 t).2, (h5 t).1, ?_⟩
  have e1 := h3 (t-1)
  have e2 := h4 (t-1)
  simp only [sub_add_cancel, nextInventory, customerFlow] at e1 e2
  rw [(h5 t).1, (h5 (t-1)).1] at e1
  linarith

/-- **And in law.** The two economies may live on different probability spaces: the joint law of news, flow shocks,
inventory and pricing errors on the whole time line is the same. -/
theorem price_law_invariant {Ω' : Type*} {m₀' : MeasurableSpace Ω'} {E : Dealers} {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ}
    {κ D : ℝ} (hM : SameMeasure w r w' r') (hκ : κ ≠ 0) (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i) (hDr' : ∀ j, D ≠ r' j)
    (hr : ∀ i, |r i| < 1) (hr' : ∀ j, |r' j| < 1) (hroot : D = 1-κ*∑ i, w i/(D-r i)) {P : Measure Ω}
    [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {news ξ H x : ℤ → Ω → ℝ}
    {news' ξ' H' x' : ℤ → Ω' → ℝ} {𝓕 : Filtration ℤ m₀} {𝓕' : Filtration ℤ m₀'} {u : Fin K → ℤ → Ω → ℝ}
    {u' : Fin K' → ℤ → Ω' → ℝ} (h : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕 news ξ H x u)
    (h' : StationaryEconomy E w' r' κ (printedLoad κ D r') P' 𝓕' news' ξ' H' x' u') :
    P.map (fun ω t => (news t ω, ξ t ω, H t ω, x t ω)) = P'.map (fun ω t => (news' t ω, ξ' t ω, H' t ω, x' t ω)) := by
  have hroot' : D = 1-κ*∑ j, w' j/(D-r' j) := by rw [← hM.stieltjes]; exact hroot
  have e1 : P.map (fun ω t => (news t ω, ξ t ω, H t ω, x t ω)) =
      (P.map (shockPath news ξ)).map (publicPath κ D E.ab w r) := by
    rw [Measure.map_map (publicPath_measurable κ D E.ab w r) (shockPath_measurable h.shocks)]
    exact Measure.map_congr ((economy_publicPath hκ hD0 hDr hr hroot h).mono fun ω hω => funext hω)
  have e2 : P'.map (fun ω t => (news' t ω, ξ' t ω, H' t ω, x' t ω)) =
      (P'.map (shockPath news' ξ')).map (publicPath κ D E.ab w' r') := by
    rw [Measure.map_map (publicPath_measurable κ D E.ab w' r') (shockPath_measurable h'.shocks)]
    exact Measure.map_congr ((economy_publicPath hκ hD0 hDr' hr' hroot' h').mono fun ω hω => funext hω)
  rw [e1, e2, h.shocks.path_law, h'.shocks.path_law, publicPath_invariant hM]

/-- **The Stieltjes transform determines the merged measure.** If two populations with memory rates below one have the
same `S_M` on an interval `[1, 1 + δ]`, they have the same merged measure. -/
theorem sameMeasure_of_stieltjes {w r : Fin K → ℝ} {w' r' : Fin K' → ℝ} (hr : ∀ i, r i < 1) (hr' : ∀ j, r' j < 1)
    {δ : ℝ} (hδ : 0 < δ) (hS : ∀ z ∈ Icc (1:ℝ) (1+δ), ∑ i, w i/(z-r i) = ∑ j, w' j/(z-r' j)) :
    SameMeasure w r w' r' := by
  classical
  set R : Finset ℝ := Finset.univ.image r ∪ Finset.univ.image r' with hR
  let ρ : Fin R.card → ℝ := fun k => (R.equivFin.symm k : ℝ)
  have hρ : Function.Injective ρ := Subtype.val_injective.comp R.equivFin.symm.injective
  have hρR : ∀ k, ρ k ∈ R := fun k => (R.equivFin.symm k).2
  have hR1 : ∀ y ∈ R, y < 1 := fun y hy => by
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; exact hr i
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; exact hr' i
  let W : Fin R.card → ℝ := fun k =>
    CurrentMM.mergedWeight Finset.univ r w (ρ k) - CurrentMM.mergedWeight Finset.univ r' w' (ρ k)
  have hfib {K₁ : ℕ} (w₁ r₁ : Fin K₁ → ℝ) (hsub : ∀ i, r₁ i ∈ R) (z : ℝ) :
      ∑ i, w₁ i/(z-r₁ i) = ∑ k, CurrentMM.mergedWeight Finset.univ r₁ w₁ (ρ k)/(z-ρ k) := by
    have h1 : ∑ i, w₁ i/(z-r₁ i) = ∑ y ∈ R, CurrentMM.mergedWeight Finset.univ r₁ w₁ y/(z-y) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := r₁) (t := R) (fun i _ => hsub i)]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold CurrentMM.mergedWeight
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [h1, ← Finset.sum_coe_sort R]
    exact (Equiv.sum_comp R.equivFin.symm
      (fun y : R => CurrentMM.mergedWeight Finset.univ r₁ w₁ (y:ℝ)/(z-y))).symm
  have hSM : ∀ z ∈ Icc (1:ℝ) (1+δ), Paper1Revision61.SM W ρ z = 0 := fun z hz => by
    have h1 := hS z hz
    rw [hfib w r (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))),
      hfib w' r' (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem r' (Finset.mem_univ i)))] at h1
    unfold Paper1Revision61.SM
    simp only [W, sub_div, Finset.sum_sub_distrib]
    linarith
  let d : Fin R.card → ℝ := fun j => 1+δ*((j:ℕ):ℝ)/R.card
  have hN : ∀ _ : Fin R.card, (0:ℝ) < R.card := fun j => by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hd : ∀ j, d j ∈ Icc (1:ℝ) (1+δ) := fun j => by
    have h1 : ((j:ℕ):ℝ) ≤ R.card := by exact_mod_cast j.isLt.le
    constructor
    · have : 0 ≤ δ*((j:ℕ):ℝ)/R.card := by have := hN j; positivity
      simp only [d]; linarith
    · have : δ*((j:ℕ):ℝ)/R.card ≤ δ := by rw [div_le_iff₀ (hN j)]; exact mul_le_mul_of_nonneg_left h1 hδ.le
      simp only [d]; linarith
  have hdinj : Function.Injective d := fun i j hij => by
    simp only [d, add_right_inj] at hij
    rw [div_left_inj' (hN i).ne'] at hij
    exact Fin.ext (by exact_mod_cast mul_left_cancel₀ hδ.ne' hij)
  have hW := Paper1Revision61.weights_zero_of_SM_zero W ρ d hρ hdinj
    (fun j i h1 => by have := hR1 _ (hρR i); have := (hd j).1; linarith) (fun j => hSM _ (hd j))
  intro y
  by_cases hy : y ∈ R
  · have h1 := congrFun hW (R.equivFin ⟨y, hy⟩)
    simp only [W, ρ, Equiv.symm_apply_apply, Pi.zero_apply] at h1
    linarith
  · have h1 {K₁ : ℕ} (w₁ r₁ : Fin K₁ → ℝ) (hsub : ∀ i, r₁ i ∈ R) : CurrentMM.mergedWeight Finset.univ r₁ w₁ y = 0 := by
      unfold CurrentMM.mergedWeight
      refine Finset.sum_eq_zero fun i hi => absurd ?_ hy
      rw [← (Finset.mem_filter.mp hi).2]; exact hsub i
    rw [h1 w r (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem r (Finset.mem_univ i))),
      h1 w' r' (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem r' (Finset.mem_univ i)))]

end Invariance

/-- Shocks with the required law exist. -/
theorem shocks_exist (E : Dealers) : ∃ (P : Measure (ℤ → ℝ × ℝ)) (_ : IsProbabilityMeasure P)
    (news ξ : ℤ → (ℤ → ℝ × ℝ) → ℝ), Shocks E P news ξ := by
  let P : Measure (ℤ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℤ => shockLaw E)
  have hl : ∀ t : ℤ, P.map (fun ω => ((ω t).1, (ω t).2)) = shockLaw E := fun t =>
    Measure.infinitePi_map_eval (fun _ : ℤ => shockLaw E) t
  have hm : ∀ t : ℤ, Measurable (fun ω : ℤ → ℝ × ℝ => ((ω t).1, (ω t).2)) := fun t => measurable_pi_apply t
  refine ⟨P, inferInstance, fun t ω => (ω t).1, fun t ω => (ω t).2, hm, hl, ?_⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ (measurable_pi_iff.mpr hm).aemeasurable]
  simp only [hl]
  exact Measure.map_id

end Paper1Revision89
