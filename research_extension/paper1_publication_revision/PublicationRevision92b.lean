import PublicationRevision92a

/-!
# Paper 1, Revision 92b: the stationary processes of a general population

The equilibrium of Theorem 5.1 and the closed loop at fixed impact for a population `M` on `[0, b]`, `b < 1`. The flow
of the groups is indexed by the memory rate `r`; a group of weight `M(dr)` contributes `u(r, t) M(dr)`, so the sums over
groups are integrals with respect to `M`.

* `MeasurePath`, `MeasurePath.reduced`, `MeasurePath.eq_filter`, `measurePath_exists`: inventory accounting, equilibrium
  price and group recursions in a Banach space of random variables; the reduced form; every path with bounded
  prices, and flows that are bounded in time for almost every rate, is the causal filter of the shocks; there is one.
* `MeasureStationaryPath`: the same system for processes, with flows in `L²`.
  `MeasureStationaryPath.isFilter`, `IsFilter.record_law`, `IsFilter.pair_law`, `IsFilter.return_law`: the Gaussian
  laws of the two records. `MeasureStationaryPath.toStationaryPath`: on an atomic population it is a process of
  Revision 82.
* `MeasureLoopPath`, `MeasureStationaryLoop`: the same for the loop at fixed impact;
  `MeasureStationaryLoop.toStationaryLoop`: on an atomic population it is a process of Revision 85.

Measurability of the flows in `r` is not assumed: it follows, because almost every flow is the discounted sum of past
prices, which is continuous in `r`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology NNReal ENNReal InnerProductSpace

namespace Paper1Revision92

open Paper1Revision27 Paper1Revision31 Paper1Revision32 Paper1Revision33 Paper1Revision34 Paper1Revision82
  Paper1Revision84

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-! ## Discounted sums of past prices -/

/-- The discounted sum `∑_j r^j x_{t-j}` of past prices. -/
noncomputable def response (x : ℤ → E) (r : ℝ) (t : ℤ) : E := ∑' j : ℕ, r^j • x (t-(j:ℤ))

theorem geometric_norm_summable {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Summable (fun j : ℕ => ‖r^j‖) := by
  simp only [norm_pow, Real.norm_of_nonneg h0]; exact summable_geometric_of_lt_one h0 h1

omit [CompleteSpace E] in
theorem response_norm {b B : ℝ} (hb1 : b < 1) (x : ℤ → E) (hB : ∀ t, ‖x t‖ ≤ B) {r : ℝ} (hr : r ∈ Icc 0 b) (t : ℤ) :
    ‖response x r t‖ ≤ (1-b)⁻¹*B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hr1 : r < 1 := hr.2.trans_lt hb1
  refine (filter_bounded (fun j => r^j) (geometric_norm_summable hr.1 hr1) x B hB t).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hB0
  simp only [norm_pow, Real.norm_of_nonneg hr.1]
  rw [tsum_geometric_of_lt_one hr.1 hr1]
  exact inv_anti₀ (by linarith) (by linarith [hr.2])

theorem response_step (x : ℤ → E) {B r : ℝ} (hB : ∀ t, ‖x t‖ ≤ B) (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℤ) :
    response x r (t+1) = r • response x r t + x (t+1) := by
  have hs := geometric_norm_summable hr0 hr1
  unfold response
  rw [(filter_summable (fun j => r^j) hs x B hB (t+1)).tsum_eq_zero_add, add_comm,
    ← (filter_summable (fun j => r^j) hs x B hB t).tsum_const_smul]
  simp only [pow_zero, one_smul, Nat.cast_zero, sub_zero]
  congr 1
  refine tsum_congr fun j => ?_
  rw [smul_smul, pow_succ']
  congr 2
  push_cast; ring

theorem response_continuousOn {b B : ℝ} (hb1 : b < 1) (x : ℤ → E) (hB : ∀ t, ‖x t‖ ≤ B) (t : ℤ) :
    ContinuousOn (fun r => response x r t) (Icc 0 b) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rcases lt_or_ge b 0 with hb | hb
  · rw [Icc_eq_empty (not_le.mpr hb)]; exact continuousOn_empty _
  refine continuousOn_tsum (fun j => by fun_prop) ((summable_geometric_of_lt_one hb hb1).mul_right B) ?_
  intro j r hr
  rw [norm_smul, norm_pow, Real.norm_of_nonneg hr.1]
  exact mul_le_mul (pow_le_pow_left₀ hr.1 hr.2 _) (hB _) (norm_nonneg _) (pow_nonneg hb _)

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem Population.integrable_vec {b : ℝ} {M : Measure ℝ} (h : Population b M) {g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 b)) : Integrable g M := by
  have := h.finite
  have h1 := hg.integrableOn_compact (μ := M) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h.ae_mem] at h1

/-- **Aggregation.** The integral of the discounted sums over the population is a filter of the past prices. -/
theorem integral_response {b B : ℝ} {M : Measure ℝ} (h : Population b M) (hb1 : b < 1) (x : ℤ → E)
    (hB : ∀ t, ‖x t‖ ≤ B) {c : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 b)) (t : ℤ) :
    Summable (fun j : ℕ => (∫ r, c r*r^j ∂M) • x (t-(j:ℤ))) ∧
      (∫ r, c r • response x r t ∂M) = ∑' j : ℕ, (∫ r, c r*r^j ∂M) • x (t-(j:ℤ)) := by
  have := h.finite
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rcases lt_or_ge b 0 with hb | hb
  · have hM : M = 0 := by
      have := h.support
      rwa [Icc_eq_empty (not_le.mpr hb), compl_empty, Measure.measure_univ_eq_zero] at this
    subst hM; simp [summable_zero]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hb⟩)
  let F : ℕ → ℝ → E := fun j r => (c r*r^j) • x (t-(j:ℤ))
  have hFc (j : ℕ) : ContinuousOn (F j) (Icc 0 b) := (hc.mul (by fun_prop)).smul continuousOn_const
  have hFb (j : ℕ) : (∫ r, ‖F j r‖ ∂M) ≤ C*B*M.real univ*b^j := by
    have h1 := h.abs_integral_le (g := fun r => ‖F j r‖) (C := C*b^j*B) (by positivity) (fun r hr => by
      rw [abs_norm]
      simp only [F]
      rw [norm_smul, norm_mul, norm_pow, Real.norm_of_nonneg hr.1]
      exact mul_le_mul (mul_le_mul (hC r hr) (pow_le_pow_left₀ hr.1 hr.2 _) (pow_nonneg hr.1 _) hC0) (hB _)
        (norm_nonneg _) (by positivity)) le_rfl
    exact ((le_abs_self _).trans h1).trans_eq (by ring)
  have hsum : Summable (fun j => ∫ r, ‖F j r‖ ∂M) :=
    ((summable_geometric_of_lt_one hb hb1).mul_left _).of_nonneg_of_le
      (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hFb
  have h2 := hasSum_integral_of_summable_integral_norm (fun j => h.integrable_vec (hFc j)) hsum
  have h3 (j : ℕ) : (∫ r, F j r ∂M) = (∫ r, c r*r^j ∂M) • x (t-(j:ℤ)) := integral_smul_const _ _
  simp only [h3] at h2
  refine ⟨h2.summable, ?_⟩
  rw [h2.tsum_eq]
  refine h.integral_congr fun r hr => ?_
  unfold response
  rw [← (filter_summable (fun j => r^j) (geometric_norm_summable hr.1 (hr.2.trans_lt hb1)) x B hB t).tsum_const_smul]
  exact tsum_congr fun j => by simp only [F, smul_smul]

/-- A flow that is bounded in time is the discounted sum of past prices. -/
theorem flow_eq_response {r C B : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u x : ℤ → E) (hC : ∀ t, ‖u t‖ ≤ C)
    (hB : ∀ t, ‖x t‖ ≤ B) (hu : ∀ t, u (t+1) = r • u t + x t) (t : ℤ) : u (t+1) = response x r t := by
  rw [bounded_flow_unique r 1 C B (by rwa [abs_of_nonneg hr0]) u x hC hB (fun t => by rw [one_smul]; exact hu t) t]
  unfold response
  exact tsum_congr fun j => by rw [one_mul]

/-! ## The equilibrium of Theorem 5.1 -/

/-- A stationary equilibrium path of Theorem 5.1 for the population `M` on the whole time line. `H t` is the dealers'
inventory, `x t` the pricing error, `ξ t` the flow shock and `u r t` the feedback flow per unit of weight of the
groups with memory rate `r`. The equations are inventory accounting, the equilibrium price and the group recursions,
with the sums over groups of `Paper1Revision82.EqPath` replaced by integrals with respect to `M`. -/
structure MeasurePath (M : Measure ℝ) (a k D : ℝ) (ξ H x : ℤ → E) (u : ℝ → ℤ → E) : Prop where
  inventory : ∀ t, H (t+1) = a • H t - (∫ r, u r (t+1) ∂M) - ξ (t+1)
  price : ∀ t, D • x t = -(k • H t) + ∫ r, (k/(D-r)*r) • u r t ∂M
  flow : ∀ᵐ r ∂M, ∀ t, u r (t+1) = r • u r t + x t

/-- The population side of the two pricing identities. -/
theorem weighted_flow_identities {b k D : ℝ} {M : Measure ℝ} (h : Population b M) (hD : b < D) (x : ℤ → E)
    (U : ℤ → ℝ → E) (hU : ∀ t, ContinuousOn (U t) (Icc 0 b))
    (hstep : ∀ t, ∀ r ∈ Icc 0 b, U (t+1) r = r • U t r + x t) (t : ℤ) :
    (∫ r, (k/(D-r)) • U (t+1) r ∂M) = (∫ r, (k/(D-r)*r) • U t r ∂M) + (k*stieltjes M D) • x t ∧
      k • (∫ r, U t r ∂M) + (∫ r, (k/(D-r)*r) • U t r ∂M) = D • ∫ r, (k/(D-r)) • U t r ∂M := by
  have hk : ContinuousOn (fun r : ℝ => k/(D-r)) (Icc 0 b) := by
    have := (continuousOn_kernel b D hD).const_mul k
    simpa only [mul_one_div] using this
  have hkr : ContinuousOn (fun r : ℝ => k/(D-r)*r) (Icc 0 b) := hk.mul continuousOn_id
  have i1 : Integrable (fun r => (k/(D-r)*r) • U t r) M := h.integrable_vec (hkr.smul (hU t))
  have i2 : Integrable (fun r => (k/(D-r)) • x t) M := h.integrable_vec (hk.smul continuousOn_const)
  have i3 : Integrable (fun r => k • U t r) M := h.integrable_vec ((hU t).const_smul k)
  constructor
  · rw [show (k*stieltjes M D) • x t = ∫ r, (k/(D-r)) • x t ∂M by
      rw [integral_smul_const]
      congr 1
      unfold stieltjes
      rw [← integral_const_mul]
      exact MeasureTheory.integral_congr_ae (ae_of_all _ fun r => by simp only [mul_one_div]),
      ← integral_add i1 i2]
    refine h.integral_congr fun r hr => ?_
    rw [hstep t r hr, smul_add, smul_smul]
  · rw [← integral_smul, ← integral_smul,
      ← integral_add i3 i1]
    refine h.integral_congr fun r hr => ?_
    have : D-r ≠ 0 := by have := hr.2; intro h; linarith
    rw [← add_smul, smul_smul]
    congr 1
    field_simp; ring

omit [CompleteSpace E] in
/-- The algebra from the two pricing identities to the reduced form. -/
theorem reduced_algebra {a k D : ℝ} (hD : D ≠ 0) {H0 H1 x0 x1 ξ1 A1 P0 P1 Z1 : E} (hinv : H1 = a • H0 - A1 - ξ1)
    (hp0 : D • x0 = -(k • H0) + P0) (hp1 : D • x1 = -(k • H1) + P1) (hZ : Z1 = P0 + (1-D) • x0)
    (hA : k • A1 + P1 = D • Z1) : x1 = (a/D) • x0 + (k/D) • ξ1 + ((D-a)/D) • Z1 := by
  have hx0 : x0 = -(k • H0) + Z1 := by
    rw [hZ, ← add_assoc, ← hp0]; module
  have h2 : D • x1 = a • x0 + k • ξ1 + (D-a) • Z1 := by
    have h3 : (D-a) • Z1 = (k • A1 + P1) - a • Z1 := by rw [hA, sub_smul]
    rw [hp1, hinv, h3]
    conv_rhs => rw [hx0]
    module
  have h4 : x1 = (1/D) • (D • x1) := by rw [smul_smul, one_div_mul_cancel hD, one_smul]
  rw [h4, h2, smul_add, smul_add, smul_smul, smul_smul, smul_smul, one_div_mul_eq_div, one_div_mul_eq_div,
    one_div_mul_eq_div]

/-- The carried price and the aggregate feedback add up to the autoregression with the taps of `M`. -/
theorem measure_feedback_taps {b B a k D : ℝ} {M : Measure ℝ} (h : Population b M) (hb1 : b < 1) (hD : b < D)
    (hDa : a ≤ D) (x : ℤ → E) (hB : ∀ t, ‖x t‖ ≤ B) (t : ℤ) :
    (a/D) • x t + ((D-a)/D) • (∫ r, (k/(D-r)) • response x r t ∂M) =
      ∑' j : ℕ, measureTap M D a k j • x (t-(j:ℤ)) := by
  have hk : ContinuousOn (fun r : ℝ => k/(D-r)) (Icc 0 b) := by
    have := (continuousOn_kernel b D hD).const_mul k
    simpa only [mul_one_div] using this
  obtain ⟨hs, hI⟩ := integral_response h hb1 x hB hk t
  let g : ℕ → E := fun j => (if j = 0 then a/D else 0) • x (t-(j:ℤ))
  have hg0 (j : ℕ) (hj : j ≠ 0) : g j = 0 := by simp [g, hj]
  have hs1 : Summable g := summable_of_ne_finset_zero (s := {0}) fun j hj => hg0 j (by simpa using hj)
  have h2 : (a/D) • x t = ∑' j, g j := by rw [tsum_eq_single 0 hg0]; simp [g]
  rw [hI, h2, ← hs.tsum_const_smul, ← hs1.tsum_add (hs.const_smul _)]
  refine tsum_congr fun j => ?_
  simp only [g]
  rw [smul_smul, ← add_smul]
  congr 1
  unfold measureTap moment
  rw [integral_tilt h hD hDa, ← integral_const_mul, ← integral_const_mul]
  congr 1
  exact h.integral_congr fun r _ => by ring

/-- **The reduced form of Theorem 5.3(i) for a general population.** -/
theorem MeasurePath.reduced {b B a k D : ℝ} {M : Measure ℝ} {ξ H x : ℤ → E} {u : ℝ → ℤ → E}
    (h : MeasurePath M a k D ξ H x u) (hM : Population b M) (hb1 : b < 1) (hD0 : D ≠ 0) (hD : b < D) (hDa : a ≤ D)
    (hroot : D-1+k*stieltjes M D = 0) (hB : ∀ t, ‖x t‖ ≤ B) (hu : ∀ᵐ r ∂M, ∃ C, ∀ t, ‖u r t‖ ≤ C) (t : ℤ) :
    x (t+1) = (k/D) • ξ (t+1) + ∑' j : ℕ, measureTap M D a k j • x (t-(j:ℤ)) := by
  let U : ℤ → ℝ → E := fun t r => response x r (t-1)
  have hU (t : ℤ) : ContinuousOn (U t) (Icc 0 b) := response_continuousOn hb1 x hB (t-1)
  have huU : ∀ᵐ r ∂M, ∀ t, u r t = U t r := by
    filter_upwards [hM.ae_mem, h.flow, hu] with r hr hf hC t
    obtain ⟨C, hC⟩ := hC
    have := flow_eq_response hr.1 (hr.2.trans_lt hb1) (u r) x hC hB hf (t-1)
    simpa only [sub_add_cancel] using this
  have hcongr (c : ℝ → ℝ) (t : ℤ) : (∫ r, c r • u r t ∂M) = ∫ r, c r • U t r ∂M :=
    MeasureTheory.integral_congr_ae (huU.mono fun r hr => by simp only [hr t])
  have hstep (t : ℤ) (r : ℝ) (hr : r ∈ Icc 0 b) : U (t+1) r = r • U t r + x t := by
    have := response_step x hB hr.1 (hr.2.trans_lt hb1) (t-1)
    simp only [U, add_sub_cancel_right]
    simpa only [sub_add_cancel] using this
  have hid := weighted_flow_identities (k := k) hM hD x U hU hstep
  have hA (t : ℤ) : (∫ r, u r t ∂M) = ∫ r, U t r ∂M := by simpa only [one_smul] using hcongr (fun _ => 1) t
  have e1 := h.inventory t
  have e2 := h.price t
  have e3 := h.price (t+1)
  have e4 := (hid t).1
  rw [hA] at e1
  rw [hcongr] at e2 e3
  rw [show k*stieltjes M D = 1-D by linarith] at e4
  have hred := reduced_algebra hD0 e1 e2 e3 e4 (hid (t+1)).2
  rw [hred, ← measure_feedback_taps hM hb1 hD hDa x hB t]
  simp only [U, add_sub_cancel_right]
  abel

/-- **Uniqueness.** Every equilibrium path with bounded prices, and with flows bounded in time for almost every memory
rate, has the pricing error of the causal filter `ψ` of the shocks. -/
theorem MeasurePath.eq_filter {b B K a k D m : ℝ} {M : Measure ℝ} {ξ H x : ℤ → E} {u : ℝ → ℤ → E}
    (h : MeasurePath M a k D ξ H x u) (hM : Population b M) (hb1 : b < 1) (hD0 : D ≠ 0) (hD : b < D) (hDa : a ≤ D)
    (hroot : D-1+k*stieltjes M D = 0) (hB : ∀ t, ‖x t‖ ≤ B) (hu : ∀ᵐ r ∂M, ∃ C, ∀ t, ‖u r t‖ ≤ C) {ψ : ℕ → ℝ}
    (hst : StableTaps (measureTap M D a k) ψ m) (hK : ∀ t, ‖ξ t‖ ≤ K) (t : ℤ) :
    x t = ∑' j : ℕ, ψ j • ((k/D) • ξ (t-(j:ℤ))) := by
  refine bounded_ar_unique (measureTap M D a k) ψ (1-m) B (‖k/D‖*K) hst.summable hst.budget (by linarith [hst.pos])
    hst.response hst.zero hst.step (fun t => (k/D) • ξ t) x
    (fun t => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hK t) (norm_nonneg _)) hB (fun t => ?_) t
  have := h.reduced hM hb1 hD0 hD hDa hroot hB hu (t-1)
  rwa [sub_add_cancel] at this

/-- **Existence.** For every bounded shock sequence there is an equilibrium path; inventory, prices and flows are
bounded, uniformly in time and in the memory rate. -/
theorem measurePath_exists {b K a k D m : ℝ} {M : Measure ℝ} (hM : Population b M) (hb1 : b < 1) (hk : k ≠ 0)
    (hD0 : D ≠ 0) (hD : b < D) (hDa : a ≤ D) (hroot : D-1+k*stieltjes M D = 0) {ψ : ℕ → ℝ}
    (hst : StableTaps (measureTap M D a k) ψ m) (ξ : ℤ → E) (hK : ∀ t, ‖ξ t‖ ≤ K) :
    ∃ (H x : ℤ → E) (u : ℝ → ℤ → E), MeasurePath M a k D ξ H x u ∧
      ∃ C, (∀ t, ‖H t‖ ≤ C) ∧ (∀ t, ‖x t‖ ≤ C) ∧ ∀ r ∈ Icc 0 b, ∀ t, ‖u r t‖ ≤ C := by
  have := hM.finite
  let e : ℤ → E := fun t => (k/D) • ξ t
  have he (t : ℤ) : ‖e t‖ ≤ ‖k/D‖*K := by
    simp only [e]; rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hK t) (norm_nonneg _)
  let x : ℤ → E := fun t => ∑' j : ℕ, ψ j • e (t-(j:ℤ))
  let B : ℝ := (∑' j, ‖ψ j‖)*(‖k/D‖*K)
  have hB (t : ℤ) : ‖x t‖ ≤ B := filter_bounded ψ hst.response e _ he t
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let U : ℤ → ℝ → E := fun t r => response x r (t-1)
  have hU (t : ℤ) : ContinuousOn (U t) (Icc 0 b) := response_continuousOn hb1 x hB (t-1)
  have hstep (t : ℤ) (r : ℝ) (hr : r ∈ Icc 0 b) : U (t+1) r = r • U t r + x t := by
    have := response_step x hB hr.1 (hr.2.trans_lt hb1) (t-1)
    simp only [U, add_sub_cancel_right]
    simpa only [sub_add_cancel] using this
  have hid := weighted_flow_identities (k := k) hM hD x U hU hstep
  let Q : ℤ → E := fun t => ∫ r, (k/(D-r)*r) • U t r ∂M
  let H : ℤ → E := fun t => k⁻¹ • (Q t - D • x t)
  have hkH (t : ℤ) : k • H t = Q t - D • x t := by
    simp only [H]; rw [smul_smul, mul_inv_cancel₀ hk, one_smul]
  have hprice (t : ℤ) : D • x t = -(k • H t) + Q t := by rw [hkH]; abel
  have hinv (t : ℤ) : H (t+1) = a • H t - (∫ r, U (t+1) r ∂M) - ξ (t+1) := by
    let Z := ∫ r, (k/(D-r)) • U (t+1) r ∂M
    have hx1 : x (t+1) = e (t+1) + ((a/D) • x t + ((D-a)/D) • Z) := by
      have h1 := filter_solves_ar (measureTap M D a k) ψ hst.summable hst.response hst.zero hst.step e _ he (t+1)
      have h2 := measure_feedback_taps (k := k) hM hb1 hD hDa x hB t
      simp only [Z, U, add_sub_cancel_right]
      rw [h2]
      simpa only [add_sub_cancel_right] using h1
    have hDx : D • x (t+1) = k • ξ (t+1) + (a • x t + (D-a) • Z) := by
      rw [hx1]
      simp only [e, smul_add, smul_smul, mul_div_cancel₀ _ hD0]
    have hZ : Z = Q t + (1-D) • x t := (hid t).1.trans (by rw [show k*stieltjes M D = 1-D by linarith])
    have hxt : k • H t = Z - x t := by rw [hkH, hZ]; module
    have hA : k • (∫ r, U (t+1) r ∂M) + Q (t+1) = D • Z := (hid (t+1)).2
    have key : k • H (t+1) = k • (a • H t - (∫ r, U (t+1) r ∂M) - ξ (t+1)) := by
      rw [hkH, hDx, eq_sub_of_add_eq' hA, smul_sub, smul_sub, smul_comm k a, hxt]
      module
    have := congrArg (fun z => k⁻¹ • z) key
    simpa only [smul_smul, inv_mul_cancel₀ hk, one_smul] using this
  let Cu : ℝ := (1-b)⁻¹*B
  have hCu0 : 0 ≤ Cu := mul_nonneg (inv_nonneg.mpr (by linarith)) hB0
  have hCu (r : ℝ) (hr : r ∈ Icc 0 b) (t : ℤ) : ‖U t r‖ ≤ Cu := response_norm hb1 x hB hr (t-1)
  obtain ⟨Ck, hCk⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun r : ℝ => k/(D-r)*r) (s := Icc 0 b) (by
    have h1 := (continuousOn_kernel b D hD).const_mul k
    simp only [mul_one_div] at h1
    exact h1.mul continuousOn_id)
  have hQ (t : ℤ) : ‖Q t‖ ≤ (max Ck 0*Cu)*M.real univ := by
    refine norm_integral_le_of_norm_le_const (hM.ae_mem.mono fun r hr => ?_)
    rw [norm_smul]
    exact mul_le_mul ((hCk r hr).trans (le_max_left _ _)) (hCu r hr t) (norm_nonneg _) (le_max_right _ _)
  let CH : ℝ := ‖k⁻¹‖*((max Ck 0*Cu)*M.real univ+‖D‖*B)
  have hCH (t : ℤ) : ‖H t‖ ≤ CH := by
    simp only [H]
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hQ t) ?_)) (norm_nonneg _)
    rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)
  have hCH0 : 0 ≤ CH := (norm_nonneg _).trans (hCH 0)
  refine ⟨H, x, fun r t => U t r, ⟨hinv, hprice, hM.ae_mem.mono fun r hr t => hstep t r hr⟩, CH+B+Cu, fun t => ?_,
    fun t => ?_, fun r hr t => ?_⟩
  · linarith [hCH t]
  · linarith [hB t]
  · linarith [hCu r hr t]

/-! ## The closed loop at fixed impact -/

/-- The closed loop `x_{t+1} = a x_t + κ ∫ (1 - r)⁻¹ y(r, t) dM(r) + e_{t+1}`, `y(r, t+1) = r y(r, t) + (1 - r) x_{t+1}`
on the whole time line. `y(r, t)` is the signal of the groups with memory rate `r`; merged weight `w` means gross
weight `q = w/(1 - r)`. Compare `Paper1Revision85.LoopPath`. -/
structure MeasureLoopPath (M : Measure ℝ) (a κ : ℝ) (e x : ℤ → E) (y : ℝ → ℤ → E) : Prop where
  price : ∀ t, x (t+1) = a • x t + κ • (∫ r, (1/(1-r)) • y r t ∂M) + e (t+1)
  memory : ∀ᵐ r ∂M, ∀ t, y r (t+1) = r • y r t + (1-r) • x (t+1)

/-- The signals add up to the autoregression `measureAR`. -/
theorem measure_loop_taps {b B a κ : ℝ} {M : Measure ℝ} (h : Population b M) (hb1 : b < 1) (x : ℤ → E)
    (hB : ∀ t, ‖x t‖ ≤ B) (t : ℤ) :
    a • x t + κ • (∫ r, response x r t ∂M) = ∑' j : ℕ, measureAR M a κ j • x (t-(j:ℤ)) := by
  obtain ⟨hs, hI⟩ := integral_response h hb1 x hB (c := fun _ => 1) continuousOn_const t
  simp only [one_smul, one_mul] at hs hI
  let g : ℕ → E := fun j => (if j = 0 then a else 0) • x (t-(j:ℤ))
  have hg0 (j : ℕ) (hj : j ≠ 0) : g j = 0 := by simp [g, hj]
  have hs1 : Summable g := summable_of_ne_finset_zero (s := {0}) fun j hj => hg0 j (by simpa using hj)
  have h2 : a • x t = ∑' j, g j := by rw [tsum_eq_single 0 hg0]; simp [g]
  rw [hI, h2, ← hs.tsum_const_smul, ← hs1.tsum_add (hs.const_smul _)]
  refine tsum_congr fun j => ?_
  simp only [g]
  rw [smul_smul, ← add_smul]
  rfl

/-- **Uniqueness for the loop.** -/
theorem MeasureLoopPath.eq_filter {b B K a κ m : ℝ} {M : Measure ℝ} {e x : ℤ → E} {y : ℝ → ℤ → E}
    (h : MeasureLoopPath M a κ e x y) (hM : Population b M) (hb1 : b < 1) (hB : ∀ t, ‖x t‖ ≤ B)
    (hy : ∀ᵐ r ∂M, ∃ C, ∀ t, ‖y r t‖ ≤ C) {ψ : ℕ → ℝ} (hst : StableTaps (measureAR M a κ) ψ m) (hK : ∀ t, ‖e t‖ ≤ K)
    (t : ℤ) : x t = ∑' j : ℕ, ψ j • e (t-(j:ℤ)) := by
  have hyr : ∀ᵐ r ∂M, ∀ t, (1/(1-r)) • y r t = response x r t := by
    filter_upwards [hM.ae_mem, h.memory, hy] with r hr hm hC t
    obtain ⟨C, hC⟩ := hC
    have hr1 : 1-r ≠ 0 := by have := hr.2; intro h; linarith
    have := flow_eq_response hr.1 (hr.2.trans_lt hb1) (fun t => (1/(1-r)) • y r (t-1)) x (C := ‖1/(1-r)‖*C)
      (fun t => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)) hB (fun t => by
        have h1 := hm (t-1)
        rw [sub_add_cancel] at h1
        rw [add_sub_cancel_right, h1, smul_add, smul_smul, smul_smul, smul_smul, one_div_mul_cancel hr1, one_smul,
          mul_comm r]) t
    simpa only [add_sub_cancel_right] using this
  refine bounded_ar_unique _ ψ (1-m) B K hst.summable hst.budget (by linarith [hst.pos]) hst.response hst.zero
    hst.step e x hK hB (fun t => ?_) t
  have hp := h.price (t-1)
  rw [sub_add_cancel, MeasureTheory.integral_congr_ae (hyr.mono fun r hr => hr (t-1)),
    measure_loop_taps hM hb1 x hB (t-1)] at hp
  rw [hp, add_comm]

/-- **Existence for the loop.** -/
theorem measureLoopPath_exists {b K a κ m : ℝ} {M : Measure ℝ} (hM : Population b M) (hb1 : b < 1) {ψ : ℕ → ℝ}
    (hst : StableTaps (measureAR M a κ) ψ m) (e : ℤ → E) (hK : ∀ t, ‖e t‖ ≤ K) :
    ∃ (x : ℤ → E) (y : ℝ → ℤ → E), MeasureLoopPath M a κ e x y ∧
      ∃ C, (∀ t, ‖x t‖ ≤ C) ∧ ∀ r ∈ Icc 0 b, ∀ t, ‖y r t‖ ≤ C := by
  let x : ℤ → E := fun t => ∑' j : ℕ, ψ j • e (t-(j:ℤ))
  let B : ℝ := (∑' j, ‖ψ j‖)*K
  have hB (t : ℤ) : ‖x t‖ ≤ B := filter_bounded ψ hst.response e K hK t
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨x, fun r t => (1-r) • response x r t, ⟨fun t => ?_, hM.ae_mem.mono fun r hr t => ?_⟩, B+(1-b)⁻¹*B,
    fun t => ?_, fun r hr t => ?_⟩
  · have h1 : (∫ r, (1/(1-r)) • ((1-r) • response x r t) ∂M) = ∫ r, response x r t ∂M := by
      refine hM.integral_congr fun r hr => ?_
      have hr1 : 1-r ≠ 0 := by have := hr.2; intro h; linarith
      rw [smul_smul, one_div_mul_cancel hr1, one_smul]
    rw [h1, measure_loop_taps hM hb1 x hB t, add_comm _ (e (t+1))]
    have h2 := filter_solves_ar _ ψ hst.summable hst.response hst.zero hst.step e K hK (t+1)
    simpa only [add_sub_cancel_right] using h2
  · rw [response_step x hB hr.1 (hr.2.trans_lt hb1) t, smul_add, smul_smul, smul_smul, mul_comm]
  · have : 0 ≤ (1-b)⁻¹*B := mul_nonneg (inv_nonneg.mpr (by linarith)) hB0
    linarith [hB t]
  · have h1 := response_norm hb1 x hB hr t
    have h2 : ‖(1-r) • response x r t‖ ≤ 1*‖response x r t‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.2])]
      exact mul_le_mul_of_nonneg_right (by linarith [hr.1]) (norm_nonneg _)
    simp only
    linarith

end Linear

section Law

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## Laws of records of a causal Gaussian filter -/

section Filter

variable {P : Measure Ω} {ξ x : ℤ → Ω → ℝ} {v : ℝ≥0} {c m : ℝ} {φ ψ : ℕ → ℝ}

/-- `x` is the causal filter `c ψ` of the Gaussian shocks `ξ`. -/
def IsFilter (P : Measure Ω) (ξ x : ℤ → Ω → ℝ) (v : ℝ≥0) (c : ℝ) (ψ : ℕ → ℝ) (hs : GaussianShocks P ξ v) : Prop :=
  ∀ t : ℤ, x t =ᵐ[P]
    ((∑' j : ℕ, (c*ψ j) • (shock_memLp hs.law (t-(j:ℤ))).toLp (ξ (t-(j:ℤ))) : Lp ℝ 2 P) : Ω → ℝ)

/-- The record of a causal filter of Gaussian shocks is centered Gaussian with the filter's covariance. -/
theorem IsFilter.record_law [IsProbabilityMeasure P] {hs : GaussianShocks P ξ v} (h : IsFilter P ξ x v c ψ hs)
    (hv : 0 < v) (hc : c ≠ 0) (hst : StableTaps φ ψ m) (n : ℕ) (offset : ℤ) :
    P.map (errorRecord x n offset) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance ψ (c^2*v))) := by
  have hψ : Summable (fun j => ‖c*ψ j‖) := by simp only [norm_mul]; exact hst.response.mul_left _
  have hvr : (0:ℝ) < v := hv
  have hpos := (Paper1Revision40c.causal_error_section_margins φ ψ n 0 m (c^2*v) hst.pos (by positivity) hst.summable
    hst.response hst.budget hst.zero hst.step).1
  have hlawF := Paper1Revision40.actual_error_record_law P (fun t => (shock_memLp hs.law t).toLp (ξ t)) v
    (lp_shock_indep hs.law hs.indep) (lp_shock_law hs.law) (fun j => c*ψ j) hψ n offset
    (by rw [innovationCovariance_scale]; exact hpos.posSemidef)
  rw [innovationCovariance_scale] at hlawF
  rw [← hlawF]
  apply Measure.map_congr
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, x (offset+i.val) ω = _ := ae_all_iff.mpr fun i => h (offset+i.val)
  filter_upwards [hall] with ω hω
  exact congrArg (WithLp.toLp 2) (funext hω)

/-- If the shocks are independent of another random element, so is the filter. -/
theorem IsFilter.indep [IsProbabilityMeasure P] {hs : GaussianShocks P ξ v} (h : IsFilter P ξ x v c ψ hs)
    (hst : StableTaps φ ψ m) {Y : Type*} [MeasurableSpace Y] (N : Ω → Y) (hN : IndepFun (fun ω t => ξ t ω) N P) :
    IndepFun (fun ω t => x t ω) N P := by
  have hψ : Summable (fun j => ‖c*ψ j‖) := by simp only [norm_mul]; exact hst.response.mul_left _
  choose g hg hgx using filter_factor P ξ (shock_memLp hs.law) _ (shock_norm hs.law) (fun j => c*ψ j) hψ
  have hG : Measurable (fun (y : ℤ → ℝ) (t : ℤ) => g t y) := measurable_pi_iff.mpr hg
  have h1 : IndepFun (fun ω t => g t (fun s => ξ s ω)) N P := hN.comp hG measurable_id
  refine h1.congr ?_ (EventuallyEq.refl _ _)
  have hall : ∀ᵐ ω ∂P, ∀ t : ℤ, g t (fun s => ξ s ω) = x t ω := ae_all_iff.mpr fun t => by
    filter_upwards [hgx t, h t] with ω h1 h2
    rw [h2, h1]
  filter_upwards [hall] with ω hω
  exact funext hω

/-- The record and an independent observation have a product law. -/
theorem IsFilter.pair_law [IsProbabilityMeasure P] {hs : GaussianShocks P ξ v} (h : IsFilter P ξ x v c ψ hs)
    (hx : ∀ t, MemLp (x t) 2 P) (hv : 0 < v) (hc : c ≠ 0) (hst : StableTaps φ ψ m) {Y : Type*} [MeasurableSpace Y]
    (N : Ω → Y) (hNm : AEMeasurable N P) (hN : IndepFun (fun ω t => ξ t ω) N P) (n : ℕ) (offset : ℤ) :
    P.map (fun ω => (errorRecord x n offset ω, N ω)) = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (innovationCovariance ψ (c^2*v)))).prod (P.map N) := by
  let rec' : (ℤ → ℝ) → EuclideanSpace ℝ (Fin n) := fun y => WithLp.toLp 2 (fun i : Fin n => y (offset+i.val))
  have hrec : Measurable rec' := by
    apply (WithLp.measurable_toLp 2 _).comp
    exact measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hI : IndepFun (errorRecord x n offset) N P := (h.indep hst N hN).comp hrec measurable_id
  have hxm : AEMeasurable (errorRecord x n offset) P := (WithLp.measurable_toLp 2 _).comp_aemeasurable
    (AEMeasurable.of_eval fun i => (hx _).aestronglyMeasurable.aemeasurable)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hxm hNm).mp hI, h.record_law hv hc hst n offset]

/-- With independent Gaussian news, the record of price changes is centered Gaussian with the covariance of
Revision 31. -/
theorem IsFilter.return_law [IsProbabilityMeasure P] {hs : GaussianShocks P ξ v} (h : IsFilter P ξ x v c ψ hs)
    (hv : 0 < v) (hc : c ≠ 0) (hst : StableTaps φ ψ m) {news : ℤ → Ω → ℝ} {vF : ℝ≥0} (hvF : 0 < vF)
    (hn : GaussianShocks P news vF) (hcross : IndepFun (fun ω t => ξ t ω) (fun ω t => news t ω) P) (n : ℕ)
    (offset : ℤ) :
    P.map (returnRecord x news n offset) = multivariateGaussian (0 : EuclideanSpace ℝ (Fin n))
      (covarianceSection n (observedReturnCovariance (innovationCovariance ψ (c^2*v)) vF)) := by
  have hψ : Summable (fun j => ‖c*ψ j‖) := by simp only [norm_mul]; exact hst.response.mul_left _
  have hvr : (0:ℝ) < v := hv
  have hpos := (causal_record_spectral_margins φ ψ n 0 m (c^2*v) vF hst.pos (by positivity) hvF hst.summable
    hst.response hst.budget hst.zero hst.step).2.1
  have hall : ∀ᵐ ω ∂P, ∀ t : ℤ, x t ω = _ := ae_all_iff.mpr fun t => h t
  have hlawF := actual_observed_return_gaussian_law P (fun t => (shock_memLp hs.law t).toLp (ξ t)) v vF
    (lp_shock_indep hs.law hs.indep) (lp_shock_law hs.law) (fun j => c*ψ j) hψ news hn.indep hn.law n offset
    (by rw [innovationCovariance_scale]; exact hpos.posSemidef)
    (by refine ((h.indep hst _ hcross).congr ?_ (EventuallyEq.refl _ _)).symm
        filter_upwards [hall] with ω hω
        exact funext hω)
  rw [innovationCovariance_scale] at hlawF
  rw [← hlawF]
  apply Measure.map_congr
  filter_upwards [hall] with ω hω
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  simp only [observedReturn, Pi.add_apply, Pi.sub_apply, hω]

end Filter

/-! ## The equilibrium process -/

/-- **A stationary equilibrium of Theorem 5.1 for the population `M`, as a process.** `H t` and `x t` are the dealers'
inventory and the pricing error, square-integrable; `u r t`, an element of `L²(P)`, is the flow per unit of weight of
the groups with memory rate `r`. The three equations hold almost surely at every date; the integrals over the
population are Bochner integrals in `L²(P)`. The second moments of the prices do not grow over time, nor, for almost
every memory rate, do those of the flows. On `M = ∑ i, w i δ_{r i}` this is `Paper1Revision82.StationaryPath` with
the flow `w i * u (r i)` of group `i` (`MeasureStationaryPath.toStationaryPath`). -/
structure MeasureStationaryPath (P : Measure Ω) (M : Measure ℝ) (a k D : ℝ) (ξ H x : ℤ → Ω → ℝ)
    (u : ℝ → ℤ → Lp ℝ 2 P) : Prop where
  memH : ∀ t, MemLp (H t) 2 P
  memx : ∀ t, MemLp (x t) 2 P
  inventory : ∀ t, ∀ᵐ ω ∂P, H (t+1) ω = a*H t ω - (∫ r, u r (t+1) ∂M : Lp ℝ 2 P) ω - ξ (t+1) ω
  price : ∀ t, ∀ᵐ ω ∂P, D*x t ω = -(k*H t ω) + (∫ r, (k/(D-r)*r) • u r t ∂M : Lp ℝ 2 P) ω
  flow : ∀ᵐ r ∂M, ∀ t, ∀ᵐ ω ∂P, u r (t+1) ω = r*u r t ω + x t ω
  bounded : ∃ C : ℝ, ∀ t, (∫ ω, (x t ω)^2 ∂P) ≤ C
  flow_bounded : ∀ᵐ r ∂M, ∃ C : ℝ, ∀ t, (∫ ω, (u r t ω)^2 ∂P) ≤ C

theorem lp_norm_le {P : Measure Ω} (F : Lp ℝ 2 P) (C : ℝ) (hC : (∫ ω, (F ω)^2 ∂P) ≤ C) : ‖F‖ ≤ Real.sqrt C := by
  have h := toLp_norm_le P F (Lp.memLp F) C hC
  rwa [Lp.toLp_coeFn] at h

theorem lp_sq_le {P : Measure Ω} (F : Lp ℝ 2 P) (C : ℝ) (hF : ‖F‖ ≤ C) : (∫ ω, (F ω)^2 ∂P) ≤ C^2 := by
  have h1 : (∫ ω, (F ω)^2 ∂P) = ‖F‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact MeasureTheory.integral_congr_ae (ae_of_all _ fun ω => by simp [pow_two])
  rw [h1]; exact pow_le_pow_left₀ (norm_nonneg _) hF 2

/-- A process solution is a solution in `L²`. -/
theorem MeasureStationaryPath.toMeasurePath {P : Measure Ω} {M : Measure ℝ} {a k D : ℝ} {ξ H x : ℤ → Ω → ℝ}
    {u : ℝ → ℤ → Lp ℝ 2 P} (h : MeasureStationaryPath P M a k D ξ H x u) (hξ : ∀ t, MemLp (ξ t) 2 P) :
    MeasurePath M a k D (fun t => (hξ t).toLp (ξ t)) (fun t => (h.memH t).toLp (H t))
      (fun t => (h.memx t).toLp (x t)) u := by
  refine ⟨fun t => ?_, fun t => ?_, h.flow.mono fun r hr t => ?_⟩
  · apply Lp.ext
    filter_upwards [h.inventory t, (h.memH (t+1)).coeFn_toLp, (h.memH t).coeFn_toLp, (hξ (t+1)).coeFn_toLp,
      Lp.coeFn_sub (a • (h.memH t).toLp (H t) - ∫ r, u r (t+1) ∂M) ((hξ (t+1)).toLp (ξ (t+1))),
      Lp.coeFn_sub (a • (h.memH t).toLp (H t)) (∫ r, u r (t+1) ∂M),
      Lp.coeFn_smul a ((h.memH t).toLp (H t))] with ω e1 e2 e3 e4 e6 e7 e8
    rw [e2, e6, Pi.sub_apply, e7, Pi.sub_apply, e8, Pi.smul_apply, e3, e4, e1, smul_eq_mul]
  · apply Lp.ext
    filter_upwards [h.price t, (h.memH t).coeFn_toLp, (h.memx t).coeFn_toLp, Lp.coeFn_smul D ((h.memx t).toLp (x t)),
      Lp.coeFn_add (-(k • (h.memH t).toLp (H t))) (∫ r, (k/(D-r)*r) • u r t ∂M),
      Lp.coeFn_neg (k • (h.memH t).toLp (H t)), Lp.coeFn_smul k ((h.memH t).toLp (H t))]
      with ω e1 e2 e3 e5 e6 e7 e8
    rw [e5, Pi.smul_apply, e3, e6, Pi.add_apply, e7, Pi.neg_apply, e8, Pi.smul_apply, e2, smul_eq_mul, smul_eq_mul, e1]
  · apply Lp.ext
    filter_upwards [hr t, (h.memx t).coeFn_toLp, Lp.coeFn_add (r • u r t) ((h.memx t).toLp (x t)),
      Lp.coeFn_smul r (u r t)] with ω e1 e4 e5 e6
    rw [e5, Pi.add_apply, e6, Pi.smul_apply, e4, smul_eq_mul, e1]

/-- **The pricing error of every stationary equilibrium for `M` is the causal Gaussian filter of the shocks.** -/
theorem MeasureStationaryPath.isFilter {P : Measure Ω} [IsProbabilityMeasure P] {b m : ℝ} {M : Measure ℝ} {a k D : ℝ}
    {ξ H x : ℤ → Ω → ℝ} {u : ℝ → ℤ → Lp ℝ 2 P} (h : MeasureStationaryPath P M a k D ξ H x u) {v : ℝ≥0}
    (hs : GaussianShocks P ξ v) (hM : Population b M) (hb1 : b < 1) (hD0 : D ≠ 0) (hD : b < D) (hDa : a ≤ D)
    (hroot : D-1+k*stieltjes M D = 0) {ψ : ℕ → ℝ} (hst : StableTaps (measureTap M D a k) ψ m) :
    IsFilter P ξ x v (k/D) ψ hs := by
  intro t
  obtain ⟨C, hC⟩ := h.bounded
  have hf := (h.toMeasurePath (shock_memLp hs.law)).eq_filter hM hb1 hD0 hD hDa hroot
    (fun t => toLp_norm_le P _ (h.memx t) C (hC t))
    (h.flow_bounded.mono fun r hr => hr.imp' Real.sqrt fun C hC t => lp_norm_le _ C (hC t)) hst
    (shock_norm hs.law) t
  have hf' : (h.memx t).toLp (x t) =
      ∑' j : ℕ, ((k/D)*ψ j) • (shock_memLp hs.law (t-(j:ℤ))).toLp (ξ (t-(j:ℤ))) := by
    rw [hf]; exact tsum_congr fun j => by rw [smul_smul, mul_comm]
  rw [← hf']
  exact (h.memx t).coeFn_toLp.symm

/-- **Existence of the process.** The second moments of the flows are bounded uniformly in the memory rate. -/
theorem measureStationaryPath_exists (P : Measure Ω) {b K m : ℝ} {M : Measure ℝ} {a k D : ℝ} (ξ : ℤ → Ω → ℝ)
    (hξ : ∀ t, MemLp (ξ t) 2 P) (hK : ∀ t, ‖(hξ t).toLp (ξ t)‖ ≤ K) (hM : Population b M) (hb1 : b < 1) (hk : k ≠ 0)
    (hD0 : D ≠ 0) (hD : b < D) (hDa : a ≤ D) (hroot : D-1+k*stieltjes M D = 0) {ψ : ℕ → ℝ}
    (hst : StableTaps (measureTap M D a k) ψ m) :
    ∃ (H x : ℤ → Ω → ℝ) (u : ℝ → ℤ → Lp ℝ 2 P), MeasureStationaryPath P M a k D ξ H x u := by
  obtain ⟨H, x, u, hE, C, -, hx, hu⟩ := measurePath_exists hM hb1 hk hD0 hD hDa hroot hst
    (fun t => (hξ t).toLp (ξ t)) hK
  refine ⟨fun t => H t, fun t => x t, u, fun t => Lp.memLp _, fun t => Lp.memLp _, fun t => ?_, fun t => ?_,
    hE.flow.mono fun r hr t => ?_, ⟨C^2, fun t => lp_sq_le _ C (hx t)⟩,
    hM.ae_mem.mono fun r hr => ⟨C^2, fun t => lp_sq_le _ C (hu r hr t)⟩⟩
  · have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hE.inventory t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, (hξ (t+1)).coeFn_toLp,
      Lp.coeFn_sub (a • H t - ∫ r, u r (t+1) ∂M) ((hξ (t+1)).toLp (ξ (t+1))),
      Lp.coeFn_sub (a • H t) (∫ r, u r (t+1) ∂M), Lp.coeFn_smul a (H t)] with ω e1 e4 e6 e7 e8
    rw [e1, e6, Pi.sub_apply, e7, Pi.sub_apply, e8, Pi.smul_apply, e4, smul_eq_mul]
  · have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hE.price t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, Lp.coeFn_smul D (x t),
      Lp.coeFn_add (-(k • H t)) (∫ r, (k/(D-r)*r) • u r t ∂M),
      Lp.coeFn_neg (k • H t), Lp.coeFn_smul k (H t)] with ω e1 e5 e6 e7 e8
    rw [← smul_eq_mul, ← Pi.smul_apply, ← e5, e1, e6, Pi.add_apply, e7, Pi.neg_apply, e8, Pi.smul_apply, smul_eq_mul]
  · have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hr t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, Lp.coeFn_add (r • u r t) (x t), Lp.coeFn_smul r (u r t)]
      with ω e1 e5 e6
    rw [e1, e5, Pi.add_apply, e6, Pi.smul_apply, smul_eq_mul]

/-- A property that holds almost everywhere for an atomic population holds at every atom. -/
theorem atoms_ae {ι : Type*} {s : Finset ι} {w r : ι → ℝ} (hw : ∀ i ∈ s, 0 < w i) {p : ℝ → Prop}
    (hp : ∀ᵐ y ∂(atoms s w r), p y) (i : ι) (hi : i ∈ s) : p (r i) := by
  have h0 : atoms s w r {y | ¬ p y} = 0 := hp
  unfold atoms at h0
  rw [Measure.finsetSum_apply, Finset.sum_eq_zero_iff] at h0
  have h1 := h0 i hi
  rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero, Measure.dirac_apply] at h1
  rcases h1 with h1 | h1
  · exact absurd (ENNReal.ofReal_eq_zero.mp h1) (not_le.mpr (hw i hi))
  · by_contra hn
    rw [Set.indicator_of_mem (show r i ∈ {y | ¬ p y} from hn)] at h1
    simp at h1

/-- **On an atomic population the process is one of Revision 82**: `w i * u (r i)` is the flow of group `i`. -/
theorem MeasureStationaryPath.toStationaryPath {P : Measure Ω} {ι : Type*} {s : Finset ι} {w r : ι → ℝ} {a k D : ℝ}
    {ξ H x : ℤ → Ω → ℝ} {u : ℝ → ℤ → Lp ℝ 2 P} (hw : ∀ i ∈ s, 0 < w i)
    (h : MeasureStationaryPath P (atoms s w r) a k D ξ H x u) :
    StationaryPath P s w r a k D ξ H x (fun i t ω => w i*u (r i) t ω) := by
  have hsum (c : ℝ → ℝ) (t : ℤ) : ((∫ y, c y • u y t ∂(atoms s w r) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ i ∈ s, c (r i)*(w i*u (r i) t ω) := by
    rw [integral_atoms s w r (fun i hi => (hw i hi).le)]
    have h1 := Lp.coeFn_fun_finsetSum s (fun i => w i • c (r i) • u (r i) t)
    have h2 : ∀ᵐ ω ∂P, ∀ i ∈ s, (w i • c (r i) • u (r i) t : Lp ℝ 2 P) ω = c (r i)*(w i*u (r i) t ω) := by
      rw [Filter.eventually_all_finset]
      intro i _
      filter_upwards [Lp.coeFn_smul (w i) (c (r i) • u (r i) t), Lp.coeFn_smul (c (r i)) (u (r i) t)] with ω h3 h4
      rw [h3, Pi.smul_apply, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    filter_upwards [h1, h2] with ω h3 h4
    rw [h3]; exact Finset.sum_congr rfl h4
  obtain ⟨C, hC⟩ := h.bounded
  choose! Cu hCu using fun i (hi : i ∈ s) => atoms_ae hw h.flow_bounded i hi
  have hsq (i : ι) (t : ℤ) : (∫ ω, (w i*u (r i) t ω)^2 ∂P) = (w i)^2*∫ ω, (u (r i) t ω)^2 ∂P := by
    rw [← integral_const_mul]; exact MeasureTheory.integral_congr_ae (ae_of_all _ fun ω => by simp only []; ring)
  refine ⟨h.memH, h.memx, fun i _ t => (Lp.memLp _).const_mul _, fun t => ?_, fun t => ?_, fun i hi t => ?_,
    max C (∑ i ∈ s, (w i)^2*|Cu i|), fun t => (hC t).trans (le_max_left _ _), fun i hi t => ?_⟩
  · have h1 := hsum (fun _ => 1) (t+1)
    simp only [one_smul, one_mul] at h1
    filter_upwards [h.inventory t, h1] with ω e1 e2
    rw [e1, e2]
  · filter_upwards [h.price t, hsum (fun y => k/(D-y)*y) t] with ω e1 e2
    rw [e1, e2]
  · filter_upwards [atoms_ae hw h.flow i hi t] with ω e1
    rw [e1]; ring
  · rw [hsq]
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => (w i)^2*|Cu i|) (fun i _ => by positivity) hi)
    exact mul_le_mul_of_nonneg_left ((hCu i hi t).trans (le_abs_self _)) (sq_nonneg _)

/-! ## The process at fixed impact -/

/-- A stationary solution, for the population `M`, of the closed loop of the main text at fixed impact without probe:
`x_{t+1} = a x_t + κ ∫ (1 - r)⁻¹ y(r, t) dM(r) + e_{t+1}`, `y(r, t+1) = r y(r, t) + (1 - r) x_{t+1}`. `y r t`, an
element of `L²(P)`, is the signal of the groups with memory rate `r`. -/
structure MeasureStationaryLoop (P : Measure Ω) (M : Measure ℝ) (a κ : ℝ) (e x : ℤ → Ω → ℝ)
    (y : ℝ → ℤ → Lp ℝ 2 P) : Prop where
  memx : ∀ t, MemLp (x t) 2 P
  price : ∀ t, ∀ᵐ ω ∂P, x (t+1) ω = a*x t ω + κ*(∫ r, (1/(1-r)) • y r t ∂M : Lp ℝ 2 P) ω + e (t+1) ω
  memory : ∀ᵐ r ∂M, ∀ t, ∀ᵐ ω ∂P, y r (t+1) ω = r*y r t ω + (1-r)*x (t+1) ω
  bounded : ∃ C : ℝ, ∀ t, (∫ ω, (x t ω)^2 ∂P) ≤ C
  signal_bounded : ∀ᵐ r ∂M, ∃ C : ℝ, ∀ t, (∫ ω, (y r t ω)^2 ∂P) ≤ C

/-- **On an atomic population the process is one of Revision 85**: group `i` has gross weight `q_i = w i/(1 - r i)`,
replacement rate `η_i = 1 - r i` and signal `y (r i)`. -/
theorem MeasureStationaryLoop.toStationaryLoop {P : Measure Ω} {ι : Type*} {s : Finset ι} {w r : ι → ℝ} {a κ : ℝ}
    {e x : ℤ → Ω → ℝ} {y : ℝ → ℤ → Lp ℝ 2 P} (hw : ∀ i ∈ s, 0 < w i)
    (h : MeasureStationaryLoop P (atoms s w r) a κ e x y) :
    Paper1Revision85.StationaryLoop P s (fun i => w i/(1-r i)) (fun i => 1-r i) a κ e x (fun i t ω => y (r i) t ω) := by
  have hsum (t : ℤ) : ((∫ z, (1/(1-z)) • y z t ∂(atoms s w r) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω => ∑ i ∈ s, w i/(1-r i)*y (r i) t ω := by
    rw [integral_atoms s w r (fun i hi => (hw i hi).le)]
    have h1 := Lp.coeFn_fun_finsetSum s (fun i => w i • (1/(1-r i)) • y (r i) t)
    have h2 : ∀ᵐ ω ∂P, ∀ i ∈ s, (w i • (1/(1-r i)) • y (r i) t : Lp ℝ 2 P) ω = w i/(1-r i)*y (r i) t ω := by
      rw [Filter.eventually_all_finset]
      intro i _
      filter_upwards [Lp.coeFn_smul (w i) ((1/(1-r i)) • y (r i) t), Lp.coeFn_smul (1/(1-r i)) (y (r i) t)]
        with ω h3 h4
      rw [h3, Pi.smul_apply, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    filter_upwards [h1, h2] with ω h3 h4
    rw [h3]; exact Finset.sum_congr rfl h4
  obtain ⟨C, hC⟩ := h.bounded
  choose! Cy hCy using fun i (hi : i ∈ s) => atoms_ae hw h.signal_bounded i hi
  refine ⟨h.memx, fun i _ t => Lp.memLp _, fun t => ?_, fun i hi t => ?_, max C (∑ i ∈ s, |Cy i|),
    fun t => (hC t).trans (le_max_left _ _), fun i hi t => ?_⟩
  · filter_upwards [h.price t, hsum t] with ω e1 e2
    rw [e1, e2]
  · filter_upwards [atoms_ae hw h.memory i hi t] with ω e1
    rw [e1]; ring
  · refine ((hCy i hi t).trans (le_abs_self _)).trans (le_trans ?_ (le_max_right _ _))
    exact Finset.single_le_sum (f := fun i => |Cy i|) (fun i _ => abs_nonneg _) hi

theorem MeasureStationaryLoop.toMeasureLoopPath {P : Measure Ω} {M : Measure ℝ} {a κ : ℝ} {e x : ℤ → Ω → ℝ}
    {y : ℝ → ℤ → Lp ℝ 2 P} (h : MeasureStationaryLoop P M a κ e x y) (he : ∀ t, MemLp (e t) 2 P) :
    MeasureLoopPath M a κ (fun t => (he t).toLp (e t)) (fun t => (h.memx t).toLp (x t)) y := by
  refine ⟨fun t => ?_, h.memory.mono fun r hr t => ?_⟩
  · apply Lp.ext
    filter_upwards [h.price t, (h.memx (t+1)).coeFn_toLp, (h.memx t).coeFn_toLp, (he (t+1)).coeFn_toLp,
      Lp.coeFn_add (a • (h.memx t).toLp (x t) + κ • ∫ r, (1/(1-r)) • y r t ∂M) ((he (t+1)).toLp (e (t+1))),
      Lp.coeFn_add (a • (h.memx t).toLp (x t)) (κ • ∫ r, (1/(1-r)) • y r t ∂M),
      Lp.coeFn_smul a ((h.memx t).toLp (x t)), Lp.coeFn_smul κ (∫ r, (1/(1-r)) • y r t ∂M)]
      with ω e1 e2 e3 e4 e6 e7 e8 e9
    rw [e2, e6, Pi.add_apply, e7, Pi.add_apply, e8, e9, Pi.smul_apply, Pi.smul_apply, e3, e4, e1, smul_eq_mul,
      smul_eq_mul]
  · apply Lp.ext
    filter_upwards [hr t, (h.memx (t+1)).coeFn_toLp,
      Lp.coeFn_add (r • y r t) ((1-r) • (h.memx (t+1)).toLp (x (t+1))), Lp.coeFn_smul r (y r t),
      Lp.coeFn_smul (1-r) ((h.memx (t+1)).toLp (x (t+1)))] with ω e1 e4 e5 e6 e7
    rw [e5, Pi.add_apply, e6, e7, Pi.smul_apply, Pi.smul_apply, e4, smul_eq_mul, smul_eq_mul, e1]

/-- The price of every stationary solution of the loop is the causal filter of the innovations. -/
theorem MeasureStationaryLoop.isFilter {P : Measure Ω} [IsProbabilityMeasure P] {b m : ℝ} {M : Measure ℝ} {a κ : ℝ}
    {e x : ℤ → Ω → ℝ} {y : ℝ → ℤ → Lp ℝ 2 P} (h : MeasureStationaryLoop P M a κ e x y) {v : ℝ≥0}
    (hs : GaussianShocks P e v) (hM : Population b M) (hb1 : b < 1) {ψ : ℕ → ℝ}
    (hst : StableTaps (measureAR M a κ) ψ m) : IsFilter P e x v 1 ψ hs := by
  intro t
  obtain ⟨C, hC⟩ := h.bounded
  have hf := (h.toMeasureLoopPath (shock_memLp hs.law)).eq_filter hM hb1
    (fun t => toLp_norm_le P _ (h.memx t) C (hC t))
    (h.signal_bounded.mono fun r hr => hr.imp' Real.sqrt fun C hC t => lp_norm_le _ C (hC t)) hst
    (shock_norm hs.law) t
  simp only [one_mul]
  rw [← hf]
  exact (h.memx t).coeFn_toLp.symm

/-- **Existence for the loop.** -/
theorem measureStationaryLoop_exists (P : Measure Ω) {b K m : ℝ} {M : Measure ℝ} {a κ : ℝ} (e : ℤ → Ω → ℝ)
    (he : ∀ t, MemLp (e t) 2 P) (hK : ∀ t, ‖(he t).toLp (e t)‖ ≤ K) (hM : Population b M) (hb1 : b < 1) {ψ : ℕ → ℝ}
    (hst : StableTaps (measureAR M a κ) ψ m) :
    ∃ (x : ℤ → Ω → ℝ) (y : ℝ → ℤ → Lp ℝ 2 P), MeasureStationaryLoop P M a κ e x y := by
  obtain ⟨x, y, hE, C, hx, hy⟩ := measureLoopPath_exists hM hb1 hst (fun t => (he t).toLp (e t)) hK
  refine ⟨fun t => x t, y, fun t => Lp.memLp _, fun t => ?_, hE.memory.mono fun r hr t => ?_,
    ⟨C^2, fun t => lp_sq_le _ C (hx t)⟩, hM.ae_mem.mono fun r hr => ⟨C^2, fun t => lp_sq_le _ C (hy r hr t)⟩⟩
  · have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hE.price t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, (he (t+1)).coeFn_toLp,
      Lp.coeFn_add (a • x t + κ • ∫ r, (1/(1-r)) • y r t ∂M) ((he (t+1)).toLp (e (t+1))),
      Lp.coeFn_add (a • x t) (κ • ∫ r, (1/(1-r)) • y r t ∂M), Lp.coeFn_smul a (x t),
      Lp.coeFn_smul κ (∫ r, (1/(1-r)) • y r t ∂M)] with ω e1 e4 e6 e7 e8 e9
    rw [e1, e6, Pi.add_apply, e7, Pi.add_apply, e8, e9, Pi.smul_apply, Pi.smul_apply, e4, smul_eq_mul, smul_eq_mul]
  · have e0 := congrArg (fun z : Lp ℝ 2 P => (z : Ω → ℝ)) (hr t)
    filter_upwards [Filter.EventuallyEq.of_eq e0, Lp.coeFn_add (r • y r t) ((1-r) • x (t+1)), Lp.coeFn_smul r (y r t),
      Lp.coeFn_smul (1-r) (x (t+1))] with ω e1 e5 e6 e7
    rw [e1, e5, Pi.add_apply, e6, e7, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

end Law

end Paper1Revision92
