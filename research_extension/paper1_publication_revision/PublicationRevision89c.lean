import PublicationRevision89b
import PublicationRevision82
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli

/-!
# Paper 1, Revision 89c: stationary economies

The inventory economy on the whole time line, and its relation to Schur stability (Main Theorem 5.1(i)).

* `Shocks`: i.i.d. pairs of news and flow shocks with independent Gaussian components.
* `StationaryEconomy`: inventory, pricing error and group flows that satisfy inventory accounting, the groups' rules and
  the pricing law at every date, are known to the dealers when the paper says so, are square integrable, and have a
  joint law that does not change under shifts of time. The next shocks are independent of what the dealers know.
* `schur_of_economy`: if such an economy exists, the state dynamics are Schur stable (necessity).
* `conv`, `conv_hasSum`: sums of responses to current and past flow shocks, used in Revision 89d for existence,
  uniqueness and invariance.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology NNReal ENNReal

namespace Paper1Revision89

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {K : ℕ}

/-- News `ΔF_t ∼ N(0, σ_F²)` and flow shocks `ξ_t ∼ N(0, σ_ξ²)`, mutually independent and i.i.d. over time. -/
structure Shocks (E : Dealers) (P : Measure Ω) (news ξ : ℤ → Ω → ℝ) : Prop where
  meas : ∀ t, Measurable (fun ω => (news t ω, ξ t ω))
  law : ∀ t, P.map (fun ω => (news t ω, ξ t ω)) = shockLaw E
  indep : iIndepFun (fun t ω => (news t ω, ξ t ω)) P

theorem measurable_mkState {Ω' : Type*} {𝓖 : MeasurableSpace Ω'} {H : Ω' → ℝ} {v : Fin K → Ω' → ℝ}
    (hH : Measurable H) (hv : ∀ i, Measurable (v i)) : Measurable (fun ω => mkState (H ω) (fun i => v i ω)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  cases i with
  | none => exact hH
  | some j => exact hv j

/-- News, flow shock, inventory, pricing error and next trades at every date. -/
def record (news ξ H x : ℤ → Ω → ℝ) (u : Fin K → ℤ → Ω → ℝ) (ω : Ω) (t : ℤ) : ℝ × ℝ × ℝ × ℝ × (Fin K → ℝ) :=
  (news t ω, ξ t ω, H t ω, x t ω, fun i => u i (t+1) ω)

/-- **A stationary economy with a linear pricing law.** `𝓕 t` is what the dealers know at date `t`. -/
structure StationaryEconomy (E : Dealers) (w r : Fin K → ℝ) (κ : ℝ) (β : Fin K → ℝ) (P : Measure Ω)
    (𝓕 : Filtration ℤ m₀) (news ξ H x : ℤ → Ω → ℝ) (u : Fin K → ℤ → Ω → ℝ) : Prop where
  shocks : Shocks E P news ξ
  /-- The next shocks are independent of what the dealers know. -/
  shock_new : ∀ t, Indep (MeasurableSpace.comap (fun ω => (news (t+1) ω, ξ (t+1) ω)) inferInstance) (𝓕 t) P
  /-- Current shocks, inventory, the pricing error and the groups' next trades are known. -/
  shock_known : ∀ t, Measurable[𝓕 t] (fun ω => (news t ω, ξ t ω))
  H_known : ∀ t, Measurable[𝓕 t] (H t)
  x_known : ∀ t, Measurable[𝓕 t] (x t)
  u_known : ∀ i t, Measurable[𝓕 t] (u i (t+1))
  /-- `H_{t+1} = ā H_t - Y_{t+1}` with `Y_{t+1} = ∑ u_{i,t+1} + ξ_{t+1}`. -/
  inventory : ∀ t, ∀ᵐ ω ∂P, H (t+1) ω = nextInventory E.ab (H t ω) (fun i => u i (t+1) ω) (ξ (t+1) ω)
  /-- `u_{i,t+1} = r_i u_{i,t} + w_i x_t`. -/
  flow : ∀ t, ∀ᵐ ω ∂P, (fun i => u i (t+1) ω) = nextTrades w r (fun i => u i t ω) (x t ω)
  /-- The pricing law at the current state. -/
  price : ∀ t, ∀ᵐ ω ∂P, x t ω = lawPrice κ β (H t ω) (fun i => u i (t+1) ω)
  sqH : ∀ t, MemLp (H t) 2 P
  squ : ∀ i t, MemLp (u i t) 2 P
  /-- Strict stationarity. -/
  stationary : ∀ s : ℤ, P.map (fun ω t => record news ξ H x u ω (t+s)) = P.map (record news ξ H x u)

namespace StationaryEconomy

variable {E : Dealers} {w r β : Fin K → ℝ} {κ : ℝ} {P : Measure Ω} {𝓕 : Filtration ℤ m₀} {news ξ H x : ℤ → Ω → ℝ}
  {u : Fin K → ℤ → Ω → ℝ}

/-- The state `(H_t, u_{·,t+1})` along the path. -/
def state (H : ℤ → Ω → ℝ) (u : Fin K → ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : Option (Fin K) → ℝ :=
  mkState (H t ω) (fun i => u i (t+1) ω)

theorem record_measurable (h : StationaryEconomy E w r κ β P 𝓕 news ξ H x u) (t : ℤ) :
    Measurable (fun ω => record news ξ H x u ω t) := by
  have h1 := h.shocks.meas t
  have h2 := (h.H_known t).mono (𝓕.le t) le_rfl
  have h3 := (h.x_known t).mono (𝓕.le t) le_rfl
  have h4 : Measurable (fun ω i => u i (t+1) ω) :=
    measurable_pi_iff.mpr fun i => (h.u_known i t).mono (𝓕.le t) le_rfl
  exact h1.fst.prodMk (h1.snd.prodMk (h2.prodMk (h3.prodMk h4)))

/-- Moments of the current record do not depend on the date. -/
theorem moment_const (h : StationaryEconomy E w r κ β P 𝓕 news ξ H x u) (G : ℝ × ℝ × ℝ × ℝ × (Fin K → ℝ) → ℝ)
    (hG : Measurable G) (t : ℤ) :
    ∫ ω, G (record news ξ H x u ω t) ∂P = ∫ ω, G (record news ξ H x u ω 0) ∂P := by
  have hm (s : ℤ) : Measurable (fun ω t => record news ξ H x u ω (t+s)) :=
    measurable_pi_iff.mpr fun t => h.record_measurable (t+s)
  have hm0 : Measurable (record news ξ H x u) := measurable_pi_iff.mpr fun t => h.record_measurable t
  have hG0 : Measurable (fun y : ℤ → ℝ × ℝ × ℝ × ℝ × (Fin K → ℝ) => G (y 0)) := hG.comp (measurable_pi_apply 0)
  have h1 : ∫ y, G (y 0) ∂(P.map (fun ω τ => record news ξ H x u ω (τ+t))) =
      ∫ y, G (y 0) ∂(P.map (record news ξ H x u)) := by rw [h.stationary t]
  rw [integral_map (hm t).aemeasurable hG0.aestronglyMeasurable,
    integral_map hm0.aemeasurable hG0.aestronglyMeasurable] at h1
  simpa only [zero_add] using h1

theorem state_memLp (h : StationaryEconomy E w r κ β P 𝓕 news ξ H x u) (t : ℤ) (i : Option (Fin K)) :
    MemLp (fun ω => state H u t ω i) 2 P := by
  cases i with
  | none => exact h.sqH t
  | some j => exact h.squ j (t+1)

theorem state_known (h : StationaryEconomy E w r κ β P 𝓕 news ξ H x u) (t : ℤ) :
    Measurable[𝓕 t] (state H u t) := measurable_mkState (h.H_known t) fun i => h.u_known i t

/-- The next pricing error along the path. -/
theorem next_price {D : ℝ} (h : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕 news ξ H x u)
    (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i) (hroot : D = 1-κ*∑ i, w i/(D-r i)) (t : ℤ) :
    ∀ᵐ ω ∂P, x (t+1) ω = priceMean κ D E.ab r (state H u t ω) + κ/D*ξ (t+1) ω := by
  filter_upwards [h.inventory t, h.flow (t+1), h.price (t+1)] with ω h1 h2 h3
  rw [h1, h2] at h3
  exact price_next hD0 hDr hroot h3

/-- The state along the path moves by the transition plus the flow shock. -/
theorem state_next {D : ℝ} (h : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕 news ξ H x u)
    (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i) (hroot : D = 1-κ*∑ i, w i/(D-r i)) (t : ℤ) :
    ∀ᵐ ω ∂P, state H u (t+1) ω = stateR κ D E.ab w r (state H u t ω) + ξ (t+1) ω • shockR κ D w := by
  filter_upwards [h.inventory t, h.flow (t+1), h.next_price hD0 hDr hroot t] with ω h1 h2 h3
  unfold state
  rw [h1, h2, h3]
  exact state_step κ D E.ab (H t ω) (ξ (t+1) ω) w r _

end StationaryEconomy

theorem Shocks.shock_memLp {E : Dealers} {P : Measure Ω} {news ξ : ℤ → Ω → ℝ} (h : Shocks E P news ξ) (t : ℤ) :
    HasLaw (ξ t) (gaussianReal 0 (sqNN E.sX)) P := by
  refine ⟨(h.meas t).snd.aemeasurable, ?_⟩
  change P.map (Prod.snd ∘ fun ω => (news t ω, ξ t ω)) = _
  rw [← Measure.map_map measurable_snd (h.meas t), h.law t]
  unfold shockLaw
  exact measurePreserving_snd.map_eq

/-- **Necessity of Schur stability.** A stationary economy with square-integrable inventory and trades can exist only if
the state dynamics are Schur stable: a mode with `‖ζ‖ ≥ 1` is excited by each flow shock, so its second moment would
grow by at least a fixed amount at every date. -/
theorem schur_of_economy {E : Dealers} {w r : Fin K → ℝ} {κ D : ℝ} (hκ : κ ≠ 0) (hD0 : D ≠ 0) (hDr : ∀ i, D ≠ r i)
    (hr : ∀ i, |r i| < 1) (hroot : D = 1-κ*∑ i, w i/(D-r i)) {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℤ m₀} {news ξ H x : ℤ → Ω → ℝ} {u : Fin K → ℤ → Ω → ℝ}
    (h : StationaryEconomy E w r κ (printedLoad κ D r) P 𝓕 news ξ H x u) : SchurStable κ D E.ab w r := by
  classical
  intro ζ he
  by_contra hζ'
  have hζ := not_lt.mp hζ'
  obtain ⟨φ, hφ, hφb⟩ := unstable_mode_is_excited hκ hD0 hr hζ he
  set b := φ (Paper1Revision67.shockVec κ D w) with hb
  let y : ℤ → Ω → ℂ := fun t ω => φ (castC (StationaryEconomy.state H u t ω))
  have hφsum : ∀ z : Option (Fin K) → ℂ, φ z = ∑ i, z i*φ (Pi.single i 1) := fun z => by
    rw [LinearMap.pi_apply_eq_sum_univ φ z]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  have hstep : ∀ᵐ ω ∂P, y 1 ω = ζ*y 0 ω + (ξ 1 ω : ℂ)*b := by
    filter_upwards [h.state_next hD0 hDr hroot 0] with ω hω
    simp only [y]
    rw [zero_add] at hω
    rw [hω, ← hφ, ← castC_state, hb, ← castC_shock, ← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    funext i
    simp only [castC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  have hyL (t : ℤ) : MemLp (y t) 2 P := by
    have e : y t = fun ω => ∑ i, castC (StationaryEconomy.state H u t ω) i*φ (Pi.single i 1) :=
      funext fun ω => hφsum _
    rw [e]
    refine memLp_finsetSum _ fun i _ => ?_
    exact (h.state_memLp t i).ofReal.mul_const _
  have hyint (t : ℤ) : Integrable (fun ω => ‖y t ω‖^2) P := (hyL t).integrable_norm_pow (by norm_num)
  have hφc : Continuous φ := φ.continuous_of_finiteDimensional
  have hcast : Measurable (castC : (Option (Fin K) → ℝ) → Option (Fin K) → ℂ) := by unfold castC; fun_prop
  have hconst : ∫ ω, ‖y 1 ω‖^2 ∂P = ∫ ω, ‖y 0 ω‖^2 ∂P := by
    have hmk : Measurable (fun p : ℝ × ℝ × ℝ × ℝ × (Fin K → ℝ) => mkState p.2.2.1 p.2.2.2.2) :=
      measurable_mkState (v := fun i (p : ℝ × ℝ × ℝ × ℝ × (Fin K → ℝ)) => p.2.2.2.2 i) (by fun_prop)
        (fun i => by fun_prop)
    exact h.moment_const (fun p => ‖φ (castC (mkState p.2.2.1 p.2.2.2.2))‖^2)
      ((hφc.measurable.comp (hcast.comp hmk)).norm.pow_const 2) 1
  -- the cross term
  let g : Ω → ℝ := fun ω => (ζ*y 0 ω*(starRingEnd ℂ) b).re
  have hyk : Measurable[𝓕 0] (y 0) := (hφc.measurable.comp hcast).comp (h.state_known 0)
  have hgk : Measurable[𝓕 0] g := Complex.measurable_re.comp ((hyk.const_mul ζ).mul_const _)
  have hgL : MemLp g 2 P := (((hyL 0).const_mul ζ).mul_const ((starRingEnd ℂ) b)).re
  have hξL : MemLp (ξ 1) 2 P := Paper1Revision82.shock_memLp (P := P) (ξ := ξ) (fun t => h.shocks.shock_memLp t) 1
  have hind : IndepFun (ξ 1) g P := by
    rw [IndepFun_iff_Indep]
    have h1 := h.shock_new 0
    rw [zero_add] at h1
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h1 hgk.comap_le) ?_
    exact ((comap_measurable (fun ω => (news 1 ω, ξ 1 ω))).snd).comap_le
  have hcross : ∫ ω, ξ 1 ω*g ω ∂P = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral hξL.aestronglyMeasurable hgL.aestronglyMeasurable,
      (h.shocks.shock_memLp 1).integral_eq, integral_id_gaussianReal, zero_mul]
  have hξ2 : ∫ ω, (ξ 1 ω)^2 ∂P = E.sX^2 := by
    have h1 : ∫ ω, ξ 1 ω ∂P = 0 := by rw [(h.shocks.shock_memLp 1).integral_eq, integral_id_gaussianReal]
    rw [← variance_of_integral_eq_zero hξL.aestronglyMeasurable.aemeasurable h1, (h.shocks.shock_memLp 1).variance_eq]
    exact variance_fun_id_gaussianReal
  have hexp : ∀ᵐ ω ∂P, ‖y 1 ω‖^2 = ‖ζ‖^2*‖y 0 ω‖^2 + 2*(ξ 1 ω*g ω) + ‖b‖^2*(ξ 1 ω)^2 := by
    filter_upwards [hstep] with ω hω
    rw [hω]
    simp only [g, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have hi2 : Integrable (fun ω => ξ 1 ω*g ω) P := hξL.integrable_mul hgL
  have hi12 : Integrable (fun ω => ‖ζ‖^2*‖y 0 ω‖^2 + 2*(ξ 1 ω*g ω)) P :=
    ((hyint 0).const_mul _).add (hi2.const_mul 2)
  have hsum : ∫ ω, ‖y 1 ω‖^2 ∂P = ‖ζ‖^2*∫ ω, ‖y 0 ω‖^2 ∂P + ‖b‖^2*E.sX^2 := by
    rw [integral_congr_ae hexp, integral_add hi12
      (hξL.integrable_sq.const_mul _), integral_add ((hyint 0).const_mul _) (hi2.const_mul 2), integral_const_mul,
      integral_const_mul, integral_const_mul, hcross, hξ2]
    ring
  have hnn : 0 ≤ ∫ ω, ‖y 0 ω‖^2 ∂P := integral_nonneg fun ω => by positivity
  have hζ2 : 1 ≤ ‖ζ‖^2 := one_le_pow₀ hζ
  have hpos : 0 < ‖b‖^2*E.sX^2 := by have := norm_pos_iff.mpr hφb; have := E.X0; positivity
  rw [hconst] at hsum
  nlinarith [mul_nonneg (sub_nonneg.mpr hζ2) hnn]

/-! ### Causal filters of the flow shocks -/

/-- The news and flow shocks as one path. -/
def shockPath (news ξ : ℤ → Ω → ℝ) (ω : Ω) : ℤ → ℝ × ℝ := fun s => (news s ω, ξ s ω)

/-- The sum of responses `∑_n c_n ξ_{t-n}` as a limit of partial sums. -/
noncomputable def conv (c : ℕ → ℝ) (y : ℤ → ℝ × ℝ) (t : ℤ) : ℝ :=
  limUnder atTop (fun N : ℕ => ∑ n ∈ Finset.range N, c n*(y (t-(n:ℤ))).2)

theorem conv_shift (c : ℕ → ℝ) (y : ℤ → ℝ × ℝ) (s t : ℤ) : conv c (fun τ => y (τ+s)) t = conv c y (t+s) := by
  unfold conv
  congr 1
  funext N
  refine Finset.sum_congr rfl fun n _ => ?_
  change c n*(y (t-(n:ℤ)+s)).2 = _
  rw [show t-(n:ℤ)+s = t+s-n by ring]

/-- The filter at date `t` is known at date `t`. -/
theorem conv_known {𝓖 : MeasurableSpace Ω} (c : ℕ → ℝ) (y : Ω → ℤ → ℝ × ℝ) (t : ℤ)
    (hy : ∀ s ≤ t, Measurable[𝓖] (fun ω => y ω s)) : Measurable[𝓖] (fun ω => conv c (y ω) t) := by
  unfold conv
  refine (StronglyMeasurable.limUnder fun N => ?_).measurable
  refine Measurable.stronglyMeasurable (Finset.measurable_sum _ fun n _ => ?_)
  exact (hy _ (by omega)).snd.const_mul (c n)

theorem HasSum.conv_eq {c : ℕ → ℝ} {y : ℤ → ℝ × ℝ} {t : ℤ} {S : ℝ} (h : HasSum (fun n : ℕ => c n*(y (t-(n:ℤ))).2) S) :
    conv c y t = S := h.tendsto_sum_nat.limUnder_eq

/-- With summable coefficients the partial sums converge absolutely for almost every path, and the sum is square
integrable. -/
theorem conv_hasSum {E : Dealers} {P : Measure Ω} [IsProbabilityMeasure P] {news ξ : ℤ → Ω → ℝ}
    (h : Shocks E P news ξ) {c : ℕ → ℝ} (hc : Summable (fun n => ‖c n‖)) (t : ℤ) :
    (∀ᵐ ω ∂P, HasSum (fun n : ℕ => c n*ξ (t-(n:ℤ)) ω) (conv c (shockPath news ξ ω) t)) ∧
      MemLp (fun ω => conv c (shockPath news ξ ω) t) 2 P := by
  have hl := fun s => h.shock_memLp s
  have hs := (Paper1Revision29.innovation_filter_L2 P
    (fun s => (Paper1Revision82.shock_memLp hl s).toLp (ξ s)) c _ hc (Paper1Revision82.shock_norm hl) t).2
  have hall : ∀ᵐ ω ∂P, ∀ s : ℤ, ((Paper1Revision82.shock_memLp hl s).toLp (ξ s) : Ω → ℝ) ω = ξ s ω :=
    ae_all_iff.mpr fun s => (Paper1Revision82.shock_memLp hl s).coeFn_toLp
  have h1 : ∀ᵐ ω ∂P, HasSum (fun n : ℕ => c n*ξ (t-(n:ℤ)) ω)
      ((∑' j : ℕ, c j • (Paper1Revision82.shock_memLp hl (t-(j:ℤ))).toLp (ξ (t-(j:ℤ))) : Lp ℝ 2 P) ω) := by
    filter_upwards [hs, hall] with ω h1 h2
    simpa only [h2] using h1
  have h2 : ∀ᵐ ω ∂P, conv c (shockPath news ξ ω) t =
      (∑' j : ℕ, c j • (Paper1Revision82.shock_memLp hl (t-(j:ℤ))).toLp (ξ (t-(j:ℤ))) : Lp ℝ 2 P) ω := by
    filter_upwards [h1] with ω hω
    exact HasSum.conv_eq (y := shockPath news ξ ω) hω
  refine ⟨?_, (Lp.memLp _).ae_eq (h2.mono fun ω hω => hω.symm)⟩
  filter_upwards [h1, h2] with ω h3 h4
  rw [h4]; exact h3

end Paper1Revision89
