import PublicationRevision53b
import PublicationRevision95d6

/-!
# Paper 1, Revision 95D, part 11: Theorems T8.1 and T8.2

* `appendix_T8_1`: the Gaussian chain rule, the excess forecast error and the testing threshold in `[0, ∞]`, with no
  finiteness assumption; `appendix_T8_1_mixture`: the mixture regret, with the convergence of the mixture derived.
* `appendix_T8_2_i`: equal information sets and equal optimal forecasts.
* `appendix_T8_2_ii_oracle`, `appendix_T8_2_ii_projection`: the oracle risk and the bound on the excess risk of the best
  order-`L` linear projection. The displayed limit for the fitted predictor is the cited theorem of Ing and Wei (2005)
  and is not proved here.
-/

open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Topology NNReal ENNReal

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

open Paper1Revision82 (toLp_norm_le)
open Paper1Revision85 (StationaryLoop LoopPath loop_taps)
open Paper1Revision40 (passiveAR)

/-! ### Theorem T8.1 -/

section Dual

open Paper1Revision53a Paper1Revision53b CurrentMM

variable {I : Type} [MeasurableSpace I]

/-- **Theorem T8.1.** Two causal flow maps `F, F'`, common known impact `κ` and mean part `b`, common observed initial
information, independent `N(0, σ²)` news and a common predictable, possibly randomized, probe policy. With
`V_t = κ² E_P (F(h_t) - F'(h_t))²` and `Λ_T = σ^{-2} ∑_{t<T} V_t` in `[0, ∞]`: `V_t` is the excess mean squared error
of the alternative conditional mean, whose own error is `σ²`; `KL(P_T ‖ P'_T) = Λ_T/2`; and a test, randomized or
not, with both errors below `1/4` forces `Λ_T > 1`. Nothing is assumed finite. -/
theorem appendix_T8_1 (μ0 : Measure I) [IsProbabilityMeasure μ0] (σ2 : ℝ≥0) (hσ : σ2 ≠ 0) (κc : ℝ)
    (b F F' : (t : ℕ) → Hist I (ℝ × ℝ) t → ℝ) (hb : ∀ t, Measurable (b t)) (hF : ∀ t, Measurable (F t))
    (hF' : ∀ t, Measurable (F' t)) (ρ : (t : ℕ) → Kernel (Hist I (ℝ × ℝ) t) ℝ) [∀ t, IsMarkovKernel (ρ t)] (T : ℕ) :
    let P := probeLaw μ0 (gaussianReal 0 σ2) κc b F hb hF ρ
    let P' := probeLaw μ0 (gaussianReal 0 σ2) κc b F' hb hF' ρ
    let V : ℕ → ℝ≥0∞ := fun t => ENNReal.ofReal (κc^2)*∫⁻ h, ENNReal.ofReal ((F t h-F' t h)^2) ∂(P t)
    let Λ : ℝ≥0∞ := (σ2:ℝ≥0∞)⁻¹*∑ t ∈ Finset.range T, V t
    (∀ t, ∫⁻ p, ENNReal.ofReal ((p.2.2-(b t p.1+κc*(F' t p.1+p.2.1)))^2) ∂(P (t+1)) = σ2+V t ∧
        ∫⁻ p, ENNReal.ofReal ((p.2.2-(b t p.1+κc*(F t p.1+p.2.1)))^2) ∂(P (t+1)) = σ2) ∧
      klDiv (P T) (P' T) = Λ/2 ∧
      ∀ φ : Hist I (ℝ × ℝ) T → ℝ, Measurable φ → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
        ∫ x, φ x ∂(P T) < 1/4 → ∫ x, (1-φ x) ∂(P' T) < 1/4 → 1 < Λ := by
  intro P P' V Λ
  obtain ⟨h1, h2, -⟩ := thm_S15_1_ennreal μ0 σ2 hσ κc b F F' hb hF hF' ρ T
  have hσ' : (0:ℝ) < σ2 := by exact_mod_cast pos_iff_ne_zero.mpr hσ
  have hV (t : ℕ) : ∫⁻ h, ENNReal.ofReal ((κc*(F t h-F' t h))^2) ∂(P t) = V t := by
    simp only [V]
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun h => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
  have hkl : klDiv (P T) (P' T) = Λ/2 := by
    rw [h2]
    simp only [Λ]
    rw [Finset.mul_sum, ENNReal.div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hV t, ← mul_assoc, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun h => ?_
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_coe_nnreal,
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
    simp
  refine ⟨fun t => ?_, hkl, fun φ hφ h0 h1' ha hb' => ?_⟩
  · obtain ⟨e1, e2⟩ := h1 t
    rw [e2, ENNReal.ofReal_coe_nnreal] at e1
    refine ⟨?_, by rw [e2, ENNReal.ofReal_coe_nnreal]⟩
    rw [e1]; exact congrArg _ (hV t)
  · have ha0 : 0 ≤ ∫ x, φ x ∂(P T) := integral_nonneg h0
    have hb0 : 0 ≤ ∫ x, (1-φ x) ∂(P' T) := integral_nonneg fun x => sub_nonneg.mpr (h1' x)
    have hpin := kl_lower_bound_randomized_test (P T) (P' T) φ hφ h0 h1' _ _ (by linarith) le_rfl le_rfl
    rw [hkl] at hpin
    have h3 : ENNReal.ofReal (1/2) < Λ/2 := by
      refine lt_of_lt_of_le ?_ hpin
      rw [ENNReal.ofReal_lt_ofReal_iff (by nlinarith)]; nlinarith
    have h4 : ENNReal.ofReal (1/2) = 1/2 := by
      rw [ENNReal.ofReal_div_of_pos two_pos]; simp
    rw [h4] at h3
    exact (ENNReal.div_lt_div_iff_left (by simp) (by simp)).mp h3

/-- **Theorem T8.1, the mixture.** A countable family of candidate densities (with respect to any measure `μ`, each with
integral at most one) and prior weights `π_i ≥ 0` of total one, `π_* > 0` on the truth. At every path at which the
mixture `q = ∑ π_i p_i` is finite, and it is finite at almost every path, `log p_* - log q ≤ log (1/π_*)` where `p_*
> 0`. -/
theorem appendix_T8_1_mixture {X ι : Type*} [MeasurableSpace X] [Countable ι] (μ : Measure X) (p : ι → X → ℝ)
    (hm : ∀ i, Measurable (p i)) (hp : ∀ i x, 0 ≤ p i x) (hint : ∀ i, ∫⁻ x, ENNReal.ofReal (p i x) ∂μ ≤ 1) (π : ι → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hsum : HasSum π 1) (j : ι) (hj : 0 < π j) :
    (∀ᵐ x ∂μ, Summable fun i => π i*p i x) ∧ ∀ x, (Summable fun i => π i*p i x) → 0 < p j x →
      Real.log (p j x)-Real.log (∑' i, π i*p i x) ≤ Real.log (1/π j) := by
  refine ⟨?_, fun x hx hpx => mixture_regret π (fun i => p i x) j hπ (fun i => hp i x) hx hj hpx⟩
  have h1 : ∫⁻ x, ∑' i, ENNReal.ofReal (π i*p i x) ∂μ ≤ 1 := by
    rw [lintegral_tsum fun i => ((hm i).const_mul _).ennreal_ofReal.aemeasurable]
    calc _ ≤ ∑' i, ENNReal.ofReal (π i) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          simp_rw [ENNReal.ofReal_mul (hπ i)]
          rw [lintegral_const_mul _ (hm i).ennreal_ofReal]
          exact mul_le_of_le_one_right' (hint i)
      _ = 1 := by rw [← ENNReal.ofReal_tsum_of_nonneg hπ hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]
  have h2 := ae_lt_top (Measurable.tsum fun i => ((hm i).const_mul (π i)).ennreal_ofReal)
    (ne_top_of_le_ne_top ENNReal.one_ne_top h1)
  filter_upwards [h2] with x hx
  have h3 := ENNReal.summable_toReal hx.ne
  refine h3.congr fun i => ENNReal.toReal_ofReal (mul_nonneg (hπ i) (hp i x))

end Dual

/-! ### Theorem T8.2(i) -/

section Known

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- The price record up to date `t`, as a σ-algebra. -/
@[instance_reducible] def priceInfo (x : ℕ → Ω → ℝ) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ s ∈ Finset.range (t+1), MeasurableSpace.comap (x s) inferInstance

/-- The record of prices and tagged flows `q_i y_{i,s}` up to date `t`. -/
@[instance_reducible] def flowInfo (x : ℕ → Ω → ℝ) (u : ι → ℕ → Ω → ℝ) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ s ∈ Finset.range (t+1), (MeasurableSpace.comap (x s) inferInstance ⊔
    ⨆ i, MeasurableSpace.comap (u i s) inferInstance)

theorem measurable_priceInfo (x : ℕ → Ω → ℝ) {s t : ℕ} (h : s ≤ t) : Measurable[priceInfo x t] (x s) := by
  refine Measurable.mono (comap_measurable (x s)) ?_ le_rfl
  exact le_iSup₂_of_le s (by simp; omega) le_rfl

/-- **Theorem T8.2(i).** Known `(a, κ, q_i, r_i)`, zero states before date zero, and news with mean zero, variance `σ²`
and independent of the price record up to the previous date. The flows add nothing to the prices (`𝒞_t = 𝒫_t`), the
optimal forecast given either record is `a x_t + κ ∑_{m ≤ t} k_m x_{t-m}`, and its mean squared error is `σ²`. -/
theorem appendix_T8_2_i (P : Measure Ω) [IsProbabilityMeasure P] (a κ v : ℝ) (q r : ι → ℝ) (x e : ℕ → Ω → ℝ)
    (y : ι → ℕ → Ω → ℝ) (hx0 : MemLp (x 0) 2 P) (hxm : Measurable (x 0)) (hem : ∀ t, Measurable (e t))
    (heL : ∀ t, MemLp (e t) 2 P) (hmean : ∀ t, ∫ ω, e t ω ∂P = 0) (hvar : ∀ t, ∫ ω, e t ω^2 ∂P = v)
    (hind : ∀ t, Indep (MeasurableSpace.comap (e (t+1)) inferInstance) (priceInfo x t) P)
    (hy0 : ∀ i ω, y i 0 ω = (1-r i)*x 0 ω) (hy : ∀ i t ω, y i (t+1) ω = r i*y i t ω+(1-r i)*x (t+1) ω)
    (hx : ∀ t ω, x (t+1) ω = a*x t ω+κ*∑ i, q i*y i t ω+e (t+1) ω) (t : ℕ) :
    let f : Ω → ℝ := fun ω => a*x t ω+κ*∑ m ∈ Finset.range (t+1), (∑ i, q i*(1-r i)*r i^m)*x (t-m) ω
    flowInfo x (fun i s ω => q i*y i s ω) t = priceInfo x t ∧
      P[x (t+1) | priceInfo x t] =ᵐ[P] f ∧ P[x (t+1) | flowInfo x (fun i s ω => q i*y i s ω) t] =ᵐ[P] f ∧
      ∫ ω, (x (t+1) ω-f ω)^2 ∂P = v := by
  intro f
  -- the signals are functions of the prices
  have hyx (i : ι) (s : ℕ) (ω : Ω) : y i s ω = ∑ m ∈ Finset.range (s+1), (1-r i)*r i^m*x (s-m) ω := by
    induction s with
    | zero => rw [hy0]; simp
    | succ s ih =>
      rw [hy, ih, Finset.sum_range_succ' _ (s+1), Finset.mul_sum]
      simp only [pow_zero, mul_one, Nat.sub_zero]
      congr 1
      exact Finset.sum_congr rfl fun m _ => by rw [Nat.add_sub_add_right]; ring
  have hyM (i : ι) {s : ℕ} (hs : s ≤ t) : Measurable[priceInfo x t] (y i s) := by
    have : y i s = fun ω => ∑ m ∈ Finset.range (s+1), (1-r i)*r i^m*x (s-m) ω := funext (hyx i s)
    rw [this]
    exact Finset.measurable_fun_sum _ fun m _ => (measurable_priceInfo x (by omega)).const_mul _
  have hinfo : flowInfo x (fun i s ω => q i*y i s ω) t = priceInfo x t := by
    refine le_antisymm (iSup₂_le fun s hs => sup_le ?_ (iSup_le fun i => ?_)) (iSup₂_mono fun s _ => le_sup_left)
    · exact (measurable_priceInfo x (by simpa [Nat.lt_succ_iff] using hs)).comap_le
    · exact ((hyM i (by simpa [Nat.lt_succ_iff] using hs)).const_mul (q i)).comap_le
  have hxall (s : ℕ) : Measurable (x s) ∧ MemLp (x s) 2 P := by
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      cases s with
      | zero => exact ⟨hxm, hx0⟩
      | succ s =>
        have hys (i : ι) : Measurable (y i s) ∧ MemLp (y i s) 2 P := by
          have : y i s = fun ω => ∑ m ∈ Finset.range (s+1), (1-r i)*r i^m*x (s-m) ω := funext (hyx i s)
          rw [this]
          exact ⟨Finset.measurable_fun_sum _ fun m _ => (ih (s-m) (by omega)).1.const_mul _,
            memLp_finsetSum _ fun m _ => (ih (s-m) (by omega)).2.const_mul _⟩
        have hxs : x (s+1) = fun ω => a*x s ω+κ*∑ i, q i*y i s ω+e (s+1) ω := funext (hx s)
        rw [hxs]
        exact ⟨(((ih s (by omega)).1.const_mul a).add ((Finset.measurable_fun_sum _ fun i _ =>
            (hys i).1.const_mul (q i)).const_mul κ)).add (hem _),
          (((ih s (by omega)).2.const_mul a).add ((memLp_finsetSum _ fun i _ =>
            (hys i).2.const_mul (q i)).const_mul κ)).add (heL _)⟩
  have hle : priceInfo x t ≤ ‹MeasurableSpace Ω› := iSup₂_le fun s _ => (hxall s).1.comap_le
  have hf : ∀ ω, a*x t ω+κ*∑ i, q i*y i t ω = f ω := fun ω => by
    simp only [f, hyx, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
  have hfm : Measurable[priceInfo x t] f := by
    refine ((measurable_priceInfo x le_rfl).const_mul a).add ((Finset.measurable_fun_sum _ fun m _ => ?_).const_mul κ)
    exact (measurable_priceInfo x (Nat.sub_le _ _)).const_mul _
  have hfL : MemLp f 2 P := ((hxall t).2.const_mul a).add
    ((memLp_finsetSum _ fun m _ => (hxall (t-m)).2.const_mul _).const_mul κ)
  have hxe : x (t+1) = fun ω => f ω+e (t+1) ω := funext fun ω => by rw [hx, hf]
  have hcond : P[x (t+1) | priceInfo x t] =ᵐ[P] f := by
    rw [hxe]
    have h1 := condExp_add (m := priceInfo x t) (hfL.integrable one_le_two) ((heL (t+1)).integrable one_le_two)
    have h2 : P[f | priceInfo x t] = f := condExp_of_stronglyMeasurable hle hfm.stronglyMeasurable
      (hfL.integrable one_le_two)
    have h3 : P[e (t+1) | priceInfo x t] =ᵐ[P] fun _ => ∫ ω, e (t+1) ω ∂P :=
      condExp_indep_eq (hem (t+1)).comap_le hle (comap_measurable (e (t+1))).stronglyMeasurable (hind t)
    filter_upwards [h1, h3] with ω e1 e3
    change (P[f+e (t+1) | priceInfo x t]) ω = _
    rw [e1, Pi.add_apply, h2, e3, hmean, add_zero]
  refine ⟨hinfo, hcond, by rw [hinfo]; exact hcond, ?_⟩
  rw [← hvar (t+1)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [hxe]; ring

end Known

/-! ### Theorem T8.2(ii) -/

section Projection

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {a κ v : ℝ} {q r : ι → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P]
  {e x : ℤ → Ω → ℝ} {y : ι → ℤ → Ω → ℝ}

/-- The sum of the impulse response is `1/(1 - S)`. -/
theorem PositiveLoop.response_tsum (h : PositiveLoop a κ q r) :
    ∑' m, ‖minuteResponse a κ q r m‖ = 1/(1-(a+κ*∑ i, q i)) := by
  set φ := minuteTap a κ q r
  set ψ := minuteResponse a κ q r
  have hst := h.stable
  have hψ := h.response_summable
  have hφs := hst.summable
  have hw (i : ι) : 0 ≤ κ*q i*(1-r i) := mul_nonneg (h.weight i) (by linarith [(h.memory i).2])
  have hs : HasSum φ (a+κ*∑ i, q i) := by
    have h1 := Paper1Revision40.passive_ar_hasSum Finset.univ (fun i => κ*q i*(1-r i)) r a 1 fun i _ =>
      ⟨⟨(h.memory i).1, (h.memory i).2.le⟩, (h.memory i).2⟩
    rw [← minuteTap_eq_unit] at h1
    convert h1 using 1
    rw [one_mul, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ => (mul_div_cancel_right₀ _ (by linarith [(h.memory i).2])).symm
  have h1 : (∑' n, ‖ψ n‖) = ∑' n, ψ n := tsum_congr fun n => Real.norm_of_nonneg (h.response_nonneg n)
  have h2 := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hφs hψ
  have h3 := hψ.of_norm.tsum_eq_zero_add
  have h4 : ∑' n, ψ (n+1) = (∑' n, φ n)*∑' n, ψ n := by
    rw [h2]; exact tsum_congr fun n => Paper1Revision38.causalInverse_rec φ n
  have h5 : minuteResponse a κ q r 0 = 1 := Paper1Revision38.causalInverse_zero φ
  rw [h4, h5, hs.tsum_eq] at h3
  rw [h1, eq_div_iff (by linarith [h.budget])]
  linarith

/-- The excess risk over `σ²` of the linear forecast of `x_{t+1}` with coefficients `c` on the last `L` prices. -/
noncomputable def arExcess (P : Measure Ω) (x : ℤ → Ω → ℝ) (v : ℝ) (t : ℤ) (L : ℕ) (c : Fin L → ℝ) : ℝ :=
  (∫ ω, (x (t+1) ω-∑ j, c j*x (t-(j:ℕ)) ω)^2 ∂P)-v

/-- **Theorem T8.2(ii), the oracle.** With `(a, κ)` and the actual current weighted group states the forecast error
is the news, so the risk is `σ²`. -/
theorem appendix_T8_2_ii_oracle (he : WhiteShocks P e v)
    (hp : StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y) (t : ℤ) :
    ∫ ω, (x (t+1) ω-(a*x t ω+κ*∑ i, q i*y i t ω))^2 ∂P = v := by
  have h1 := he.cov (t+1) (t+1)
  rw [ite_eq_left rfl] at h1
  rw [← h1]
  refine integral_congr_ae ?_
  filter_upwards [hp.price t] with ω hω
  rw [hω]; ring

/-- **Theorem T8.2(ii), the projection.** A stationary solution with nonnegative contributions and budget `S < 1`,
memory rates at most `r̄ < 1`, uncorrelated news of variance `σ²`. For `L ≥ 1` the excess risk `A_L` of the best
linear forecast from the last `L` prices satisfies `0 ≤ A_L ≤ σ² (κ W)²/((1-S)² (1-r̄²)) r̄^{2L}`, where `W = ∑ w_i`
is the total merged weight. -/
theorem appendix_T8_2_ii_projection (h : PositiveLoop a κ q r) (hv : 0 ≤ v) (he : WhiteShocks P e v)
    (hp : StationaryLoop P Finset.univ q (fun i => 1-r i) a κ e x y) (rbar : ℝ) (hr1 : rbar < 1)
    (hr : ∀ i, r i ≤ rbar) (hrb0 : 0 ≤ rbar) (t : ℤ) (L : ℕ) (hL : 1 ≤ L) :
    (∀ c, 0 ≤ arExcess P x v t L c) ∧ (⨅ c, arExcess P x v t L c) ≤
      v*(κ*∑ i, q i*(1-r i))^2/((1-(a+κ*∑ i, q i))^2*(1-rbar^2))*rbar^(2*L) := by
  have hw := he.whiteNoise
  set φ := minuteTap a κ q r
  set ψ := minuteResponse a κ q r
  have hψ := h.response_summable
  have hφs : Summable fun m => ‖φ m‖ := h.stable.summable
  set e' : ℤ → Lp ℝ 2 P := fun t => (he.memLp t).toLp (e t)
  set X : ℤ → Lp ℝ 2 P := fun t => (hp.memx t).toLp (x t)
  have hX (t : ℤ) : X t = filt e' ψ t := (stationary_filters h he hp t).1
  have hXB (t : ℤ) : ‖X t‖ ≤ (∑' m, ‖ψ m‖)*Real.sqrt v := by rw [hX]; exact filt_norm_le hw.norm_le hψ t
  obtain ⟨b, hb1, hb⟩ := exists_rate_bound r h.memory
  -- the conditional mean as an autoregression
  set M : ℤ → Lp ℝ 2 P := fun t => a • X t+κ • ∑ i, q i • (StationaryLoop.memy' hp i t).toLp (y i t)
  have hM (t : ℤ) : M t = filt X φ t := by
    have h1 := loop_taps Finset.univ q (fun i => 1-r i) a κ b _ hb1 (fun i _ => by simpa using hb i) X hXB
      (fun i t => (StationaryLoop.memy' hp i t).toLp (y i t)) (fun i _ t => by
        rw [(stationary_filters h he hp t).2 i]
        unfold smoothResponse
        rw [filt_conv hw.norm_le hψ (expWeights_summable (h.memory i).1 (h.memory i).2)]
        unfold filt expWeights
        refine tsum_congr fun j => ?_
        rw [sub_sub_cancel]; congr 1; exact (hX _).symm) t
    have h2 : passiveAR Finset.univ (fun i => q i*(1-r i)) (fun i => 1-(1-r i)) a κ = φ := by
      unfold φ minuteTap; congr 1; funext i; ring
    rw [h2] at h1; exact h1
  have hstep (t : ℤ) : X (t+1) = M t+e' (t+1) := (loopPath_toLp he.memLp hp).price t
  have horth (t s : ℤ) (hs : s ≤ t) : inner ℝ (e' (t+1)) (X s) = 0 := by
    rw [hX]; exact filter_orth hw hψ _ _ (by omega)
  have horthM (t : ℤ) : inner ℝ (e' (t+1)) (M t) = 0 := by
    rw [hM]; unfold filt
    rw [inner_tsum_right _ (filt_summable hXB hφs t)]
    refine (tsum_congr fun m => ?_).trans tsum_zero
    rw [inner_smul_right, horth _ _ (by omega), mul_zero]
  have hexc (c : Fin L → ℝ) : arExcess P x v t L c = ‖M t-∑ j, c j • X (t-(j:ℕ))‖^2 := by
    have hml : MemLp (fun ω => x (t+1) ω-∑ j, c j*x (t-(j:ℕ)) ω) 2 P :=
      (hp.memx _).sub (memLp_finsetSum _ fun j _ => (hp.memx _).const_mul _)
    have h1 : hml.toLp _ = X (t+1)-∑ j, c j • X (t-(j:ℕ)) := by
      have h2 : ∑ j, c j • X (t-(j:ℕ)) = (memLp_finsetSum Finset.univ fun (j : Fin L) _ =>
          (hp.memx (t-(j:ℕ))).const_mul (c j)).toLp (fun ω => ∑ j : Fin L, c j*x (t-(j:ℕ)) ω) := by
        apply Lp.ext
        have h3 := Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin L => c j • X (t-(j:ℕ)))
        have h4 : ∀ᵐ ω ∂P, ∀ j : Fin L, (c j • X (t-(j:ℕ)) : Lp ℝ 2 P) ω = c j*x (t-(j:ℕ)) ω := by
          rw [ae_all_iff]; intro j
          filter_upwards [Lp.coeFn_smul (c j) (X (t-(j:ℕ))), (hp.memx (t-(j:ℕ))).coeFn_toLp] with ω h5 h6
          rw [h5, Pi.smul_apply, h6, smul_eq_mul]
        filter_upwards [h3, h4, (memLp_finsetSum Finset.univ fun (j : Fin L) _ =>
          (hp.memx (t-(j:ℕ))).const_mul (c j)).coeFn_toLp] with ω h5 h6 h7
        rw [h5, h7]; exact Finset.sum_congr rfl fun j _ => h6 j
      rw [h2, ← MemLp.toLp_sub]; rfl
    have h2 : (∫ ω, (x (t+1) ω-∑ j, c j*x (t-(j:ℕ)) ω)^2 ∂P) = ‖X (t+1)-∑ j, c j • X (t-(j:ℕ))‖^2 := by
      rw [← h1, ← real_inner_self_eq_norm_sq, inner_toLp]
      exact integral_congr_ae (ae_of_all _ fun ω => pow_two _)
    have h3 : X (t+1)-∑ j, c j • X (t-(j:ℕ)) = e' (t+1)+(M t-∑ j, c j • X (t-(j:ℕ))) := by rw [hstep]; abel
    have h4 : inner ℝ (e' (t+1)) (M t-∑ j, c j • X (t-(j:ℕ))) = 0 := by
      rw [inner_sub_right, horthM, inner_sum, Finset.sum_eq_zero fun j _ => by
        rw [inner_smul_right, horth _ _ (by omega), mul_zero], sub_zero]
    have h5 : ‖e' (t+1)‖^2 = v := by rw [← real_inner_self_eq_norm_sq, hw, ite_eq_left rfl]
    unfold arExcess
    rw [h2, h3, ← real_inner_self_eq_norm_sq, inner_add_add_self, h4,
      real_inner_comm (e' (t+1)) (M t-∑ j, c j • X (t-(j:ℕ))), h4, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, h5]
    ring
  refine ⟨fun c => by rw [hexc]; exact sq_nonneg _, ?_⟩
  refine (ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; dsimp only; rw [hexc]; exact sq_nonneg _⟩ fun j : Fin L => φ j).trans ?_
  -- the omitted tail, as a filter of the shocks
  set τ : ℕ → ℝ := fun j => φ (j+L)
  have hτ : Summable fun m => ‖τ m‖ := (summable_nat_add_iff L).mpr hφs
  have htail : M t-∑ j : Fin L, φ j • X (t-(j:ℕ)) = filt X τ (t-L) := by
    rw [hM]; unfold filt
    rw [← (filt_summable hXB hφs t).sum_add_tsum_nat_add L, ← Fin.sum_univ_eq_sum_range fun m => φ m • X (t-m),
      add_sub_cancel_left]
    refine tsum_congr fun m => ?_; simp only [τ]; congr 2; push_cast; omega
  set E' := filt e' τ
  have hE' (t : ℤ) : ‖E' t‖ ≤ Real.sqrt (v*∑' m, τ m^2) := by
    refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [← real_inner_self_eq_norm_sq, inner_filt_natAbs hw hτ, sub_self]
    unfold acov; simp [pow_two]
  have hswap : filt X τ (t-L) = filt E' ψ (t-L) := by
    have h1 : X = filt e' ψ := funext hX
    rw [h1, ← filt_conv hw.norm_le hψ hτ, conv_comm, filt_conv hw.norm_le hτ hψ]
  have hnorm : ‖filt X τ (t-L)‖ ≤ 1/(1-(a+κ*∑ i, q i))*Real.sqrt (v*∑' m, τ m^2) := by
    rw [hswap, ← h.response_tsum]; exact filt_norm_le hE' hψ _
  have hS1 : 0 < 1-(a+κ*∑ i, q i) := by linarith [h.budget]
  have hr2 : rbar^2 < 1 := by nlinarith
  set κW := κ*∑ i, q i*(1-r i)
  have hκW : 0 ≤ κW := by
    simp only [κW]; rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun i _ => by
      rw [← mul_assoc]; exact mul_nonneg (h.weight i) (by linarith [(h.memory i).2])
  have hτb (m : ℕ) : 0 ≤ τ m ∧ τ m ≤ κW*rbar^(m+L) := by
    have h1 : τ m = ∑ i, κ*q i*(1-r i)*r i^(m+L) := by
      simp only [τ, φ, minuteTap_eq_unit]; unfold passiveAR Paper1Revision40.kernelTap
      rw [ite_eq_right (by omega), zero_add, one_mul]
    rw [h1]
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (h.weight i) (by linarith [(h.memory i).2]))
      (pow_nonneg (h.memory i).1 _), ?_⟩
    simp only [κW]; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.memory i).1 (hr i) _)
      (mul_nonneg (h.weight i) (by linarith [(h.memory i).2]))
  have hsumτ : ∑' m, τ m^2 ≤ κW^2*rbar^(2*L)/(1-rbar^2) := by
    have hg := (hasSum_geometric_of_lt_one (sq_nonneg rbar) hr2).mul_left (κW^2*rbar^(2*L))
    rw [div_eq_mul_inv, ← hg.tsum_eq]
    have hle (m : ℕ) : τ m^2 ≤ κW^2*rbar^(2*L)*(rbar^2)^m := by
      calc _ ≤ (κW*rbar^(m+L))^2 := pow_le_pow_left₀ (hτb m).1 (hτb m).2 2
        _ = _ := by ring
    exact (hg.summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle).tsum_le_tsum hle hg.summable
  rw [hexc, htail]
  calc ‖filt X τ (t-L)‖^2 ≤ (1/(1-(a+κ*∑ i, q i))*Real.sqrt (v*∑' m, τ m^2))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = 1/(1-(a+κ*∑ i, q i))^2*(v*∑' m, τ m^2) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hv (tsum_nonneg fun _ => sq_nonneg _)), div_pow, one_pow]
    _ ≤ 1/(1-(a+κ*∑ i, q i))^2*(v*(κW^2*rbar^(2*L)/(1-rbar^2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumτ hv) (by positivity)
    _ = _ := by field_simp

end Projection

end Paper1Revision95D
