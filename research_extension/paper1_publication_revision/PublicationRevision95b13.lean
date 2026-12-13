import PublicationRevision88
import PublicationRevision95b2
import PublicationRevision95b12
import PublicationRevision95b15
import CurrentProofs.ZeroAnchorKernel

/-!
# Paper 1, Revision 95b13: the price and the flows of the closed loop as filters, and their moments

For Online Supplement Proposition `prop:tagged` (S5.2). The price process solves the closed loop at fixed impact on the
whole time line (`StationaryLoop` of Revision 85) with shocks that have a finite second moment.

* `mode`, `modes_rep`, `mode_alin`: the filter of one geometric mode belongs to the class `ALin` of Revision 95b15, and
  a price whose response is a mixture of modes is the corresponding mixture of these filters.
* `mode_inner`, `modes_cov`: if the coefficients are `∑ b_ℓ λ_ℓ^j`, the autocovariances are `∑ c_ℓ λ_ℓ^{|s|}` with
  `c_ℓ = v b_ℓ ∑_m b_m/(1 - λ_ℓ λ_m)`.
* `flow_moment`: `E x_{t+h} u_t = w ∑_{s ≥ 0} r^s γ(s + h)`.
* `det_formula`: the determinant of the instrument matrix.
* `LoopFacts`, `loop_facts`: all of this for the closed loop.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal ENNReal InnerProductSpace

namespace Paper1Revision95B

open CurrentMM Paper1Revision82 Paper1Revision85 Paper1Revision86

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Lp

theorem sq_int_eq {f : Ω → ℝ} (F : Lp ℝ 2 P) (h : (F : Ω → ℝ) =ᵐ[P] f) : ∫ ω, (f ω)^2 ∂P = ‖F‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω]; simp [pow_two]

theorem inner_int {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) : ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ ω, f ω*g ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  rw [h1, h2]; simp [mul_comm]

variable {ξ : ℤ → Ω → ℝ} {v : ℝ}

/-- The shocks as elements of `L²`. -/
noncomputable def shockLp (h : Shocks P ξ v) (t : ℤ) : Lp ℝ 2 P := (h.memLp t).toLp (ξ t)

theorem shock_white (h : Shocks P ξ v) (s t : ℤ) : ⟪shockLp h s, shockLp h t⟫_ℝ = if s = t then v else 0 := by
  unfold shockLp
  rw [inner_int]
  split
  · next hst => subst hst; rw [← h.var_t s]; exact integral_congr_ae (ae_of_all _ fun ω => (pow_two _).symm)
  · next hst => exact h.pair_mean hst

theorem shock_norm_le (h : Shocks P ξ v) (t : ℤ) : ‖shockLp h t‖ ≤ Real.sqrt v := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [← real_inner_self_eq_norm_sq, shock_white]; simp

end Lp

section Modes

variable {ξ : ℤ → Ω → ℝ} {v : ℝ}

/-- The filter of one mode, `∑ λ^j e_{t-j}`. -/
noncomputable def mode (h : Shocks P ξ v) (l : ℝ) (t : ℤ) : Lp ℝ 2 P := ∑' j : ℕ, l^j • shockLp h (t-(j:ℤ))

theorem mode_summable {l : ℝ} (h0 : 0 ≤ l) (h1 : l < 1) : Summable fun j : ℕ => ‖l^j‖ := by
  simp only [norm_pow, Real.norm_of_nonneg h0]; exact summable_geometric_of_lt_one h0 h1

theorem mode_step (h : Shocks P ξ v) {l : ℝ} (h0 : 0 ≤ l) (h1 : l < 1) (t : ℤ) :
    mode h l (t+1) = shockLp h (t+1)+l • mode h l t := by
  have hs (t : ℤ) : Summable fun j : ℕ => l^j • shockLp h (t-(j:ℤ)) :=
    filter_summable _ (mode_summable h0 h1) _ _ (shock_norm_le h) t
  unfold mode
  rw [(hs (t+1)).tsum_eq_zero_add, ← (hs t).tsum_const_smul]
  congr 1
  · simp
  · refine tsum_congr fun j => ?_
    rw [smul_smul, pow_succ']
    congr 2
    push_cast; ring

theorem mode_future (h : Shocks P ξ v) {l : ℝ} (h0 : 0 ≤ l) (h1 : l < 1) {s t : ℤ} (hst : t < s) :
    ⟪mode h l t, shockLp h s⟫_ℝ = 0 := by
  have hs : Summable fun j : ℕ => l^j • shockLp h (t-(j:ℤ)) :=
    filter_summable _ (mode_summable h0 h1) _ _ (shock_norm_le h) t
  rw [real_inner_comm]
  have h2 := hs.hasSum.mapL (innerSL ℝ (shockLp h s))
  have h3 : ∀ j : ℕ, innerSL ℝ (shockLp h s) (l^j • shockLp h (t-(j:ℤ))) = 0 := fun j => by
    rw [innerSL_apply_apply, real_inner_smul_right, shock_white, ite_eq_right (by omega), mul_zero]
  simp only [h3] at h2
  exact h2.unique hasSum_zero

theorem mode_bound (h : Shocks P ξ v) {l : ℝ} (h0 : 0 ≤ l) (h1 : l < 1) : ∃ B, ∀ t, ‖mode h l t‖ ≤ B :=
  ⟨_, fun t => filter_bounded _ (mode_summable h0 h1) _ _ (shock_norm_le h) t⟩

/-- Moments of two modes at one date. -/
theorem mode_inner (h : Shocks P ξ v) {l k : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (hk0 : 0 ≤ k) (hk1 : k < 1) (t : ℤ) :
    ⟪mode h l t, mode h k t⟫_ℝ = v/(1-l*k) := by
  have hlk0 : 0 ≤ l*k := mul_nonneg hl0 hk0
  have hlk1 : l*k < 1 := by nlinarith
  set c := v/(1-l*k) with hc
  have hce : c = l*k*c+v := by
    have : c*(1-l*k) = v := div_mul_cancel₀ v (by linarith : (0:ℝ) < 1-l*k).ne'
    linarith
  have hstep (t : ℤ) : ⟪mode h l (t+1), mode h k (t+1)⟫_ℝ-c = l*k*(⟪mode h l t, mode h k t⟫_ℝ-c) := by
    rw [mode_step h hl0 hl1, mode_step h hk0 hk1, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, shock_white, mode_future h hl0 hl1 (by omega),
      real_inner_comm, mode_future h hk0 hk1 (by omega)]
    simp only [ite_true]
    nlinarith [hce]
  obtain ⟨B, hB⟩ := mode_bound h hl0 hl1
  obtain ⟨B', hB'⟩ := mode_bound h hk0 hk1
  have hbd (t : ℤ) : |⟪mode h l t, mode h k t⟫_ℝ-c| ≤ B*B'+|c| := by
    refine (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans ?_) le_rfl)
    exact mul_le_mul (hB t) (hB' t) (norm_nonneg _) ((norm_nonneg _).trans (hB t))
  have hpow (n : ℕ) : ∀ t : ℤ, |⟪mode h l t, mode h k t⟫_ℝ-c| ≤ (l*k)^n*(B*B'+|c|) := by
    induction n with
    | zero => intro t; simpa using hbd t
    | succ n ih =>
      intro t
      have h1 := hstep (t-1)
      rw [sub_add_cancel] at h1
      rw [h1, abs_mul, abs_of_nonneg hlk0]
      exact (mul_le_mul_of_nonneg_left (ih _) hlk0).trans (le_of_eq (by ring))
  have hlim : Tendsto (fun n : ℕ => (l*k)^n*(B*B'+|c|)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlk0 hlk1).mul_const (B*B'+|c|)
  have := ge_of_tendsto' hlim fun n => hpow n t
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

theorem mode_lag (h : Shocks P ξ v) {l k : ℝ} (hl0 : 0 ≤ l) (hl1 : l < 1) (hk0 : 0 ≤ k) (hk1 : k < 1) (t : ℤ) (n : ℕ) :
    ⟪mode h l (t+n), mode h k t⟫_ℝ = l^n*(v/(1-l*k)) := by
  induction n with
  | zero => simpa using mode_inner h hl0 hl1 hk0 hk1 t
  | succ n ih =>
    rw [show t+((n+1 : ℕ):ℤ) = (t+n)+1 by push_cast; ring, mode_step h hl0 hl1, inner_add_left, real_inner_smul_left,
        ih,
      real_inner_comm, mode_future h hk0 hk1 (by omega)]
    ring

/-- A filter whose coefficients are a mixture of geometric sequences is the mixture of the modes. -/
theorem modes_rep {ι : Type*} [Fintype ι] (h : Shocks P ξ v) (b l : ι → ℝ) (hl : ∀ i, 0 ≤ l i ∧ l i < 1)
    (x : ℤ → Lp ℝ 2 P) (hx : ∀ t, x t = ∑' j : ℕ, (∑ i, b i*l i^j) • shockLp h (t-(j:ℤ))) (t : ℤ) :
    x t = ∑ i, b i • mode h (l i) t := by
  have hs (i : ι) : Summable fun j : ℕ => (b i*l i^j) • shockLp h (t-(j:ℤ)) := by
    have := (filter_summable _ (mode_summable (hl i).1 (hl i).2) _ _ (shock_norm_le h) t).const_smul (b i)
    simpa only [smul_smul] using this
  rw [hx t]
  simp only [Finset.sum_smul]
  rw [Summable.tsum_finsetSum fun i _ => hs i]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold mode
  rw [← (filter_summable _ (mode_summable (hl i).1 (hl i).2) _ _ (shock_norm_le h) t).tsum_const_smul]
  exact tsum_congr fun j => by rw [smul_smul]

/-- One mode belongs to the class `ALin`. -/
theorem mode_alin [IsProbabilityMeasure P] (h : Shocks P ξ v) {l : ℝ} (h0 : 0 ≤ l) (h1 : l < 1) :
    ALin P ξ fun t => (mode h l t : Ω → ℝ) := by
  obtain ⟨B, hB⟩ := mode_bound h h0 h1
  refine ALin.ar h (alin_shock h) (fun t => Lp.memLp _) (B^2) (fun t => ?_) l 1 h0 h1 fun t => ?_
  · rw [sq_int_eq (mode h l t) (ae_eq_refl _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB t) 2
  · have e := mode_step h h0 h1 t
    filter_upwards [Lp.coeFn_add (shockLp h (t+1)) (l • mode h l t), Lp.coeFn_smul l (mode h l t),
      (h.memLp (t+1)).coeFn_toLp] with ω h2 h3 h4
    rw [e, h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, show (shockLp h (t+1) : Ω → ℝ) ω = ξ (t+1) ω from h4]
    ring

/-- A finite mixture of modes belongs to the class `ALin`. -/
theorem mixture_alin [IsProbabilityMeasure P] {ι : Type*} [Fintype ι] (h : Shocks P ξ v) (b l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i ∧ l i < 1) : ALin P ξ fun t ω => ∑ i, b i*(mode h (l i) t : Ω → ℝ) ω := by
  classical
  have key (s : Finset ι) : ALin P ξ fun t ω => ∑ i ∈ s, b i*(mode h (l i) t : Ω → ℝ) ω := by
    induction s using Finset.induction_on with
    | empty => simpa using (alin_shock h).smul 0
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((mode_alin h (hl a).1 (hl a).2).smul (b a)).add h ih
  exact key Finset.univ

/-- **Autocovariances of a positive mixture of modes.** -/
theorem modes_cov {ι : Type*} [Fintype ι] (h : Shocks P ξ v) (b l : ι → ℝ) (hl : ∀ i, 0 ≤ l i ∧ l i < 1)
    (x : ℤ → Lp ℝ 2 P) (hx : ∀ t, x t = ∑' j : ℕ, (∑ i, b i*l i^j) • shockLp h (t-(j:ℤ))) (t : ℤ) (n : ℕ) :
    ⟪x (t+n), x t⟫_ℝ = ∑ i, (v*b i*∑ k, b k/(1-l i*l k))*l i^n := by
  have hmode := modes_rep h b l hl x hx
  rw [hmode, hmode, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, mode_lag h (hl i).1 (hl i).2 (hl k).1 (hl k).2]
  ring

end Modes

section Moments

variable [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ} {v : ℝ}

/-- **Cross moments of price and flow**: `E x_{t+h} u_t = ∑_{s ≥ 0} w r^s γ(s + h)`. -/
theorem flow_moment (h : Shocks P ξ v) {X U : ℤ → Ω → ℝ} (hX : Lin P ξ X) (hU : Lin P ξ U) {r w : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hflow : ∀ t, ∀ᵐ ω ∂P, U (t+1) ω = r*U t ω+w*X (t+1) ω) {γ : ℕ → ℝ}
    (hγ : ∀ (t : ℤ) (n : ℕ), ∫ ω, X t ω*X (t+n) ω ∂P = γ n) (n : ℕ) (t : ℤ) :
    HasSum (fun s : ℕ => w*(r^s*γ (s+n))) (∫ ω, X (t+n) ω*U t ω ∂P) := by
  have hst (n : ℕ) (t : ℤ) : ∫ ω, X (t+n) ω*U t ω ∂P = ∫ ω, X (0+n) ω*U 0 ω ∂P :=
    (erg_mul h (hX.shift n) hU).mean t
  set a : ℕ → ℝ := fun n => ∫ ω, X (0+n) ω*U 0 ω ∂P with ha
  have hrec (n : ℕ) : a n = r*a (n+1)+w*γ n := by
    have e1 : a n = ∫ ω, X (1+n) ω*U 1 ω ∂P := (hst n 1).symm
    have i1 := int_mul (hX.mem (1+n)) (hU.mem 0)
    have i2 := int_mul (hX.mem (1+n)) (hX.mem 1)
    rw [e1]
    calc ∫ ω, X (1+n) ω*U 1 ω ∂P = ∫ ω, (r*(X (1+n) ω*U 0 ω)+w*(X (1+n) ω*X 1 ω)) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hflow 0] with ω hω
          rw [show U 1 ω = U (0+1) ω by norm_num, hω]; norm_num; ring
      _ = r*(∫ ω, X (1+n) ω*U 0 ω ∂P)+w*∫ ω, X (1+n) ω*X 1 ω ∂P := by
          rw [integral_add (i1.const_mul r) (i2.const_mul w), integral_const_mul, integral_const_mul]
      _ = _ := by
          have e2 : ∫ ω, X (1+n) ω*X 1 ω ∂P = γ n := by
            rw [← hγ 1 n]; exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
          have e3 : ∫ ω, X (1+n) ω*U 0 ω ∂P = a (n+1) := by
            simp only [ha]; congr 1; funext ω; congr 2; push_cast; ring
          rw [e2, e3]
  obtain ⟨BX, hBX0, hBX⟩ := hX.bdd h
  obtain ⟨BU, hBU0, hBU⟩ := hU.bdd h
  have hab (n : ℕ) : |a n| ≤ Real.sqrt BX*Real.sqrt BU := by
    refine abs_integral_le_integral_abs.trans ((cs (hX.mem _) (hU.mem 0)).trans ?_)
    exact mul_le_mul (Real.sqrt_le_sqrt (hBX _)) (Real.sqrt_le_sqrt (hBU 0)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hγb (n : ℕ) : |γ n| ≤ Real.sqrt BX*Real.sqrt BX := by
    rw [← hγ 0 n]
    refine abs_integral_le_integral_abs.trans ((cs (hX.mem _) (hX.mem _)).trans ?_)
    exact mul_le_mul (Real.sqrt_le_sqrt (hBX _)) (Real.sqrt_le_sqrt (hBX _)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpart (m : ℕ) : a n = (∑ s ∈ Finset.range m, w*(r^s*γ (s+n)))+r^m*a (m+n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, Finset.sum_range_succ, hrec (m+n), show m+1+n = m+n+1 by ring]; ring
  rw [hst n t]
  have hsum : Summable fun s : ℕ => w*(r^s*γ (s+n)) := by
    refine Summable.of_norm_bounded (g := fun s => |w| * (Real.sqrt BX*Real.sqrt BX)*r^s)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left _) fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0 s)]
    calc |w| * (r^s * |γ (s+n)|) ≤ |w| * (r^s*(Real.sqrt BX*Real.sqrt BX)) := by gcongr; exact hγb _
      _ = _ := by ring
  refine (hsum.hasSum_iff_tendsto_nat).mpr ?_
  have hz : Tendsto (fun m : ℕ => r^m*a (m+n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m => r^m*(Real.sqrt BX*Real.sqrt BU)) (fun m => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 m)]
      exact mul_le_mul_of_nonneg_left (hab _) (pow_nonneg hr0 m)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (Real.sqrt BX*Real.sqrt BU)
  have h2 : Tendsto (fun m : ℕ => a n-r^m*a (m+n)) atTop (𝓝 (a n)) := by simpa using hz.const_sub (a n)
  exact h2.congr fun m => by linarith [hpart m]

end Moments

section Determinant

variable {ι : Type*} [Fintype ι]

/-- Autocovariances `γ(n) = ∑ c_ℓ λ_ℓ^n` and the discounted sums
`A_n = ∑_{s ≥ 0} r^s γ(s + n) = ∑ c_ℓ λ_ℓ^n/(1 - r λ_ℓ)`. -/
theorem disc_sum (c l : ι → ℝ) (hl : ∀ i, 0 ≤ l i ∧ l i < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    HasSum (fun s : ℕ => r^s*∑ i, c i*l i^(s+n)) (∑ i, c i*l i^n/(1-r*l i)) := by
  have hi (i : ι) : HasSum (fun s : ℕ => c i*l i^n*(r*l i)^s) (c i*l i^n/(1-r*l i)) := by
    have := (hasSum_geometric_of_lt_one (mul_nonneg hr0 (hl i).1) (by nlinarith [(hl i).1, (hl i).2])).mul_left
        (c i*l i^n)
    rwa [← div_eq_mul_inv] at this
  refine (hasSum_sum fun i (_ : i ∈ Finset.univ) => hi i).congr_fun fun s => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, pow_add]; ring

/-- **The determinant of the instrument matrix.** -/
theorem det_formula (c l : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hl : ∀ i, 0 ≤ l i ∧ l i < 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    :
    (∑ i, c i*l i^0/(1-r*l i))*(∑ i, c i*l i^0)-(∑ i, c i*l i^1)*(∑ i, c i*l i^1/(1-r*l i)) =
      ∑ i, ∑ k, c i*c k*(1-l i*l k)/(1-r*l k) ∧
    ∀ lbar, (∀ i, 0 < c i → l i ≤ lbar) → lbar ≤ 1 →
      (1-lbar^2)*((∑ i, c i*l i^0)*(∑ i, c i*l i^0/(1-r*l i))) ≤ ∑ i, ∑ k, c i*c k*(1-l i*l k)/(1-r*l k) := by
  have hden (k : ι) : 0 < 1-r*l k := by nlinarith [(hl k).1, (hl k).2]
  constructor
  · rw [mul_comm (∑ i, c i*l i^0/(1-r*l i)), Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (hden k).ne'
    field_simp
  · intro lbar hb hb1
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [pow_zero, mul_one, pow_zero, mul_one, ← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (hden k).le
    rcases (hc i).eq_or_lt with h1 | h1
    · rw [← h1]; simp
    rcases (hc k).eq_or_lt with h2 | h2
    · rw [← h2]; simp
    rw [mul_comm (1-lbar^2)]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hc i) (hc k))
    have h3 : l i*l k ≤ lbar*lbar := mul_le_mul (hb i h1) (hb k h2) (hl k).1 ((hl i).1.trans (hb i h1))
    nlinarith

end Determinant

section Decay

/-- A decay rate for the impulse responses of all economies with impact at most `κ̄`, total weight at most `W̄`,
memories at most `r̄` and stability margin `m`. -/
noncomputable def decayZ (κb Wb rb m : ℝ) : ℝ := 1+min ((1-rb)/2) (m/(1+2*κb*Wb/(1-rb)^2))

theorem decayZ_gt {κb Wb rb m : ℝ} (hκ : 0 ≤ κb) (hW : 0 ≤ Wb) (hrb : rb < 1) (hm : 0 < m) : 1 < decayZ κb Wb rb m := by
  have : 0 < 1-rb := by linarith
  unfold decayZ
  have h1 : 0 < min ((1-rb)/2) (m/(1+2*κb*Wb/(1-rb)^2)) := by positivity
  linarith

theorem response_decay {K : ℕ} {a κ κb Wb rb m : ℝ} {w r : Fin K → ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hκ : 0 ≤ κ)
    (hκb : κ ≤ κb)
    (hw : ∀ i, 0 ≤ w i) (hW : ∑ i, w i ≤ Wb) (hr : ∀ i, r i ∈ Icc 0 rb) (hrb : rb < 1) (hm : 0 < m)
    (hS : a+κ*∑ i, w i/(1-r i) ≤ 1-m) (j : ℕ) :
    response Finset.univ w r a κ j*decayZ κb Wb rb m^j ≤ 1 := by
  have hW0 : 0 ≤ Wb := (Finset.sum_nonneg fun i _ => hw i).trans hW
  have hκb0 : 0 ≤ κb := hκ.trans hκb
  have h1r : 0 < 1-rb := by linarith
  set z := decayZ κb Wb rb m with hz
  have hz1 : 1 < z := decayZ_gt hκb0 hW0 hrb hm
  have hz0 : 0 < z := by linarith
  have hz2 : z-1 ≤ (1-rb)/2 := by rw [hz]; unfold decayZ; linarith [min_le_left ((1-rb)/2) (m/(1+2*κb*Wb/(1-rb)^2))]
  have hz3 : (z-1)*(1+2*κb*Wb/(1-rb)^2) ≤ m := by
    have : z-1 ≤ m/(1+2*κb*Wb/(1-rb)^2) := by
      rw [hz]; unfold decayZ; linarith [min_le_right ((1-rb)/2) (m/(1+2*κb*Wb/(1-rb)^2))]
    rwa [le_div_iff₀ (by positivity)] at this
  have hrz (i : Fin K) : (1-rb)/2 ≤ 1-r i*z := by
    have h1 : r i*z ≤ rb*z := mul_le_mul_of_nonneg_right (hr i).2 hz0.le
    have h2 : 0 ≤ rb := (hr i).1.trans (hr i).2
    nlinarith
  set φ : ℕ → ℝ := Paper1Revision40.passiveAR Finset.univ w r a κ with hφ
  have hφ0 (j : ℕ) : 0 ≤ φ j :=
    Paper1Revision40.passive_ar_nonneg Finset.univ w r a κ ha hκ (fun i _ => hw i) (fun i _ => (hr i).1) j
  have hsum (n : ℕ) : ∑ k ∈ Finset.range n, φ k*z^(k+1) ≤ 1 := by
    have e1 (k : ℕ) : φ k*z^(k+1) = (if k = 0 then a*z else 0)+κ*∑ i, w i*z*(r i*z)^k := by
      have : φ k = (if k = 0 then a else 0)+κ*∑ i, w i*r i^k := rfl
      rw [this, add_mul, ite_mul, zero_mul, mul_assoc, Finset.sum_mul]
      congr 1
      · split
        · next h => subst h; simp
        · rfl
      · congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    simp only [e1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have h1 : (∑ k ∈ Finset.range n, if k = 0 then a*z else 0) ≤ a*z := by
      rw [Finset.sum_ite_eq' (Finset.range n) 0]; split <;> [exact le_rfl; positivity]
    have h2 (i : Fin K) : (∑ k ∈ Finset.range n, w i*z*(r i*z)^k) ≤ w i/(1-r i)+w i*((z-1)*(2/(1-rb)^2)) := by
      have hlt : r i*z < 1 := by linarith [hrz i]
      have h0 : 0 ≤ r i*z := mul_nonneg (hr i).1 hz0.le
      rw [← Finset.mul_sum]
      have h3 := geom_le (r i*z) h0 hlt n
      have hp1 : 0 < 1-r i*z := by linarith
      have hp2 : 0 < 1-r i := by linarith [(hr i).2]
      calc w i*z*∑ k ∈ Finset.range n, (r i*z)^k ≤ w i*z*(1/(1-r i*z)) :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg (hw i) hz0.le)
        _ = w i/(1-r i)+w i*((z-1)*(1/((1-r i*z)*(1-r i)))) := by
            have e : z/(1-r i*z) = 1/(1-r i)+(z-1)/((1-r i*z)*(1-r i)) := by
              rw [div_add_div _ _ hp2.ne' (mul_pos hp1 hp2).ne',
                  div_eq_div_iff hp1.ne' (mul_pos hp2 (mul_pos hp1 hp2)).ne']
              ring
            rw [mul_one_div, mul_div_assoc, e]; ring
        _ ≤ _ := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by linarith)) (hw i))
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            have h4 : (1-rb)/2*(1-rb) ≤ (1-r i*z)*(1-r i) := mul_le_mul (hrz i) (by linarith [(hr i).2]) h1r.le hp1.le
            nlinarith
    have h3 : κ*∑ i, ∑ k ∈ Finset.range n, w i*z*(r i*z)^k ≤ κ*(∑ i, w i/(1-r i))+(z-1)*(2*κb*Wb/(1-rb)^2) := by
      calc κ*∑ i, ∑ k ∈ Finset.range n, w i*z*(r i*z)^k ≤ κ*∑ i, (w i/(1-r i)+w i*((z-1)*(2/(1-rb)^2))) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h2 i) hκ
        _ = κ*(∑ i, w i/(1-r i))+(κ*∑ i, w i)*((z-1)*(2/(1-rb)^2)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
        _ ≤ κ*(∑ i, w i/(1-r i))+(κb*Wb)*((z-1)*(2/(1-rb)^2)) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith) (by positivity)))
            exact mul_le_mul hκb hW (Finset.sum_nonneg fun i _ => hw i) hκb0
        _ = _ := by ring
    have h4 : a*z ≤ a+(z-1) := by nlinarith
    calc _ ≤ a*z+(κ*(∑ i, w i/(1-r i))+(z-1)*(2*κb*Wb/(1-rb)^2)) := add_le_add h1 h3
      _ ≤ (1-m)+(z-1)*(1+2*κb*Wb/(1-rb)^2) := by nlinarith
      _ ≤ 1 := by linarith
  have hψ0 (j : ℕ) : 0 ≤ response Finset.univ w r a κ j := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j with _ | j
      · rw [response_zero]; exact zero_le_one
      · rw [response_step]
        exact Finset.sum_nonneg fun k hk => mul_nonneg (hφ0 k) (ih _ (by omega))
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · rw [response_zero]; simp
    · rw [response_step, Finset.sum_mul]
      refine le_trans (Finset.sum_le_sum fun k hk => ?_) (hsum (j+1))
      have hkj := Finset.mem_range.mp hk
      have h1 := ih (j-k) (by omega)
      calc φ k*response Finset.univ w r a κ (j-k)*z^(j+1) =
            φ k*z^(k+1)*(response Finset.univ w r a κ (j-k)*z^(j-k)) := by
            rw [show j+1 = (k+1)+(j-k) by omega, pow_add]; ring
        _ ≤ φ k*z^(k+1)*1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (hφ0 k) (by positivity))
        _ = _ := mul_one _

end Decay

section Loop

variable [IsProbabilityMeasure P] {ξ : ℤ → Ω → ℝ} {v : ℝ}

/-- Facts about the stationary closed loop, for autocovariances `γ`. -/
structure LoopFacts (P : Measure Ω) {K : ℕ} (a κ : ℝ) (w r : Fin K → ℝ) (ξ : ℤ → Ω → ℝ) (v : ℝ) (x : ℤ → Ω → ℝ)
    (u : Fin K → ℤ → Ω → ℝ) (γ : ℕ → ℝ) (c l : Option (Fin K) → ℝ) : Prop where
  price_alin : ALin P ξ x
  flow_alin : ∀ i, ALin P ξ (u i)
  flow_step : ∀ i t, ∀ᵐ ω ∂P, u i (t+1) ω = r i*u i t ω+w i*x (t+1) ω
  coef : ∀ j, 0 ≤ c j
  modes : ∀ j, 0 ≤ l j ∧ l j < 1
  cov : ∀ (t : ℤ) (n : ℕ), ∫ ω, x t ω*x (t+n) ω ∂P = γ n
  mixture : ∀ n, γ n = ∑ j, c j*l j^n
  variance : v ≤ γ 0
  decay : ∀ κb Wb rb m : ℝ, κ ≤ κb → ∑ i, w i ≤ Wb → (∀ i, r i ≤ rb) → rb < 1 → 0 < m → a+κ*∑ i, w i/(1-r i) ≤ 1-m →
    ∀ j, 0 < c j → l j ≤ (decayZ κb Wb rb m)⁻¹

/-- **The stationary closed loop.** Positive weights, memories in `[0, 1)`, feedback budget below one; the price
innovations are shocks with second moment `v`; `u_{i,t} = q_i y_{i,t}` with `q_i = w_i/(1 - r_i)`. -/
theorem loop_facts {K : ℕ} {a κ : ℝ} {w r : Fin K → ℝ} (ha : 0 ≤ a) (hκ : 0 < κ) (hw : ∀ i, 0 ≤ w i)
    (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i < 1) (hS : a+κ*∑ i, w i/(1-r i) < 1) (hξ : Shocks P ξ v) {x : ℤ → Ω → ℝ} {y : Fin K → ℤ → Ω → ℝ}
    (hl : StationaryLoop P Finset.univ (fun i => w i/(1-r i)) (fun i => 1-r i) a κ ξ x y) :
    ∃ c l : Option (Fin K) → ℝ,
      LoopFacts P a κ w r ξ v x (fun i t ω => w i/(1-r i)*y i t ω) (fun n => ∫ ω, x 0 ω*x n ω ∂P) c l := by
  obtain ⟨b, hb1, hrb⟩ := Paper1Revision88.rates_bound r hr0 hr1
  set m := 1-(a+κ*∑ i, w i/(1-r i)) with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hst := stableTaps_of_passive Finset.univ w r a κ m b ha hκ.le hm0 hb1 (fun i _ => hw i)
    hrb (by rw [hm]; linarith) _ response_zero response_step
  set ψ := response Finset.univ w r a κ with hψ
  have hst' := hst
  rw [← passiveAR_rates Finset.univ w r a κ fun i _ => hr1 i] at hst'
  obtain ⟨Y, hY, C, hx, hy⟩ := hl.toLoopPath hξ.memLp
  have hfil (t : ℤ) : (hl.memx t).toLp (x t) = ∑' j : ℕ, ψ j • shockLp hξ (t-(j:ℤ)) :=
    hY.eq_filter b m _ C C hb1 (fun i hi => by simpa using hrb i hi) ψ hst' (shock_norm_le hξ) hx hy t
  -- modes of the response
  obtain ⟨l, ω₀, hl1, hω, hωs, hrep⟩ := actual_nonnegative_anchor_impulse_mixture a κ (fun i => w i/(1-r i))
    (fun i => 1-r i) ha hκ.le (fun i => div_nonneg (hw i) (by linarith [hr1 i]))
    (fun i => ⟨by linarith [hr1 i], by linarith [hr0 i]⟩) hS
  set β : Option (Fin K) → ℝ := fun i => ω₀ i/κ with hβ
  have hβ0 (i : Option (Fin K)) : 0 ≤ β i := div_nonneg (hω i) hκ.le
  have hβs : ∑ i, β i = 1 := by rw [hβ, ← Finset.sum_div, hωs, div_self hκ.ne']
  have hψm (j : ℕ) : ψ j = ∑ i, β i*l i^j := by
    have h1 := congrFun (priceResp_eq_cohort a κ w r fun i => (hr1 i).ne) j
    rw [hrep j] at h1
    have h2 : κ*ψ j = ∑ i, ω₀ i*l i^j := h1
    rw [hβ, ← mul_right_inj' hκ.ne', h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  set c : Option (Fin K) → ℝ := fun i => v*β i*∑ k, β k/(1-l i*l k) with hc
  have hv := hξ.var_nonneg
  have hden (i k : Option (Fin K)) : 0 < 1-l i*l k := by nlinarith [(hl1 i).1, (hl1 i).2, (hl1 k).1, (hl1 k).2]
  have hfil' (t : ℤ) : (hl.memx t).toLp (x t) = ∑' j : ℕ, (∑ i, β i*l i^j) • shockLp hξ (t-(j:ℤ)) := by
    rw [hfil t]; exact tsum_congr fun j => by rw [hψm j]
  have hxL : ALin P ξ x := by
    refine (mixture_alin hξ β l hl1).congr fun t => ?_
    have e := modes_rep hξ β l hl1 (fun t => (hl.memx t).toLp (x t)) hfil' t
    have h2 : ∀ᵐ ω ∂P, ∀ i ∈ Finset.univ, (β i • mode hξ (l i) t : Lp ℝ 2 P) ω = β i*(mode hξ (l i) t : Ω → ℝ) ω := by
      rw [Filter.eventually_all_finset]
      intro i _
      filter_upwards [Lp.coeFn_smul (β i) (mode hξ (l i) t)] with ω h3
      rw [h3, Pi.smul_apply, smul_eq_mul]
    filter_upwards [(hl.memx t).coeFn_toLp, Lp.coeFn_fun_finsetSum Finset.univ fun i => β i • mode hξ (l i) t, h2]
      with ω h3 h4 h5
    rw [← h3, e, h4]
    exact Finset.sum_congr rfl h5
  have hcov (t : ℤ) (n : ℕ) : ∫ ω, x t ω*x (t+n) ω ∂P = ∑ i, c i*l i^n := by
    have h1 := modes_cov hξ β l hl1 (fun t => (hl.memx t).toLp (x t)) hfil' t n
    rw [inner_int] at h1
    rw [← h1]; exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  have hcov0 (n : ℕ) : ∫ ω, x 0 ω*x n ω ∂P = ∑ i, c i*l i^n := by simpa using hcov 0 n
  have hstep (i : Fin K) (t : ℤ) : ∀ᵐ ω ∂P, w i/(1-r i)*y i (t+1) ω = r i*(w i/(1-r i)*y i t ω)+w i*x (t+1) ω := by
    filter_upwards [hl.memory i (Finset.mem_univ _) t] with ω hω
    have : 1-r i ≠ 0 := by have := hr1 i; intro h; linarith
    rw [hω]; field_simp; ring
  obtain ⟨Cb, -, hCy⟩ := hl.bounded
  refine ⟨c, l, hxL, fun i => ?_, hstep, fun i => ?_, hl1, fun t n => ?_, fun n => hcov0 n, ?_, ?_⟩
  · have hmem (t : ℤ) : MemLp (fun ω => w i/(1-r i)*y i t ω) 2 P := (hl.memy i (Finset.mem_univ _) t).const_mul _
    refine ALin.ar hξ hxL hmem ((w i/(1-r i))^2*Cb) (fun t => ?_) (r i) (w i) (hr0 i) (hr1 i) (hstep i)
    simp only [mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hCy i (Finset.mem_univ _) t) (sq_nonneg _)
  · exact mul_nonneg (mul_nonneg hv (hβ0 i)) (Finset.sum_nonneg fun k _ => div_nonneg (hβ0 k) (hden i k).le)
  · rw [hcov t n, hcov0 n]
  · show v ≤ ∫ ω, x 0 ω*x ((0:ℕ):ℤ) ω ∂P
    rw [hcov0 0]
    calc v = ∑ i, v*β i*1 := by rw [← Finset.sum_mul, ← Finset.mul_sum, hβs]; ring
      _ ≤ ∑ i, c i*l i^0 := Finset.sum_le_sum fun i _ => by
          rw [pow_zero, mul_one (c i)]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hv (hβ0 i))
          refine hβs.symm.le.trans (Finset.sum_le_sum fun k _ => ?_)
          rw [le_div_iff₀ (hden i k)]
          have : 0 ≤ β k*(l i*l k) := mul_nonneg (hβ0 k) (mul_nonneg (hl1 i).1 (hl1 k).1)
          nlinarith
  · intro κb Wb rb m' h1 h2 h3 h4 h5 h6 j hj
    have hβj : 0 < β j := by
      rcases (hβ0 j).eq_or_lt with h | h
      · simp only [hc, ← h, mul_zero, zero_mul, lt_irrefl] at hj
      · exact h
    have ha1 : a ≤ 1 := by
      have : 0 ≤ κ*∑ i, w i/(1-r i) :=
        mul_nonneg hκ.le (Finset.sum_nonneg fun i _ => div_nonneg (hw i) (by linarith [hr1 i]))
      linarith
    have hW0 : 0 ≤ Wb := (Finset.sum_nonneg fun i _ => hw i).trans h2
    have hz := decayZ_gt (hκ.le.trans h1) hW0 h4 h5
    set z := decayZ κb Wb rb m' with hzd
    have hz0 : 0 < z := by linarith
    by_contra hcon
    rw [not_le, inv_lt_iff_one_lt_mul₀ hz0] at hcon
    have hdec (n : ℕ) : β j*(z*l j)^n ≤ 1 := by
      refine le_trans ?_ (response_decay ha ha1 hκ.le h1 hw h2 (fun i => ⟨hr0 i, h3 i⟩) h4 h5 h6 n)
      rw [show response Finset.univ w r a κ n = _ from hψm n, ← hzd, mul_pow, Finset.sum_mul]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => β i*l i^n*z^n)
        (fun i _ => mul_nonneg (mul_nonneg (hβ0 i) (pow_nonneg (hl1 i).1 n)) (by positivity)) (Finset.mem_univ j))
      ring
    have hun := (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < z*l j)).const_mul_atTop hβj
    obtain ⟨n, hn⟩ := (hun.eventually_gt_atTop 1).exists
    linarith [hdec n]

end Loop

end Paper1Revision95B
