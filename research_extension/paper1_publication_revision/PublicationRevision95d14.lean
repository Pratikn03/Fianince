import PublicationRevision95d8

/-!
# Paper 1, Revision 95D, part 14: Proposition S20.1(i)-(ii) and Theorem S22.3(i)

* `supp_S20_1_desk`: the desk's scale under a tax, a charge, a cap and a revision cycle.
* `supp_S20_1_i_series`, `supp_S20_1_ii`: for a reference price law with geometric covariances and a spectrum bounded
  away from zero, the incidence of a small quadratic charge, at any revision cycle, has a square-summable power series.
* `supp_S20_1_i_tax`: under white-noise reference prices the incidence of a proportional tax has none, although every
  desk stays active.

The sampling rates `O_P(n^{-1/2})` of part (i) are not proved here.
-/

open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology NNReal

set_option linter.unusedSectionVars false

namespace Paper1Revision95D

/-! ### Power series -/

section Series

/-- A power series with coefficients `O(ρ^t)` is differentiable on the disk of radius `s` when `ρ s < 1`. -/
theorem series_differentiableOn {a : ℕ → ℂ} {A ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (hρs : ρ*s < 1)
    (ha : ∀ t, ‖a t‖ ≤ A*ρ^t) : DifferentiableOn ℂ (fun z => ∑' t, a t*z^t) (Metric.ball 0 s) := by
  have hA : 0 ≤ A := by have := (norm_nonneg _).trans (ha 0); simpa using this
  refine Complex.differentiableOn_tsum_of_summable_norm (u := fun t => A*(ρ*s)^t)
    ((summable_geometric_of_lt_one (mul_nonneg hρ hs) hρs).mul_left A) (fun t => by fun_prop) Metric.isOpen_ball
    fun t z hz => ?_
  rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
  have hz' : ‖z‖ ≤ s := by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
  exact mul_le_mul (ha t) (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity) (by positivity)

/-- A function differentiable on a disk of radius above one has on `[0, 1)` a real power series with square-summable
coefficients for its real part. -/
theorem square_summable_of_differentiableOn {f : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) : ∃ a : ℕ → ℝ, (Summable fun t => a t^2) ∧
      ∀ r : ℝ, r ∈ Icc (0:ℝ) 1 → HasSum (fun t => a t*r^t) (f r).re := by
  let c : ℕ → ℂ := fun n => ((n.factorial:ℂ))⁻¹*iteratedDeriv n f 0
  have hc (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) R) : HasSum (fun n => c n*z^n) (f z) := by
    have h := Complex.hasSum_taylorSeries_on_ball hf hz
    refine h.congr_fun fun n => ?_
    simp only [c, smul_eq_mul, sub_zero]; ring
  set s := (1+R)/2
  have hs1 : 1 < s := by simp only [s]; linarith
  have hsR : s < R := by simp only [s]; linarith
  have h1 := (hc (s:ℂ) (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
                           exact hsR)).summable.norm
  set B := ∑' n, ‖c n*(s:ℂ)^n‖
  have hb (n : ℕ) : ‖c n‖ ≤ B*(s⁻¹)^n := by
    have h2 := h1.le_tsum n fun _ _ => norm_nonneg _
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h2
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact h2
  have hB : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨fun n => (c n).re, ?_, fun r hr => ?_⟩
  · have hg : Summable fun n : ℕ => B^2*((s⁻¹)^2)^n := (summable_geometric_of_lt_one (by positivity) (by
      rw [inv_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith))).mul_left _
    refine hg.of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
    have h2 := (Complex.abs_re_le_norm (c n)).trans (hb n)
    calc _ = |(c n).re|^2 := (sq_abs _).symm
      _ ≤ (B*(s⁻¹)^n)^2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = _ := by ring
  · have h2 := (hc (r:ℂ) (by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1]; linarith [hr.2]))
    have h3 := Complex.hasSum_re h2
    refine h3.congr_fun fun n => ?_
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]

/-- Two functions differentiable on the unit disk that agree on an interval `[ε, r̄]` agree on the disk. -/
theorem eqOn_of_interval {f h : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {ε rbar : ℝ} (h0 : 0 ≤ ε) (h1 : ε < rbar) (h2 : rbar < 1)
    (heq : ∀ r : ℝ, r ∈ Icc ε rbar → f r = h r) : EqOn f h (Metric.ball 0 1) := by
  have hmem (r : ℝ) (hr : r ∈ Icc ε rbar) : (r:ℂ) ∈ Metric.ball (0:ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (h0.trans hr.1)]; linarith [hr.2]
  refine (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hh.analyticOnNhd Metric.isOpen_ball) (convex_ball (0:ℂ) 1).isPreconnected (hmem ε ⟨le_rfl, h1.le⟩) ?_
  have hlim : Tendsto (fun n : ℕ => ((ε+(rbar-ε)*(1/((n:ℝ)+1)) : ℝ):ℂ)) atTop (𝓝[≠] (ε:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h3 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (rbar-ε)).const_add ε
      rw [mul_zero, add_zero] at h3
      exact (Complex.continuous_ofReal.tendsto ε).comp h3
    · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
      have : 0 < (rbar-ε)*(1/((n:ℝ)+1)) := mul_pos (by linarith) (by positivity)
      intro h'; linarith
  refine hlim.frequently (Eventually.frequently (Eventually.of_forall fun n => heq _ ⟨?_, ?_⟩))
  · have : 0 ≤ (rbar-ε)*(1/((n:ℝ)+1)) := mul_nonneg (by linarith) (by positivity)
    linarith
  · have h3 : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have : (rbar-ε)*(1/((n:ℝ)+1)) ≤ (rbar-ε)*1 := mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith

end Series

/-! ### The desk -/

section DeskRule

/-- Perceived gain per date at scale `q` with revision cycle `h`, tax `τ` and charge `ν`. -/
noncomputable def cycleProfit (β b Ah V Th Dh h τ ν q : ℝ) : ℝ := (β*Ah*V-τ*Th)*q-1/2*(b*V+ν*Dh/h)*q^2

/-- The chosen scale under a per-desk cap `c` on expected turnover `q T_h`. -/
noncomputable def cycleScale (β b Ah V Th Dh h τ ν c : ℝ) : ℝ :=
  min (c/Th) (max (β*Ah*V-τ*Th) 0/(b*V+ν*Dh/h))

/-- The printed scale maximizes the perceived gain over the scales `q ≥ 0` with `q T_h ≤ c`, and is the only
maximizer. -/
theorem supp_S20_1_desk (β b Ah V Th Dh h τ ν c : ℝ) (hden : 0 < b*V+ν*Dh/h) (hT : 0 < Th) (hc : 0 < c) :
    let q := cycleScale β b Ah V Th Dh h τ ν c
    (0 ≤ q ∧ q*Th ≤ c) ∧ ∀ q', 0 ≤ q' → q'*Th ≤ c →
      cycleProfit β b Ah V Th Dh h τ ν q' ≤ cycleProfit β b Ah V Th Dh h τ ν q ∧
        (cycleProfit β b Ah V Th Dh h τ ν q' = cycleProfit β b Ah V Th Dh h τ ν q → q' = q) := by
  intro q
  set A := β*Ah*V-τ*Th
  set B := b*V+ν*Dh/h
  set u := max A 0/B
  have hu0 : 0 ≤ u := div_nonneg (le_max_right _ _) hden.le
  have hcT : 0 < c/Th := div_pos hc hT
  have hq0 : 0 ≤ q := le_min hcT.le hu0
  have hqc : q ≤ c/Th := min_le_left _ _
  refine ⟨⟨hq0, by rwa [le_div_iff₀ hT] at hqc⟩, fun q' h0 h1 => ?_⟩
  have h1' : q' ≤ c/Th := by rwa [le_div_iff₀ hT]
  have key : cycleProfit β b Ah V Th Dh h τ ν q-cycleProfit β b Ah V Th Dh h τ ν q' =
      1/2*B*(q'-q)^2+(q-q')*(A-B*q) := by
    unfold cycleProfit; ring
  have hsign : 0 ≤ (q-q')*(A-B*q) := by
    rcases le_total u (c/Th) with hle | hle
    · have hqu : q = u := min_eq_right hle
      rw [hqu]
      rcases le_total 0 A with hA | hA
      · have : A-B*u = 0 := by simp only [u]; rw [max_eq_left hA]; field_simp; ring
        rw [this, mul_zero]
      · have hu : u = 0 := by simp only [u]; rw [max_eq_right hA, zero_div]
        rw [hu]; nlinarith
    · have hqu : q = c/Th := min_eq_left hle
      rw [hqu]
      have hA : 0 < A := by
        by_contra hA; push Not at hA
        have hu : u = 0 := by simp only [u]; rw [max_eq_right hA, zero_div]
        rw [hu] at hle; linarith
      have h3 : c/Th*B ≤ A := by
        have : c/Th ≤ A/B := by simpa only [u, max_eq_left hA.le] using hle
        rwa [le_div_iff₀ hden] at this
      exact mul_nonneg (by linarith) (by linarith)
  have hsq : 0 ≤ 1/2*B*(q'-q)^2 := by positivity
  refine ⟨by linarith, fun h' => ?_⟩
  have h4 : 1/2*B*(q'-q)^2 = 0 := by linarith
  have h5 : (q'-q)^2 = 0 := by
    rcases mul_eq_zero.mp h4 with h | h
    · linarith
    · exact h
  linarith [pow_eq_zero_iff (two_ne_zero) |>.mp h5]

end DeskRule

/-! ### The reference law and the smooth charge -/

section Reference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A stationary reference price: covariances `γ_k` that decay geometrically and a spectrum at least `f > 0`. -/
structure ReferenceLaw (X : ℤ → E) (γ : ℕ → ℝ) (Γ ρ f : ℝ) : Prop where
  cov : ∀ s t, inner ℝ (X s) (X t) = γ (t-s).natAbs
  rate : ρ ∈ Ioo (0:ℝ) 1
  decay : ∀ k, |γ k| ≤ Γ*ρ^k
  pos : 0 < f
  spectrum : ∀ z : ℂ, ‖z‖ = 1 → f ≤ (γ 0+2*∑' k : ℕ, (γ (k+1):ℂ)*z^(k+1)).re

/-- The signal `y_t = (1-r) ∑_{j ≥ 0} r^j x_{t-1-j}` of a desk with memory rate `r`. -/
noncomputable def signal (X : ℤ → E) (r : ℝ) (t : ℤ) : E := filt X (expWeights r) (t-1)

/-- `V = Var(y_t)`. -/
noncomputable def sigV (X : ℤ → E) (r : ℝ) : ℝ := ‖signal X r 0‖^2

/-- `D_h = Var(y_t - y_{t-h})`. -/
noncomputable def sigD (X : ℤ → E) (r : ℝ) (h : ℕ) : ℝ := ‖signal X r 0-signal X r (-(h:ℤ))‖^2

variable {X : ℤ → E} {γ : ℕ → ℝ} {Γ ρ f : ℝ}

theorem ReferenceLaw.norm_le (h : ReferenceLaw X γ Γ ρ f) (t : ℤ) : ‖X t‖ ≤ Real.sqrt (γ 0) := by
  have h1 := h.cov t t
  rw [sub_self, Int.natAbs_zero, real_inner_self_eq_norm_sq] at h1
  rw [← h1, Real.sqrt_sq (norm_nonneg _)]

/-- `E_i(r) = ∑_j r^j γ_{i+1+j}`. -/
noncomputable def tailGen (γ : ℕ → ℝ) (i : ℕ) (z : ℂ) : ℂ := ∑' j : ℕ, (γ (i+1+j):ℂ)*z^j

/-- The spectral generating function `B(z) = γ_0 + 2 ∑_{k ≥ 1} γ_k z^k`. -/
noncomputable def specGen (γ : ℕ → ℝ) (z : ℂ) : ℂ := γ 0+2*z*tailGen γ 0 z

/-- `C_h(z) = 2 {(∑_{i<h} z^i) B(z) - (1+z) ∑_{i<h} z^{h-1-i} E_i(z)}`. -/
noncomputable def adjGen (γ : ℕ → ℝ) (h : ℕ) (z : ℂ) : ℂ :=
  2*((∑ i ∈ Finset.range h, z^i)*specGen γ z-(1+z)*∑ i ∈ Finset.range h, z^(h-1-i)*tailGen γ i z)

/-- The variance and the adjustment variance of the signal: `V = (1-r) B(r)/(1+r)` and `D_h = V (1-r) C_h(r)/B(r)`,
written without division by `B`. -/
theorem signal_moments (h : ReferenceLaw X γ Γ ρ f) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    (sigV X r : ℂ) = (1-r)*specGen γ r/(1+r) ∧ (sigD X r n : ℂ) = (1-r)^2*adjGen γ n r/(1+r) := by
  have hB := h.norm_le
  have hw := expWeights_summable h0 h1
  set y := signal X r
  have hstep (t : ℤ) : y (t+1) = r • y t+(1-r) • X t := by
    change filt X (expWeights r) (t+1-1) = r • filt X (expWeights r) (t-1)+_
    rw [show t+1-1 = (t-1)+1 by ring, filt_step hB hw]
    have e1 : filt X (fun n => expWeights r (n+1)) (t-1) = r • filt X (expWeights r) (t-1) := by
      unfold filt
      rw [← (filt_summable hB hw (t-1)).tsum_const_smul]
      refine tsum_congr fun m => ?_
      rw [smul_smul]; congr 1; unfold expWeights; ring
    rw [e1, sub_add_cancel, add_comm]; congr 2; unfold expWeights; ring
  -- inner products of the signal with prices
  have hyX (t : ℤ) (i : ℕ) : inner ℝ (y t) (X (t+i)) = (1-r)*∑' j : ℕ, γ (i+1+j)*r^j := by
    change inner ℝ (filt X (expWeights r) (t-1)) _ = _
    unfold filt
    rw [real_inner_comm, inner_tsum_right _ (filt_summable hB hw (t-1)), ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [inner_smul_right, real_inner_comm, h.cov, show (t+i-(t-1-j)).natAbs = i+1+j by omega]
    unfold expWeights; ring
  have hreal (i : ℕ) : ((∑' j : ℕ, γ (i+1+j)*r^j : ℝ):ℂ) = tailGen γ i r := by
    unfold tailGen; push_cast; rfl
  set e : ℕ → ℝ := fun i => ∑' j : ℕ, γ (i+1+j)*r^j
  have hstat (s t : ℤ) : inner ℝ (y s) (y t) = inner ℝ (y 0) (y (t-s)) := by
    change inner ℝ (filt X _ _) (filt X _ _) = inner ℝ (filt X _ _) (filt X _ _)
    unfold filt
    rw [inner_tsum_right _ (filt_summable hB hw (t-1)), inner_tsum_right _ (filt_summable hB hw (t-s-1))]
    refine tsum_congr fun j => ?_
    rw [inner_smul_right, inner_smul_right, real_inner_comm, real_inner_comm (X _),
      inner_tsum_right _ (filt_summable hB hw (s-1)), inner_tsum_right _ (filt_summable hB hw (0-1))]
    congr 1
    refine tsum_congr fun l => ?_
    rw [inner_smul_right, inner_smul_right, h.cov, h.cov]; congr 3; omega
  have hV : sigV X r = inner ℝ (y 0) (y 0) := (real_inner_self_eq_norm_sq _).symm
  have h1r : (1:ℝ)+r ≠ 0 := by linarith
  have hVeq : sigV X r*(1+r) = (1-r)*(γ 0+2*r*e 0) := by
    have e1 : inner ℝ (y (0+1)) (y (0+1)) = r^2*sigV X r+2*r*(1-r)*((1-r)*e 0)+(1-r)^2*γ 0 := by
      have e2 := hyX 0 0
      simp only [Nat.cast_zero, add_zero] at e2
      have e3 := h.cov 0 0
      simp only [sub_self, Int.natAbs_zero] at e3
      rw [hstep 0, inner_add_add_self]
      simp only [inner_smul_left, inner_smul_right, conj_trivial]
      rw [real_inner_comm (y 0) (X 0), e2, e3, ← hV]; simp only [e, zero_add]; ring
    rw [hstat, sub_self, ← hV] at e1
    have h2 : (1-r)*(sigV X r*(1+r)) = (1-r)*((1-r)*(γ 0+2*r*e 0)) := by linear_combination e1
    exact mul_left_cancel₀ (by linarith : (1:ℝ)-r ≠ 0) h2
  -- covariance at lag `n`
  have hR (n : ℕ) : inner ℝ (y 0) (y n) = r^n*sigV X r+(1-r)^2*∑ i ∈ Finset.range n, r^(n-1-i)*e i := by
    induction n with
    | zero => simp [hV]
    | succ n ih =>
      have e2 := hyX 0 n
      rw [zero_add] at e2
      rw [Nat.cast_succ, hstep, inner_add_right, inner_smul_right, inner_smul_right, ih, e2, Finset.sum_range_succ]
      have e3 : ∑ i ∈ Finset.range n, r^(n+1-1-i)*e i = r*∑ i ∈ Finset.range n, r^(n-1-i)*e i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.mp hi
        rw [show n+1-1-i = (n-1-i)+1 by omega, pow_succ]; ring
      rw [e3]; simp only [e]; rw [show n+1-1-n = 0 by omega]; ring
  have hD : sigD X r n = 2*(sigV X r-inner ℝ (y 0) (y n)) := by
    change ‖y 0-y (-(n:ℤ))‖^2 = _
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (y 0), ← real_inner_self_eq_norm_sq (y (-(n:ℤ))),
      real_inner_comm (y (-(n:ℤ))) (y 0), hstat (-(n:ℤ)) 0, hstat (-(n:ℤ)) (-(n:ℤ)), sub_self, ← hV, zero_sub, neg_neg]
    ring
  have hgeo : r^n = 1-(1-r)*∑ i ∈ Finset.range n, r^i := by
    have := geom_sum_mul r n; linear_combination -this
  have hDeq : sigD X r n*(1+r) = (1-r)^2*(2*((∑ i ∈ Finset.range n, r^i)*(γ 0+2*r*e 0)-
      (1+r)*∑ i ∈ Finset.range n, r^(n-1-i)*e i)) := by
    rw [hD, hR, hgeo]; linear_combination 2*(1-r)*(∑ i ∈ Finset.range n, r^i)*hVeq
  have hc1r : (1:ℂ)+r ≠ 0 := by exact_mod_cast h1r
  constructor
  · rw [eq_div_iff hc1r]
    have := congrArg (fun x : ℝ => (x:ℂ)) hVeq
    push_cast at this
    rw [this]; unfold specGen; rw [← hreal 0]
  · rw [eq_div_iff hc1r]
    have := congrArg (fun x : ℝ => (x:ℂ)) hDeq
    push_cast at this
    rw [this]; unfold adjGen specGen
    congr 3
    · rw [← hreal 0]
    · congr 1; exact Finset.sum_congr rfl fun i _ => by rw [← hreal i]

theorem tailGen_differentiableOn (h : ReferenceLaw X γ Γ ρ f) (i : ℕ) {s : ℝ} (hs : 0 ≤ s) (hρs : ρ*s < 1) :
    DifferentiableOn ℂ (tailGen γ i) (Metric.ball 0 s) := by
  refine series_differentiableOn (A := Γ*ρ^(i+1)) h.rate.1.le hs hρs fun t => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (h.decay _).trans (le_of_eq ?_); rw [pow_add]; ring

theorem specGen_differentiableOn (h : ReferenceLaw X γ Γ ρ f) {s : ℝ} (hs : 0 ≤ s) (hρs : ρ*s < 1) :
    DifferentiableOn ℂ (specGen γ) (Metric.ball 0 s) := by
  unfold specGen
  exact (differentiableOn_const _).add (((differentiableOn_const _).mul differentiableOn_id).mul
    (tailGen_differentiableOn h 0 hs hρs))

theorem adjGen_differentiableOn (h : ReferenceLaw X γ Γ ρ f) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hρs : ρ*s < 1) :
    DifferentiableOn ℂ (adjGen γ n) (Metric.ball 0 s) := by
  unfold adjGen
  refine (differentiableOn_const _).mul (((by fun_prop : DifferentiableOn ℂ (fun z : ℂ =>
    ∑ i ∈ Finset.range n, z^i) _).mul
    (specGen_differentiableOn h hs hρs)).sub ((by fun_prop : DifferentiableOn ℂ (fun z : ℂ => 1+z) _).mul ?_))
  exact DifferentiableOn.fun_sum fun i _ => (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => z^(n-1-i)) _).mul
    (tailGen_differentiableOn h i hs hρs)

/-- A radius above one on which all the series converge. -/
theorem ReferenceLaw.radius (h : ReferenceLaw X γ Γ ρ f) : ∃ s, 1 < s ∧ ρ*s < 1 := by
  have h1 := h.rate
  refine ⟨(1+1/ρ)/2, ?_, ?_⟩
  · have : 1 < 1/ρ := (one_lt_div h1.1).mpr h1.2
    linarith
  · have : ρ*((1+1/ρ)/2) = (ρ+1)/2 := by have := h1.1.ne'; field_simp
    rw [this]; linarith [h1.2]

/-- **The real part of `B` is at least the lower bound of the spectrum on the whole closed disk** (minimum
principle). -/
theorem specGen_re (h : ReferenceLaw X γ Γ ρ f) (z : ℂ) (hz : ‖z‖ ≤ 1) : f ≤ (specGen γ z).re := by
  obtain ⟨s, hs1, hs⟩ := h.radius
  have hd := specGen_differentiableOn h (by linarith) hs
  have hsub : Metric.closedBall (0:ℂ) 1 ⊆ Metric.ball 0 s := Metric.closedBall_subset_ball hs1
  have hexp : DiffContOnCl ℂ (fun z => Complex.exp (-(specGen γ z))) (Metric.ball 0 1) :=
    ((hd.mono hsub).neg.cexp).diffContOnCl_ball (by rfl)
  have hfr : ∀ w ∈ frontier (Metric.ball (0:ℂ) 1), ‖Complex.exp (-(specGen γ w))‖ ≤ Real.exp (-f) := by
    intro w hw
    rw [frontier_ball (0:ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
    rw [Complex.norm_exp, Complex.neg_re]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have h1 := h.spectrum w hw
    have h2 : specGen γ w = γ 0+2*∑' k : ℕ, (γ (k+1):ℂ)*w^(k+1) := by
      unfold specGen tailGen
      rw [mul_assoc, ← tsum_mul_left]; congr 2
      exact tsum_congr fun k => by rw [show 0+1+k = k+1 by ring]; ring
    rw [h2]; exact h1
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hexp hfr (z := z) (by
    rw [closure_ball (0:ℂ) one_ne_zero]; simpa using hz)
  rw [Complex.norm_exp, Complex.neg_re] at h1
  linarith [Real.exp_le_exp.mp h1]

/-- The incidence `(1 - q¹/q⁰)/(1-r)` of a policy that moves the scale of a desk from `q⁰` to `q¹`. -/
noncomputable def incidence (q0 q1 r : ℝ) : ℝ := (1-q1/q0)/(1-r)

/-- **The smooth component of the incidence.** For the reference law and any revision cycle `n ≥ 1` there is `ν₀ > 0`
such that for every `0 ≤ ν < ν₀` the function `A ν (D_n/n)/{(b V + ν D_n/n)(1-r)}` is on `[0,1)` a power series with
square-summable coefficients. -/
theorem smooth_component (h : ReferenceLaw X γ Γ ρ f) (b A : ℝ) (hb : 0 < b) (n : ℕ) (hn : 1 ≤ n) :
    ∃ ν0 > 0, ∀ ν, 0 ≤ ν → ν < ν0 → ∃ a : ℕ → ℝ, (Summable fun t => a t^2) ∧ ∀ r : ℝ, 0 ≤ r → r < 1 →
      HasSum (fun t => a t*r^t) (A*(ν*(sigD X r n/n)/(b*sigV X r+ν*(sigD X r n/n)))/(1-r)) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨s, hs1, hs⟩ := h.radius
  have hs0 : 0 ≤ s := by linarith
  have hsub : Metric.closedBall (0:ℂ) 1 ⊆ Metric.ball 0 s := Metric.closedBall_subset_ball hs1
  have dB := specGen_differentiableOn h hs0 hs
  have dC := adjGen_differentiableOn h n hs0 hs
  -- a bound for the adjustment term on the closed disk
  let Q : ℂ → ℂ := fun z => (1-z)*adjGen γ n z/n
  have dQ : DifferentiableOn ℂ Q (Metric.ball 0 s) :=
    ((by fun_prop : DifferentiableOn ℂ (fun z : ℂ => 1-z) _).mul dC).div_const _
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn (dQ.continuousOn.mono hsub)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨b*f/(M+1), by have := h.pos; positivity, fun ν hν0 hν1 => ?_⟩
  let D : ℂ → ℂ := fun z => b*specGen γ z+ν*Q z
  have dD : DifferentiableOn ℂ D (Metric.ball 0 s) := (dB.const_mul _).add (dQ.const_mul _)
  have hDre (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 < (D z).re := by
    have h1 := specGen_re h z hz
    have h2 := hM z (by simpa using hz)
    have h3 := (Complex.abs_re_le_norm (Q z)).trans h2
    have h4 : (D z).re = b*(specGen γ z).re+ν*(Q z).re := by simp [D]
    have h5 : ν*M < b*f := by
      rw [lt_div_iff₀ (by positivity)] at hν1; nlinarith
    rw [h4]
    have h6 := mul_le_mul_of_nonneg_left h1 hb.le
    have h7 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h3) hν0
    linarith
  -- the denominator has no zero on a slightly larger disk
  obtain ⟨s', hs'1, hs's, hD0⟩ : ∃ s', 1 < s' ∧ s' ≤ s ∧ ∀ z ∈ Metric.ball (0:ℂ) s', D z ≠ 0 := by
    have hopen : IsOpen (Metric.ball (0:ℂ) s ∩ D ⁻¹' {0}ᶜ) :=
      dD.continuousOn.isOpen_inter_preimage Metric.isOpen_ball isOpen_compl_singleton
    have hcov : Metric.closedBall (0:ℂ) 1 ⊆ Metric.ball (0:ℂ) s ∩ D ⁻¹' {0}ᶜ := fun z hz =>
      ⟨hsub hz, fun h0 => by
        have h1 := hDre z (by simpa using hz)
        rw [mem_singleton_iff.mp h0] at h1; simp at h1⟩
    obtain ⟨δ, hδ, hδs⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open hopen hcov
    refine ⟨min s (1+δ), lt_min hs1 (by linarith), min_le_left _ _, fun z hz => ?_⟩
    have h1 : z ∈ Metric.thickening δ (Metric.closedBall (0:ℂ) 1) := by
      rw [thickening_closedBall hδ zero_le_one]
      exact Metric.ball_subset_ball (by rw [add_comm]; exact min_le_right _ _) hz
    exact (hδs h1).2
  have hsub' := Metric.ball_subset_ball (x := (0:ℂ)) hs's
  obtain ⟨a, ha, has⟩ := square_summable_of_differentiableOn (f := fun z => A*(ν*(adjGen γ n z/n)/D z)) hs'1
    (((((dC.mono hsub').div_const _).const_mul _).div (dD.mono hsub') hD0).const_mul _)
  refine ⟨a, ha, fun r h0 h1 => ?_⟩
  have h2 := has r ⟨h0, h1.le⟩
  convert h2 using 1
  obtain ⟨eV, eD⟩ := signal_moments h h0 h1 n
  have hne := hD0 r (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg h0]; linarith)
  have h3 : ((A*(ν*(sigD X r n/n)/(b*sigV X r+ν*(sigD X r n/n)))/(1-r) : ℝ):ℂ) =
      A*(ν*(adjGen γ n r/n)/D r) := by
    push_cast
    rw [eV, eD]
    have e1 : (1:ℂ)-r ≠ 0 := by exact_mod_cast (by linarith : (1:ℝ)-r ≠ 0)
    have e2 : (1:ℂ)+r ≠ 0 := by exact_mod_cast (by linarith : (1:ℝ)+r ≠ 0)
    have e3 : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    have e4 : b*((1-(r:ℂ))*specGen γ r/(1+r))+ν*((1-r)^2*adjGen γ n r/(1+r)/n) = (1-r)/(1+r)*D r := by
      simp only [D, Q]; field_simp
    rw [e4]
    field_simp
  rw [← Complex.ofReal_re (A*(ν*(sigD X r n/n)/(b*sigV X r+ν*(sigD X r n/n)))/(1-r)), h3]

/-- **Proposition S20.1(i) and Theorem S22.3(i), the series.** For a small enough quadratic charge alone (`h = 1`, no
tax, no cap) the incidence `g(r) = (1 - q¹/q⁰)/(1-r)` is on `[0,1)` a power series with square-summable coefficients. -/
theorem supp_S20_1_i_series (h : ReferenceLaw X γ Γ ρ f) (β b : ℝ) (hβ : 0 < β) (hb : 0 < b) :
    ∃ ν0 > 0, ∀ ν, 0 < ν → ν < ν0 → ∃ a : ℕ → ℝ, (Summable fun t => a t^2) ∧ ∀ r : ℝ, 0 ≤ r → r < 1 →
      HasSum (fun t => a t*r^t) (incidence (β/b) (β*sigV X r/(b*sigV X r+ν*sigD X r 1)) r) := by
  obtain ⟨ν0, hν0, hmain⟩ := smooth_component h b 1 hb 1 le_rfl
  refine ⟨ν0, hν0, fun ν h1 h2 => ?_⟩
  obtain ⟨a, ha, has⟩ := hmain ν h1.le h2
  refine ⟨a, ha, fun r h0 hr => ?_⟩
  convert has r h0 hr using 1
  have hV : 0 < sigV X r := by
    obtain ⟨eV, -⟩ := signal_moments h h0 hr 1
    have h3 := specGen_re h r (by rw [Complex.norm_real, Real.norm_of_nonneg h0]; exact hr.le)
    have h4 : sigV X r = (1-r)*(specGen γ r).re/(1+r) := by
      have h5 := congrArg Complex.re eV
      rw [Complex.ofReal_re] at h5
      rw [h5, show (1-(r:ℂ))*specGen γ r/(1+r) = (((1-r)/(1+r) : ℝ):ℂ)*specGen γ r by push_cast; ring,
        Complex.re_ofReal_mul]; ring
    rw [h4]; have h6 := h.pos.trans_le h3; have : 0 < 1-r := by linarith
    positivity
  have hD : 0 ≤ sigD X r 1 := sq_nonneg _
  have hden : b*sigV X r+ν*sigD X r 1 ≠ 0 := by positivity
  unfold incidence
  simp only [Nat.cast_one, div_one, one_mul]
  congr 1
  field_simp; ring

/-- **Proposition S20.1(ii), scheduled revisions.** With a cycle of `n ≥ 1` dates, `A_n = n^{-1} ∑_{j<n} ρ_b^j`, and
a small charge, the incidence is `(1 - A_n)/(1-r)` plus a component with a square-summable power series; the first
term vanishes when `ρ_b = 1`; and on a population it contributes `(1 - A_n)` times the aggregate feedback `∑_i
w_i/(1-r_i)`, a multiple of the initial budget net of persistence. -/
theorem supp_S20_1_ii (h : ReferenceLaw X γ Γ ρ f) (β b ρb : ℝ) (hβ : 0 < β) (hb : 0 < b) (n : ℕ) (hn : 1 ≤ n) :
    let An := (∑ j ∈ Finset.range n, ρb^j)/n
    (∃ ν0 > 0, ∀ ν, 0 < ν → ν < ν0 → ∃ a : ℕ → ℝ, (Summable fun t => a t^2) ∧ ∀ r : ℝ, 0 ≤ r → r < 1 →
      HasSum (fun t => a t*r^t)
        (incidence (β/b) (β*An*sigV X r/(b*sigV X r+ν*(sigD X r n/n))) r-(1-An)/(1-r))) ∧
      (ρb = 1 → An = 1) ∧ ∀ {ι : Type*} (s : Finset ι) (w r : ι → ℝ) (κ : ℝ),
        κ*∑ i ∈ s, w i*((1-An)/(1-r i)) = (1-An)*(κ*∑ i ∈ s, w i/(1-r i)) := by
  intro An
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  refine ⟨?_, fun h1 => by simp only [An]; rw [h1]; simp [hn0], fun s w r κ => ?_⟩
  · obtain ⟨ν0, hν0, hmain⟩ := smooth_component h b An hb n hn
    refine ⟨ν0, hν0, fun ν h1 h2 => ?_⟩
    obtain ⟨a, ha, has⟩ := hmain ν h1.le h2
    refine ⟨a, ha, fun r h0 hr => ?_⟩
    convert has r h0 hr using 1
    have hV : 0 < sigV X r := by
      obtain ⟨eV, -⟩ := signal_moments h h0 hr 1
      have h3 := specGen_re h r (by rw [Complex.norm_real, Real.norm_of_nonneg h0]; exact hr.le)
      have h4 : sigV X r = (1-r)*(specGen γ r).re/(1+r) := by
        have h5 := congrArg Complex.re eV
        rw [Complex.ofReal_re] at h5
        rw [h5, show (1-(r:ℂ))*specGen γ r/(1+r) = (((1-r)/(1+r) : ℝ):ℂ)*specGen γ r by push_cast; ring,
          Complex.re_ofReal_mul]; ring
      rw [h4]; have h6 := h.pos.trans_le h3; have : 0 < 1-r := by linarith
      positivity
    have hD : 0 ≤ ν*(sigD X r n/n) := mul_nonneg h1.le (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    have hden : b*sigV X r+ν*(sigD X r n/n) ≠ 0 := by positivity
    have h1r : 1-r ≠ 0 := by linarith
    unfold incidence
    rw [← sub_div]; congr 1
    generalize ν*(sigD X r n/n) = Y at hden hD ⊢
    field_simp; ring
  · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end Reference

/-! ### The tax under white-noise reference prices -/

section Tax

/-- **Proposition S20.1(i), the proportional tax.** White-noise reference prices of variance `γ₀`:
`V = γ₀ (1-r)/(1+r)`, `D = 2 V (1-r)`, `T = √(2D/π)`. With `d = 2τ/(β √(π γ₀))` the tax changes the scale by
`1 - q¹/q⁰ = d √(1+r)` wherever that is at most one, so for `d √2 ≤ 1` every desk with `r < 1` stays active. On no
interval `[0, r̄]`, `0 < r̄ < 1`, does the incidence `d √(1+r)/(1-r)` agree with a power series with square-summable
coefficients. -/
theorem supp_S20_1_i_tax (β b γ0 τ : ℝ) (hβ : 0 < β) (hb : 0 < b) (hγ : 0 < γ0) (hτ : 0 < τ) :
    let d := 2*τ/(β*Real.sqrt (Real.pi*γ0))
    let V := fun r : ℝ => γ0*(1-r)/(1+r)
    let T := fun r : ℝ => Real.sqrt (2*(2*V r*(1-r))/Real.pi)
    0 < d ∧ (∀ r, 0 ≤ r → r < 1 → 1-((β*V r-τ*T r)/(b*V r))/(β/b) = d*Real.sqrt (1+r)) ∧
      (d*Real.sqrt 2 ≤ 1 → ∀ r, 0 ≤ r → r < 1 → 0 < β*V r-τ*T r) ∧
      ∀ rbar, 0 < rbar → rbar < 1 → ¬∃ a : ℕ → ℝ, (Summable fun t => a t^2) ∧
        ∀ r : ℝ, r ∈ Icc 0 rbar → HasSum (fun t => a t*r^t) (d*Real.sqrt (1+r)/(1-r)) := by
  intro d V T
  have hd : 0 < d := by have := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hγ); positivity
  have key (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : τ*T r = d*Real.sqrt (1+r)*(β*V r) := by
    have hr1 : 0 < 1-r := by linarith
    have hr2 : 0 < 1+r := by linarith
    have h2 : T r = 2*(1-r)*Real.sqrt γ0/(Real.sqrt Real.pi*Real.sqrt (1+r)) := by
      simp only [T, V]
      rw [show 2*(2*(γ0*(1-r)/(1+r))*(1-r))/Real.pi = (2*(1-r))^2*γ0/(Real.pi*(1+r)) by field_simp,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_mul Real.pi_pos.le]
    rw [h2]; simp only [d, V]
    rw [Real.sqrt_mul Real.pi_pos.le]
    have s1 := Real.sqrt_pos.mpr hγ
    have s2 := Real.sqrt_pos.mpr Real.pi_pos
    have s3 := Real.sqrt_pos.mpr hr2
    have e1 := Real.mul_self_sqrt hγ.le
    have e3 := Real.mul_self_sqrt hr2.le
    field_simp
    have e1' : Real.sqrt γ0^2 = γ0 := by rw [pow_two]; exact e1
    have e3' : Real.sqrt (1+r)^2 = 1+r := by rw [pow_two]; exact e3
    rw [e1', e3']; ring
  have hV (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : 0 < V r := by
    have hr1 : 0 < 1-r := by linarith
    simp only [V]; positivity
  refine ⟨hd, fun r h0 h1 => ?_, fun hact r h0 h1 => ?_, fun rbar hr0 hr1 ⟨a, ha, has⟩ => ?_⟩
  · have hv := hV r h0 h1
    rw [key r h0 h1]; field_simp; ring
  · have hv := hV r h0 h1
    rw [key r h0 h1]
    have h2 : d*Real.sqrt (1+r) < 1 := by
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by linarith) (by linarith : 1+r < 2)) hd) hact
    nlinarith [mul_pos hβ hv]
  · -- square the identity and continue it to the unit disk
    set A := Real.sqrt (∑' t, a t^2)
    have hab (t : ℕ) : |a t| ≤ A := Real.abs_le_sqrt (ha.le_tsum t fun _ _ => sq_nonneg _)
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    let F : ℂ → ℂ := fun z => ∑' t, (a t:ℂ)*z^t
    have hF (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) : DifferentiableOn ℂ F (Metric.ball 0 s) :=
      series_differentiableOn (A := A) zero_le_one hs0 (by linarith) fun t => by
        rw [Complex.norm_real, Real.norm_eq_abs, one_pow, mul_one]; exact hab t
    have hF1 : DifferentiableOn ℂ F (Metric.ball 0 1) := fun z hz => by
      rw [Metric.mem_ball, dist_zero_right] at hz
      have h1 := hF ((‖z‖+1)/2) (by positivity) (by linarith)
      exact (h1.differentiableAt (Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right]; linarith))).differentiableWithinAt
    have hreal (r : ℝ) : F r = ((∑' t, a t*r^t : ℝ):ℂ) := by simp only [F]; push_cast; rfl
    have heq := eqOn_of_interval (f := fun z => F z^2*(1-z)^2) (h := fun z => (d:ℂ)^2*(1+z))
      ((hF1.pow 2).mul (by fun_prop)) (by fun_prop) le_rfl hr0 hr1 fun r hr => by
        have h1 := (has r hr).tsum_eq
        have h2 : 1-r ≠ 0 := by linarith [hr.2]
        have h3 := Real.sq_sqrt (by linarith [hr.1] : 0 ≤ 1+r)
        rw [hreal, h1]
        have h4 : (d*Real.sqrt (1+r)/(1-r))^2*(1-r)^2 = d^2*(1+r) := by
          rw [div_pow, mul_pow, h3, div_mul_cancel₀ _ (pow_ne_zero 2 h2)]
        exact_mod_cast congrArg (fun x : ℝ => (x:ℂ)) h4
    -- near `r = 1` the square-summable series is too small
    have hsmall (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) : d^2 ≤ A^2*(1-r) := by
      have h2 := heq (show (r:ℂ) ∈ Metric.ball (0:ℂ) 1 by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg h0]; exact h1)
      dsimp only at h2
      rw [hreal] at h2
      have h3 : (∑' t, a t*r^t)^2*(1-r)^2 = d^2*(1+r) := by exact_mod_cast h2
      have h4 : (∑' t, a t*r^t)^2*(1-r^2) ≤ A^2 := by
        have hr2 : r^2 < 1 := by nlinarith
        have hg := hasSum_geometric_of_lt_one (sq_nonneg r) hr2
        have hg' : HasSum (fun t => (r^t)^2) (1-r^2)⁻¹ := hg.congr_fun fun t => by ring
        have hs : Summable fun t => a t*r^t := by
          refine Summable.of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_left A) fun t => ?_
          rw [norm_mul, norm_pow, Real.norm_of_nonneg h0, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hab t) (pow_nonneg h0 _)
        have h5 : (∑' t, a t*r^t)^2 ≤ (∑' t, a t^2)*(1-r^2)⁻¹ := by
          have hlim := (hs.hasSum.tendsto_sum_nat).pow 2
          refine le_of_tendsto hlim (Eventually.of_forall fun N => ?_)
          refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul (ha.sum_le_tsum _ fun _ _ => sq_nonneg _)
            (sum_le_hasSum _ (fun _ _ => sq_nonneg _) hg') (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (tsum_nonneg fun _ => sq_nonneg _))
        rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)] at h5
        rwa [Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
      have h6 : 0 < 1+r := by linarith
      have h7 : d^2*(1+r)^2 ≤ A^2*(1-r) := by
        calc d^2*(1+r)^2 = (∑' t, a t*r^t)^2*(1-r^2)*(1-r) := by linear_combination -(1+r)*h3
          _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by linarith)
      calc d^2 ≤ d^2*(1+r)^2 := le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
        _ ≤ _ := h7
    have h8 := hsmall (1-min (1/2) (d^2/(2*(A^2+1)))) (by linarith [min_le_left (1/2) (d^2/(2*(A^2+1)))])
      (by have : 0 < min (1/2) (d^2/(2*(A^2+1))) := lt_min (by norm_num) (by positivity)
          linarith)
    rw [sub_sub_cancel] at h8
    have h9 : A^2*min (1/2) (d^2/(2*(A^2+1))) ≤ A^2*(d^2/(2*(A^2+1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
    have h10 : A^2*(d^2/(2*(A^2+1))) ≤ d^2/2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith [sq_nonneg d, sq_nonneg A]
    nlinarith [sq_pos_of_pos hd]

end Tax

end Paper1Revision95D
