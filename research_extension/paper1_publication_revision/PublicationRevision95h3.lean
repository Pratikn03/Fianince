import PublicationRevision95b10
import PublicationRevision95h2

/-!
# Paper 1, Revision 95H, part 3: the variance of a desk's signal and of its revision, and the desk's scale

* `IsSignal`: `y` is the normalized filter `y_{t+1} = r y_t + (1 - r) x_{t+1}` of a reference process, with bounded
  second moments.
* `signal_var`, `signal_revision`: `Var y_t = (1-r) B(r)/(1+r)` and `Var(y_{t+h} - y_t) = (1-r)² C_h(r)/(1+r)`.
* `deskGain`, `deskScale`, `deskScale_opt`: the desk's perceived gain without tax and cap, and its only maximizer.
* `incidence_eq`: the incidence of a change of charge and cycle is `(1-A)/(1-r)` plus the value of the incidence series.
-/

open Set Filter MeasureTheory ProbabilityTheory PowerSeries
open scoped BigOperators Topology

namespace Paper1Revision95H

open Paper1Revision95B (cs int_mul)

section Signal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The desk's signal: a normalized geometric filter of `x`, with second moments bounded over time. -/
structure IsSignal (P : Measure Ω) (x : ℤ → Ω → ℝ) (r : ℝ) (y : ℤ → Ω → ℝ) : Prop where
  mem : ∀ t, MemLp (y t) 2 P
  step : ∀ t, ∀ᵐ ω ∂P, y (t+1) ω = r*y t ω+(1-r)*x (t+1) ω
  bounded : ∃ C : ℝ, ∀ t, ∫ ω, (y t ω)^2 ∂P ≤ C

/-- A second-order stationary reference process with covariances `γ`. -/
structure IsRef (P : Measure Ω) (x : ℤ → Ω → ℝ) (γ : ℕ → ℝ) : Prop where
  mem : ∀ t, MemLp (x t) 2 P
  cov : ∀ (t : ℤ) (n : ℕ), ∫ ω, x t ω*x (t+n) ω ∂P = γ n

/-- A bounded solution of `c_t = q c_{t-1} + d` is constant. -/
theorem bounded_fixed {c : ℤ → ℝ} {q d B : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hB : ∀ t, |c t| ≤ B)
    (h : ∀ t, c (t+1) = q*c t+d) (t : ℤ) : c t = d/(1-q) := by
  have h1 : 1-q ≠ 0 := by linarith
  set e := d/(1-q) with he
  have hed : e = q*e+d := by rw [he]; field_simp; ring
  have hit (n : ℕ) : ∀ t, |c t-e| ≤ q^n*(B+|e|) := by
    induction n with
    | zero => intro t; rw [pow_zero, one_mul]; exact (abs_sub _ _).trans (add_le_add (hB t) le_rfl)
    | succ n ih =>
      intro t
      have h2 := h (t-1)
      rw [sub_add_cancel] at h2
      have h3 : c t-e = q*(c (t-1)-e) := by rw [h2]; linarith
      rw [h3, abs_mul, abs_of_nonneg hq0]
      calc _ ≤ q*(q^n*(B+|e|)) := mul_le_mul_of_nonneg_left (ih _) hq0
        _ = _ := by ring
  have hl : Tendsto (fun n : ℕ => q^n*(B+|e|)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (B+|e|)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' hl fun n => hit n t))

theorem moment_bound {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) {A B : ℝ} (h1 : ∫ ω, (f ω)^2 ∂P ≤ A)
    (h2 : ∫ ω, (g ω)^2 ∂P ≤ B) : |∫ ω, f ω*g ω ∂P| ≤ Real.sqrt A*Real.sqrt B :=
  abs_integral_le_integral_abs.trans ((cs hf hg).trans (mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- `a_n = ∑_{s ≥ 0} r^s γ_{s+n}`. -/
noncomputable def tailSum (r : ℝ) (γ : ℕ → ℝ) (n : ℕ) : ℝ := ∑' s : ℕ, r^s*γ (s+n)

/-- `p_h = ∑_{m ≥ 0} r^m γ_{|m-h|}`. -/
noncomputable def peakSum (r : ℝ) (γ : ℕ → ℝ) (h : ℕ) : ℝ := ∑' m : ℕ, r^m*γ (lagDist m h)

variable {x y : ℤ → Ω → ℝ} {r Γ ρ : ℝ} {γ : ℕ → ℝ}

theorem shift_summable (hr0 : 0 ≤ r) (hr1 : r < 1) {B : ℝ} (hγ : ∀ k, |γ k| ≤ B) (f : ℕ → ℕ) :
    Summable fun s => r^s*γ (f s) := by
  refine Summable.of_norm_bounded (g := fun s => B*r^s) ((summable_geometric_of_lt_one hr0 hr1).mul_left B) fun s => ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hr0, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hγ _) (pow_nonneg hr0 s)

theorem tailSum_succ (hr0 : 0 ≤ r) (hr1 : r < 1) {B : ℝ} (hγ : ∀ k, |γ k| ≤ B) (n : ℕ) :
    tailSum r γ n = γ n+r*tailSum r γ (n+1) := by
  unfold tailSum
  rw [(shift_summable hr0 hr1 hγ fun s => s+n).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · exact tsum_congr fun s => by rw [pow_succ, show s+1+n = s+(n+1) by ring]; ring

theorem peakSum_zero (r : ℝ) (γ : ℕ → ℝ) : peakSum r γ 0 = tailSum r γ 0 := by
  unfold peakSum tailSum
  exact tsum_congr fun m => by rw [show lagDist m 0 = m+0 by unfold lagDist; omega]

theorem peakSum_succ (hr0 : 0 ≤ r) (hr1 : r < 1) {B : ℝ} (hγ : ∀ k, |γ k| ≤ B) (h : ℕ) :
    peakSum r γ (h+1) = γ (h+1)+r*peakSum r γ h := by
  unfold peakSum
  rw [(shift_summable hr0 hr1 hγ fun m => lagDist m (h+1)).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · rw [show lagDist 0 (h+1) = h+1 by unfold lagDist; omega]; simp
  · exact tsum_congr fun m => by rw [pow_succ, show lagDist (m+1) (h+1) = lagDist m h by unfold lagDist; omega]; ring

/-- Cross moments of the signal and the later values of the process. -/
theorem signal_cross [IsProbabilityMeasure P] (hx : IsRef P x γ) (hy : IsSignal P x r y) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (n : ℕ)
    (t : ℤ) : ∫ ω, x (t+n) ω*y t ω ∂P = (1-r)*tailSum r γ n := by
  obtain ⟨C, hC⟩ := hy.bounded
  have hx2 (t : ℤ) : ∫ ω, (x t ω)^2 ∂P = γ 0 := by
    have := hx.cov t 0
    rw [← this]; exact integral_congr_ae (ae_of_all _ fun ω => by simp [pow_two])
  have hγb (k : ℕ) : |γ k| ≤ γ 0 := by
    rw [← hx.cov 0 k]
    refine (moment_bound (hx.mem _) (hx.mem _) (hx2 _).le (hx2 _).le).trans ?_
    rw [Real.mul_self_sqrt]; rw [← hx2 0]; exact integral_nonneg fun _ => sq_nonneg _
  set B := Real.sqrt (γ 0)*Real.sqrt C
  have hb (n : ℕ) (t : ℤ) : |∫ ω, x (t+n) ω*y t ω ∂P| ≤ B := moment_bound (hx.mem _) (hy.mem _) (hx2 _).le (hC _)
  have hstep (n : ℕ) (t : ℤ) : ∫ ω, x (t+n) ω*y t ω ∂P = r*(∫ ω, x ((t-1)+(n+1 : ℕ)) ω*y (t-1) ω ∂P)+(1-r)*γ n := by
    have i1 := int_mul (hx.mem (t+n)) (hy.mem (t-1))
    have i2 := int_mul (hx.mem (t+n)) (hx.mem t)
    have e1 : ∫ ω, x (t+n) ω*x t ω ∂P = γ n := by
      rw [← hx.cov t n]; exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
    rw [show (t-1)+((n+1 : ℕ):ℤ) = t+n by push_cast; ring, ← e1, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul r) (i2.const_mul (1-r))]
    refine integral_congr_ae ?_
    filter_upwards [hy.step (t-1)] with ω hω
    rw [sub_add_cancel] at hω
    rw [hω]; ring
  have hpart (m : ℕ) : ∀ (n : ℕ) (t : ℤ), ∫ ω, x (t+n) ω*y t ω ∂P =
      (1-r)*(∑ s ∈ Finset.range m, r^s*γ (s+n))+r^m*∫ ω, x ((t-m)+(n+m : ℕ)) ω*y (t-m) ω ∂P := by
    induction m with
    | zero => intro n t; simp
    | succ m ih =>
      intro n t
      rw [ih n t, hstep (n+m) (t-m), Finset.sum_range_succ,
        show t-((m+1 : ℕ):ℤ) = t-m-1 by push_cast; ring, show n+(m+1) = n+m+1 by ring, show m+n = n+m by ring]
      ring
  have hl : Tendsto (fun m : ℕ => (1-r)*(∑ s ∈ Finset.range m, r^s*γ (s+n))+
      r^m*∫ ω, x ((t-m)+(n+m : ℕ)) ω*y (t-m) ω ∂P) atTop (𝓝 ((1-r)*tailSum r γ n+0)) := by
    refine (((shift_summable hr0 hr1 hγb fun s => s+n).hasSum.tendsto_sum_nat).const_mul (1-r)).add ?_
    refine squeeze_zero_norm (a := fun m => r^m*B) (fun m => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 m)]
      exact mul_le_mul_of_nonneg_left (hb _ _) (pow_nonneg hr0 m)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const B
  rw [add_zero] at hl
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun m => hpart m n t) hl

/-- Autocovariances of the signal: `(1+r) E y_{t+h} y_t = (1-r) (p_h + r a_{h+1})`. -/
theorem signal_auto [IsProbabilityMeasure P] (hx : IsRef P x γ) (hy : IsSignal P x r y) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ℕ)
    (t : ℤ) : (1+r)*∫ ω, y (t+h) ω*y t ω ∂P = (1-r)*(peakSum r γ h+r*tailSum r γ (h+1)) := by
  obtain ⟨C, hC⟩ := hy.bounded
  have hx2 (t : ℤ) : ∫ ω, (x t ω)^2 ∂P = γ 0 := by
    have := hx.cov t 0
    rw [← this]; exact integral_congr_ae (ae_of_all _ fun ω => by simp [pow_two])
  have hγb (k : ℕ) : |γ k| ≤ γ 0 := by
    rw [← hx.cov 0 k]
    refine (moment_bound (hx.mem _) (hx.mem _) (hx2 _).le (hx2 _).le).trans ?_
    rw [Real.mul_self_sqrt]; rw [← hx2 0]; exact integral_nonneg fun _ => sq_nonneg _
  induction h generalizing t with
  | zero =>
    have hr2 : r^2 < 1 := by nlinarith
    have hfix := bounded_fixed (c := fun t => ∫ ω, y t ω*y t ω ∂P) (q := r^2)
      (d := 2*(r*(1-r))*((1-r)*tailSum r γ 1)+(1-r)^2*γ 0) (sq_nonneg r) hr2
      (fun t => moment_bound (hy.mem t) (hy.mem t) (hC t) (hC t)) (fun t => by
        have i1 := int_mul (hy.mem t) (hy.mem t)
        have i2 := int_mul (hx.mem (t+1)) (hy.mem t)
        have i3 := int_mul (hx.mem (t+1)) (hx.mem (t+1))
        have e2 := signal_cross hx hy hr0 hr1 1 t
        have e3 : ∫ ω, x (t+1) ω*x (t+1) ω ∂P = γ 0 := by simpa using hx.cov (t+1) 0
        rw [Nat.cast_one] at e2
        have e4 := integral_add (((i1.const_mul (r^2)).add (i2.const_mul (2*(r*(1-r)))))) (i3.const_mul ((1-r)^2))
        have e5 := integral_add (i1.const_mul (r^2)) (i2.const_mul (2*(r*(1-r))))
        simp only [integral_const_mul] at e4 e5
        rw [e2] at e5
        rw [e3] at e4
        rw [← add_assoc]
        refine Eq.trans ?_ (e4.trans (congrArg (fun z => z+_) e5))
        refine integral_congr_ae ?_
        filter_upwards [hy.step t] with ω hω
        simp only [Pi.add_apply]
        rw [hω]; ring) t
    simp only [Nat.cast_zero, add_zero]
    rw [hfix, peakSum_zero, tailSum_succ hr0 hr1 hγb 0]
    have : 1-r^2 ≠ 0 := by linarith
    have h3 : 1-r^2 = (1-r)*(1+r) := by ring
    have h4 : 1-r ≠ 0 := by linarith
    have h5 : 1+r ≠ 0 := by linarith
    rw [h3]
    field_simp
    ring
  | succ h ih =>
    have i1 := int_mul (hy.mem (t+h)) (hy.mem t)
    have i2 := int_mul (hx.mem (t+(h+1 : ℕ))) (hy.mem t)
    have e1 : ∫ ω, y (t+(h+1 : ℕ)) ω*y t ω ∂P = r*(∫ ω, y (t+h) ω*y t ω ∂P)+(1-r)*((1-r)*tailSum r γ (h+1)) := by
      rw [← signal_cross hx hy hr0 hr1 (h+1) t, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (i1.const_mul r) (i2.const_mul (1-r))]
      refine integral_congr_ae ?_
      filter_upwards [hy.step (t+h)] with ω hω
      rw [show t+((h+1 : ℕ):ℤ) = t+h+1 by push_cast; ring, hω]; ring
    rw [e1, mul_add, ← mul_assoc, mul_comm (1+r) r, mul_assoc, ih t, peakSum_succ hr0 hr1 hγb h,
      tailSum_succ hr0 hr1 hγb (h+1)]
    ring

/-- The value of `B`. -/
theorem ev_serB (hr0 : 0 ≤ r) (hr1 : r < 1) {B : ℝ} (hγ : ∀ k, |γ k| ≤ B) :
    ev r (serB γ) = peakSum r γ 0+r*tailSum r γ 1 := by
  have hs := shift_summable hr0 hr1 hγ fun s => s+1
  have e1 : HasSum (fun m => coeff m (serB γ)*r^m) (γ 0+2*(r*tailSum r γ 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, mul_one]
    have e2 : coeff 0 (serB γ) = γ 0 := by unfold serB; rw [coeff_mk]; simp
    rw [e2, add_sub_cancel_left]
    refine ((hs.hasSum.mul_left r).mul_left 2).congr_fun fun m => ?_
    unfold serB; rw [coeff_mk, ite_eq_right (Nat.succ_ne_zero m), pow_succ]; ring
  unfold ev
  rw [e1.tsum_eq, peakSum_zero, tailSum_succ hr0 hr1 hγ 0]; ring

/-- The value of `C_h`. -/
theorem ev_serC (hr0 : 0 ≤ r) (hr1 : r < 1) {B : ℝ} (hγ : ∀ k, |γ k| ≤ B) (h : ℕ) :
    ev r (serC h γ) = 2*∑ i ∈ Finset.range h, (peakSum r γ i-tailSum r γ (i+1)) := by
  unfold ev serC
  have e1 (i : ℕ) : HasSum (fun m => r^m*(γ (lagDist m i)-γ (m+1+i))) (peakSum r γ i-tailSum r γ (i+1)) := by
    have h1 := (shift_summable hr0 hr1 hγ fun m => lagDist m i).hasSum.sub
      (shift_summable hr0 hr1 hγ fun m => m+(i+1)).hasSum
    refine h1.congr_fun fun m => ?_
    rw [show m+1+i = m+(i+1) by ring]; ring
  refine ((hasSum_sum fun i (_ : i ∈ Finset.range h) => e1 i).mul_left 2).tsum_eq.symm.trans ?_ |>.symm
  refine tsum_congr fun m => ?_
  rw [coeff_mk, ← Finset.mul_sum]; ring

/-- **The variance of the signal.** -/
theorem signal_var [IsProbabilityMeasure P] (hx : IsRef P x γ) (hy : IsSignal P x r y) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {B : ℝ}
    (hγ : ∀ k, |γ k| ≤ B) (t : ℤ) : (1+r)*∫ ω, (y t ω)^2 ∂P = (1-r)*ev r (serB γ) := by
  have h := signal_auto hx hy hr0 hr1 0 t
  rw [ev_serB hr0 hr1 hγ, ← h]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω => by simp [pow_two])

/-- **The variance of the revision of the signal over `h` dates.** -/
theorem signal_revision [IsProbabilityMeasure P] (hx : IsRef P x γ) (hy : IsSignal P x r y) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {B : ℝ} (hγ : ∀ k, |γ k| ≤ B) (h : ℕ) (t : ℤ) :
    (1+r)*∫ ω, (y (t+h) ω-y t ω)^2 ∂P = (1-r)^2*ev r (serC h γ) := by
  have i1 := (hy.mem (t+h)).integrable_sq
  have i2 := (hy.mem t).integrable_sq
  have i3 := int_mul (hy.mem (t+h)) (hy.mem t)
  have e1 : ∫ ω, (y (t+h) ω-y t ω)^2 ∂P = (∫ ω, (y (t+h) ω)^2 ∂P)+(∫ ω, (y t ω)^2 ∂P)-2*∫ ω, y (t+h) ω*y t ω ∂P := by
    have s1 := integral_sub (i1.add i2) (i3.const_mul 2)
    have s2 := integral_add i1 i2
    rw [← integral_const_mul]
    refine Eq.trans ?_ (s1.trans (congrArg (fun z => z-_) s2))
    exact integral_congr_ae (ae_of_all _ fun ω => by simp only [Pi.add_apply]; ring)
  have v1 := signal_var hx hy hr0 hr1 hγ (t+h)
  have v2 := signal_var hx hy hr0 hr1 hγ t
  have v3 := signal_auto hx hy hr0 hr1 h t
  have key (h : ℕ) : 2*(peakSum r γ 0+r*tailSum r γ 1-(peakSum r γ h+r*tailSum r γ (h+1))) =
      (1-r)*(2*∑ i ∈ Finset.range h, (peakSum r γ i-tailSum r γ (i+1))) := by
    induction h with
    | zero => simp
    | succ h ih =>
      rw [Finset.sum_range_succ, mul_add, mul_add, ← ih, peakSum_succ hr0 hr1 hγ h, tailSum_succ hr0 hr1 hγ (h+1)]; ring
  rw [e1, mul_sub, mul_add, v1, v2, show (1+r)*(2*∫ ω, y (t+h) ω*y t ω ∂P) = 2*((1+r)*∫ ω, y (t+h) ω*y t ω ∂P) by ring,
      v3,
    ev_serB hr0 hr1 hγ, ev_serC hr0 hr1 hγ, show (1-r)^2 = (1-r)*(1-r) by ring, mul_assoc, ← key h]
  ring

end Signal

section Desk

/-- The desk's perceived gain per date at scale `q ≥ 0`, without tax and cap: `β A V q - (b V + ν D/h) q²/2`, where `V`
is the variance of its signal, `D` the variance of the revision over the cycle of `h` dates, and `A` the average
persistence of its forecast. -/
noncomputable def deskGain (β b A V D h ν q : ℝ) : ℝ := β*A*V*q-1/2*(b*V+ν*D/h)*q^2

/-- The chosen scale. -/
noncomputable def deskScale (β b A V D h ν : ℝ) : ℝ := β*A*V/(b*V+ν*D/h)

/-- The scale is the only maximizer of the perceived gain over `q ≥ 0`. -/
theorem deskScale_opt {β b A V D h ν : ℝ} (hβ : 0 ≤ β*A*V) (hd : 0 < b*V+ν*D/h) :
    0 ≤ deskScale β b A V D h ν ∧ ∀ q, 0 ≤ q → deskGain β b A V D h ν q ≤
        deskGain β b A V D h ν (deskScale β b A V D h ν) ∧
      (deskGain β b A V D h ν q = deskGain β b A V D h ν (deskScale β b A V D h ν) → q = deskScale β b A V D h ν) := by
  refine ⟨div_nonneg hβ hd.le, fun q _ => ?_⟩
  set d := b*V+ν*D/h with hdd
  have key : deskGain β b A V D h ν (deskScale β b A V D h ν)-deskGain β b A V D h ν q =
      1/2*d*(q-deskScale β b A V D h ν)^2 := by
    unfold deskGain deskScale
    rw [← hdd]; field_simp; ring
  have h0 : 0 ≤ 1/2*d*(q-deskScale β b A V D h ν)^2 := by positivity
  refine ⟨by linarith, fun h1 => ?_⟩
  rw [h1, sub_self] at key
  have h2 : (q-deskScale β b A V D h ν)^2 = 0 := by
    rcases mul_eq_zero.mp key.symm with h3 | h3
    · linarith
    · exact h3
  linarith [pow_eq_zero_iff two_ne_zero |>.mp h2]

/-- **The incidence.** From charge `ν₀` with daily revisions to charge `ν` with a cycle of `h` dates and average
persistence `A`: `(1 - q¹/q⁰)/(1-r) = (1-A)/(1-r) + A (ν C_h/h - ν₀ C_1)/(b B + (ν/h)(1-r) C_h)`. -/
theorem incidence_eq {β b A V D₁ Dh ν₀ ν r B C₁ Ch G : ℝ} {h : ℕ} (hh : 0 < h) (hβ : β ≠ 0) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hV : 0 < V) (hb : 0 < b) (hν₀ : 0 ≤ ν₀) (hν : 0 ≤ ν) (hD₁ : 0 ≤ D₁) (hDh : 0 ≤ Dh) (e1 : (1+r)*V = (1-r)*B)
    (e2 : (1+r)*D₁ = (1-r)^2*C₁) (e3 : (1+r)*Dh = (1-r)^2*Ch)
    (hG : G*(b*B+ν/h*((1-r)*Ch)) = A*ν/h*Ch+(-(A*ν₀))*C₁) :
    (1-deskScale β b A V Dh h ν/deskScale β b 1 V D₁ 1 ν₀)/(1-r) = (1-A)/(1-r)+G := by
  have hr : 0 < 1-r := by linarith
  have hr' : 0 < 1+r := by linarith
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have d0 : 0 < b*V+ν₀*D₁/1 := by positivity
  have d1 : 0 < b*V+ν*Dh/h := by positivity
  have hB : B = (1+r)*V/(1-r) := by rw [eq_div_iff hr.ne']; linarith
  have hC1 : C₁ = (1+r)*D₁/(1-r)^2 := by rw [eq_div_iff (by positivity)]; linarith
  have hCh : Ch = (1+r)*Dh/(1-r)^2 := by rw [eq_div_iff (by positivity)]; linarith
  have hden : b*B+ν/h*((1-r)*Ch) = (1+r)/(1-r)*(b*V+ν*Dh/h) := by rw [hB, hCh]; field_simp
  have hnum : A*ν/h*Ch+(-(A*ν₀))*C₁ = (1+r)/(1-r)^2*(A*(ν*Dh/h-ν₀*D₁)) := by rw [hC1, hCh]; field_simp; ring
  rw [hden, hnum] at hG
  have hG' : G = A*(ν*Dh/h-ν₀*D₁)/((1-r)*(b*V+ν*Dh/h)) := by
    rw [eq_div_iff (by positivity)]
    have h1 : (1+r)/(1-r)^2 ≠ 0 := by positivity
    refine mul_left_cancel₀ h1 ?_
    rw [← hG]; field_simp
  have hratio : deskScale β b A V Dh h ν/deskScale β b 1 V D₁ 1 ν₀ = A*(b*V+ν₀*D₁/1)/(b*V+ν*Dh/h) := by
    unfold deskScale; field_simp
  rw [hratio, hG']
  set X := ν*Dh/h with hX
  set d := b*V+X with hd
  have e : b*V+ν₀*D₁/1 = d-X+ν₀*D₁ := by rw [hd]; ring
  rw [e]
  field_simp
  ring

end Desk

end Paper1Revision95H
