import CurrentProofs.Paper1InventoryIFT
import CurrentProofs.Paper1QuadratureAndStatisticalClosure
import CurrentProofs.Paper1FragilityAndDesign
import Mathlib

/-!
# Paper 1, revision 95c, part 6: Lemma S9.2 (`lem:payoffs`)

Part (i): the slope of equilibrium impact in the feedback intensity, for the small-feedback branch of Main Theorem
5.1(iv). Part (ii): the filter. The mean square of the forecast error converges to `P(r)` from every square-integrable
starting state, and equals `P(r)` whenever it is constant in time; the profit of the plug-in trade is then
`-P(r)/(2(κ+λ))` plus a term that does not depend on the rule; `P` is strictly convex on `(0,1)` with one minimizer,
and the loss is quadratic there up to a cubic remainder.
-/

namespace Paper1Revision95C

open Filter Topology Set MeasureTheory ProbabilityTheory CurrentMM

/-! ### Part (i) -/

theorem kappa_root {A sF sXi abar : ℝ} (hA : 0 < A) (hX : 0 < sXi) (hL : 0 < (1-abar)^2-4*A^2*sF^2*sXi^2) :
    A*(sF^2+p1_kappaMinus A sF sXi abar 1^2*sXi^2) = p1_kappaMinus A sF sXi abar 1*(1-abar) ∧
    (1-abar)-2*A*p1_kappaMinus A sF sXi abar 1*sXi^2 = Real.sqrt ((1-abar)^2-4*A^2*sF^2*sXi^2) := by
  have hs := Real.sq_sqrt hL.le
  unfold p1_kappaMinus p1_fragilityDisc
  set s := Real.sqrt ((1-abar)^2-4*A^2*sF^2*sXi^2)
  constructor
  · field_simp
    linear_combination (A^0)*hs
  · field_simp; ring

/-- **Lemma S9.2(i).** Let `κ_-` be the impact without feedback and `Λ₀ > 0`. For a population with weights `w` and
memory rates `r < 1`, scaled by `ε`, the equilibrium branch through `(κ_-, 1)` at `ε = 0` is locally unique and `dκ/dε
= κ_-²(ā + 2Aκ_-σ_ξ²)/√Λ₀ · S_M(1)`, so one unit of `S_M(1)` raises `κ` by the printed positive amount. With welfare
`b e - λ_ext φ e` at retention `e`, the marginal social value is `b - λ_ext φ`, negative for the harmful class and
positive for the benign class under the printed inequalities. -/
theorem supp_S9_2_i {K : ℕ} {A sF sXi abar : ℝ} (w r : Fin K → ℝ) (hA : 0 < A) (hF : 0 < sF) (hX : 0 < sXi)
    (ha : 0 ≤ abar) (ha1 : abar < 1) (hL : 0 < (1-abar)^2-4*A^2*sF^2*sXi^2) (hr : ∀ i, r i < 1) :
    let k0 := p1_kappaMinus A sF sXi abar 1
    let slope := k0^2*(abar+2*A*k0*sXi^2)/Real.sqrt ((1-abar)^2-4*A^2*sF^2*sXi^2)
    0 < slope ∧
    (∃ U ∈ 𝓝 (k0, (1:ℝ)), ∃ κ D : ℝ → ℝ, κ 0 = k0 ∧ D 0 = 1 ∧
      (∀ᶠ ε in 𝓝 (0:ℝ), (κ ε, D ε) ∈ U ∧ D ε = 1-κ ε*∑ i, ε*w i/(D ε-r i) ∧
        κ ε*(D ε-abar) = A*(sF^2+κ ε^2*sXi^2/D ε^2)*D ε ∧
        ∀ q ∈ U, q.2 = 1-q.1*∑ i, ε*w i/(q.2-r i) → q.1*(q.2-abar) = A*(sF^2+q.1^2*sXi^2/q.2^2)*q.2 →
          q = (κ ε, D ε)) ∧
      HasDerivAt κ (slope*∑ i, w i/(1-r i)) 0) ∧
    ∀ lamExt bH φH bB φB : ℝ, 0 < lamExt → bH < lamExt*φH → lamExt*φB < bB →
      (∀ e, HasDerivAt (fun e => bH*e-lamExt*(φH*e)) (bH-lamExt*φH) e) ∧
      (∀ e, HasDerivAt (fun e => bB*e-lamExt*(φB*e)) (bB-lamExt*φB) e) ∧
      bH-lamExt*φH < 0 ∧ 0 < bB-lamExt*φB := by
  intro k0 slope
  obtain ⟨h1, h2⟩ := kappa_root hA hX hL
  have hsq : 0 < Real.sqrt ((1-abar)^2-4*A^2*sF^2*sXi^2) := Real.sqrt_pos.mpr hL
  have hk0 : 0 < k0 := by
    have h3 : 0 < k0*(1-abar) := by rw [← h1]; positivity
    exact pos_of_mul_pos_left h3 (by linarith)
  refine ⟨by positivity, ?_, fun lamExt bH φH bB φB _ h3 h4 => ⟨fun e => ?_, fun e => ?_, by linarith, by linarith⟩⟩
  · have hg : HasStrictDerivAt (fun D => ∑ i, w i/(D-r i)) (∑ i, -(w i)/(1-r i)^2) 1 := by
      refine HasStrictDerivAt.fun_sum fun i _ => ?_
      have hne : (1:ℝ)-r i ≠ 0 := (sub_pos.mpr (hr i)).ne'
      have h1 : HasStrictDerivAt (fun D : ℝ => D-r i) 1 1 := (hasStrictDerivAt_id (1:ℝ)).sub_const (r i)
      have h2 := ((hasStrictDerivAt_inv hne).comp (1:ℝ) h1).const_mul (w i)
      refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => (div_eq_mul_inv _ _).symm)
      rw [div_eq_mul_inv]; ring
    obtain ⟨U, hU, sol, hs0, hev, hDd, hκ⟩ := p1_inventory_small_feedback A (sF^2) (sXi^2) abar k0 _ _ hg h1
      (by rw [h2]; exact hsq.ne')
    rw [h2] at hκ
    have hV : {q : ℝ × ℝ | 0 < q.2} ∈ 𝓝 (k0, (1:ℝ)) := (isOpen_lt continuous_const continuous_snd).mem_nhds (by simp)
    have hDc : ContinuousAt (fun ε => (sol ε).2) 0 := hDd.continuousAt
    have hsum (ε D : ℝ) : ∑ i, ε*w i/(D-r i) = ε*∑ i, w i/(D-r i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hiff (ε : ℝ) (q : ℝ × ℝ) (hq : 0 < q.2) :
        (q.2 = 1-q.1*∑ i, ε*w i/(q.2-r i) ↔ q.2+ε*q.1*∑ i, w i/(q.2-r i)-1 = 0) ∧
        (q.1*(q.2-abar) = A*(sF^2+q.1^2*sXi^2/q.2^2)*q.2 ↔
          q.1*(q.2-abar)*q.2-A*(sF^2*q.2^2+q.1^2*sXi^2) = 0) := by
      rw [hsum]
      refine ⟨⟨fun h => by linarith, fun h => by linarith⟩, ?_⟩
      have e : A*(sF^2+q.1^2*sXi^2/q.2^2)*q.2 = A*(sF^2*q.2^2+q.1^2*sXi^2)/q.2 := by field_simp
      rw [e, eq_div_iff hq.ne', sub_eq_zero]
    refine ⟨U ∩ {q | 0 < q.2}, inter_mem hU hV, fun ε => (sol ε).1, fun ε => (sol ε).2,
      by simp only [hs0], by simp only [hs0], ?_,
        ?_⟩
    · have hpos : ∀ᶠ ε in 𝓝 (0:ℝ), 0 < (sol ε).2 :=
        hDc.eventually (lt_mem_nhds (by simp only [hs0]; exact one_pos))
      filter_upwards [hev, hpos] with ε ⟨g1, g2, g3, g4⟩ g5
      exact ⟨⟨g1, g5⟩, (hiff ε _ g5).1.mpr g2, (hiff ε _ g5).2.mpr g3, fun q hq e1 e2 =>
        g4 q hq.1 ((hiff ε q hq.2).1.mp e1) ((hiff ε q hq.2).2.mp e2)⟩
    · exact hκ.congr_deriv (by simp only [slope]; ring)
  · exact (((hasDerivAt_id' e).const_mul bH).sub (((hasDerivAt_id' e).const_mul φH).const_mul lamExt)).congr_deriv
      (by ring)
  · exact (((hasDerivAt_id' e).const_mul bB).sub (((hasDerivAt_id' e).const_mul φB).const_mul lamExt)).congr_deriv
      (by ring)

/-! ### Part (ii): the forecast error -/

section Filter

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem comb3 {f g h : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P) (a b c : ℝ) :
    Integrable (fun ω => a*f ω+b*g ω+c*h ω) P ∧
    ∫ ω, (a*f ω+b*g ω+c*h ω) ∂P = a*∫ ω, f ω ∂P+b*∫ ω, g ω ∂P+c*∫ ω, h ω ∂P := by
  have i1 := hf.const_mul a
  have i2 := hg.const_mul b
  have i3 := hh.const_mul c
  have i12 : Integrable (fun ω => a*f ω+b*g ω) P := i1.add i2
  refine ⟨i12.add i3, ?_⟩
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul]

/-- The innovations of the trend and of the signal: one independent family, centered, with variances `σ_ζ²` and
`σ_ν²`. -/
structure Innovations (P : Measure Ω) (ζ ν : ℕ → Ω → ℝ) (sz2 snu2 : ℝ) : Prop where
  indep : iIndepFun (Sum.elim ζ ν) P
  memz : ∀ t, MemLp (ζ t) 2 P
  memn : ∀ t, MemLp (ν t) 2 P
  meanz : ∀ t, ∫ ω, ζ t ω ∂P = 0
  meann : ∀ t, ∫ ω, ν t ω ∂P = 0
  varz : ∀ t, ∫ ω, ζ t ω^2 ∂P = sz2
  varn : ∀ t, ∫ ω, ν t ω^2 ∂P = snu2

/-- A desk with memory `r`: the trend `v_{t+1} = v_t + ζ_{t+1}` and the estimate `v̂_{t+1} = r v̂_t + (1-r)(v_t +
ν_t)`, from square-integrable starting values. -/
structure Tracks (P : Measure Ω) (ζ ν v vh : ℕ → Ω → ℝ) (r : ℝ) : Prop where
  v0 : MemLp (v 0) 2 P
  vh0 : MemLp (vh 0) 2 P
  trend : ∀ t ω, v (t+1) ω = v t ω+ζ (t+1) ω
  filter : ∀ t ω, vh (t+1) ω = r*vh t ω+(1-r)*(v t ω+ν t ω)

/-- The part of the forecast error that comes from the innovations. -/
noncomputable def noisePart (ζ ν : ℕ → Ω → ℝ) (r : ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | t+1 => fun ω => r*noisePart ζ ν r t ω+(ζ (t+1) ω-(1-r)*ν t ω)

variable {ζ ν v vh : ℕ → Ω → ℝ} {r sz2 snu2 : ℝ}

theorem error_split (h : Tracks P ζ ν v vh r) (t : ℕ) (ω : Ω) :
    v t ω-vh t ω = r^t*(v 0 ω-vh 0 ω)+noisePart ζ ν r t ω := by
  induction t with
  | zero => simp [noisePart]
  | succ t ih =>
    have e : v (t+1) ω-vh (t+1) ω = r*(v t ω-vh t ω)+(ζ (t+1) ω-(1-r)*ν t ω) := by
      rw [h.trend, h.filter]; ring
    rw [e, ih]; simp only [noisePart]; ring

theorem noise_mem (hI : Innovations P ζ ν sz2 snu2) (t : ℕ) : MemLp (noisePart ζ ν r t) 2 P := by
  induction t with
  | zero => exact MemLp.zero'
  | succ t ih => exact (ih.const_mul r).add ((hI.memz _).sub ((hI.memn _).const_mul (1-r)))

theorem cross_zero (hI : Innovations P ζ ν sz2 snu2) {i j : ℕ ⊕ ℕ} (hij : i ≠ j) :
    ∫ ω, Sum.elim ζ ν i ω*Sum.elim ζ ν j ω ∂P = 0 := by
  have hm (i : ℕ ⊕ ℕ) : AEStronglyMeasurable (Sum.elim ζ ν i) P := by
    cases i with
    | inl t => exact (hI.memz t).aestronglyMeasurable
    | inr t => exact (hI.memn t).aestronglyMeasurable
  have h0 : ∫ ω, Sum.elim ζ ν i ω ∂P = 0 := by
    cases i with
    | inl t => exact hI.meanz t
    | inr t => exact hI.meann t
  rw [(hI.indep.indepFun hij).integral_fun_mul_eq_mul_integral (hm i) (hm j), h0, zero_mul]

theorem noise_orth (hI : Innovations P ζ ν sz2 snu2) (t : ℕ) :
    (∀ k > t, ∫ ω, noisePart ζ ν r t ω*ζ k ω ∂P = 0) ∧ ∀ k ≥ t, ∫ ω, noisePart ζ ν r t ω*ν k ω ∂P = 0 := by
  have key (t : ℕ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
      ∫ ω, noisePart ζ ν r (t+1) ω*X ω ∂P =
        r*∫ ω, noisePart ζ ν r t ω*X ω ∂P+(∫ ω, ζ (t+1) ω*X ω ∂P-(1-r)*∫ ω, ν t ω*X ω ∂P) := by
    have i1 : Integrable (fun ω => noisePart ζ ν r t ω*X ω) P := (noise_mem (r := r) hI t).integrable_mul hX
    have i2 : Integrable (fun ω => ζ (t+1) ω*X ω) P := (hI.memz (t+1)).integrable_mul hX
    have i3 : Integrable (fun ω => ν t ω*X ω) P := (hI.memn t).integrable_mul hX
    have e : ∫ ω, noisePart ζ ν r (t+1) ω*X ω ∂P =
        ∫ ω, (r*(noisePart ζ ν r t ω*X ω)+1*(ζ (t+1) ω*X ω)+(-(1-r))*(ν t ω*X ω)) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω => by simp only [noisePart]; ring)
    rw [e, (comb3 i1 i2 i3 _ _ _).2]; ring
  induction t with
  | zero => exact ⟨fun _ _ => by simp [noisePart], fun _ _ => by simp [noisePart]⟩
  | succ t ih =>
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rw [key t _ (hI.memz k), ih.1 k (by omega)]
      have h1 := cross_zero hI (i := Sum.inl (t+1)) (j := Sum.inl k) (fun h => by injection h with h; omega)
      have h2 := cross_zero hI (i := Sum.inr t) (j := Sum.inl k) (by simp)
      simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
      rw [h1, h2]; ring
    · rw [key t _ (hI.memn k), ih.2 k (by omega)]
      have h1 := cross_zero hI (i := Sum.inl (t+1)) (j := Sum.inr k) (by simp)
      have h2 := cross_zero hI (i := Sum.inr t) (j := Sum.inr k) (fun h => by injection h with h; omega)
      simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
      rw [h1, h2]; ring

/-- The mean square of the innovation part: `P(r)(1 - r^{2t})`. -/
theorem noise_second (hI : Innovations P ζ ν sz2 snu2) (hr0 : 0 < r) (hr1 : r < 1) (t : ℕ) :
    ∫ ω, noisePart ζ ν r t ω^2 ∂P = p1_kalmanP sz2 snu2 r*(1-(r^2)^t) := by
  have hne : 1-r^2 ≠ 0 := by nlinarith
  have hP : p1_kalmanP sz2 snu2 r*(1-r^2) = sz2+(1-r)^2*snu2 := div_mul_cancel₀ _ hne
  induction t with
  | zero => simp [noisePart]
  | succ t ih =>
    have hm := noise_mem (r := r) hI t
    have i1 := hm.integrable_sq
    have i2 := (hI.memz (t+1)).integrable_sq
    have i3 := (hI.memn t).integrable_sq
    have i4 : Integrable (fun ω => noisePart ζ ν r t ω*ζ (t+1) ω) P := hm.integrable_mul (hI.memz (t+1))
    have i5 : Integrable (fun ω => noisePart ζ ν r t ω*ν t ω) P := hm.integrable_mul (hI.memn t)
    have i6 : Integrable (fun ω => ζ (t+1) ω*ν t ω) P := (hI.memz (t+1)).integrable_mul (hI.memn t)
    have e : ∫ ω, noisePart ζ ν r (t+1) ω^2 ∂P = r^2*∫ ω, noisePart ζ ν r t ω^2 ∂P+∫ ω, ζ (t+1) ω^2 ∂P+
        (1-r)^2*∫ ω, ν t ω^2 ∂P+2*r*∫ ω, noisePart ζ ν r t ω*ζ (t+1) ω ∂P-
        2*r*(1-r)*∫ ω, noisePart ζ ν r t ω*ν t ω ∂P-2*(1-r)*∫ ω, ζ (t+1) ω*ν t ω ∂P := by
      obtain ⟨j1, k1⟩ := comb3 i1 i2 i3 (r^2) 1 ((1-r)^2)
      obtain ⟨j2, k2⟩ := comb3 i4 i5 i6 (2*r) (-(2*r*(1-r))) (-(2*(1-r)))
      have e0 := integral_add j1 j2
      rw [k1, k2] at e0
      have e1 : ∫ ω, noisePart ζ ν r (t+1) ω^2 ∂P = _ :=
        (integral_congr_ae (ae_of_all _ fun ω => by simp only [noisePart]; ring)).trans e0
      rw [e1]; ring
    have h1 := cross_zero hI (i := Sum.inl (t+1)) (j := Sum.inr t) (by simp)
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    rw [e, ih, hI.varz, hI.varn, (noise_orth hI t).1 (t+1) (by omega), (noise_orth hI t).2 t le_rfl, h1, pow_succ]
    linear_combination (-1:ℝ)*hP

/-- **`P(r)` is the stationary forecast-error variance.** From any square-integrable starting values the mean square and
the variance of `v_t - v̂_t` converge to `P(r)`; if the mean square is the same at every date it equals `P(r)`. -/
theorem forecast_error [IsProbabilityMeasure P] (hI : Innovations P ζ ν sz2 snu2) (h : Tracks P ζ ν v vh r)
    (hr0 : 0 < r)
    (hr1 : r < 1) :
    Tendsto (fun t => ∫ ω, (v t ω-vh t ω)^2 ∂P) atTop (𝓝 (p1_kalmanP sz2 snu2 r)) ∧
    Tendsto (fun t => Var[fun ω => v t ω-vh t ω; P]) atTop (𝓝 (p1_kalmanP sz2 snu2 r)) ∧
    ∀ c, (∀ t, ∫ ω, (v t ω-vh t ω)^2 ∂P = c) → c = p1_kalmanP sz2 snu2 r := by
  have he0 : MemLp (fun ω => v 0 ω-vh 0 ω) 2 P := h.v0.sub h.vh0
  set E0 := ∫ ω, (v 0 ω-vh 0 ω)^2 ∂P with hE0
  have hmm (t : ℕ) := noise_mem (r := r) hI t
  have hsz : 0 ≤ sz2 := by rw [← hI.varz 0]; exact integral_nonneg fun ω => sq_nonneg _
  have hsn : 0 ≤ snu2 := by rw [← hI.varn 0]; exact integral_nonneg fun ω => sq_nonneg _
  have hP0 : 0 ≤ p1_kalmanP sz2 snu2 r := div_nonneg (by positivity) (by nlinarith)
  have hr2 : r^2 < 1 := by nlinarith
  have hpow : Tendsto (fun t : ℕ => r^t) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  have hpow2 : Tendsto (fun t : ℕ => (r^2)^t) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr2
  have hsplit (t : ℕ) : ∫ ω, (v t ω-vh t ω)^2 ∂P = (r^2)^t*E0+2*r^t*∫ ω, (v 0 ω-vh 0 ω)*noisePart ζ ν r t ω ∂P+
      p1_kalmanP sz2 snu2 r*(1-(r^2)^t) := by
    have i2 : Integrable (fun ω => (v 0 ω-vh 0 ω)*noisePart ζ ν r t ω) P := he0.integrable_mul (hmm t)
    have k := (comb3 he0.integrable_sq i2 (hmm t).integrable_sq ((r^2)^t) (2*r^t) 1).2
    rw [noise_second hI hr0 hr1 t, ← hE0, one_mul] at k
    rw [← k]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [error_split h t ω]; ring
  have hcross (t : ℕ) : |∫ ω, (v 0 ω-vh 0 ω)*noisePart ζ ν r t ω ∂P| ≤ E0+p1_kalmanP sz2 snu2 r := by
    have h1 : |∫ ω, (v 0 ω-vh 0 ω)*noisePart ζ ν r t ω ∂P| ≤
        ∫ ω, ((v 0 ω-vh 0 ω)^2+noisePart ζ ν r t ω^2) ∂P := by
      refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (he0.integrable_sq.add (hmm t).integrable_sq) (ae_of_all _ fun ω => ?_))
      show |(v 0 ω-vh 0 ω)*noisePart ζ ν r t ω| ≤ (v 0 ω-vh 0 ω)^2+noisePart ζ ν r t ω^2
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (v 0 ω-vh 0 ω+noisePart ζ ν r t ω),
        sq_nonneg (v 0 ω-vh 0 ω-noisePart ζ ν r t ω)]
    refine h1.trans ?_
    rw [integral_add he0.integrable_sq (hmm t).integrable_sq, noise_second hI hr0 hr1 t]
    have : 0 ≤ (r^2)^t := by positivity
    nlinarith
  have hlim : Tendsto (fun t => ∫ ω, (v t ω-vh t ω)^2 ∂P) atTop (𝓝 (p1_kalmanP sz2 snu2 r)) := by
    simp_rw [hsplit]
    have h1 : Tendsto (fun t : ℕ => 2*r^t*∫ ω, (v 0 ω-vh 0 ω)*noisePart ζ ν r t ω ∂P) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t : ℕ => 2*r^t*(E0+p1_kalmanP sz2 snu2 r)) (fun t => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*r^t)]
        exact mul_le_mul_of_nonneg_left (hcross t) (by positivity)
      · have := (hpow.const_mul 2).mul_const (E0+p1_kalmanP sz2 snu2 r); simpa using this
    have := ((hpow2.mul_const E0).add h1).add ((hpow2.const_sub 1).const_mul (p1_kalmanP sz2 snu2 r))
    simpa using this
  refine ⟨hlim, ?_, fun c hc => ?_⟩
  · have hmem (t : ℕ) : MemLp (fun ω => v t ω-vh t ω) 2 P := by
      have e : (fun ω => v t ω-vh t ω) = fun ω => r^t*(v 0 ω-vh 0 ω)+noisePart ζ ν r t ω :=
        funext fun ω => error_split h t ω
      rw [e]; exact (he0.const_mul _).add (hmm t)
    have hnm (t : ℕ) : ∫ ω, noisePart ζ ν r t ω ∂P = 0 := by
      induction t with
      | zero => simp [noisePart]
      | succ t ih =>
        have k := (comb3 ((hmm t).integrable one_le_two) ((hI.memz (t+1)).integrable one_le_two)
          ((hI.memn t).integrable one_le_two) r 1 (-(1-r))).2
        rw [ih, hI.meanz, hI.meann] at k
        have e : ∫ ω, noisePart ζ ν r (t+1) ω ∂P = _ :=
          (integral_congr_ae (ae_of_all _ fun ω => by simp only [noisePart]; ring)).trans k
        rw [e]; ring
    have hmean (t : ℕ) : ∫ ω, (v t ω-vh t ω) ∂P = r^t*∫ ω, (v 0 ω-vh 0 ω) ∂P := by
      simp_rw [error_split h t]
      rw [integral_add ((he0.integrable one_le_two).const_mul _) ((hmm t).integrable one_le_two), hnm,
        integral_const_mul, add_zero]
    have hvar (t : ℕ) : Var[fun ω => v t ω-vh t ω; P] =
        ∫ ω, (v t ω-vh t ω)^2 ∂P-(r^t*∫ ω, (v 0 ω-vh 0 ω) ∂P)^2 := by
      rw [variance_eq_sub (hmem t), hmean t]; rfl
    simp_rw [hvar]
    have h2 := hlim.sub ((hpow.mul_const (∫ ω, (v 0 ω-vh 0 ω) ∂P)).pow 2)
    simpa using h2
  · simp_rw [hc] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Expected profit at date `t` of the plug-in trade `u_t = v̂_t/(κ+λ)`: `E[v_t u_t - (κ+λ)u_t²/2]`. -/
noncomputable def plugInProfit (P : Measure Ω) (v vh : ℕ → Ω → ℝ) (kl : ℝ) (t : ℕ) : ℝ :=
  ∫ ω, (v t ω*(vh t ω/kl)-kl/2*(vh t ω/kl)^2) ∂P

/-- The profit is `(E[v_t²] - E[(v_t - v̂_t)²])/(2(κ+λ))`, so the loss from one rule against another at the same date
converges to `(P(r) - P(r₀))/(2(κ+λ))`. -/
theorem profit_loss [IsProbabilityMeasure P] (hI : Innovations P ζ ν sz2 snu2) {vh' : ℕ → Ω → ℝ} {r' kl : ℝ}
    (hkl : 0 < kl) (h : Tracks P ζ ν v vh r) (h' : Tracks P ζ ν v vh' r') (hr : r ∈ Ioo (0:ℝ) 1) (hr' : r' ∈ Ioo (0:ℝ)
        1) :
    (∀ t, plugInProfit P v vh kl t = (∫ ω, v t ω^2 ∂P-∫ ω, (v t ω-vh t ω)^2 ∂P)/(2*kl)) ∧
    Tendsto (fun t => plugInProfit P v vh kl t-plugInProfit P v vh' kl t) atTop
      (𝓝 ((p1_kalmanP sz2 snu2 r'-p1_kalmanP sz2 snu2 r)/(2*kl))) := by
  have hv (t : ℕ) : MemLp (v t) 2 P := by
    induction t with
    | zero => exact h.v0
    | succ t ih =>
      have e : v (t+1) = fun ω => v t ω+ζ (t+1) ω := funext (h.trend t)
      rw [e]; exact ih.add (hI.memz _)
  have hform {w : ℕ → Ω → ℝ} {q : ℝ} (hw : Tracks P ζ ν v w q) (t : ℕ) :
      plugInProfit P v w kl t = (∫ ω, v t ω^2 ∂P-∫ ω, (v t ω-w t ω)^2 ∂P)/(2*kl) := by
    have hwm : MemLp (w t) 2 P := by
      induction t with
      | zero => exact hw.vh0
      | succ t ih =>
        have e : w (t+1) = fun ω => q*w t ω+(1-q)*(v t ω+ν t ω) := funext (hw.filter t)
        rw [e]; exact (ih.const_mul q).add (((hv t).add (hI.memn t)).const_mul _)
    have i2 : Integrable (fun ω => (v t ω-w t ω)^2) P := ((hv t).sub hwm).integrable_sq
    rw [← integral_sub (hv t).integrable_sq i2, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show v t ω*(w t ω/kl)-kl/2*(w t ω/kl)^2 = (v t ω^2-(v t ω-w t ω)^2)/(2*kl)
    field_simp; ring
  refine ⟨hform h, ?_⟩
  simp_rw [hform h, hform h']
  have h1 := (forecast_error hI h hr.1 hr.2).1
  have h2 := (forecast_error hI h' hr'.1 hr'.2).1
  refine ((h2.sub h1).div_const (2*kl)).congr fun t => ?_
  ring

end Filter

theorem kalman_deriv2 {sz2 snu2 r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    deriv^[2] (p1_kalmanP sz2 snu2) r = p1_p1_kalmanPsecondDeriv sz2 snu2 r := by
  have h1 : deriv (p1_kalmanP sz2 snu2) =ᶠ[𝓝 r] p1_p1_kalmanPderiv sz2 snu2 := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with y hy
    exact (p1_kalmanP_hasDerivAt sz2 snu2 y (by linarith [hy.1]) hy.2).deriv
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  rw [h1.deriv_eq, (p1_kalmanPderiv_hasDerivAt sz2 snu2 r (by linarith [hr.1]) hr.2).deriv]

/-- **Lemma S9.2(ii), the function `P`.** The two printed forms agree; `P` is strictly convex on `(0,1)` with exactly
one minimizer `r₀` there; `P''(r₀) > 0`; and near `r₀` the loss `(P(r) - P(r₀))/(2(κ+λ))` is `k(r - r₀)²` up to a
cubic error, with `k = P''(r₀)/(4(κ+λ)) > 0`. `forecast_error` and `profit_loss` identify `P` and the loss. -/
theorem supp_S9_2_ii {sz2 snu2 kl : ℝ} (hz : 0 < sz2) (hn : 0 < snu2) (hkl : 0 < kl) :
    (∀ r ∈ Ioo (0:ℝ) 1, (sz2+(1-r)^2*snu2)/(1-r^2) = sz2/(1-r^2)+2*snu2/(1+r)-snu2) ∧
    StrictConvexOn ℝ (Ioo 0 1) (p1_kalmanP sz2 snu2) ∧
    ∃ r0 ∈ Ioo (0:ℝ) 1, (∀ r ∈ Ioo (0:ℝ) 1, IsMinOn (p1_kalmanP sz2 snu2) (Ioo 0 1) r ↔ r = r0) ∧
      0 < deriv^[2] (p1_kalmanP sz2 snu2) r0 ∧ 0 < deriv^[2] (p1_kalmanP sz2 snu2) r0/(4*kl) ∧
      ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ r, |r-r0| ≤ δ → r ∈ Ioo (0:ℝ) 1 ∧
        |(p1_kalmanP sz2 snu2 r-p1_kalmanP sz2 snu2 r0)/(2*kl)-deriv^[2] (p1_kalmanP sz2 snu2) r0/(4*kl)*(r-r0)^2| ≤
          C*|r-r0|^3 := by
  have hpos (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : 0 < deriv^[2] (p1_kalmanP sz2 snu2) r := by
    rw [kalman_deriv2 hr]
    exact (p1_kalman_stationary_var_strict_convex sz2 snu2 r kl 0 hz hn hr.1 hr.2 (by linarith)).1
  have hd (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) := p1_kalmanP_hasDerivAt sz2 snu2 r (by linarith [hr.1]) hr.2
  have hconv : StrictConvexOn ℝ (Ioo 0 1) (p1_kalmanP sz2 snu2) :=
    strictConvexOn_of_deriv2_pos (convex_Ioo 0 1) (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
      fun r hr => hpos r (by rwa [interior_Ioo] at hr)
  refine ⟨fun r hr => p1_kalman_stationary_var_identity sz2 snu2 r hr.1 hr.2, hconv, ?_⟩
  obtain ⟨r0, ⟨h0, hz0⟩, -⟩ := p1_kalman_minimizer_exists_unique sz2 snu2 hz hn
  have hz0' : p1_p1_kalmanPderiv sz2 snu2 r0 = 0 := hz0
  have hmin : IsMinOn (p1_kalmanP sz2 snu2) (Ioo 0 1) r0 := by
    refine IsMinOn.of_isLocalMinOn_of_convexOn h0 ?_ hconv.convexOn
    have hloc : IsLocalMin (p1_kalmanP sz2 snu2) r0 := by
      refine isLocalMin_of_deriv_deriv_pos ?_ ?_ (hd r0 h0).continuousAt
      · exact hpos r0 h0
      · rw [(hd r0 h0).deriv, hz0']
    exact hloc.isLocalMinOn _
  refine ⟨r0, h0, fun r hr => ⟨fun h => ?_, fun h => by rw [h]; exact hmin⟩, hpos r0 h0,
    div_pos (hpos r0 h0) (by positivity), ?_⟩
  · exact hconv.eq_of_isMinOn h hmin hr h0
  · have h1 := p1_kalman_profit_loss_taylor_cubic_bound sz2 snu2 kl 0 r0
    set δ := min (r0/2) ((1-r0)/2) with hδ
    have d1 : δ ≤ r0/2 := min_le_left _ _
    have d2 : δ ≤ (1-r0)/2 := min_le_right _ _
    refine ⟨(sz2/(2*(1-(1+r0)/2)^4)+(sz2+4*snu2)/(2*(1+r0/2)^4))/(2*(kl+0)), δ, ?_, lt_min (by linarith [h0.1])
      (by linarith [h0.2]), fun r hr => ?_⟩
    · have : 0 < r0 := h0.1
      positivity
    · obtain ⟨a1, a2⟩ := abs_le.mp hr
      have hrm : r ∈ Ioo (0:ℝ) 1 := ⟨by linarith [h0.1], by linarith [h0.2]⟩
      refine ⟨hrm, ?_⟩
      have h2 := (h1 r (r0/2) ((1+r0)/2) hz.le hn.le (by linarith) (by linarith [h0.1]) (by linarith [h0.2])
        (by linarith [h0.1]) (by linarith [h0.2]) (by linarith) (by linarith) hz0).2.2
      rw [kalman_deriv2 h0]
      simp only [add_zero] at h2 ⊢
      exact h2

end Paper1Revision95C
