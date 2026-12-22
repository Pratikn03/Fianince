import Proofs.Formal.V77_JumpFormula

/-!
# prop:reacting_atom and thm:gab_react: other flow that reacts to the fee

In state `ω` one desk earns `V ω x` from net flow `x`; `V ω` is strictly concave and finite, with
maximizer `f ω` (`Desk`).  Under the netted fee `τ|x|` it trades `resp (V ω) τ`, the maximizer of
`V ω x - τ|x|`.  `choke V = max {V'₊(0), -V'₋(0), 0}` is the choke rate and `F τ = P(choke ≤ τ)`.

* (i) `resp_isMax`, `resp_unique`, `resp_mem`, `choke_isLeast`, `resp_eq_zero_iff`, `atom_eq`,
  `F_mono`, `F_rightCont`, `F_tendsto_one`, `deadband`, `deadband_mono`, `deadband_unbounded`.
* (ii) `balanced_deriv`, `lock_iff`, `tauN_isLeast`, `tauN_iff`, `tauN_ge`, `tauN_le`,
  `tauN_le_exog`, `tauN_eq`, `balanced_of_indep`, `indep_lock`, `indep_lock_large`; in one
  statement `reacting_lock`.
* (iii) quadratic profit: `quad_desk`, `quad_resp`, `quad_choke`, `quad_exogenous`,
  `fixed_flow_never_locks`.
* (iv) `conditioning_deriv`, `conditioning_enters`, `full_stop_locks`, `full_stop_iff`.
* (v) `joint_deriv`, `joint_expected`, `marginal_value_bound`, `joint_zero`, `joint_enters`,
  `quad_marginal_value`.
* Main prop:reacting_atom (ii), second sentence: `tauN_tendsto`, `own_friction_limit`.

Differences from print.
* `E|f| < ∞` is not used.  Measurability of `resp`, `choke` and `V'(resp)` is proved from
  measurability of `ω ↦ V ω x` for each `x`.
* "independent of `ω`" is independence of the few functions of the state that enter; `state_indep`
  derives it when `V` depends on `ω` through a state variable independent of `s`.
* The class is a set of pairs (signal, marginal profit); as in print, that it contains a balanced
  strategy at the ceiling at the given rate is a hypothesis.
* Not proved: the rate `τ_N² = ḡ b √(πvM/2) (1 + O(M^{-1/4}))` of prop:reacting_atom (ii), which needs
  a Berry-Esseen or local limit bound at distances of order `M^{1/4}`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set MFNettingAtom V77Jump

namespace V77React

/-! ## One state -/

/-- Objective of the desk. -/
def obj (V : ℝ → ℝ) (τ x : ℝ) : ℝ := V x - τ * |x|

open Classical in
/-- Best response to the fee `τ|x|`. -/
noncomputable def resp (V : ℝ → ℝ) (τ : ℝ) : ℝ :=
  if h : ∃ u, IsMaxOn (obj V τ) univ u then h.choose else 0

/-- Choke rate. -/
noncomputable def choke (V : ℝ → ℝ) : ℝ := max (max (rd V 0) (-ld V 0)) 0

variable {V : ℝ → ℝ} {f τ : ℝ}

/-- A concave function rises towards its maximizer. -/
lemma rise {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g) {m x y : ℝ} (hm : IsMaxOn g univ m)
    (hy : y ∈ uIcc x m) : g x ≤ g y := by
  rw [← segment_eq_uIcc] at hy
  have := hg.min_le_of_mem_segment (mem_univ x) (mem_univ m) hy
  rwa [min_eq_left (hm (mem_univ x))] at this

lemma obj_strict (hV : StrictConcaveOn ℝ univ V) (hτ : 0 ≤ τ) :
    StrictConcaveOn ℝ univ (obj V τ) := hV.sub_convexOn (abs_convex hτ)

lemma cont_of (hV : ConcaveOn ℝ univ V) : Continuous V :=
  continuousOn_univ.1 (hV.continuousOn isOpen_univ)

lemma exists_max (hV : StrictConcaveOn ℝ univ V) (hf : IsMaxOn V univ f) (hτ : 0 ≤ τ) :
    ∃ u ∈ uIcc 0 f, IsMaxOn (obj V τ) univ u := by
  have hc : Continuous (obj V τ) := cont_of (obj_strict hV hτ).concaveOn
  obtain ⟨u, hu, hmax⟩ := isCompact_uIcc.exists_isMaxOn (nonempty_uIcc (a := 0) (b := f))
    hc.continuousOn
  refine ⟨u, hu, fun x _ => ?_⟩
  -- compare `x` with its projection on `[0, f]`
  have key : ∃ y ∈ uIcc 0 f, y ∈ uIcc x f ∧ |y| ≤ |x| := by
    by_cases hx : x ∈ uIcc 0 f
    · exact ⟨x, hx, left_mem_uIcc, le_rfl⟩
    · rcases le_total 0 f with h | h
      · rw [uIcc_of_le h] at hx
        rcases lt_or_ge x 0 with h0 | h0
        · exact ⟨0, left_mem_uIcc, by rw [uIcc_of_le (h0.le.trans h)]; exact ⟨h0.le, h⟩, by rw [abs_zero]; exact abs_nonneg _⟩
        · have : f < x := by by_contra hn; exact hx ⟨h0, not_lt.1 hn⟩
          exact ⟨f, right_mem_uIcc, right_mem_uIcc, by rw [abs_of_nonneg h, abs_of_nonneg h0]; exact this.le⟩
      · rw [uIcc_of_ge h] at hx
        rcases lt_or_ge 0 x with h0 | h0
        · exact ⟨0, left_mem_uIcc, by rw [uIcc_of_ge (h.trans h0.le)]; exact ⟨h, h0.le⟩, by rw [abs_zero]; exact abs_nonneg _⟩
        · have : x < f := by by_contra hn; exact hx ⟨not_lt.1 hn, h0⟩
          exact ⟨f, right_mem_uIcc, right_mem_uIcc, by
            rw [abs_of_nonpos h, abs_of_nonpos h0]; linarith⟩
  obtain ⟨y, hy, hy2, hy3⟩ := key
  have h1 := rise hV.concaveOn hf hy2
  have h2 : obj V τ y ≤ obj V τ u := hmax hy
  have h3 := mul_le_mul_of_nonneg_left hy3 hτ
  show obj V τ x ≤ obj V τ u
  unfold obj at h2 ⊢; linarith

/-- The best response exists. -/
theorem resp_isMax (hV : StrictConcaveOn ℝ univ V) (hf : IsMaxOn V univ f) (hτ : 0 ≤ τ) :
    IsMaxOn (obj V τ) univ (resp V τ) := by
  obtain ⟨u, -, hu⟩ := exists_max hV hf hτ
  have h : ∃ u, IsMaxOn (obj V τ) univ u := ⟨u, hu⟩
  unfold resp; rw [dite_eq_left h]; exact h.choose_spec

/-- It is unique. -/
theorem resp_unique (hV : StrictConcaveOn ℝ univ V) (hτ : 0 ≤ τ) {u : ℝ}
    (hu : IsMaxOn (obj V τ) univ u) : resp V τ = u := by
  have h : ∃ u, IsMaxOn (obj V τ) univ u := ⟨u, hu⟩
  have h2 : IsMaxOn (obj V τ) univ (resp V τ) := by
    unfold resp; rw [dite_eq_left h]; exact h.choose_spec
  exact (obj_strict hV hτ).eq_of_isMaxOn h2 hu (mem_univ _) (mem_univ _)

/-- It lies between `0` and the no-fee flow `f`. -/
theorem resp_mem (hV : StrictConcaveOn ℝ univ V) (hf : IsMaxOn V univ f) (hτ : 0 ≤ τ) :
    resp V τ ∈ uIcc 0 f := by
  obtain ⟨u, h1, hu⟩ := exists_max hV hf hτ
  rw [resp_unique hV hτ hu]; exact h1

/-- With no fee the response is `f`. -/
theorem resp_zero (hV : StrictConcaveOn ℝ univ V) (hf : IsMaxOn V univ f) : resp V 0 = f :=
  resp_unique hV le_rfl (by intro x _; simpa [obj] using hf (mem_univ x))

lemma rd_neg (V : ℝ → ℝ) (x : ℝ) : rd (fun x => -V x) x = -rd V x := derivWithin.fun_neg
lemma ld_neg (V : ℝ → ℝ) (x : ℝ) : ld (fun x => -V x) x = -ld V x := derivWithin.fun_neg

lemma tan_right (hV : ConcaveOn ℝ univ V) {x : ℝ} (hx : 0 ≤ x) : V x ≤ V 0 + rd V 0 * x := by
  have := sub_right (φ := fun x => -V x) hV.neg hx
  rw [rd_neg] at this; linarith

lemma tan_left (hV : ConcaveOn ℝ univ V) {x : ℝ} (hx : x ≤ 0) : V x ≤ V 0 + ld V 0 * x := by
  have := sub_left (φ := fun x => -V x) hV.neg hx
  rw [ld_neg] at this; linarith

lemma slopes_right (hV : ConcaveOn ℝ univ V) :
    Tendsto (fun x => (V x - V 0) / x) (𝓝[>] 0) (𝓝 (rd V 0)) := by
  have := (hasDeriv_rd (φ := fun x => -V x) hV.neg 0).neg
  rw [rd_neg, neg_neg, hasDerivWithinAt_iff_tendsto_slope' (by simp)] at this
  refine this.congr fun x => ?_
  rw [slope_def_field]; simp

lemma slopes_left (hV : ConcaveOn ℝ univ V) :
    Tendsto (fun x => (V x - V 0) / x) (𝓝[<] 0) (𝓝 (ld V 0)) := by
  have := (hasDeriv_ld (φ := fun x => -V x) hV.neg 0).neg
  rw [ld_neg, neg_neg, hasDerivWithinAt_iff_tendsto_slope' (by simp)] at this
  refine this.congr fun x => ?_
  rw [slope_def_field]; simp

lemma rd_le_ld' (hV : ConcaveOn ℝ univ V) : rd V 0 ≤ ld V 0 := by
  have := ld_le_rd (φ := fun x => -V x) hV.neg 0
  rw [rd_neg, ld_neg] at this; linarith

/-- The superdifferential at `0` is `[V'₊(0), V'₋(0)]`. -/
theorem superdiff (hV : ConcaveOn ℝ univ V) :
    {v | ∀ x, V x ≤ V 0 + v * x} = Icc (rd V 0) (ld V 0) := by
  ext v; constructor
  · intro h
    constructor
    · refine le_of_tendsto (slopes_right hV) ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      rw [div_le_iff₀ hx]; linarith [h x]
    · refine ge_of_tendsto (slopes_left hV) ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
      rw [le_div_iff_of_neg hx]; linarith [h x]
  · rintro ⟨h1, h2⟩ x
    rcases le_total 0 x with hx | hx
    · nlinarith [tan_right hV hx]
    · nlinarith [tan_left hV hx]

/-- `choke V = min {|v| : v ∈ ∂V(0)}`. -/
theorem choke_isLeast (hV : ConcaveOn ℝ univ V) :
    IsLeast ((fun v : ℝ => |v|) '' {v | ∀ x, V x ≤ V 0 + v * x}) (choke V) := by
  rw [superdiff hV]
  have hrl := rd_le_ld' hV
  unfold choke
  constructor
  · rcases lt_or_ge 0 (rd V 0) with h | h
    · refine ⟨rd V 0, ⟨le_rfl, hrl⟩, ?_⟩
      show |rd V 0| = _
      rw [abs_of_pos h, max_eq_left (by linarith : -ld V 0 ≤ rd V 0), max_eq_left h.le]
    · rcases lt_or_ge (ld V 0) 0 with h2 | h2
      · refine ⟨ld V 0, ⟨hrl, le_rfl⟩, ?_⟩
        show |ld V 0| = _
        rw [abs_of_neg h2, max_eq_right (by linarith : rd V 0 ≤ -ld V 0), max_eq_left (by linarith)]
      · refine ⟨0, ⟨h, h2⟩, ?_⟩
        show |(0 : ℝ)| = _
        rw [abs_zero, max_eq_right (max_le h (by linarith))]
  · rintro _ ⟨v, ⟨h1, h2⟩, rfl⟩
    exact max_le (max_le (h1.trans (le_abs_self _)) ((neg_le_neg h2).trans (neg_le_abs _)))
      (abs_nonneg _)

/-- **The unit stops iff the rate reaches the choke rate.** -/
theorem resp_eq_zero_iff (hV : StrictConcaveOn ℝ univ V) (hf : IsMaxOn V univ f) (hτ : 0 ≤ τ) :
    resp V τ = 0 ↔ choke V ≤ τ := by
  have e : resp V τ = 0 ↔ IsMaxOn (obj V τ) univ 0 :=
    ⟨fun h => h ▸ resp_isMax hV hf hτ, resp_unique hV hτ⟩
  rw [e]; unfold choke
  have hc := hV.concaveOn
  constructor
  · intro h
    have h' : ∀ x, V x - τ * |x| ≤ V 0 := fun x => by simpa [obj] using h (mem_univ x)
    refine max_le (max_le ?_ ?_) hτ
    · refine le_of_tendsto (slopes_right hc) ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      have := h' x; rw [abs_of_pos hx] at this
      rw [div_le_iff₀ hx]; linarith
    · rw [neg_le]
      refine ge_of_tendsto (slopes_left hc) ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
      have := h' x; rw [abs_of_neg hx] at this
      rw [le_div_iff_of_neg hx]; linarith
  · intro h x _
    have h1 : rd V 0 ≤ τ := ((le_max_left _ _).trans (le_max_left _ _)).trans h
    have h2 : -ld V 0 ≤ τ := ((le_max_right _ _).trans (le_max_left _ _)).trans h
    show V x - τ * |x| ≤ V 0 - τ * |0|
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_zero]; nlinarith [tan_right hc hx]
    · rw [abs_of_nonpos hx, abs_zero]; nlinarith [tan_left hc hx]

/-! ## All states -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The desk: strictly concave finite profit in every state, with a maximizer, measurable in the
state. -/
structure Desk (V : Ω → ℝ → ℝ) (f : Ω → ℝ) : Prop where
  conc : ∀ ω, StrictConcaveOn ℝ univ (V ω)
  max : ∀ ω, IsMaxOn (V ω) univ (f ω)
  meas : ∀ x, Measurable fun ω => V ω x

section desk
variable {V : Ω → ℝ → ℝ} {f : Ω → ℝ} (H : Desk V f)
include H

/-- The best response is measurable. -/
theorem Desk.resp_meas (hτ : 0 ≤ τ) : Measurable fun ω => resp (V ω) τ := by
  refine measurable_of_Iio fun c => ?_
  have e : (fun ω => resp (V ω) τ) ⁻¹' Iio c =
      ⋃ q : ℚ, {ω | (q : ℝ) < c ∧ obj (V ω) τ c < obj (V ω) τ q} := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq]
    have hm := resp_isMax (H.conc ω) (H.max ω) hτ
    have hs := obj_strict (H.conc ω) hτ
    constructor
    · intro h
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
      refine ⟨q, h2, ?_⟩
      have hq : (q : ℝ) ∈ openSegment ℝ (resp (V ω) τ) c := by
        rw [openSegment_eq_Ioo h]; exact ⟨h1, h2⟩
      have := hs.lt_on_openSegment (mem_univ _) (mem_univ _) h.ne hq
      rwa [min_eq_right (hm (mem_univ c))] at this
    · rintro ⟨q, h1, h2⟩
      by_contra hn
      have := rise hs.concaveOn hm (x := q) (y := c) (by
        rw [uIcc_of_le (h1.le.trans (not_lt.1 hn))]; exact ⟨h1.le, not_lt.1 hn⟩)
      linarith
  rw [e]
  refine MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter ?_
  exact measurableSet_lt ((H.meas c).sub_const _) ((H.meas q).sub_const _)

lemma Desk.f_meas : Measurable f := by
  have := H.resp_meas le_rfl
  simpa only [resp_zero (H.conc _) (H.max _)] using this

/-- The choke rate is measurable. -/
theorem Desk.choke_meas : Measurable fun ω => choke (V ω) := by
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by show (0 : ℝ) < _; positivity⟩
  have hseq' : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝[<] 0) := by
    have : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝[<] 0) := by
      simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
    exact this.comp hseq
  have h1 : Measurable fun ω => rd (V ω) 0 :=
    measurable_of_tendsto_metrizable (fun n => ((H.meas _).sub (H.meas 0)).div_const _)
      (tendsto_pi_nhds.2 fun ω => (slopes_right (H.conc ω).concaveOn).comp hseq)
  have h2 : Measurable fun ω => ld (V ω) 0 :=
    measurable_of_tendsto_metrizable (fun n => ((H.meas _).sub (H.meas 0)).div_const _)
      (tendsto_pi_nhds.2 fun ω => (slopes_left (H.conc ω).concaveOn).comp hseq')
  exact (h1.max h2.neg).max measurable_const

end desk

/-! ## (i) The atom -/

/-- Distribution function of the choke rate. -/
noncomputable def F (μ : Measure Ω) (V : Ω → ℝ → ℝ) (τ : ℝ) : ℝ := μ.real {ω | choke (V ω) ≤ τ}

section atom
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → ℝ → ℝ} {f : Ω → ℝ} (H : Desk V f)
include H

omit [IsProbabilityMeasure μ] in
lemma zero_set (hτ : 0 ≤ τ) : {ω | resp (V ω) τ = 0} = {ω | choke (V ω) ≤ τ} := by
  ext ω; exact resp_eq_zero_iff (H.conc ω) (H.max ω) hτ

omit [IsProbabilityMeasure μ] in
/-- **`P(u_τ = 0) = P(θ ≤ τ)`.** -/
theorem atom_eq (hτ : 0 ≤ τ) : μ.real {ω | resp (V ω) τ = 0} = F μ V τ := by
  rw [zero_set H hτ]; rfl

lemma F_cdf : F μ V = cdf (μ.map fun ω => choke (V ω)) := by
  funext t
  rw [cdf_eq_real, map_measureReal_apply H.choke_meas measurableSet_Iic]; rfl

theorem F_mono : Monotone (F μ V) := by rw [F_cdf H]; exact monotone_cdf _

theorem F_rightCont (x : ℝ) : ContinuousWithinAt (F μ V) (Ici x) x := by
  rw [F_cdf H]; exact (cdf _).right_continuous x

theorem F_tendsto_one : Tendsto (F μ V) atTop (𝓝 1) := by
  rw [F_cdf H]; exact tendsto_cdf_atTop _

omit [IsProbabilityMeasure μ] in
/-- `F 0 = P(f = 0)`. -/
theorem F_zero : F μ V 0 = μ.real {ω | f ω = 0} := by
  rw [← atom_eq H le_rfl]; simp only [resp_zero (H.conc _) (H.max _)]

variable {s : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- **Deadband** `τ E[|s|; θ ≤ τ]`. -/
theorem deadband (hτ : 0 ≤ τ) (hs : Integrable s μ) :
    halfWidth (charge μ (fun x => τ * |x|) (fun ω => resp (V ω) τ) s) =
      τ * ∫ ω in {ω | choke (V ω) ≤ τ}, |s ω| ∂μ := by
  rw [netting_halfWidth hτ (H.resp_meas hτ).aemeasurable hs, zero_set H hτ]

omit [IsProbabilityMeasure μ] H in
theorem deadband_mono (hs : Integrable s μ) :
    MonotoneOn (fun τ => τ * ∫ ω in {ω | choke (V ω) ≤ τ}, |s ω| ∂μ) (Ici 0) := by
  intro a ha b _ hab
  refine mul_le_mul hab ?_ (integral_nonneg fun _ => abs_nonneg _) (le_trans ha hab)
  exact setIntegral_mono_set hs.abs.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)
    (show {ω | choke (V ω) ≤ a} ⊆ {ω | choke (V ω) ≤ b} from
      fun ω (h : _ ≤ a) => h.trans hab).eventuallySubset

omit [IsProbabilityMeasure μ] in
theorem deadband_unbounded (hs : Integrable s μ) (hp : 0 < ∫ ω, |s ω| ∂μ) :
    Tendsto (fun τ => τ * ∫ ω in {ω | choke (V ω) ≤ τ}, |s ω| ∂μ) atTop atTop := by
  have hm : ∀ t : ℝ, MeasurableSet {ω | choke (V ω) ≤ t} := fun t =>
    measurableSet_le H.choke_meas measurable_const
  have h : Tendsto (fun t => ∫ ω in {ω | choke (V ω) ≤ t}, |s ω| ∂μ) atTop (𝓝 (∫ ω, |s ω| ∂μ)) := by
    simp_rw [← integral_indicator (hm _)]
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => |s ω|) ?_ ?_ hs.abs ?_
    · exact Eventually.of_forall fun t => (hs.abs.indicator (hm t)).aestronglyMeasurable
    · refine Eventually.of_forall fun t => Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => abs_nonneg _) _)]
      exact indicator_le_self' (fun _ _ => abs_nonneg _) _
    · refine Eventually.of_forall fun ω => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (choke (V ω))] with t ht
      rw [indicator_of_mem (show ω ∈ {ω | choke (V ω) ≤ t} from ht)]
  exact tendsto_id.atTop_mul_pos hp h

end atom

/-! ## (ii) The least locking rate -/

/-- `τ_N = min {τ > 0 : τ F(τ) ≥ ḡ}` (attained: `tauN_isLeast`). -/
noncomputable def tauN (G : ℝ → ℝ) (gbar : ℝ) : ℝ := sInf {τ | 0 < τ ∧ gbar ≤ τ * G τ}

/-- The four properties of a distribution function on `[0,∞)` that are used. -/
structure Dist (G : ℝ → ℝ) : Prop where
  mono : Monotone G
  nonneg : ∀ x, 0 ≤ G x
  le_one : ∀ x, G x ≤ 1
  right : ∀ x, ContinuousWithinAt G (Ici x) x
  one : Tendsto G atTop (𝓝 1)

theorem F_dist {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → ℝ → ℝ} {f : Ω → ℝ}
    (H : Desk V f) : Dist (F μ V) :=
  ⟨F_mono H, fun _ => measureReal_nonneg, fun _ => measureReal_le_one, F_rightCont H,
    F_tendsto_one H⟩

namespace Dist
variable {G : ℝ → ℝ} (h : Dist G) {gbar : ℝ} (hg : 0 < gbar)
include h

lemma prod_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x * G x ≤ y * G y :=
  mul_le_mul hxy (h.mono hxy) (h.nonneg x) (hx.trans hxy)

include hg

lemma set_nonempty : {τ | 0 < τ ∧ gbar ≤ τ * G τ}.Nonempty := by
  obtain ⟨t, h1, h2⟩ := ((h.one.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (eventually_ge_atTop (2 * gbar))).exists
  exact ⟨t, by linarith, by nlinarith⟩

omit hg in
/-- Every locking rate is at least `ḡ`. -/
lemma ge_of_mem {t : ℝ} (ht : 0 < t ∧ gbar ≤ t * G t) : gbar ≤ t :=
  ht.2.trans (by nlinarith [h.le_one t, ht.1])

/-- **The minimum exists.** -/
theorem tauN_isLeast : IsLeast {τ | 0 < τ ∧ gbar ≤ τ * G τ} (tauN G gbar) := by
  have hne := h.set_nonempty hg
  have hbd : BddBelow {τ | 0 < τ ∧ gbar ≤ τ * G τ} := ⟨gbar, fun t ht => h.ge_of_mem ht⟩
  have hge : gbar ≤ tauN G gbar := le_csInf hne fun t ht => h.ge_of_mem ht
  refine ⟨⟨hg.trans_le hge, ?_⟩, fun t ht => csInf_le hbd ht⟩
  by_contra hn; push Not at hn
  have hc : ContinuousWithinAt (fun t => t * G t) (Ici (tauN G gbar)) (tauN G gbar) :=
    continuousWithinAt_id.mul (h.right _)
  obtain ⟨u, hu, hu2⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 (hc.eventually (gt_mem_nhds hn))
  obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt hne (show sInf _ < u from hu)
  exact absurd ht.2 (not_le.2 (hu2 ⟨csInf_le hbd ht, htu⟩))

/-- **`τ F(τ) ≥ ḡ` iff `τ ≥ τ_N`.** -/
theorem tauN_iff {t : ℝ} : gbar ≤ t * G t ↔ tauN G gbar ≤ t := by
  have hl := h.tauN_isLeast hg
  refine ⟨fun ht => hl.2 ⟨?_, ht⟩, fun ht => hl.1.2.trans (h.prod_mono hl.1.1.le ht)⟩
  by_contra hn
  nlinarith [h.nonneg t]

theorem tauN_ge : gbar ≤ tauN G gbar := h.ge_of_mem (h.tauN_isLeast hg).1

/-- `τ_N ≤ max {τ₀, ḡ/F(τ₀)}` whenever `F(τ₀) > 0`. -/
theorem tauN_le {t : ℝ} (ht : 0 < G t) : tauN G gbar ≤ max t (gbar / G t) := by
  have hp : 0 < max t (gbar / G t) := lt_max_of_lt_right (div_pos hg ht)
  refine (h.tauN_isLeast hg).2 ⟨hp, ?_⟩
  calc gbar = gbar / G t * G t := (div_mul_cancel₀ _ ht.ne').symm
    _ ≤ _ := mul_le_mul (le_max_right _ _) (h.mono (le_max_left _ _)) ht.le hp.le

/-- `τ_N ≤ ḡ / F(0)` if `F(0) > 0`; `F 0 = P(f = 0)` by `F_zero`. -/
theorem tauN_le_exog (h0 : 0 < G 0) : tauN G gbar ≤ gbar / G 0 := by
  have := h.tauN_le hg h0
  rwa [max_eq_right (div_pos hg h0).le] at this

/-- If `F` is continuous, `τ_N F(τ_N) = ḡ`. -/
theorem tauN_eq (hc : Continuous G) : tauN G gbar * G (tauN G gbar) = gbar := by
  have hl := h.tauN_isLeast hg
  refine le_antisymm ?_ hl.1.2
  have hc' : Continuous fun t => t * G t := continuous_id.mul hc
  refine le_of_tendsto ((hc'.tendsto (tauN G gbar)).mono_left
    (nhdsWithin_le_nhds (s := Iio (tauN G gbar)))) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < _)
  by_contra hn; push Not at hn
  exact absurd ((h.tauN_iff hg).1 hn.le) (not_le.2 ht)

end Dist

/-- If `F_M(τ) → 1` for every `τ > 0` then `τ_N → ḡ`. -/
theorem tauN_tendsto {G : ℕ → ℝ → ℝ} (h : ∀ M, Dist (G M)) {gbar : ℝ} (hg : 0 < gbar)
    (h1 : ∀ t, 0 < t → Tendsto (fun M => G M t) atTop (𝓝 1)) :
    Tendsto (fun M => tauN (G M) gbar) atTop (𝓝 gbar) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun M =>
    ha.trans_le ((h M).tauN_ge hg), fun a ha => ?_⟩
  set t := (gbar + a) / 2
  have ht : gbar < t := by simp only [t]; linarith
  have := (h1 t (hg.trans ht)).const_mul t
  rw [mul_one] at this
  filter_upwards [this.eventually (lt_mem_nhds ht)] with M hM
  exact (((h M).tauN_iff hg).1 hM.le).trans_lt (by simp only [t]; linarith)

section lock
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → ℝ → ℝ} {f : Ω → ℝ} {s : Ω → ℝ}
  {u : Ω → ℝ} {gbar g : ℝ}

/-- Balanced with respect to the other flow `u`. -/
structure Balanced (μ : Measure Ω) (u s : Ω → ℝ) : Prop where
  spread : ∫ ω in {ω | u ω = 0}, |s ω| ∂μ = μ.real {ω | u ω = 0} * ∫ ω, |s ω| ∂μ
  mean : ∫ ω, Real.sign (u ω) * s ω ∂μ = 0

omit [IsProbabilityMeasure μ] in
/-- Marginal netted charge, for any other flow. -/
theorem net_right (hτ : 0 ≤ τ) (hu : AEMeasurable u μ) (hs : Integrable s μ) :
    MFNettingAtom.rightDeriv (charge μ (fun x => τ * |x|) u s) =
      τ * ∫ ω, Real.sign (u ω) * s ω ∂μ + τ * ∫ ω in {ω | u ω = 0}, |s ω| ∂μ := by
  have S := Setup.abs hτ hu hs one_pos
  unfold MFNettingAtom.rightDeriv
  rw [S.right_deriv.derivWithin (uniqueDiffWithinAt_Ioi _), S.right_eq, int_J_abs hu,
    ← integral_const_mul]
  have e : ∀ ω, (rd (fun x : ℝ => τ * |x|) (u ω) + ld (fun x : ℝ => τ * |x|) (u ω)) / 2 * s ω =
      τ * (Real.sign (u ω) * s ω) := fun ω => by rw [mean_abs]; ring
  simp only [e]
  rw [integral_const_mul]

omit [IsProbabilityMeasure μ] in
/-- A balanced strategy bears `τ F(τ) E|s|` at the margin. -/
theorem balanced_deriv (H : Desk V f) (hτ : 0 ≤ τ) (hs : Integrable s μ)
    (hb : Balanced μ (fun ω => resp (V ω) τ) s) :
    MFNettingAtom.rightDeriv (charge μ (fun x => τ * |x|) (fun ω => resp (V ω) τ) s) =
      τ * F μ V τ * ∫ ω, |s ω| ∂μ := by
  rw [net_right hτ (H.resp_meas hτ).aemeasurable hs, hb.mean, hb.spread, atom_eq H hτ]; ring

/-- A class, at rate `τ`, of balanced strategies (signal, marginal profit) with unit profit at most
`ḡ`, one of them at `ḡ`. -/
structure Class (μ : Measure Ω) (V : Ω → ℝ → ℝ) (gbar τ : ℝ) (K : Set ((Ω → ℝ) × ℝ)) : Prop where
  int : ∀ k ∈ K, Integrable k.1 μ
  balanced : ∀ k ∈ K, Balanced μ (fun ω => resp (V ω) τ) k.1
  bounded : ∀ k ∈ K, k.2 ≤ gbar * ∫ ω, |k.1 ω| ∂μ
  ceiling : ∃ k ∈ K, 0 < ∫ ω, |k.1 ω| ∂μ ∧ k.2 = gbar * ∫ ω, |k.1 ω| ∂μ

omit [IsProbabilityMeasure μ] in
/-- **The lock condition is `τ F(τ) ≥ ḡ`.** -/
theorem lock_iff (H : Desk V f) (hτ : 0 ≤ τ) {K : Set ((Ω → ℝ) × ℝ)} (hK : Class μ V gbar τ K) :
    (∀ k ∈ K, k.2 ≤ MFNettingAtom.rightDeriv
      (charge μ (fun x => τ * |x|) (fun ω => resp (V ω) τ) k.1)) ↔ gbar ≤ τ * F μ V τ := by
  constructor
  · intro h
    obtain ⟨k, hk, hp, he⟩ := hK.ceiling
    have := h k hk
    rw [balanced_deriv H hτ (hK.int k hk) (hK.balanced k hk), he] at this
    exact le_of_mul_le_mul_right this hp
  · intro h k hk
    rw [balanced_deriv H hτ (hK.int k hk) (hK.balanced k hk)]
    exact (hK.bounded k hk).trans
      (mul_le_mul_of_nonneg_right h (integral_nonneg fun _ => abs_nonneg _))

/-- **thm:gab_react (i)-(ii), prop:reacting_atom (i), in one statement.** -/
theorem reacting_lock (H : Desk V f) (hg : 0 < gbar) :
    (∀ τ, 0 ≤ τ → μ.real {ω | resp (V ω) τ = 0} = F μ V τ) ∧ Tendsto (F μ V) atTop (𝓝 1) ∧
    (∀ τ, 0 ≤ τ → ∀ K, Class μ V gbar τ K →
      ((∀ k ∈ K, k.2 ≤ MFNettingAtom.rightDeriv
        (charge μ (fun x => τ * |x|) (fun ω => resp (V ω) τ) k.1)) ↔ tauN (F μ V) gbar ≤ τ)) ∧
    IsLeast {τ | 0 < τ ∧ gbar ≤ τ * F μ V τ} (tauN (F μ V) gbar) ∧
    gbar ≤ tauN (F μ V) gbar ∧
    (0 < μ.real {ω | f ω = 0} → tauN (F μ V) gbar ≤ gbar / μ.real {ω | f ω = 0}) := by
  have hF := F_dist (μ := μ) H
  refine ⟨fun τ hτ => atom_eq H hτ, F_tendsto_one H, fun τ hτ K hK => ?_, hF.tauN_isLeast hg,
    hF.tauN_ge hg, fun h => ?_⟩
  · rw [lock_iff H hτ hK, hF.tauN_iff hg]
  · rw [← F_zero H] at h ⊢; exact hF.tauN_le_exog hg h

omit [IsProbabilityMeasure μ] in
/-- A mean-zero signal independent of the other flow is balanced. -/
theorem balanced_of_indep (hu : Measurable u) (hs : Integrable s μ) (hi : IndepFun u s μ)
    (h0 : ∫ ω, s ω ∂μ = 0) : Balanced μ u s := by
  have hz : MeasurableSet {ω | u ω = 0} := hu (measurableSet_singleton 0)
  constructor
  · have hind0 : Measurable (({0} : Set ℝ).indicator fun _ => (1 : ℝ)) :=
      measurable_const.indicator (measurableSet_singleton 0)
    have hI : IndepFun (({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) ∘ u) ((fun x : ℝ => |x|) ∘ s) μ :=
      hi.comp hind0 (measurable_norm (α := ℝ))
    have h1 : ∫ ω, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (u ω) * |s ω| ∂μ =
        (∫ ω, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (u ω) ∂μ) * ∫ ω, |s ω| ∂μ :=
      hI.integral_fun_mul_eq_mul_integral
        (hind0.comp hu).aestronglyMeasurable
        hs.abs.aestronglyMeasurable
    have e1 : ∫ ω, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (u ω) ∂μ = μ.real {ω | u ω = 0} := by
      have : (fun ω => ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) (u ω)) =
          {ω | u ω = 0}.indicator fun _ => (1 : ℝ) := by funext ω; simp [Set.indicator]
      rw [this, integral_indicator hz]; simp
    rw [← e1, ← h1, ← integral_indicator hz]
    congr 1; funext ω; simp [Set.indicator]
  · have := (hi.comp measurable_real_sign measurable_id).integral_fun_mul_eq_mul_integral
      (measurable_real_sign.comp hu).aestronglyMeasurable hs.aestronglyMeasurable
    refine this.trans ?_
    show _ * ∫ ω, s ω ∂μ = 0
    rw [h0, mul_zero]

/-- **Independent signals of any mean** are locked if `τ (1 - 2 max P(±u > 0)) ≥ ḡ`. -/
theorem indep_lock (hτ : 0 ≤ τ) (hu : Measurable u) (hs : Integrable s μ) (hi : IndepFun u s μ)
    (hg0 : 0 ≤ gbar) (hg : g ≤ gbar * ∫ ω, |s ω| ∂μ)
    (h : gbar ≤ τ * (1 - 2 * max (μ.real {ω | 0 < u ω}) (μ.real {ω | u ω < 0}))) :
    g ≤ MFNettingAtom.rightDeriv (charge μ (fun x => τ * |x|) u s) := by
  have S := Setup.abs hτ hu.aemeasurable hs one_pos
  have mp : MeasurableSet {ω | 0 < u ω} := measurableSet_lt measurable_const hu
  have mn : MeasurableSet {ω | u ω < 0} := measurableSet_lt hu measurable_const
  have er : (fun ω => rd (fun x : ℝ => τ * |x|) (u ω)) =
      fun ω => τ - {ω | u ω < 0}.indicator (fun _ => 2 * τ) ω := by
    funext ω
    rcases lt_or_ge (u ω) 0 with h | h
    · rw [abs_right' h, indicator_of_mem (show ω ∈ {ω | u ω < 0} from h)]; ring
    · rw [abs_right h, indicator_of_notMem (show ω ∉ {ω | u ω < 0} from not_lt.2 h)]; ring
  have el : (fun ω => ld (fun x : ℝ => τ * |x|) (u ω)) =
      fun ω => {ω | 0 < u ω}.indicator (fun _ => 2 * τ) ω - τ := by
    funext ω
    rcases lt_or_ge 0 (u ω) with h | h
    · rw [abs_left' h, indicator_of_mem (show ω ∈ {ω | 0 < u ω} from h)]; ring
    · rw [abs_left h, indicator_of_notMem (show ω ∉ {ω | 0 < u ω} from not_lt.2 h)]; ring
  have ip : Integrable ({ω | 0 < u ω}.indicator fun _ => 2 * τ) μ := (integrable_const _).indicator mp
  have im : Integrable ({ω | u ω < 0}.indicator fun _ => 2 * τ) μ := (integrable_const _).indicator mn
  have Ir : ∫ ω, rd (fun x : ℝ => τ * |x|) (u ω) ∂μ = τ - μ.real {ω | u ω < 0} * (2 * τ) := by
    rw [er, integral_sub (integrable_const _) im, integral_indicator_const _ mn]; simp
  have Il : ∫ ω, ld (fun x : ℝ => τ * |x|) (u ω) ∂μ = μ.real {ω | 0 < u ω} * (2 * τ) - τ := by
    rw [el, integral_sub ip (integrable_const _), integral_indicator_const _ mp]; simp
  refine S.effective_kink_suff hi hs (by rw [er]; exact (integrable_const _).sub im)
    (by rw [el]; exact ip.sub (integrable_const _)) hg0 ?_ hg
  rw [Ir, Il]
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (μ.real {ω | 0 < u ω}) (μ.real {ω | u ω < 0})) hτ
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (μ.real {ω | 0 < u ω}) (μ.real {ω | u ω < 0})) hτ
  exact Icc_subset_Icc (by linarith) (by linarith)

/-- The condition of `indep_lock` holds for all large rates when the other flow reacts. -/
theorem indep_lock_large (H : Desk V f) (gbar : ℝ) :
    ∀ᶠ τ in atTop, gbar ≤ τ * (1 - 2 * max (μ.real {ω | 0 < resp (V ω) τ})
      (μ.real {ω | resp (V ω) τ < 0})) := by
  filter_upwards [(F_tendsto_one (μ := μ) H).eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
    eventually_ge_atTop (2 * gbar), eventually_ge_atTop 0] with τ h1 h2 h3
  rw [← atom_eq H h3] at h1
  have hz : MeasurableSet {ω | resp (V ω) τ = 0} := H.resp_meas h3 (measurableSet_singleton 0)
  have hc := probReal_compl_eq_one_sub (μ := μ) hz
  have a1 : μ.real {ω | 0 < resp (V ω) τ} ≤ μ.real {ω | resp (V ω) τ = 0}ᶜ :=
    measureReal_mono fun ω (h : 0 < _) => h.ne'
  have a2 : μ.real {ω | resp (V ω) τ < 0} ≤ μ.real {ω | resp (V ω) τ = 0}ᶜ :=
    measureReal_mono fun ω (h : _ < 0) => h.ne
  have := max_le (a1.trans hc.le) (a2.trans hc.le)
  nlinarith

/-! ## (iv) Strategies that condition on activity -/

omit [IsProbabilityMeasure μ] in
/-- `s 1{u ≠ 0}`, with `s` mean-zero and independent of `u`, has marginal charge zero. -/
theorem conditioning_deriv (hτ : 0 ≤ τ) (hu : Measurable u) (hs : Integrable s μ)
    (hi : IndepFun u s μ) (h0 : ∫ ω, s ω ∂μ = 0) :
    MFNettingAtom.rightDeriv (charge μ (fun x => τ * |x|) u ({ω | u ω ≠ 0}.indicator s)) = 0 := by
  have hz : MeasurableSet {ω | u ω = 0} := hu (measurableSet_singleton 0)
  have hsi : Integrable ({ω | u ω ≠ 0}.indicator s) μ := hs.indicator hz.compl
  rw [net_right hτ hu.aemeasurable hsi]
  have e1 : (fun ω => Real.sign (u ω) * {ω | u ω ≠ 0}.indicator s ω) =
      fun ω => Real.sign (u ω) * s ω := by
    funext ω; by_cases h : u ω = 0 <;> simp [Set.indicator, h]
  have e2 : ∫ ω in {ω | u ω = 0}, |{ω | u ω ≠ 0}.indicator s ω| ∂μ = 0 := by
    refine (setIntegral_congr_fun hz (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
    intro ω hω
    simp [Set.indicator, show u ω = 0 from hω]
  rw [e1, e2, (balanced_of_indep hu hs hi h0).mean]; ring

omit [IsProbabilityMeasure μ] in
/-- At a rate with `F(τ) < 1` the conditioning strategy trades, and enters if `g > 0`. -/
theorem conditioning_enters (H : Desk V f) (hτ : 0 ≤ τ) (hF : F μ V τ < 1) (hs : Integrable s μ)
    (hi : IndepFun (fun ω => resp (V ω) τ) s μ) (h0 : ∫ ω, s ω ∂μ = 0)
    (hp : 0 < ∫ ω, |s ω| ∂μ) (hg : 0 < g) :
    0 < ∫ ω, |{ω | resp (V ω) τ ≠ 0}.indicator s ω| ∂μ ∧
    ¬ g ≤ MFNettingAtom.rightDeriv (charge μ (fun x => τ * |x|) (fun ω => resp (V ω) τ)
      ({ω | resp (V ω) τ ≠ 0}.indicator s)) := by
  have hu := H.resp_meas hτ
  have hz : MeasurableSet {ω | resp (V ω) τ = 0} := hu (measurableSet_singleton 0)
  refine ⟨?_, by rw [conditioning_deriv hτ hu hs hi h0]; exact not_le.2 hg⟩
  have hb := (balanced_of_indep hu hs hi h0).spread
  rw [atom_eq H hτ] at hb
  have h1 := integral_add_compl hz hs.abs
  have e : ∫ ω, |{ω | resp (V ω) τ ≠ 0}.indicator s ω| ∂μ =
      ∫ ω in {ω | resp (V ω) τ = 0}ᶜ, |s ω| ∂μ := by
    rw [← integral_indicator hz.compl]
    congr 1; funext ω
    by_cases h : resp (V ω) τ = 0 <;> simp [Set.indicator, h]
  rw [e]
  nlinarith

omit [IsProbabilityMeasure μ] in
/-- If the other flow is zero a.s., `τ ≥ ḡ` locks every strategy with unit profit at most `ḡ`. -/
theorem full_stop_locks (hτ : 0 ≤ τ) (hu : AEMeasurable u μ) (hs : Integrable s μ)
    (h : ∀ᵐ ω ∂μ, u ω = 0) (hgτ : gbar ≤ τ) (hg : g ≤ gbar * ∫ ω, |s ω| ∂μ) :
    g ≤ MFNettingAtom.rightDeriv (charge μ (fun x => τ * |x|) u s) := by
  rw [net_right hτ hu hs]
  have e1 : ∫ ω, Real.sign (u ω) * s ω ∂μ = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by filter_upwards [h] with ω hω; simp [hω])]
    simp
  have e2 : ∫ ω in {ω | u ω = 0}, |s ω| ∂μ = ∫ ω, |s ω| ∂μ :=
    setIntegral_eq_integral_of_ae_compl_eq_zero (by filter_upwards [h] with ω h1 h2; exact (h2 h1).elim)
  rw [e1, e2, mul_zero, zero_add]
  exact hg.trans (mul_le_mul_of_nonneg_right hgτ (integral_nonneg fun _ => abs_nonneg _))

/-- `F(τ) = 1` iff the other flow stops a.s.; such a finite rate exists iff `θ` is essentially
bounded. -/
theorem full_stop_iff (H : Desk V f) :
    (∀ τ, 0 ≤ τ → (F μ V τ = 1 ↔ ∀ᵐ ω ∂μ, resp (V ω) τ = 0)) ∧
    ((∃ τ, 0 ≤ τ ∧ F μ V τ = 1) ↔ ∃ C, ∀ᵐ ω ∂μ, choke (V ω) ≤ C) := by
  have key : ∀ t, F μ V t = 1 ↔ ∀ᵐ ω ∂μ, choke (V ω) ≤ t := fun t => by
    have hm : MeasurableSet {ω | choke (V ω) ≤ t} := measurableSet_le H.choke_meas measurable_const
    unfold F
    rw [measureReal_def, ENNReal.toReal_eq_one_iff, ← mem_ae_iff_prob_eq_one hm]
    rfl
  refine ⟨fun τ hτ => ?_, ?_⟩
  · rw [key]
    exact eventually_congr (Eventually.of_forall fun ω =>
      (resp_eq_zero_iff (H.conc ω) (H.max ω) hτ).symm)
  · constructor
    · rintro ⟨τ, -, h⟩; exact ⟨τ, (key τ).1 h⟩
    · rintro ⟨C, h⟩
      refine ⟨max C 0, le_max_right _ _, (key _).2 ?_⟩
      filter_upwards [h] with ω hω using hω.trans (le_max_left _ _)

end lock

/-! ## (iii) Quadratic profit -/

/-- `V(x) = -(b/2)(x-f)² + (b/2) f²`. -/
noncomputable def quadV (b f x : ℝ) : ℝ := -(b / 2) * (x - f) ^ 2 + b / 2 * f ^ 2

section quad
variable {b : ℝ}

lemma quad_strict (hb : 0 < b) (f : ℝ) : StrictConcaveOn ℝ univ (quadV b f) := by
  refine ⟨convex_univ, fun x _ y _ hxy α β hα hβ hαβ => ?_⟩
  obtain rfl : β = 1 - α := by linarith
  have h : 0 < b / 2 * (α * (1 - α) * (x - y) ^ 2) := by
    have := sub_ne_zero.2 hxy
    positivity
  simp only [smul_eq_mul, quadV]
  nlinarith

lemma quad_max (hb : 0 < b) (f : ℝ) : IsMaxOn (quadV b f) univ f := by
  intro x _
  show quadV b f x ≤ quadV b f f
  unfold quadV; nlinarith [mul_nonneg hb.le (sq_nonneg (x - f))]

theorem quad_desk (hb : 0 < b) {f : Ω → ℝ} (hf : Measurable f) :
    Desk (fun ω => quadV b (f ω)) f :=
  ⟨fun _ => quad_strict hb _, fun _ => quad_max hb _, fun x => by unfold quadV; fun_prop⟩

/-- `u_τ = sgn(f) (|f| - τ/b)₊`. -/
theorem quad_resp (hb : 0 < b) (hτ : 0 ≤ τ) (f : ℝ) :
    resp (quadV b f) τ = Real.sign f * max (|f| - τ / b) 0 := by
  refine resp_unique (quad_strict hb f) hτ fun x _ => ?_
  show obj (quadV b f) τ x ≤ obj (quadV b f) τ _
  have hx1 := le_abs_self x
  have hx2 := neg_abs_le x
  rcases le_total |f| (τ / b) with h | h
  · rw [max_eq_right (by linarith), mul_zero]
    rw [le_div_iff₀ hb] at h
    have h1 : b * f * x ≤ τ * |x| := by
      calc b * f * x ≤ |b * f * x| := le_abs_self _
        _ = |f| * b * |x| := by rw [abs_mul, abs_mul, abs_of_pos hb]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h (abs_nonneg _)
    unfold obj quadV
    rw [abs_zero]
    nlinarith [mul_nonneg hb.le (sq_nonneg x)]
  · rw [max_eq_left (by linarith)]
    obtain ⟨t, ht⟩ : ∃ t, t = τ / b := ⟨_, rfl⟩
    have hτb : τ = t * b := by rw [ht, div_mul_cancel₀ _ hb.ne']
    have ht0 : 0 ≤ t := ht ▸ by positivity
    rw [← ht] at h ⊢
    rcases lt_trichotomy f 0 with h0 | h0 | h0
    · rw [abs_of_neg h0] at h ⊢
      rw [Real.sign_of_neg h0]
      unfold obj quadV
      rw [abs_of_nonpos (by linarith : -1 * (-f - t) ≤ 0), hτb]
      nlinarith [mul_nonneg hb.le (sq_nonneg (x - (f + t))),
        mul_le_mul_of_nonneg_left hx2 (mul_nonneg ht0 hb.le)]
    · rw [h0, abs_zero] at h
      have : t = 0 := le_antisymm h ht0
      rw [h0, hτb, this]; unfold obj quadV; simp
      positivity
    · rw [abs_of_pos h0] at h ⊢
      rw [Real.sign_of_pos h0]
      unfold obj quadV
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 * (f - t)), hτb]
      nlinarith [mul_nonneg hb.le (sq_nonneg (x - (f - t))),
        mul_le_mul_of_nonneg_left hx1 (mul_nonneg ht0 hb.le)]

lemma quad_hasDeriv (b f x : ℝ) : HasDerivAt (quadV b f) (b * (f - x)) x := by
  have := ((((hasDerivAt_id x).sub_const f).pow 2).const_mul (-(b / 2))).add_const (b / 2 * f ^ 2)
  refine this.congr_deriv ?_
  simp; ring

/-- `θ = b|f|`. -/
theorem quad_choke (hb : 0 < b) (f : ℝ) : choke (quadV b f) = b * |f| := by
  have h := quad_hasDeriv b f 0
  rw [sub_zero] at h
  unfold choke rd ld
  rw [h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _),
    h.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio _)]
  show max |b * f| 0 = _
  rw [max_eq_left (abs_nonneg _), abs_mul, abs_of_pos hb]

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {f s : Ω → ℝ} {gbar g : ℝ}

/-- **(iii) When the exogenous formula applies.**  `a > 0` is the smallest nonzero size of `f` and has
positive probability: `τ_N ≤ ḡ/P(f=0)`, with equality iff `ḡ/P(f=0) ≤ b a`. -/
theorem quad_exogenous (hb : 0 < b) (hf : Measurable f) (hg : 0 < gbar)
    (h0 : 0 < μ.real {ω | f ω = 0}) {a : ℝ} (ha : 0 < a)
    (hgap : μ {ω | 0 < |f ω| ∧ |f ω| < a} = 0) (hat : 0 < μ.real {ω | |f ω| = a}) :
    tauN (F μ fun ω => quadV b (f ω)) gbar ≤ gbar / μ.real {ω | f ω = 0} ∧
    (tauN (F μ fun ω => quadV b (f ω)) gbar = gbar / μ.real {ω | f ω = 0} ↔
      gbar / μ.real {ω | f ω = 0} ≤ b * a) := by
  have H := quad_desk hb hf
  have hF := F_dist (μ := μ) H
  set G := F μ fun ω => quadV b (f ω) with hG
  have hG0 : G 0 = μ.real {ω | f ω = 0} := F_zero H
  have hGe : ∀ t, G t = μ.real {ω | b * |f ω| ≤ t} := fun t => by
    rw [hG]; unfold F; simp only [quad_choke hb]
  rw [← hG0] at h0 ⊢
  have hle := hF.tauN_le_exog hg h0
  have hba : 0 < b * a := mul_pos hb ha
  refine ⟨hle, fun he => ?_, fun he => le_antisymm hle ?_⟩
  · by_contra hn; push Not at hn
    have h1 : G 0 < G (b * a) := by
      have hd : Disjoint {ω | f ω = 0} {ω | |f ω| = a} :=
        Set.disjoint_left.2 fun ω (x : f ω = 0) (y : |f ω| = a) => by
          rw [x, abs_zero] at y; exact ha.ne y
      have hm : MeasurableSet {ω | |f ω| = a} := hf.abs (measurableSet_singleton a)
      have := measureReal_union (μ := μ) hd hm
      have h2 : μ.real ({ω | f ω = 0} ∪ {ω | |f ω| = a}) ≤ G (b * a) := by
        rw [hGe]
        refine measureReal_mono fun ω hω => ?_
        rcases hω with (x : f ω = 0) | (x : |f ω| = a)
        · show b * |f ω| ≤ b * a; rw [x, abs_zero, mul_zero]; exact hba.le
        · show b * |f ω| ≤ b * a; rw [x]
      rw [hG0]; linarith
    have h2 := hF.tauN_le hg (h0.trans h1)
    rw [he] at h2
    rcases le_max_iff.1 h2 with h3 | h3
    · linarith
    · exact absurd (div_lt_div_of_pos_left hg h0 h1) (not_lt.2 h3)
  · by_contra hn; push Not at hn
    have hl := (hF.tauN_isLeast hg).1
    have h1 : G (tauN G gbar) = G 0 := by
      rw [hGe, hG0]
      refine measureReal_congr ?_
      have hnull : ∀ᵐ ω ∂μ, ¬(0 < |f ω| ∧ |f ω| < a) := by rw [ae_iff]; simpa using hgap
      filter_upwards [hnull] with ω hω
      refine propext ⟨fun (h : b * |f ω| ≤ _) => ?_, fun (h : f ω = 0) => ?_⟩
      · have : b * |f ω| < b * a := h.trans_lt (hn.trans_le he)
        have h4 := lt_of_mul_lt_mul_left this hb.le
        by_contra h5
        exact hω ⟨abs_pos.2 h5, h4⟩
      · show b * |f ω| ≤ _; rw [h, abs_zero, mul_zero]; exact hl.1.le
    have h2 := hl.2
    rw [h1, ← div_le_iff₀ h0] at h2
    linarith

omit [IsProbabilityMeasure μ] in
/-- With `u₀ = f` held fixed and `P(f = 0) = 0`, no rate locks a profitable balanced strategy.
(`reacting_lock` gives a finite locking rate when it reacts.) -/
theorem fixed_flow_never_locks (hf : Measurable f) (h0 : μ {ω | f ω = 0} = 0)
    (hs : Integrable s μ) (hb : Balanced μ f s) (hg : 0 < g) (hτ : 0 ≤ τ) :
    ¬ g ≤ MFNettingAtom.rightDeriv (charge μ (fun x => τ * |x|) f s) := by
  rw [net_right hτ hf.aemeasurable hs, hb.mean, hb.spread, measureReal_def, h0]
  simpa using hg

/-- **prop:reacting_atom (ii), friction of each pod's own.**  `M = n + 1` independent and identically
distributed pods with mean zero and finite variance, coefficient `b/M` on the net order: `τ_N → ḡ`. -/
theorem own_friction_limit {Y : ℕ → Ω → ℝ} (hY : ∀ m, Measurable (Y m)) (hind : iIndepFun Y μ)
    (hid : ∀ m, IdentDistrib (Y m) (Y 0) μ μ) (h2 : MemLp (Y 0) 2 μ) (hmean : ∫ ω, Y 0 ω ∂μ = 0)
    (hb : 0 < b) (hg : 0 < gbar) :
    Tendsto (fun n : ℕ => tauN (F μ fun ω =>
      quadV (b / (n + 1)) (∑ m ∈ Finset.range (n + 1), Y m ω)) gbar) atTop (𝓝 gbar) := by
  have hbn : ∀ n : ℕ, 0 < b / ((n : ℝ) + 1) := fun n => by positivity
  have hfm : ∀ n : ℕ, Measurable fun ω => ∑ m ∈ Finset.range (n + 1), Y m ω := fun n =>
    Finset.measurable_sum _ fun m _ => hY m
  have hL : ∀ m, MemLp (Y m) 2 μ := fun m => (hid m).memLp_iff.2 h2
  refine tauN_tendsto (fun n => F_dist (quad_desk (hbn n) (hfm n))) hg fun t ht => ?_
  -- Chebyshev
  have hvar : ∀ n : ℕ, Var[fun ω => ∑ m ∈ Finset.range (n + 1), Y m ω; μ] = (n + 1) * Var[Y 0; μ] := by
    intro n
    have := IndepFun.variance_sum (μ := μ) (X := Y) (s := Finset.range (n + 1)) (fun m _ => hL m)
      (fun i _ j _ hij => hind.indepFun hij)
    rw [show (fun ω => ∑ m ∈ Finset.range (n + 1), Y m ω) = ∑ m ∈ Finset.range (n + 1), Y m by
      funext ω; simp, this, Finset.sum_congr rfl fun m _ => (hid m).variance_eq]
    simp
  have hmn : ∀ n : ℕ, ∫ ω, ∑ m ∈ Finset.range (n + 1), Y m ω ∂μ = 0 := fun n => by
    rw [integral_finsetSum _ fun m _ => (hL m).integrable (by norm_num)]
    exact Finset.sum_eq_zero fun m _ => by rw [(hid m).integral_eq, hmean]
  have low : ∀ n : ℕ, 1 - Var[Y 0; μ] * b ^ 2 / t ^ 2 * (1 / ((n : ℝ) + 1)) ≤
      F μ (fun ω => quadV (b / (n + 1)) (∑ m ∈ Finset.range (n + 1), Y m ω)) t := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    set S := fun ω => ∑ m ∈ Finset.range (n + 1), Y m ω with hS
    have hc : 0 < t * (n + 1) / b := by positivity
    have hSL : MemLp S 2 μ := memLp_finsetSum _ fun m _ => hL m
    have ch := meas_ge_le_variance_div_sq hSL hc
    rw [hmn n, hvar n] at ch
    simp only [sub_zero] at ch
    have hm : MeasurableSet {ω | choke (quadV (b / (n + 1)) (S ω)) ≤ t} :=
      measurableSet_le (quad_desk (hbn n) (hfm n)).choke_meas measurable_const
    have hsub : {ω | choke (quadV (b / (n + 1)) (S ω)) ≤ t}ᶜ ⊆ {ω | t * (n + 1) / b ≤ |S ω|} := by
      intro ω (hω : ¬ _ ≤ t)
      rw [quad_choke (hbn n), not_le, div_mul_eq_mul_div, lt_div_iff₀ hn] at hω
      show t * (n + 1) / b ≤ |S ω|
      rw [div_le_iff₀ hb]; linarith
    have h3 : μ.real {ω | choke (quadV (b / (n + 1)) (S ω)) ≤ t}ᶜ ≤
        (n + 1) * Var[Y 0; μ] / (t * (n + 1) / b) ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (by have := variance_nonneg (Y 0) μ; positivity)
        ((measure_mono hsub).trans ch)
    rw [probReal_compl_eq_one_sub hm] at h3
    have e : (n + 1) * Var[Y 0; μ] / (t * (n + 1) / b) ^ 2 =
        Var[Y 0; μ] * b ^ 2 / t ^ 2 * (1 / ((n : ℝ) + 1)) := by field_simp
    rw [e] at h3
    unfold F
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds low
    fun n => measureReal_le_one
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (Var[Y 0; μ] * b ^ 2 / t ^ 2)
  simpa using this.const_sub 1

end quad

/-! ## (v) The firm re-optimizes both flows together -/

/-- Value net of the fee when the desk chooses `x` after seeing the added trade `t`. -/
noncomputable def val (V : ℝ → ℝ) (τ t : ℝ) : ℝ := ⨆ x, (V x - τ * |x + t|)

section value
variable {V : ℝ → ℝ} {f : ℝ}

lemma val_bdd (hf : IsMaxOn V univ f) (hτ : 0 ≤ τ) (t : ℝ) :
    BddAbove (range fun x => V x - τ * |x + t|) := by
  refine ⟨V f, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h1 : V x ≤ V f := hf (mem_univ x)
  have := mul_nonneg hτ (abs_nonneg (x + t))
  show V x - τ * |x + t| ≤ V f
  linarith

lemma le_val (hf : IsMaxOn V univ f) (hτ : 0 ≤ τ) (t x : ℝ) : V x - τ * |x + t| ≤ val V τ t :=
  le_ciSup (val_bdd hf hτ t) x

lemma val_zero (hV : StrictConcaveOn ℝ univ V) (hf : IsMaxOn V univ f) (hτ : 0 ≤ τ) :
    val V τ 0 = V (resp V τ) - τ * |resp V τ| := by
  refine le_antisymm (ciSup_le fun x => ?_) (by simpa using le_val hf hτ 0 (resp V τ))
  rw [add_zero]; exact resp_isMax hV hf hτ (mem_univ x)

lemma val_lip (hf : IsMaxOn V univ f) (hτ : 0 ≤ τ) (t t' : ℝ) :
    |val V τ t - val V τ t'| ≤ τ * |t - t'| := by
  have key : ∀ a b, val V τ a ≤ val V τ b + τ * |a - b| := fun a b => ciSup_le fun x => by
    have h1 := le_val hf hτ b x
    have h2 : |x + b| ≤ |x + a| + |a - b| := by
      have := abs_sub (x + a) (a - b)
      rwa [show x + a - (a - b) = x + b by ring] at this
    have := mul_le_mul_of_nonneg_left h2 hτ
    linarith
  rw [abs_le]
  have h1 := key t t'; have h2 := key t' t
  rw [abs_sub_comm t' t] at h2
  constructor <;> linarith

lemma val_mid (hV : ConcaveOn ℝ univ V) (hf : IsMaxOn V univ f) (hτ : 0 ≤ τ) (t : ℝ) :
    val V τ t + val V τ (-t) ≤ 2 * val V τ 0 := by
  have h : ∀ x y, (V x - τ * |x + t|) + (V y - τ * |y + -t|) ≤ 2 * val V τ 0 := fun x y => by
    have h1 := le_val hf hτ 0 (1 / 2 * x + 1 / 2 * y)
    have h2 := hV.2 (mem_univ x) (mem_univ y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h2
    have h3 := abs_add_le (1 / 2 * (x + t)) (1 / 2 * (y + -t))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      show 1 / 2 * (x + t) + 1 / 2 * (y + -t) = 1 / 2 * x + 1 / 2 * y + 0 by ring] at h3
    have := mul_le_mul_of_nonneg_left h3 hτ
    linarith
  have h2 : ∀ y, val V τ t ≤ 2 * val V τ 0 - (V y - τ * |y + -t|) := fun y =>
    ciSup_le fun x => by linarith [h x y]
  have : val V τ (-t) ≤ 2 * val V τ 0 - val V τ t := ciSup_le fun y => by linarith [h2 y]
  linarith

/-- **One state**: the value falls at rate `V'(u_τ)` in the added trade, from both sides. -/
theorem joint_deriv (hV : StrictConcaveOn ℝ univ V) (hf : IsMaxOn V univ f) (hτ : 0 ≤ τ)
    (hd : DifferentiableAt ℝ V (resp V τ)) :
    HasDerivAt (val V τ) (-deriv V (resp V τ)) 0 := by
  set u := resp V τ
  set d := deriv V u
  have hφ : HasDerivAt (fun t => V (u - t) - V u) (-d) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => u - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub u
    have h2 := HasDerivAt.comp (0 : ℝ) (h₂ := V) (h := fun t : ℝ => u - t) (h₂' := d)
      (by rw [sub_zero]; exact hd.hasDerivAt) h1
    simpa using h2.sub_const (V u)
  have hlow : ∀ t, V (u - t) - V u ≤ val V τ t - val V τ 0 := fun t => by
    have := le_val hf hτ t (u - t)
    rw [sub_add_cancel] at this
    rw [val_zero hV hf hτ]; linarith
  have hup : ∀ t, val V τ t - val V τ 0 ≤ -(V (u - -t) - V u) := fun t => by
    have := hlow (-t); have := val_mid hV.concaveOn hf hτ t; linarith
  have hφ' : HasDerivAt (fun t => -(V (u - -t) - V u)) (-d) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg 0
    have h2 := HasDerivAt.comp (0 : ℝ) (h₂ := fun t => V (u - t) - V u) (h := fun t : ℝ => -t)
      (h₂' := -d) (by rw [neg_zero]; exact hφ) h1
    refine (h2.neg.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    rfl
  rw [hasDerivAt_iff_isLittleO] at hφ hφ' ⊢
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)).trans_isLittleO
    (hφ.norm_left.add hφ'.norm_left)
  have a1 := hlow t
  have a2 := hup t
  rw [one_mul]
  refine le_trans ?_ (le_abs_self _)
  simp only [sub_zero, neg_zero, sub_self, smul_eq_mul, Real.norm_eq_abs]
  have b1 := neg_abs_le (V (u - t) - V u - t * -d)
  have b2 := le_abs_self (-(V (u - -t) - V u) - t * -d)
  have b3 := abs_nonneg (V (u - t) - V u - t * -d)
  have b4 := abs_nonneg (-(V (u - -t) - V u) - t * -d)
  rw [abs_le]; constructor <;> linarith

/-- `|V'(u_τ)| ≤ τ`. -/
theorem marginal_value_bound (hV : StrictConcaveOn ℝ univ V) (hf : IsMaxOn V univ f) (hτ : 0 ≤ τ)
    (hd : DifferentiableAt ℝ V (resp V τ)) : |deriv V (resp V τ)| ≤ τ := by
  have := (joint_deriv hV hf hτ hd).le_of_lip' hτ
    (Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using val_lip hf hτ t 0)
  simpa using this

/-- Quadratic case: `V'(u_τ) = max {-τ, min {b f, τ}}`. -/
theorem quad_marginal_value {b : ℝ} (hb : 0 < b) (hτ : 0 ≤ τ) (f : ℝ) :
    deriv (quadV b f) (resp (quadV b f) τ) = max (-τ) (min (b * f) τ) := by
  rw [(quad_hasDeriv b f _).deriv, quad_resp hb hτ]
  obtain ⟨t, ht⟩ : ∃ t, t = τ / b := ⟨_, rfl⟩
  have hτb : τ = b * t := by rw [ht, mul_div_cancel₀ _ hb.ne']
  have ht0 : 0 ≤ t := ht ▸ by positivity
  rw [← ht, hτb, ← mul_neg, ← mul_min_of_nonneg _ _ hb.le, ← mul_max_of_nonneg _ _ hb.le]
  congr 1
  rcases lt_trichotomy f 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, min_eq_left (by linarith)]
    rcases le_total (-f) t with h2 | h2
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · subst h; simp [ht0]
  · rw [Real.sign_of_pos h, abs_of_pos h]
    rcases le_total f t with h2 | h2
    · rw [max_eq_right (by linarith), min_eq_left h2, max_eq_right (by linarith)]; ring
    · rw [max_eq_left (by linarith), min_eq_right h2, max_eq_right (by linarith)]; ring

end value

section joint
variable {V : Ω → ℝ → ℝ} {f s : Ω → ℝ}

theorem Desk.val_meas (H : Desk V f) (hτ : 0 ≤ τ) (hs : Measurable s) :
    Measurable fun ω => val (V ω) τ (s ω) := by
  refine measurable_of_Ioi fun c => ?_
  have e : (fun ω => val (V ω) τ (s ω)) ⁻¹' Ioi c =
      ⋃ q : ℚ, {ω | c < V ω q - τ * |(q : ℝ) + s ω|} := by
    ext ω
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_ofPred_eq]
    unfold val
    rw [lt_ciSup_iff (val_bdd (H.max ω) hτ _)]
    constructor
    · rintro ⟨x, hx⟩
      have hc : Continuous fun x => V ω x - τ * |x + s ω| :=
        (cont_of (H.conc ω).concaveOn).sub (by fun_prop)
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_lt continuous_const hc) ⟨x, hx⟩
      exact ⟨q, hq⟩
    · rintro ⟨q, hq⟩; exact ⟨q, hq⟩
  rw [e]
  exact MeasurableSet.iUnion fun q =>
    measurableSet_lt measurable_const ((H.meas q).sub ((hs.const_add _).abs.const_mul τ))

/-- The marginal value `V'(u_τ)` is measurable. -/
theorem Desk.mv_meas (H : Desk V f) (hτ : 0 ≤ τ) (hd : ∀ ω, Differentiable ℝ (V ω)) :
    Measurable fun ω => deriv (V ω) (resp (V ω) τ) := by
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by show (0 : ℝ) < _; positivity⟩
  have h : Measurable fun ω => -deriv (V ω) (resp (V ω) τ) := by
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω =>
      (val (V ω) τ (1 / ((n : ℝ) + 1)) - val (V ω) τ 0) / (1 / ((n : ℝ) + 1)))
      (fun n => ((H.val_meas hτ measurable_const).sub (H.val_meas hτ measurable_const)).div_const _)
      (tendsto_pi_nhds.2 fun ω => ?_)
    have h1 := (joint_deriv (H.conc ω) (H.max ω) hτ (hd ω _)).hasDerivWithinAt (s := Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h1
    refine (h1.comp hseq).congr fun n => ?_
    simp only [Function.comp]; rw [slope_def_field, sub_zero]
  have := h.neg
  simpa only [Pi.neg_def, neg_neg] using this

variable {μ : Measure Ω}

/-- **(v), expected value.**  When the firm re-optimizes its other flow together with the strategy,
its value net of the fee changes at rate `-E[V'(u_τ) s]`, from both sides. -/
theorem joint_expected (H : Desk V f) (hτ : 0 ≤ τ) (hd : ∀ ω, Differentiable ℝ (V ω))
    (hsm : Measurable s) (hs : Integrable s μ) :
    Integrable (fun ω => deriv (V ω) (resp (V ω) τ) * s ω) μ ∧
    HasDerivAt (fun w => ∫ ω, (val (V ω) τ (w * s ω) - val (V ω) τ 0) ∂μ)
      (-∫ ω, deriv (V ω) (resp (V ω) τ) * s ω ∂μ) 0 := by
  have h := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (x₀ := (0 : ℝ))
    (F := fun w ω => val (V ω) τ (w * s ω) - val (V ω) τ 0)
    (F' := fun ω => -(deriv (V ω) (resp (V ω) τ) * s ω)) (bound := fun ω => τ * |s ω|)
    (s := univ) univ_mem ?_ (by simp) ?_ ?_ (hs.abs.const_mul τ) ?_
  · refine ⟨by simpa using h.1.neg, ?_⟩
    have := h.2; rwa [integral_neg] at this
  · exact Eventually.of_forall fun w =>
      ((H.val_meas hτ (hsm.const_mul w)).sub (H.val_meas hτ measurable_const)).aestronglyMeasurable
  · exact ((H.mv_meas hτ hd).mul hsm).neg.aestronglyMeasurable
  · refine Eventually.of_forall fun ω => LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs,
      abs_of_nonneg (mul_nonneg hτ (abs_nonneg (s ω)) : 0 ≤ τ * |s ω|)]
    have := val_lip (H.max ω) hτ (x * s ω) (y * s ω)
    rw [← sub_mul, abs_mul] at this
    rw [sub_sub_sub_cancel_right]
    linarith
  · refine Eventually.of_forall fun ω => ?_
    have h1 : HasDerivAt (fun w : ℝ => w * s ω) (s ω) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (s ω)
    have h2 := HasDerivAt.comp (0 : ℝ) (h₂ := val (V ω) τ) (h := fun w : ℝ => w * s ω)
      (h₂' := -deriv (V ω) (resp (V ω) τ))
      (by simpa using joint_deriv (H.conc ω) (H.max ω) hτ (hd ω _)) h1
    refine (h2.sub_const _).congr_deriv (by ring)

/-- The marginal charge is zero for mean-zero `s` independent of the marginal value. -/
theorem joint_zero (H : Desk V f) (hτ : 0 ≤ τ) (hd : ∀ ω, Differentiable ℝ (V ω))
    (hs : Integrable s μ) (hi : IndepFun (fun ω => deriv (V ω) (resp (V ω) τ)) s μ)
    (h0 : ∫ ω, s ω ∂μ = 0) : ∫ ω, deriv (V ω) (resp (V ω) τ) * s ω ∂μ = 0 := by
  rw [hi.integral_fun_mul_eq_mul_integral (H.mv_meas hτ hd).aestronglyMeasurable
    hs.aestronglyMeasurable, h0, mul_zero]

/-- **No rate locks it**: with gross profit `Π`, `Π'₊(0) = g > 0`, the firm's total gain has right
derivative `g` at zero and is positive for all small `w > 0`. -/
theorem joint_enters (H : Desk V f) (hτ : 0 ≤ τ) (hd : ∀ ω, Differentiable ℝ (V ω))
    (hsm : Measurable s) (hs : Integrable s μ)
    (hi : IndepFun (fun ω => deriv (V ω) (resp (V ω) τ)) s μ) (h0 : ∫ ω, s ω ∂μ = 0)
    {Pig : ℝ → ℝ} {g : ℝ} (hP0 : Pig 0 = 0) (hP : HasDerivWithinAt Pig g (Ioi 0) 0) (hg : 0 < g) :
    HasDerivWithinAt (fun w => Pig w + ∫ ω, (val (V ω) τ (w * s ω) - val (V ω) τ 0) ∂μ) g (Ioi 0) 0 ∧
    ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < Pig w + ∫ ω, (val (V ω) τ (w * s ω) - val (V ω) τ 0) ∂μ := by
  have h1 := (joint_expected H hτ hd hsm hs).2
  rw [joint_zero H hτ hd hs hi h0, neg_zero] at h1
  have h2 := hP.add (h1.hasDerivWithinAt (s := Ioi 0))
  rw [add_zero] at h2
  refine ⟨h2, ?_⟩
  have h3 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h2
  filter_upwards [h3.eventually (lt_mem_nhds hg), self_mem_nhdsWithin] with w hw (hw0 : 0 < w)
  rw [slope_def_field, sub_zero, lt_div_iff₀ hw0, zero_mul] at hw
  simpa [hP0] using hw

/-- If the profit depends on `ω` only through a state variable `X` independent of `s`, then every
independence hypothesis used in this file holds, at every rate. -/
theorem state_indep {S : Type*} [MeasurableSpace S] {v : S → ℝ → ℝ} {φ : S → ℝ} (H : Desk v φ)
    {X : Ω → S} (hX : IndepFun X s μ) (hτ : 0 ≤ τ) :
    IndepFun (fun ω => resp (v (X ω)) τ) s μ ∧
    ((∀ x, Differentiable ℝ (v x)) →
      IndepFun (fun ω => deriv (v (X ω)) (resp (v (X ω)) τ)) s μ) :=
  ⟨hX.comp (H.resp_meas hτ) measurable_id, fun hd => hX.comp (H.mv_meas hτ hd) measurable_id⟩

end joint

end V77React

#print axioms V77React.choke_isLeast
#print axioms V77React.atom_eq
#print axioms V77React.deadband
#print axioms V77React.deadband_mono
#print axioms V77React.deadband_unbounded
#print axioms V77React.lock_iff
#print axioms V77React.Dist.tauN_iff
#print axioms V77React.Dist.tauN_le
#print axioms V77React.Dist.tauN_eq
#print axioms V77React.reacting_lock
#print axioms V77React.balanced_of_indep
#print axioms V77React.indep_lock
#print axioms V77React.indep_lock_large
#print axioms V77React.conditioning_enters
#print axioms V77React.full_stop_locks
#print axioms V77React.full_stop_iff
#print axioms V77React.quad_resp
#print axioms V77React.quad_choke
#print axioms V77React.quad_exogenous
#print axioms V77React.fixed_flow_never_locks
#print axioms V77React.own_friction_limit
#print axioms V77React.joint_deriv
#print axioms V77React.marginal_value_bound
#print axioms V77React.quad_marginal_value
#print axioms V77React.joint_expected
#print axioms V77React.joint_enters
#print axioms V77React.state_indep
