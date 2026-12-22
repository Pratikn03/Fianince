import Proofs.Formal.V77_BillingUnits
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous

/-!
# prop:mf_attribution (ii), last sentence: Borel fees with linear growth

`borel_marginal_fee`: let `φ` be Borel with `|φ x| ≤ C(1+|x|)`, let `u₀` have an absolutely
continuous density `f₀` with derivative `f₀'`, `∫(1+|x|)|f₀'| < ∞`, `E|u₀| < ∞`, and let `s` be
independent of `u₀` with `E s² < ∞`.  Then the merged unit's fee is differentiable at `w = 0` with
derivative `c_φ E[s]`, `c_φ = -∫ φ f₀'`.  `borel_pair_awakens`: hence one twin of every sign pair
awakens.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set V77BillingUnits V77BangBang

namespace V77BorelFee

/-- Translation is continuous in `L¹(ℝ)`. -/
lemma translate_L1 {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun r : ℝ => ∫ y, |g (y - r) - g y|) (𝓝 0) (𝓝 0) := by
  haveI : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩
  haveI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have hm : MemLp g 1 volume := memLp_one_iff_integrable.2 hg
  set G : Lp ℝ 1 (volume : Measure ℝ) := hm.toLp g
  have hc : Continuous fun r : ℝ => (DomAddAct.mk (-r) +ᵥ G : Lp ℝ 1 (volume : Measure ℝ)) :=
    (DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const
  have h0 : (DomAddAct.mk (-(0 : ℝ)) +ᵥ G : Lp ℝ 1 (volume : Measure ℝ)) = G := by simp
  have h1 : Tendsto (fun r : ℝ => ‖(DomAddAct.mk (-r) +ᵥ G : Lp ℝ 1 (volume : Measure ℝ)) - G‖)
      (𝓝 0) (𝓝 0) := by
    have := ((hc.sub continuous_const).norm).tendsto (x := (0 : ℝ)) (f := fun r : ℝ =>
      ‖(DomAddAct.mk (-r) +ᵥ G : Lp ℝ 1 (volume : Measure ℝ)) - G‖)
    simpa [h0] using this
  refine h1.congr fun r => ?_
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  have e1 : (DomAddAct.mk (-r) +ᵥ G : Lp ℝ 1 (volume : Measure ℝ)) =ᵐ[volume]
      fun y => g (y - r) := by
    rw [DomAddAct.mk_vadd_toLp]
    refine (MemLp.coeFn_toLp _).trans (Eventually.of_forall fun y => ?_)
    show g (-r + y) = _
    congr 1; ring
  filter_upwards [Lp.coeFn_sub (DomAddAct.mk (-r) +ᵥ G : Lp ℝ 1 (volume : Measure ℝ)) G, e1,
    hm.coeFn_toLp] with y a b c
  rw [a, Pi.sub_apply, b, c, Real.norm_eq_abs]

variable {φ f f' : ℝ → ℝ} {C : ℝ}

/-- `K(r) = ∫ φ(y) f₀'(y-r) dy`. -/
noncomputable def K (φ f' : ℝ → ℝ) (r : ℝ) : ℝ := ∫ y, φ y * f' (y - r)

/-- `q(t) = -∫₀¹ K(t r) dr`, so that `E φ(u₀+t) - E φ(u₀) = t q(t)`. -/
noncomputable def q (φ f' : ℝ → ℝ) (t : ℝ) : ℝ := -∫ r in Ioc (0 : ℝ) 1, K φ f' (t * r)

/-- Standing assumptions on the fee and on the density of `u₀`. -/
structure Setup (φ f f' : ℝ → ℝ) (C : ℝ) : Prop where
  meas_φ : Measurable φ
  growth : ∀ x, |φ x| ≤ C * (1 + |x|)
  meas_f : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  int_f : Integrable f
  int_xf : Integrable fun x => |x| * f x
  meas_f' : Measurable f'
  ac : ∀ a b, f b - f a = ∫ x in a..b, f' x
  int_wf' : Integrable fun x => (1 + |x|) * f' x

namespace Setup
variable (S : Setup φ f f' C)
include S

lemma C_nonneg : 0 ≤ C := by
  have := S.growth 0; rw [abs_zero, add_zero, mul_one] at this
  exact (abs_nonneg _).trans this

lemma int_f' : Integrable f' := by
  refine S.int_wf'.norm.mono' S.meas_f'.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + |x|)]
  nlinarith [abs_nonneg (f' x), abs_nonneg x, mul_nonneg (abs_nonneg x) (abs_nonneg (f' x))]

lemma ptw (r y : ℝ) :
    |φ y * f' (y - r)| ≤ C * (|(1 + |y - r|) * f' (y - r)| + |r| * |f' (y - r)|) := by
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + |y - r|)]
  have h1 := S.growth y
  have h2 : |y| ≤ |y - r| + |r| := by
    have := abs_add_le (y - r) r; rwa [sub_add_cancel] at this
  have hC := S.C_nonneg
  calc |φ y| * |f' (y - r)| ≤ C * (1 + |y|) * |f' (y - r)| := by gcongr
    _ ≤ C * (1 + (|y - r| + |r|)) * |f' (y - r)| := by gcongr
    _ = _ := by ring

lemma dom_int (r : ℝ) : Integrable fun y =>
    C * (|(1 + |y - r|) * f' (y - r)| + |r| * |f' (y - r)|) :=
  (((S.int_wf'.comp_sub_right r).abs).add ((S.int_f'.comp_sub_right r).abs.const_mul |r|)).const_mul C

lemma K_int (r : ℝ) : Integrable fun y => φ y * f' (y - r) :=
  (S.dom_int r).mono' (S.meas_φ.mul (S.meas_f'.comp (measurable_id.sub_const r))).aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact S.ptw r y)

lemma K_abs (r : ℝ) : ∫ y, |φ y * f' (y - r)| ≤
    C * ((∫ x, |(1 + |x|) * f' x|) + |r| * ∫ x, |f' x|) := by
  refine (integral_mono (S.K_int r).abs (S.dom_int r) (S.ptw r)).trans (le_of_eq ?_)
  have i1 : Integrable fun y => |(1 + |y - r|) * f' (y - r)| := (S.int_wf'.comp_sub_right r).abs
  have i2 : Integrable fun y => |r| * |f' (y - r)| := (S.int_f'.comp_sub_right r).abs.const_mul |r|
  rw [integral_const_mul, integral_add i1 i2, integral_const_mul,
    integral_sub_right_eq_self (fun x => |(1 + |x|) * f' x|) r,
    integral_sub_right_eq_self (fun x => |f' x|) r]

lemma K_bound (r : ℝ) : |K φ f' r| ≤ C * ((∫ x, |(1 + |x|) * f' x|) + |r| * ∫ x, |f' x|) :=
  (abs_integral_le_integral_abs).trans (S.K_abs r)

lemma meas_uncurry : Measurable fun p : ℝ × ℝ => φ p.2 * f' (p.2 - p.1) :=
  (S.meas_φ.comp measurable_snd).mul (S.meas_f'.comp (measurable_snd.sub measurable_fst))

lemma K_meas : Measurable (K φ f') :=
  (S.meas_uncurry.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

lemma K_tendsto : Tendsto (K φ f') (𝓝 0) (𝓝 (K φ f' 0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 := translate_L1 S.int_wf'
  have hb : Tendsto (fun r : ℝ => C * ((∫ y, |(1 + |y - r|) * f' (y - r) - (1 + |y|) * f' y|) +
      |r| * ∫ x, |f' x|)) (𝓝 0) (𝓝 0) := by
    have h2 : Tendsto (fun r : ℝ => |r| * ∫ x, |f' x|) (𝓝 0) (𝓝 0) := by
      have h3 : Tendsto (fun r : ℝ => |r|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs (G := ℝ)).tendsto 0
      simpa using h3.mul_const (∫ x, |f' x|)
    simpa using (h1.add h2).const_mul C
  refine squeeze_zero (fun _ => norm_nonneg _) (fun r => ?_) hb
  have i0 := S.K_int 0
  have ir := S.K_int r
  have d1 : Integrable fun y => |(1 + |y - r|) * f' (y - r) - (1 + |y|) * f' y| :=
    ((S.int_wf'.comp_sub_right r).sub S.int_wf').abs
  have d2 : Integrable fun y => |r| * |f' (y - r)| := (S.int_f'.comp_sub_right r).abs.const_mul |r|
  unfold K
  rw [← integral_sub ir i0, Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs).trans ?_
  have : ∫ y, C * (|(1 + |y - r|) * f' (y - r) - (1 + |y|) * f' y| + |r| * |f' (y - r)|) =
      C * ((∫ y, |(1 + |y - r|) * f' (y - r) - (1 + |y|) * f' y|) + |r| * ∫ x, |f' x|) := by
    rw [integral_const_mul, integral_add d1 d2, integral_const_mul,
      integral_sub_right_eq_self (fun x => |f' x|) r]
  rw [← this]
  refine integral_mono (ir.sub i0).abs ((d1.add d2).const_mul C) fun y => ?_
  show |φ y * f' (y - r) - φ y * f' (y - 0)| ≤ _
  rw [sub_zero, ← mul_sub, abs_mul]
  have hC := S.C_nonneg
  have hy : (0 : ℝ) < 1 + |y| := by positivity
  have h3 : (1 + |y|) * |f' (y - r) - f' y| ≤
      |(1 + |y - r|) * f' (y - r) - (1 + |y|) * f' y| + |r| * |f' (y - r)| := by
    have e : (1 + |y|) * (f' (y - r) - f' y) =
        ((1 + |y - r|) * f' (y - r) - (1 + |y|) * f' y) + (|y| - |y - r|) * f' (y - r) := by ring
    rw [← abs_of_pos hy, ← abs_mul, abs_of_pos hy, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (|y| - |y - r|)]
    have h4 := abs_abs_sub_abs_le_abs_sub y (y - r)
    rw [sub_sub_cancel] at h4
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
  calc |φ y| * |f' (y - r) - f' y| ≤ C * (1 + |y|) * |f' (y - r) - f' y| := by
        gcongr; exact S.growth y
    _ = C * ((1 + |y|) * |f' (y - r) - f' y|) := by ring
    _ ≤ _ := by gcongr

lemma q_bound (t : ℝ) : |q φ f' t| ≤ C * ((∫ x, |(1 + |x|) * f' x|) + |t| * ∫ x, |f' x|) := by
  unfold q; rw [abs_neg]
  have h : ∀ r ∈ Ioc (0 : ℝ) 1, ‖K φ f' (t * r)‖ ≤
      C * ((∫ x, |(1 + |x|) * f' x|) + |t| * ∫ x, |f' x|) := fun r hr => by
    refine (S.K_bound _).trans ?_
    have hC := S.C_nonneg
    have : |t * r| ≤ |t| := by
      rw [abs_mul, abs_of_pos hr.1]; exact mul_le_of_le_one_right (abs_nonneg _) hr.2
    have h0 : 0 ≤ ∫ x, |f' x| := integral_nonneg fun _ => abs_nonneg _
    gcongr
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1) (by simp) h
  simpa using this

lemma q_meas : Measurable (q φ f') := by
  have h : Measurable fun p : ℝ × ℝ => K φ f' (p.1 * p.2) :=
    S.K_meas.comp (measurable_fst.mul measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc 0 1))).measurable.neg

lemma q_tendsto : Tendsto (q φ f') (𝓝 0) (𝓝 (-K φ f' 0)) := by
  have e : -K φ f' 0 = -∫ _r in Ioc (0 : ℝ) 1, K φ f' 0 := by simp
  rw [e]
  refine Tendsto.neg ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => C * ((∫ x, |(1 + |x|) * f' x|) + ∫ x, |f' x|)) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun t =>
      (S.K_meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_)
    refine (S.K_bound _).trans ?_
    have hC := S.C_nonneg
    have h1 : |t * r| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr.1]
      exact mul_le_one₀ (abs_le.2 ht) hr.1.le hr.2
    have h0 : 0 ≤ ∫ x, |f' x| := integral_nonneg fun _ => abs_nonneg _
    have := mul_le_mul_of_nonneg_right h1 h0
    rw [one_mul] at this
    gcongr
  · refine Eventually.of_forall fun r => S.K_tendsto.comp ?_
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const r

lemma shift_int (t : ℝ) : Integrable fun x => φ (x + t) * f x := by
  refine (((S.int_f.const_mul (1 + |t|)).add S.int_xf).const_mul C).mono'
    ((S.meas_φ.comp (measurable_id.add_const t)).mul S.meas_f).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (S.nonneg x)]
  have hC := S.C_nonneg
  have h1 := S.growth (x + t)
  have h2 := abs_add_le x t
  have hf := S.nonneg x
  calc |φ (x + t)| * f x ≤ C * (1 + |x + t|) * f x := by gcongr
    _ ≤ C * (1 + (|x| + |t|)) * f x := by gcongr
    _ = _ := by simp only [Pi.add_apply]; ring

/-- `∫ (φ(x+t) - φ(x)) f₀(x) dx = t q(t)`. -/
lemma increment (t : ℝ) : ∫ x, (φ (x + t) - φ x) * f x = t * q φ f' t := by
  have i1 := S.shift_int t
  have i0 : Integrable fun x => φ x * f x := by simpa using S.shift_int 0
  have e1 : ∫ x, (φ (x + t) - φ x) * f x = (∫ x, φ (x + t) * f x) - ∫ x, φ x * f x := by
    rw [← integral_sub i1 i0]; congr 1; funext x; ring
  have e2 : ∫ x, φ (x + t) * f x = ∫ y, φ y * f (y - t) := by
    rw [← integral_add_right_eq_self (fun y => φ y * f (y - t)) t]; simp
  have i2 : Integrable fun y => φ y * f (y - t) := by
    have := i1.comp_sub_right t; simpa using this
  have e3 : ∀ y, φ y * f (y - t) - φ y * f y = -∫ r in Ioc (0 : ℝ) 1, t * (φ y * f' (y - t * r)) := by
    intro y
    have h1 : ∫ r in (0 : ℝ)..1, t * f' (y - t * r) = f y - f (y - t) := by
      rw [S.ac, intervalIntegral.integral_const_mul, ← smul_eq_mul,
        intervalIntegral.smul_integral_comp_sub_mul]
      simp
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have h2 : (fun r => t * (φ y * f' (y - t * r))) = fun r => φ y * (t * f' (y - t * r)) := by
      funext r; ring
    rw [h2, intervalIntegral.integral_const_mul, h1]; ring
  have hprod : Integrable (Function.uncurry fun y r : ℝ => t * (φ y * f' (y - t * r)))
      ((volume : Measure ℝ).prod (volume.restrict (Ioc 0 1))) := by
    have hm : Measurable (Function.uncurry fun y r : ℝ => t * (φ y * f' (y - t * r))) :=
      measurable_const.mul ((S.meas_φ.comp measurable_fst).mul
        (S.meas_f'.comp (measurable_fst.sub (measurable_const.mul measurable_snd))))
    refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact Eventually.of_forall fun r => (S.K_int (t * r)).const_mul t
    · refine Integrable.mono' (g := fun _ => |t| * (C * ((∫ x, |(1 + |x|) * f' x|) +
          |t| * ∫ x, |f' x|))) (integrable_const _)
        (hm.norm.stronglyMeasurable.integral_prod_left (μ := volume)).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul t]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ((S.K_abs _).trans ?_) (abs_nonneg _)
      have hC := S.C_nonneg
      have : |t * r| ≤ |t| := by
        rw [abs_mul, abs_of_pos hr.1]; exact mul_le_of_le_one_right (abs_nonneg _) hr.2
      have h0 : 0 ≤ ∫ x, |f' x| := integral_nonneg fun _ => abs_nonneg _
      gcongr
  rw [e1, e2, ← integral_sub i2 i0]
  simp only [e3]
  rw [integral_neg, integral_integral_swap hprod]
  simp only [integral_const_mul]
  unfold q K
  ring

end Setup

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma mergeFee_eq (S : Setup φ f f' C) {u0 s : Ω → ℝ} (hu : Measurable u0) (hsm : Measurable s)
    (hind : IndepFun u0 s μ) (hlaw : μ.map u0 = volume.withDensity fun x => ENNReal.ofReal (f x))
    (hs : Integrable s μ) (w : ℝ) :
    mergeFee μ u0 φ s w = ∫ ω, w * s ω * q φ f' (w * s ω) ∂μ := by
  haveI : IsProbabilityMeasure (μ.map u0) := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (μ.map s) := (Measure.isProbabilityMeasure_map_iff hsm.aemeasurable).2 inferInstance
  have dens : ∀ h : ℝ → ℝ, ∫ x, h x ∂(μ.map u0) = ∫ x, h x * f x := fun h => by
    rw [hlaw, integral_withDensity_eq_integral_toReal_smul S.meas_f.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (S.nonneg x), smul_eq_mul]; ring
  have iu : Integrable u0 μ := by
    have : Integrable (fun x : ℝ => x) (μ.map u0) := by
      rw [hlaw, integrable_withDensity_iff_integrable_smul₀' S.meas_f.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine S.int_xf.mono' (by
        exact (S.meas_f.ennreal_ofReal.ennreal_toReal.smul measurable_id).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [ENNReal.toReal_ofReal (S.nonneg x), smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (S.nonneg x), mul_comm]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hu.aemeasurable).1 this
  have grow : ∀ h : Ω → ℝ, Measurable h → Integrable h μ → Integrable (fun ω => φ (h ω)) μ := by
    intro h hm hi
    refine (((integrable_const (1 : ℝ)).add hi.abs).const_mul C).mono'
      (S.meas_φ.comp hm).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact S.growth _
  have hint : Integrable (fun ω => φ (u0 ω + w * s ω) - φ (u0 ω)) μ :=
    (grow _ (hu.add (hsm.const_mul w)) (iu.add (hs.const_mul w))).sub (grow _ hu iu)
  have hpair : μ.map (fun ω => (u0 ω, s ω)) = (μ.map u0).prod (μ.map s) :=
    (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hsm.aemeasurable).1 hind
  set Fn : ℝ × ℝ → ℝ := fun p => φ (p.1 + w * p.2) - φ p.1
  have hFm : Measurable Fn :=
    (S.meas_φ.comp (measurable_fst.add (measurable_const.mul measurable_snd))).sub
      (S.meas_φ.comp measurable_fst)
  have hFi : Integrable Fn ((μ.map u0).prod (μ.map s)) := by
    rw [← hpair]
    exact (integrable_map_measure hFm.aestronglyMeasurable (hu.prodMk hsm).aemeasurable).2 hint
  calc mergeFee μ u0 φ s w = ∫ p, Fn p ∂(μ.map fun ω => (u0 ω, s ω)) := by
        rw [integral_map (hu.prodMk hsm).aemeasurable hFm.aestronglyMeasurable]; rfl
    _ = ∫ y, ∫ x, Fn (x, y) ∂(μ.map u0) ∂(μ.map s) := by rw [hpair, integral_prod_symm _ hFi]
    _ = ∫ y, w * y * q φ f' (w * y) ∂(μ.map s) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        show ∫ x, (φ (x + w * y) - φ x) ∂(μ.map u0) = _
        rw [dens, S.increment]
    _ = _ := by
        rw [integral_map hsm.aemeasurable]
        exact ((measurable_const.mul measurable_id).mul
          (S.q_meas.comp (measurable_const.mul measurable_id))).aestronglyMeasurable

/-- **`prop:mf_attribution` (ii), Borel fees with linear growth.** -/
theorem borel_marginal_fee (S : Setup φ f f' C) {u0 s : Ω → ℝ} (hu : Measurable u0)
    (hsm : Measurable s) (hind : IndepFun u0 s μ)
    (hlaw : μ.map u0 = volume.withDensity fun x => ENNReal.ofReal (f x))
    (hs2 : Integrable (fun ω => s ω ^ 2) μ) :
    HasDerivAt (mergeFee μ u0 φ s) ((-∫ x, φ x * f' x) * ∫ ω, s ω ∂μ) 0 := by
  have hs : Integrable s μ := by
    refine ((integrable_const (1 : ℝ)).add hs2).mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_nonneg (|s ω| - 1), sq_abs (s ω), abs_nonneg (s ω)]
  have h0 : mergeFee μ u0 φ s 0 = 0 := by unfold mergeFee; simp
  rw [hasDerivAt_iff_tendsto_slope]
  have e : (-∫ x, φ x * f' x) * ∫ ω, s ω ∂μ = ∫ ω, s ω * (-K φ f' 0) ∂μ := by
    rw [integral_mul_const]; unfold K; simp; ring
  rw [e]
  set A := ∫ x, |(1 + |x|) * f' x|
  set B := ∫ x, |f' x|
  have hlim : Tendsto (fun w => ∫ ω, s ω * q φ f' (w * s ω) ∂μ) (𝓝[≠] 0)
      (𝓝 (∫ ω, s ω * (-K φ f' 0) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ω => C * (A * |s ω| + B * s ω ^ 2)) ?_ ?_
      (((hs.abs.const_mul A).add (hs2.const_mul B)).const_mul C) ?_
    · exact Eventually.of_forall fun w =>
        (hsm.mul (S.q_meas.comp (hsm.const_mul w))).aestronglyMeasurable
    · filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)]
        with w hw
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hC := S.C_nonneg
      have h1 : |w * s ω| ≤ |s ω| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 hw)
      have hB : 0 ≤ B := integral_nonneg fun _ => abs_nonneg _
      calc |s ω| * |q φ f' (w * s ω)| ≤ |s ω| * (C * (A + |w * s ω| * B)) := by
            gcongr; exact S.q_bound _
        _ ≤ |s ω| * (C * (A + |s ω| * B)) := by gcongr
        _ = _ := by rw [← sq_abs (s ω)]; ring
    · refine Eventually.of_forall fun ω => (S.q_tendsto.comp ?_).const_mul (s ω)
      have : Tendsto (fun w : ℝ => w * s ω) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).mul_const (s ω)
      exact this.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw : w ≠ 0 := hw
  rw [slope_def_field, h0, sub_zero, sub_zero, mergeFee_eq S hu hsm hind hlaw hs, eq_div_iff hw,
    ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  ring

/-- Hence one twin of every sign pair with `g = ḡ E|s| > 0` faces a marginal fee below its gross
marginal profit, whatever the Borel fee: the right derivative of its net profit is positive. -/
theorem borel_pair_awakens (S : Setup φ f f' C) {u0 sp sm : Ω → ℝ} (hu : Measurable u0)
    (hlaw : μ.map u0 = volume.withDensity fun x => ENNReal.ofReal (f x)) {g : ℝ} (hg : 0 < g)
    (mp : Measurable sp) (mm : Measurable sm) (ip : IndepFun u0 sp μ) (im : IndepFun u0 sm μ)
    (h2p : Integrable (fun ω => sp ω ^ 2) μ) (h2m : Integrable (fun ω => sm ω ^ 2) μ)
    (hp : ∀ᵐ ω ∂μ, 0 ≤ sp ω) (hm : ∀ᵐ ω ∂μ, sm ω ≤ 0)
    (pp : 0 < ∫ ω, |sp ω| ∂μ) (pm : 0 < ∫ ω, |sm ω| ∂μ) :
    (∃ D, HasDerivAt (mergeFee μ u0 φ sp) D 0 ∧ D < g * ∫ ω, |sp ω| ∂μ) ∨
      (∃ D, HasDerivAt (mergeFee μ u0 φ sm) D 0 ∧ D < g * ∫ ω, |sm ω| ∂μ) := by
  have e1 : ∫ ω, sp ω ∂μ = ∫ ω, |sp ω| ∂μ :=
    integral_congr_ae (by filter_upwards [hp] with ω h; rw [abs_of_nonneg h])
  have e2 : ∫ ω, sm ω ∂μ = -∫ ω, |sm ω| ∂μ := by
    rw [← integral_neg]
    exact integral_congr_ae (by filter_upwards [hm] with ω h; rw [abs_of_nonpos h, neg_neg])
  rcases le_total (-∫ x, φ x * f' x) 0 with h | h
  · refine Or.inl ⟨_, borel_marginal_fee S hu mp ip hlaw h2p, ?_⟩
    rw [e1]; exact mul_lt_mul_of_pos_right (by linarith) pp
  · refine Or.inr ⟨_, borel_marginal_fee S hu mm im hlaw h2m, ?_⟩
    rw [e2]; nlinarith

end V77BorelFee
