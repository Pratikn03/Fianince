import PublicationRevision94d6

/-!
# Paper 1, Revision 94d10: a pre-Brownian motion exists

Centred Gaussian variables are closed in `L²`; independent standard normal variables give an isometry of `L²(ℝ)` into
centred Gaussian variables; the images of the indicators of `(0, t]` are a pre-Brownian motion.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal

namespace Paper1Revision94D

/-! ## Gaussian limits in `L²` -/

section gaussianL2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- `F` has the law `N(0, ‖F‖²)`. -/
def IsCentredGaussianL2 (F : Lp ℝ 2 P) : Prop := P.map F = gaussianReal 0 (‖F‖₊ ^ 2)

omit [IsProbabilityMeasure P] in
theorem charFun_map_Lp (F : Lp ℝ 2 P) (u : ℝ) :
    charFun (P.map F) u = ∫ ω, Complex.exp (u * F ω * Complex.I) ∂P := by
  rw [charFun_apply_real, integral_map (Lp.aestronglyMeasurable F).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]

theorem integral_abs_le_norm (F : Lp ℝ 2 P) : ∫ ω, |F ω| ∂P ≤ ‖F‖ := by
  have h2 : MemLp F 2 P := Lp.memLp F
  have h1 : MemLp F 1 P := h2.mono_exponent (by norm_num)
  have hle := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (f := F) (μ := P) (by norm_num)
  rw [Lp.norm_def]
  calc ∫ ω, |F ω| ∂P = (eLpNorm F 1 P).toReal := by
        rw [eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable F),
          ← integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable F)]
        rfl
    _ ≤ (eLpNorm F 2 P).toReal := ENNReal.toReal_mono h2.eLpNorm_ne_top hle

theorem norm_charFun_sub_le (F G : Lp ℝ 2 P) (u : ℝ) :
    ‖charFun (P.map F) u - charFun (P.map G) u‖ ≤ |u| * ‖F - G‖ := by
  have hi : ∀ H : Lp ℝ 2 P, Integrable (fun ω => Complex.exp (u * H ω * Complex.I)) P := fun H => by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
    · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (u * x * Complex.I)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable H)
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_map_Lp, charFun_map_Lp, ← integral_sub (hi F) (hi G)]
  have habs : Integrable (fun ω => |u| * |(F - G) ω|) P :=
    (((Lp.memLp (F - G)).integrable (by norm_num)).abs).const_mul _
  refine (norm_integral_le_of_norm_le habs ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub F G] with ω hω
    rw [hω, Pi.sub_apply, ← abs_mul]
    have e : Complex.exp (u * F ω * Complex.I) - Complex.exp (u * G ω * Complex.I) =
        Complex.exp (u * G ω * Complex.I) * (Complex.exp (Complex.I * ((u * (F ω - G ω) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      push_cast
      ring
    rw [e, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_abs_le_norm _) (abs_nonneg u)

/-- The centred Gaussian elements of `L²` are closed under limits. -/
theorem IsCentredGaussianL2.of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Lp ℝ 2 P} {G : Lp ℝ 2 P}
    (hF : ∀ i, IsCentredGaussianL2 (F i)) (hl : Tendsto F l (𝓝 G)) : IsCentredGaussianL2 G := by
  have hp := isProb_map (Lp.aestronglyMeasurable G).aemeasurable
  apply Measure.ext_of_charFun
  funext u
  have h1 : Tendsto (fun i => charFun (P.map (F i)) u) l (𝓝 (charFun (P.map G) u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => norm_charFun_sub_le (F i) G u) ?_
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hl).const_mul |u|
    rwa [mul_zero] at this
  have h2 : Tendsto (fun i => charFun (P.map (F i)) u) l (𝓝 (charFun (gaussianReal 0 (‖G‖₊ ^ 2)) u)) := by
    have h3 : ∀ i, charFun (P.map (F i)) u = Complex.exp (-(‖F i‖ ^ 2 * u ^ 2 / 2 : ℝ)) := fun i => by
      rw [hF i, charFun_gaussianReal]
      push_cast
      congr 1
      ring
    have h4 : charFun (gaussianReal 0 (‖G‖₊ ^ 2)) u = Complex.exp (-(‖G‖ ^ 2 * u ^ 2 / 2 : ℝ)) := by
      rw [charFun_gaussianReal]
      push_cast
      congr 1
      ring
    simp_rw [h3]
    rw [h4]
    have hc : Continuous fun x : ℝ => Complex.exp (-(x ^ 2 * u ^ 2 / 2 : ℝ)) := by fun_prop
    exact (hc.tendsto _).comp hl.norm
  exact tendsto_nhds_unique h1 h2

omit [IsProbabilityMeasure P] in
/-- The inner product of `L²` as an integral. -/
theorem integral_mul_Lp (F G : Lp ℝ 2 P) : ∫ ω, (⇑F * ⇑G) ω ∂P = inner ℝ F G := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply, RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

omit [IsProbabilityMeasure P] in
theorem IsCentredGaussianL2.of_hasGaussianLaw {F : Lp ℝ 2 P} (h : HasGaussianLaw F P) (h0 : ∫ ω, F ω ∂P = 0) :
    IsCentredGaussianL2 F := by
  have hv : Var[F; P] = ‖F‖ ^ 2 := by
    rw [variance_of_integral_eq_zero (Lp.aestronglyMeasurable F).aemeasurable h0, ← real_inner_self_eq_norm_sq,
      L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp [sq])
  rw [IsCentredGaussianL2, h.map_eq_gaussianReal, h0, hv]
  congr 1
  rw [Real.toNNReal_pow (norm_nonneg _), norm_toNNReal]

end gaussianL2

/-! ## A pre-Brownian motion -/

section prebrownian

variable (ι : Type*)

/-- Independent standard normal variables indexed by `ι`. -/
noncomputable def noise : Measure (ι → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (noise ι) := by unfold noise; infer_instance

variable {ι}

theorem map_noise (i : ι) : (noise ι).map (fun ω => ω i) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval (μ := fun _ : ι => gaussianReal 0 1) i

theorem memLp_noise (i : ι) : MemLp (fun ω : ι → ℝ => ω i) 2 (noise ι) := by
  have h : MemLp id 2 ((noise ι).map fun ω => ω i) := by
    rw [map_noise]; exact memLp_id_gaussianReal' 2 (by norm_num)
  exact h.comp_of_map (measurable_pi_apply i).aemeasurable

theorem integral_noise (i : ι) : ∫ ω, ω i ∂(noise ι) = 0 := by
  have := integral_map (μ := noise ι) (φ := fun ω => ω i) (measurable_pi_apply i).aemeasurable
    (f := fun x : ℝ => x) (by fun_prop)
  rw [← this, map_noise, integral_id_gaussianReal]

theorem integral_noise_sq (i : ι) : ∫ ω, ω i * ω i ∂(noise ι) = 1 := by
  have := integral_map (μ := noise ι) (φ := fun ω => ω i) (measurable_pi_apply i).aemeasurable
    (f := fun x : ℝ => x * x) (by fun_prop)
  rw [← this, map_noise]
  have hv : Var[fun x : ℝ => x; gaussianReal 0 1] = 1 := by simp
  rw [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at hv
  simpa [sq] using hv

theorem iIndep_noise : iIndepFun (fun (i : ι) (ω : ι → ℝ) => ω i) (noise ι) :=
  iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x) (by fun_prop)

/-- The coordinates as elements of `L²`. -/
noncomputable def xi (i : ι) : Lp ℝ 2 (noise ι) := (memLp_noise i).toLp _

theorem orthonormal_xi : Orthonormal ℝ (xi : ι → Lp ℝ 2 (noise ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  have e : inner ℝ (xi i) (xi j) = ∫ ω, ω i * ω j ∂(noise ι) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_noise i).coeFn_toLp, (memLp_noise j).coeFn_toLp] with ω h1 h2
    simp only [xi, h1, h2, RCLike.inner_apply, conj_trivial]
    ring
  rw [e]
  split_ifs with h
  · rw [h]; exact integral_noise_sq j
  · have hind := (iIndep_noise (ι := ι)).indepFun h
    rw [hind.integral_fun_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable, integral_noise, zero_mul]

theorem gaussian_finite_sum (s : Finset ι) (a : ι → ℝ) : IsCentredGaussianL2 (∑ i ∈ s, a i • (xi i)) := by
  have hcoe : (⇑(∑ i ∈ s, a i • (xi i)) : (ι → ℝ) → ℝ) =ᵐ[noise ι] fun ω => ∑ i : s, a i * ω i := by
    refine (Lp.coeFn_finsetSum s (fun i => a i • xi i)).trans ?_
    have h : ∀ i ∈ s, (⇑(a i • xi i) : (ι → ℝ) → ℝ) =ᵐ[noise ι] fun ω => a i * ω i := fun i _ => by
      filter_upwards [Lp.coeFn_smul (a i) (xi i), (memLp_noise i).coeFn_toLp] with ω h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]
      congr 1
    have hall : ∀ᵐ ω ∂(noise ι), ∀ i ∈ s, (a i • xi i : Lp ℝ 2 (noise ι)) ω = a i * ω i :=
      (ae_ball_iff s.countable_toSet).2 h
    filter_upwards [hall] with ω hω
    rw [Finset.sum_apply, Finset.sum_congr rfl hω, ← Finset.sum_coe_sort s fun i => a i * ω i]
  have hlaw : HasGaussianLaw (fun ω : ι → ℝ => ∑ i : s, a i * ω i) (noise ι) := by
    refine iIndepFun.hasGaussianLaw_fun_sum (X := fun (i : s) (ω : ι → ℝ) => a i * ω i) (fun i => ?_) ?_
    · have : HasLaw (fun ω : ι → ℝ => ω i) (gaussianReal 0 1) (noise ι) :=
        ⟨(measurable_pi_apply _).aemeasurable, map_noise _⟩
      simpa using (this.hasGaussianLaw).fun_smul (a i)
    · exact ((iIndep_noise (ι := ι)).precomp Subtype.val_injective).comp
        (fun (i : s) (x : ℝ) => a i * x) (fun i => measurable_const_mul _)
  refine IsCentredGaussianL2.of_hasGaussianLaw (hlaw.congr hcoe.symm) ?_
  have hi : ∀ i : s, Integrable (fun ω : ι → ℝ => a i * ω i) (noise ι) := fun i =>
    ((memLp_noise (i : ι)).integrable (by norm_num)).const_mul _
  rw [integral_congr_ae hcoe, integral_finsetSum _ fun i _ => hi i]
  simp [integral_const_mul, integral_noise]

/-- An isometry of a Hilbert space into centred Gaussian variables. -/
theorem exists_isonormal (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ∃ (ι : Type) (J : H →ₗᵢ[ℝ] Lp ℝ 2 (noise ι)), ∀ f, IsCentredGaussianL2 (J f) := by
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℝ H
  refine ⟨w, ((orthonormal_xi (ι := w)).orthogonalFamily.linearIsometry).comp e.repr.toLinearIsometry, fun f => ?_⟩
  have h := (orthonormal_xi (ι := w)).orthogonalFamily.hasSum_linearIsometry (e.repr f)
  refine IsCentredGaussianL2.of_tendsto (fun s => ?_) h
  simpa using gaussian_finite_sum s fun i => e.repr f i

/-- The indicator of `(0, t]` in `L²(ℝ)`. -/
noncomputable def ind (t : ℝ≥0) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Ioc (a := (0:ℝ)) (b := (t : ℝ))) (by simp) (1:ℝ)

theorem inner_ind {s t : ℝ≥0} (h : s ≤ t) : inner ℝ (ind s) (ind t) = (s : ℝ) := by
  rw [ind, ind, L2.inner_indicatorConstLp_one_indicatorConstLp_one (hμs := by simp) (hμt := by simp),
    Set.Ioc_inter_Ioc, max_self,
    min_eq_left (NNReal.coe_le_coe.2 h), measureReal_def, Real.volume_Ioc, sub_zero]
  simp

/-- The finite-dimensional laws of `t ↦ J (ind t)` are Gaussian. -/
theorem hasGaussianLaw_restrict {J : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 (noise ι)}
    (hJ : ∀ f, IsCentredGaussianL2 (J f)) (I : Finset ℝ≥0) :
    HasGaussianLaw (fun ω => I.restrict (fun t => J (ind t) ω)) (noise ι) := by
  have hm : AEMeasurable (fun ω => I.restrict (fun t => J (ind t) ω)) (noise ι) :=
    AEMeasurable.of_eval fun i => (Lp.aestronglyMeasurable _).aemeasurable
  have hgauss : IsGaussian ((noise ι).map fun ω => I.restrict (fun t => J (ind t) ω)) := by
    refine isGaussian_of_map_eq_gaussianReal fun L => ?_
    set g : Lp ℝ 2 (volume : Measure ℝ) := ∑ i : I, L (Pi.single i 1) • ind i with hg
    have hL : (fun ω => L (I.restrict fun t => J (ind t) ω)) =ᵐ[noise ι] J g := by
      rw [hg, map_sum]
      refine EventuallyEq.symm ((Lp.coeFn_finsetSum _ _).trans ?_)
      have hall : ∀ᵐ ω ∂(noise ι), ∀ i : I,
          (J (L (Pi.single i 1) • ind i)) ω = L (Pi.single i 1) * J (ind i) ω := by
        rw [ae_all_iff]
        intro i
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul (L (Pi.single i 1)) (J (ind i))] with ω h
        rw [h, Pi.smul_apply, smul_eq_mul]
      filter_upwards [hall] with ω hω
      rw [Finset.sum_apply, Finset.sum_congr rfl fun i _ => hω i]
      conv_rhs => rw [← Finset.univ_sum_single (I.restrict fun t => J (ind t) ω)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (Pi.single i (I.restrict (fun t => J (ind t) ω) i) : I → ℝ) =
          (J (ind i) ω) • Pi.single i (1:ℝ) := by
        ext j
        by_cases h : j = i
        · subst h; simp [Finset.restrict]
        · simp [h]
      rw [h1, map_smul, smul_eq_mul, mul_comm]
    refine ⟨0, ‖J g‖₊ ^ 2, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hm, ← hJ g]
    exact Measure.map_congr hL
  exact IsGaussian.hasGaussianLaw hm

/-- A pre-Brownian motion exists (Mathlib's `IsPreBrownianReal`). -/
theorem exists_preBrownian : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
    IsPreBrownianReal X P := by
  obtain ⟨ι, J, hJ⟩ := exists_isonormal (Lp ℝ 2 (volume : Measure ℝ))
  refine ⟨ι → ℝ, inferInstance, noise ι, fun t => J (ind t), ?_⟩
  have hmean : ∀ g, ∫ ω, J g ω ∂(noise ι) = 0 := fun g => by
    have := integral_map (μ := noise ι) (φ := J g) (Lp.aestronglyMeasurable _).aemeasurable (f := fun x : ℝ => x)
      (by fun_prop)
    rw [← this, hJ g, integral_id_gaussianReal]
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ⟨hasGaussianLaw_restrict hJ⟩ (fun t => hmean _)
    fun s t hst => ?_
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), hmean, hmean, zero_mul, sub_zero, integral_mul_Lp,
    J.inner_map_map, inner_ind hst]

end prebrownian

end Paper1Revision94D
