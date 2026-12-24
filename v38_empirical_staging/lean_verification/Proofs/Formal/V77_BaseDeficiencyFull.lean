import Proofs.Formal.V77_BaseDeficiency

/-!
# Full Fisher–Neyman sufficiency closure for `S-thm:base_deficiency`

Closes the Fisher–Neyman sufficiency gap left open in `V77_BaseDeficiency.lean` for
Theorem `thm:base_deficiency` (`elevated_adaptive_ai/tex/Paper1_Elevated_Adaptive_AI_Online_Supplement.tex`,
lines 3574–3703), using namespace `V77BaseDeficiencyFull`.

## Public declarations

### Section 1: Total variation distance properties and deficiency congruence
* `tvDist_comm` — symmetry of total variation distance.
* `tvDist_triangle` — triangle inequality for total variation distance.
* `tvDist_bind_le` — data-processing inequality `tvDist (P.bind T) (Q.bind T) ≤ tvDist P Q`.
* `deficiency_triangle` — triangle inequality for Le Cam deficiency.
* `deficiency_congr_left` — zero-deficiency mutual equivalence preserves deficiency in the first argument.
* `deficiency_congr_right` — zero-deficiency mutual equivalence preserves deficiency in the second argument.

### Section 2: Raw `M`-dimensional Gaussian reading experiment and least-squares geometry
* `rawGaussExp` — `N(B z + c₀, (s²/n) I_M)` on `EuclideanSpace ℝ (Fin M)`.
* `charFun_rawGaussExp` — characteristic function of `rawGaussExp`.
* `gramMap`, `gramEquiv` — invertible symmetric positive-definite Gram operator `Bᵀ B`.
* `leftInvMap` — least-squares left-inverse `(Bᵀ B)⁻¹ Bᵀ`.
* `orthProjMap` — orthogonal projection `I_M - B (Bᵀ B)⁻¹ Bᵀ` onto `(range B)ᗮ`.
* `exists_sufficient_equiv` — constructs `L_U : ℝ^U ≃L[ℝ] ℝ^U` with `L_U L_Uᵀ = s² (Bᵀ B)⁻¹`
  and the exact covariance splitting `s² I_M = (B L_U)(B L_U)ᵀ + (s Q_orth)(s Q_orth)ᵀ`.

### Section 3: Fisher–Neyman Markov kernels (`rawGaussExp ↔ gaussExp`)
* `projKernel` — deterministic least-squares projection `y ↦ (Bᵀ B)⁻¹ Bᵀ (y - c₀)`.
* `rawGaussExp_bind_projKernel` — pushes `rawGaussExp s B c₀ n z` forward to `gaussExp L_U n z`.
* `liftKernel` — randomized kernel adding independent orthogonal Gaussian noise in `(range B)ᗮ`.
* `gaussExp_bind_liftKernel` — pushes `gaussExp L_U n z` forward to `rawGaussExp s B c₀ n z`.
* `deficiency_raw_to_gauss_eq_zero`, `deficiency_gauss_to_raw_eq_zero` — exact mutual zero deficiency.

### Section 4: `n`-sample raw observation experiment (`rawSampleExp ↔ rawGaussExp ↔ gaussExp`)
* `rawSampleExp` — i.i.d. `n`-sample raw Gaussian readings on `Fin n → EuclideanSpace ℝ (Fin M)`.
* `sampleMeanKernel` — deterministic sample mean `(Y₁, …, Yₙ) ↦ n⁻¹ ∑ Yₖ`.
* `sampleLiftKernel` — randomized zero-sum orthogonal Gaussian lift
  `Ȳ ↦ (Ȳ + s(W₁ - W̄), …, Ȳ + s(Wₙ - W̄))` with `Wₖ` i.i.d. `N(0, I_M)`.
* `rawSampleExp_bind_sampleMeanKernel` — exact pushforward for `n ≥ 1`.
* `rawGaussExp_bind_sampleLiftKernel` — exact pushforward for `n ≥ 1`.
* `deficiency_sample_to_raw_eq_zero`, `deficiency_raw_to_sample_eq_zero` — exact mutual zero deficiency.
* `deficiency_sample_to_gauss_eq_zero`, `deficiency_gauss_to_sample_eq_zero` — composed exact mutual zero deficiency.

### Section 5: Resolved witness affine representation and full theorem
* `resolvedWitness_exists_injective_affine` — constructs an injective continuous linear map
  `B : ℝ^U →L[ℝ] ℝ^U` and offset `c₀ : ℝ^U` matching the witness mean readings
  `k ↦ meanReading z (θ (W.idx k))` on `Z` (using `resolved_mean_affine_eq` and `resolved_size_from_mean`).
* `base_deficiency_raw_mean_full` — full parts (i) and (ii) directly on the raw `M`-dimensional
  mean reading experiments `rawGaussExp`.
* `base_deficiency_raw_full` — full parts (i) and (ii) directly on the raw `n`-sample
  `M`-dimensional observation experiments `rawSampleExp`.

## Differences from print
1. The raw mean vector is parameterized as an injective affine map `z ↦ B z + c₀` from
   `EuclideanSpace ℝ (Fin U)` to `EuclideanSpace ℝ (Fin M)` (for fine and coarse bases
   respectively, with `s_f, s_c > 0`), and `resolvedWitness_exists_injective_affine` shows
   that a `ResolvedWitness` constructs such an injective affine map on the `U` witness
   coordinates `k ↦ W.idx k` (the witness alone does not constrain non-witness coordinates
   of `θ` to be affine on `Z`).
2. As in `V77_BaseDeficiency.lean`, `F` is assumed `IsCompact F ∧ (interior F).Nonempty`
   in `EuclideanSpace ℝ (Fin Uf)`, `A` is any surjective continuous linear map with
   `0 < Uc < Uf`, and part (ii) holds for every `n ≥ 1`.
3. Note on `s = 0`: we assume `0 < s_f` and `0 < s_c` (positive observation noise standard
   deviation), ensuring `L_f = L_U(s_f, B_f)` and `L_c = L_U(s_c, B_c)` are invertible
   (`≃L[ℝ]`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

noncomputable section

namespace V77BaseDeficiencyFull

open V77BaseDeficiency

/-! ## Section 1: Total variation distance properties and deficiency congruence -/

section TVAndCongr

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

lemma tvDist_comm (P Q : Measure β) : tvDist P Q = tvDist Q P := by
  unfold tvDist
  congr 1; ext r; simp [abs_sub_comm]

lemma tvDist_triangle (P Q R : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    tvDist P R ≤ tvDist P Q + tvDist Q R := by
  unfold tvDist
  have hne : {r : ℝ | ∃ E : Set β, MeasurableSet E ∧ r = |P.real E - R.real E|}.Nonempty :=
    ⟨0, ∅, MeasurableSet.empty, by simp⟩
  have hbddPQ : BddAbove {r : ℝ | ∃ E : Set β, MeasurableSet E ∧ r = |P.real E - Q.real E|} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨E, _, rfl⟩
    have hP1 : P.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq (by simp)
    have hQ1 : Q.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq (by simp)
    rw [abs_le]; constructor <;> linarith [measureReal_nonneg (μ := P) (s := E), measureReal_nonneg (μ := Q) (s := E)]
  have hbddQR : BddAbove {r : ℝ | ∃ E : Set β, MeasurableSet E ∧ r = |Q.real E - R.real E|} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨E, _, rfl⟩
    have hQ1 : Q.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq (by simp)
    have hR1 : R.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq (by simp)
    rw [abs_le]; constructor <;> linarith [measureReal_nonneg (μ := Q) (s := E), measureReal_nonneg (μ := R) (s := E)]
  refine csSup_le hne ?_
  rintro _ ⟨E, hE, rfl⟩
  calc |P.real E - R.real E|
      ≤ |P.real E - Q.real E| + |Q.real E - R.real E| := abs_sub_le _ _ _
    _ ≤ sSup {r | ∃ E, MeasurableSet E ∧ r = |P.real E - Q.real E|} +
        sSup {r | ∃ E, MeasurableSet E ∧ r = |Q.real E - R.real E|} :=
        add_le_add (le_csSup hbddPQ ⟨E, hE, rfl⟩) (le_csSup hbddQR ⟨E, hE, rfl⟩)

/-- Helper: layer-cake identity for a measurable function `f : α → ℝ≥0∞` valued in `[0, 1]`. -/
private lemma lintegral_eq_lintegral_superlevel (P : Measure α) [SigmaFinite P]
    {f : α → ℝ≥0∞} (hf : Measurable f) (hf1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, f x ∂P = ∫⁻ t in Ioc (0 : ℝ) 1, P {x | ENNReal.ofReal t ≤ f x} ∂volume := by
  let S : Set (ℝ × α) := {p | ENNReal.ofReal p.1 ≤ f p.2}
  have hS : MeasurableSet S := measurableSet_le (ENNReal.measurable_ofReal.comp measurable_fst) (hf.comp measurable_snd)
  have hswap := lintegral_lintegral_swap
    (μ := volume.restrict (Ioc (0 : ℝ) 1)) (ν := P)
    (f := fun t x => S.indicator (fun _ => (1 : ℝ≥0∞)) (t, x))
    (measurable_const.indicator hS).aemeasurable
  calc ∫⁻ x, f x ∂P
      = ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 1, S.indicator (fun _ => (1 : ℝ≥0∞)) (t, x) ∂volume ∂P := by
          refine lintegral_congr fun x => ?_
          have hslice : (fun t : ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (t, x)) =
              (Iic (f x).toReal).indicator (fun _ => (1 : ℝ≥0∞)) := by
            ext t
            have hfx_ne : f x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hf1 x)
            by_cases ht : t ≤ (f x).toReal
            · have hm : (t, x) ∈ S := by
                show ENNReal.ofReal t ≤ f x
                rw [← ENNReal.ofReal_toReal hfx_ne]
                exact ENNReal.ofReal_le_ofReal ht
              simp [Set.indicator, hm, ht]
            · have hm : (t, x) ∉ S := by
                show ¬ ENNReal.ofReal t ≤ f x
                rw [← ENNReal.ofReal_toReal hfx_ne]
                intro h
                apply ht
                by_cases ht0 : 0 ≤ t
                · exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h
                · linarith [ENNReal.toReal_nonneg (a := f x)]
              simp [Set.indicator, hm, ht]
          rw [hslice, lintegral_indicator measurableSet_Iic, setLIntegral_const, one_mul,
              Measure.restrict_apply measurableSet_Iic]
          have hfx_le : (f x).toReal ≤ 1 := by
            have := ENNReal.toReal_mono ENNReal.one_ne_top (hf1 x)
            simpa using this
          have hI : Iic (f x).toReal ∩ Ioc (0 : ℝ) 1 = Ioc 0 (f x).toReal := by
            ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
            exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hfx_le⟩⟩
          rw [hI, Real.volume_Ioc, sub_zero,
              ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hf1 x))]
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) (t, x) ∂P ∂volume :=
          hswap.symm
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, P {x | ENNReal.ofReal t ≤ f x} ∂volume := by
          refine lintegral_congr fun t => ?_
          have hm : MeasurableSet {x | ENNReal.ofReal t ≤ f x} :=
            measurableSet_le measurable_const hf
          rw [← lintegral_indicator_one hm]
          rfl

/-- Data-processing inequality for total variation distance under any Markov kernel. -/
theorem tvDist_bind_le (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (T : Kernel α β) [IsMarkovKernel T] :
    tvDist (P.bind T) (Q.bind T) ≤ tvDist P Q := by
  have hbddPQ : BddAbove {r : ℝ | ∃ E : Set α, MeasurableSet E ∧ r = |P.real E - Q.real E|} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨E, _, rfl⟩
    have hP1 : P.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq (by simp)
    have hQ1 : Q.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq (by simp)
    rw [abs_le]; constructor <;> linarith [measureReal_nonneg (μ := P) (s := E), measureReal_nonneg (μ := Q) (s := E)]
  have hdiff_le : ∀ (A B : Measure α) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
      {E : Set β} (hE : MeasurableSet E),
      (A.bind T).real E - (B.bind T).real E ≤ tvDist A B := by
    intro A B _ _ E hE
    let f : α → ℝ≥0∞ := fun x => T x E
    have hf : Measurable f := (Measure.measurable_coe hE).comp T.measurable
    have hf1 : ∀ x, f x ≤ 1 := fun x => (measure_mono (subset_univ E)).trans_eq (by simp)
    have hA_eq : (A.bind T).real E = ∫ t in Ioc (0 : ℝ) 1, A.real {x | ENNReal.ofReal t ≤ f x} ∂volume := by
      rw [measureReal_def, Measure.bind_apply hE T.measurable.aemeasurable,
          lintegral_eq_lintegral_superlevel A hf hf1]
      have hmeas_g : Measurable (fun t : ℝ => A {x | ENNReal.ofReal t ≤ f x}) := by
        have hS : MeasurableSet {p : ℝ × α | ENNReal.ofReal p.1 ≤ f p.2} :=
          measurableSet_le (ENNReal.measurable_ofReal.comp measurable_fst) (hf.comp measurable_snd)
        have h1 : ∀ t : ℝ, A {x | ENNReal.ofReal t ≤ f x} =
            ∫⁻ x, {p : ℝ × α | ENNReal.ofReal p.1 ≤ f p.2}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x) ∂A := by
          intro t
          rw [← lintegral_indicator_one (measurableSet_le measurable_const hf)]
          rfl
        simp_rw [h1]
        exact Measurable.lintegral_prod_right' (measurable_const.indicator hS)
      rw [← integral_toReal hmeas_g.aemeasurable (Eventually.of_forall fun _ => measure_lt_top _ _)]
      rfl
    have hB_eq : (B.bind T).real E = ∫ t in Ioc (0 : ℝ) 1, B.real {x | ENNReal.ofReal t ≤ f x} ∂volume := by
      rw [measureReal_def, Measure.bind_apply hE T.measurable.aemeasurable,
          lintegral_eq_lintegral_superlevel B hf hf1]
      have hmeas_g : Measurable (fun t : ℝ => B {x | ENNReal.ofReal t ≤ f x}) := by
        have hS : MeasurableSet {p : ℝ × α | ENNReal.ofReal p.1 ≤ f p.2} :=
          measurableSet_le (ENNReal.measurable_ofReal.comp measurable_fst) (hf.comp measurable_snd)
        have h1 : ∀ t : ℝ, B {x | ENNReal.ofReal t ≤ f x} =
            ∫⁻ x, {p : ℝ × α | ENNReal.ofReal p.1 ≤ f p.2}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x) ∂B := by
          intro t
          rw [← lintegral_indicator_one (measurableSet_le measurable_const hf)]
          rfl
        simp_rw [h1]
        exact Measurable.lintegral_prod_right' (measurable_const.indicator hS)
      rw [← integral_toReal hmeas_g.aemeasurable (Eventually.of_forall fun _ => measure_lt_top _ _)]
      rfl
    have hint_A : IntegrableOn (fun t : ℝ => A.real {x | ENNReal.ofReal t ≤ f x}) (Ioc 0 1) volume := by
      have hmeas_g : Measurable (fun t : ℝ => A.real {x | ENNReal.ofReal t ≤ f x}) := by
        have hS : MeasurableSet {p : ℝ × α | ENNReal.ofReal p.1 ≤ f p.2} :=
          measurableSet_le (ENNReal.measurable_ofReal.comp measurable_fst) (hf.comp measurable_snd)
        have h1 : ∀ t : ℝ, A {x | ENNReal.ofReal t ≤ f x} =
            ∫⁻ x, {p : ℝ × α | ENNReal.ofReal p.1 ≤ f p.2}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x) ∂A := by
          intro t; rw [← lintegral_indicator_one (measurableSet_le measurable_const hf)]; rfl
        exact (by simp_rw [h1]; exact Measurable.lintegral_prod_right' (measurable_const.indicator hS) :
          Measurable (fun t : ℝ => A {x | ENNReal.ofReal t ≤ f x})).ennreal_toReal
      refine IntegrableOn.of_bound (by simp) hmeas_g.aestronglyMeasurable 1 (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans_eq (by simp)
    have hint_B : IntegrableOn (fun t : ℝ => B.real {x | ENNReal.ofReal t ≤ f x}) (Ioc 0 1) volume := by
      have hmeas_g : Measurable (fun t : ℝ => B.real {x | ENNReal.ofReal t ≤ f x}) := by
        have hS : MeasurableSet {p : ℝ × α | ENNReal.ofReal p.1 ≤ f p.2} :=
          measurableSet_le (ENNReal.measurable_ofReal.comp measurable_fst) (hf.comp measurable_snd)
        have h1 : ∀ t : ℝ, B {x | ENNReal.ofReal t ≤ f x} =
            ∫⁻ x, {p : ℝ × α | ENNReal.ofReal p.1 ≤ f p.2}.indicator (fun _ => (1 : ℝ≥0∞)) (t, x) ∂B := by
          intro t; rw [← lintegral_indicator_one (measurableSet_le measurable_const hf)]; rfl
        exact (by simp_rw [h1]; exact Measurable.lintegral_prod_right' (measurable_const.indicator hS) :
          Measurable (fun t : ℝ => B {x | ENNReal.ofReal t ≤ f x})).ennreal_toReal
      refine IntegrableOn.of_bound (by simp) hmeas_g.aestronglyMeasurable 1 (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans_eq (by simp)
    have hbddAB : BddAbove {r : ℝ | ∃ S : Set α, MeasurableSet S ∧ r = |A.real S - B.real S|} := by
      refine ⟨1, ?_⟩
      rintro _ ⟨S, _, rfl⟩
      have hA1 : A.real S ≤ 1 := (measureReal_mono (subset_univ S)).trans_eq (by simp)
      have hB1 : B.real S ≤ 1 := (measureReal_mono (subset_univ S)).trans_eq (by simp)
      rw [abs_le]; constructor <;> linarith [measureReal_nonneg (μ := A) (s := S), measureReal_nonneg (μ := B) (s := S)]
    rw [hA_eq, hB_eq, ← integral_sub hint_A hint_B]
    calc ∫ t in Ioc (0 : ℝ) 1, (A.real {x | ENNReal.ofReal t ≤ f x} - B.real {x | ENNReal.ofReal t ≤ f x}) ∂volume
        ≤ ∫ _t in Ioc (0 : ℝ) 1, tvDist A B ∂volume := by
            refine setIntegral_mono (hint_A.sub hint_B) (integrableOn_const (by simp)) fun t => ?_
            calc A.real {x | ENNReal.ofReal t ≤ f x} - B.real {x | ENNReal.ofReal t ≤ f x}
                ≤ |A.real {x | ENNReal.ofReal t ≤ f x} - B.real {x | ENNReal.ofReal t ≤ f x}| := le_abs_self _
              _ ≤ tvDist A B := le_csSup hbddAB ⟨_, measurableSet_le measurable_const hf, rfl⟩
      _ = tvDist A B := by simp
  unfold tvDist
  refine csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ ?_
  rintro _ ⟨E, hE, rfl⟩
  refine abs_sub_le_iff.mpr ⟨hdiff_le P Q hE, ?_⟩
  have h := hdiff_le Q P hE
  rwa [tvDist_comm] at h

/-- Triangle inequality for Le Cam deficiency. -/
theorem deficiency_triangle {Θ : Type*} [Nonempty β] [Nonempty γ]
    (E₁ : Θ → Measure α) (E₂ : Θ → Measure β) (E₃ : Θ → Measure γ)
    (F : Set Θ) (hF : F.Nonempty)
    [∀ f, IsProbabilityMeasure (E₁ f)]
    [∀ f, IsProbabilityMeasure (E₂ f)]
    [∀ f, IsProbabilityMeasure (E₃ f)] :
    deficiency E₁ E₃ F ≤ deficiency E₁ E₂ F + deficiency E₂ E₃ F := by
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (deficiency E₁ E₃ F - (deficiency E₁ E₂ F + deficiency E₂ E₃ F)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hne12 : {r : ℝ | ∃ T : Kernel α β, IsMarkovKernel T ∧
      r = sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E₁ f).bind T) (E₂ f)}}.Nonempty :=
    ⟨_, Kernel.const α (Measure.dirac (Classical.arbitrary β)), inferInstance, rfl⟩
  have hne23 : {r : ℝ | ∃ T : Kernel β γ, IsMarkovKernel T ∧
      r = sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E₂ f).bind T) (E₃ f)}}.Nonempty :=
    ⟨_, Kernel.const β (Measure.dirac (Classical.arbitrary γ)), inferInstance, rfl⟩
  rcases Real.lt_sInf_add_pos hne12 hε with ⟨r₁, ⟨T₁, hT₁, rfl⟩, hr₁⟩
  rcases Real.lt_sInf_add_pos hne23 hε with ⟨r₂, ⟨T₂, hT₂, rfl⟩, hr₂⟩
  have : IsMarkovKernel T₁ := hT₁
  have : IsMarkovKernel T₂ := hT₂
  let T : Kernel α γ := T₂.comp T₁
  have : IsMarkovKernel T := inferInstance
  have hbdd12 : BddAbove {t : ℝ | ∃ f ∈ F, t = tvDist ((E₁ f).bind T₁) (E₂ f)} :=
    ⟨1, by rintro _ ⟨f, _, rfl⟩; exact tvDist_le_one _ _⟩
  have hbdd23 : BddAbove {t : ℝ | ∃ f ∈ F, t = tvDist ((E₂ f).bind T₂) (E₃ f)} :=
    ⟨1, by rintro _ ⟨f, _, rfl⟩; exact tvDist_le_one _ _⟩
  have hsup_le : sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E₁ f).bind T) (E₃ f)} ≤
      sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E₁ f).bind T₁) (E₂ f)} +
      sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E₂ f).bind T₂) (E₃ f)} := by
    rcases hF with ⟨f₀, hf₀⟩
    refine csSup_le ⟨_, f₀, hf₀, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    have hcomp : (E₁ f).bind (T₂.comp T₁) = ((E₁ f).bind T₁).bind T₂ := by
      ext s hs
      rw [Measure.bind_apply hs (T₂.comp T₁).measurable.aemeasurable,
          Measure.bind_apply hs T₂.measurable.aemeasurable]
      have hlb := Measure.lintegral_bind (m := E₁ f) (μ := ⇑T₁) (f := fun b => T₂ b s)
        T₁.measurable.aemeasurable ((Measure.measurable_coe hs).comp T₂.measurable).aemeasurable
      rw [hlb]
      refine lintegral_congr fun a => ?_
      rw [Kernel.comp_apply' T₂ T₁ a hs]
    rw [show (E₁ f).bind T = (E₁ f).bind (T₂.comp T₁) from rfl, hcomp]
    have htri := tvDist_triangle (((E₁ f).bind T₁).bind T₂) ((E₂ f).bind T₂) (E₃ f)
    have hdp := tvDist_bind_le ((E₁ f).bind T₁) (E₂ f) T₂
    have h1 := le_csSup hbdd12 ⟨f, hf, rfl⟩
    have h2 := le_csSup hbdd23 ⟨f, hf, rfl⟩
    linarith
  have hbdd13 : BddBelow {r : ℝ | ∃ T' : Kernel α γ, IsMarkovKernel T' ∧
      r = sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E₁ f).bind T') (E₃ f)}} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨T', hT', rfl⟩
    have : IsMarkovKernel T' := hT'
    rcases hF with ⟨f₀, hf₀⟩
    have hbdd : BddAbove {t : ℝ | ∃ f ∈ F, t = tvDist ((E₁ f).bind T') (E₃ f)} :=
      ⟨1, by rintro _ ⟨f, _, rfl⟩; exact tvDist_le_one _ _⟩
    exact le_csSup_of_le hbdd ⟨f₀, hf₀, rfl⟩ (tvDist_nonneg _ _)
  have h13 : deficiency E₁ E₃ F ≤
      sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E₁ f).bind T₁) (E₂ f)} +
      sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E₂ f).bind T₂) (E₃ f)} :=
    csInf_le_of_le hbdd13 ⟨T, inferInstance, rfl⟩ hsup_le
  have hr1' : sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E₁ f).bind T₁) (E₂ f)} < deficiency E₁ E₂ F + ε := hr₁
  have hr2' : sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E₂ f).bind T₂) (E₃ f)} < deficiency E₂ E₃ F + ε := hr₂
  dsimp [ε] at hr1' hr2'
  linarith

/-- Zero-deficiency mutual equivalence preserves deficiency in the first argument. -/
theorem deficiency_congr_left {Θ : Type*} [Nonempty α] [Nonempty β] [Nonempty γ]
    (E₁ : Θ → Measure α) (E₁' : Θ → Measure β) (E₂ : Θ → Measure γ)
    (F : Set Θ) (hF : F.Nonempty)
    [∀ f, IsProbabilityMeasure (E₁ f)]
    [∀ f, IsProbabilityMeasure (E₁' f)]
    [∀ f, IsProbabilityMeasure (E₂ f)]
    (h12 : deficiency E₁ E₁' F = 0)
    (h21 : deficiency E₁' E₁ F = 0) :
    deficiency E₁ E₂ F = deficiency E₁' E₂ F := by
  apply le_antisymm
  · have := deficiency_triangle E₁ E₁' E₂ F hF; linarith
  · have := deficiency_triangle E₁' E₁ E₂ F hF; linarith

/-- Zero-deficiency mutual equivalence preserves deficiency in the second argument. -/
theorem deficiency_congr_right {Θ : Type*} [Nonempty β] [Nonempty γ]
    (E₁ : Θ → Measure α) (E₂ : Θ → Measure β) (E₂' : Θ → Measure γ)
    (F : Set Θ) (hF : F.Nonempty)
    [∀ f, IsProbabilityMeasure (E₁ f)]
    [∀ f, IsProbabilityMeasure (E₂ f)]
    [∀ f, IsProbabilityMeasure (E₂' f)]
    (h12 : deficiency E₂ E₂' F = 0)
    (h21 : deficiency E₂' E₂ F = 0) :
    deficiency E₁ E₂ F = deficiency E₁ E₂' F := by
  apply le_antisymm
  · have := deficiency_triangle E₁ E₂' E₂ F hF; linarith
  · have := deficiency_triangle E₁ E₂ E₂' F hF; linarith

end TVAndCongr

/-! ## Section 2: Raw `M`-dimensional Gaussian reading experiment and least-squares geometry -/

section RawGaussGeometry

/-- Raw `M`-dimensional Gaussian reading experiment `N(B z + c₀, (s²/n) I_M)` on
`EuclideanSpace ℝ (Fin M)`. -/
def rawGaussExp {U M : ℕ} (s : ℝ)
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (c₀ : EuclideanSpace ℝ (Fin M)) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin U)) : Measure (EuclideanSpace ℝ (Fin M)) :=
  (stdGauss M).map fun w => B z + c₀ + (√(n : ℝ))⁻¹ • (s • w)

instance instIsProbabilityMeasureRawGaussExp {U M : ℕ} (s : ℝ)
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (c₀ : EuclideanSpace ℝ (Fin M)) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin U)) :
    IsProbabilityMeasure (rawGaussExp s B c₀ n z) := by
  constructor
  unfold rawGaussExp
  have hm : Measurable (fun w : EuclideanSpace ℝ (Fin M) => B z + c₀ + (√(n : ℝ))⁻¹ • (s • w)) := by
    fun_prop
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]

lemma rawGaussExp_eq_gaussExp {U M : ℕ} (s : ℝ)
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (c₀ : EuclideanSpace ℝ (Fin M)) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin U)) :
    rawGaussExp s B c₀ n z = gaussExp (s • ContinuousLinearMap.id ℝ _) n (B z + c₀) := by
  rfl

/-- Characteristic function of `rawGaussExp s B c₀ n z`. -/
lemma charFun_rawGaussExp {U M : ℕ} (s : ℝ)
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (c₀ : EuclideanSpace ℝ (Fin M)) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin U)) (t : EuclideanSpace ℝ (Fin M)) :
    charFun (rawGaussExp s B c₀ n z) t =
      Complex.exp (↑⟪t, B z + c₀⟫ * Complex.I - (n : ℝ)⁻¹ * ↑(s ^ 2 * ‖t‖ ^ 2) / 2) := by
  rw [rawGaussExp_eq_gaussExp, charFun_gaussExp]
  congr 1
  have hadj : (s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M))).adjoint t = s • t := by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [inner_smul_left, inner_smul_right]
  rw [hadj, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- Gram operator `Bᵀ B : ℝ^U →L[ℝ] ℝ^U`. -/
def gramMap {U M : ℕ} (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin U) :=
  B.adjoint.comp B

lemma gramMap_adjoint {U M : ℕ} (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M)) :
    (gramMap B).adjoint = gramMap B := by
  unfold gramMap
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

lemma gramMap_inner_self {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (v : EuclideanSpace ℝ (Fin U)) :
    ⟪gramMap B v, v⟫ = ‖B v‖ ^ 2 := by
  change ⟪B.adjoint (B v), v⟫ = ‖B v‖ ^ 2
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

lemma gramMap_injective {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) :
    Function.Injective (gramMap B) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 : ‖B v‖ ^ 2 = 0 := by
    rw [← gramMap_inner_self B v, hv, inner_zero_left]
  have hBv : B v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (B v)])
  exact hB (by simpa using hBv)

/-- Invertible Gram operator `(Bᵀ B) : ℝ^U ≃L[ℝ] ℝ^U` for injective `B`. -/
def gramEquiv {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) :
    EuclideanSpace ℝ (Fin U) ≃L[ℝ] EuclideanSpace ℝ (Fin U) :=
  let hinj := gramMap_injective B hB
  (LinearEquiv.ofBijective (gramMap B).toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩).toContinuousLinearEquiv

lemma gramEquiv_symm_adjoint {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) :
    (gramEquiv B hB).symm.toContinuousLinearMap.adjoint =
      (gramEquiv B hB).symm.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  let u := (gramEquiv B hB).symm y
  let v := (gramEquiv B hB).symm x
  have hu : gramMap B u = y := (gramEquiv B hB).apply_symm_apply y
  have hv : gramMap B v = x := (gramEquiv B hB).apply_symm_apply x
  change ⟪u, x⟫ = ⟪y, v⟫
  rw [← hu, ← hv]
  have := ContinuousLinearMap.adjoint_inner_right (gramMap B) u v
  rw [gramMap_adjoint] at this
  exact this

/-- Least-squares left-inverse `(Bᵀ B)⁻¹ Bᵀ : ℝ^M →L[ℝ] ℝ^U`. -/
def leftInvMap {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin U) :=
  (gramEquiv B hB).symm.toContinuousLinearMap.comp B.adjoint

lemma leftInvMap_comp_B {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) :
    (leftInvMap B hB).comp B = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro v
  change (gramEquiv B hB).symm (gramMap B v) = v
  exact (gramEquiv B hB).symm_apply_apply v

lemma leftInvMap_adjoint {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) :
    (leftInvMap B hB).adjoint = B.comp (gramEquiv B hB).symm.toContinuousLinearMap := by
  unfold leftInvMap
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      gramEquiv_symm_adjoint]

lemma leftInvMap_adjoint_norm_sq {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) (ξ : EuclideanSpace ℝ (Fin U)) :
    ‖(leftInvMap B hB).adjoint ξ‖ ^ 2 = ⟪ξ, (gramEquiv B hB).symm ξ⟫ := by
  rw [leftInvMap_adjoint, ContinuousLinearMap.comp_apply, ← real_inner_self_eq_norm_sq]
  have h1 : ⟪B ((gramEquiv B hB).symm.toContinuousLinearMap ξ),
      B ((gramEquiv B hB).symm.toContinuousLinearMap ξ)⟫ =
      ⟪gramMap B ((gramEquiv B hB).symm ξ), (gramEquiv B hB).symm ξ⟫ := by
    rw [gramMap_inner_self, real_inner_self_eq_norm_sq]; rfl
  rw [h1]
  have h2 : gramMap B ((gramEquiv B hB).symm ξ) = ξ := (gramEquiv B hB).apply_symm_apply ξ
  rw [h2]

/-- Orthogonal projection `I_M - B (Bᵀ B)⁻¹ Bᵀ : ℝ^M →L[ℝ] ℝ^M` onto `(range B)ᗮ`. -/
def orthProjMap {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  ContinuousLinearMap.id ℝ _ - B.comp (leftInvMap B hB)

lemma orthProjMap_adjoint {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) :
    (orthProjMap B hB).adjoint = orthProjMap B hB := by
  unfold orthProjMap
  rw [map_sub, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_comp,
      leftInvMap_adjoint, ContinuousLinearMap.comp_assoc]
  rfl

lemma orthProjMap_idem {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) :
    (orthProjMap B hB).comp (orthProjMap B hB) = orthProjMap B hB := by
  apply ContinuousLinearMap.ext
  intro y
  change (orthProjMap B hB) (y - B (leftInvMap B hB y)) = orthProjMap B hB y
  rw [map_sub]
  have h0 : orthProjMap B hB (B (leftInvMap B hB y)) = 0 := by
    change B (leftInvMap B hB y) - B ((leftInvMap B hB).comp B (leftInvMap B hB y)) = 0
    rw [leftInvMap_comp_B]; simp
  rw [h0, sub_zero]

lemma pythagorean_proj_norm_sq {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) (t : EuclideanSpace ℝ (Fin M)) :
    ‖t‖ ^ 2 = ‖(leftInvMap B hB).adjoint (B.adjoint t)‖ ^ 2 + ‖(orthProjMap B hB).adjoint t‖ ^ 2 := by
  let p := B (leftInvMap B hB t)
  let q := orthProjMap B hB t
  have hp_eq : p = (leftInvMap B hB).adjoint (B.adjoint t) := by
    rw [leftInvMap_adjoint]; rfl
  have hq_eq : q = (orthProjMap B hB).adjoint t := by rw [orthProjMap_adjoint]
  have ht_eq : t = p + q := by
    simp only [p, q, orthProjMap, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply]
    abel
  have horth : ⟪p, q⟫ = 0 := by
    calc ⟪p, q⟫ = ⟪B (leftInvMap B hB t), q⟫ := rfl
      _ = ⟪leftInvMap B hB t, B.adjoint q⟫ := (ContinuousLinearMap.adjoint_inner_right B _ _).symm
      _ = 0 := by
            have hBq : B.adjoint q = 0 := by
              change B.adjoint (t - B (leftInvMap B hB t)) = 0
              rw [map_sub]
              have : B.adjoint (B (leftInvMap B hB t)) = B.adjoint t := by
                change gramMap B ((gramEquiv B hB).symm (B.adjoint t)) = B.adjoint t
                exact (gramEquiv B hB).apply_symm_apply _
              rw [this, sub_self]
            rw [hBq, inner_zero_right]
  rw [← hp_eq, ← hq_eq]
  conv_lhs => rw [ht_eq]
  rw [norm_add_sq_real, horth]
  ring

set_option maxHeartbeats 800000 in
/-- Constructs the invertible sufficient-statistic square root `L_U : ℝ^U ≃L[ℝ] ℝ^U`
with `L_U L_Uᵀ = s² (Bᵀ B)⁻¹`, satisfying both the projection covariance identity and
the orthogonal covariance splitting identity. -/
theorem exists_sufficient_equiv {U M : ℕ}
    {s : ℝ} (hs : 0 < s)
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) :
    ∃ L_U : EuclideanSpace ℝ (Fin U) ≃L[ℝ] EuclideanSpace ℝ (Fin U),
      (∀ ξ : EuclideanSpace ℝ (Fin U),
        ‖L_U.toContinuousLinearMap.adjoint ξ‖ ^ 2 =
          s ^ 2 * ‖(leftInvMap B hB).adjoint ξ‖ ^ 2) ∧
      (∀ t : EuclideanSpace ℝ (Fin M),
        s ^ 2 * ‖t‖ ^ 2 =
          ‖(B.comp L_U.toContinuousLinearMap).adjoint t‖ ^ 2 +
            ‖(s • orthProjMap B hB).adjoint t‖ ^ 2) := by
  let S : EuclideanSpace ℝ (Fin U) →ₗ[ℝ] EuclideanSpace ℝ (Fin U) :=
    (gramEquiv B hB).symm.toLinearMap
  have hS_symm : S.IsSymmetric := by
    intro x y
    change ⟪(gramEquiv B hB).symm.toContinuousLinearMap x, y⟫ =
      ⟪x, (gramEquiv B hB).symm.toContinuousLinearMap y⟫
    have := (ContinuousLinearMap.adjoint_inner_right (gramEquiv B hB).symm.toContinuousLinearMap x y).symm
    rw [gramEquiv_symm_adjoint] at this
    exact this
  have hS_pos : ∀ x : EuclideanSpace ℝ (Fin U), x ≠ 0 → 0 < ⟪S x, x⟫ := by
    intro x hx
    have hnorm := leftInvMap_adjoint_norm_sq B hB x
    rw [real_inner_comm] at hnorm
    have hne : (leftInvMap B hB).adjoint x ≠ 0 := by
      intro h0
      have h1 : B ((gramEquiv B hB).symm x) = 0 := by
        rw [leftInvMap_adjoint, ContinuousLinearMap.comp_apply] at h0
        exact h0
      have h2 : (gramEquiv B hB).symm x = 0 := hB (by simpa using h1)
      have h3 : x = 0 := by
        calc x = gramEquiv B hB ((gramEquiv B hB).symm x) := ((gramEquiv B hB).apply_symm_apply x).symm
          _ = 0 := by rw [h2, map_zero]
      exact hx h3
    change 0 < ⟪(gramEquiv B hB).symm x, x⟫
    rw [← hnorm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  let b := hS_symm.eigenvectorBasis finrank_euclideanSpace_fin
  let lam := hS_symm.eigenvalues finrank_euclideanSpace_fin
  have hlam_pos : ∀ i, 0 < lam i := by
    intro i
    have hbi_ne : b i ≠ 0 := by
      intro h0
      have h1 := b.orthonormal.1 i
      rw [h0, norm_zero] at h1
      norm_num at h1
    have h1 := hS_pos (b i) hbi_ne
    have hbi : S (b i) = (lam i) • b i :=
      hS_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    rw [hbi, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h1
    simpa using h1
  let Dmap : EuclideanSpace ℝ (Fin U) →ₗ[ℝ] EuclideanSpace ℝ (Fin U) :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin U => s * √(lam i) * v i)
      map_add' := fun u v => by ext i; simp [mul_add]
      map_smul' := fun r v => by ext i; simp; ring }
  let R : EuclideanSpace ℝ (Fin U) →ₗ[ℝ] EuclideanSpace ℝ (Fin U) :=
    b.repr.symm.toLinearMap.comp (Dmap.comp b.repr.toLinearMap)
  have hR_inj : Function.Injective R := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hDv : Dmap (b.repr v) = 0 := by
      apply b.repr.symm.injective
      simpa [R] using hv
    have hrepr : b.repr v = 0 := by
      ext i
      have hi : s * √(lam i) * (b.repr v) i = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin U) => w i) hDv
      have hpos : s * √(lam i) ≠ 0 := mul_ne_zero hs.ne' (Real.sqrt_pos.mpr (hlam_pos i)).ne'
      exact (mul_eq_zero.mp hi).resolve_left hpos
    exact b.repr.injective (by simpa using hrepr)
  let L_U : EuclideanSpace ℝ (Fin U) ≃L[ℝ] EuclideanSpace ℝ (Fin U) :=
    (LinearEquiv.ofBijective R
      ⟨hR_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hR_inj⟩).toContinuousLinearEquiv
  have hR_symm : L_U.toContinuousLinearMap.adjoint = L_U.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hinner : ∀ u v : EuclideanSpace ℝ (Fin U),
        ⟪R u, v⟫ = ∑ i : Fin U, s * √(lam i) * b.repr u i * b.repr v i := by
      intro u v
      have := b.repr.inner_map_map (R u) v
      rw [← this, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hRu : (b.repr (R u)).ofLp i = s * √(lam i) * (b.repr u).ofLp i := by
        change (b.repr (b.repr.symm (Dmap (b.repr u)))).ofLp i = _
        rw [LinearIsometryEquiv.apply_symm_apply]; rfl
      rw [hRu]; ring
    change ⟪x, R y⟫ = ⟪R x, y⟫
    rw [real_inner_comm (R y) x, hinner y x, hinner x y]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hcov : ∀ ξ : EuclideanSpace ℝ (Fin U),
      ‖L_U.toContinuousLinearMap.adjoint ξ‖ ^ 2 = s ^ 2 * ‖(leftInvMap B hB).adjoint ξ‖ ^ 2 := by
    intro ξ
    rw [hR_symm, leftInvMap_adjoint_norm_sq]
    have hcomm : ⟪ξ, (gramEquiv B hB).symm ξ⟫ = ⟪S ξ, ξ⟫ := real_inner_comm _ _
    have hRx : ‖R ξ‖ ^ 2 = ∑ i : Fin U, s ^ 2 * lam i * (b.repr ξ i) ^ 2 := by
      change ‖b.repr.symm (WithLp.toLp 2 (fun i => s * √(lam i) * b.repr ξ i))‖ ^ 2 = _
      rw [b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖s * √(lam i) * b.repr ξ i‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, Real.sq_sqrt (hlam_pos i).le]
    have hSx : ⟪S ξ, ξ⟫ = ∑ i : Fin U, lam i * (b.repr ξ i) ^ 2 := by
      have hx : ξ = ∑ i : Fin U, (b.repr ξ i) • b i := (b.sum_repr ξ).symm
      calc ⟪S ξ, ξ⟫
          = ⟪S (∑ i, (b.repr ξ i) • b i), ξ⟫ := by rw [← hx]
        _ = ∑ i, (b.repr ξ i) * ⟪S (b i), ξ⟫ := by
              rw [map_sum, sum_inner]
              refine Finset.sum_congr rfl fun i _ => by rw [map_smul, inner_smul_left, conj_trivial]
        _ = ∑ i, (b.repr ξ i) * (lam i * ⟪b i, ξ⟫) := by
              refine Finset.sum_congr rfl fun i _ => by
                rw [hS_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i,
                    inner_smul_left, conj_trivial]
                simp [b, lam]
        _ = ∑ i, lam i * (b.repr ξ i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have : ⟪b i, ξ⟫ = b.repr ξ i := (b.repr_apply_apply ξ i).symm
              rw [this]; ring
    change ‖R ξ‖ ^ 2 = s ^ 2 * ⟪ξ, (gramEquiv B hB).symm ξ⟫
    rw [hcomm, hRx, hSx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨L_U, hcov, fun t => ?_⟩
  have h1 : ‖(B.comp L_U.toContinuousLinearMap).adjoint t‖ ^ 2 =
      s ^ 2 * ‖(leftInvMap B hB).adjoint (B.adjoint t)‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hcov]
  have h2 : ‖(s • orthProjMap B hB).adjoint t‖ ^ 2 =
      s ^ 2 * ‖(orthProjMap B hB).adjoint t‖ ^ 2 := by
    have hadj : (s • orthProjMap B hB).adjoint t = s • (orthProjMap B hB).adjoint t := by
      apply ext_inner_left ℝ
      intro x
      rw [ContinuousLinearMap.adjoint_inner_right, smul_apply,
          inner_smul_left, inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
      simp
    rw [hadj, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h1, h2, ← mul_add, ← pythagorean_proj_norm_sq B hB t]

end RawGaussGeometry

/-! ## Section 3: Fisher–Neyman Markov kernels (`rawGaussExp ↔ gaussExp`) -/

section RawGaussEquiv

/-- Helper: binding a measure with a deterministic kernel equals pushforward `Measure.map`. -/
private lemma bind_deterministic_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure α) {f : α → β} (hf : Measurable f) :
    P.bind (Kernel.deterministic f hf) = P.map f := by
  ext E hE
  rw [Measure.bind_apply hE (Kernel.deterministic f hf).measurable.aemeasurable,
      Measure.map_apply hf hE, ← lintegral_indicator_one (hf hE)]
  refine lintegral_congr fun x => ?_
  rw [Kernel.deterministic_apply' hf x hE]
  by_cases h : f x ∈ E
  · simp [Set.indicator, h]
  · simp [Set.indicator, h]

/-- Deterministic least-squares projection kernel `y ↦ (Bᵀ B)⁻¹ Bᵀ (y - c₀)`. -/
def projKernel {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B)
    (c₀ : EuclideanSpace ℝ (Fin M)) :
    Kernel (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin U)) :=
  Kernel.deterministic (fun y => leftInvMap B hB (y - c₀)) (by fun_prop)

instance instIsMarkovKernelProjKernel {U M : ℕ}
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) (c₀ : EuclideanSpace ℝ (Fin M)) :
    IsMarkovKernel (projKernel B hB c₀) := by
  unfold projKernel; infer_instance

/-- Exact pushforward: `projKernel` maps `rawGaussExp s B c₀ n z` to `gaussExp L_U n z`. -/
theorem rawGaussExp_bind_projKernel {U M : ℕ}
    (s : ℝ) (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) (c₀ : EuclideanSpace ℝ (Fin M))
    (L_U : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin U))
    (hcov : ∀ ξ : EuclideanSpace ℝ (Fin U),
      ‖L_U.adjoint ξ‖ ^ 2 = s ^ 2 * ‖(leftInvMap B hB).adjoint ξ‖ ^ 2)
    (n : ℕ) (z : EuclideanSpace ℝ (Fin U)) :
    (rawGaussExp s B c₀ n z).bind (projKernel B hB c₀) = gaussExp L_U n z := by
  have hm_proj : Measurable (fun y : EuclideanSpace ℝ (Fin M) => leftInvMap B hB (y - c₀)) := by
    fun_prop
  rw [projKernel, bind_deterministic_eq _ hm_proj]
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hm_proj.aemeasurable (by fun_prop), charFun_gaussExp]
  have hrewrite : ∀ y : EuclideanSpace ℝ (Fin M),
      Complex.exp (↑⟪leftInvMap B hB (y - c₀), t⟫ * Complex.I) =
        Complex.exp (-↑⟪t, leftInvMap B hB c₀⟫ * Complex.I) *
          Complex.exp (↑⟪y, (leftInvMap B hB).adjoint t⟫ * Complex.I) := by
    intro y
    rw [← Complex.exp_add]
    congr 1
    have h1 : ⟪leftInvMap B hB (y - c₀), t⟫ =
        -⟪t, leftInvMap B hB c₀⟫ + ⟪y, (leftInvMap B hB).adjoint t⟫ := by
      rw [map_sub, inner_sub_left, real_inner_comm (leftInvMap B hB c₀) t,
          ContinuousLinearMap.adjoint_inner_right]
      ring
    rw [h1]; push_cast; ring
  simp_rw [hrewrite, integral_const_mul]
  rw [← charFun_apply, charFun_rawGaussExp, ← Complex.exp_add]
  congr 1
  have hmean : ⟪(leftInvMap B hB).adjoint t, B z + c₀⟫ =
      ⟪t, z⟫ + ⟪t, leftInvMap B hB c₀⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left, map_add]
    have hBz : leftInvMap B hB (B z) = z := by
      change ((leftInvMap B hB).comp B) z = z
      rw [leftInvMap_comp_B]; rfl
    rw [hBz, inner_add_right]
  rw [hmean, ← hcov t]
  push_cast; ring

/-- Randomized lift kernel `ẑ ↦ N(B ẑ + c₀, (s²/n) (I_M - B(Bᵀ B)⁻¹ Bᵀ))` adding independent
orthogonal Gaussian noise in `(range B)ᗮ`. -/
def liftKernel {U M : ℕ}
    (s : ℝ) (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) (c₀ : EuclideanSpace ℝ (Fin M)) (n : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin U)) (EuclideanSpace ℝ (Fin M)) where
  toFun zhat := (stdGauss M).map fun w => B zhat + c₀ + (√(n : ℝ))⁻¹ • (s • orthProjMap B hB w)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have h1 : ∀ zhat,
        ((stdGauss M).map fun w => B zhat + c₀ + (√(n : ℝ))⁻¹ • (s • orthProjMap B hB w)) E =
          ∫⁻ w, E.indicator (fun _ => (1 : ℝ≥0∞))
            (B zhat + c₀ + (√(n : ℝ))⁻¹ • (s • orthProjMap B hB w)) ∂(stdGauss M) := by
      intro zhat
      have hm : Measurable (fun w : EuclideanSpace ℝ (Fin M) =>
          B zhat + c₀ + (√(n : ℝ))⁻¹ • (s • orthProjMap B hB w)) := by fun_prop
      rw [Measure.map_apply hm hE, ← lintegral_indicator_one (hm hE)]
      rfl
    simp_rw [h1]
    exact Measurable.lintegral_prod_right'
      ((measurable_const.indicator hE).comp
        (by fun_prop : Measurable (fun p : EuclideanSpace ℝ (Fin U) × EuclideanSpace ℝ (Fin M) =>
          B p.1 + c₀ + (√(n : ℝ))⁻¹ • (s • orthProjMap B hB p.2))))

instance instIsMarkovKernelLiftKernel {U M : ℕ}
    (s : ℝ) (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) (c₀ : EuclideanSpace ℝ (Fin M)) (n : ℕ) :
    IsMarkovKernel (liftKernel s B hB c₀ n) := by
  refine ⟨fun zhat => ?_⟩
  constructor
  change ((stdGauss M).map fun w => B zhat + c₀ + (√(n : ℝ))⁻¹ • (s • orthProjMap B hB w)) univ = 1
  have hm : Measurable (fun w : EuclideanSpace ℝ (Fin M) =>
      B zhat + c₀ + (√(n : ℝ))⁻¹ • (s • orthProjMap B hB w)) := by fun_prop
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]

/-- Exact pushforward: `liftKernel` maps `gaussExp L_U n z` back to `rawGaussExp s B c₀ n z`. -/
theorem gaussExp_bind_liftKernel {U M : ℕ}
    (s : ℝ) (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) (c₀ : EuclideanSpace ℝ (Fin M))
    (L_U : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin U))
    (hsplit : ∀ t : EuclideanSpace ℝ (Fin M),
      s ^ 2 * ‖t‖ ^ 2 =
        ‖(B.comp L_U).adjoint t‖ ^ 2 + ‖(s • orthProjMap B hB).adjoint t‖ ^ 2)
    (n : ℕ) (z : EuclideanSpace ℝ (Fin U)) :
    (gaussExp L_U n z).bind (liftKernel s B hB c₀ n) = rawGaussExp s B c₀ n z := by
  let Q : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := s • orthProjMap B hB
  let φ : EuclideanSpace ℝ (Fin U) × EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) :=
    fun p => B z + c₀ + (√(n : ℝ))⁻¹ • B (L_U p.1) + (√(n : ℝ))⁻¹ • Q p.2
  have hφ : Measurable φ := by fun_prop
  have hm_eq : (gaussExp L_U n z).bind (liftKernel s B hB c₀ n) =
      ((stdGauss U).prod (stdGauss M)).map φ := by
    ext E hE
    rw [Measure.bind_apply hE (liftKernel s B hB c₀ n).measurable.aemeasurable,
        Measure.map_apply hφ hE]
    have h1 : ∀ zhat : EuclideanSpace ℝ (Fin U),
        liftKernel s B hB c₀ n zhat E =
          ∫⁻ w, E.indicator (fun _ => (1 : ℝ≥0∞))
            (B zhat + c₀ + (√(n : ℝ))⁻¹ • Q w) ∂(stdGauss M) := by
      intro zhat
      change ((stdGauss M).map fun w => B zhat + c₀ + (√(n : ℝ))⁻¹ • Q w) E = _
      have hm : Measurable (fun w : EuclideanSpace ℝ (Fin M) => B zhat + c₀ + (√(n : ℝ))⁻¹ • Q w) := by
        fun_prop
      rw [Measure.map_apply hm hE, ← lintegral_indicator_one (hm hE)]
      rfl
    simp_rw [h1]
    have hm_u : Measurable (fun u : EuclideanSpace ℝ (Fin U) => z + (√(n : ℝ))⁻¹ • L_U u) := by
      fun_prop
    have hF_meas : Measurable (fun zhat : EuclideanSpace ℝ (Fin U) =>
        ∫⁻ w, E.indicator (fun _ => (1 : ℝ≥0∞))
          (B zhat + c₀ + (√(n : ℝ))⁻¹ • Q w) ∂(stdGauss M)) :=
      Measurable.lintegral_prod_right'
        ((measurable_const.indicator hE).comp
          (by fun_prop : Measurable (fun p : EuclideanSpace ℝ (Fin U) × EuclideanSpace ℝ (Fin M) =>
            B p.1 + c₀ + (√(n : ℝ))⁻¹ • Q p.2)))
    rw [show gaussExp L_U n z = (stdGauss U).map (fun u => z + (√(n : ℝ))⁻¹ • L_U u) from rfl,
        lintegral_map hF_meas hm_u,
        ← lintegral_indicator_one (hφ hE),
        MeasureTheory.lintegral_prod (μ := stdGauss U) (ν := stdGauss M)
          (f := (φ ⁻¹' E).indicator (1 : EuclideanSpace ℝ (Fin U) × EuclideanSpace ℝ (Fin M) → ℝ≥0∞))
          (measurable_const.indicator (hφ hE)).aemeasurable]
    refine lintegral_congr fun u => lintegral_congr fun w => ?_
    have harg : B (z + (√(n : ℝ))⁻¹ • L_U u) + c₀ + (√(n : ℝ))⁻¹ • Q w = φ (u, w) := by
      simp [φ, map_add, map_smul]; abel
    rw [harg]
    by_cases h : φ (u, w) ∈ E
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by rwa [Set.mem_preimage])]
  rw [hm_eq]
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hφ.aemeasurable (by fun_prop), charFun_rawGaussExp]
  have hterm : ∀ p : EuclideanSpace ℝ (Fin U) × EuclideanSpace ℝ (Fin M),
      Complex.exp (↑⟪φ p, t⟫ * Complex.I) =
        Complex.exp (↑⟪t, B z + c₀⟫ * Complex.I) *
          (Complex.exp (↑⟪p.1, (√(n : ℝ))⁻¹ • (B.comp L_U).adjoint t⟫ * Complex.I) *
           Complex.exp (↑⟪p.2, (√(n : ℝ))⁻¹ • Q.adjoint t⟫ * Complex.I)) := by
    intro p
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have h1 : ⟪φ p, t⟫ = ⟪t, B z + c₀⟫ +
        (⟪p.1, (√(n : ℝ))⁻¹ • (B.comp L_U).adjoint t⟫ +
         ⟪p.2, (√(n : ℝ))⁻¹ • Q.adjoint t⟫) := by
      have ht1 : ⟪B (L_U p.1), t⟫ = ⟪p.1, (B.comp L_U).adjoint t⟫ :=
        (ContinuousLinearMap.adjoint_inner_right (B.comp L_U) p.1 t).symm
      have ht2 : ⟪Q p.2, t⟫ = ⟪p.2, Q.adjoint t⟫ :=
        (ContinuousLinearMap.adjoint_inner_right Q p.2 t).symm
      simp only [φ, inner_add_left, inner_smul_left, inner_smul_right, conj_trivial]
      rw [real_inner_comm (B z + c₀) t, ht1, ht2]
      rw [inner_add_left]
      ring
    rw [h1]; push_cast; ring
  simp_rw [hterm, integral_const_mul]
  rw [MeasureTheory.integral_prod_mul (μ := stdGauss U) (ν := stdGauss M)
      (f := fun u => Complex.exp (↑⟪u, (√(n : ℝ))⁻¹ • (B.comp L_U).adjoint t⟫ * Complex.I))
      (g := fun w => Complex.exp (↑⟪w, (√(n : ℝ))⁻¹ • Q.adjoint t⟫ * Complex.I)),
      ← charFun_apply, ← charFun_apply,
      charFun_stdGauss, charFun_stdGauss, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  by_cases hn : n = 0
  · subst hn; simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn1 : ‖(√(n : ℝ))⁻¹ • (B.comp L_U).adjoint t‖ ^ 2 =
      (n : ℝ)⁻¹ * ‖(B.comp L_U).adjoint t‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hn_pos.le]
  have hn2 : ‖(√(n : ℝ))⁻¹ • Q.adjoint t‖ ^ 2 = (n : ℝ)⁻¹ * ‖Q.adjoint t‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hn_pos.le]
  rw [hn1, hn2]
  have hsp := hsplit t
  push_cast [hsp]
  ring

theorem deficiency_raw_to_gauss_eq_zero {U M : ℕ}
    (s : ℝ) (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) (c₀ : EuclideanSpace ℝ (Fin M))
    (L_U : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin U))
    (hcov : ∀ ξ : EuclideanSpace ℝ (Fin U),
      ‖L_U.adjoint ξ‖ ^ 2 = s ^ 2 * ‖(leftInvMap B hB).adjoint ξ‖ ^ 2)
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin U))) (hF : F.Nonempty) :
    deficiency (rawGaussExp s B c₀ n) (gaussExp L_U n) F = 0 :=
  deficiency_eq_zero_of_exact _ _ F hF (projKernel B hB c₀) fun z _ =>
    rawGaussExp_bind_projKernel s B hB c₀ L_U hcov n z

theorem deficiency_gauss_to_raw_eq_zero {U M : ℕ}
    (s : ℝ) (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) (c₀ : EuclideanSpace ℝ (Fin M))
    (L_U : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin U))
    (hsplit : ∀ t : EuclideanSpace ℝ (Fin M),
      s ^ 2 * ‖t‖ ^ 2 =
        ‖(B.comp L_U).adjoint t‖ ^ 2 + ‖(s • orthProjMap B hB).adjoint t‖ ^ 2)
    (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin U))) (hF : F.Nonempty) :
    deficiency (gaussExp L_U n) (rawGaussExp s B c₀ n) F = 0 :=
  deficiency_eq_zero_of_exact _ _ F hF (liftKernel s B hB c₀ n) fun z _ =>
    gaussExp_bind_liftKernel s B hB c₀ L_U hsplit n z

end RawGaussEquiv

/-! ## Section 4: `n`-sample raw observation experiment and zero-sum orthogonal lift -/

section SampleEquiv

/-- i.i.d. `n`-sample raw Gaussian readings on `Fin n → EuclideanSpace ℝ (Fin M)`. -/
def rawSampleExp {U M : ℕ} (s : ℝ)
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (c₀ : EuclideanSpace ℝ (Fin M)) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin U)) : Measure (Fin n → EuclideanSpace ℝ (Fin M)) :=
  Measure.pi fun _ : Fin n => rawGaussExp s B c₀ 1 z

instance instIsProbabilityMeasureRawSampleExp {U M : ℕ} (s : ℝ)
    (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (c₀ : EuclideanSpace ℝ (Fin M)) (n : ℕ)
    (z : EuclideanSpace ℝ (Fin U)) :
    IsProbabilityMeasure (rawSampleExp s B c₀ n z) := by
  unfold rawSampleExp
  infer_instance

/-- Deterministic sample mean kernel `(Y₁, …, Yₙ) ↦ n⁻¹ ∑ Yₖ`. -/
def sampleMeanKernel (M n : ℕ) :
    Kernel (Fin n → EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin M)) :=
  Kernel.deterministic (fun Y : Fin n → EuclideanSpace ℝ (Fin M) => (n : ℝ)⁻¹ • ∑ k : Fin n, Y k)
    (by fun_prop)

instance instIsMarkovKernelSampleMeanKernel (M n : ℕ) :
    IsMarkovKernel (sampleMeanKernel M n) := by
  unfold sampleMeanKernel; infer_instance

/-- Exact pushforward: `sampleMeanKernel` maps `rawSampleExp s B c₀ n z` to `rawGaussExp s B c₀ n z`. -/
theorem rawSampleExp_bind_sampleMeanKernel {U M : ℕ}
    (s : ℝ) (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (c₀ : EuclideanSpace ℝ (Fin M)) {n : ℕ} (hn : 1 ≤ n)
    (z : EuclideanSpace ℝ (Fin U)) :
    (rawSampleExp s B c₀ n z).bind (sampleMeanKernel M n) = rawGaussExp s B c₀ n z := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm : Measurable (fun Y : Fin n → EuclideanSpace ℝ (Fin M) =>
      (n : ℝ)⁻¹ • ∑ k : Fin n, Y k) := by fun_prop
  rw [sampleMeanKernel, bind_deterministic_eq _ hm]
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), charFun_rawGaussExp]
  have hprod : ∀ Y : Fin n → EuclideanSpace ℝ (Fin M),
      Complex.exp (↑⟪(n : ℝ)⁻¹ • ∑ k : Fin n, Y k, t⟫ * Complex.I) =
        ∏ k : Fin n, Complex.exp (↑⟪Y k, (n : ℝ)⁻¹ • t⟫ * Complex.I) := by
    intro Y
    rw [← Complex.exp_sum]
    congr 1
    rw [inner_smul_left, conj_trivial, sum_inner, Finset.mul_sum]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right]
    push_cast; ring
  simp_rw [hprod]
  rw [show rawSampleExp s B c₀ n z = Measure.pi fun _ : Fin n => rawGaussExp s B c₀ 1 z from rfl,
      integral_fintype_prod_eq_prod (f := fun _ x => Complex.exp (↑⟪x, (n : ℝ)⁻¹ • t⟫ * Complex.I))]
  have hsingle : ∀ k : Fin n,
      ∫ x : EuclideanSpace ℝ (Fin M), Complex.exp (↑⟪x, (n : ℝ)⁻¹ • t⟫ * Complex.I)
        ∂(rawGaussExp s B c₀ 1 z) =
      Complex.exp (↑⟪(n : ℝ)⁻¹ • t, B z + c₀⟫ * Complex.I -
        ↑(s ^ 2 * ‖(n : ℝ)⁻¹ • t‖ ^ 2) / 2) := by
    intro _
    rw [← charFun_apply, charFun_rawGaussExp]
    simp
  rw [Finset.prod_congr rfl fun k _ => hsingle k, ← Complex.exp_sum]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hinner : ⟪(n : ℝ)⁻¹ • t, B z + c₀⟫ = (n : ℝ)⁻¹ * ⟪t, B z + c₀⟫ := by
    rw [inner_smul_left, conj_trivial]
  have hnorm : ‖(n : ℝ)⁻¹ • t‖ ^ 2 = ((n : ℝ)⁻¹) ^ 2 * ‖t‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  rw [hinner, hnorm]
  push_cast
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]

/-- Randomized zero-sum orthogonal Gaussian lift kernel:
`Ȳ ↦ (Ȳ + s(W₁ - W̄), …, Ȳ + s(Wₙ - W̄))` where `W₁, …, Wₙ` are i.i.d. `N(0, I_M)`. -/
def sampleLiftKernel (s : ℝ) (M n : ℕ) :
    Kernel (EuclideanSpace ℝ (Fin M)) (Fin n → EuclideanSpace ℝ (Fin M)) where
  toFun ybar := (Measure.pi fun _ : Fin n => stdGauss M).map
    (fun W k => ybar + s • (W k - (n : ℝ)⁻¹ • ∑ j : Fin n, W j))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
    have h1 : ∀ ybar : EuclideanSpace ℝ (Fin M),
        ((Measure.pi fun _ : Fin n => stdGauss M).map
          (fun W k => ybar + s • (W k - (n : ℝ)⁻¹ • ∑ j : Fin n, W j))) E =
        ∫⁻ W, E.indicator (fun _ => (1 : ℝ≥0∞))
          (fun k => ybar + s • (W k - (n : ℝ)⁻¹ • ∑ j : Fin n, W j))
          ∂(Measure.pi fun _ : Fin n => stdGauss M) := by
      intro ybar
      have hm : Measurable (fun W : Fin n → EuclideanSpace ℝ (Fin M) =>
          fun k => ybar + s • (W k - (n : ℝ)⁻¹ • ∑ j : Fin n, W j)) := by fun_prop
      rw [Measure.map_apply hm hE, ← lintegral_indicator_one (hm hE)]
      rfl
    simp_rw [h1]
    exact Measurable.lintegral_prod_right'
      ((measurable_const.indicator hE).comp
        (by fun_prop :
          Measurable (fun p : EuclideanSpace ℝ (Fin M) × (Fin n → EuclideanSpace ℝ (Fin M)) =>
            fun k => p.1 + s • (p.2 k - (n : ℝ)⁻¹ • ∑ j : Fin n, p.2 j))))

instance instIsMarkovKernelSampleLiftKernel (s : ℝ) (M n : ℕ) :
    IsMarkovKernel (sampleLiftKernel s M n) := by
  refine ⟨fun ybar => ?_⟩
  constructor
  change ((Measure.pi fun _ : Fin n => stdGauss M).map
    (fun W k => ybar + s • (W k - (n : ℝ)⁻¹ • ∑ j : Fin n, W j))) univ = 1
  have hm : Measurable (fun W : Fin n → EuclideanSpace ℝ (Fin M) =>
      fun k => ybar + s • (W k - (n : ℝ)⁻¹ • ∑ j : Fin n, W j)) := by fun_prop
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]

/-- Canonical measurable equivalence between `Fin n → EuclideanSpace ℝ (Fin M)` and
`EuclideanSpace ℝ (Fin (n * M))` (used to invoke `Measure.ext_of_charFun`). -/
private def sampleToEuclid (M n : ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin M)) ≃ᵐ EuclideanSpace ℝ (Fin (n * M)) :=
  (MeasurableEquiv.curry (Fin n) (Fin M) ℝ).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (n * M) => ℝ) finProdFinEquiv).trans
      (MeasurableEquiv.toLp 2 (Fin (n * M) → ℝ)))
  |>.trans (MeasurableEquiv.refl _)
  |> fun e =>
    ((MeasurableEquiv.piCongrRight fun _ : Fin n => (MeasurableEquiv.toLp 2 (Fin M → ℝ)).symm).trans e)

/-- Exact pushforward: `sampleLiftKernel` maps `rawGaussExp s B c₀ n z` back to `rawSampleExp s B c₀ n z`. -/
theorem rawGaussExp_bind_sampleLiftKernel {U M : ℕ}
    (s : ℝ) (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (c₀ : EuclideanSpace ℝ (Fin M)) {n : ℕ} (hn : 1 ≤ n)
    (z : EuclideanSpace ℝ (Fin U)) :
    (rawGaussExp s B c₀ n z).bind (sampleLiftKernel s M n) = rawSampleExp s B c₀ n z := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let μ := B z + c₀
  let e := sampleToEuclid M n
  have he_inj : ∀ P Q : Measure (Fin n → EuclideanSpace ℝ (Fin M)),
      P.map e = Q.map e → P = Q := by
    intro P Q h
    ext E hE
    have h1 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin (n * M))) => ν (e '' E)) h
    have hme : MeasurableSet (e '' E) := e.measurableEmbedding.measurableSet_image' hE
    rw [Measure.map_apply e.measurable hme, Measure.map_apply e.measurable hme,
        Set.preimage_image_eq E e.injective] at h1
    exact h1
  apply he_inj
  apply Measure.ext_of_charFun
  ext τ
  let t : Fin n → EuclideanSpace ℝ (Fin M) := fun k =>
    WithLp.toLp 2 (fun m : Fin M => τ (finProdFinEquiv (k, m)))
  have hinner_e : ∀ Y : Fin n → EuclideanSpace ℝ (Fin M),
      ⟪e Y, τ⟫ = ∑ k : Fin n, ⟪Y k, t k⟫ := by
    intro Y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun m _ => ?_
    have heval : e Y (finProdFinEquiv (k, m)) = Y k m := by
      simp [e, sampleToEuclid, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
            MeasurableEquiv.curry, Equiv.curry]
      rfl
    rw [heval]
  -- Compute RHS characteristic function: product over `k : Fin n`
  have hRHS : charFun ((rawSampleExp s B c₀ n z).map e) τ =
      Complex.exp (↑(∑ k : Fin n, ⟪t k, μ⟫) * Complex.I -
        ↑(s ^ 2 * ∑ k : Fin n, ‖t k‖ ^ 2) / 2) := by
    rw [charFun_apply, integral_map e.measurable.aemeasurable (by fun_prop)]
    simp_rw [hinner_e]
    have hprod : ∀ Y : Fin n → EuclideanSpace ℝ (Fin M),
        Complex.exp (↑(∑ k : Fin n, ⟪Y k, t k⟫) * Complex.I) =
          ∏ k : Fin n, Complex.exp (↑⟪Y k, t k⟫ * Complex.I) := by
      intro Y
      rw [← Complex.exp_sum]
      congr 1; push_cast; rw [Finset.sum_mul]
    simp_rw [hprod]
    rw [show rawSampleExp s B c₀ n z = Measure.pi fun _ : Fin n => rawGaussExp s B c₀ 1 z from rfl,
        integral_fintype_prod_eq_prod (f := fun k x => Complex.exp (↑⟪x, t k⟫ * Complex.I))]
    have hsingle : ∀ k : Fin n,
        ∫ x : EuclideanSpace ℝ (Fin M), Complex.exp (↑⟪x, t k⟫ * Complex.I)
          ∂(rawGaussExp s B c₀ 1 z) =
        Complex.exp (↑⟪t k, μ⟫ * Complex.I - ↑(s ^ 2 * ‖t k‖ ^ 2) / 2) := by
      intro k
      rw [← charFun_apply, charFun_rawGaussExp]
      simp [μ]
    rw [Finset.prod_congr rfl fun k _ => hsingle k, ← Complex.exp_sum]
    congr 1
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
    push_cast
    rw [Finset.mul_sum]
  -- Compute LHS characteristic function using bind -> product measure
  let νW : Measure (Fin n → EuclideanSpace ℝ (Fin M)) := Measure.pi fun _ : Fin n => stdGauss M
  let ψ : EuclideanSpace ℝ (Fin M) × (Fin n → EuclideanSpace ℝ (Fin M)) →
      Fin n → EuclideanSpace ℝ (Fin M) :=
    fun p k => p.1 + s • (p.2 k - (n : ℝ)⁻¹ • ∑ j : Fin n, p.2 j)
  have hψ : Measurable ψ := by fun_prop
  have hbind_eq : (rawGaussExp s B c₀ n z).bind (sampleLiftKernel s M n) =
      ((rawGaussExp s B c₀ n z).prod νW).map ψ := by
    ext E hE
    rw [Measure.bind_apply hE (sampleLiftKernel s M n).measurable.aemeasurable,
        Measure.map_apply hψ hE]
    have h1 : ∀ ybar : EuclideanSpace ℝ (Fin M),
        sampleLiftKernel s M n ybar E =
          ∫⁻ W, E.indicator (fun _ => (1 : ℝ≥0∞)) (ψ (ybar, W)) ∂νW := by
      intro ybar
      change (νW.map fun W => ψ (ybar, W)) E = _
      have hm : Measurable (fun W => ψ (ybar, W)) := by fun_prop
      rw [Measure.map_apply hm hE, ← lintegral_indicator_one (hm hE)]
      rfl
    simp_rw [h1]
    rw [← lintegral_indicator_one (hψ hE),
        MeasureTheory.lintegral_prod (μ := rawGaussExp s B c₀ n z) (ν := νW)
          (f := (ψ ⁻¹' E).indicator
            (1 : (EuclideanSpace ℝ (Fin M) × (Fin n → EuclideanSpace ℝ (Fin M))) → ℝ≥0∞))
          (measurable_const.indicator (hψ hE)).aemeasurable]
    refine lintegral_congr fun ybar => lintegral_congr fun W => ?_
    by_cases h : ψ (ybar, W) ∈ E
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by rwa [Set.mem_preimage])]
  let tsum : EuclideanSpace ℝ (Fin M) := ∑ k : Fin n, t k
  let tbar : EuclideanSpace ℝ (Fin M) := (n : ℝ)⁻¹ • tsum
  have hLHS : charFun (((rawGaussExp s B c₀ n z).bind (sampleLiftKernel s M n)).map e) τ =
      Complex.exp (↑⟪tsum, μ⟫ * Complex.I -
        ↑(s ^ 2 * ((n : ℝ) * ‖tbar‖ ^ 2 + ∑ k : Fin n, ‖t k - tbar‖ ^ 2)) / 2) := by
    rw [hbind_eq, Measure.map_map e.measurable hψ, charFun_apply,
        integral_map (e.measurable.comp hψ).aemeasurable (by fun_prop)]
    have hsplit : ∀ p : EuclideanSpace ℝ (Fin M) × (Fin n → EuclideanSpace ℝ (Fin M)),
        Complex.exp (↑⟪e (ψ p), τ⟫ * Complex.I) =
          Complex.exp (↑⟪p.1, tsum⟫ * Complex.I) *
            ∏ k : Fin n, Complex.exp (↑⟪p.2 k, s • (t k - tbar)⟫ * Complex.I) := by
      intro p
      rw [hinner_e, ← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      have hreal : ∑ k : Fin n, ⟪ψ p k, t k⟫ =
          ⟪p.1, tsum⟫ + ∑ k : Fin n, ⟪p.2 k, s • (t k - tbar)⟫ := by
        have h1 : ∑ k : Fin n, ⟪ψ p k, t k⟫ =
            ∑ k : Fin n, ⟪p.1, t k⟫ +
              s * (∑ k : Fin n, ⟪p.2 k, t k⟫ - ∑ k : Fin n, ⟪(n : ℝ)⁻¹ • ∑ j : Fin n, p.2 j, t k⟫) := by
          simp only [ψ, inner_add_left, inner_smul_left, inner_sub_left, conj_trivial,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        rw [h1, ← inner_sum]
        congr 1
        have hcross : ∑ k : Fin n, ⟪(n : ℝ)⁻¹ • ∑ j : Fin n, p.2 j, t k⟫ =
            ∑ k : Fin n, ⟪p.2 k, tbar⟫ := by
          rw [← inner_sum, inner_smul_left, conj_trivial, sum_inner]
          simp_rw [tbar, inner_smul_right, ← Finset.mul_sum]
          rfl
        rw [hcross, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show tbar = (n : ℝ)⁻¹ • tsum from rfl]
        symm
        rw [inner_smul_right, inner_sub_right, inner_smul_right]
      rw [hreal]; push_cast; rw [add_mul, Finset.sum_mul]
    rw [show (fun p => Complex.exp (↑⟪(e ∘ ψ) p, τ⟫ * Complex.I)) =
        (fun p => Complex.exp (↑⟪p.1, tsum⟫ * Complex.I) *
          ∏ k : Fin n, Complex.exp (↑⟪p.2 k, s • (t k - tbar)⟫ * Complex.I)) from funext hsplit]
    rw [MeasureTheory.integral_prod_mul (μ := rawGaussExp s B c₀ n z) (ν := νW)
        (f := fun ybar => Complex.exp (↑⟪ybar, tsum⟫ * Complex.I))
        (g := fun W => ∏ k : Fin n, Complex.exp (↑⟪W k, s • (t k - tbar)⟫ * Complex.I)),
        ← charFun_apply, charFun_rawGaussExp,
        integral_fintype_prod_eq_prod (f := fun k w => Complex.exp (↑⟪w, s • (t k - tbar)⟫ * Complex.I))]
    have hW : ∀ k : Fin n,
        ∫ w : EuclideanSpace ℝ (Fin M), Complex.exp (↑⟪w, s • (t k - tbar)⟫ * Complex.I)
          ∂(stdGauss M) =
        Complex.exp (-↑(s ^ 2 * ‖t k - tbar‖ ^ 2) / 2) := by
      intro k
      rw [← charFun_apply, charFun_stdGauss]
      congr 1
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [hW, ← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    have htsum_norm : (n : ℝ)⁻¹ * (s ^ 2 * ‖tsum‖ ^ 2) = s ^ 2 * ((n : ℝ) * ‖tbar‖ ^ 2) := by
      have htbar_norm : ‖tbar‖ ^ 2 = ((n : ℝ)⁻¹) ^ 2 * ‖tsum‖ ^ 2 := by
        rw [show tbar = (n : ℝ)⁻¹ • tsum from rfl, norm_smul, mul_pow, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      rw [htbar_norm]; field_simp [hne]
    push_cast
    rw [← Finset.mul_sum]
    have htsum_c : ((n : ℝ)⁻¹ : ℂ) * ((s : ℂ) ^ 2 * (‖tsum‖ : ℂ) ^ 2) =
        (s : ℂ) ^ 2 * ((n : ℂ) * (‖tbar‖ : ℂ) ^ 2) := by
      exact_mod_cast htsum_norm
    dsimp only [μ]
    linear_combination -htsum_c / 2
  rw [hLHS, hRHS]
  congr 1
  -- Pythagorean variance decomposition: `n * ‖tbar‖² + ∑ ‖t k - tbar‖² = ∑ ‖t k‖²`
  have hpyth : (n : ℝ) * ‖tbar‖ ^ 2 + ∑ k : Fin n, ‖t k - tbar‖ ^ 2 = ∑ k : Fin n, ‖t k‖ ^ 2 := by
    have hexp : ∑ k : Fin n, ‖t k - tbar‖ ^ 2 =
        ∑ k : Fin n, ‖t k‖ ^ 2 - 2 * ⟪tsum, tbar⟫ + (n : ℝ) * ‖tbar‖ ^ 2 := by
      simp_rw [norm_sub_sq_real]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner]
    have hinner : ⟪tsum, tbar⟫ = (n : ℝ) * ‖tbar‖ ^ 2 := by
      have htsum_eq : tsum = (n : ℝ) • tbar := by
        simp only [tbar, smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [htsum_eq, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    linarith
  have hmean : ⟪tsum, μ⟫ = ∑ k : Fin n, ⟪t k, μ⟫ := sum_inner Finset.univ t μ
  rw [hpyth, hmean]

theorem deficiency_sample_to_raw_eq_zero {U M : ℕ}
    (s : ℝ) (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (c₀ : EuclideanSpace ℝ (Fin M)) {n : ℕ} (hn : 1 ≤ n)
    (F : Set (EuclideanSpace ℝ (Fin U))) (hF : F.Nonempty) :
    deficiency (rawSampleExp s B c₀ n) (rawGaussExp s B c₀ n) F = 0 :=
  deficiency_eq_zero_of_exact _ _ F hF (sampleMeanKernel M n) fun z _ =>
    rawSampleExp_bind_sampleMeanKernel s B c₀ hn z

theorem deficiency_raw_to_sample_eq_zero {U M : ℕ}
    (s : ℝ) (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (c₀ : EuclideanSpace ℝ (Fin M)) {n : ℕ} (hn : 1 ≤ n)
    (F : Set (EuclideanSpace ℝ (Fin U))) (hF : F.Nonempty) :
    deficiency (rawGaussExp s B c₀ n) (rawSampleExp s B c₀ n) F = 0 :=
  deficiency_eq_zero_of_exact _ _ F hF (sampleLiftKernel s M n) fun z _ =>
    rawGaussExp_bind_sampleLiftKernel s B c₀ hn z

theorem deficiency_sample_to_gauss_eq_zero {U M : ℕ}
    (s : ℝ) (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) (c₀ : EuclideanSpace ℝ (Fin M))
    (L_U : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin U))
    (hcov : ∀ ξ : EuclideanSpace ℝ (Fin U),
      ‖L_U.adjoint ξ‖ ^ 2 = s ^ 2 * ‖(leftInvMap B hB).adjoint ξ‖ ^ 2)
    {n : ℕ} (hn : 1 ≤ n)
    (F : Set (EuclideanSpace ℝ (Fin U))) (hF : F.Nonempty) :
    deficiency (rawSampleExp s B c₀ n) (gaussExp L_U n) F = 0 := by
  apply le_antisymm _ (deficiency_nonneg _ _ F hF)
  calc deficiency (rawSampleExp s B c₀ n) (gaussExp L_U n) F
      ≤ deficiency (rawSampleExp s B c₀ n) (rawGaussExp s B c₀ n) F +
        deficiency (rawGaussExp s B c₀ n) (gaussExp L_U n) F :=
          deficiency_triangle _ _ _ F hF
    _ = 0 := by
          rw [deficiency_sample_to_raw_eq_zero s B c₀ hn F hF,
              deficiency_raw_to_gauss_eq_zero s B hB c₀ L_U hcov n F hF, add_zero]

theorem deficiency_gauss_to_sample_eq_zero {U M : ℕ}
    (s : ℝ) (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin M))
    (hB : Function.Injective B) (c₀ : EuclideanSpace ℝ (Fin M))
    (L_U : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin U))
    (hsplit : ∀ t : EuclideanSpace ℝ (Fin M),
      s ^ 2 * ‖t‖ ^ 2 =
        ‖(B.comp L_U).adjoint t‖ ^ 2 + ‖(s • orthProjMap B hB).adjoint t‖ ^ 2)
    {n : ℕ} (hn : 1 ≤ n)
    (F : Set (EuclideanSpace ℝ (Fin U))) (hF : F.Nonempty) :
    deficiency (gaussExp L_U n) (rawSampleExp s B c₀ n) F = 0 := by
  apply le_antisymm _ (deficiency_nonneg _ _ F hF)
  calc deficiency (gaussExp L_U n) (rawSampleExp s B c₀ n) F
      ≤ deficiency (gaussExp L_U n) (rawGaussExp s B c₀ n) F +
        deficiency (rawGaussExp s B c₀ n) (rawSampleExp s B c₀ n) F :=
          deficiency_triangle _ _ _ F hF
    _ = 0 := by
          rw [deficiency_gauss_to_raw_eq_zero s B hB c₀ L_U hsplit n F hF,
              deficiency_raw_to_sample_eq_zero s B c₀ hn F hF, add_zero]

end SampleEquiv

/-! ## Section 5: Resolved witness affine representation and full theorem -/

section FullTheorem

/-- Under a `ResolvedWitness`, the `U` witness mean readings `k ↦ meanReading z (θ (W.idx k))`
are represented on `Z` by an injective continuous linear map `B : ℝ^U →L[ℝ] ℝ^U` and an offset
`c₀ : ℝ^U`. -/
theorem resolvedWitness_exists_injective_affine {U M : ℕ}
    {Z : Set (Fin U → ℝ)} {θ : Fin M → ℝ}
    (W : ResolvedWitness Z θ) (_hZ : Z.Nonempty) :
    ∃ (B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin U))
      (c₀ : EuclideanSpace ℝ (Fin U)),
      Function.Injective B ∧
      ∀ z ∈ Z, ∀ k : Fin U,
        (B (WithLp.toLp 2 z) + c₀) k = meanReading z (θ (W.idx k)) := by
  let B : EuclideanSpace ℝ (Fin U) →L[ℝ] EuclideanSpace ℝ (Fin U) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 (fun k : Fin U => ∑ j : Fin U with j.val ≤ k.val, v (W.σ j))
        map_add' := fun u v => by ext k; simp [Finset.sum_add_distrib]
        map_smul' := fun r v => by ext k; simp [Finset.mul_sum] }
  let c₀ : EuclideanSpace ℝ (Fin U) :=
    WithLp.toLp 2 (fun k : Fin U => -((k.val + 1 : ℝ) * θ (W.idx k)))
  have hB_inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hsum_zero : ∀ k : Fin U, ∑ j : Fin U with j.val ≤ k.val, v (W.σ j) = 0 := fun k =>
      congrArg (fun w : EuclideanSpace ℝ (Fin U) => w k) hv
    have hσ_zero : ∀ k : Fin U, v (W.σ k) = 0 := by
      intro k
      by_cases h : k.val = 0
      · have h0 := hsum_zero k
        have hfilt : (Finset.univ.filter fun j : Fin U => j.val ≤ k.val) = {k} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hj => Fin.ext (by omega), fun hj => by rw [hj]⟩
        rwa [hfilt, Finset.sum_singleton] at h0
      · let kp : Fin U := ⟨k.val - 1, by omega⟩
        have hk := hsum_zero k
        have hkp := hsum_zero kp
        have hsub : (Finset.univ.filter fun j : Fin U => j.val ≤ k.val) =
            insert k (Finset.univ.filter fun j : Fin U => j.val ≤ kp.val) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, kp]
          constructor
          · intro hj
            by_cases heq : j.val = k.val
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr (by omega)
          · rintro (rfl | hj)
            · exact le_rfl
            · omega
        have hnotmem : k ∉ (Finset.univ.filter fun j : Fin U => j.val ≤ kp.val) := by
          simp [kp]; omega
        rw [hsub, Finset.sum_insert hnotmem, hkp, add_zero] at hk
        exact hk
    ext i
    have := hσ_zero (W.σ.symm i)
    simpa using this
  refine ⟨B, c₀, hB_inj, fun z hz k => ?_⟩
  rw [resolved_mean_affine_eq W hz k]
  simp [B, c₀, sub_eq_add_neg]

/-- **Theorem `S-thm:base_deficiency` (full version on raw `M`-dimensional mean readings):**
Combines `V77BaseDeficiency.base_deficiency` with the exact Fisher–Neyman mutual zero-deficiency
equivalence between `rawGaussExp` and `gaussExp`. -/
theorem base_deficiency_raw_mean_full {Uf Uc Mf Mc : ℕ}
    (hUc_pos : 0 < Uc) (hUc_lt : Uc < Uf)
    {sf sc : ℝ} (hsf : 0 < sf) (hsc : 0 < sc)
    (Bf : EuclideanSpace ℝ (Fin Uf) →L[ℝ] EuclideanSpace ℝ (Fin Mf))
    (hBf : Function.Injective Bf)
    (cf : EuclideanSpace ℝ (Fin Mf))
    (Bc : EuclideanSpace ℝ (Fin Uc) →L[ℝ] EuclideanSpace ℝ (Fin Mc))
    (hBc : Function.Injective Bc)
    (cc : EuclideanSpace ℝ (Fin Mc))
    (A : EuclideanSpace ℝ (Fin Uf) →L[ℝ] EuclideanSpace ℝ (Fin Uc))
    (hsurj : Function.Surjective A)
    (F : Set (EuclideanSpace ℝ (Fin Uf)))
    (hcomp : IsCompact F) (hint : (interior F).Nonempty) :
    let D := Uf - Uc
    ∃ (c C : ℝ) (n₁ : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ n₁ ∧
      (∀ n : ℕ, 2 ≤ n →
        c * (Real.log n / n) ^ ((D : ℝ) / 2) ≤
          1 - deficiency (fun f => rawGaussExp sc Bc cc n (A f))
            (rawGaussExp sf Bf cf n) F ∧
        1 - deficiency (fun f => rawGaussExp sc Bc cc n (A f))
          (rawGaussExp sf Bf cf n) F ≤
          C * (Real.log n / n) ^ ((D : ℝ) / 2)) ∧
      (∀ n : ℕ, 1 ≤ n →
        deficiency (rawGaussExp sf Bf cf (n₁ * n))
          (fun f => rawGaussExp sc Bc cc n (A f)) F = 0) := by
  intro D
  have hF : F.Nonempty := hint.mono interior_subset
  rcases exists_sufficient_equiv hsf Bf hBf with ⟨Lf, hcovf, hsplitf⟩
  rcases exists_sufficient_equiv hsc Bc hBc with ⟨Lc, hcovc, hsplitc⟩
  rcases base_deficiency hUc_pos hUc_lt A hsurj Lf Lc F hcomp hint with
    ⟨c, C, n₁, hc, hC, hn₁, hpart1, hpart2⟩
  refine ⟨c, C, n₁, hc, hC, hn₁, fun n hn => ?_, fun n hn => ?_⟩
  · have hleft :
        deficiency (fun f => rawGaussExp sc Bc cc n (A f)) (rawGaussExp sf Bf cf n) F =
        deficiency (fun f => gaussExp Lc.toContinuousLinearMap n (A f)) (rawGaussExp sf Bf cf n) F :=
      deficiency_congr_left _ _ _ F hF
        (deficiency_eq_zero_of_exact _ _ F hF (projKernel Bc hBc cc) fun f _ =>
          rawGaussExp_bind_projKernel sc Bc hBc cc Lc.toContinuousLinearMap hcovc n (A f))
        (deficiency_eq_zero_of_exact _ _ F hF (liftKernel sc Bc hBc cc n) fun f _ =>
          gaussExp_bind_liftKernel sc Bc hBc cc Lc.toContinuousLinearMap hsplitc n (A f))
    have hright :
        deficiency (fun f => gaussExp Lc.toContinuousLinearMap n (A f)) (rawGaussExp sf Bf cf n) F =
        deficiency (fun f => gaussExp Lc.toContinuousLinearMap n (A f)) (gaussExp Lf.toContinuousLinearMap n) F :=
      deficiency_congr_right _ _ _ F hF
        (deficiency_raw_to_gauss_eq_zero sf Bf hBf cf Lf.toContinuousLinearMap hcovf n F hF)
        (deficiency_gauss_to_raw_eq_zero sf Bf hBf cf Lf.toContinuousLinearMap hsplitf n F hF)
    rw [hleft, hright]
    exact hpart1 n hn
  · have hleft :
        deficiency (rawGaussExp sf Bf cf (n₁ * n)) (fun f => rawGaussExp sc Bc cc n (A f)) F =
        deficiency (gaussExp Lf.toContinuousLinearMap (n₁ * n)) (fun f => rawGaussExp sc Bc cc n (A f)) F :=
      deficiency_congr_left _ _ _ F hF
        (deficiency_raw_to_gauss_eq_zero sf Bf hBf cf Lf.toContinuousLinearMap hcovf (n₁ * n) F hF)
        (deficiency_gauss_to_raw_eq_zero sf Bf hBf cf Lf.toContinuousLinearMap hsplitf (n₁ * n) F hF)
    have hright :
        deficiency (gaussExp Lf.toContinuousLinearMap (n₁ * n)) (fun f => rawGaussExp sc Bc cc n (A f)) F =
        deficiency (gaussExp Lf.toContinuousLinearMap (n₁ * n)) (fun f => gaussExp Lc.toContinuousLinearMap n (A f)) F :=
      deficiency_congr_right _ _ _ F hF
        (deficiency_eq_zero_of_exact _ _ F hF (projKernel Bc hBc cc) fun f _ =>
          rawGaussExp_bind_projKernel sc Bc hBc cc Lc.toContinuousLinearMap hcovc n (A f))
        (deficiency_eq_zero_of_exact _ _ F hF (liftKernel sc Bc hBc cc n) fun f _ =>
          gaussExp_bind_liftKernel sc Bc hBc cc Lc.toContinuousLinearMap hsplitc n (A f))
    rw [hleft, hright]
    exact hpart2 n hn

/-- **Theorem `S-thm:base_deficiency` (full version directly on raw `n × M` observations):**
Both parts (i) and (ii) hold directly for the raw i.i.d. `n`-sample reading experiments
`rawSampleExp sf Bf cf n` and `rawSampleExp sc Bc cc n`. -/
theorem base_deficiency_raw_full {Uf Uc Mf Mc : ℕ}
    (hUc_pos : 0 < Uc) (hUc_lt : Uc < Uf)
    {sf sc : ℝ} (hsf : 0 < sf) (hsc : 0 < sc)
    (Bf : EuclideanSpace ℝ (Fin Uf) →L[ℝ] EuclideanSpace ℝ (Fin Mf))
    (hBf : Function.Injective Bf)
    (cf : EuclideanSpace ℝ (Fin Mf))
    (Bc : EuclideanSpace ℝ (Fin Uc) →L[ℝ] EuclideanSpace ℝ (Fin Mc))
    (hBc : Function.Injective Bc)
    (cc : EuclideanSpace ℝ (Fin Mc))
    (A : EuclideanSpace ℝ (Fin Uf) →L[ℝ] EuclideanSpace ℝ (Fin Uc))
    (hsurj : Function.Surjective A)
    (F : Set (EuclideanSpace ℝ (Fin Uf)))
    (hcomp : IsCompact F) (hint : (interior F).Nonempty) :
    let D := Uf - Uc
    ∃ (c C : ℝ) (n₁ : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ n₁ ∧
      (∀ n : ℕ, 2 ≤ n →
        c * (Real.log n / n) ^ ((D : ℝ) / 2) ≤
          1 - deficiency (fun f => rawSampleExp sc Bc cc n (A f))
            (rawSampleExp sf Bf cf n) F ∧
        1 - deficiency (fun f => rawSampleExp sc Bc cc n (A f))
          (rawSampleExp sf Bf cf n) F ≤
          C * (Real.log n / n) ^ ((D : ℝ) / 2)) ∧
      (∀ n : ℕ, 1 ≤ n →
        deficiency (rawSampleExp sf Bf cf (n₁ * n))
          (fun f => rawSampleExp sc Bc cc n (A f)) F = 0) := by
  intro D
  have hF : F.Nonempty := hint.mono interior_subset
  rcases base_deficiency_raw_mean_full hUc_pos hUc_lt hsf hsc Bf hBf cf Bc hBc cc A hsurj F hcomp hint with
    ⟨c, C, n₁, hc, hC, hn₁, hpart1, hpart2⟩
  refine ⟨c, C, n₁, hc, hC, hn₁, fun n hn => ?_, fun n hn => ?_⟩
  · have hleft :
        deficiency (fun f => rawSampleExp sc Bc cc n (A f)) (rawSampleExp sf Bf cf n) F =
        deficiency (fun f => rawGaussExp sc Bc cc n (A f)) (rawSampleExp sf Bf cf n) F :=
      deficiency_congr_left _ _ _ F hF
        (deficiency_eq_zero_of_exact _ _ F hF (sampleMeanKernel Mc n) fun f _ =>
          rawSampleExp_bind_sampleMeanKernel sc Bc cc (by omega) (A f))
        (deficiency_eq_zero_of_exact _ _ F hF (sampleLiftKernel sc Mc n) fun f _ =>
          rawGaussExp_bind_sampleLiftKernel sc Bc cc (by omega) (A f))
    have hright :
        deficiency (fun f => rawGaussExp sc Bc cc n (A f)) (rawSampleExp sf Bf cf n) F =
        deficiency (fun f => rawGaussExp sc Bc cc n (A f)) (rawGaussExp sf Bf cf n) F :=
      deficiency_congr_right _ _ _ F hF
        (deficiency_sample_to_raw_eq_zero sf Bf cf (by omega) F hF)
        (deficiency_raw_to_sample_eq_zero sf Bf cf (by omega) F hF)
    rw [hleft, hright]
    exact hpart1 n hn
  · have hn1_mul : 1 ≤ n₁ * n := Nat.mul_pos (by omega) (by omega)
    have hleft :
        deficiency (rawSampleExp sf Bf cf (n₁ * n)) (fun f => rawSampleExp sc Bc cc n (A f)) F =
        deficiency (rawGaussExp sf Bf cf (n₁ * n)) (fun f => rawSampleExp sc Bc cc n (A f)) F :=
      deficiency_congr_left _ _ _ F hF
        (deficiency_sample_to_raw_eq_zero sf Bf cf hn1_mul F hF)
        (deficiency_raw_to_sample_eq_zero sf Bf cf hn1_mul F hF)
    have hright :
        deficiency (rawGaussExp sf Bf cf (n₁ * n)) (fun f => rawSampleExp sc Bc cc n (A f)) F =
        deficiency (rawGaussExp sf Bf cf (n₁ * n)) (fun f => rawGaussExp sc Bc cc n (A f)) F :=
      deficiency_congr_right _ _ _ F hF
        (deficiency_eq_zero_of_exact _ _ F hF (sampleMeanKernel Mc n) fun f _ =>
          rawSampleExp_bind_sampleMeanKernel sc Bc cc hn (A f))
        (deficiency_eq_zero_of_exact _ _ F hF (sampleLiftKernel sc Mc n) fun f _ =>
          rawGaussExp_bind_sampleLiftKernel sc Bc cc hn (A f))
    rw [hleft, hright]
    exact hpart2 n hn

end FullTheorem

end V77BaseDeficiencyFull
