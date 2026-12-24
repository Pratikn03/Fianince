import Mathlib

/-!
# Deficiency between billing bases (`S-thm:base_deficiency`)

Formalizes Theorem `thm:base_deficiency` from the Online Supplement
(`elevated_adaptive_ai/tex/Paper1_Elevated_Adaptive_AI_Online_Supplement.tex`, lines 3574–3703),
using namespace `V77BaseDeficiency`.

## Public declarations

### Section 1: Total variation distance and Le Cam deficiency
* `tvDist` — total variation distance `sup_{E measurable} |P(E) - Q(E)|` on probability measures.
* `tvDist_nonneg`, `tvDist_le_one`, `tvDist_self` — basic bounds and reflexivity.
* `one_sub_tvDist_le` — for every measurable `E`, `1 - tvDist P Q ≤ P.real E + Q.real Eᶜ`.
* `le_one_sub_tvDist_of_minorize` — common minorization on a measurable finite-measure set `N`
  lower-bounds `1 - tvDist P Q`.
* `deficiency` — Le Cam deficiency `inf_{T Markov} sup_{f ∈ F} tvDist (P_f.bind T) Q_f`.
* `deficiency_nonneg`, `deficiency_le_one` — range `[0, 1]`.
* `deficiency_eq_zero_of_exact` — exact simulation by a Markov kernel yields `deficiency = 0`.
* `le_one_sub_deficiency_of_kernel` — lower bound on `1 - deficiency` via one Markov kernel.
* `one_sub_deficiency_le_of_forall_kernel` — upper bound on `1 - deficiency` via all kernels.

### Section 2: Multivariate Gaussian experiments
* `stdGauss` — standard Gaussian `N(0, I_d)` on `EuclideanSpace ℝ (Fin d)`.
* `gaussExp` — linear-Gaussian experiment `N(μ, n⁻¹ L Lᵀ)` pushed forward from `stdGauss d`.
* `stdGauss_eq_withDensity` — exact Lebesgue density of `stdGauss d`.
* `gaussianReal_gt_le`, `gaussianReal_abs_gt_le` — 1D standard Gaussian Chernoff tail bounds.
* `stdGauss_norm_gt_le`, `gaussExp_tail_bound` — multivariate tail bounds.
* `gaussExp_minorize` — lower density bound for `gaussExp L n μ` on a bounded set `S`.
* `charFun_stdGauss`, `charFun_gaussExp` — characteristic functions.
* `exists_n1_and_factor` — existence of `n₁ ≥ 1` and `B` with `L_c L_cᵀ = n₁⁻¹ (A L_f)(A L_f)ᵀ + B Bᵀ`.
* `gaussExp_bind_exact` — exact Gaussian simulation kernel for part (ii).

### Section 3: Group-sum matrix, orthogonal decomposition, and resolved designs
* `groupSumMap` — coarse group-sum continuous linear map `A : ℝ^{U_f} →L[ℝ] ℝ^{U_c}`.
* `groupSumMap_surjective` — nonempty groups imply `A` is surjective.
* `ker_finrank_eq`, `ker_orth_finrank_eq` — `finrank (ker A) = U_f - U_c` and `finrank (ker A)ᗮ = U_c`.
* `ResolvedWitness` — resolved-design witness (no ties, constant ordering, separating rates).
* `resolved_mean_affine_eq` — each mean reading `∑ i, max (z i - θ m) 0` is affine on `Z`.
* `resolved_size_from_mean` — explicit affine left-inverse recovering sizes from mean readings.

### Section 4: Main theorem (`S-thm:base_deficiency`)
* `base_deficiency_part_ii` — `∃ n₁ ≥ 1, ∀ n ≥ 1, deficiency (E_f^{n₁ n}) (E_c^n) F = 0`.
* `base_deficiency_upper` — `∃ C > 0, ∀ n ≥ 2, 1 - deficiency (E_c^n) (E_f^n) F ≤ C (log n / n)^{D/2}`.
* `base_deficiency_lower` — `∃ c > 0, ∀ n ≥ 2, c (log n / n)^{D/2} ≤ 1 - deficiency (E_c^n) (E_f^n) F`.
* `base_deficiency` — combined statement of (i) and (ii).

## Differences from print
1. The main theorem `base_deficiency` is stated directly on the sufficient linear-Gaussian
   experiments `gaussExp L_f n f` (`N(f, Σ_f/n)`) and `gaussExp L_c n (A f)` (`N(A f, Σ_c/n)`),
   with `Σ_f = L_f L_fᵀ` and `Σ_c = L_c L_cᵀ` for arbitrary continuous linear equivalences
   `L_f : ℝ^{U_f} ≃L[ℝ] ℝ^{U_f}` and `L_c : ℝ^{U_c} ≃L[ℝ] ℝ^{U_c}`, rather than on the raw
   `M`-dimensional reading vectors `N(μ(z), (s²/n) I_M)`. The sufficiency reduction step (showing
   that under a resolved design each mean reading is affine in the sizes and uniquely determines
   them via an explicit affine left-inverse) is proved separately in `resolved_mean_affine_eq` and
   `resolved_size_from_mean`. The Fisher–Neyman equivalence between the raw `M`-dimensional
   Gaussian vector and its sufficient statistic is not formalized separately.
2. `F` is assumed `IsCompact F ∧ (interior F).Nonempty` in `EuclideanSpace ℝ (Fin U_f)`; positivity
   of coordinates `F ⊂ (0, ∞)^{U_f}` is not needed for the Gaussian deficiency proof (it is only
   used for the billing-base interpretation of sizes).
3. In part (ii), the conclusion holds for every `n : ℕ` with `1 ≤ n` (in the paper `n` is a
   positive integer sample size, though the theorem displays "for every `n`" right after "for `n≥2`").
4. `A` is allowed to be any surjective continuous linear map `ℝ^{U_f} →L[ℝ] ℝ^{U_c}` in the main
   theorem, which strictly generalizes the group-sum matrix `groupSumMap g` for any surjection
   `g : Fin U_f → Fin U_c` (whose surjectivity is proved in `groupSumMap_surjective`).
5. `base_deficiency_lower` assumes `0 < Uc` and `Uc < Uf` explicitly (matching the print's
   `U_c < U_f` nonempty coarse groups, so `D = U_f - U_c ≥ 1`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

noncomputable section

namespace V77BaseDeficiency

/-! ## Section 1: Total variation distance and Le Cam deficiency -/

section TVAndDeficiency

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Total variation distance `sup_{E measurable} |P(E) - Q(E)|` in `[0, 1]`. -/
def tvDist (P Q : Measure β) : ℝ :=
  sSup {r : ℝ | ∃ E : Set β, MeasurableSet E ∧ r = |P.real E - Q.real E|}

private lemma tvDist_set_nonempty (P Q : Measure β) :
    {r : ℝ | ∃ E : Set β, MeasurableSet E ∧ r = |P.real E - Q.real E|}.Nonempty :=
  ⟨0, ∅, MeasurableSet.empty, by simp⟩

private lemma tvDist_set_bddAbove (P Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    BddAbove {r : ℝ | ∃ E : Set β, MeasurableSet E ∧ r = |P.real E - Q.real E|} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨E, _, rfl⟩
  have hP0 : 0 ≤ P.real E := measureReal_nonneg
  have hQ0 : 0 ≤ Q.real E := measureReal_nonneg
  have hP1 : P.real E ≤ 1 := by
    calc P.real E ≤ P.real univ := measureReal_mono (subset_univ E)
      _ = 1 := by simp
  have hQ1 : Q.real E ≤ 1 := by
    calc Q.real E ≤ Q.real univ := measureReal_mono (subset_univ E)
      _ = 1 := by simp
  rw [abs_le]
  constructor <;> linarith

lemma tvDist_nonneg (P Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ tvDist P Q :=
  le_csSup_of_le (tvDist_set_bddAbove P Q) ⟨∅, MeasurableSet.empty, by simp⟩ le_rfl

lemma tvDist_le_one (P Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist P Q ≤ 1 := by
  refine csSup_le (tvDist_set_nonempty P Q) ?_
  rintro _ ⟨E, _, rfl⟩
  have hP0 : 0 ≤ P.real E := measureReal_nonneg
  have hQ0 : 0 ≤ Q.real E := measureReal_nonneg
  have hP1 : P.real E ≤ 1 := by
    calc P.real E ≤ P.real univ := measureReal_mono (subset_univ E)
      _ = 1 := by simp
  have hQ1 : Q.real E ≤ 1 := by
    calc Q.real E ≤ Q.real univ := measureReal_mono (subset_univ E)
      _ = 1 := by simp
  rw [abs_le]
  constructor <;> linarith

lemma tvDist_self (P : Measure β) [IsProbabilityMeasure P] :
    tvDist P P = 0 := by
  apply le_antisymm _ (tvDist_nonneg P P)
  refine csSup_le (tvDist_set_nonempty P P) ?_
  rintro _ ⟨E, _, rfl⟩
  simp

lemma one_sub_tvDist_le (P Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {E : Set β} (hE : MeasurableSet E) :
    1 - tvDist P Q ≤ P.real E + Q.real Eᶜ := by
  have hsub : Q.real E - P.real E ≤ tvDist P Q := by
    calc Q.real E - P.real E
        ≤ |P.real E - Q.real E| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ tvDist P Q := le_csSup (tvDist_set_bddAbove P Q) ⟨E, hE, rfl⟩
  have hcompl : Q.real E + Q.real Eᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hE]
    simp
  linarith

/-- Common minorization on a measurable finite-measure set `N` lower-bounds `1 - tvDist P Q`. -/
lemma le_one_sub_tvDist_of_minorize (P Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {μ : Measure β} {N : Set β} {c₀ : ℝ}
    (hN : MeasurableSet N) (hNfin : μ N ≠ ∞)
    (hP : ∀ A : Set β, MeasurableSet A → c₀ * μ.real (N ∩ A) ≤ P.real A)
    (hQ : ∀ A : Set β, MeasurableSet A → c₀ * μ.real (N ∩ A) ≤ Q.real A) :
    c₀ * μ.real N ≤ 1 - tvDist P Q := by
  have htv : tvDist P Q ≤ 1 - c₀ * μ.real N := by
    refine csSup_le (tvDist_set_nonempty P Q) ?_
    rintro _ ⟨E, hE, rfl⟩
    have hfin1 : μ (N ∩ E) ≠ ∞ := ne_top_of_le_ne_top hNfin (measure_mono inter_subset_left)
    have hfin2 : μ (N ∩ Eᶜ) ≠ ∞ := ne_top_of_le_ne_top hNfin (measure_mono inter_subset_left)
    have hsplit : μ.real (N ∩ E) + μ.real (N ∩ Eᶜ) = μ.real N := by
      have hunion : (N ∩ E) ∪ (N ∩ Eᶜ) = N := by ext x; simp [em]
      have hdisj : Disjoint (N ∩ E) (N ∩ Eᶜ) :=
        disjoint_iff_inter_eq_empty.mpr (by
          ext x
          simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
          tauto)
      rw [← measureReal_union hdisj (hN.inter hE.compl) hfin1 hfin2, hunion]
    have h1 : P.real E - Q.real E ≤ 1 - c₀ * μ.real N := by
      have hPE : P.real E + P.real Eᶜ = 1 := by
        rw [measureReal_add_measureReal_compl hE]; simp
      have h1P := hP Eᶜ hE.compl
      have h1Q := hQ E hE
      have hsum : c₀ * μ.real N = c₀ * μ.real (N ∩ Eᶜ) + c₀ * μ.real (N ∩ E) := by
        rw [← hsplit]; ring
      linarith
    have h2 : Q.real E - P.real E ≤ 1 - c₀ * μ.real N := by
      have hQE : Q.real E + Q.real Eᶜ = 1 := by
        rw [measureReal_add_measureReal_compl hE]; simp
      have h1Q := hQ Eᶜ hE.compl
      have h1P := hP E hE
      have hsum : c₀ * μ.real N = c₀ * μ.real (N ∩ Eᶜ) + c₀ * μ.real (N ∩ E) := by
        rw [← hsplit]; ring
      linarith
    exact abs_sub_le_iff.mpr ⟨h1, h2⟩
  linarith

/-- Binding a probability measure by a Markov kernel yields a probability measure. -/
instance instIsProbabilityMeasureBind (P : Measure α) [IsProbabilityMeasure P]
    (T : Kernel α β) [IsMarkovKernel T] :
    IsProbabilityMeasure (P.bind T) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ T.measurable.aemeasurable]
  simp

/-- Le Cam deficiency `δ(E, G) = inf_{T Markov} sup_{f ∈ F} TV(T P^E_f, P^G_f)`. -/
def deficiency {Θ : Type*} (E : Θ → Measure α) (G : Θ → Measure β) (F : Set Θ) : ℝ :=
  sInf {r : ℝ | ∃ T : Kernel α β, IsMarkovKernel T ∧
    r = sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E f).bind T) (G f)}}

private lemma deficiency_set_nonempty {Θ : Type*} [Nonempty β]
    (E : Θ → Measure α) (G : Θ → Measure β) (F : Set Θ) :
    {r : ℝ | ∃ T : Kernel α β, IsMarkovKernel T ∧
      r = sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E f).bind T) (G f)}}.Nonempty := by
  let b₀ : β := Classical.arbitrary β
  let T : Kernel α β := Kernel.const α (Measure.dirac b₀)
  exact ⟨_, T, inferInstance, rfl⟩

private lemma sup_tv_nonneg {Θ : Type*} (E : Θ → Measure α) (G : Θ → Measure β)
    (F : Set Θ) (hF : F.Nonempty) (T : Kernel α β) [IsMarkovKernel T]
    [∀ f, IsProbabilityMeasure (E f)] [∀ f, IsProbabilityMeasure (G f)] :
    0 ≤ sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E f).bind T) (G f)} := by
  rcases hF with ⟨f₀, hf₀⟩
  have hbdd : BddAbove {t : ℝ | ∃ f ∈ F, t = tvDist ((E f).bind T) (G f)} :=
    ⟨1, by rintro _ ⟨f, _, rfl⟩; exact tvDist_le_one _ _⟩
  exact le_csSup_of_le hbdd ⟨f₀, hf₀, rfl⟩ (tvDist_nonneg _ _)

private lemma sup_tv_le_one {Θ : Type*} (E : Θ → Measure α) (G : Θ → Measure β)
    (F : Set Θ) (hF : F.Nonempty) (T : Kernel α β) [IsMarkovKernel T]
    [∀ f, IsProbabilityMeasure (E f)] [∀ f, IsProbabilityMeasure (G f)] :
    sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E f).bind T) (G f)} ≤ 1 := by
  rcases hF with ⟨f₀, hf₀⟩
  refine csSup_le ⟨_, f₀, hf₀, rfl⟩ ?_
  rintro _ ⟨f, _, rfl⟩
  exact tvDist_le_one _ _

lemma deficiency_nonneg {Θ : Type*} [Nonempty β]
    (E : Θ → Measure α) (G : Θ → Measure β) (F : Set Θ) (hF : F.Nonempty)
    [∀ f, IsProbabilityMeasure (E f)] [∀ f, IsProbabilityMeasure (G f)] :
    0 ≤ deficiency E G F := by
  refine le_csInf (deficiency_set_nonempty E G F) ?_
  rintro _ ⟨T, hT, rfl⟩
  haveI : IsMarkovKernel T := hT
  exact sup_tv_nonneg E G F hF T

lemma deficiency_le_one {Θ : Type*} [Nonempty β]
    (E : Θ → Measure α) (G : Θ → Measure β) (F : Set Θ) (hF : F.Nonempty)
    [∀ f, IsProbabilityMeasure (E f)] [∀ f, IsProbabilityMeasure (G f)] :
    deficiency E G F ≤ 1 := by
  rcases deficiency_set_nonempty E G F with ⟨r, T, hT, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ T : Kernel α β, IsMarkovKernel T ∧
      r = sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E f).bind T) (G f)}} :=
    ⟨0, by rintro _ ⟨T', hT', rfl⟩; haveI := hT'; exact sup_tv_nonneg E G F hF T'⟩
  haveI : IsMarkovKernel T := hT
  exact csInf_le_of_le hbdd ⟨T, hT, rfl⟩ (sup_tv_le_one E G F hF T)

lemma deficiency_eq_zero_of_exact {Θ : Type*} [Nonempty β]
    (E : Θ → Measure α) (G : Θ → Measure β) (F : Set Θ) (hF : F.Nonempty)
    [∀ f, IsProbabilityMeasure (E f)] [∀ f, IsProbabilityMeasure (G f)]
    (T : Kernel α β) [IsMarkovKernel T]
    (hT : ∀ f ∈ F, (E f).bind T = G f) :
    deficiency E G F = 0 := by
  apply le_antisymm _ (deficiency_nonneg E G F hF)
  have hbdd : BddBelow {r : ℝ | ∃ T' : Kernel α β, IsMarkovKernel T' ∧
      r = sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E f).bind T') (G f)}} :=
    ⟨0, by rintro _ ⟨T', hT', rfl⟩; haveI := hT'; exact sup_tv_nonneg E G F hF T'⟩
  have hsup : sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E f).bind T) (G f)} = 0 := by
    apply le_antisymm _ (sup_tv_nonneg E G F hF T)
    rcases hF with ⟨f₀, hf₀⟩
    refine csSup_le ⟨_, f₀, hf₀, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [hT f hf, tvDist_self]
  exact csInf_le_of_le hbdd ⟨T, inferInstance, hsup.symm⟩ le_rfl

lemma le_one_sub_deficiency_of_kernel {Θ : Type*} [Nonempty β]
    (E : Θ → Measure α) (G : Θ → Measure β) (F : Set Θ) (hF : F.Nonempty)
    [∀ f, IsProbabilityMeasure (E f)] [∀ f, IsProbabilityMeasure (G f)]
    (T : Kernel α β) [IsMarkovKernel T] {c : ℝ}
    (hc : ∀ f ∈ F, c ≤ 1 - tvDist ((E f).bind T) (G f)) :
    c ≤ 1 - deficiency E G F := by
  have hsup : sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E f).bind T) (G f)} ≤ 1 - c := by
    rcases hF with ⟨f₀, hf₀⟩
    refine csSup_le ⟨_, f₀, hf₀, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    linarith [hc f hf]
  have hbdd : BddBelow {r : ℝ | ∃ T' : Kernel α β, IsMarkovKernel T' ∧
      r = sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E f).bind T') (G f)}} :=
    ⟨0, by rintro _ ⟨T', hT', rfl⟩; haveI := hT'; exact sup_tv_nonneg E G F hF T'⟩
  have hd : deficiency E G F ≤ 1 - c :=
    csInf_le_of_le hbdd ⟨T, inferInstance, rfl⟩ hsup
  linarith

lemma one_sub_deficiency_le_of_forall_kernel {Θ : Type*} [Nonempty β]
    (E : Θ → Measure α) (G : Θ → Measure β) (F : Set Θ) (hF : F.Nonempty)
    [∀ f, IsProbabilityMeasure (E f)] [∀ f, IsProbabilityMeasure (G f)]
    {C : ℝ}
    (hC : ∀ (T : Kernel α β), IsMarkovKernel T →
      1 - sSup {t : ℝ | ∃ f ∈ F, t = tvDist ((E f).bind T) (G f)} ≤ C) :
    1 - deficiency E G F ≤ C := by
  have hd : 1 - C ≤ deficiency E G F := by
    refine le_csInf (deficiency_set_nonempty E G F) ?_
    rintro _ ⟨T, hT, rfl⟩
    linarith [hC T hT]
  linarith

end TVAndDeficiency

/-! ## Section 2: Multivariate standard Gaussian and linear-Gaussian experiments -/

section MultivariateGaussian

/-- Standard Gaussian `N(0, I_d)` on `EuclideanSpace ℝ (Fin d)`. -/
def stdGauss (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (MeasurableEquiv.toLp 2 (Fin d → ℝ))

instance instIsProbabilityMeasureStdGauss (d : ℕ) :
    IsProbabilityMeasure (stdGauss d) := by
  constructor
  unfold stdGauss
  rw [Measure.map_apply (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable MeasurableSet.univ,
      preimage_univ, measure_univ]

/-- Linear-Gaussian experiment `N(μ, n⁻¹ L Lᵀ)` on `EuclideanSpace ℝ (Fin d)`. -/
def gaussExp {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (n : ℕ) (μ : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGauss d).map fun z => μ + (√(n : ℝ))⁻¹ • L z

instance instIsProbabilityMeasureGaussExp {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (n : ℕ) (μ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (gaussExp L n μ) := by
  constructor
  unfold gaussExp
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) => μ + (√(n : ℝ))⁻¹ • L z) := by
    fun_prop
  rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]

/-- 1D Chernoff tail bound for a standard normal variable: `P(Z > t) ≤ exp(-t²/2)` for `t ≥ 0`. -/
lemma gaussianReal_gt_le {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real (Ioi t) ≤ Real.exp (-t ^ 2 / 2) := by
  have hmgf : ∫ x, Real.exp (t * x) ∂(gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
    simp [mgf] at h
    exact h
  have hint : Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  have hmarkov : Real.exp (t ^ 2) * (gaussianReal 0 1).real (Ioi t) ≤
      ∫ x, Real.exp (t * x) ∂(gaussianReal 0 1) := by
    calc Real.exp (t ^ 2) * (gaussianReal 0 1).real (Ioi t)
        = ∫ _ in Ioi t, Real.exp (t ^ 2) ∂(gaussianReal 0 1) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Ioi t, Real.exp (t * x) ∂(gaussianReal 0 1) := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn
              measurableSet_Ioi fun x hx => ?_
            apply Real.exp_le_exp.mpr
            have : t < x := hx
            nlinarith
      _ ≤ ∫ x, Real.exp (t * x) ∂(gaussianReal 0 1) :=
            setIntegral_le_integral hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  rw [hmgf] at hmarkov
  have hpos : 0 < Real.exp (t ^ 2) := Real.exp_pos _
  have : (gaussianReal 0 1).real (Ioi t) ≤ Real.exp (t ^ 2 / 2) / Real.exp (t ^ 2) :=
    (le_div_iff₀' hpos).mpr hmarkov
  calc (gaussianReal 0 1).real (Ioi t)
      ≤ Real.exp (t ^ 2 / 2) / Real.exp (t ^ 2) := this
    _ = Real.exp (-t ^ 2 / 2) := by rw [← Real.exp_sub]; congr 1; ring

/-- Two-sided 1D standard Gaussian tail bound: `P(|Z| > t) ≤ 2 exp(-t²/2)` for `t ≥ 0`. -/
lemma gaussianReal_abs_gt_le {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x : ℝ | t < |x|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  have hset : {x : ℝ | t < |x|} = Ioi t ∪ {x : ℝ | t < -x} := by
    ext x; simp [lt_abs]
  have hneg : (gaussianReal 0 1).real {x : ℝ | t < -x} = (gaussianReal 0 1).real (Ioi t) := by
    have hmap : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    calc (gaussianReal 0 1).real {x : ℝ | t < -x}
        = (gaussianReal 0 1).real (Neg.neg ⁻¹' Ioi t) := rfl
      _ = ((gaussianReal 0 1).map Neg.neg).real (Ioi t) := by
            rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
      _ = (gaussianReal 0 1).real (Ioi t) := by rw [hmap]
  calc (gaussianReal 0 1).real {x : ℝ | t < |x|}
      ≤ (gaussianReal 0 1).real (Ioi t) + (gaussianReal 0 1).real {x : ℝ | t < -x} := by
          rw [hset]; exact measureReal_union_le _ _
    _ = 2 * (gaussianReal 0 1).real (Ioi t) := by rw [hneg]; ring
    _ ≤ 2 * Real.exp (-t ^ 2 / 2) := by linarith [gaussianReal_gt_le ht]

/-- Tail bound for the standard Gaussian `N(0, I_d)` in Euclidean norm. -/
lemma stdGauss_norm_gt_le (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (stdGauss d).real {z : EuclideanSpace ℝ (Fin d) | r < ‖z‖} ≤
      2 * (d : ℝ) * Real.exp (-(r ^ 2) / (2 * max (d : ℝ) 1)) := by
  by_cases hd : d = 0
  · subst hd
    have hempty : {z : EuclideanSpace ℝ (Fin 0) | r < ‖z‖} = ∅ := by
      ext z; simp [Subsingleton.elim z 0, hr]
    rw [hempty, measureReal_empty]
    simp
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hmax : max (d : ℝ) 1 = (d : ℝ) :=
    max_eq_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)
  rw [hmax]
  let t : ℝ := r / √(d : ℝ)
  have ht : 0 ≤ t := div_nonneg hr (Real.sqrt_nonneg _)
  have hsub : {z : EuclideanSpace ℝ (Fin d) | r < ‖z‖} ⊆
      ⋃ i : Fin d, {z : EuclideanSpace ℝ (Fin d) | t < |z i|} := by
    intro z hz
    simp only [mem_setOf_eq] at hz
    by_contra h
    simp only [mem_iUnion, mem_setOf_eq, not_exists, not_lt] at h
    have hsq : ‖z‖ ^ 2 ≤ r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin d, ‖z i‖ ^ 2
          ≤ ∑ _i : Fin d, t ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
        _ = (d : ℝ) * t ^ 2 := by simp
        _ = r ^ 2 := by
              simp only [t, div_pow, Real.sq_sqrt hdpos.le]
              field_simp
    nlinarith [norm_nonneg z]
  calc (stdGauss d).real {z | r < ‖z‖}
      ≤ (stdGauss d).real (⋃ i : Fin d, {z | t < |z i|}) := measureReal_mono hsub
    _ ≤ ∑ i : Fin d, (stdGauss d).real {z | t < |z i|} := measureReal_iUnion_fintype_le _
    _ = ∑ _i : Fin d, (gaussianReal 0 1).real {x : ℝ | t < |x|} := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold stdGauss
          have hmi : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | t < |z i|} :=
            measurableSet_lt measurable_const
              (continuous_abs.comp (EuclideanSpace.proj i).continuous).measurable
          rw [map_measureReal_apply (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable hmi]
          have hpre : (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹' {z | t < |z i|} =
              Function.eval i ⁻¹' {x : ℝ | t < |x|} := by
            ext x; simp
          rw [hpre]
          have hm : MeasurableSet {x : ℝ | t < |x|} :=
            measurableSet_lt measurable_const continuous_abs.measurable
          rw [← map_measureReal_apply (measurable_pi_apply i) hm]
          have hmp : (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (Function.eval i) =
              gaussianReal 0 1 :=
            (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).map_eq
          rw [hmp]
    _ = (d : ℝ) * (gaussianReal 0 1).real {x : ℝ | t < |x|} := by simp
    _ ≤ (d : ℝ) * (2 * Real.exp (-t ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (gaussianReal_abs_gt_le ht) hdpos.le
    _ = 2 * (d : ℝ) * Real.exp (-(r ^ 2) / (2 * (d : ℝ))) := by
          simp only [t, div_pow, Real.sq_sqrt hdpos.le]
          ring_nf

/-- Tail bound for `gaussExp L n μ`:
`P(‖Y - μ‖ > R) ≤ 2d exp(-n R² / (2 max(d,1) max(‖L‖,1)²))`. -/
lemma gaussExp_tail_bound {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {n : ℕ} (hn : 1 ≤ n) (μ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R) :
    (gaussExp L n μ).real {y | R < ‖y - μ‖} ≤
      2 * (d : ℝ) *
        Real.exp (-(n : ℝ) * R ^ 2 / (2 * max (d : ℝ) 1 * max ‖L‖ 1 ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL_pos : 0 < max ‖L‖ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  let r : ℝ := √(n : ℝ) * R / max ‖L‖ 1
  have hr : 0 ≤ r := by positivity
  have hsub : (fun z => μ + (√(n : ℝ))⁻¹ • L z) ⁻¹' {y | R < ‖y - μ‖} ⊆
      {z | r < ‖z‖} := by
    intro z hz
    simp only [mem_preimage, mem_setOf_eq, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at hz
    simp only [mem_setOf_eq, r]
    rw [div_lt_iff₀ hL_pos]
    have h1 : ‖L z‖ ≤ max ‖L‖ 1 * ‖z‖ :=
      (L.le_opNorm z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h2 : √(n : ℝ) * R < ‖L z‖ := by
      have := mul_lt_mul_of_pos_left hz hsqrt_pos
      rwa [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at this
    linarith
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) => μ + (√(n : ℝ))⁻¹ • L z) := by
    fun_prop
  have hset : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | R < ‖y - μ‖} :=
    measurableSet_lt measurable_const
      (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
  calc (gaussExp L n μ).real {y | R < ‖y - μ‖}
      = (stdGauss d).real ((fun z => μ + (√(n : ℝ))⁻¹ • L z) ⁻¹' {y | R < ‖y - μ‖}) := by
          unfold gaussExp; exact map_measureReal_apply hm hset
    _ ≤ (stdGauss d).real {z | r < ‖z‖} := measureReal_mono hsub
    _ ≤ 2 * (d : ℝ) * Real.exp (-(r ^ 2) / (2 * max (d : ℝ) 1)) := stdGauss_norm_gt_le d hr
    _ = 2 * (d : ℝ) * Real.exp (-(n : ℝ) * R ^ 2 / (2 * max (d : ℝ) 1 * max ‖L‖ 1 ^ 2)) := by
          congr 2
          simp only [r, div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
          ring

private lemma measure_image_add_left_local {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (s : Set (EuclideanSpace ℝ (Fin d))) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) ((fun y => a + y) '' s) = volume s := by
  have heq : (fun y => a + y) '' s = (fun y => (-a) + y) ⁻¹' s := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; simpa using hz
    · intro hy; exact ⟨(-a) + y, hy, by simp⟩
  rw [heq]
  exact measure_preimage_add volume (-a) s

private lemma lintegral_pi_prod_eq_prod :
    ∀ {d : ℕ} (g : Fin d → ℝ → ℝ≥0∞), (∀ i, Measurable (g i)) →
      ∫⁻ x : Fin d → ℝ, (∏ i : Fin d, g i (x i)) ∂volume =
        ∏ i : Fin d, ∫⁻ y : ℝ, g i y ∂volume
  | 0, _, _ => by
      change ∫⁻ _x : Fin 0 → ℝ, (1 : ℝ≥0∞) ∂(Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) = 1
      rw [lintegral_const, one_mul, Measure.pi_univ]
      simp
  | d + 1, g, hg => by
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ)) 0).symm
      change ∫⁻ x : Fin (d + 1) → ℝ, (∏ i : Fin (d + 1), g i (x i))
          ∂(Measure.pi fun _ : Fin (d + 1) => (volume : Measure ℝ)) = _
      rw [← hmp.lintegral_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm.measurableEmbedding]
      have hsplit : ∀ p : ℝ × (Fin d → ℝ),
          ∏ i : Fin (d + 1), g i
            (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm p) i) =
          g 0 p.1 * ∏ j : Fin d, g j.succ (p.2 j) := by
        intro p
        rw [Fin.prod_univ_succ]
        simp
      simp_rw [hsplit]
      rw [lintegral_prod_mul (f := g 0) (g := fun y : Fin d → ℝ => ∏ j : Fin d, g j.succ (y j))
        (hg 0).aemeasurable
        (Finset.measurable_prod _ fun j _ => (hg j.succ).comp (measurable_pi_apply j)).aemeasurable]
      have hpi_eq : (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) = (volume : Measure (Fin d → ℝ)) := rfl
      rw [hpi_eq, lintegral_pi_prod_eq_prod (fun j => g j.succ) (fun j => hg j.succ), Fin.prod_univ_succ]

/-- Product of `withDensity` measures equals `withDensity` of the product density. -/
private lemma pi_withDensity_eq {d : ℕ} (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((volume : Measure ℝ).withDensity f)] :
    (Measure.pi fun _ : Fin d => (volume : Measure ℝ).withDensity f) =
      (volume : Measure (Fin d → ℝ)).withDensity (fun x => ∏ i : Fin d, f (x i)) := by
  refine Measure.pi_eq (μ := fun _ : Fin d => (volume : Measure ℝ).withDensity f) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod : ∫⁻ x in Set.univ.pi s, (∏ i : Fin d, f (x i)) ∂volume =
      ∏ i : Fin d, ∫⁻ y in s i, f y ∂volume := by
    have h1 : ∀ x : Fin d → ℝ,
        (Set.univ.pi s).indicator (fun x => ∏ i : Fin d, f (x i)) x =
          ∏ i : Fin d, (s i).indicator f (x i) := by
      intro x
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Set.indicator_of_mem (hx i (mem_univ i))]
      · rw [Set.indicator_of_notMem hx]
        simp only [mem_univ_pi, not_forall] at hx
        rcases hx with ⟨i, hi⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi f)).symm
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    simp_rw [h1]
    rw [lintegral_pi_prod_eq_prod (fun i y => (s i).indicator f y) (fun i => hf.indicator (hs i))]
    refine Finset.prod_congr rfl fun i _ => lintegral_indicator (hs i) f
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ => (withDensity_apply f (hs i)).symm

/-- Exact Lebesgue density of `stdGauss d` on `EuclideanSpace ℝ (Fin d)`. -/
lemma stdGauss_eq_withDensity (d : ℕ) :
    stdGauss d = volume.withDensity (fun z : EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2))) := by
  have h1 : gaussianReal 0 1 = (volume : Measure ℝ).withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  haveI : IsProbabilityMeasure ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    rw [← h1]; infer_instance
  have hpi : (Measure.pi fun _ : Fin d => gaussianReal 0 1) =
      (volume : Measure (Fin d → ℝ)).withDensity (fun x => ∏ i : Fin d, gaussianPDF 0 1 (x i)) := by
    conv_lhs => arg 1; ext i; rw [h1]
    exact pi_withDensity_eq (gaussianPDF 0 1) (measurable_gaussianPDF 0 1)
  ext s hs
  unfold stdGauss
  rw [Measure.map_apply (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable hs,
      hpi, withDensity_apply _ ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable hs),
      withDensity_apply _ hs]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpdf : ∀ z : EuclideanSpace ℝ (Fin d),
      ∏ i : Fin d, gaussianPDF 0 1 (z i) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) := by
    intro z
    simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum]
    have hpow : ((√(2 * Real.pi))⁻¹) ^ d = (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
      have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
      rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
          ← Real.rpow_neg hpos.le]
      congr 1; ring
    have hsum : ∑ i : Fin d, -(z i) ^ 2 / 2 = -‖z‖ ^ 2 / 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
    rw [hpow, hsum]
  calc ∫⁻ x in (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹' s,
          ∏ i : Fin d, gaussianPDF 0 1 (x i) ∂volume
      = ∫⁻ x in (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm '' s,
          ∏ i : Fin d, gaussianPDF 0 1 (x i) ∂volume := by
          have himg : (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ⁻¹' s =
              (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm '' s := by
            ext x
            exact ⟨fun hx => ⟨MeasurableEquiv.toLp 2 (Fin d → ℝ) x, hx, rfl⟩,
              fun h => by rcases h with ⟨z, hz, hzx⟩; change x ∈ _ at *; rw [← hzx]; exact hz⟩
          rw [himg]
    _ = ∫⁻ z in s, ∏ i : Fin d, gaussianPDF 0 1 (z i) ∂volume :=
          (hmp.setLIntegral_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
            (fun x => ∏ i : Fin d, gaussianPDF 0 1 (x i)) s).symm
    _ = ∫⁻ z in s,
          ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) ∂volume := by
          refine lintegral_congr fun z => hpdf z

/-- Lower density bound for `gaussExp L n μ` on any measurable set `A` intersected with
a measurable set `S` on which `‖y - μ‖ ≤ r`. -/
lemma gaussExp_minorize {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {n : ℕ} (hn : 1 ≤ n) (μ : EuclideanSpace ℝ (Fin d))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSmeas : MeasurableSet S) {r : ℝ}
    (hS : ∀ y ∈ S, ‖y - μ‖ ≤ r)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    (n : ℝ) ^ ((d : ℝ) / 2) * |L.toLinearEquiv.det.val|⁻¹ *
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      Real.exp (-(n : ℝ) * ‖L.symm.toContinuousLinearMap‖ ^ 2 * r ^ 2 / 2) *
      volume.real (S ∩ A) ≤ (gaussExp L.toContinuousLinearMap n μ).real A := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z => μ + (√(n : ℝ))⁻¹ • L z
  let Tinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => √(n : ℝ) • L.symm (y - μ)
  have hSA_sub : T ⁻¹' (S ∩ A) ⊆ T ⁻¹' A := preimage_mono inter_subset_right
  have hlow : ∀ z ∈ T ⁻¹' (S ∩ A),
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        Real.exp (-(n : ℝ) * ‖L.symm.toContinuousLinearMap‖ ^ 2 * r ^ 2 / 2) ≤
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2) := by
    intro z hz
    have hmem : T z ∈ S := hz.1
    have hdist : ‖T z - μ‖ ≤ r := hS (T z) hmem
    have hz_eq : z = √(n : ℝ) • L.symm (T z - μ) := by
      simp [T, smul_smul, mul_inv_cancel₀ hsqrt_pos.ne']
    have hz_norm : ‖z‖ ≤ √(n : ℝ) * ‖L.symm.toContinuousLinearMap‖ * r := by
      calc ‖z‖ = ‖√(n : ℝ) • L.symm (T z - μ)‖ := by conv_lhs => rw [hz_eq]
        _ = √(n : ℝ) * ‖L.symm.toContinuousLinearMap (T z - μ)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsqrt_pos.le]
              rfl
        _ ≤ √(n : ℝ) * (‖L.symm.toContinuousLinearMap‖ * ‖T z - μ‖) :=
              mul_le_mul_of_nonneg_left (L.symm.toContinuousLinearMap.le_opNorm _) hsqrt_pos.le
        _ ≤ √(n : ℝ) * (‖L.symm.toContinuousLinearMap‖ * r) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hdist (norm_nonneg _)) hsqrt_pos.le
        _ = √(n : ℝ) * ‖L.symm.toContinuousLinearMap‖ * r := by ring
    have hz_sq : ‖z‖ ^ 2 ≤ (n : ℝ) * ‖L.symm.toContinuousLinearMap‖ ^ 2 * r ^ 2 := by
      calc ‖z‖ ^ 2
          ≤ (√(n : ℝ) * ‖L.symm.toContinuousLinearMap‖ * r) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
        _ = (n : ℝ) * ‖L.symm.toContinuousLinearMap‖ ^ 2 * r ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hn_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hvol_pre : ∀ (B : Set (EuclideanSpace ℝ (Fin d))),
      volume (T ⁻¹' B) =
        ENNReal.ofReal ((n : ℝ) ^ ((d : ℝ) / 2) * |L.toLinearEquiv.det.val|⁻¹) * volume B := by
    intro B
    have hTpre : T ⁻¹' B = Tinv '' B := by
      ext z
      constructor
      · intro hz; exact ⟨T z, hz, by simp [T, Tinv, smul_smul, mul_inv_cancel₀ hsqrt_pos.ne']⟩
      · rintro ⟨y, hy, rfl⟩; simpa [T, Tinv, smul_smul, inv_mul_cancel₀ hsqrt_pos.ne'] using hy
    rw [hTpre]
    have hTinv : Tinv '' B = √(n : ℝ) • (L.symm.toLinearEquiv.toLinearMap '' ((· - μ) '' B)) := by
      ext z; simp [Tinv, mem_image, mem_smul_set]
    rw [hTinv]
    rw [Measure.addHaar_smul volume (√(n : ℝ))]
    rw [Measure.addHaar_image_linearMap volume L.symm.toLinearEquiv.toLinearMap]
    have himg_sub : volume ((· - μ) '' B) = volume B := by
      have : (· - μ) '' B = (fun y => μ + y) ⁻¹' B := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; simpa using hz
        · intro hy; exact ⟨μ + y, hy, by simp⟩
      rw [this, measure_preimage_add volume μ B]
    rw [himg_sub, finrank_euclideanSpace_fin]
    have hdet_symm : |LinearMap.det L.symm.toLinearEquiv.toLinearMap| =
        |L.toLinearEquiv.det.val|⁻¹ := by
      have hmul : LinearMap.det L.symm.toLinearEquiv.toLinearMap *
          LinearMap.det L.toLinearEquiv.toLinearMap = 1 := by
        rw [← LinearMap.det_comp]
        have hcomp : L.symm.toLinearEquiv.toLinearMap.comp L.toLinearEquiv.toLinearMap =
            LinearMap.id := by ext v; simp
        rw [hcomp, LinearMap.det_id]
      have hval : LinearMap.det L.toLinearEquiv.toLinearMap = L.toLinearEquiv.det.val := by
        simp [LinearEquiv.coe_det]
      rw [hval] at hmul
      have hinv : LinearMap.det L.symm.toLinearEquiv.toLinearMap = (L.toLinearEquiv.det.val)⁻¹ :=
        eq_inv_of_mul_eq_one_left hmul
      rw [hinv, abs_inv]
    have hpow : |(√(n : ℝ)) ^ d| = (n : ℝ) ^ ((d : ℝ) / 2) := by
      rw [abs_of_nonneg (pow_nonneg hsqrt_pos.le d), Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1; ring
    rw [hdet_symm, hpow, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      Real.exp (-(n : ℝ) * ‖L.symm.toContinuousLinearMap‖ ^ 2 * r ^ 2 / 2)
  have hc_nonneg : 0 ≤ c := by positivity
  have hmT : Measurable T := by fun_prop
  have henn : ENNReal.ofReal c * volume (T ⁻¹' (S ∩ A)) ≤
      (gaussExp L.toContinuousLinearMap n μ) A := by
    change ENNReal.ofReal c * volume (T ⁻¹' (S ∩ A)) ≤ ((stdGauss d).map T) A
    rw [Measure.map_apply hmT hA, stdGauss_eq_withDensity, withDensity_apply _ (hmT hA)]
    calc ENNReal.ofReal c * volume (T ⁻¹' (S ∩ A))
        = ∫⁻ _ in T ⁻¹' (S ∩ A), ENNReal.ofReal c ∂volume := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ z in T ⁻¹' (S ∩ A),
            ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) ∂volume :=
            setLIntegral_mono' (hmT (hSmeas.inter hA)) fun z hz =>
              ENNReal.ofReal_le_ofReal (hlow z hz)
      _ ≤ ∫⁻ z in T ⁻¹' A,
            ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) ∂volume :=
            lintegral_mono_set hSA_sub
  rw [hvol_pre (S ∩ A)] at henn
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nonneg,
      ENNReal.toReal_ofReal (by positivity)] at hreal
  change (n : ℝ) ^ ((d : ℝ) / 2) * |L.toLinearEquiv.det.val|⁻¹ *
      (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      Real.exp (-(n : ℝ) * ‖L.symm.toContinuousLinearMap‖ ^ 2 * r ^ 2 / 2) *
      (volume (S ∩ A)).toReal ≤ ((gaussExp L.toContinuousLinearMap n μ) A).toReal
  calc _ = c * ((n : ℝ) ^ ((d : ℝ) / 2) * |L.toLinearEquiv.det.val|⁻¹ * (volume (S ∩ A)).toReal) := by
          simp only [c]; ring
    _ ≤ ((gaussExp L.toContinuousLinearMap n μ) A).toReal := hreal

/-- Characteristic function of `stdGauss d`. -/
lemma charFun_stdGauss (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    charFun (stdGauss d) t = Complex.exp (-(‖t‖ ^ 2 : ℝ) / 2) := by
  rw [charFun_apply]
  calc ∫ x, Complex.exp (↑⟪x, t⟫ * Complex.I) ∂(stdGauss d)
      = ∫ x : Fin d → ℝ, Complex.exp (↑⟪MeasurableEquiv.toLp 2 (Fin d → ℝ) x, t⟫ * Complex.I)
          ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
          integral_map (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.aemeasurable (by fun_prop)
    _ = ∫ x : Fin d → ℝ, ∏ i : Fin d, Complex.exp (↑(t i * x i) * Complex.I)
          ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, star_trivial, ← Complex.exp_sum]
          congr 1; push_cast; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => rfl
    _ = ∏ i : Fin d, ∫ x : ℝ, Complex.exp (↑(t i * x) * Complex.I) ∂(gaussianReal 0 1) :=
          integral_fintype_prod_eq_prod (μ := fun _ : Fin d => gaussianReal 0 1)
            (f := fun i x => Complex.exp (↑(t i * x) * Complex.I))
    _ = ∏ i : Fin d, Complex.exp (-((t i) ^ 2 : ℝ) / 2) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have h := charFun_gaussianReal (μ := 0) (v := 1) (t i)
          rw [charFun_apply_real] at h
          have heq : (fun x : ℝ => Complex.exp (↑(t i * x) * Complex.I)) =
              fun x : ℝ => Complex.exp (↑(t i) * ↑x * Complex.I) := by
            ext x; congr 1; push_cast; ring
          rw [heq, h]; simp; congr 1; ring
    _ = Complex.exp (-(‖t‖ ^ 2 : ℝ) / 2) := by
          rw [← Complex.exp_sum]
          congr 1
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs]
          push_cast
          rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- Characteristic function of `gaussExp L n μ`. -/
lemma charFun_gaussExp {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (n : ℕ) (μ t : EuclideanSpace ℝ (Fin d)) :
    charFun (gaussExp L n μ) t =
      Complex.exp (↑⟪t, μ⟫ * Complex.I - (n : ℝ)⁻¹ * ↑(‖L.adjoint t‖ ^ 2) / 2) := by
  by_cases hn : n = 0
  · subst hn
    rw [charFun_apply]
    have hm0 : Measurable (fun z : EuclideanSpace ℝ (Fin d) => μ + (√((0 : ℕ) : ℝ))⁻¹ • L z) := by
      fun_prop
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin d) => Complex.exp (↑⟪x, t⟫ * Complex.I)) := by
      fun_prop
    change ∫ x, Complex.exp (↑⟪x, t⟫ * Complex.I)
        ∂((stdGauss d).map (fun z => μ + (√((0 : ℕ) : ℝ))⁻¹ • L z)) = _
    rw [integral_map hm0.aemeasurable hc0.aestronglyMeasurable]
    simp [real_inner_comm]
  rw [charFun_apply]
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) => μ + (√(n : ℝ))⁻¹ • L z) := by
    fun_prop
  calc ∫ x, Complex.exp (↑⟪x, t⟫ * Complex.I) ∂(gaussExp L n μ)
      = ∫ z, Complex.exp (↑⟪μ + (√(n : ℝ))⁻¹ • L z, t⟫ * Complex.I) ∂(stdGauss d) :=
          integral_map hm.aemeasurable (by fun_prop)
    _ = _ := by
          have hrewrite : ∀ z : EuclideanSpace ℝ (Fin d),
              Complex.exp (↑⟪μ + (√(n : ℝ))⁻¹ • L z, t⟫ * Complex.I) =
                Complex.exp (↑⟪t, μ⟫ * Complex.I) *
                  Complex.exp (↑⟪z, (√(n : ℝ))⁻¹ • L.adjoint t⟫ * Complex.I) := by
            intro z
            rw [← Complex.exp_add]
            congr 1
            have h1 : ⟪μ + (√(n : ℝ))⁻¹ • L z, t⟫ =
                ⟪t, μ⟫ + ⟪z, (√(n : ℝ))⁻¹ • L.adjoint t⟫ := by
              rw [inner_add_left, inner_smul_left, inner_smul_right, real_inner_comm μ t,
                  ContinuousLinearMap.adjoint_inner_right]
              simp
            rw [h1]; push_cast; ring
          simp_rw [hrewrite, integral_const_mul]
          have hcf : ∫ z, Complex.exp (↑⟪z, (√(n : ℝ))⁻¹ • L.adjoint t⟫ * Complex.I) ∂(stdGauss d) =
              charFun (stdGauss d) ((√(n : ℝ))⁻¹ • L.adjoint t) :=
            (charFun_apply (μ := stdGauss d) ((√(n : ℝ))⁻¹ • L.adjoint t)).symm
          rw [hcf, charFun_stdGauss, ← Complex.exp_add]
          congr 1
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
          have hnorm : ‖(√(n : ℝ))⁻¹ • L.adjoint t‖ ^ 2 = (n : ℝ)⁻¹ * ‖L.adjoint t‖ ^ 2 := by
            rw [norm_smul, mul_pow, Real.norm_eq_abs,
                abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
                inv_pow, Real.sq_sqrt hn_pos.le]
          rw [hnorm]; push_cast; ring

set_option maxHeartbeats 800000 in
/-- Exact existence of `n₁ ≥ 1` and a square-root factor `B` such that
`L_c L_cᵀ = n₁⁻¹ (A L_f)(A L_f)ᵀ + B Bᵀ` (in quadratic-form identity). -/
lemma exists_n1_and_factor {df dc : ℕ}
    (A : EuclideanSpace ℝ (Fin df) →L[ℝ] EuclideanSpace ℝ (Fin dc))
    (Lf : EuclideanSpace ℝ (Fin df) ≃L[ℝ] EuclideanSpace ℝ (Fin df))
    (Lc : EuclideanSpace ℝ (Fin dc) ≃L[ℝ] EuclideanSpace ℝ (Fin dc)) :
    ∃ (n₁ : ℕ) (B : EuclideanSpace ℝ (Fin dc) →L[ℝ] EuclideanSpace ℝ (Fin dc)),
      1 ≤ n₁ ∧
      ∀ ξ : EuclideanSpace ℝ (Fin dc),
        ‖Lc.toContinuousLinearMap.adjoint ξ‖ ^ 2 =
          (n₁ : ℝ)⁻¹ * ‖(A.comp Lf.toContinuousLinearMap).adjoint ξ‖ ^ 2 +
            ‖B.adjoint ξ‖ ^ 2 := by
  let K : EuclideanSpace ℝ (Fin df) →L[ℝ] EuclideanSpace ℝ (Fin dc) :=
    Lc.symm.toContinuousLinearMap.comp (A.comp Lf.toContinuousLinearMap)
  let n₁ : ℕ := Nat.ceil (‖K.adjoint‖ ^ 2) + 1
  have hn₁_pos : 1 ≤ n₁ := Nat.le_add_left 1 _
  have hn₁_rpos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (by omega)
  have hle : ‖K.adjoint‖ ^ 2 ≤ (n₁ : ℝ) := by
    have h1 : ‖K.adjoint‖ ^ 2 ≤ (Nat.ceil (‖K.adjoint‖ ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (‖K.adjoint‖ ^ 2) : ℝ) ≤ (n₁ : ℝ) := by
      exact_mod_cast Nat.le_succ _
    linarith
  let S : EuclideanSpace ℝ (Fin dc) →ₗ[ℝ] EuclideanSpace ℝ (Fin dc) :=
    LinearMap.id - (n₁ : ℝ)⁻¹ • (K.comp K.adjoint).toLinearMap
  have hS_symm : S.IsSymmetric := by
    intro x y
    simp only [S, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
    congr 2
    calc ⟪K (K.adjoint x), y⟫ = ⟪K.adjoint x, K.adjoint y⟫ :=
          (ContinuousLinearMap.adjoint_inner_right K (K.adjoint x) y).symm
      _ = ⟪x, K (K.adjoint y)⟫ :=
          ContinuousLinearMap.adjoint_inner_left K (K.adjoint y) x
  have hS_nonneg : ∀ x : EuclideanSpace ℝ (Fin dc), 0 ≤ ⟪S x, x⟫ := by
    intro x
    simp only [S, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      inner_sub_left, inner_smul_left, conj_trivial]
    have h1 : ⟪K (K.adjoint x), x⟫ = ‖K.adjoint x‖ ^ 2 := by
      calc ⟪K (K.adjoint x), x⟫ = ⟪K.adjoint x, K.adjoint x⟫ :=
            (ContinuousLinearMap.adjoint_inner_right K (K.adjoint x) x).symm
        _ = ‖K.adjoint x‖ ^ 2 := real_inner_self_eq_norm_sq _
    have h2 : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    rw [h1, h2]
    have hnorm : ‖K.adjoint x‖ ^ 2 ≤ ‖K.adjoint‖ ^ 2 * ‖x‖ ^ 2 := by
      calc ‖K.adjoint x‖ ^ 2
          ≤ (‖K.adjoint‖ * ‖x‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (K.adjoint.le_opNorm x) 2
        _ = ‖K.adjoint‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _
    have hinv : (n₁ : ℝ)⁻¹ * ‖K.adjoint‖ ^ 2 ≤ 1 := by
      rw [inv_mul_le_iff₀ hn₁_rpos]; linarith
    have : (n₁ : ℝ)⁻¹ * ‖K.adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      calc (n₁ : ℝ)⁻¹ * ‖K.adjoint x‖ ^ 2
          ≤ (n₁ : ℝ)⁻¹ * (‖K.adjoint‖ ^ 2 * ‖x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hn₁_rpos.le)
        _ = ((n₁ : ℝ)⁻¹ * ‖K.adjoint‖ ^ 2) * ‖x‖ ^ 2 := by ring
        _ ≤ 1 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
        _ = ‖x‖ ^ 2 := one_mul _
    linarith
  let b := hS_symm.eigenvectorBasis finrank_euclideanSpace_fin
  let lam := hS_symm.eigenvalues finrank_euclideanSpace_fin
  have hlam_nonneg : ∀ i, 0 ≤ lam i := by
    intro i
    have h1 := hS_nonneg (b i)
    have hbi : S (b i) = (lam i) • b i :=
      hS_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i
    rw [hbi, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at h1
    simpa using h1
  let Dmap : EuclideanSpace ℝ (Fin dc) →ₗ[ℝ] EuclideanSpace ℝ (Fin dc) :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin dc => √(lam i) * v i)
      map_add' := fun u v => by ext i; simp [mul_add]
      map_smul' := fun r v => by ext i; simp; ring }
  let R : EuclideanSpace ℝ (Fin dc) →ₗ[ℝ] EuclideanSpace ℝ (Fin dc) :=
    b.repr.symm.toLinearMap.comp (Dmap.comp b.repr.toLinearMap)
  have hR_norm : ∀ x : EuclideanSpace ℝ (Fin dc), ‖R x‖ ^ 2 = ⟪S x, x⟫ := by
    intro x
    have hRx : ‖R x‖ ^ 2 = ∑ i : Fin dc, lam i * (b.repr x i) ^ 2 := by
      change ‖b.repr.symm (WithLp.toLp 2 (fun i => √(lam i) * b.repr x i))‖ ^ 2 = _
      rw [b.repr.symm.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖√(lam i) * b.repr x i‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hlam_nonneg i)]
    have hSx : ⟪S x, x⟫ = ∑ i : Fin dc, lam i * (b.repr x i) ^ 2 := by
      have hx : x = ∑ i : Fin dc, (b.repr x i) • b i := (b.sum_repr x).symm
      calc ⟪S x, x⟫
          = ⟪S (∑ i, (b.repr x i) • b i), x⟫ := by rw [← hx]
        _ = ∑ i, (b.repr x i) * ⟪S (b i), x⟫ := by
              rw [map_sum, sum_inner]
              refine Finset.sum_congr rfl fun i _ => by rw [map_smul, inner_smul_left, conj_trivial]
        _ = ∑ i, (b.repr x i) * (lam i * ⟪b i, x⟫) := by
              refine Finset.sum_congr rfl fun i _ => by
                rw [hS_symm.apply_eigenvectorBasis finrank_euclideanSpace_fin i,
                    inner_smul_left, conj_trivial]
                simp [b, lam]
        _ = ∑ i, lam i * (b.repr x i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have : ⟪b i, x⟫ = b.repr x i := (b.repr_apply_apply x i).symm
              rw [this]; ring
    rw [hRx, hSx]
  have hR_symm : R.toContinuousLinearMap.adjoint = R.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hinner : ∀ u v : EuclideanSpace ℝ (Fin dc),
        ⟪R u, v⟫ = ∑ i : Fin dc, √(lam i) * b.repr u i * b.repr v i := by
      intro u v
      have := b.repr.inner_map_map (R u) v
      rw [← this, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hRu : (b.repr (R u)).ofLp i = √(lam i) * (b.repr u).ofLp i := by
        change (b.repr (b.repr.symm (Dmap (b.repr u)))).ofLp i = _
        rw [LinearIsometryEquiv.apply_symm_apply]; rfl
      rw [hRu]; ring
    change ⟪x, R y⟫ = ⟪R x, y⟫
    rw [real_inner_comm (R y) x, hinner y x, hinner x y]
    refine Finset.sum_congr rfl fun i _ => by ring
  let B : EuclideanSpace ℝ (Fin dc) →L[ℝ] EuclideanSpace ℝ (Fin dc) :=
    Lc.toContinuousLinearMap.comp R.toContinuousLinearMap
  refine ⟨n₁, B, hn₁_pos, fun ξ => ?_⟩
  let x : EuclideanSpace ℝ (Fin dc) := Lc.toContinuousLinearMap.adjoint ξ
  have hB_adj : B.adjoint ξ = R.toContinuousLinearMap x := by
    simp only [B, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, hR_symm, x]
  have hK_adj : K.adjoint x = (A.comp Lf.toContinuousLinearMap).adjoint ξ := by
    simp only [K, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, x]
    have hinv : Lc.symm.toContinuousLinearMap.adjoint.comp Lc.toContinuousLinearMap.adjoint =
        ContinuousLinearMap.id ℝ _ := by
      rw [← ContinuousLinearMap.adjoint_comp]
      have : Lc.toContinuousLinearMap.comp Lc.symm.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ _ := by
        ext v; simp
      rw [this, ContinuousLinearMap.adjoint_id]
    have := congrArg (fun T : EuclideanSpace ℝ (Fin dc) →L[ℝ] EuclideanSpace ℝ (Fin dc) => T ξ) hinv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [this]
  rw [hB_adj, show ‖R.toContinuousLinearMap x‖ = ‖R x‖ from rfl, hR_norm x]
  have hSval : ⟪S x, x⟫ = ‖x‖ ^ 2 - (n₁ : ℝ)⁻¹ * ‖K.adjoint x‖ ^ 2 := by
    simp only [S, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      inner_sub_left, inner_smul_left, conj_trivial]
    have hK_inner : ⟪K (K.adjoint x), x⟫ = ‖K.adjoint x‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_right K (K.adjoint x) x, real_inner_self_eq_norm_sq]
    have hx_inner : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    rw [hK_inner, hx_inner]
  rw [hSval, hK_adj]
  ring

/-- Helper: build the Markov kernel `x ↦ gaussExp B n (A x)`. -/
def gaussSimKernel {df dc : ℕ}
    (A : EuclideanSpace ℝ (Fin df) →L[ℝ] EuclideanSpace ℝ (Fin dc))
    (B : EuclideanSpace ℝ (Fin dc) →L[ℝ] EuclideanSpace ℝ (Fin dc))
    (n : ℕ) : Kernel (EuclideanSpace ℝ (Fin df)) (EuclideanSpace ℝ (Fin dc)) where
  toFun x := gaussExp B n (A x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    unfold gaussExp
    have h1 : ∀ x, (stdGauss dc).map (fun z => A x + (√(n : ℝ))⁻¹ • B z) s =
        ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (A x + (√(n : ℝ))⁻¹ • B z) ∂(stdGauss dc) := by
      intro x
      have hm : Measurable (fun z : EuclideanSpace ℝ (Fin dc) => A x + (√(n : ℝ))⁻¹ • B z) := by
        fun_prop
      rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs)]
      rfl
    simp_rw [h1]
    exact Measurable.lintegral_prod_right'
      ((measurable_const.indicator hs).comp
        (by fun_prop : Measurable (fun p : EuclideanSpace ℝ (Fin df) × EuclideanSpace ℝ (Fin dc) =>
          A p.1 + (√(n : ℝ))⁻¹ • B p.2)))

instance instIsMarkovKernelGaussSimKernel {df dc : ℕ}
    (A : EuclideanSpace ℝ (Fin df) →L[ℝ] EuclideanSpace ℝ (Fin dc))
    (B : EuclideanSpace ℝ (Fin dc) →L[ℝ] EuclideanSpace ℝ (Fin dc))
    (n : ℕ) : IsMarkovKernel (gaussSimKernel A B n) :=
  ⟨fun x => instIsProbabilityMeasureGaussExp B n (A x)⟩

/-- Exact simulation kernel for part (ii):
binding `gaussExp L_f (n₁ * n) f` with `gaussSimKernel A B n` gives `gaussExp L_c n (A f)`. -/
lemma gaussExp_bind_exact {df dc : ℕ}
    (A : EuclideanSpace ℝ (Fin df) →L[ℝ] EuclideanSpace ℝ (Fin dc))
    (Lf : EuclideanSpace ℝ (Fin df) →L[ℝ] EuclideanSpace ℝ (Fin df))
    (Lc : EuclideanSpace ℝ (Fin dc) →L[ℝ] EuclideanSpace ℝ (Fin dc))
    (B : EuclideanSpace ℝ (Fin dc) →L[ℝ] EuclideanSpace ℝ (Fin dc))
    (n₁ n : ℕ)
    (hcov : ∀ ξ : EuclideanSpace ℝ (Fin dc),
      ‖Lc.adjoint ξ‖ ^ 2 = (n₁ : ℝ)⁻¹ * ‖(A.comp Lf).adjoint ξ‖ ^ 2 + ‖B.adjoint ξ‖ ^ 2)
    (f : EuclideanSpace ℝ (Fin df)) :
    (gaussExp Lf (n₁ * n) f).bind (gaussSimKernel A B n) = gaussExp Lc n (A f) := by
  have hm_eq : (gaussExp Lf (n₁ * n) f).bind (gaussSimKernel A B n) =
      ((stdGauss df).prod (stdGauss dc)).map
        (fun p => A f + (√((n₁ * n : ℕ) : ℝ))⁻¹ • A (Lf p.1) + (√(n : ℝ))⁻¹ • B p.2) := by
    let φ : EuclideanSpace ℝ (Fin df) × EuclideanSpace ℝ (Fin dc) → EuclideanSpace ℝ (Fin dc) :=
      fun p => A f + (√((n₁ * n : ℕ) : ℝ))⁻¹ • A (Lf p.1) + (√(n : ℝ))⁻¹ • B p.2
    have hφ : Measurable φ := by fun_prop
    ext s hs
    rw [Measure.bind_apply hs (gaussSimKernel A B n).measurable.aemeasurable,
        Measure.map_apply hφ hs]
    have h1 : ∀ x : EuclideanSpace ℝ (Fin df),
        gaussSimKernel A B n x s =
          ∫⁻ w, s.indicator (fun _ => (1 : ℝ≥0∞)) (A x + (√(n : ℝ))⁻¹ • B w) ∂(stdGauss dc) := by
      intro x
      change ((stdGauss dc).map (fun w => A x + (√(n : ℝ))⁻¹ • B w)) s = _
      have hm : Measurable (fun w : EuclideanSpace ℝ (Fin dc) => A x + (√(n : ℝ))⁻¹ • B w) := by
        fun_prop
      rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs)]
      rfl
    simp_rw [h1]
    have hm_f : Measurable (fun z : EuclideanSpace ℝ (Fin df) =>
        f + (√((n₁ * n : ℕ) : ℝ))⁻¹ • Lf z) := by fun_prop
    rw [show gaussExp Lf (n₁ * n) f = (stdGauss df).map (fun z => f + (√((n₁ * n : ℕ) : ℝ))⁻¹ • Lf z) from rfl]
    have hF_meas : Measurable (fun x : EuclideanSpace ℝ (Fin df) =>
        ∫⁻ w, s.indicator (fun _ => (1 : ℝ≥0∞)) (A x + (√(n : ℝ))⁻¹ • B w) ∂(stdGauss dc)) :=
      Measurable.lintegral_prod_right'
        ((measurable_const.indicator hs).comp
          (by fun_prop : Measurable (fun p : EuclideanSpace ℝ (Fin df) × EuclideanSpace ℝ (Fin dc) =>
            A p.1 + (√(n : ℝ))⁻¹ • B p.2)))
    rw [lintegral_map hF_meas hm_f]
    have hprod_eq := MeasureTheory.lintegral_prod
      (μ := stdGauss df) (ν := stdGauss dc)
      (f := (φ ⁻¹' s).indicator (1 : EuclideanSpace ℝ (Fin df) × EuclideanSpace ℝ (Fin dc) → ℝ≥0∞))
      (measurable_const.indicator (hφ hs)).aemeasurable
    rw [← lintegral_indicator_one (hφ hs), hprod_eq]
    refine lintegral_congr fun z => lintegral_congr fun w => ?_
    have harg : A (f + (√((n₁ * n : ℕ) : ℝ))⁻¹ • Lf z) + (√(n : ℝ))⁻¹ • B w = φ (z, w) := by
      simp [φ, map_add, map_smul]
    rw [harg]
    by_cases h : φ (z, w) ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by rwa [Set.mem_preimage])]
  rw [hm_eq]
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, charFun_gaussExp]
  let φ : EuclideanSpace ℝ (Fin df) × EuclideanSpace ℝ (Fin dc) → EuclideanSpace ℝ (Fin dc) :=
    fun p => A f + (√((n₁ * n : ℕ) : ℝ))⁻¹ • A (Lf p.1) + (√(n : ℝ))⁻¹ • B p.2
  have hφ : Measurable φ := by fun_prop
  rw [integral_map hφ.aemeasurable (by fun_prop)]
  have hsplit : ∀ p : EuclideanSpace ℝ (Fin df) × EuclideanSpace ℝ (Fin dc),
      Complex.exp (↑⟪φ p, t⟫ * Complex.I) =
        Complex.exp (↑⟪t, A f⟫ * Complex.I) *
          (Complex.exp (↑⟪p.1, (√((n₁ * n : ℕ) : ℝ))⁻¹ • (A.comp Lf).adjoint t⟫ * Complex.I) *
           Complex.exp (↑⟪p.2, (√(n : ℝ))⁻¹ • B.adjoint t⟫ * Complex.I)) := by
    intro p
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have h1 : ⟪φ p, t⟫ = ⟪t, A f⟫ +
        (⟪p.1, (√((n₁ * n : ℕ) : ℝ))⁻¹ • (A.comp Lf).adjoint t⟫ +
         ⟪p.2, (√(n : ℝ))⁻¹ • B.adjoint t⟫) := by
      have hterm1 : ⟪A (Lf p.1), t⟫ = ⟪p.1, (A.comp Lf).adjoint t⟫ := by
        exact (ContinuousLinearMap.adjoint_inner_right (A.comp Lf) p.1 t).symm
      have hterm2 : ⟪B p.2, t⟫ = ⟪p.2, B.adjoint t⟫ := by
        exact (ContinuousLinearMap.adjoint_inner_right B p.2 t).symm
      simp only [φ, inner_add_left, inner_smul_left, inner_smul_right, conj_trivial]
      rw [real_inner_comm (A f) t, hterm1, hterm2]
      ring
    rw [h1]; push_cast; ring
  simp_rw [hsplit, integral_const_mul]
  rw [MeasureTheory.integral_prod_mul (μ := stdGauss df) (ν := stdGauss dc)
      (f := fun z => Complex.exp (↑⟪z, (√((n₁ * n : ℕ) : ℝ))⁻¹ • (A.comp Lf).adjoint t⟫ * Complex.I))
      (g := fun w => Complex.exp (↑⟪w, (√(n : ℝ))⁻¹ • B.adjoint t⟫ * Complex.I)),
      ← charFun_apply, ← charFun_apply,
      charFun_stdGauss, charFun_stdGauss, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  by_cases hn1 : n₁ = 0
  · subst hn1
    have hcov_t := hcov t
    simp only [Nat.cast_zero, inv_zero, zero_mul, zero_add] at hcov_t
    simp only [zero_mul, Nat.cast_zero, Real.sqrt_zero, inv_zero, zero_smul, norm_zero,
      zero_pow two_ne_zero, zero_div, neg_zero, zero_add]
    by_cases hn : n = 0
    · subst hn; simp
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnorm2 : ‖(√(n : ℝ))⁻¹ • B.adjoint t‖ ^ 2 = (n : ℝ)⁻¹ * ‖B.adjoint t‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hn_pos.le]
    rw [hnorm2, ← hcov_t]
    push_cast; ring
  by_cases hn : n = 0
  · subst hn; simp
  have hn1_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn1)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hnorm1 : ‖(√((n₁ * n : ℕ) : ℝ))⁻¹ • (A.comp Lf).adjoint t‖ ^ 2 =
      (n : ℝ)⁻¹ * ((n₁ : ℝ)⁻¹ * ‖(A.comp Lf).adjoint t‖ ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (by positivity)]
    push_cast; rw [mul_inv]; ring
  have hnorm2 : ‖(√(n : ℝ))⁻¹ • B.adjoint t‖ ^ 2 = (n : ℝ)⁻¹ * ‖B.adjoint t‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hn_pos.le]
  rw [hnorm1, hnorm2]
  have hcov_t := hcov t
  push_cast [hcov_t]
  ring

end MultivariateGaussian

/-! ## Section 3: Group-sum map, orthogonal decomposition, and resolved designs -/

section BillingBases

/-- The group-sum continuous linear map `A : ℝ^{U_f} →L[ℝ] ℝ^{U_c}` sending fine sizes
to the sums over each coarse group `g⁻¹({c})`. -/
def groupSumMap {Uf Uc : ℕ} (g : Fin Uf → Fin Uc) :
    EuclideanSpace ℝ (Fin Uf) →L[ℝ] EuclideanSpace ℝ (Fin Uc) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 (fun c => ∑ i with g i = c, f i)
      map_add' := fun f h => by
        ext c; simp [Finset.sum_add_distrib]
      map_smul' := fun r f => by
        ext c; simp [Finset.mul_sum] }

/-- If every coarse group is nonempty (`Function.Surjective g`), then `groupSumMap g` is surjective. -/
lemma groupSumMap_surjective {Uf Uc : ℕ} {g : Fin Uf → Fin Uc}
    (hg : Function.Surjective g) :
    Function.Surjective (groupSumMap g) := by
  intro y
  choose s hs using hg
  refine ⟨∑ c : Fin Uc, (y c) • EuclideanSpace.single (s c) (1 : ℝ), ?_⟩
  ext c
  change ∑ i with g i = c,
      (∑ c' : Fin Uc, (y c') • EuclideanSpace.single (s c') (1 : ℝ)) i = y c
  have hstep : ∀ i : Fin Uf,
      (∑ c' : Fin Uc, (y c') • EuclideanSpace.single (s c') (1 : ℝ)) i =
        ∑ c' : Fin Uc, y c' * (if i = s c' then (1 : ℝ) else 0) := by
    intro i
    change (∑ c' : Fin Uc, (y c') • EuclideanSpace.single (s c') (1 : ℝ)).ofLp i = _
    simp [Finset.sum_apply, PiLp.smul_apply, PiLp.single_apply, Pi.single_apply]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single c]
  · simp [hs c]
  · intro c' _ hne
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hneq : i ≠ s c' := fun h => hne (by rw [← hs c', ← h, hi])
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- For a surjective linear map `A : ℝ^{U_f} →L[ℝ] ℝ^{U_c}`, `finrank (ker A) = U_f - U_c`. -/
lemma ker_finrank_eq {Uf Uc : ℕ}
    (A : EuclideanSpace ℝ (Fin Uf) →L[ℝ] EuclideanSpace ℝ (Fin Uc))
    (hsurj : Function.Surjective A) :
    Module.finrank ℝ (LinearMap.ker A.toLinearMap) = Uf - Uc := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
  have hrange : LinearMap.range A.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrn
  omega

/-- For a surjective linear map `A : ℝ^{U_f} →L[ℝ] ℝ^{U_c}`, `finrank (ker A)ᗮ = U_c`. -/
lemma ker_orth_finrank_eq {Uf Uc : ℕ}
    (A : EuclideanSpace ℝ (Fin Uf) →L[ℝ] EuclideanSpace ℝ (Fin Uc))
    (hsurj : Function.Surjective A) :
    Module.finrank ℝ (LinearMap.ker A.toLinearMap)ᗮ = Uc := by
  have hadd := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker A.toLinearMap)
  have hker := ker_finrank_eq A hsurj
  have hle : Uc ≤ Uf := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
    have hrange : LinearMap.range A.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrn
    omega
  rw [finrank_euclideanSpace_fin, hker] at hadd
  omega

/-- Mean total flow reading at rate `θ`: `∑ i, max (z i - θ) 0`. -/
def meanReading {U : ℕ} (z : Fin U → ℝ) (θ : ℝ) : ℝ :=
  ∑ i : Fin U, max (z i - θ) 0

/-- Resolved design condition for a base of `U` units over parameter set `Z` with
design rates `θ : Fin M → ℝ`, sorted in descending order by permutation `σ : Equiv.Perm (Fin U)`,
with witness rate indices `idx : Fin U → Fin M` such that `θ (idx k)` lies strictly below the
`k+1` largest sizes and strictly above the remaining sizes on `Z`. -/
structure ResolvedWitness {U M : ℕ} (Z : Set (Fin U → ℝ)) (θ : Fin M → ℝ) where
  σ : Equiv.Perm (Fin U)
  idx : Fin U → Fin M
  below_top : ∀ z ∈ Z, ∀ k j : Fin U, j.val ≤ k.val → θ (idx k) < z (σ j)
  above_rest : ∀ z ∈ Z, ∀ k j : Fin U, k.val < j.val → z (σ j) < θ (idx k)

/-- Under a resolved design, each witness reading `meanReading z (θ (idx k))` is an exact
affine function of `z`: the sum of the `k+1` largest sizes minus `(k+1) * θ (idx k)`. -/
theorem resolved_mean_affine_eq {U M : ℕ} {Z : Set (Fin U → ℝ)} {θ : Fin M → ℝ}
    (W : ResolvedWitness Z θ) {z : Fin U → ℝ} (hz : z ∈ Z) (k : Fin U) :
    meanReading z (θ (W.idx k)) =
      (∑ j : Fin U with j.val ≤ k.val, z (W.σ j)) - (k.val + 1 : ℝ) * θ (W.idx k) := by
  unfold meanReading
  rw [← Equiv.sum_comp W.σ]
  have hterm : ∀ j : Fin U, max (z (W.σ j) - θ (W.idx k)) 0 =
      if j.val ≤ k.val then z (W.σ j) - θ (W.idx k) else 0 := by
    intro j
    by_cases h : j.val ≤ k.val
    · rw [if_pos h, max_eq_left (by linarith [W.below_top z hz k j h])]
    · rw [if_neg h, max_eq_right (by linarith [W.above_rest z hz k j (by omega)])]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun j : Fin U => j.val ≤ k.val).card = k.val + 1 := by
    have heq : (Finset.univ.filter fun j : Fin U => j.val ≤ k.val).image Fin.val =
        Finset.range (k.val + 1) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · intro hm; exact ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩
    have := congrArg Finset.card heq
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
    exact this
  rw [hcard]; push_cast; ring

/-- Explicit affine left-inverse recovering every size `z (σ k)` from the witness mean readings. -/
theorem resolved_size_from_mean {U M : ℕ} {Z : Set (Fin U → ℝ)} {θ : Fin M → ℝ}
    (W : ResolvedWitness Z θ) {z : Fin U → ℝ} (hz : z ∈ Z) (k : Fin U) :
    z (W.σ k) =
      if h : k.val = 0 then
        meanReading z (θ (W.idx k)) + θ (W.idx k)
      else
        let kp : Fin U := ⟨k.val - 1, by omega⟩
        meanReading z (θ (W.idx k)) - meanReading z (θ (W.idx kp)) +
          (k.val + 1 : ℝ) * θ (W.idx k) - (k.val : ℝ) * θ (W.idx kp) := by
  by_cases h : k.val = 0
  · rw [dif_pos h, resolved_mean_affine_eq W hz k]
    have hfilt : (Finset.univ.filter fun j : Fin U => j.val ≤ k.val) = {k} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hj => Fin.ext (by omega), fun hj => by rw [hj]⟩
    rw [hfilt, Finset.sum_singleton, h]
    norm_num
  · rw [dif_neg h]
    set kp : Fin U := ⟨k.val - 1, by omega⟩
    dsimp only
    rw [resolved_mean_affine_eq W hz k, resolved_mean_affine_eq W hz kp]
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
    rw [hsub, Finset.sum_insert hnotmem]
    have hkcast : (kp.val + 1 : ℝ) = (k.val : ℝ) := by
      simp only [kp]; exact_mod_cast (show k.val - 1 + 1 = k.val by omega)
    rw [hkcast]
    ring

end BillingBases

/-! ## Section 4: Main Theorem `S-thm:base_deficiency` -/

section MainTheorem

/-- Helper: for all `n ≥ 2`, `1 / n ≤ log n`. -/
private lemma inv_le_log_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ)⁻¹ ≤ Real.log n := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  calc (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    _ = 1 / 2 := by norm_num
    _ ≤ Real.log 2 := hlog2
    _ ≤ Real.log n := Real.log_le_log (by norm_num) h2

/-- Helper: for all `n ≥ 2`, `0 < log n / n`. -/
private lemma log_div_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n / n := by
  have h2 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact div_pos (Real.log_pos h2) (by linarith)

/-- Helper: for all `n ≥ 2`, `log n / n ≤ 1`. -/
private lemma log_div_le_one {n : ℕ} (hn : 2 ≤ n) : Real.log n / n ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [div_le_one hn_pos]
  exact (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)

/-- Helper: volume of a closed ball of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin d)`. -/
private lemma volume_real_closedBall_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) =
      r ^ d * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [measureReal_def, Measure.addHaar_closedBall_center volume x r]
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r =
      r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    ext y
    simp only [Metric.mem_closedBall, dist_zero_right, mem_smul_set]
    constructor
    · intro hy
      by_cases h0 : r = 0
      · subst h0
        have : y = 0 := norm_le_zero_iff.mp hy
        exact ⟨0, by simp, by simp [this]⟩
      · exact ⟨r⁻¹ • y, by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr)]
          exact (inv_mul_le_iff₀ (lt_of_le_of_ne hr (Ne.symm h0))).mpr (by linarith),
          by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]⟩
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      exact mul_le_of_le_one_right hr hz
  rw [hball, Measure.addHaar_smul volume r, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg hr d), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr d), measureReal_def]

/-- Helper: positivity of the unit closed ball volume in `EuclideanSpace ℝ (Fin d)`. -/
private lemma volume_real_unit_ball_pos (d : ℕ) :
    0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
    measure_closedBall_lt_top.ne

/-- **Theorem `S-thm:base_deficiency`, part (ii):**
There exists `n₁ ≥ 1` such that `δ(E_f^{n₁ n}, E_c^n) = 0` for every `n ≥ 1`. -/
theorem base_deficiency_part_ii {Uf Uc : ℕ}
    (A : EuclideanSpace ℝ (Fin Uf) →L[ℝ] EuclideanSpace ℝ (Fin Uc))
    (Lf : EuclideanSpace ℝ (Fin Uf) ≃L[ℝ] EuclideanSpace ℝ (Fin Uf))
    (Lc : EuclideanSpace ℝ (Fin Uc) ≃L[ℝ] EuclideanSpace ℝ (Fin Uc))
    (F : Set (EuclideanSpace ℝ (Fin Uf))) (hF : F.Nonempty) :
    ∃ n₁ : ℕ, 1 ≤ n₁ ∧ ∀ n : ℕ, 1 ≤ n →
      deficiency (gaussExp Lf.toContinuousLinearMap (n₁ * n))
        (fun f => gaussExp Lc.toContinuousLinearMap n (A f)) F = 0 := by
  rcases exists_n1_and_factor A Lf Lc with ⟨n₁, B, hn₁, hcov⟩
  refine ⟨n₁, hn₁, fun n _ => ?_⟩
  exact deficiency_eq_zero_of_exact _ _ F hF (gaussSimKernel A B n) fun f _ =>
    gaussExp_bind_exact A Lf.toContinuousLinearMap Lc.toContinuousLinearMap B n₁ n hcov f

private lemma norm_ortho_proj_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Submodule ℝ E) (w : E) {z : E} (hz : z ∈ K) :
    ‖K.starProjection w - z‖ ≤ ‖w - z‖ := by
  have hp : K.starProjection w - z ∈ K :=
    K.sub_mem (Submodule.starProjection_apply_mem K w) hz
  have hperp : (w - z) - (K.starProjection w - z) ∈ Kᗮ := by
    have : (w - z) - (K.starProjection w - z) = w - K.starProjection w := by abel
    rw [this]
    exact Submodule.sub_starProjection_mem_orthogonal w
  have hinner : ⟪K.starProjection w - z, (w - z) - (K.starProjection w - z)⟫ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hp hperp
  have hpyth : ‖w - z‖ ^ 2 = ‖K.starProjection w - z‖ ^ 2 +
      ‖(w - z) - (K.starProjection w - z)‖ ^ 2 := by
    have hw : w - z = (K.starProjection w - z) +
        ((w - z) - (K.starProjection w - z)) := by abel
    conv_lhs => rw [hw]
    rw [norm_add_sq_real, hinner]; ring
  nlinarith [norm_nonneg (K.starProjection w - z), norm_nonneg (w - z),
    sq_nonneg ‖(w - z) - (K.starProjection w - z)‖]

/-- **Theorem `S-thm:base_deficiency`, part (i), upper bound:**
There exists `C > 0` such that for all `n ≥ 2`,
`1 - δ(E_c^n, E_f^n) ≤ C (log n / n)^{D/2}` where `D = U_f - U_c`. -/
theorem base_deficiency_upper {Uf Uc : ℕ}
    (A : EuclideanSpace ℝ (Fin Uf) →L[ℝ] EuclideanSpace ℝ (Fin Uc))
    (hsurj : Function.Surjective A)
    (Lf : EuclideanSpace ℝ (Fin Uf) ≃L[ℝ] EuclideanSpace ℝ (Fin Uf))
    (Lc : EuclideanSpace ℝ (Fin Uc) ≃L[ℝ] EuclideanSpace ℝ (Fin Uc))
    (F : Set (EuclideanSpace ℝ (Fin Uf)))
    (hint : (interior F).Nonempty) :
    let D := Uf - Uc
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      1 - deficiency (fun f => gaussExp Lc.toContinuousLinearMap n (A f))
        (gaussExp Lf.toContinuousLinearMap n) F ≤
        C * (Real.log n / n) ^ ((D : ℝ) / 2) := by
  intro D
  rcases hint with ⟨f₀, hf₀⟩
  rcases Metric.isOpen_iff.mp isOpen_interior f₀ hf₀ with ⟨ε, hε_pos, hball_sub⟩
  let r₀ : ℝ := ε / 2
  have hr₀_pos : 0 < r₀ := half_pos hε_pos
  have hclosed_sub : Metric.closedBall f₀ r₀ ⊆ F := by
    intro x hx
    exact interior_subset (hball_sub (lt_of_le_of_lt hx (half_lt_self hε_pos)))
  have hF_ne : F.Nonempty := ⟨f₀, interior_subset hf₀⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker A.toLinearMap) = D := ker_finrank_eq A hsurj
  let bD : OrthonormalBasis (Fin D) ℝ (LinearMap.ker A.toLinearMap) :=
    (stdOrthonormalBasis ℝ (LinearMap.ker A.toLinearMap)).reindex
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, hker_dim]))
  let ι : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin Uf) :=
    (LinearMap.ker A.toLinearMap).subtypeₗᵢ.comp bD.repr.symm.toLinearIsometry
  have hι_ker : ∀ v : EuclideanSpace ℝ (Fin D), A (ι v) = 0 := fun v => (bD.repr.symm v).2
  have hA_fv : ∀ v : EuclideanSpace ℝ (Fin D), A (f₀ + ι v) = A f₀ := by
    intro v; rw [map_add, hι_ker v, add_zero]
  have hfv_mem : ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) r₀,
      f₀ + ι v ∈ F := by
    intro v hv
    apply hclosed_sub
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, ι.norm_map]
    simpa [Metric.mem_closedBall, dist_zero_right] using hv
  let σ_bound : ℝ := 2 * max (Uf : ℝ) 1 * max ‖Lf.toContinuousLinearMap‖ 1 ^ 2
  have hσ_pos : 0 < σ_bound := by positivity
  let C₀ : ℝ := √(σ_bound * ((D : ℝ) + 2 + (Uf : ℝ)))
  have hC₀_pos : 0 < C₀ :=
    Real.sqrt_pos.mpr (mul_pos hσ_pos (by positivity))
  let v1 : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1)
  have hv1_pos : 0 < v1 := volume_real_unit_ball_pos D
  let B : Set (EuclideanSpace ℝ (Fin D)) := Metric.closedBall 0 r₀
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_vol : volume.real B = r₀ ^ D * v1 := volume_real_closedBall_eq 0 hr₀_pos.le
  have hB_pos : 0 < volume.real B := by rw [hB_vol]; positivity
  have hB_fin : volume B ≠ ∞ := measure_closedBall_lt_top.ne
  refine ⟨C₀ ^ D / r₀ ^ D + 1, by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hld_pos : 0 < Real.log n / n := log_div_pos hn
  let R : ℝ := C₀ * √(Real.log n / n)
  have hR_nonneg : 0 ≤ R := by positivity
  have htail : ∀ v : EuclideanSpace ℝ (Fin D),
      (gaussExp Lf.toContinuousLinearMap n (f₀ + ι v)).real
        {y | R < ‖y - (f₀ + ι v)‖} ≤ (n : ℝ) ^ (-(D : ℝ)) := by
    intro v
    have h1 := gaussExp_tail_bound Lf.toContinuousLinearMap (n := n) (by omega) (f₀ + ι v) hR_nonneg
    calc (gaussExp Lf.toContinuousLinearMap n (f₀ + ι v)).real {y | R < ‖y - (f₀ + ι v)‖}
        ≤ 2 * (Uf : ℝ) * Real.exp (-(n : ℝ) * R ^ 2 / σ_bound) := h1
      _ = 2 * (Uf : ℝ) * Real.exp (-((D : ℝ) + 2 + (Uf : ℝ)) * Real.log n) := by
            congr 2
            simp only [R, C₀, mul_pow, Real.sq_sqrt hld_pos.le,
              Real.sq_sqrt (show 0 ≤ σ_bound * ((D : ℝ) + 2 + (Uf : ℝ)) by positivity)]
            field_simp
      _ = 2 * (Uf : ℝ) * (n : ℝ) ^ (-((D : ℝ) + 2 + (Uf : ℝ))) := by
            rw [Real.rpow_def_of_pos hn_pos]; ring_nf
      _ ≤ (n : ℝ) ^ (-(D : ℝ)) := by
            have h2n : (2 : ℝ) * (Uf : ℝ) ≤ (n : ℝ) ^ (2 + (Uf : ℝ)) := by
              have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              have huf : (Uf : ℝ) ≤ (n : ℝ) ^ Uf := by
                have hnat : Uf ≤ 2 ^ Uf := Nat.lt_two_pow_self.le
                have hpow : (2 : ℝ) ^ Uf ≤ (n : ℝ) ^ Uf :=
                  pow_le_pow_left₀ (by norm_num) h2le Uf
                exact (by exact_mod_cast hnat : (Uf : ℝ) ≤ (2 : ℝ) ^ Uf).trans hpow
              calc 2 * (Uf : ℝ) ≤ (n : ℝ) * (n : ℝ) ^ Uf :=
                    mul_le_mul h2le huf (Nat.cast_nonneg _) (by positivity)
                _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ Uf := by gcongr; nlinarith
                _ = (n : ℝ) ^ (2 + (Uf : ℝ)) := by
                    rw [Real.rpow_add hn_pos, Real.rpow_natCast, Real.rpow_two]
            have hpow_pos : 0 < (n : ℝ) ^ (-((D : ℝ) + 2 + (Uf : ℝ))) :=
              Real.rpow_pos_of_pos hn_pos _
            calc 2 * (Uf : ℝ) * (n : ℝ) ^ (-((D : ℝ) + 2 + (Uf : ℝ)))
                ≤ (n : ℝ) ^ (2 + (Uf : ℝ)) * (n : ℝ) ^ (-((D : ℝ) + 2 + (Uf : ℝ))) :=
                    mul_le_mul_of_nonneg_right h2n hpow_pos.le
              _ = (n : ℝ) ^ (-(D : ℝ)) := by
                    rw [← Real.rpow_add hn_pos]; congr 1; ring
  refine one_sub_deficiency_le_of_forall_kernel _ _ F hF_ne fun T hT => ?_
  haveI : IsMarkovKernel T := hT
  let Qtilde : Measure (EuclideanSpace ℝ (Fin Uf)) :=
    (gaussExp Lc.toContinuousLinearMap n (A f₀)).bind T
  let s : ℝ := sSup {t : ℝ | ∃ f ∈ F,
      t = tvDist ((gaussExp Lc.toContinuousLinearMap n (A f)).bind T)
                 (gaussExp Lf.toContinuousLinearMap n f)}
  have hpointwise : ∀ v ∈ B,
      1 - s ≤ Qtilde.real {y | ‖y - (f₀ + ι v)‖ ≤ R} + (n : ℝ) ^ (-(D : ℝ)) := by
    intro v hv
    have hbdd : BddAbove {t : ℝ | ∃ f ∈ F,
        t = tvDist ((gaussExp Lc.toContinuousLinearMap n (A f)).bind T)
                   (gaussExp Lf.toContinuousLinearMap n f)} :=
      ⟨1, by rintro _ ⟨f, _, rfl⟩; exact tvDist_le_one _ _⟩
    have hle_s : tvDist Qtilde (gaussExp Lf.toContinuousLinearMap n (f₀ + ι v)) ≤ s := by
      have hmem : tvDist Qtilde (gaussExp Lf.toContinuousLinearMap n (f₀ + ι v)) ∈
          {t : ℝ | ∃ f ∈ F,
            t = tvDist ((gaussExp Lc.toContinuousLinearMap n (A f)).bind T)
                       (gaussExp Lf.toContinuousLinearMap n f)} :=
        ⟨f₀ + ι v, hfv_mem v hv, by rw [hA_fv v]⟩
      exact le_csSup hbdd hmem
    let E : Set (EuclideanSpace ℝ (Fin Uf)) := {y | ‖y - (f₀ + ι v)‖ ≤ R}
    have hE_meas : MeasurableSet E :=
      measurableSet_le (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
        measurable_const
    have hE_compl : Eᶜ = {y | R < ‖y - (f₀ + ι v)‖} := by
      ext y; simp [E, not_le]
    have htv := one_sub_tvDist_le Qtilde (gaussExp Lf.toContinuousLinearMap n (f₀ + ι v)) hE_meas
    rw [hE_compl] at htv
    linarith [htail v]
  have hpair_meas : MeasurableSet {p : EuclideanSpace ℝ (Fin Uf) × EuclideanSpace ℝ (Fin D) |
      ‖p.1 - (f₀ + ι p.2)‖ ≤ R} :=
    measurableSet_le
      (continuous_norm.comp (continuous_fst.sub
        (continuous_const.add (ι.continuous.comp continuous_snd)))).measurable
      measurable_const
  have hslice_bound : ∀ y : EuclideanSpace ℝ (Fin Uf),
      volume.real {v ∈ B | ‖y - (f₀ + ι v)‖ ≤ R} ≤ R ^ D * v1 := by
    intro y
    let u_y : EuclideanSpace ℝ (Fin D) :=
      bD.repr ((LinearMap.ker A.toLinearMap).orthogonalProjection (y - f₀))
    have hsub : {v ∈ B | ‖y - (f₀ + ι v)‖ ≤ R} ⊆ Metric.closedBall u_y R := by
      intro v hv
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : ‖y - (f₀ + ι v)‖ = ‖(y - f₀) - ι v‖ := by congr 1; abel
      have hproj : ‖u_y - v‖ ≤ ‖(y - f₀) - ι v‖ := by
        have hu : ι u_y = ((LinearMap.ker A.toLinearMap).orthogonalProjection (y - f₀) :
            EuclideanSpace ℝ (Fin Uf)) := by
          simp [ι, u_y]
        rw [← ι.norm_map (u_y - v), map_sub, hu]
        exact norm_ortho_proj_sub_le (LinearMap.ker A.toLinearMap) (y - f₀) (hι_ker v)
      rw [norm_sub_rev]
      exact hproj.trans (by
        have hv2 : ‖y - (f₀ + ι v)‖ ≤ R := hv.2
        calc ‖(y - f₀) - ι v‖ = ‖y - (f₀ + ι v)‖ := hdiff.symm
          _ ≤ R := hv2)
    calc volume.real {v ∈ B | ‖y - (f₀ + ι v)‖ ≤ R}
        ≤ volume.real (Metric.closedBall u_y R) := measureReal_mono hsub measure_closedBall_lt_top.ne
      _ = R ^ D * v1 := volume_real_closedBall_eq u_y hR_nonneg
  have htonelli : ∫⁻ v in B, Qtilde {y | ‖y - (f₀ + ι v)‖ ≤ R} ∂volume ≤
      ENNReal.ofReal (R ^ D * v1) := by
    let φ : EuclideanSpace ℝ (Fin Uf) → EuclideanSpace ℝ (Fin D) → ℝ≥0∞ :=
      fun y v => {p : EuclideanSpace ℝ (Fin Uf) × EuclideanSpace ℝ (Fin D) |
        ‖p.1 - (f₀ + ι p.2)‖ ≤ R}.indicator (fun _ => (1 : ℝ≥0∞)) (y, v)
    have hφ_meas : Measurable (Function.uncurry φ) := measurable_const.indicator hpair_meas
    calc ∫⁻ v in B, Qtilde {y | ‖y - (f₀ + ι v)‖ ≤ R} ∂volume
        = ∫⁻ v in B, ∫⁻ y, φ y v ∂Qtilde ∂volume := by
            refine lintegral_congr fun v => ?_
            have hm : MeasurableSet {y : EuclideanSpace ℝ (Fin Uf) | ‖y - (f₀ + ι v)‖ ≤ R} :=
              measurableSet_le (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
                measurable_const
            rw [← lintegral_indicator_one hm]
            rfl
      _ = ∫⁻ y, ∫⁻ v in B, φ y v ∂volume ∂Qtilde :=
            (lintegral_lintegral_swap (μ := Qtilde) (ν := volume.restrict B)
              (f := φ) hφ_meas.aemeasurable).symm
      _ = ∫⁻ y, volume {v ∈ B | ‖y - (f₀ + ι v)‖ ≤ R} ∂Qtilde := by
            refine lintegral_congr fun y => ?_
            have hmy : MeasurableSet {v : EuclideanSpace ℝ (Fin D) | ‖y - (f₀ + ι v)‖ ≤ R} :=
              measurableSet_le
                (continuous_norm.comp (continuous_const.sub (continuous_const.add ι.continuous))).measurable
                measurable_const
            have hset_eq : {v | v ∈ B ∧ ‖y - (f₀ + ι v)‖ ≤ R} =
                B ∩ {v : EuclideanSpace ℝ (Fin D) | ‖y - (f₀ + ι v)‖ ≤ R} := rfl
            rw [hset_eq, ← lintegral_indicator_one (hB_meas.inter hmy),
                ← lintegral_indicator hB_meas]
            refine lintegral_congr fun v => ?_
            by_cases hv : v ∈ B <;> by_cases hy : ‖y - (f₀ + ι v)‖ ≤ R <;>
              simp [φ, hv, hy, Set.indicator]
      _ ≤ ∫⁻ _y, ENNReal.ofReal (R ^ D * v1) ∂Qtilde := by
            refine lintegral_mono fun y => ?_
            have hfin_y : volume {v ∈ B | ‖y - (f₀ + ι v)‖ ≤ R} ≠ ∞ :=
              ne_top_of_le_ne_top hB_fin (measure_mono (fun _ h => h.1))
            rw [← ENNReal.ofReal_toReal hfin_y]
            exact ENNReal.ofReal_le_ofReal (hslice_bound y)
      _ = ENNReal.ofReal (R ^ D * v1) := by simp
  have havg : (1 - s - (n : ℝ) ^ (-(D : ℝ))) * volume.real B ≤ R ^ D * v1 := by
    have henn : ENNReal.ofReal (1 - s - (n : ℝ) ^ (-(D : ℝ))) * volume B ≤
        ENNReal.ofReal (R ^ D * v1) := by
      calc ENNReal.ofReal (1 - s - (n : ℝ) ^ (-(D : ℝ))) * volume B
          = ∫⁻ _ in B, ENNReal.ofReal (1 - s - (n : ℝ) ^ (-(D : ℝ))) ∂volume := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ v in B, Qtilde {y | ‖y - (f₀ + ι v)‖ ≤ R} ∂volume := by
              refine setLIntegral_mono' hB_meas fun v hv => ?_
              have hp := hpointwise v hv
              have hfin_q : Qtilde {y | ‖y - (f₀ + ι v)‖ ≤ R} ≠ ∞ := measure_ne_top _ _
              rw [← ENNReal.ofReal_toReal hfin_q]
              exact ENNReal.ofReal_le_ofReal (by
                change 1 - s - (n : ℝ) ^ (-(D : ℝ)) ≤ Qtilde.real {y | ‖y - (f₀ + ι v)‖ ≤ R}
                linarith)
        _ ≤ ENNReal.ofReal (R ^ D * v1) := htonelli
    by_cases hnonneg : 0 ≤ 1 - s - (n : ℝ) ^ (-(D : ℝ))
    · have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnonneg,
          ENNReal.toReal_ofReal (by positivity)] at hreal
      exact hreal
    · push_neg at hnonneg
      exact (mul_nonpos_of_nonpos_of_nonneg hnonneg.le hB_pos.le).trans (by positivity)
  have h1 : 1 - s - (n : ℝ) ^ (-(D : ℝ)) ≤
      (C₀ ^ D / r₀ ^ D) * (Real.log n / n) ^ ((D : ℝ) / 2) := by
    have hdiv : 1 - s - (n : ℝ) ^ (-(D : ℝ)) ≤ (R ^ D * v1) / volume.real B :=
      (le_div_iff₀ hB_pos).mpr havg
    calc 1 - s - (n : ℝ) ^ (-(D : ℝ))
        ≤ (R ^ D * v1) / (r₀ ^ D * v1) := by rwa [hB_vol] at hdiv
      _ = R ^ D / r₀ ^ D := mul_div_mul_right _ _ hv1_pos.ne'
      _ = (C₀ ^ D / r₀ ^ D) * (Real.log n / n) ^ ((D : ℝ) / 2) := by
            simp only [R, mul_pow]
            have hpow : (√(Real.log n / n)) ^ D = (Real.log n / n) ^ ((D : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hld_pos.le]
              congr 1; ring
            rw [hpow]; ring
  have h2 : (n : ℝ) ^ (-(D : ℝ)) ≤ (Real.log n / n) ^ ((D : ℝ) / 2) := by
    have hbase : (n : ℝ) ^ (-(2 : ℝ)) ≤ Real.log n / n := by
      have := inv_le_log_of_two_le hn
      calc (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ)⁻¹ / (n : ℝ) := by
            rw [Real.rpow_neg hn_pos.le, Real.rpow_two, sq, mul_inv, div_eq_mul_inv]
        _ ≤ Real.log n / (n : ℝ) := div_le_div_of_nonneg_right this hn_pos.le
    calc (n : ℝ) ^ (-(D : ℝ))
        = ((n : ℝ) ^ (-(2 : ℝ))) ^ ((D : ℝ) / 2) := by
            rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
      _ ≤ (Real.log n / n) ^ ((D : ℝ) / 2) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hn_pos.le _) hbase (by positivity)
  linarith

/-- Helper: product of `EuclideanSpace ℝ (Fin d₁)` and `EuclideanSpace ℝ (Fin d₂)` mapped into
`EuclideanSpace ℝ (Fin U)` via an orthonormal basis indexed by `Fin d₁ ⊕ Fin d₂` preserves
Lebesgue measure. -/
private lemma measurePreserving_ortho_prod {d₁ d₂ U : ℕ} (hdim : d₁ + d₂ = U)
    (e_lin : (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin U))
    (he_norm : ∀ p, ‖e_lin p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :
    MeasurePreserving e_lin (volume.prod volume) volume := by
  let b1 := EuclideanSpace.basisFun (Fin d₁) ℝ
  let b2 := EuclideanSpace.basisFun (Fin d₂) ℝ
  let σ : Fin d₁ ⊕ Fin d₂ ≃ Fin U :=
    finSumFinEquiv.trans (finCongr hdim)
  let v : Fin U → EuclideanSpace ℝ (Fin U) := fun k =>
    match σ.symm k with
    | Sum.inl i => e_lin (b1 i, 0)
    | Sum.inr j => e_lin (0, b2 j)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    have hinner : ∀ p q : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂),
        ⟪e_lin p, e_lin q⟫ = ⟪p.1, q.1⟫ + ⟪p.2, q.2⟫ := by
      intro p q
      have hp : ‖e_lin (p + q)‖ ^ 2 = ‖e_lin p + e_lin q‖ ^ 2 := by rw [map_add]
      have hm : ‖e_lin (p - q)‖ ^ 2 = ‖e_lin p - e_lin q‖ ^ 2 := by rw [map_sub]
      rw [he_norm, norm_add_sq_real] at hp
      rw [he_norm, norm_sub_sq_real] at hm
      have h1 : ‖p.1 + q.1‖ ^ 2 = ‖p.1‖ ^ 2 + 2 * ⟪p.1, q.1⟫ + ‖q.1‖ ^ 2 := norm_add_sq_real _ _
      have h2 : ‖p.2 + q.2‖ ^ 2 = ‖p.2‖ ^ 2 + 2 * ⟪p.2, q.2⟫ + ‖q.2‖ ^ 2 := norm_add_sq_real _ _
      have h3 : ‖p.1 - q.1‖ ^ 2 = ‖p.1‖ ^ 2 - 2 * ⟪p.1, q.1⟫ + ‖q.1‖ ^ 2 := norm_sub_sq_real _ _
      have h4 : ‖p.2 - q.2‖ ^ 2 = ‖p.2‖ ^ 2 - 2 * ⟪p.2, q.2⟫ + ‖q.2‖ ^ 2 := norm_sub_sq_real _ _
      change ‖p.1 + q.1‖ ^ 2 + ‖p.2 + q.2‖ ^ 2 = _ at hp
      change ‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2 = _ at hm
      linarith
    cases hk1 : σ.symm k₁ with
    | inl i₁ =>
      cases hk2 : σ.symm k₂ with
      | inl i₂ =>
        simp only [v, hk1, hk2]
        rw [hinner]
        have hiff : k₁ = k₂ ↔ i₁ = i₂ := by
          rw [← σ.symm.injective.eq_iff, hk1, hk2]; simp
        simp [orthonormal_iff_ite.mp b1.orthonormal, hiff]
      | inr j₂ =>
        simp only [v, hk1, hk2]
        rw [hinner]; simp [show k₁ ≠ k₂ from fun h => by rw [h, hk2] at hk1; cases hk1]
    | inr j₁ =>
      cases hk2 : σ.symm k₂ with
      | inl i₂ =>
        simp only [v, hk1, hk2]
        rw [hinner]; simp [show k₁ ≠ k₂ from fun h => by rw [h, hk2] at hk1; cases hk1]
      | inr j₂ =>
        simp only [v, hk1, hk2]
        rw [hinner]
        have hiff : k₁ = k₂ ↔ j₁ = j₂ := by
          rw [← σ.symm.injective.eq_iff, hk1, hk2]; simp
        simp [orthonormal_iff_ite.mp b2.orthonormal, hiff]
  let bU : OrthonormalBasis (Fin U) ℝ (EuclideanSpace ℝ (Fin U)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hv_ortho (by
      have hspan := finrank_span_eq_card hv_ortho.linearIndependent
      rw [Fintype.card_fin] at hspan
      have htop : Submodule.span ℝ (Set.range v) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hspan, finrank_euclideanSpace_fin])
      rw [htop, Submodule.top_orthogonal_eq_bot])
  have hmp1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d₁ → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d₁)
  have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d₂ → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d₂)
  have hmp_prod : MeasurePreserving
      (Prod.map (MeasurableEquiv.toLp 2 (Fin d₁ → ℝ)).symm
                (MeasurableEquiv.toLp 2 (Fin d₂ → ℝ)).symm)
      (volume.prod volume) (volume.prod volume) :=
    hmp1.prod hmp2
  have hmp_sum : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d₁ ⊕ Fin d₂ => ℝ)).symm
      (volume.prod volume) volume :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin d₁ ⊕ Fin d₂ => (volume : Measure ℝ))).symm
  have hmp_perm : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin U => ℝ) σ)
      volume volume :=
    measurePreserving_piCongrLeft (fun _ : Fin U => (volume : Measure ℝ)) σ
  have hmp_toLp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin U → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin U)).symm
  have hmp_bU : MeasurePreserving bU.repr.symm volume volume :=
    bU.repr.symm.measurePreserving
  have hcomp := ((((hmp_bU.comp hmp_toLp).comp hmp_perm).comp hmp_sum).comp hmp_prod)
  have hfun : ∀ p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂),
      bU.repr.symm ((MeasurableEquiv.toLp 2 (Fin U → ℝ))
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin U => ℝ) σ)
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d₁ ⊕ Fin d₂ => ℝ)).symm
            ((MeasurableEquiv.toLp 2 (Fin d₁ → ℝ)).symm p.1,
             (MeasurableEquiv.toLp 2 (Fin d₂ → ℝ)).symm p.2)))) = e_lin p := by
    intro p
    have hcoeff : ∀ k : Fin U,
        (MeasurableEquiv.piCongrLeft (fun _ : Fin U => ℝ) σ
          ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d₁ ⊕ Fin d₂ => ℝ)).symm
            (p.1.ofLp, p.2.ofLp))) k =
        match σ.symm k with
        | Sum.inl i => p.1 i
        | Sum.inr j => p.2 j := by
      intro k
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
            MeasurableEquiv.sumPiEquivProdPi]
      cases σ.symm k <;> rfl
    rw [← bU.sum_repr_symm]
    have hsum : ∑ k : Fin U, (match σ.symm k with | Sum.inl i => p.1 i | Sum.inr j => p.2 j) • bU k =
        ∑ s : Fin d₁ ⊕ Fin d₂, (match s with | Sum.inl i => p.1 i | Sum.inr j => p.2 j) •
          (match s with | Sum.inl i => e_lin (b1 i, 0) | Sum.inr j => e_lin (0, b2 j)) := by
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Equiv.symm_apply_apply]
      congr 1
      have hbv : bU (σ s) = v (σ s) := by
        simp [bU]
      rw [hbv]; simp [v]
    calc ∑ k : Fin U, _ • bU k
        = ∑ k : Fin U, (match σ.symm k with | Sum.inl i => p.1 i | Sum.inr j => p.2 j) • bU k := by
            refine Finset.sum_congr rfl fun k _ => by
              congr 1; exact hcoeff k
      _ = ∑ s : Fin d₁ ⊕ Fin d₂, _ := hsum
      _ = (∑ i : Fin d₁, p.1 i • e_lin (b1 i, 0)) + (∑ j : Fin d₂, p.2 j • e_lin (0, b2 j)) := by
            rw [Fintype.sum_sum_type]
      _ = e_lin (∑ i : Fin d₁, p.1 i • b1 i, 0) + e_lin (0, ∑ j : Fin d₂, p.2 j • b2 j) := by
            congr 1
            · have hp1 : (∑ i : Fin d₁, p.1 i • b1 i, (0 : EuclideanSpace ℝ (Fin d₂))) =
                  ∑ i : Fin d₁, p.1 i • (b1 i, (0 : EuclideanSpace ℝ (Fin d₂))) := by
                apply Prod.ext
                · simp [Prod.fst_sum]
                · simp [Prod.snd_sum]
              rw [hp1, map_sum]
              exact Finset.sum_congr rfl fun i _ => (map_smul e_lin (p.1 i) (b1 i, 0)).symm
            · have hp2 : ((0 : EuclideanSpace ℝ (Fin d₁)), ∑ j : Fin d₂, p.2 j • b2 j) =
                  ∑ j : Fin d₂, p.2 j • ((0 : EuclideanSpace ℝ (Fin d₁)), b2 j) := by
                apply Prod.ext
                · simp [Prod.fst_sum]
                · simp [Prod.snd_sum]
              rw [hp2, map_sum]
              exact Finset.sum_congr rfl fun j _ => (map_smul e_lin (p.2 j) (0, b2 j)).symm
      _ = e_lin p := by
            rw [← map_add]
            congr 1
            apply Prod.ext
            · simp [b1, EuclideanSpace.basisFun_apply]
              ext i; simp [Finset.sum_apply, PiLp.single_apply, Pi.single_apply]
            · simp [b2, EuclideanSpace.basisFun_apply]
              ext j; simp [Finset.sum_apply, PiLp.single_apply, Pi.single_apply]
  have hfun_eq : (⇑bU.repr.symm ∘ ⇑(MeasurableEquiv.toLp 2 (Fin U → ℝ)) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin U => ℝ) σ) ∘
      ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d₁ ⊕ Fin d₂ => ℝ)).symm ∘
      Prod.map (MeasurableEquiv.toLp 2 (Fin d₁ → ℝ)).symm
               (MeasurableEquiv.toLp 2 (Fin d₂ → ℝ)).symm) = ⇑e_lin := funext hfun
  have he_meas : Measurable (⇑e_lin) := hfun_eq ▸ hcomp.measurable
  exact ⟨he_meas, by rw [← hfun_eq]; exact hcomp.map_eq⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- **Theorem `S-thm:base_deficiency`, part (i), lower bound:**
Assuming `0 < Uc < Uf` (so `D = U_f - U_c ≥ 1`), there exists `c > 0` such that for all `n ≥ 2`,
`c (log n / n)^{D/2} ≤ 1 - δ(E_c^n, E_f^n)`. -/
theorem base_deficiency_lower {Uf Uc : ℕ}
    (hUc_pos : 0 < Uc) (hUc_lt : Uc < Uf)
    (A : EuclideanSpace ℝ (Fin Uf) →L[ℝ] EuclideanSpace ℝ (Fin Uc))
    (hsurj : Function.Surjective A)
    (Lf : EuclideanSpace ℝ (Fin Uf) ≃L[ℝ] EuclideanSpace ℝ (Fin Uf))
    (Lc : EuclideanSpace ℝ (Fin Uc) ≃L[ℝ] EuclideanSpace ℝ (Fin Uc))
    (F : Set (EuclideanSpace ℝ (Fin Uf)))
    (hcomp : IsCompact F) (hF : F.Nonempty) :
    let D := Uf - Uc
    ∃ c > 0, ∀ n : ℕ, 2 ≤ n →
      c * (Real.log n / n) ^ ((D : ℝ) / 2) ≤
        1 - deficiency (fun f => gaussExp Lc.toContinuousLinearMap n (A f))
          (gaussExp Lf.toContinuousLinearMap n) F := by
  intro D
  have hD_pos : 0 < D := Nat.sub_pos_of_lt hUc_lt
  have hker_dim : Module.finrank ℝ (LinearMap.ker A.toLinearMap) = D := ker_finrank_eq A hsurj
  have horth_dim : Module.finrank ℝ (LinearMap.ker A.toLinearMap)ᗮ = Uc :=
    ker_orth_finrank_eq A hsurj
  let bD : OrthonormalBasis (Fin D) ℝ (LinearMap.ker A.toLinearMap) :=
    (stdOrthonormalBasis ℝ (LinearMap.ker A.toLinearMap)).reindex
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, hker_dim]))
  let bC : OrthonormalBasis (Fin Uc) ℝ (LinearMap.ker A.toLinearMap)ᗮ :=
    (stdOrthonormalBasis ℝ (LinearMap.ker A.toLinearMap)ᗮ).reindex
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_fin, horth_dim]))
  let ιD : EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin Uf) :=
    (LinearMap.ker A.toLinearMap).subtypeₗᵢ.comp bD.repr.symm.toLinearIsometry
  let ιC : EuclideanSpace ℝ (Fin Uc) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin Uf) :=
    (LinearMap.ker A.toLinearMap)ᗮ.subtypeₗᵢ.comp bC.repr.symm.toLinearIsometry
  let e_lin : (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin Uc)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin Uf) :=
    { toFun := fun p => ιD p.1 + ιC p.2
      map_add' := fun p q => by simp [map_add]; abel
      map_smul' := fun r p => by simp [map_smul, smul_add] }
  have he_norm : ∀ p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin Uc),
      ‖e_lin p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    intro p
    have horth : ⟪ιD p.1, ιC p.2⟫ = 0 :=
      (bC.repr.symm p.2).2 (ιD p.1) (bD.repr.symm p.1).2
    rw [show e_lin p = ιD p.1 + ιC p.2 from rfl, norm_add_sq_real, horth,
        ιD.norm_map, ιC.norm_map]
    ring
  have he_inj : Function.Injective e_lin := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hsq := he_norm p
    rw [hp, norm_zero, zero_pow two_ne_zero] at hsq
    have h1 : ‖p.1‖ = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, norm_nonneg p.1]
    have h2 : ‖p.2‖ = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖, norm_nonneg p.2]
    exact Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2)
  have hdim_sum : D + Uc = Uf := Nat.sub_add_cancel hUc_lt.le
  have hdim_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin Uc)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin Uf)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        finrank_euclideanSpace_fin, hdim_sum]
  let e_equiv : (EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin Uc)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin Uf) :=
    LinearEquiv.ofBijective e_lin
      ⟨he_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp he_inj⟩
  have hmp_e : MeasurePreserving e_equiv (volume.prod volume) volume :=
    measurePreserving_ortho_prod hdim_sum e_equiv he_norm
  let A_perp_lin : EuclideanSpace ℝ (Fin Uc) →ₗ[ℝ] EuclideanSpace ℝ (Fin Uc) :=
    A.toLinearMap.comp ιC.toLinearMap
  have hAp_inj : Function.Injective A_perp_lin := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hmem_ker : ιC w ∈ LinearMap.ker A.toLinearMap := hw
    have hmem_orth : ιC w ∈ (LinearMap.ker A.toLinearMap)ᗮ := (bC.repr.symm w).2
    have h0_inner : ⟪ιC w, ιC w⟫ = 0 := hmem_orth (ιC w) hmem_ker
    have hzero : ιC w = 0 := inner_self_eq_zero.mp h0_inner
    exact ιC.injective (by simpa using hzero)
  let A_perp : EuclideanSpace ℝ (Fin Uc) ≃L[ℝ] EuclideanSpace ℝ (Fin Uc) :=
    (LinearEquiv.ofBijective A_perp_lin
      ⟨hAp_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hAp_inj⟩).toContinuousLinearEquiv
  have hA_e : ∀ p : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin Uc),
      A (e_equiv p) = A_perp p.2 := by
    intro p
    change A (ιD p.1 + ιC p.2) = A (ιC p.2)
    have hk : A (ιD p.1) = 0 := (bD.repr.symm p.1).2
    rw [map_add, hk, zero_add]
  let σ_c : ℝ := 2 * max (Uc : ℝ) 1 * max ‖Lc.toContinuousLinearMap‖ 1 ^ 2
  have hσ_c_pos : 0 < σ_c := by positivity
  let b : ℝ := √(σ_c * (Real.log (4 * max (Uc : ℝ) 1) + 1))
  have hb_pos : 0 < b := by
    apply Real.sqrt_pos.mpr
    have : 0 < Real.log (4 * max (Uc : ℝ) 1) :=
      Real.log_pos (by have := le_max_right (Uc : ℝ) 1; linarith)
    positivity
  have hcoarse_prob : ∀ (n : ℕ), 1 ≤ n → ∀ f : EuclideanSpace ℝ (Fin Uf),
      (1 / 2 : ℝ) ≤ (gaussExp Lc.toContinuousLinearMap n (A f)).real
        {g | ‖g - A f‖ ≤ b / √(n : ℝ)} := by
    intro n hn f
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    let E : Set (EuclideanSpace ℝ (Fin Uc)) := {g | ‖g - A f‖ ≤ b / √(n : ℝ)}
    have hE_meas : MeasurableSet E :=
      measurableSet_le (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
        measurable_const
    have hcompl : Eᶜ = {g | b / √(n : ℝ) < ‖g - A f‖} := by ext g; simp [E, not_le]
    have htail := gaussExp_tail_bound Lc.toContinuousLinearMap hn (A f) (R := b / √(n : ℝ)) (by positivity)
    have hlog_pos : 0 < Real.log (4 * max (Uc : ℝ) 1) :=
      Real.log_pos (by have := le_max_right (Uc : ℝ) 1; linarith)
    have htb : (gaussExp Lc.toContinuousLinearMap n (A f)).real Eᶜ ≤ 1 / 2 := by
      rw [hcompl]
      calc (gaussExp Lc.toContinuousLinearMap n (A f)).real {g | b / √(n : ℝ) < ‖g - A f‖}
          ≤ 2 * (Uc : ℝ) * Real.exp (-(n : ℝ) * (b / √(n : ℝ)) ^ 2 / σ_c) := htail
        _ = 2 * (Uc : ℝ) * Real.exp (-(Real.log (4 * max (Uc : ℝ) 1) + 1)) := by
              congr 2
              simp only [b, div_pow, Real.sq_sqrt hn_pos.le,
                Real.sq_sqrt (show 0 ≤ σ_c * (Real.log (4 * max (Uc : ℝ) 1) + 1) by positivity)]
              field_simp
        _ ≤ 2 * (Uc : ℝ) * (4 * max (Uc : ℝ) 1)⁻¹ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc Real.exp (-(Real.log (4 * max (Uc : ℝ) 1) + 1))
                  ≤ Real.exp (-Real.log (4 * max (Uc : ℝ) 1)) :=
                      Real.exp_le_exp.mpr (by linarith)
                _ = (4 * max (Uc : ℝ) 1)⁻¹ := by
                      rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ ≤ 1 / 2 := by
              have hle : (Uc : ℝ) ≤ max (Uc : ℝ) 1 := le_max_left _ _
              have hpos : 0 < max (Uc : ℝ) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
              calc 2 * (Uc : ℝ) * (4 * max (Uc : ℝ) 1)⁻¹
                  ≤ 2 * max (Uc : ℝ) 1 * (4 * max (Uc : ℝ) 1)⁻¹ :=
                      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                _ = 1 / 2 := by field_simp; ring
    have hadd : (gaussExp Lc.toContinuousLinearMap n (A f)).real E +
        (gaussExp Lc.toContinuousLinearMap n (A f)).real Eᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hE_meas]; simp
    linarith
  rcases hcomp.isBounded.subset_closedBall 0 with ⟨R_F, hF_sub⟩
  let R₁ : ℝ := max R_F 0 + 1
  have hR₁_pos : 0 < R₁ := by positivity
  let F₁ : Set (EuclideanSpace ℝ (Fin Uf)) := Metric.closedBall 0 R₁
  have hF₁_meas : MeasurableSet F₁ := measurableSet_closedBall
  have hball_in_F₁ : ∀ f ∈ F, ∀ y, ‖y - f‖ ≤ 1 → y ∈ F₁ := by
    intro f hf y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    have hf_norm : ‖f‖ ≤ max R_F 0 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hF_sub hf : ‖f‖ ≤ R_F).trans
        (le_max_left _ _)
    calc ‖y‖ = ‖(y - f) + f‖ := by congr 1; abel
      _ ≤ ‖y - f‖ + ‖f‖ := norm_add_le _ _
      _ ≤ 1 + max R_F 0 := add_le_add hy hf_norm
      _ = R₁ := by ring
  let lam : ℝ := ‖Lf.symm.toContinuousLinearMap‖ ^ 2
  have hlam_pos : 0 < lam := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro h0
    have hUf_pos : 0 < Uf := lt_trans hUc_pos hUc_lt
    have := congrArg (fun T : EuclideanSpace ℝ (Fin Uf) →L[ℝ] EuclideanSpace ℝ (Fin Uf) =>
      T (Lf (EuclideanSpace.single ⟨0, hUf_pos⟩ 1))) h0
    simp at this
  let b' : ℝ := min (1 / 2) (b / max ‖A‖ 1)
  have hb'_pos : 0 < b' := lt_min (by norm_num) (by positivity)
  let c₁ : ℝ := min (1 / 2) (√((D : ℝ) / lam))
  have hc₁_pos : 0 < c₁ := by
    have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
    exact lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hDr hlam_pos))
  have hc₁_le_half : c₁ ≤ 1 / 2 := min_le_left _ _
  have hlam_c₁ : lam * c₁ ^ 2 ≤ (D : ℝ) := by
    have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
    calc lam * c₁ ^ 2
        ≤ lam * (√((D : ℝ) / lam)) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hc₁_pos.le (min_le_right _ _) 2) hlam_pos.le
      _ = (D : ℝ) := by rw [Real.sq_sqrt (div_pos hDr hlam_pos).le]; field_simp
  let vD : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1)
  let vC : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin Uc)) 1)
  have hvD_pos : 0 < vD := volume_real_unit_ball_pos D
  have hvC_pos : 0 < vC := volume_real_unit_ball_pos Uc
  let rC_slice : ℝ := 2 * b * ‖A_perp.symm.toContinuousLinearMap‖
  have hAp_pos : 0 < ‖A_perp.symm.toContinuousLinearMap‖ := by
    apply norm_pos_iff.mpr
    intro h0
    have := congrArg (fun T : EuclideanSpace ℝ (Fin Uc) →L[ℝ] EuclideanSpace ℝ (Fin Uc) =>
      T (A_perp (EuclideanSpace.single ⟨0, hUc_pos⟩ 1))) h0
    simp at this
  let C_vol : ℝ := (R₁ ^ D * vD) * (rC_slice ^ Uc * vC)
  have hC_vol_pos : 0 < C_vol := by positivity
  let c_dens : ℝ :=
    |Lf.toLinearEquiv.det.val|⁻¹ * (2 * Real.pi) ^ (-(Uf : ℝ) / 2) *
      Real.exp (-lam * b' ^ 2 / 2)
  have hc_dens_pos : 0 < c_dens := by
    have hdet : Lf.toLinearEquiv.det.val ≠ 0 := Units.ne_zero _
    positivity
  let c_min : ℝ := min ((2 * C_vol)⁻¹) c_dens
  have hc_min_pos : 0 < c_min := lt_min (by positivity) hc_dens_pos
  let c_final : ℝ := c_min * (c₁ ^ D * vD) * (b' ^ Uc * vC)
  refine ⟨c_final, by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hld_pos : 0 < Real.log n / n := log_div_pos hn
  have hld_le_one : Real.log n / n ≤ 1 := log_div_le_one hn
  let S : EuclideanSpace ℝ (Fin Uc) → Set (EuclideanSpace ℝ (Fin Uf)) :=
    fun g => {y ∈ F₁ | ‖A y - g‖ ≤ 2 * b / √(n : ℝ)}
  have hS_meas : ∀ g, MeasurableSet (S g) := fun g =>
    hF₁_meas.inter
      (measurableSet_le (continuous_norm.comp (A.continuous.sub continuous_const)).measurable
        measurable_const)
  have hS_fin : ∀ g, volume (S g) ≠ ∞ := fun g =>
    ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono (fun _ h => h.1))
  have hS_vol : ∀ g, volume.real (S g) ≤ C_vol * (n : ℝ) ^ (-(Uc : ℝ) / 2) := by
    intro g
    let B1 : Set (EuclideanSpace ℝ (Fin D)) := Metric.closedBall 0 R₁
    let B2 : Set (EuclideanSpace ℝ (Fin Uc)) :=
      Metric.closedBall (A_perp.symm g) (rC_slice / √(n : ℝ))
    have hsub : e_equiv ⁻¹' S g ⊆ B1 ×ˢ B2 := by
      rintro ⟨u, w⟩ ⟨hy1, hy2⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hsq := he_norm (u, w)
        have hbd : ‖e_lin (u, w)‖ ≤ R₁ := by
          have : e_lin (u, w) = e_equiv (u, w) := rfl
          rw [this]
          simpa [F₁, Metric.mem_closedBall, dist_zero_right] using hy1
        have hsq_bd : ‖e_lin (u, w)‖ ^ 2 ≤ R₁ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbd 2
        have hsq_u : ‖u‖ ^ 2 ≤ R₁ ^ 2 := by
          have h1 : ‖e_lin (u, w)‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := hsq
          nlinarith [sq_nonneg ‖w‖]
        nlinarith [norm_nonneg u, hR₁_pos]
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hAw : ‖A_perp w - g‖ ≤ 2 * b / √(n : ℝ) := by rwa [hA_e (u, w)] at hy2
        have hdiff : w - A_perp.symm g = A_perp.symm.toContinuousLinearMap (A_perp w - g) := by
          simp [map_sub]
        rw [hdiff]
        calc ‖A_perp.symm.toContinuousLinearMap (A_perp w - g)‖
            ≤ ‖A_perp.symm.toContinuousLinearMap‖ * ‖A_perp w - g‖ :=
                A_perp.symm.toContinuousLinearMap.le_opNorm _
          _ ≤ ‖A_perp.symm.toContinuousLinearMap‖ * (2 * b / √(n : ℝ)) :=
                mul_le_mul_of_nonneg_left hAw (norm_nonneg _)
          _ = rC_slice / √(n : ℝ) := by simp only [rC_slice]; ring
    have hprod_fin : (volume.prod volume) (B1 ×ˢ B2) ≠ ∞ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
    calc volume.real (S g)
        = (volume.prod volume).real (e_equiv ⁻¹' S g) := by
            rw [measureReal_def, measureReal_def, hmp_e.measure_preimage (hS_meas g).nullMeasurableSet]
      _ ≤ (volume.prod volume).real (B1 ×ˢ B2) := measureReal_mono hsub hprod_fin
      _ = volume.real B1 * volume.real B2 := by
            rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl
      _ = (R₁ ^ D * vD) * ((rC_slice / √(n : ℝ)) ^ Uc * vC) := by
            rw [volume_real_closedBall_eq 0 hR₁_pos.le,
                volume_real_closedBall_eq (A_perp.symm g) (by positivity)]
      _ = C_vol * (n : ℝ) ^ (-(Uc : ℝ) / 2) := by
            simp only [C_vol, div_pow]
            have hpow : ((√(n : ℝ)) ^ Uc)⁻¹ = (n : ℝ) ^ (-(Uc : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
                  ← Real.rpow_neg hn_pos.le]
              congr 1; ring
            rw [div_eq_mul_inv, hpow]; ring
  let Tfun : EuclideanSpace ℝ (Fin Uc) → Measure (EuclideanSpace ℝ (Fin Uf)) :=
    fun g => if 0 < volume (S g) then (volume (S g))⁻¹ • volume.restrict (S g) else Measure.dirac 0
  have hpair_S : MeasurableSet {p : EuclideanSpace ℝ (Fin Uc) × EuclideanSpace ℝ (Fin Uf) |
      p.2 ∈ S p.1} :=
    (hF₁_meas.preimage measurable_snd).inter
      (measurableSet_le
        (continuous_norm.comp ((A.continuous.comp continuous_snd).sub continuous_fst)).measurable
        measurable_const)
  have hmeas_volS : ∀ (E : Set (EuclideanSpace ℝ (Fin Uf))), MeasurableSet E →
      Measurable (fun g => volume (S g ∩ E)) := by
    intro E hE
    have h1 : ∀ g, volume (S g ∩ E) =
        ∫⁻ y, {p : EuclideanSpace ℝ (Fin Uc) × EuclideanSpace ℝ (Fin Uf) |
          p.2 ∈ S p.1 ∧ p.2 ∈ E}.indicator (fun _ => (1 : ℝ≥0∞)) (g, y) ∂volume := by
      intro g
      rw [← lintegral_indicator_one ((hS_meas g).inter hE)]
      rfl
    simp_rw [h1]
    exact Measurable.lintegral_prod_right'
      (measurable_const.indicator (hpair_S.inter (hE.preimage measurable_snd)))
  let T : Kernel (EuclideanSpace ℝ (Fin Uc)) (EuclideanSpace ℝ (Fin Uf)) :=
    { toFun := Tfun
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
        have hpos_meas : MeasurableSet {g | 0 < volume (S g)} := by
          rw [show {g | 0 < volume (S g)} = (fun g => volume (S g ∩ univ)) ⁻¹' Ioi 0 by
            ext g; simp]
          exact (hmeas_volS univ MeasurableSet.univ) measurableSet_Ioi
        have heq : (fun g => Tfun g E) =
            fun g => if 0 < volume (S g) then (volume (S g ∩ univ))⁻¹ * volume (S g ∩ E)
              else (Measure.dirac 0) E := by
          ext g
          by_cases h : 0 < volume (S g)
          · simp [Tfun, h, Measure.smul_apply, Measure.restrict_apply hE, Set.inter_comm]
          · simp [Tfun, h]
        rw [heq]
        exact Measurable.ite hpos_meas
          (((hmeas_volS univ MeasurableSet.univ).inv).mul (hmeas_volS E hE))
          measurable_const }
  have hTmarkov : IsMarkovKernel T := by
    refine ⟨fun g => ?_⟩
    by_cases h : 0 < volume (S g)
    · constructor
      simp only [T, Kernel.coe_mk, Tfun, h, ite_true, Measure.smul_apply,
        Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul]
      exact ENNReal.inv_mul_cancel h.ne' (hS_fin g)
    · simp only [T, Kernel.coe_mk, Tfun, h, ite_false]; infer_instance
  haveI : IsMarkovKernel T := hTmarkov
  refine le_one_sub_deficiency_of_kernel _ _ F hF T fun f hf => ?_
  let rD : ℝ := c₁ * √(Real.log n / n)
  let rC : ℝ := b' / √(n : ℝ)
  have hrD_nonneg : 0 ≤ rD := by positivity
  have hrC_nonneg : 0 ≤ rC := by positivity
  let BD : Set (EuclideanSpace ℝ (Fin D)) := Metric.closedBall 0 rD
  let BC : Set (EuclideanSpace ℝ (Fin Uc)) := Metric.closedBall 0 rC
  let N : Set (EuclideanSpace ℝ (Fin Uf)) := (fun y => f + e_equiv y) '' (BD ×ˢ BC)
  have he_symm_cont : Continuous e_equiv.symm :=
    e_equiv.symm.toLinearMap.continuous_of_finiteDimensional
  have hN_meas : MeasurableSet N := by
    have : N = (fun y => e_equiv.symm (y - f)) ⁻¹' (BD ×ˢ BC) := by
      ext y; constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro hy; exact ⟨e_equiv.symm (y - f), hy, by simp⟩
    rw [this]
    exact (measurableSet_closedBall.prod measurableSet_closedBall).preimage
      (he_symm_cont.comp (continuous_id.sub continuous_const)).measurable
  have hN_vol_eq : volume N = volume (BD ×ˢ BC) := by
    have heq_img : N = (fun y => f + y) '' (e_equiv '' (BD ×ˢ BC)) := by
      ext y; simp [N, mem_image, eq_neg_add_iff_add_eq]
    rw [heq_img, measure_image_add_left_local f]
    have hpre : e_equiv ⁻¹' (e_equiv '' (BD ×ˢ BC)) = BD ×ˢ BC :=
      Set.preimage_image_eq _ e_equiv.injective
    have hm_img : MeasurableSet (e_equiv '' (BD ×ˢ BC)) := by
      rw [show e_equiv '' (BD ×ˢ BC) = e_equiv.symm ⁻¹' (BD ×ˢ BC) by
        ext y
        constructor
        · rintro ⟨p, hp, rfl⟩; simpa using hp
        · intro hy; exact ⟨e_equiv.symm y, hy, e_equiv.apply_symm_apply y⟩]
      exact (measurableSet_closedBall.prod measurableSet_closedBall).preimage
        he_symm_cont.measurable
    rw [← hmp_e.measure_preimage hm_img.nullMeasurableSet, hpre]
    rfl
  have hN_vol : volume.real N = (c₁ ^ D * vD) * (b' ^ Uc * vC) *
      (Real.log n / n) ^ ((D : ℝ) / 2) * (n : ℝ) ^ (-(Uc : ℝ) / 2) := by
    rw [measureReal_def, hN_vol_eq]
    change ((volume.prod volume) (BD ×ˢ BC)).toReal = _
    rw [Measure.prod_prod, ENNReal.toReal_mul]
    change volume.real BD * volume.real BC = _
    rw [volume_real_closedBall_eq 0 hrD_nonneg, volume_real_closedBall_eq 0 hrC_nonneg]
    simp only [rD, rC, mul_pow, div_pow]
    have hpowD : (√(Real.log n / n)) ^ D = (Real.log n / n) ^ ((D : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hld_pos.le]
      congr 1; ring
    have hpowC : ((√(n : ℝ)) ^ Uc)⁻¹ = (n : ℝ) ^ (-(Uc : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_neg hn_pos.le]
      congr 1; ring
    rw [hpowD, div_eq_mul_inv (b' ^ Uc), hpowC]; ring
  have hN_fin : volume N ≠ ∞ := by
    rw [hN_vol_eq]
    change (volume.prod volume) (BD ×ˢ BC) ≠ ∞
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
  have hN_prop : ∀ y ∈ N, y ∈ F₁ ∧ ‖y - f‖ ^ 2 ≤ rD ^ 2 + rC ^ 2 ∧
      ‖A (y - f)‖ ≤ b / √(n : ℝ) := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hu' : ‖u‖ ≤ rD := by simpa [BD, Metric.mem_closedBall, dist_zero_right] using hu
    have hw' : ‖w‖ ≤ rC := by simpa [BC, Metric.mem_closedBall, dist_zero_right] using hw
    have hsq : ‖f + e_equiv (u, w) - f‖ ^ 2 ≤ rD ^ 2 + rC ^ 2 := by
      rw [add_sub_cancel_left]
      change ‖e_lin (u, w)‖ ^ 2 ≤ rD ^ 2 + rC ^ 2
      rw [he_norm]
      nlinarith [norm_nonneg u, norm_nonneg w]
    have hdist1 : ‖f + e_equiv (u, w) - f‖ ≤ 1 := by
      have hrD_half : rD ≤ 1 / 2 := by
        calc rD = c₁ * √(Real.log n / n) := rfl
          _ ≤ (1 / 2) * 1 := mul_le_mul hc₁_le_half (Real.sqrt_le_one.mpr hld_le_one)
                (Real.sqrt_nonneg _) (by norm_num)
          _ = 1 / 2 := mul_one _
      have hrC_half : rC ≤ 1 / 2 := by
        calc rC = b' / √(n : ℝ) := rfl
          _ ≤ (1 / 2) / 1 := div_le_div₀ (by norm_num) (min_le_left _ _) one_pos
                (by have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
                    exact Real.one_le_sqrt.mpr this)
          _ = 1 / 2 := div_one _
      have htri : ‖f + e_equiv (u, w) - f‖ ≤ ‖u‖ + ‖w‖ := by
        rw [add_sub_cancel_left]
        exact (norm_add_le (ιD u) (ιC w)).trans_eq (by rw [ιD.norm_map, ιC.norm_map])
      linarith
    have hA_bd : ‖A (f + e_equiv (u, w) - f)‖ ≤ b / √(n : ℝ) := by
      rw [add_sub_cancel_left, show e_equiv (u, w) = ιD u + ιC w from rfl,
          map_add, show A (ιD u) = 0 from (bD.repr.symm u).2, zero_add]
      calc ‖A (ιC w)‖ ≤ max ‖A‖ 1 * ‖ιC w‖ :=
              (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        _ = max ‖A‖ 1 * ‖w‖ := by rw [ιC.norm_map]
        _ ≤ max ‖A‖ 1 * rC := mul_le_mul_of_nonneg_left hw' (by positivity)
        _ ≤ max ‖A‖ 1 * ((b / max ‖A‖ 1) / √(n : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)) (by positivity)
        _ = b / √(n : ℝ) := by field_simp
    exact ⟨hball_in_F₁ f hf _ hdist1, hsq, hA_bd⟩
  have hmin_coarse : ∀ E : Set (EuclideanSpace ℝ (Fin Uf)), MeasurableSet E →
      (c_min * (n : ℝ) ^ ((Uc : ℝ) / 2)) * volume.real (N ∩ E) ≤
        ((gaussExp Lc.toContinuousLinearMap n (A f)).bind T).real E := by
    intro E hE
    let G : Set (EuclideanSpace ℝ (Fin Uc)) := {g | ‖g - A f‖ ≤ b / √(n : ℝ)}
    have hG_meas : MeasurableSet G :=
      measurableSet_le (continuous_norm.comp (continuous_id.sub continuous_const)).measurable
        measurable_const
    have hN_in_S : ∀ g ∈ G, N ⊆ S g := by
      intro g hg y hy
      rcases hN_prop y hy with ⟨hy1, _, hyA⟩
      refine ⟨hy1, ?_⟩
      have htri : ‖A y - g‖ ≤ ‖A (y - f)‖ + ‖g - A f‖ := by
        calc ‖A y - g‖ = ‖(A y - A f) - (g - A f)‖ := by congr 1; abel
          _ ≤ ‖A y - A f‖ + ‖g - A f‖ := norm_sub_le _ _
          _ = ‖A (y - f)‖ + ‖g - A f‖ := by rw [map_sub]
      have hsum : b / √(n : ℝ) + b / √(n : ℝ) = 2 * b / √(n : ℝ) := by ring
      linarith [show ‖g - A f‖ ≤ b / √(n : ℝ) from hg]
    have hT_low : ∀ g ∈ G,
        ENNReal.ofReal ((C_vol * (n : ℝ) ^ (-(Uc : ℝ) / 2))⁻¹) * volume (N ∩ E) ≤ T g E := by
      intro g hg
      by_cases hpos : 0 < volume (S g)
      · simp only [T, Kernel.coe_mk, Tfun, hpos, ite_true, Measure.smul_apply,
          Measure.restrict_apply hE, smul_eq_mul]
        have hsub : N ∩ E ⊆ E ∩ S g := fun y hy => ⟨hy.2, hN_in_S g hg hy.1⟩
        have hvol_le : (volume (S g)).toReal ≤ C_vol * (n : ℝ) ^ (-(Uc : ℝ) / 2) := hS_vol g
        have hinv_le : ENNReal.ofReal ((C_vol * (n : ℝ) ^ (-(Uc : ℝ) / 2))⁻¹) ≤ (volume (S g))⁻¹ := by
          rw [← ENNReal.ofReal_toReal (hS_fin g),
              ← ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hpos.ne' (hS_fin g))]
          exact ENNReal.ofReal_le_ofReal
            (inv_anti₀ (ENNReal.toReal_pos hpos.ne' (hS_fin g)) hvol_le)
        exact mul_le_mul' hinv_le (measure_mono hsub)
      · have hzero : volume (S g) = 0 := by simpa using hpos
        have hNE0 : volume (N ∩ E) = 0 :=
          le_antisymm ((measure_mono (fun y hy => hN_in_S g hg hy.1)).trans_eq hzero) bot_le
        simp [hNE0]
    have henn : ENNReal.ofReal ((1 / 2 : ℝ) * (C_vol * (n : ℝ) ^ (-(Uc : ℝ) / 2))⁻¹) *
        volume (N ∩ E) ≤ ((gaussExp Lc.toContinuousLinearMap n (A f)).bind T) E := by
      rw [Measure.bind_apply hE T.measurable.aemeasurable]
      calc ENNReal.ofReal ((1 / 2 : ℝ) * (C_vol * (n : ℝ) ^ (-(Uc : ℝ) / 2))⁻¹) * volume (N ∩ E)
          = ENNReal.ofReal (1 / 2) *
              (ENNReal.ofReal ((C_vol * (n : ℝ) ^ (-(Uc : ℝ) / 2))⁻¹) * volume (N ∩ E)) := by
              rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
        _ ≤ (gaussExp Lc.toContinuousLinearMap n (A f)) G *
              (ENNReal.ofReal ((C_vol * (n : ℝ) ^ (-(Uc : ℝ) / 2))⁻¹) * volume (N ∩ E)) := by
              refine mul_le_mul' ?_ le_rfl
              rw [← ENNReal.ofReal_toReal (measure_ne_top _ G)]
              exact ENNReal.ofReal_le_ofReal (hcoarse_prob n (by omega) f)
        _ = ∫⁻ _ in G, ENNReal.ofReal ((C_vol * (n : ℝ) ^ (-(Uc : ℝ) / 2))⁻¹) *
              volume (N ∩ E) ∂(gaussExp Lc.toContinuousLinearMap n (A f)) := by
              rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ g in G, T g E ∂(gaussExp Lc.toContinuousLinearMap n (A f)) :=
              setLIntegral_mono' hG_meas hT_low
        _ ≤ ∫⁻ g, T g E ∂(gaussExp Lc.toContinuousLinearMap n (A f)) :=
              setLIntegral_le_lintegral _ _
    have hreal := ENNReal.toReal_mono (measure_ne_top _ _) henn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    have hsimp : (1 / 2 : ℝ) * (C_vol * (n : ℝ) ^ (-(Uc : ℝ) / 2))⁻¹ =
        (2 * C_vol)⁻¹ * (n : ℝ) ^ ((Uc : ℝ) / 2) := by
      rw [mul_inv, show -(Uc : ℝ) / 2 = -((Uc : ℝ) / 2) by ring,
          Real.rpow_neg hn_pos.le, inv_inv]
      ring
    rw [hsimp] at hreal
    calc c_min * (n : ℝ) ^ ((Uc : ℝ) / 2) * volume.real (N ∩ E)
        ≤ (2 * C_vol)⁻¹ * (n : ℝ) ^ ((Uc : ℝ) / 2) * volume.real (N ∩ E) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) measureReal_nonneg
      _ ≤ ((gaussExp Lc.toContinuousLinearMap n (A f)).bind T).real E := hreal
  have hmin_fine : ∀ E : Set (EuclideanSpace ℝ (Fin Uf)), MeasurableSet E →
      (c_min * (n : ℝ) ^ ((Uc : ℝ) / 2)) * volume.real (N ∩ E) ≤
        (gaussExp Lf.toContinuousLinearMap n f).real E := by
    intro E hE
    have hbound : (n : ℝ) ^ ((Uc : ℝ) / 2) * Real.exp (-lam * b' ^ 2 / 2) ≤
        (n : ℝ) ^ ((Uf : ℝ) / 2) *
          Real.exp (-(n : ℝ) * lam * (rD ^ 2 + rC ^ 2) / 2) := by
      have hexp : -(n : ℝ) * lam * (rD ^ 2 + rC ^ 2) / 2 =
          -(lam * c₁ ^ 2 / 2) * Real.log n - lam * b' ^ 2 / 2 := by
        simp only [rD, rC, mul_pow, div_pow, Real.sq_sqrt hld_pos.le, Real.sq_sqrt hn_pos.le]
        field_simp; ring
      rw [hexp, sub_eq_add_neg, Real.exp_add, ← mul_assoc,
          show -(lam * b' ^ 2 / 2) = -lam * b' ^ 2 / 2 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hpow_log : Real.exp (-(lam * c₁ ^ 2 / 2) * Real.log n) =
          (n : ℝ) ^ (-(lam * c₁ ^ 2 / 2)) := by
        rw [Real.rpow_def_of_pos hn_pos]; ring_nf
      rw [hpow_log, ← Real.rpow_add hn_pos]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) ?_
      have hD_cast : (D : ℝ) = (Uf : ℝ) - (Uc : ℝ) := by
        have h := hdim_sum
        have : (D : ℝ) + (Uc : ℝ) = (Uf : ℝ) := by exact_mod_cast h
        linarith
      linarith
    have hlow_dens := gaussExp_minorize Lf (n := n) (by omega) f hN_meas
      (r := √(rD ^ 2 + rC ^ 2))
      (fun y hy => by
        have hsq := (hN_prop y hy).2.1
        calc ‖y - f‖ = √(‖y - f‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ √(rD ^ 2 + rC ^ 2) := Real.sqrt_le_sqrt hsq)
      hE
    rw [Real.sq_sqrt (by positivity)] at hlow_dens
    calc c_min * (n : ℝ) ^ ((Uc : ℝ) / 2) * volume.real (N ∩ E)
        ≤ c_dens * (n : ℝ) ^ ((Uc : ℝ) / 2) * volume.real (N ∩ E) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) measureReal_nonneg
      _ = |Lf.toLinearEquiv.det.val|⁻¹ * (2 * Real.pi) ^ (-(Uf : ℝ) / 2) *
            ((n : ℝ) ^ ((Uc : ℝ) / 2) * Real.exp (-lam * b' ^ 2 / 2)) *
            volume.real (N ∩ E) := by simp only [c_dens]; ring
      _ ≤ |Lf.toLinearEquiv.det.val|⁻¹ * (2 * Real.pi) ^ (-(Uf : ℝ) / 2) *
            ((n : ℝ) ^ ((Uf : ℝ) / 2) * Real.exp (-(n : ℝ) * lam * (rD ^ 2 + rC ^ 2) / 2)) *
            volume.real (N ∩ E) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hbound (by positivity)) measureReal_nonneg
      _ = (n : ℝ) ^ ((Uf : ℝ) / 2) * |Lf.toLinearEquiv.det.val|⁻¹ *
            (2 * Real.pi) ^ (-(Uf : ℝ) / 2) *
            Real.exp (-(n : ℝ) * lam * (rD ^ 2 + rC ^ 2) / 2) *
            volume.real (N ∩ E) := by ring
      _ ≤ (gaussExp Lf.toContinuousLinearMap n f).real E := hlow_dens
  have htv := le_one_sub_tvDist_of_minorize
    ((gaussExp Lc.toContinuousLinearMap n (A f)).bind T)
    (gaussExp Lf.toContinuousLinearMap n f)
    hN_meas hN_fin hmin_coarse hmin_fine
  calc c_final * (Real.log n / n) ^ ((D : ℝ) / 2)
      = (c_min * (n : ℝ) ^ ((Uc : ℝ) / 2)) * volume.real N := by
          rw [hN_vol]; simp only [c_final]
          have hcancel : (n : ℝ) ^ ((Uc : ℝ) / 2) * (n : ℝ) ^ (-(Uc : ℝ) / 2) = 1 := by
            rw [← Real.rpow_add hn_pos, show (Uc : ℝ) / 2 + -(Uc : ℝ) / 2 = 0 by ring,
                Real.rpow_zero]
          calc c_min * (c₁ ^ D * vD) * (b' ^ Uc * vC) * (Real.log n / n) ^ ((D : ℝ) / 2)
              = c_min * (c₁ ^ D * vD) * (b' ^ Uc * vC) * (Real.log n / n) ^ ((D : ℝ) / 2) *
                  ((n : ℝ) ^ ((Uc : ℝ) / 2) * (n : ℝ) ^ (-(Uc : ℝ) / 2)) := by rw [hcancel, mul_one]
            _ = _ := by ring
    _ ≤ 1 - tvDist ((gaussExp Lc.toContinuousLinearMap n (A f)).bind T)
          (gaussExp Lf.toContinuousLinearMap n f) := htv

/-- **Theorem `S-thm:base_deficiency` (Deficiency between billing bases):**
For a compact parameter set `F ⊂ ℝ^{U_f}` with nonempty interior, a surjective linear map
`A : ℝ^{U_f} →L[ℝ] ℝ^{U_c}` with `0 < U_c < U_f` and `D = U_f - U_c`, and invertible linear
maps `L_f, L_c` defining positive definite covariances `Σ_f = L_f L_fᵀ` and `Σ_c = L_c L_cᵀ`,
there exist `c, C > 0` and an integer `n₁ ≥ 1` (free of `n`) such that:
1. For all `n ≥ 2`: `c (log n / n)^{D/2} ≤ 1 - δ(E_c^n, E_f^n) ≤ C (log n / n)^{D/2}`;
2. For all `n ≥ 1`: `δ(E_f^{n₁ n}, E_c^n) = 0`. -/
theorem base_deficiency {Uf Uc : ℕ}
    (hUc_pos : 0 < Uc) (hUc_lt : Uc < Uf)
    (A : EuclideanSpace ℝ (Fin Uf) →L[ℝ] EuclideanSpace ℝ (Fin Uc))
    (hsurj : Function.Surjective A)
    (Lf : EuclideanSpace ℝ (Fin Uf) ≃L[ℝ] EuclideanSpace ℝ (Fin Uf))
    (Lc : EuclideanSpace ℝ (Fin Uc) ≃L[ℝ] EuclideanSpace ℝ (Fin Uc))
    (F : Set (EuclideanSpace ℝ (Fin Uf)))
    (hcomp : IsCompact F) (hint : (interior F).Nonempty) :
    let D := Uf - Uc
    ∃ (c C : ℝ) (n₁ : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ n₁ ∧
      (∀ n : ℕ, 2 ≤ n →
        c * (Real.log n / n) ^ ((D : ℝ) / 2) ≤
          1 - deficiency (fun f => gaussExp Lc.toContinuousLinearMap n (A f))
            (gaussExp Lf.toContinuousLinearMap n) F ∧
        1 - deficiency (fun f => gaussExp Lc.toContinuousLinearMap n (A f))
          (gaussExp Lf.toContinuousLinearMap n) F ≤
          C * (Real.log n / n) ^ ((D : ℝ) / 2)) ∧
      (∀ n : ℕ, 1 ≤ n →
        deficiency (gaussExp Lf.toContinuousLinearMap (n₁ * n))
          (fun f => gaussExp Lc.toContinuousLinearMap n (A f)) F = 0) := by
  intro D
  have hF : F.Nonempty := hint.mono interior_subset
  rcases base_deficiency_lower hUc_pos hUc_lt A hsurj Lf Lc F hcomp hF with ⟨c, hc, hlow⟩
  rcases base_deficiency_upper A hsurj Lf Lc F hint with ⟨C, hC, hup⟩
  rcases base_deficiency_part_ii A Lf Lc F hF with ⟨n₁, hn₁, hzero⟩
  exact ⟨c, C, n₁, hc, hC, hn₁, fun n hn => ⟨hlow n hn, hup n hn⟩, hzero⟩

end MainTheorem

end V77BaseDeficiency
