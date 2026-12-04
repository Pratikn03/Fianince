import PublicationRevision68
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Paper 1, revision 69: Theorem S10.1(iv) (`thm:questions`), the duality formula over all measures

Online Supplement, Theorem `thm:questions`(iv): "For every depth `L` and `δ > 0`,
`ω_L(δ) = min_{c ∈ ℝ^L} { δ ‖c‖₂ + W̄ 𝓡(g - p_c) }`", where
`ω_L(δ) = sup { F_g(M₁) - F_g(M₀) : M₀, M₁ ∈ 𝓜(r̄, W̄), ‖k_{0:L}(M₁) - k_{0:L}(M₀)‖₂ ≤ δ }`,
`𝓜(r̄, W̄)` is the set of positive measures on `[0, r̄]` of total mass at most `W̄`, `F_g(M) = ∫ g dM`,
`k_t(M) = ∫ r^t dM`, `p_c(r) = ∑_{t<L} c_t r^t` and `𝓡(h) = (sup h)₊ + (-inf h)₊`.

`CurrentMM.p1_question_modulus_strong_duality_finite` proves the formula on a finite set of memory rates by
finite-dimensional separation. The registers listed the general case, "Sion's minimax theorem over the weak-*
compact set of measures", as proved on paper only. This file proves it for every compact Hausdorff space `K` and
every finite family of continuous features `φ_t`, and then for `K = [0, r̄]` with `φ_t(r) = r^t`.

* `weak_duality`: every admissible pair has `∫ g dM₁ - ∫ g dM₀ ≤ δ ‖c‖ + W 𝓡(g - p_c)` for every `c`;
* `strong_duality`: there is an admissible pair whose answer gap is at least every lower bound of the dual
  objective (Revision 68, which is Mathlib's Sion theorem, on the image of the compact set of pairs of measures);
* `modulus_isGreatest`: the modulus is a maximum and equals `inf_c { δ ‖c‖ + W 𝓡(g - p_c) }`, for every `δ ≥ 0`;
* `dual_min_attained`, `modulus_eq_min`: for `δ > 0` the infimum is a minimum;
* `thm_questions_iv`: the statement of the paper on `[0, r̄]`.
* `iInf_posRange_eq`, `thm_questions_iv_zero`: at `δ = 0` and depth `L ≥ 1` the modulus is `2 W̄ E_L(g)`, with
  `E_L(g)` the error of best uniform approximation of `g` by polynomials of degree below `L`.
-/

set_option linter.unusedSectionVars false

namespace Paper1Revision69

open Set Finset MeasureTheory Paper1Revision68
open scoped NNReal ENNReal

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
variable {L : ℕ}

/-! ### Definitions -/

/-- `p_c = ∑_t c_t φ_t`. -/
noncomputable def comb (φ : Fin L → C(K, ℝ)) (c : EuclideanSpace ℝ (Fin L)) : C(K, ℝ) := ∑ t, c t • φ t

/-- `𝓡(h) = (sup h)₊ + (-inf h)₊`. -/
noncomputable def posRange (h : C(K, ℝ)) : ℝ := max (⨆ x, h x) 0 + max (-(⨅ x, h x)) 0

/-- The dual objective `δ ‖c‖₂ + W 𝓡(g - p_c)`. -/
noncomputable def dualObj (W δ : ℝ) (g : C(K, ℝ)) (φ : Fin L → C(K, ℝ)) (c : EuclideanSpace ℝ (Fin L)) : ℝ :=
  δ * ‖c‖ + W * posRange (g - comb φ c)

/-- An admissible pair: two positive measures of mass at most `W` whose first `L` measurements differ by at most
`δ` in the Euclidean norm. -/
def Admissible (W δ : ℝ) (φ : Fin L → C(K, ℝ)) (M0 M1 : Measure K) : Prop :=
  M0 univ ≤ ENNReal.ofReal W ∧ M1 univ ≤ ENNReal.ofReal W ∧
    ∑ t, (∫ x, φ t x ∂M1 - ∫ x, φ t x ∂M0) ^ 2 ≤ δ ^ 2

/-- The Euclidean norm of the coefficient vector is the root of the sum of squares. -/
theorem norm_coeff (c : EuclideanSpace ℝ (Fin L)) : ‖c‖ = Real.sqrt (∑ t, c t ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [sq_abs]

/-! ### Elementary facts -/

theorem integrable_cm (M : Measure K) [IsFiniteMeasure M] (f : C(K, ℝ)) : Integrable (fun x => f x) M :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem bddAbove_cm (h : C(K, ℝ)) : BddAbove (range fun x => h x) :=
  (isCompact_range h.continuous).bddAbove

theorem bddBelow_cm (h : C(K, ℝ)) : BddBelow (range fun x => h x) :=
  (isCompact_range h.continuous).bddBelow

theorem posRange_nonneg (h : C(K, ℝ)) : 0 ≤ posRange h :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem integral_resid (M : Measure K) [IsFiniteMeasure M] (g : C(K, ℝ)) (φ : Fin L → C(K, ℝ))
    (c : EuclideanSpace ℝ (Fin L)) :
    ∫ x, (g - comb φ c) x ∂M = ∫ x, g x ∂M - ∑ t, c t * ∫ x, φ t x ∂M := by
  have h1 : ∀ x, (g - comb φ c) x = g x - ∑ t, c t * φ t x := by
    intro x
    simp [comb]
  simp only [h1]
  rw [integral_sub (integrable_cm M g)
      (integrable_finsetSum _ fun t _ => (integrable_cm M (φ t)).const_mul (c t)),
    integral_finsetSum _ fun t _ => (integrable_cm M (φ t)).const_mul (c t)]
  simp [integral_const_mul]

theorem integral_le_sup (M : Measure K) [IsFiniteMeasure M] (h : C(K, ℝ)) :
    ∫ x, h x ∂M ≤ max (⨆ x, h x) 0 * M.real univ := by
  have h1 : ∫ x, h x ∂M ≤ ∫ _x, (⨆ x, h x) ∂M :=
    integral_mono (integrable_cm M h) (integrable_const _) fun x => le_ciSup (bddAbove_cm h) x
  rw [integral_const, smul_eq_mul] at h1
  have h2 : M.real univ * (⨆ x, h x) ≤ max (⨆ x, h x) 0 * M.real univ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) measureReal_nonneg
  linarith

theorem neg_integral_le (M : Measure K) [IsFiniteMeasure M] (h : C(K, ℝ)) :
    -∫ x, h x ∂M ≤ max (-(⨅ x, h x)) 0 * M.real univ := by
  have h1 : ∫ _x, (⨅ x, h x) ∂M ≤ ∫ x, h x ∂M :=
    integral_mono (integrable_const _) (integrable_cm M h) fun x => ciInf_le (bddBelow_cm h) x
  rw [integral_const, smul_eq_mul] at h1
  have h2 : -(M.real univ * (⨅ x, h x)) ≤ max (-(⨅ x, h x)) 0 * M.real univ := by
    have := mul_le_mul_of_nonneg_right (le_max_left (-(⨅ x, h x)) 0) (measureReal_nonneg (μ := M) (s := univ))
    nlinarith
  linarith

/-- The pairing of a coefficient vector with a vector of measurement gaps. -/
theorem dot_le (c : EuclideanSpace ℝ (Fin L)) (v : Fin L → ℝ) :
    ∑ t, c t * v t ≤ ‖c‖ * Real.sqrt (∑ t, v t ^ 2) := by
  have h := real_inner_le_norm c (WithLp.toLp 2 v)
  have h1 : inner ℝ c (WithLp.toLp 2 v) = ∑ t, c t * v t := by
    simp [PiLp.inner_apply, mul_comm]
  have h2 : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin L))‖ = Real.sqrt (∑ t, v t ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [sq_abs]
  rw [h1, h2] at h
  exact h

theorem sq_sum_le_of_dot_le {δ : ℝ} (hδ : 0 ≤ δ) (v : Fin L → ℝ)
    (h : ∀ c : EuclideanSpace ℝ (Fin L), ∑ t, c t * v t ≤ δ * ‖c‖) : ∑ t, v t ^ 2 ≤ δ ^ 2 := by
  have h1 := h (WithLp.toLp 2 v)
  have h2 : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin L))‖ ^ 2 = ∑ t, v t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have h3 : ∑ t, (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin L)) t * v t = ∑ t, v t ^ 2 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [sq]
  rw [h3, ← h2] at h1
  set n : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin L))‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  rw [← h2]
  have h4 : n ≤ δ := by
    by_contra hc
    have hc := not_le.mp hc
    have hnpos : 0 < n := lt_of_le_of_lt hδ hc
    nlinarith
  nlinarith

/-! ### Weak duality -/

/-- **Weak duality** (first display of the proof of `thm:questions`(iv)). -/
theorem weak_duality {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ) (g : C(K, ℝ)) (φ : Fin L → C(K, ℝ))
    {M0 M1 : Measure K} (hadm : Admissible W δ φ M0 M1) (c : EuclideanSpace ℝ (Fin L)) :
    ∫ x, g x ∂M1 - ∫ x, g x ∂M0 ≤ dualObj W δ g φ c := by
  obtain ⟨hm0, hm1, hk⟩ := hadm
  have : IsFiniteMeasure M0 := ⟨lt_of_le_of_lt hm0 ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure M1 := ⟨lt_of_le_of_lt hm1 ENNReal.ofReal_lt_top⟩
  have hr0 : M0.real univ ≤ W := ENNReal.toReal_le_of_le_ofReal hW hm0
  have hr1 : M1.real univ ≤ W := ENNReal.toReal_le_of_le_ofReal hW hm1
  set h : C(K, ℝ) := g - comb φ c with hh
  have e1 := integral_resid M1 g φ c
  have e0 := integral_resid M0 g φ c
  have b1 := integral_le_sup M1 h
  have b0 := neg_integral_le M0 h
  have hdot := dot_le c (fun t => ∫ x, φ t x ∂M1 - ∫ x, φ t x ∂M0)
  have hsq : Real.sqrt (∑ t, (∫ x, φ t x ∂M1 - ∫ x, φ t x ∂M0) ^ 2) ≤ δ :=
    (Real.sqrt_le_sqrt hk).trans (by rw [Real.sqrt_sq hδ])
  have hsum : ∑ t, c t * (∫ x, φ t x ∂M1 - ∫ x, φ t x ∂M0) =
      ∑ t, c t * ∫ x, φ t x ∂M1 - ∑ t, c t * ∫ x, φ t x ∂M0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have p1 : max (⨆ x, h x) 0 * M1.real univ ≤ max (⨆ x, h x) 0 * W :=
    mul_le_mul_of_nonneg_left hr1 (le_max_right _ _)
  have p0 : max (-(⨅ x, h x)) 0 * M0.real univ ≤ max (-(⨅ x, h x)) 0 * W :=
    mul_le_mul_of_nonneg_left hr0 (le_max_right _ _)
  have p2 : ‖c‖ * Real.sqrt (∑ t, (∫ x, φ t x ∂M1 - ∫ x, φ t x ∂M0) ^ 2) ≤ ‖c‖ * δ :=
    mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
  unfold dualObj posRange
  rw [← hh]
  nlinarith

/-! ### The compact convex image of the pairs of measures -/

/-- The answer gap and the measurement gaps of a pair of finite measures. -/
noncomputable def Φ (g : C(K, ℝ)) (φ : Fin L → C(K, ℝ)) (p : FiniteMeasure K × FiniteMeasure K) :
    ℝ × (Fin L → ℝ) :=
  (∫ x, g x ∂(p.2 : Measure K) - ∫ x, g x ∂(p.1 : Measure K),
    fun t => ∫ x, φ t x ∂(p.2 : Measure K) - ∫ x, φ t x ∂(p.1 : Measure K))

/-- Pairs of finite measures of mass at most `w`. -/
def pairs (K : Type*) [MeasurableSpace K] (w : ℝ≥0) : Set (FiniteMeasure K × FiniteMeasure K) :=
  {μ : FiniteMeasure K | μ.mass ≤ w} ×ˢ {μ : FiniteMeasure K | μ.mass ≤ w}

theorem continuous_Φ (g : C(K, ℝ)) (φ : Fin L → C(K, ℝ)) : Continuous (Φ g φ) := by
  have hc : ∀ f : C(K, ℝ), Continuous fun p : FiniteMeasure K × FiniteMeasure K =>
      ∫ x, f x ∂(p.2 : Measure K) - ∫ x, f x ∂(p.1 : Measure K) := fun f =>
    ((FiniteMeasure.continuous_integral_continuousMap f).comp continuous_snd).sub
      ((FiniteMeasure.continuous_integral_continuousMap f).comp continuous_fst)
  exact (hc g).prodMk (continuous_pi fun t => hc (φ t))

theorem isCompact_pairs (w : ℝ≥0) : IsCompact (pairs K w) :=
  (isCompact_setOfPred_finiteMeasure_le_of_compactSpace K w).prod
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace K w)

theorem integral_comb (a b : ℝ≥0) (μ ν : FiniteMeasure K) (f : C(K, ℝ)) :
    ∫ x, f x ∂((a • μ + b • ν : FiniteMeasure K) : Measure K) =
      a * ∫ x, f x ∂(μ : Measure K) + b * ∫ x, f x ∂(ν : Measure K) := by
  rw [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul,
    integral_add_measure ((integrable_cm _ f).smul_measure_nnreal) ((integrable_cm _ f).smul_measure_nnreal),
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  simp [NNReal.smul_def]

theorem mass_comb_le {a b w : ℝ≥0} (hab : a + b = 1) {μ ν : FiniteMeasure K} (hμ : μ.mass ≤ w)
    (hν : ν.mass ≤ w) : (a • μ + b • ν).mass ≤ w := by
  have h1 : (a • μ + b • ν).mass = a * μ.mass + b * ν.mass := by
    simp [FiniteMeasure.mass, FiniteMeasure.coeFn_add, FiniteMeasure.coeFn_smul]
  rw [h1]
  calc a * μ.mass + b * ν.mass ≤ a * w + b * w := add_le_add (mul_le_mul_of_nonneg_left hμ (by positivity)) (mul_le_mul_of_nonneg_left hν (by positivity))
    _ = w := by rw [← add_mul, hab, one_mul]

theorem convex_image (g : C(K, ℝ)) (φ : Fin L → C(K, ℝ)) (w : ℝ≥0) : Convex ℝ (Φ g φ '' pairs K w) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
  have hab' : a.toNNReal + b.toNNReal = 1 := by
    rw [← Real.toNNReal_add ha hb, hab, Real.toNNReal_one]
  refine ⟨(a.toNNReal • p.1 + b.toNNReal • q.1, a.toNNReal • p.2 + b.toNNReal • q.2),
    ⟨mass_comb_le hab' hp.1 hq.1, mass_comb_le hab' hp.2 hq.2⟩, ?_⟩
  have ea : ((a.toNNReal : ℝ≥0) : ℝ) = a := Real.coe_toNNReal a ha
  have eb : ((b.toNNReal : ℝ≥0) : ℝ) = b := Real.coe_toNNReal b hb
  refine Prod.ext ?_ (funext fun t => ?_)
  · simp only [Φ, integral_comb, ea, eb, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [Φ, integral_comb, ea, eb, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-! ### Point masses attain the inner maximum -/

/-- The unit point mass at `x`. -/
noncomputable def diracFM (x : K) : FiniteMeasure K := ⟨Measure.dirac x, inferInstance⟩

/-- A point mass of weight `w` at `x`. -/
noncomputable def pointMass (x : K) (w : ℝ≥0) : FiniteMeasure K := w • diracFM x

theorem pointMass_mass (x : K) (w : ℝ≥0) : (pointMass x w).mass = w := by
  have h1 : (diracFM x) univ = 1 := by
    rw [diracFM, FiniteMeasure.mk_apply]
    simp
  show (w • diracFM x) univ = w
  rw [FiniteMeasure.smul_apply, h1, smul_eq_mul, mul_one]

theorem integral_pointMass (x : K) (w : ℝ≥0) (f : C(K, ℝ)) :
    ∫ y, f y ∂((pointMass x w : FiniteMeasure K) : Measure K) = w * f x := by
  rw [pointMass, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
  simp [diracFM, NNReal.smul_def]

theorem exists_pair_attaining [Nonempty K] {W : ℝ} (hW : 0 ≤ W) (h : C(K, ℝ)) :
    ∃ q ∈ pairs K W.toNNReal,
      ∫ x, h x ∂(q.2 : Measure K) - ∫ x, h x ∂(q.1 : Measure K) = W * posRange h := by
  obtain ⟨xmax, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty h.continuous.continuousOn
  obtain ⟨xmin, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty h.continuous.continuousOn
  have hmax' : ∀ y, h y ≤ h xmax := fun y => isMaxOn_iff.mp hmax y (mem_univ y)
  have hmin' : ∀ y, h xmin ≤ h y := fun y => isMinOn_iff.mp hmin y (mem_univ y)
  have hsup : (⨆ x, h x) = h xmax := le_antisymm (ciSup_le hmax') (le_ciSup (bddAbove_cm h) xmax)
  have hinf : (⨅ x, h x) = h xmin := le_antisymm (ciInf_le (bddBelow_cm h) xmin) (le_ciInf hmin')
  have hWn : ((W.toNNReal : ℝ≥0) : ℝ) = W := Real.coe_toNNReal W hW
  refine ⟨(pointMass xmin (if h xmin < 0 then W.toNNReal else 0),
    pointMass xmax (if 0 < h xmax then W.toNNReal else 0)), ⟨?_, ?_⟩, ?_⟩
  · show (pointMass xmin (if h xmin < 0 then W.toNNReal else 0)).mass ≤ W.toNNReal
    rw [pointMass_mass]
    split_ifs <;> simp
  · show (pointMass xmax (if 0 < h xmax then W.toNNReal else 0)).mass ≤ W.toNNReal
    rw [pointMass_mass]
    split_ifs <;> simp
  · simp only [integral_pointMass, posRange, hsup, hinf]
    by_cases h1 : 0 < h xmax <;> by_cases h0 : h xmin < 0
    · simp only [h1, h0, ↓reduceIte, hWn]
      rw [max_eq_left h1.le, max_eq_left (by linarith : (0 : ℝ) ≤ -h xmin)]
      ring
    · simp only [h1, h0, ↓reduceIte, hWn, NNReal.coe_zero, zero_mul]
      rw [max_eq_left h1.le, max_eq_right (by linarith : -h xmin ≤ 0)]
      ring
    · simp only [h1, h0, ↓reduceIte, hWn, NNReal.coe_zero, zero_mul]
      rw [max_eq_right (not_lt.mp h1), max_eq_left (by linarith : (0 : ℝ) ≤ -h xmin)]
      ring
    · simp only [h1, h0, ↓reduceIte, NNReal.coe_zero, zero_mul]
      rw [max_eq_right (not_lt.mp h1), max_eq_right (by linarith : -h xmin ≤ 0)]
      ring

/-! ### Strong duality -/

/-- **Strong duality.** There is an admissible pair of measures whose answer gap is at least every lower bound of
the dual objective. This is the minimax exchange of the proof of `thm:questions`(iv). -/
theorem strong_duality [Nonempty K] {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ) (g : C(K, ℝ))
    (φ : Fin L → C(K, ℝ)) :
    ∃ M0 M1 : Measure K, Admissible W δ φ M0 M1 ∧
      ∀ d : ℝ, (∀ c, d ≤ dualObj W δ g φ c) → d ≤ ∫ x, g x ∂M1 - ∫ x, g x ∂M0 := by
  set X : Set (ℝ × (Fin L → ℝ)) := Φ g φ '' pairs K W.toNNReal with hX
  have cX : Convex ℝ X := convex_image g φ _
  have kX : IsCompact X := (isCompact_pairs _).image (continuous_Φ g φ)
  have hzero : Φ g φ (0, 0) = 0 := by
    refine Prod.ext ?_ (funext fun t => ?_) <;> simp [Φ]
  have h0mem : (0 : ℝ × (Fin L → ℝ)) ∈ X :=
    ⟨(0, 0), ⟨by simp [FiniteMeasure.zero_mass], by simp [FiniteMeasure.zero_mass]⟩, hzero⟩
  obtain ⟨x, hx, hfeas, hmax⟩ := norm_constraint_duality (F := EuclideanSpace ℝ (Fin L)) cX kX
    (fun x : ℝ × (Fin L → ℝ) => x.1) (fun x c => ∑ t, c t * x.2 t) δ hδ
    continuous_fst.continuousOn
    ⟨cX, fun x _ y _ a b _ _ _ => le_of_eq (by simp)⟩
    (fun c => (continuous_finsetSum _ fun t _ =>
      continuous_const.mul ((continuous_apply t).comp continuous_snd)).continuousOn)
    (fun c => ⟨cX, fun x _ y _ a b _ _ _ => le_of_eq (by
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring)⟩)
    (fun x _ => continuous_finsetSum _ fun t _ =>
      ((EuclideanSpace.proj t).continuous).mul continuous_const)
    (fun x _ => ⟨convex_univ, fun c _ d _ a b _ _ _ => le_of_eq (by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring)⟩)
    (fun x _ s c _ => by
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring)
    h0mem (fun c => by
      simp only [Prod.snd_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg hδ (norm_nonneg _))
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨(p.1 : Measure K), (p.2 : Measure K), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.2 hp.1
  · rw [← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.2 hp.2
  · exact sq_sum_le_of_dot_le hδ _ hfeas
  · intro d hd
    refine hmax d fun c => ?_
    obtain ⟨q, hq, hval⟩ := exists_pair_attaining hW (g - comb φ c)
    refine ⟨Φ g φ q, ⟨q, hq, rfl⟩, ?_⟩
    have e1 := integral_resid (q.2 : Measure K) g φ c
    have e0 := integral_resid (q.1 : Measure K) g φ c
    have hsum : ∑ t, c t * (∫ x, φ t x ∂(q.2 : Measure K) - ∫ x, φ t x ∂(q.1 : Measure K)) =
        ∑ t, c t * ∫ x, φ t x ∂(q.2 : Measure K) - ∑ t, c t * ∫ x, φ t x ∂(q.1 : Measure K) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    have hdc := hd c
    unfold dualObj at hdc
    show d ≤ (Φ g φ q).1 - ∑ t, c t * (Φ g φ q).2 t + δ * ‖c‖
    simp only [Φ]
    rw [hsum]
    linarith

/-- The dual objective is bounded below by zero. -/
theorem dualObj_nonneg {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ) (g : C(K, ℝ)) (φ : Fin L → C(K, ℝ))
    (c : EuclideanSpace ℝ (Fin L)) : 0 ≤ dualObj W δ g φ c :=
  add_nonneg (mul_nonneg hδ (norm_nonneg _)) (mul_nonneg hW (posRange_nonneg _))

/-- **The modulus is a maximum and equals the dual infimum**, for every `δ ≥ 0`. -/
theorem modulus_isGreatest [Nonempty K] {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ) (g : C(K, ℝ))
    (φ : Fin L → C(K, ℝ)) :
    IsGreatest {v : ℝ | ∃ M0 M1 : Measure K, Admissible W δ φ M0 M1 ∧
        v = ∫ x, g x ∂M1 - ∫ x, g x ∂M0} (⨅ c, dualObj W δ g φ c) := by
  have hbdd : BddBelow (range (dualObj W δ g φ)) := ⟨0, by
    rintro _ ⟨c, rfl⟩
    exact dualObj_nonneg hW hδ g φ c⟩
  obtain ⟨M0, M1, hadm, hstrong⟩ := strong_duality hW hδ g φ
  have hle : ∫ x, g x ∂M1 - ∫ x, g x ∂M0 ≤ ⨅ c, dualObj W δ g φ c :=
    le_ciInf fun c => weak_duality hW hδ g φ hadm c
  have hge : (⨅ c, dualObj W δ g φ c) ≤ ∫ x, g x ∂M1 - ∫ x, g x ∂M0 :=
    hstrong _ fun c => ciInf_le hbdd c
  refine ⟨⟨M0, M1, hadm, le_antisymm hge hle⟩, ?_⟩
  rintro v ⟨M0', M1', hadm', rfl⟩
  exact le_ciInf fun c => weak_duality hW hδ g φ hadm' c

/-! ### The dual minimum is attained for `δ > 0` -/

theorem continuous_iSup_cm [Nonempty K] : Continuous fun h : C(K, ℝ) => ⨆ x, h x := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun h h' => ?_).continuous
  have key : ∀ a b : C(K, ℝ), (⨆ x, a x) - (⨆ x, b x) ≤ dist a b := by
    intro a b
    have h1 : (⨆ x, a x) ≤ (⨆ x, b x) + dist a b := by
      refine ciSup_le fun x => ?_
      have h2 : a x - b x ≤ dist a b := by
        have := ContinuousMap.dist_apply_le_dist (f := a) (g := b) x
        rw [Real.dist_eq] at this
        exact (le_abs_self _).trans this
      have h3 : b x ≤ ⨆ x, b x := le_ciSup (bddAbove_cm b) x
      linarith
    linarith
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
  exact ⟨key h h', by rw [dist_comm]; exact key h' h⟩

theorem continuous_iInf_cm [Nonempty K] : Continuous fun h : C(K, ℝ) => ⨅ x, h x := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun h h' => ?_).continuous
  have key : ∀ a b : C(K, ℝ), (⨅ x, a x) - (⨅ x, b x) ≤ dist a b := by
    intro a b
    have h1 : (⨅ x, a x) - dist a b ≤ ⨅ x, b x := by
      refine le_ciInf fun x => ?_
      have h2 : a x - b x ≤ dist a b := by
        have := ContinuousMap.dist_apply_le_dist (f := a) (g := b) x
        rw [Real.dist_eq] at this
        exact (le_abs_self _).trans this
      have h3 : (⨅ x, a x) ≤ a x := ciInf_le (bddBelow_cm a) x
      linarith
    linarith
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
  exact ⟨key h h', by rw [dist_comm]; exact key h' h⟩

theorem continuous_dualObj [Nonempty K] (W δ : ℝ) (g : C(K, ℝ)) (φ : Fin L → C(K, ℝ)) :
    Continuous (dualObj W δ g φ) := by
  have hres : Continuous fun c : EuclideanSpace ℝ (Fin L) => g - comb φ c := by
    refine continuous_const.sub ?_
    unfold comb
    exact continuous_finsetSum _ fun t _ => ((EuclideanSpace.proj t).continuous).smul continuous_const
  have hpos : Continuous fun h : C(K, ℝ) => posRange h :=
    (continuous_iSup_cm.max continuous_const).add (continuous_iInf_cm.neg.max continuous_const)
  exact (continuous_const.mul continuous_norm).add (continuous_const.mul (hpos.comp hres))

/-- For `δ > 0` the dual objective attains its minimum (coercivity: it is at least `δ ‖c‖`). -/
theorem dual_min_attained [Nonempty K] {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 < δ) (g : C(K, ℝ))
    (φ : Fin L → C(K, ℝ)) : ∃ c₀, ∀ c, dualObj W δ g φ c₀ ≤ dualObj W δ g φ c := by
  refine (continuous_dualObj W δ g φ).exists_forall_le ?_
  have h1 : Filter.Tendsto (fun c : EuclideanSpace ℝ (Fin L) => δ * ‖c‖)
      (Filter.cocompact _) Filter.atTop :=
    (tendsto_norm_cocompact_atTop).const_mul_atTop hδ
  refine Filter.tendsto_atTop_mono (fun c => ?_) h1
  unfold dualObj
  have := mul_nonneg hW (posRange_nonneg (g - comb φ c))
  linarith

/-- **`ω_L(δ) = min_c { δ ‖c‖₂ + W 𝓡(g - p_c) }` for `δ > 0`**: an admissible pair and a coefficient vector with
the same value, which is the largest answer gap and the least value of the dual objective. -/
theorem modulus_eq_min [Nonempty K] {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 < δ) (g : C(K, ℝ))
    (φ : Fin L → C(K, ℝ)) :
    ∃ (M0 M1 : Measure K) (c₀ : EuclideanSpace ℝ (Fin L)), Admissible W δ φ M0 M1 ∧
      (∀ M0' M1' : Measure K, Admissible W δ φ M0' M1' →
        ∫ x, g x ∂M1' - ∫ x, g x ∂M0' ≤ ∫ x, g x ∂M1 - ∫ x, g x ∂M0) ∧
      (∀ c, dualObj W δ g φ c₀ ≤ dualObj W δ g φ c) ∧
      ∫ x, g x ∂M1 - ∫ x, g x ∂M0 = dualObj W δ g φ c₀ := by
  obtain ⟨M0, M1, hadm, hstrong⟩ := strong_duality hW hδ.le g φ
  obtain ⟨c₀, hc₀⟩ := dual_min_attained hW hδ g φ
  have hle := weak_duality hW hδ.le g φ hadm c₀
  have hge := hstrong _ hc₀
  refine ⟨M0, M1, c₀, hadm, fun M0' M1' hadm' => ?_, hc₀, le_antisymm hle hge⟩
  exact (weak_duality hW hδ.le g φ hadm' c₀).trans hge

/-! ### The statement of the paper on `[0, r̄]` -/

/-- The feature `r ↦ r^t` on `[0, r̄]`. -/
noncomputable def power (rbar : ℝ) (t : ℕ) : C(Icc (0 : ℝ) rbar, ℝ) :=
  ⟨fun r => (r : ℝ) ^ t, by fun_prop⟩

/-- **Online Supplement, Theorem `thm:questions`(iv), the duality formula.** For every continuous `g` on `[0, r̄]`,
every depth `L`, mass bound `W̄ ≥ 0` and `δ > 0`: among the pairs of positive measures on `[0, r̄]` of mass at most
`W̄` whose first `L` taps `k_t = ∫ r^t dM` differ by at most `δ` in `ℓ²`, the answer gap `F_g(M₁) - F_g(M₀)` has a
maximum, the dual objective `δ ‖c‖₂ + W̄ 𝓡(g - p_c)` has a minimum over `c ∈ ℝ^L`, and the two are equal. -/
theorem thm_questions_iv {rbar : ℝ} (hr : 0 ≤ rbar) (L : ℕ) {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 < δ)
    (g : C(Icc (0 : ℝ) rbar, ℝ)) :
    ∃ (M0 M1 : Measure (Icc (0 : ℝ) rbar)) (c₀ : EuclideanSpace ℝ (Fin L)),
      (M0 univ ≤ ENNReal.ofReal W ∧ M1 univ ≤ ENNReal.ofReal W ∧
        ∑ t : Fin L, (∫ r, (r : ℝ) ^ (t : ℕ) ∂M1 - ∫ r, (r : ℝ) ^ (t : ℕ) ∂M0) ^ 2 ≤ δ ^ 2) ∧
      (∀ M0' M1' : Measure (Icc (0 : ℝ) rbar),
        M0' univ ≤ ENNReal.ofReal W → M1' univ ≤ ENNReal.ofReal W →
        ∑ t : Fin L, (∫ r, (r : ℝ) ^ (t : ℕ) ∂M1' - ∫ r, (r : ℝ) ^ (t : ℕ) ∂M0') ^ 2 ≤ δ ^ 2 →
        ∫ r, g r ∂M1' - ∫ r, g r ∂M0' ≤ ∫ r, g r ∂M1 - ∫ r, g r ∂M0) ∧
      (∀ c : EuclideanSpace ℝ (Fin L),
        δ * Real.sqrt (∑ t, c₀ t ^ 2) + W * posRange (g - comb (fun t : Fin L => power rbar t) c₀) ≤
          δ * Real.sqrt (∑ t, c t ^ 2) + W * posRange (g - comb (fun t : Fin L => power rbar t) c)) ∧
      ∫ r, g r ∂M1 - ∫ r, g r ∂M0 =
        δ * Real.sqrt (∑ t, c₀ t ^ 2) + W * posRange (g - comb (fun t : Fin L => power rbar t) c₀) := by
  have : Nonempty (Icc (0 : ℝ) rbar) := ⟨⟨0, le_rfl, hr⟩⟩
  obtain ⟨M0, M1, c₀, hadm, hmax, hmin, heq⟩ :=
    modulus_eq_min hW hδ g (fun t : Fin L => power rbar t)
  refine ⟨M0, M1, c₀, hadm, fun M0' M1' h0 h1 hk => hmax M0' M1' ⟨h0, h1, hk⟩, fun c => ?_, ?_⟩
  · have := hmin c
    unfold dualObj at this
    rwa [norm_coeff, norm_coeff] at this
  · rw [heq]
    unfold dualObj
    rw [norm_coeff]

/-- The same on `[0, r̄]` for `δ ≥ 0`: the largest answer gap equals the infimum of the dual objective. At `δ = 0`
this is `ω_L(0) = W̄ inf_c 𝓡(g - p_c)`. -/
theorem thm_questions_iv_inf {rbar : ℝ} (hr : 0 ≤ rbar) (L : ℕ) {W δ : ℝ} (hW : 0 ≤ W) (hδ : 0 ≤ δ)
    (g : C(Icc (0 : ℝ) rbar, ℝ)) :
    IsGreatest {v : ℝ | ∃ M0 M1 : Measure (Icc (0 : ℝ) rbar),
        (M0 univ ≤ ENNReal.ofReal W ∧ M1 univ ≤ ENNReal.ofReal W ∧
          ∑ t : Fin L, (∫ r, (r : ℝ) ^ (t : ℕ) ∂M1 - ∫ r, (r : ℝ) ^ (t : ℕ) ∂M0) ^ 2 ≤ δ ^ 2) ∧
        v = ∫ r, g r ∂M1 - ∫ r, g r ∂M0}
      (⨅ c : EuclideanSpace ℝ (Fin L),
        δ * Real.sqrt (∑ t, c t ^ 2) + W * posRange (g - comb (fun t : Fin L => power rbar t) c)) := by
  have : Nonempty (Icc (0 : ℝ) rbar) := ⟨⟨0, le_rfl, hr⟩⟩
  have h := modulus_isGreatest hW hδ g (fun t : Fin L => power rbar t)
  have e : (fun c : EuclideanSpace ℝ (Fin L) => dualObj W δ g (fun t : Fin L => power rbar t) c) =
      fun c => δ * Real.sqrt (∑ t, c t ^ 2) + W * posRange (g - comb (fun t : Fin L => power rbar t) c) := by
    funext c
    unfold dualObj
    rw [norm_coeff]
  rw [e] at h
  exact h

/-! ### Zero tolerance: the modulus is twice the best uniform approximation error -/

/-- `𝓡(h) ≤ 2 ‖h‖_∞`. -/
theorem posRange_le_two_norm [Nonempty K] (h : C(K, ℝ)) : posRange h ≤ 2 * ‖h‖ := by
  unfold posRange
  have h1 : (⨆ x, h x) ≤ ‖h‖ := ciSup_le fun x => (Real.le_norm_self _).trans (h.norm_coe_le_norm x)
  have h2 : -(⨅ x, h x) ≤ ‖h‖ := by
    have h3 : -‖h‖ ≤ ⨅ x, h x := le_ciInf fun x => by
      have h4 := h.norm_coe_le_norm x
      rw [Real.norm_eq_abs] at h4
      linarith [neg_abs_le (h x)]
    linarith
  have h0 := norm_nonneg h
  have h5 := max_le h1 h0
  have h6 := max_le h2 h0
  linarith

/-- Recentring at the midrange: `2 ‖h - (sup h + inf h)/2‖_∞ ≤ 𝓡(h)`. -/
theorem two_norm_sub_mid_le [Nonempty K] (h : C(K, ℝ)) :
    2 * ‖h - ContinuousMap.const K (((⨆ x, h x) + (⨅ x, h x)) / 2)‖ ≤ posRange h := by
  obtain ⟨S, hS⟩ : ∃ S, S = ⨆ x, h x := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ⨅ x, h x := ⟨_, rfl⟩
  have hup : ∀ x, h x ≤ S := fun x => hS ▸ le_ciSup (bddAbove_cm h) x
  have hlo : ∀ x, I ≤ h x := fun x => hI ▸ ciInf_le (bddBelow_cm h) x
  have hIS : I ≤ S := by
    obtain ⟨x⟩ := ‹Nonempty K›
    exact (hlo x).trans (hup x)
  have hnorm : ‖h - ContinuousMap.const K ((S + I) / 2)‖ ≤ (S - I) / 2 := by
    rw [ContinuousMap.norm_le _ (by linarith)]
    intro x
    have h1 := hup x
    have h2 := hlo x
    rw [ContinuousMap.sub_apply, ContinuousMap.const_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  unfold posRange
  rw [← hS, ← hI]
  have h3 := le_max_left S 0
  have h4 := le_max_left (-I) 0
  linarith

/-- Adding `m` to the coefficient of a constant feature subtracts the constant `m` from the residual. -/
theorem resid_shift (g : C(K, ℝ)) (φ : Fin L → C(K, ℝ)) (t₀ : Fin L) (hone : ∀ x, φ t₀ x = 1)
    (c : EuclideanSpace ℝ (Fin L)) (m : ℝ) :
    g - comb φ (c + EuclideanSpace.single t₀ m) = (g - comb φ c) - ContinuousMap.const K m := by
  ext x
  have h1 : comb φ (c + EuclideanSpace.single t₀ m) x = comb φ c x + m := by
    unfold comb
    rw [ContinuousMap.sum_apply, ContinuousMap.sum_apply]
    have h2 : ∀ t : Fin L, ((c + EuclideanSpace.single t₀ m) t • φ t) x =
        (c t • φ t) x + (if t = t₀ then m else 0) := by
      intro t
      by_cases ht : t = t₀
      · subst ht
        simp [hone x]
      · simp [ht]
    rw [Finset.sum_congr rfl fun t _ => h2 t, Finset.sum_add_distrib, Finset.sum_ite_eq' univ t₀]
    simp
  rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, ContinuousMap.sub_apply, ContinuousMap.const_apply, h1]
  ring

/-- **The least value of `𝓡(g - p_c)` is twice the best uniform approximation error**, when the constants are
among the features. -/
theorem iInf_posRange_eq [Nonempty K] (g : C(K, ℝ)) (φ : Fin L → C(K, ℝ)) (t₀ : Fin L)
    (hone : ∀ x, φ t₀ x = 1) :
    (⨅ c : EuclideanSpace ℝ (Fin L), posRange (g - comb φ c)) =
      2 * ⨅ c : EuclideanSpace ℝ (Fin L), ‖g - comb φ c‖ := by
  have hb1 : BddBelow (range fun c : EuclideanSpace ℝ (Fin L) => posRange (g - comb φ c)) :=
    ⟨0, by rintro _ ⟨c, rfl⟩; exact posRange_nonneg _⟩
  have hb2 : BddBelow (range fun c : EuclideanSpace ℝ (Fin L) => ‖g - comb φ c‖) :=
    ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩
  apply le_antisymm
  · rw [Real.mul_iInf_of_nonneg (by norm_num)]
    exact ciInf_mono hb1 fun c => posRange_le_two_norm _
  · refine le_ciInf fun c => ?_
    have h1 := two_norm_sub_mid_le (g - comb φ c)
    rw [← resid_shift g φ t₀ hone] at h1
    have h2 := ciInf_le hb2 (c + EuclideanSpace.single t₀
      (((⨆ x, (g - comb φ c) x) + (⨅ x, (g - comb φ c) x)) / 2))
    linarith

/-- **Online Supplement, Theorem `thm:questions`(iv) at `δ = 0`.** For every depth `L ≥ 1`: among the pairs of
positive measures on `[0, r̄]` of mass at most `W̄` with the same first `L` taps, the largest answer gap is
`2 W̄ E_L(g)`, with `E_L(g) = inf_c sup_{[0, r̄]} |g - p_c|` the error of best uniform approximation of `g` by
polynomials of degree below `L`. -/
theorem thm_questions_iv_zero {rbar : ℝ} (hr : 0 ≤ rbar) (L : ℕ) (hL : 1 ≤ L) {W : ℝ} (hW : 0 ≤ W)
    (g : C(Icc (0 : ℝ) rbar, ℝ)) :
    IsGreatest {v : ℝ | ∃ M0 M1 : Measure (Icc (0 : ℝ) rbar),
        (M0 univ ≤ ENNReal.ofReal W ∧ M1 univ ≤ ENNReal.ofReal W ∧
          ∀ t : Fin L, ∫ r, (r : ℝ) ^ (t : ℕ) ∂M1 = ∫ r, (r : ℝ) ^ (t : ℕ) ∂M0) ∧
        v = ∫ r, g r ∂M1 - ∫ r, g r ∂M0}
      (2 * W * ⨅ c : EuclideanSpace ℝ (Fin L), ‖g - comb (fun t : Fin L => power rbar t) c‖) := by
  have : Nonempty (Icc (0 : ℝ) rbar) := ⟨⟨0, le_rfl, hr⟩⟩
  have h := modulus_isGreatest (δ := 0) hW le_rfl g (fun t : Fin L => power rbar t)
  have e : (⨅ c : EuclideanSpace ℝ (Fin L), dualObj W 0 g (fun t : Fin L => power rbar t) c) =
      2 * W * ⨅ c : EuclideanSpace ℝ (Fin L), ‖g - comb (fun t : Fin L => power rbar t) c‖ := by
    have e1 : (fun c : EuclideanSpace ℝ (Fin L) => dualObj W 0 g (fun t : Fin L => power rbar t) c) =
        fun c => W * posRange (g - comb (fun t : Fin L => power rbar t) c) := by
      funext c
      unfold dualObj
      rw [zero_mul, zero_add]
    rw [e1, ← Real.mul_iInf_of_nonneg hW,
      iInf_posRange_eq g (fun t : Fin L => power rbar t) ⟨0, hL⟩ (fun x => by simp [power])]
    ring
  rw [e] at h
  have hset : {v : ℝ | ∃ M0 M1 : Measure (Icc (0 : ℝ) rbar),
        (M0 univ ≤ ENNReal.ofReal W ∧ M1 univ ≤ ENNReal.ofReal W ∧
          ∀ t : Fin L, ∫ r, (r : ℝ) ^ (t : ℕ) ∂M1 = ∫ r, (r : ℝ) ^ (t : ℕ) ∂M0) ∧
        v = ∫ r, g r ∂M1 - ∫ r, g r ∂M0} =
      {v : ℝ | ∃ M0 M1 : Measure (Icc (0 : ℝ) rbar),
        Admissible W 0 (fun t : Fin L => power rbar t) M0 M1 ∧ v = ∫ x, g x ∂M1 - ∫ x, g x ∂M0} := by
    ext v
    constructor
    · rintro ⟨M0, M1, ⟨h0, h1, hk⟩, rfl⟩
      refine ⟨M0, M1, ⟨h0, h1, ?_⟩, rfl⟩
      have hz : ∀ t : Fin L, (∫ x, power rbar t x ∂M1 - ∫ x, power rbar t x ∂M0) ^ 2 = 0 := by
        intro t
        have := hk t
        simp only [power, ContinuousMap.coe_mk]
        rw [this, sub_self]
        norm_num
      rw [Finset.sum_congr rfl fun t _ => hz t]
      simp
    · rintro ⟨M0, M1, ⟨h0, h1, hk⟩, rfl⟩
      refine ⟨M0, M1, ⟨h0, h1, fun t => ?_⟩, rfl⟩
      have hz : (∫ x, power rbar t x ∂M1 - ∫ x, power rbar t x ∂M0) ^ 2 ≤ 0 := by
        have h2 := Finset.single_le_sum (f := fun t : Fin L =>
          (∫ x, power rbar t x ∂M1 - ∫ x, power rbar t x ∂M0) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ t)
        have h3 : (0 : ℝ) ^ 2 = 0 := by norm_num
        rw [h3] at hk
        exact h2.trans hk
      have hz' : ∫ x, power rbar t x ∂M1 - ∫ x, power rbar t x ∂M0 = 0 := by nlinarith [sq_nonneg (∫ x, power rbar t x ∂M1 - ∫ x, power rbar t x ∂M0)]
      simp only [power, ContinuousMap.coe_mk] at hz'
      linarith
  rw [hset]
  exact h

end Paper1Revision69
